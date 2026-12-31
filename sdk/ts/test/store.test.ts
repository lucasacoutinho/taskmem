import { spawnSync } from "node:child_process";
import { chmodSync, mkdtempSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { afterEach, describe, expect, it } from "vitest";
import {
  TaskMemAddonLoadError,
  TaskMemClosedError,
  TaskMemConflictError,
  TaskMemInvalidError,
  TaskMemNotFoundError,
  TaskMemStaleRevisionError,
  backupDatabase,
  gitRoot,
  loadNativeAddon,
  namespaceForRoot,
  nativeVersion,
  openMemoryStore,
  openStore,
  resolveWorkspaceNamespace,
  restoreBackup,
  theoryCatalog,
  theoryRun,
} from "../src/index.ts";

const tempDirs: string[] = [];

function makeTempDir(prefix: string): string {
  const dir = mkdtempSync(path.join(tmpdir(), prefix));
  tempDirs.push(dir);
  return dir;
}

afterEach(() => {
  for (const dir of tempDirs.splice(0, tempDirs.length)) {
    rmSync(dir, { recursive: true, force: true, maxRetries: 5 });
  }
});

describe("TaskMemStore core evidence memory & lifecycle", () => {
  it("writes, deduplicates, recalls, wakes, looks up, verifies, zooms, and exports", async () => {
    await using store = await openMemoryStore("sdk-core");
    expect(store.namespace).toBe("sdk-core");
    expect(store.dbPath).toBeNull();
    expect(store.isClosed).toBe(false);

    const n1 = await store.note({
      text: "PostgreSQL connection pool uses PgBouncer in transaction pooling mode.",
      kind: "decision",
      source: "adr/001",
      tags: ["postgres", "infra"],
      idempotencyKey: "adr-001",
    });
    expect(n1.seq).toBe(0);
    expect(n1.duplicate).toBe(false);
    expect(n1.event.tags).toEqual(["postgres", "infra"]);

    // Idempotent retry with identical payload returns duplicate: true with the same seq.
    const n1Dup = await store.note({
      text: "PostgreSQL connection pool uses PgBouncer in transaction pooling mode.",
      kind: "decision",
      source: "adr/001",
      tags: ["postgres", "infra"],
      idempotencyKey: "adr-001",
    });
    expect(n1Dup.duplicate).toBe(true);
    expect(n1Dup.seq).toBe(n1.seq);

    // Reusing an idempotencyKey with different input rejects as TaskMemConflictError.
    await expect(
      store.note({
        text: "Different payload under the same key.",
        kind: "decision",
        idempotencyKey: "adr-001",
      }),
    ).rejects.toBeInstanceOf(TaskMemConflictError);

    const f1 = await store.fact({
      key: "primary_db",
      text: "postgres-17",
      source: "infra/db",
      pin: true,
    });
    expect(f1.seq).toBe(1);
    expect(f1.event.key).toBe("primary_db");

    const f2 = await store.fact({
      key: "primary_db",
      text: "postgres-18",
      source: "infra/db-upgrade",
    });
    expect(f2.seq).toBe(2);
    expect(f2.event.supersedes).toBe(f1.id);

    // readFact
    const rf = await store.readFact("primary_db");
    expect(rf.status).toBe("present");
    expect(rf.text).toBe("postgres-18");
    const rfMissing = await store.readFact("does_not_exist");
    expect(rfMissing.status).toBe("absent");

    // lookup + pinned revision + verify
    const lu = await store.lookup(["primary_db", "missing_key"]);
    expect(lu.answer["primary_db"]).toBe("postgres-18");
    expect(lu.answer["missing_key"]).toBeNull();
    expect(lu.unresolved_keys).toEqual([]);

    const verTrue = await store.verify(
      [
        { key: "primary_db", equals: "postgres-18" },
        { key: "missing_key", exists: false },
      ],
      { revision: lu.revision },
    );
    expect(verTrue.answer).toBe(true);

    const verFalse = await store.verify([{ key: "primary_db", equals: "postgres-17" }]);
    expect(verFalse.answer).toBe(false);
    expect(verFalse.reason).toBe("counterexample");
    expect(verFalse.checks[0]?.["matched"]).toBe(false);

    // Wake and recall
    const wake = await store.wake({ query: "PgBouncer transaction pooling" });
    expect(wake.namespace).toBe("sdk-core");
    expect(wake.text).toContain("PgBouncer");

    const recall = await store.recall({ query: "PgBouncer", mode: "hybrid" });
    expect(recall.matches.length).toBeGreaterThanOrEqual(1);
    expect(recall.text).toContain("PgBouncer");

    // Zoom
    const z = await store.zoom(0, 2);
    expect(z.lo).toBe(0);
    expect(z.hi).toBe(2);
    expect(z.items.length).toBeGreaterThanOrEqual(1);

    // Stats, recordRead, usage, export
    await store.recordRead({ tool: "recall", returned: 1 });
    const stats = await store.stats();
    expect(stats.namespace).toBe("sdk-core");
    expect(stats.active_facts).toBe(1);
    expect(stats.source_count).toBe(3);

    const usage = await store.usage();
    expect(usage.namespaces.some((n) => n.namespace === "sdk-core")).toBe(true);

    const exported = await store.export();
    expect(exported).toHaveLength(3);
  });

  it("enforces CAS fact preconditions and stale revision errors with typed details", async () => {
    await using store = await openMemoryStore("sdk-cas");
    const first = await store.fact({ key: "leader", text: "node-a", ifAbsent: true });
    expect(first.seq).toBe(0);

    // ifAbsent conflict
    try {
      await store.fact({ key: "leader", text: "node-b", ifAbsent: true });
      expect.unreachable("expected conflict");
    } catch (err) {
      expect(err).toBeInstanceOf(TaskMemConflictError);
      if (err instanceof TaskMemConflictError) {
        expect(err._tag).toBe("TaskMemConflictError");
        expect(err.conflictDetail?.type).toBe("fact_precondition_failed");
        if (err.conflictDetail?.type === "fact_precondition_failed") {
          expect(err.conflictDetail.key).toBe("leader");
          expect(err.conflictDetail.current.seq).toBe(0);
        }
      }
    }

    // expectedSeq succeeds when matching and fails when stale
    const second = await store.fact({ key: "leader", text: "node-b", expectedSeq: 0 });
    expect(second.seq).toBe(1);

    await expect(
      store.fact({ key: "leader", text: "node-c", expectedSeq: 0 }),
    ).rejects.toBeInstanceOf(TaskMemConflictError);

    // Non-destructive append keeps historical revision readable; destructive fact edit expires it.
    const lu = await store.lookup(["leader"]);
    await store.fact({ key: "leader", text: "node-c" });
    const historical = await store.lookup(["leader"], { revision: lu.revision });
    expect(historical.answer["leader"]).toBe("node-b");

    await store.revise(second.seq, "node-b-rewritten");
    await expect(
      store.lookup(["leader"], { revision: lu.revision }),
    ).rejects.toBeInstanceOf(TaskMemStaleRevisionError);
  });

  it("handles concurrent async operations and throws TaskMemClosedError after close()", async () => {
    const dir = makeTempDir("taskmem-concurrent-");
    const dbPath = path.join(dir, "concurrent.sqlite3");

    const store = await openStore({ dbPath, namespace: "concurrent" });
    const receipts = await Promise.all(
      Array.from({ length: 12 }, (_, i) =>
        store.note({
          text: `Concurrent note number ${i} about module ${i % 3}`,
          kind: "observation",
        }),
      ),
    );
    const seqs = receipts.map((r) => r.seq).toSorted((a, b) => a - b);
    expect(seqs).toEqual([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]);

    await store.close();
    expect(store.isClosed).toBe(true);
    // Double-close is idempotent
    await store.close();

    await expect(store.stats()).rejects.toBeInstanceOf(TaskMemClosedError);
  });

  it("validates open modes and invalid native addon path", async () => {
    const dir = makeTempDir("taskmem-modes-");
    const missingDb = path.join(dir, "missing.sqlite3");

    await expect(
      openStore({ dbPath: missingDb, mode: "readWriteExisting" }),
    ).rejects.toBeInstanceOf(TaskMemNotFoundError);

    expect(() => loadNativeAddon(path.join(dir, "nonexistent.node"))).toThrow(
      TaskMemAddonLoadError,
    );
  });
});

describe("Mutations, multiscale summaries, metric index, and recall learning", () => {
  it("supports revise, redact, scrub, nap/merge/forgetSummary, consolidate, metric refresh, compact, and learnRecall", async () => {
    const dir = makeTempDir("taskmem-maint-");
    const dbPath = path.join(dir, "maint.sqlite3");

    await using store = await openStore({ dbPath, namespace: "maint" });

    // Write enough sources to trigger dyadic merge_due
    for (let i = 0; i < 8; i++) {
      await store.note({
        text: `Design milestone ${i}: component-${i} passes integration check.`,
        kind: "observation",
        source: `m/${i}`,
      });
    }

    const rev = await store.revise(0, "Design milestone 0 revised: component-0 verified.");
    expect(rev.changed).toBe(true);
    expect(rev.event.text).toBe("Design milestone 0 revised: component-0 verified.");

    const red = await store.redact(1);
    expect(red.redacted).toBe(true);

    const scrub = await store.scrub();
    expect(scrub).toBeDefined();

    // Nap & merge & forgetSummary
    const nap = await store.nap(4);
    expect(nap.pending).toBe(true);
    const task = nap.tasks[0];
    expect(task).toBeDefined();
    if (task) {
      const merged = await store.merge({
        lo: task.lo,
        hi: task.hi,
        summary: "Milestones summarized across verified components.",
        expectedDigest: task.expected_digest,
      });
      expect(merged.lo).toBe(task.lo);
      expect(merged.hi).toBe(task.hi);

      const forgot = await store.forgetSummary(task.lo, task.hi);
      expect(forgot.removed).toBe(1);
      expect(forgot.source_records_deleted).toBe(0);
    }

    // Metric & maintenance
    const consolidated = await store.consolidate({ k: 4, seed: 1, epochs: 2 });
    expect(consolidated).toBeDefined();

    const due = await store.metricRefreshDue({ maxPendingChanges: 1, maxDirtySeconds: 0 });
    expect(typeof due).toBe("boolean");

    const refreshed = await store.refreshMetricSnapshot({ maxPendingChanges: 1, maxDirtySeconds: 0 });
    expect(["not_due", "read_only", "superseded", "published"]).toContain(refreshed.outcome);

    const learned = await store.learnRecall({
      query: "component-3 integration check",
      relevantSeq: 3,
      observationId: "obs-1",
    });
    expect(learned).toBeDefined();

    const compacted = await store.compactVectors(false);
    expect(compacted).toBeDefined();

    const gc = await store.gcSidecars();
    expect(gc).toBeDefined();

    // Purge a separate namespace cleanly
    await using scratch = await openStore({ dbPath, namespace: "ephemeral" });
    await scratch.note({ text: "Temporary note" });
    const purged = await scratch.purgeNamespace("ephemeral");
    expect(purged).toBeDefined();
  });
});

describe("Live coordination: changes cursor and fenced leases", () => {
  it("tracks change cursors, acquires/renews/releases leases, fences stale epochs, and drops with handoff", async () => {
    await using store = await openMemoryStore("sdk-coord");

    const r1 = await store.note({ text: "Initial architecture decision", kind: "decision" });
    const r2 = await store.fact({ key: "build_status", text: "green" });

    const c1 = await store.changes({ sinceSeq: -1 });
    expect(c1.changes).toHaveLength(2);
    expect(c1.next_since_seq).toBe(r2.seq);

    const cFiltered = await store.changes({
      sinceSeq: r1.seq,
      kinds: ["fact"],
      pointersOnly: true,
    });
    expect(cFiltered.changes).toHaveLength(1);
    expect(cFiltered.changes[0]?.data.seq).toBe(r2.seq);

    // Leases
    const acq = await store.leaseAcquire({
      scope: "repo:taskmem:release",
      holder: "worker-a",
      ttlSecs: 60,
      metadata: { task: "sdk" },
    });
    expect(acq.acquired).toBe(true);
    expect(acq.lease.epoch).toBe(1);

    // Contention from worker-b returns acquired: false
    const contended = await store.leaseAcquire({
      scope: "repo:taskmem:release",
      holder: "worker-b",
      ttlSecs: 60,
    });
    expect(contended.acquired).toBe(false);
    expect(contended.lease.holder).toBe("worker-a");

    // Renew with valid epoch succeeds
    const renewed = await store.leaseRenew({
      scope: "repo:taskmem:release",
      holder: "worker-a",
      epoch: acq.lease.epoch,
      ttlSecs: 120,
    });
    expect(renewed.renewed).toBe(true);

    // Renew with wrong epoch triggers conflict (lease_fenced)
    try {
      await store.leaseRenew({
        scope: "repo:taskmem:release",
        holder: "worker-a",
        epoch: 999,
        ttlSecs: 60,
      });
      expect.unreachable("expected lease fence conflict");
    } catch (err) {
      expect(err).toBeInstanceOf(TaskMemConflictError);
      if (err instanceof TaskMemConflictError) {
        expect(err.conflictDetail?.type).toBe("lease_fenced");
      }
    }

    const status = await store.leaseStatus({ holder: "worker-a" });
    expect(status.leases).toHaveLength(1);

    // Release
    const rel = await store.leaseRelease({
      scope: "repo:taskmem:release",
      holder: "worker-a",
      epoch: acq.lease.epoch,
    });
    expect(rel.released).toBe(true);

    // Acquire another lease and drop with handoff note
    await store.leaseAcquire({ scope: "file:sdk", holder: "worker-b", ttlSecs: 60 });
    const dropped = await store.leaseDrop({
      holder: "worker-b",
      handoff: "Completed SDK verification; ready for review.",
      source: "worker-b/handoff",
      idempotencyKey: "drop-1",
    });
    expect(dropped.released).toHaveLength(1);
    expect(dropped.handoff?.event.text).toContain("Completed SDK verification");
  });
});

describe("Finite theory, stored models, scoped profiles, attached threads, and backups/archives", () => {
  it("runs finite theory and full stored model lifecycle", async () => {
    const cat = await theoryCatalog();
    expect(cat.families).toEqual(expect.arrayContaining(["register", "machine", "temporal"]));

    const plan = await theoryRun({
      family: "register",
      operation: "plan",
      arguments: {
        family: "folded",
        rho: "1/4",
        epsilon: "13/32",
        stride: 2,
        horizon: 8,
      },
    });
    expect(plan["state_count"]).toBe(62);

    await using store = await openMemoryStore("sdk-models");
    const created = await store.modelCreate({
      name: "deploy-counter",
      family: "register",
      specification: {
        family: "folded",
        rho: "1/4",
        epsilon: "13/32",
        stride: 2,
        horizon: 8,
      },
    });
    expect(created).toBeDefined();

    const list = await store.modelList();
    expect(list.models.some((m) => m.name === "deploy-counter")).toBe(true);

    const adv1 = await store.modelAdvance({
      name: "deploy-counter",
      expectedVersion: 0,
      event: 1,
    });
    expect(adv1["version"]).toBe(1);

    // Wrong expectedVersion throws conflict
    await expect(
      store.modelAdvance({ name: "deploy-counter", expectedVersion: 0, event: 0 }),
    ).rejects.toBeInstanceOf(TaskMemConflictError);

    const advBatch = await store.modelAdvanceBatch({
      name: "deploy-counter",
      expectedVersion: 1,
      events: [0, 1],
    });
    expect(advBatch["version"]).toBe(3);

    const state = await store.modelRead("deploy-counter", 1);
    expect(state["family"]).toBe("register");
    expect(state["payload_bits"]).toBe(6);
  });

  it("interprets and reads scoped user profiles", async () => {
    await using store = await openMemoryStore("sdk-profile", { profileOwner: "owner-1" });
    const initial = await store.profile("repo/demo");
    expect(initial.commit).toBe("unspecified");
    expect(initial.push).toBe("unspecified");

    const turn1 = await store.interpret({
      repository: "repo/demo",
      conversation: "conv-1",
      turnId: "turn-1",
      text: "You may commit in this repository.",
      source: "direct",
      known: ["repo/demo"],
    });
    expect(turn1.duplicate).toBe(false);
    expect(turn1.profile.commit).toBe("granted");

    const turn2 = await store.interpret({
      repository: "repo/demo",
      conversation: "conv-1",
      turnId: "turn-2",
      text: "Never push in this repository.",
      source: "direct",
      known: ["repo/demo"],
    });
    expect(turn2.duplicate).toBe(false);
    expect(turn2.profile.commit).toBe("granted");
    expect(turn2.profile.push).toBe("denied");

    const profile = await store.profile("repo/demo");
    expect(profile.commit).toBe("granted");
    expect(profile.push).toBe("denied");
  });

  it("attaches and queries an lcode thread through a custom lcodeProgram", async () => {
    if (process.platform === "win32") return;
    const dir = makeTempDir("taskmem-attached-");
    const repoDir = path.join(dir, "repo");
    const git = spawnSync("git", ["init", "--quiet", repoDir], { encoding: "utf8" });
    expect(git.status).toBe(0);
    const canonicalRepo = realpathSync(repoDir);

    const threadId = "sdk-synthetic-thread";
    const fixturePath = path.join(canonicalRepo, "fixture.jsonl");
    writeFileSync(
      fixturePath,
      [
        JSON.stringify({ format: "lcode-messages-v1", thread: threadId, workspace: canonicalRepo }),
        JSON.stringify({ id: "msg-1", kind: "user_message", text: "Check synthetic cobalt metric." }),
        JSON.stringify({ id: "msg-2", kind: "assistant_message", text: "Observed cobalt latency at 4ms." }),
      ].join("\n") + "\n",
      "utf8",
    );

    const fakeLcode = path.join(dir, "fake-lcode");
    writeFileSync(
      fakeLcode,
      `#!/bin/sh\n[ "$1 $2 $3" = "read ${threadId} --messages" ] || exit 1\ncat "${fixturePath}"\n`,
      "utf8",
    );
    chmodSync(fakeLcode, 0o755);

    const dbPath = path.join(dir, "attached.sqlite3");
    await using store = await openStore({ dbPath, namespace: "sdk-attached" });

    const attached = await store.attachLcode({
      workspace: canonicalRepo,
      threadId,
      granularity: "messages",
      lcodeProgram: fakeLcode,
    });
    expect(attached.thread_id).toBe(threadId);
    expect(attached.granularity).toBe("messages");
    expect(await store.attachedThreads()).toContain(threadId);

    const status = await store.taskStatus({
      threadId,
      query: "cobalt",
      lcodeProgram: fakeLcode,
    });
    expect(String(status["text"] ?? "")).toContain("cobalt");

    const source = await store.readTaskSource({
      threadId,
      itemId: "msg-2",
      offset: 0,
      budgetChars: 16,
      lcodeProgram: fakeLcode,
    });
    expect(source.text).toContain("Observed cobalt");

    const checked = await store.recordTaskCheck({
      threadId,
      itemId: "msg-2",
      progress: "Observed cobalt latency at 4ms.",
      lcodeProgram: fakeLcode,
    });
    expect(checked).toBeDefined();

    const detached = await store.detachLcode(threadId);
    expect(detached.detached).toBe(true);
    expect(await store.attachedThreads()).not.toContain(threadId);
  });

  it("supports backups, restore, logical archives, and workspace/version helpers", async () => {
    const dir = makeTempDir("taskmem-backup-");
    const dbPath = path.join(dir, "main.sqlite3");
    const bak1Dir = path.join(dir, "bak-instance");
    const bak2Dir = path.join(dir, "bak-static");
    const restoreDir = path.join(dir, "restored");
    const archivePath = path.join(dir, "export.tmarchive");
    const importedDb = path.join(dir, "imported.sqlite3");

    await using store = await openStore({ dbPath, namespace: "bak-ns" });
    await store.fact({ key: "release", text: "2.1.2" });

    // Instance backup works on both file-backed and in-memory stores
    const instBak = await store.backup(bak1Dir);
    expect(instBak.manifest_sha256).toMatch(/^[0-9a-f]{64}$/);

    await using memStore = await openMemoryStore("mem-bak");
    await memStore.fact({ key: "in_mem", text: "backed-up" });
    const memBak = await memStore.backup(path.join(dir, "bak-memory"));
    expect(memBak.manifest_sha256).toMatch(/^[0-9a-f]{64}$/);

    // Logical archive export & import into a brand-new SQLite database
    await store.exportArchive(archivePath);
    await using target = await openStore({ dbPath: importedDb, namespace: "bak-ns" });
    await target.importArchive(archivePath);
    expect((await target.lookup(["release"])).answer["release"]).toBe("2.1.2");
    await target.close();
    await store.close();

    // Static backup + checksum-verified restore
    const staticBak = await backupDatabase(dbPath, bak2Dir);
    await restoreBackup({
      backupDir: bak2Dir,
      destDir: restoreDir,
      manifestSha256: staticBak.manifest_sha256,
    });

    await using restored = await openStore({
      dbPath: path.join(restoreDir, "taskmem.sqlite3"),
      namespace: "bak-ns",
    });
    expect((await restored.lookup(["release"])).answer["release"]).toBe("2.1.2");

    // Workspace & version helpers
    expect(nativeVersion()).toMatch(/^\d+\.\d+\.\d+/);
    const sdkDir = path.resolve(import.meta.dirname, "..");
    const root = await gitRoot(sdkDir);
    expect(root).toBeTruthy();
    const ns = namespaceForRoot(root!);
    expect(ns).toMatch(/^git-[0-9a-f]{64}$/);
    const ws = await resolveWorkspaceNamespace(sdkDir);
    expect(ws.namespace).toBe(ns);

    // Invalid operation error mapping check via invalid argument
    await expect(restored.zoom(5, 1)).rejects.toBeInstanceOf(TaskMemInvalidError);
  });
});
