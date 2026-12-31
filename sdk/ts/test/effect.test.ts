import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import * as Context from "effect/Context";
import * as Effect from "effect/Effect";
import { afterEach, describe, expect, it } from "vitest";
import {
  TaskMem,
  TaskMemLive,
  TaskMemMemoryLive,
  TaskMemPoolLive,
  TaskMemPoolService,
  backupDatabaseEffect,
  gitRootEffect,
  resolveWorkspaceNamespaceEffect,
  restoreBackupEffect,
  theoryCatalogEffect,
  theoryRunEffect,
} from "../src/effect/index.ts";
import { openStore } from "../src/index.ts";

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

describe("@lucasacoutinho/taskmem/effect", () => {
  it("runs core operations through TaskMemMemoryLive and catches tagged conflicts with catchTag", async () => {
    const program = Effect.gen(function* () {
      const mem = yield* Effect.service(TaskMem);
      const created = yield* mem.fact({
        key: "release_channel",
        text: "stable",
        source: "effect-test",
        ifAbsent: true,
      });
      expect(created.seq).toBe(0);

      // Trigger a CAS precondition conflict and recover cleanly with Effect.catchTag.
      const conflictTag = yield* mem
        .fact({
          key: "release_channel",
          text: "canary",
          ifAbsent: true,
        })
        .pipe(
          Effect.as("unexpected-success" as const),
          Effect.catchTag("TaskMemConflictError", (err) => {
            expect(err.conflictDetail?.type).toBe("fact_precondition_failed");
            if (err.conflictDetail?.type === "fact_precondition_failed") {
              expect(err.conflictDetail.key).toBe("release_channel");
              expect(err.conflictDetail.current.seq).toBe(0);
            }
            return Effect.succeed(err._tag);
          }),
        );
      expect(conflictTag).toBe("TaskMemConflictError");

      const invalidTag = yield* mem.modelRead("nonexistent-model").pipe(
        Effect.as("unexpected-success" as const),
        Effect.catchTag("TaskMemInvalidError", (err) => Effect.succeed(err._tag)),
      );
      expect(invalidTag).toBe("TaskMemInvalidError");

      const wake = yield* mem.wake({ query: "release channel" });
      expect(wake.text).toContain("stable");

      const verified = yield* mem.verify([{ key: "release_channel", equals: "stable" }]);
      expect(verified.answer).toBe(true);

      return yield* mem.stats();
    }).pipe(Effect.provide(TaskMemMemoryLive("fx-mem")));

    const stats = await Effect.runPromise(program);
    expect(stats.namespace).toBe("fx-mem");
    expect(stats.active_facts).toBe(1);
  });

  it("closes the underlying TaskMemStore automatically when TaskMemLive scope exits", async () => {
    const dir = makeTempDir("taskmem-fx-live-");
    const dbPath = path.join(dir, "fx.sqlite3");

    let capturedIsClosed: (() => boolean) | undefined;

    const program = Effect.gen(function* () {
      const mem = yield* Effect.service(TaskMem);
      capturedIsClosed = mem.isClosed;
      expect(mem.isClosed()).toBe(false);
      yield* mem.fact({ key: "status", text: "persisted-by-effect" });
    }).pipe(Effect.provide(TaskMemLive({ dbPath, namespace: "fx-file" })));

    await Effect.runPromise(program);
    expect(capturedIsClosed?.()).toBe(true);

    await using verifyStore = await openStore({ dbPath, namespace: "fx-file" });
    expect((await verifyStore.lookup(["status"])).answer["status"]).toBe("persisted-by-effect");
  });

  it("preserves ambient Effect Context services inside TaskMemPoolService.withStore and supports suspend", async () => {
    class Prefix extends Context.Service<Prefix, string>()("test/Prefix") {}

    const dir = makeTempDir("taskmem-fx-pool-");
    const dbPath = path.join(dir, "pool-fx.sqlite3");

    const program = Effect.gen(function* () {
      const pool = yield* Effect.service(TaskMemPoolService);
      const written = yield* pool.withStore(
        "space-1",
        () => ({ dbPath, namespace: "space-1" }),
        (client) =>
          Effect.gen(function* () {
            const prefix = yield* Effect.service(Prefix);
            return yield* client.fact({ key: "greeting", text: `${prefix}:hello` });
          }),
      );
      expect(written.event.text).toBe("lbot:hello");
      expect(pool.activeKeys()).toEqual(["space-1"]);

      const resume = yield* pool.suspend("space-1");
      expect(pool.activeKeys()).toEqual([]);
      yield* resume;

      return yield* pool.withStore(
        "space-1",
        () => ({ dbPath, namespace: "space-1" }),
        (client) => client.lookup(["greeting"]),
      );
    }).pipe(
      Effect.provideService(Prefix, "lbot"),
      Effect.provide(TaskMemPoolLive({ maxStores: 4, idleTimeoutMs: 30_000 })),
    );

    const lookup = await Effect.runPromise(program);
    expect(lookup.answer["greeting"]).toBe("lbot:hello");
  });

  it("exposes static Effect helpers for theory, backup/restore, and workspace resolution", async () => {
    const dir = makeTempDir("taskmem-fx-static-");
    const dbPath = path.join(dir, "src.sqlite3");
    const backupDir = path.join(dir, "bak");
    const restoreDir = path.join(dir, "restored");

    await using store = await openStore({ dbPath, namespace: "static-fx" });
    await store.fact({ key: "check", text: "ok" });
    await store.close();

    const program = Effect.gen(function* () {
      const catalog = yield* theoryCatalogEffect();
      expect(catalog.families).toContain("register");

      const run = yield* theoryRunEffect({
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
      expect(run["state_count"]).toBe(62);

      const bak = yield* backupDatabaseEffect(dbPath, backupDir);
      expect(bak.manifest_sha256).toMatch(/^[0-9a-f]{64}$/);

      yield* restoreBackupEffect({
        backupDir,
        destDir: restoreDir,
        manifestSha256: bak.manifest_sha256,
      });

      const repoRoot = yield* gitRootEffect(path.resolve(import.meta.dirname, ".."));
      expect(repoRoot).toBeTruthy();

      const ws = yield* resolveWorkspaceNamespaceEffect(path.resolve(import.meta.dirname, ".."));
      expect(ws.namespace).toMatch(/^git-[0-9a-f]{64}$/);
      return ws.namespace;
    });

    const ns = await Effect.runPromise(program);
    expect(ns).toBeTruthy();

    await using restored = await openStore({
      dbPath: path.join(restoreDir, "taskmem.sqlite3"),
      namespace: "static-fx",
    });
    expect((await restored.lookup(["check"])).answer["check"]).toBe("ok");
  });
});
