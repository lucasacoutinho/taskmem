import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { afterEach, describe, expect, it } from "vitest";
import {
  TaskMemClosedError,
  backupDatabase,
  createStorePool,
  openStore,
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

describe("createStorePool", () => {
  it("isolates multiple spaces across separate SQLite files and reuses warm handles", async () => {
    const dir = makeTempDir("taskmem-pool-iso-");
    const dbA = path.join(dir, "space-a.sqlite3");
    const dbB = path.join(dir, "space-b.sqlite3");

    await using pool = createStorePool({ maxStores: 4, idleTimeoutMs: 60_000 });

    await pool.withStore(
      "space-a",
      () => ({ dbPath: dbA, namespace: "space-a" }),
      async (store) => {
        await store.fact({ key: "owner", text: "alice" });
      },
    );

    await pool.withStore(
      "space-b",
      () => ({ dbPath: dbB, namespace: "space-b" }),
      async (store) => {
        await store.fact({ key: "owner", text: "bob" });
      },
    );

    expect(pool.activeKeys().toSorted()).toEqual(["space-a", "space-b"]);

    const aVal = await pool.withStore(
      "space-a",
      () => ({ dbPath: dbA, namespace: "space-a" }),
      async (store) => (await store.lookup(["owner"])).answer["owner"],
    );
    const bVal = await pool.withStore(
      "space-b",
      () => ({ dbPath: dbB, namespace: "space-b" }),
      async (store) => (await store.lookup(["owner"])).answer["owner"],
    );

    expect(aVal).toBe("alice");
    expect(bVal).toBe("bob");
  });

  it("evicts the least-recently-used idle store when maxStores is exceeded", async () => {
    const dir = makeTempDir("taskmem-pool-lru-");
    const opts = (name: string) => ({
      dbPath: path.join(dir, `${name}.sqlite3`),
      namespace: name,
    });

    await using pool = createStorePool({ maxStores: 2, idleTimeoutMs: 60_000 });

    await pool.withStore("s1", () => opts("s1"), (s) => s.fact({ key: "k", text: "v1" }));
    await new Promise((r) => setTimeout(r, 10));
    await pool.withStore("s2", () => opts("s2"), (s) => s.fact({ key: "k", text: "v2" }));
    await new Promise((r) => setTimeout(r, 10));
    // Touch s1 so s2 becomes the oldest idle entry.
    await pool.withStore("s1", () => opts("s1"), (s) => s.stats());
    await new Promise((r) => setTimeout(r, 10));
    await pool.withStore("s3", () => opts("s3"), (s) => s.fact({ key: "k", text: "v3" }));

    expect(pool.activeKeys().toSorted()).toEqual(["s1", "s3"]);

    // Reopening evicted s2 preserves persisted state cleanly.
    const v2 = await pool.withStore(
      "s2",
      () => opts("s2"),
      async (s) => (await s.lookup(["k"])).answer["k"],
    );
    expect(v2).toBe("v2");
  });

  it("reaps idle stores automatically after idleTimeoutMs", async () => {
    const dir = makeTempDir("taskmem-pool-idle-");
    const dbPath = path.join(dir, "idle.sqlite3");

    await using pool = createStorePool({ maxStores: 4, idleTimeoutMs: 40 });
    await pool.withStore(
      "idle",
      () => ({ dbPath, namespace: "idle" }),
      (s) => s.fact({ key: "persisted", text: "yes" }),
    );
    expect(pool.activeKeys()).toEqual(["idle"]);

    await new Promise((r) => setTimeout(r, 120));
    expect(pool.activeKeys()).toEqual([]);

    const read = await pool.withStore(
      "idle",
      () => ({ dbPath, namespace: "idle" }),
      async (s) => (await s.lookup(["persisted"])).answer["persisted"],
    );
    expect(read).toBe("yes");
  });

  it("drains in-flight work, holds new callers during suspend, and allows clean backup", async () => {
    const dir = makeTempDir("taskmem-pool-suspend-");
    const dbPath = path.join(dir, "space.sqlite3");
    const backupDir = path.join(dir, "backup");
    const order: string[] = [];

    await using pool = createStorePool({ maxStores: 4, idleTimeoutMs: 60_000 });

    let releaseFirst!: () => void;
    const firstEntered = new Promise<void>((resolve) => {
      releaseFirst = resolve;
    });
    let unblockFirst!: () => void;
    const firstGate = new Promise<void>((resolve) => {
      unblockFirst = resolve;
    });

    const firstOp = pool.withStore(
      "space",
      () => ({ dbPath, namespace: "space" }),
      async (store) => {
        await store.fact({ key: "phase", text: "before-suspend" });
        order.push("first-entered");
        releaseFirst();
        await firstGate;
        order.push("first-done");
      },
    );

    await firstEntered;

    let suspendResolved = false;
    const suspendPromise = pool.suspend("space").then((resume) => {
      suspendResolved = true;
      order.push("suspended");
      return resume;
    });

    // While firstOp is in flight, suspend must wait.
    await new Promise((r) => setTimeout(r, 25));
    expect(suspendResolved).toBe(false);

    // Queue a second caller while suspended; it must wait until resume().
    let secondRan = false;
    const secondOp = pool.withStore(
      "space",
      () => ({ dbPath, namespace: "space" }),
      async (store) => {
        secondRan = true;
        order.push("second-ran");
        return store.fact({ key: "phase", text: "after-resume" });
      },
    );

    unblockFirst();
    await firstOp;
    const resume1 = await suspendPromise;
    expect(suspendResolved).toBe(true);
    expect(pool.activeKeys()).toEqual([]);
    expect(secondRan).toBe(false);

    // Nested suspension keeps the barrier held until every resume runs.
    const resume2 = await pool.suspend("space");

    // Take an offline/quiesced backup while suspended.
    const backup = await backupDatabase(dbPath, backupDir);
    expect(backup.manifest_sha256).toMatch(/^[0-9a-f]{64}$/);

    // First resume alone must not release the nested barrier (and calling twice is idempotent).
    resume1();
    resume1();
    await new Promise((r) => setTimeout(r, 25));
    expect(secondRan).toBe(false);

    // Second resume unblocks the queued caller.
    resume2();
    const receipt = await secondOp;
    expect(receipt.event.text).toBe("after-resume");
    expect(order).toEqual(["first-entered", "first-done", "suspended", "second-ran"]);
  });

  it("supports forget, option changes, and rejects calls after close", async () => {
    const dir = makeTempDir("taskmem-pool-close-");
    const db1 = path.join(dir, "db1.sqlite3");
    const db2 = path.join(dir, "db2.sqlite3");

    const pool = createStorePool({ maxStores: 4, idleTimeoutMs: 60_000 });
    await pool.withStore(
      "k",
      () => ({ dbPath: db1, namespace: "ns1" }),
      (s) => s.fact({ key: "origin", text: "db1" }),
    );

    // Swapping dbPath for the same pool key cleanly closes and reopens against db2.
    await pool.withStore(
      "k",
      () => ({ dbPath: db2, namespace: "ns2" }),
      (s) => s.fact({ key: "origin", text: "db2" }),
    );

    await pool.forget("k");
    expect(pool.activeKeys()).toEqual([]);

    await pool.close();
    await expect(
      pool.withStore("k", () => ({ dbPath: db2, namespace: "ns2" }), (s) => s.stats()),
    ).rejects.toBeInstanceOf(TaskMemClosedError);
    await expect(pool.suspend("k")).rejects.toBeInstanceOf(TaskMemClosedError);

    // Verify db1 and db2 both persisted independently.
    await using s1 = await openStore({ dbPath: db1, namespace: "ns1" });
    await using s2 = await openStore({ dbPath: db2, namespace: "ns2" });
    expect((await s1.lookup(["origin"])).answer["origin"]).toBe("db1");
    expect((await s2.lookup(["origin"])).answer["origin"]).toBe("db2");
  });
});
