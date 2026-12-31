# `@lucasacoutinho/taskmem`

In-process Node-API (`napi-rs`) TypeScript SDK for [TaskMem](https://github.com/lucasacoutinho/taskmem) — local, source-preserving, multiscale memory for coding agents and desktop/server applications.

- **True in-process Rust execution:** Calls directly into `taskmem::service::Store` (SQLite, FTS5, `RecallCache`, Verus/Anneal kernels) on the libuv worker thread pool — sub-millisecond reads, zero child processes, zero stdio pools.
- **Clean cross-platform distribution:** Prebuilt `.node` addons are published as platform `optionalDependencies` (`linux-x64-gnu`, `linux-x64-musl`, `linux-arm64-gnu`, `darwin-arm64`, `win32-x64-msvc`) and work across Node.js 22+, Bun, and Electron (including `app.asar.unpacked`).
- **Embedded MCP stdio server (`taskmem-mcp`):** `mcpLaunchConfig()` spawns TaskMem's verified Rust `rmcp` MCP server directly from the bundled `.node` addon — apps like `lbot` no longer need to download, checksum, or ship a separate `taskmem` CLI binary.
- **Zero runtime dependencies + optional Effect v4 subpath (`@lucasacoutinho/taskmem/effect`):** Plain Promise API at the root export; native `Context.Service` / `Layer` / tagged errors under `./effect`.
- **Full catalog parity:** Core memory, multiscale summaries, CAS facts, change cursors, fenced leases, finite models/theory, scoped profiles, attached `lcode` threads, and verified backups/archives.

## Install

```sh
pnpm add @lucasacoutinho/taskmem
```

## Quickstart

```ts
import { openStore, TaskMemConflictError } from "@lucasacoutinho/taskmem";

await using store = await openStore({
  dbPath: "/path/to/memory.sqlite3",
  namespace: "my-space",
});

await store.note({
  text: "Chose single-writer WAL mode for space isolation.",
  kind: "decision",
  source: "arch/memory",
});

const fact = await store.fact({
  key: "deployed_commit",
  text: "abc1234",
  ifAbsent: true,
});

const wake = await store.wake({ query: "WAL space isolation" });
const recalled = await store.recall({ query: "single-writer", limit: 5 });

try {
  await store.fact({ key: "deployed_commit", text: "def5678", expectedSeq: 999 });
} catch (err) {
  if (err instanceof TaskMemConflictError) {
    console.log(err.conflictDetail); // { type: "fact_precondition_failed", current: { seq, revision }, ... }
  }
}
```

## Multi-Space Embedding (`createStorePool`) & Agent MCP Server (`mcpLaunchConfig`)

```ts
import { createStorePool, mcpLaunchConfig } from "@lucasacoutinho/taskmem";

await using pool = createStorePool({ maxStores: 32, idleTimeoutMs: 5 * 60_000 });

await pool.withStore(
  "space-1",
  () => ({ dbPath: "/data/spaces/space-1/memory.sqlite3", namespace: "space-1" }),
  (store) => store.wake({ query: "recent decisions" }),
);

// Suspend & close SQLite handle cleanly before taking a backup or deleting a Space:
const resume = await pool.suspend("space-1");
try {
  // backup or delete space-1 files safely
} finally {
  resume();
}

// Spawn TaskMem's Rust rmcp MCP server for a bot session using the bundled N-API addon:
const mcp = mcpLaunchConfig({
  dbPath: "/data/spaces/space-1/memory.sqlite3",
  namespace: "space-1",
  tools: "core,coordination",
});
// -> { command: process.execPath, args: [".../taskmem-mcp.js", "--db", ..., "--tools", "core,coordination"], env? }
```

## Effect v4 Subpath (`@lucasacoutinho/taskmem/effect`)

```ts
import * as Effect from "effect/Effect";
import { TaskMem, TaskMemLive } from "@lucasacoutinho/taskmem/effect";

const program = Effect.gen(function* () {
  const mem = yield* TaskMem;
  yield* mem.note({ text: "Shipped v2.1.2", kind: "decision" });
  return yield* mem.wake({ query: "v2.1.2" });
}).pipe(
  Effect.catchTag("TaskMemConflictError", (err) => Effect.logWarning(err.message)),
  Effect.provide(TaskMemLive({ dbPath: ":memory:", namespace: "demo" })),
);
```

## Local Development (from this repository)

```sh
cd sdk/ts
pnpm install
pnpm build:native
pnpm typecheck
pnpm build
pnpm test
```
