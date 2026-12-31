# Changes

## 2.2.1 (30 December 2026)

- Linux musl N-API release packaging: build and smoke-test `taskmem.linux-x64-musl.node` inside an Alpine 3.21 container with native musl `libgcc` and inline `readelf`/Node verification so all five platform `optionalDependencies` publish cleanly to npm via OIDC Trusted Publishing (`--provenance`).
- Cross-platform binary discovery path semantics: `taskMemBinaryCandidates` now uses `path.win32` / `path.posix` matching the requested target `platform`, ensuring deterministic Windows and Unix candidate resolution.

## 2.2.0 (30 December 2026)

- Native Node-API (`napi-rs` v3) crate (`crates/taskmem-napi`): exposes `taskmem::service::Store`, static theory/backup/workspace helpers, and blocking `rmcp` stdio MCP hosting (`taskmem::mcp::serve_stdio_blocking`) to JavaScript runtimes on the libuv worker pool without spawning child processes.
- TypeScript SDK (`@lucasacoutinho/taskmem`, `sdk/ts/`): zero-dependency ESM package with full 40+ operation parity (core memory, multiscale summaries, CAS facts, live `changes` and fenced `lease*` coordination, finite theory and stored models, scoped profiles, attached `lcode` threads, and verified backups/archives), discriminated tagged error classes, and cross-platform prebuilt `.node` `optionalDependencies` (`linux-x64-gnu`, `linux-x64-musl`, `linux-arm64-gnu`, `darwin-arm64`, `win32-x64-msvc`) for Node.js 22+, Bun, and Electron.
- Multi-space store pooling and embedded MCP server (`createStorePool`, `@lucasacoutinho/taskmem/mcp`, `taskmem-mcp`): provides LRU idle eviction and nested-safe `suspend()` drain/close/resume barriers for multi-tenant apps, plus an embedded `taskmem-mcp` entrypoint and `mcpLaunchConfig()` helper backed by the bundled N-API addon so host apps do not need separate `taskmem` CLI binary staging.
- Optional Effect v4 subpath (`@lucasacoutinho/taskmem/effect`): exports `TaskMem`, `TaskMemLive`, `TaskMemMemoryLive`, `TaskMemPoolService`, `TaskMemPoolLive`, and typed `TaskMemTaggedError` recovery via `Effect.catchTag`.
- CI and Release automation: added cross-platform `sdk-ts` CI verification (`ubuntu-latest`, `macos-latest`, `windows-latest`), lockstep tag/version checks across crates and all six npm manifests, cross-target N-API release builds, and npm OIDC trusted publishing (`--provenance`).

## 2.1.2 (28 December 2026)

- Queried `wake` summary reservation: reserve the bounded multiscale summary share in `wake` before packing ranked query matches (and check remaining full budget before entering the summary loop), so queried wakes surface covering summaries alongside ranked evidence on both backlogged and caught-up namespaces.
- CLI Git-checkout namespace binding: added `--workspace PATH` (and `TASKMEM_WORKSPACE`) to the `taskmem` CLI and automatically resolve non-temporary Git checkouts to their `git-<sha256>` repository namespace when opening the default home store without `--namespace`, preventing silent writes into `default`.
- Compact default `wake` budget: lowered the default `wake` `budget_chars` from `8000` to `6000` (matching `recall`) across MCP and CLI so serialized MCP `wake` responses stay under ~8 KB inline host limits without altering response schemas.
- Tighter auto-capture deduplication and cap: lowered `HANDOFF_MAX` from `1500` to `800` characters, widened `has_recent_deliberate_note` from `±120s` to `[-600s, +120s]` across all six deliberate event kinds (including `error` and `procedure`), and applied deliberate-note deduplication to standalone `Stop`/`afterAgentResponse` hooks as well as `lcode-replies`.

## 2.1.1 (21 December 2026)

- Recall latency and `RecallCache` memory cliff: added borrowing tokenization (`split_words_folded`) and reusable-scratch exact embedding (`embed_folded_for_version`), replaced per-document `HashSet<String>` and duplicate body strings in `RecallCache` with namespace-interned `term_ids`, and raised the cache ceiling from `16 MiB` to `64 MiB` (cutting warm MCP `hybrid` recall on 1,300–1,600 event namespaces from ~225–275 ms to ~2–3 ms and cold CLI `hybrid` recall 3–4×).
- Out-of-corpus `hybrid` abstention: switched `hybrid` candidate ranking to two-phase scoring so queries with zero lexical, FTS5, or explicit vector-override matches return `[]` instead of hash-collision filler while preserving vector overrides and frozen replay fixtures.
- Multiscale `wake` summary reservation: when an eligible older summary exists and the unsummarized leaf tail exceeds 8 events, `wake` reserves a bounded share of remaining budget so covering summaries remain visible alongside recent leaves.
- `active_count` drift detection and self-healing: metric snapshot publication reconciles drifted `namespace_state.active_count` inside the publish transaction, and `stats` checks `active_count` against eligible sources before reporting `index_status: "fresh"`.
- MCP ergonomics and explicit harness workspace binding: accepted backward-compatible MCP argument aliases (`fact.value`, `note.content`/`body`/`summary`, `lookup.key`, `zoom.seq`) without altering the frozen `mcp-catalog.json` schema, and added `TASKMEM_WORKSPACE` and `taskmem-harness mcp --workspace PATH` so hosts that launch MCP servers outside the repository checkout can bind the workspace explicitly.

## 2.1.0 (13 December 2026)

- Conditional keyed facts (CAS) (#8): added `Store::note_if`, CLI `fact --expected-seq/--expected-revision/--if-absent`, and MCP `fact` preconditions checked inside the admission transaction. Mismatches return a typed `Conflict` with structured `{type:"fact_precondition_failed", key, expected, current}` detail without leaking stored values into the error message; `idempotency_key` replay runs before precondition checks.
- Change cursor (`changes`) and MCP Events extension (SEP-3415) (#8): added cursor-paginated `changes(since_seq, kinds, keys, limit, pointers_only)` on Rust, CLI, and MCP. Opting in with `--tools core,coordination` or `--tools full,coordination` (on both `taskmem mcp` and `taskmem-harness mcp`) keeps the default 8-tool catalog unchanged, advertises `capabilities.extensions["io.modelcontextprotocol/events"]`, and serves `events/list`, `events/poll`, and `events/stream` (`taskmem.fact.admitted`, `taskmem.note.admitted`) with untrusted pointer payloads.
- Ephemeral fenced leases and atomic handoff drop (#8): added lazy v5 → v6 migration creating `coordination_leases` on first lease write (excluded from FTS5, `wake`, `nap`/`merge`, and logical archives), exposing `lease_acquire`, `lease_renew`, `lease_release`, `lease_status`, and `lease_drop` (atomic release of all holder leases plus optional tagged `handoff` note).
- Formal and simulation verification (#8): added Verus-verified precondition and lease-epoch state machine in `crates/taskmem-core/src/coordination.rs` (244 verified, 0 errors), deterministic `coordination_lifecycle` in `crates/taskmem-tear-host`, and coverage-guided coordination properties in `crates/taskmem-ephyra`.
- Windows CLI stack safety (#8): split clap's derived `Command` enum into six flattened subcommand groups so unoptimized debug CLI binaries stay well below Windows's 1 MiB default main-thread stack.

## 2.0.1 (12 December 2026)

- Windows CLI help and diagnostics: normalize CRLF line endings when reading embedded `src/cli/help.txt`, so `--help` and syntax diagnostics work identically on Windows checkouts with `autocrlf=true`.
- Windows concurrent read-count marker cleanup: treat Windows `ERROR_ACCESS_DENIED` (`DELETE_PENDING`) alongside `NotFound` when racing concurrent `.live`, `.pending`, and `.request` marker removal in `src/service/read_counts.rs`.
- Harness Git root detection timeout: raised `GIT_TIMEOUT` in `src/harness/attached.rs` from 3s to 15s so cold or contended `git rev-parse` invocations (such as macOS `xcrun` shims under parallel load) do not fall back to outside-checkout mode.
- Cross-platform test portability: forward `TMPDIR` in `tests/rust_harness.rs`, set `USERPROFILE` and compare canonical paths in `tests/rust_cli.rs`, force UTF-8 stdout for Python Unicode oracle checks in `tests/rust_features_metric.rs`, and widen the recovery watchdog in `tests/recovery/driver.rs` for busy-timeout contention on loaded macOS runners.

## 2.0.0 (12 December 2026)

- Breaking: removed the standalone `manuscript/` Lean 4 proof project and the legacy `export-theory`, `build-register`, and `build-profile` CLI commands. Rust executes every register, profile, and finite-theory kernel natively. Formal verification now lives in the four-layer Rust stack: Google Anneal (`crates/taskmem-scalar`, `proofs/anneal`), Verus (`crates/taskmem-core`), Ephyra (`crates/taskmem-ephyra`), and Tear (`crates/taskmem-tear-host`). The paper PDF and LaTeX source remain under `manuscript/paper/`.
- Clockless register and grounding additions: added the Verus-verified packed folded clockless register (`crates/taskmem-core/src/folded.rs`, `pair_codec.rs`, `src/math/register/folded.rs`), updated selection certificates and grounding evaluations (`tests/grounding.rs`, `tests/theory_extensions.rs`), and updated `manuscript/paper/causal_memory.pdf`.
- Typestate and structural cleanup: moved the two-half arena commit protocol (`src/storage/arena.rs`), atomic sidecar staging (`src/storage/io/filesystem.rs`), backup/restore verification-to-publish staging (`src/service/backup.rs`), MCP connection pool readiness (`src/mcp/database.rs`), and skill lock handling (`src/skills.rs`) to compile-time typestate transitions; deduplicated shared JSON, hex, symlink/reparse, and exact-rational helpers.
- Publishing and install: added crates.io packaging metadata for `taskmem`, `taskmem-scalar`, and `taskmem-core`, a unified tag-driven GitHub Release + crates.io workflow (`.github/workflows/release.yml`), root `install.sh`, and a shorter `README.md`.

## 1.1.0 (12 December 2026)

- Compact MCP tool responses and reserved wake evidence budget (#5): MCP responses omit duplicate text framing when structured content is returned, and `wake` reserves budget for high-signal evidence before filling trailing history.
- Resident MCP sidecar snapshot auto-refresh (#3): a resident MCP server rebuilds its namespace's metric snapshot in the background after 32 source-state changes, or once the snapshot is 10 minutes old and any change behind, on a separate short-lived connection that yields to writers and cancels and joins cleanly at shutdown. Library callers use `Store::metric_refresh_due` and `Store::refresh_metric_snapshot`.
- Passive recall feedback (#2): when MCP `zoom` or `verify` follows a returned `seq`, the resident session replays the matching recent `wake` or `recall` query through the existing recall-learning path without requiring explicit `learn_recall` calls.
- Stale read-count marker cleanup (#1): `synchronize` reaps `.live` and `.request` read-count marker files left behind by killed MCP servers.
- Verification stack (#6): added the `taskmem-scalar` Anneal Lean 4 kernels, `taskmem-core` Verus proofs, `taskmem-ephyra` property suite, and `taskmem-tear-host` stateful simulation suite, plus deterministic `RecallCache` pinning in parallel service tests (#4).

## 1.0.0 (29 November 2026)

- Schema v5 assigns an integer ID to each namespace. The external-content FTS5 index reads source text from the event table. The store computes feature vectors on demand and writes consolidated vectors to metric sidecars. Consolidation collects unreferenced `.tmidx` generations for the namespace.
- Startup reads stream evidence into the character budget. Repeated metric queries reuse validation of the current `.tmidx` generation. A change of generation requires fresh validation.
- MCP keeps database connections open across requests. It records daily read counts outside the request path. The default catalog exposes eight tools for ordinary project memory. Start `taskmem mcp --tools full` for summary, theory, model and attached-conversation operations.
- Added `namespace purge` for removing namespace data and `archive` for checksummed logical exports that omit derived indexes. `backup` can capture a v0 through v4 database before writable migration. Verified backups include authoritative register arenas.
- Updated bundled SQLite for RUSTSEC-2026-0459. Connections enable and verify secure deletion at runtime. SQLite statement scan status is optional, so packaged binaries can initialize a store without checkout-specific compiler flags. Unix database and backup files use private permissions and database opens reject unsafe symlink paths.
- The harness honors `TASKMEM_DB` and guards the default home database from temporary checkouts and lcode evaluations. Automatic reply capture filters routine status chatter and keeps substantive handoffs.
- Raw packed word reads stop at the end of startup history. Kernel refinement now requires equality for every checked Lean input, including an empty rank. The 2,704 Python operation vectors and 16 model scenarios load from a runtime JSON fixture.
- The Lean largest-remainder TV theorem uses the attainable deficit range. Four coordinates at scale one have worst-case error 3/4, attained by the uniform input.
- The MCP server now carries the write workflow. Its instructions, the `wake` and `note` tool descriptions, and the result of a read on an empty store tell the agent to save durable results. A local audit of agent sessions found that agents in other repositories called `wake` and never wrote, because only this repository's `AGENTS.md` told them to.
- MCP `wake` and `recall` calls are counted per namespace, tool and day, with a separate count of calls that returned something. `stats` reports the totals and the last write. The new `usage` command lists every namespace. No query or result text is stored.
- `taskmem-harness HOST` accepts a `Stop` event from any host and saves the final reply of an interactive turn as a tagged note. Codex and Claude Code send it from their `Stop` hook, Cursor from `afterAgentResponse`, and Oh My Pi from the bundled extension. Other hosts send the documented payload with `source: "interactive"`.
- `taskmem-harness lcode-replies` saves the reply that ended each lcode thread's newest finished run, for every lcode driver. It reads unattached threads, so it stays off until the command first runs in a repository.
- `usage` and `stats` report `auto_sources`, the automatically saved replies, apart from what agents wrote.

## 0.3.0 (20 November 2026)

- Integrated all six executable v0.8 model families, repository-scoped profiles, source feedback, and evidence retrieval from attached lcode threads.
- Added in-place source correction and redaction. Keyed queries reject pins whose source prefix has been invalidated by a destructive fact edit.
- Published the allowed note kinds and key restrictions in the MCP tool schema. Four fresh confirmation writers saved their handoffs on the first call.
- Retained revision-consistent lookup and verification for append-only fact histories.

## 0.2.0 (16 November 2026)

- Added exact `lookup` and `verify` APIs, CLI commands, and MCP tools for recorded
  keyed facts at one namespace revision. Historical values remain reproducible.
- Added explicit partial/unresolved results, closed-world key absence, per-query
  authoritative evidence and distinct-key read budgets. Claims use exact text
  equality or existence; general relational joins are outside this release.
- Corrected CLI version reporting when a source checkout shadows stale installed
  distribution metadata.
- Added strict MCP integer validation to prevent implicit revision/budget coercion.
- Updated the three matching agent-instruction copies so configured agents use the
  new contract for known keys and preserve a common revision across related calls.
- Added a deterministic synthetic evaluation with independent event-log auditing,
  strong typed-state and archive baselines, explicit routing costs and retained
  individual outcomes. Direct keyed lookup leads at positive caps; no language-
  agent or official e-means improvement is established.
- Reworked manuscript v0.4 around the executable contract, pipeline loss,
  revision soundness, scoped probe bounds, and measured evidence. Added the close
  prior-work comparisons and preserved classical constructions in appendices.
- Retained complete validation history, including the MCP coercion defect and its
  correction, a successful 70-test suite, and the environment-blocked Codex run.

The event schema remains version 1. Initialization adds a key/revision index;
existing event and fact history is retained. Existing installations need the
updated package and refreshed project instruction block to expose the new tools.
