# Changes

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
