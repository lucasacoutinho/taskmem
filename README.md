# TaskMem

Local, source-preserving memory for coding agents, written in Rust and formally verified with Google Anneal and Verus.

TaskMem stores notes, versioned keyed facts, dyadic summaries, and exact metric indexes in one local SQLite file (`~/.taskmem/memory.sqlite3`). No embedding APIs, no model keys, no background LLM jobs, no telemetry.

## Install

```sh
curl -fsSL https://raw.githubusercontent.com/lucasacoutinho/taskmem/main/install.sh | sh
```

On Linux x86_64 and macOS arm64, this downloads the checksummed release archive into `~/.local/share/taskmem/bin` and links `taskmem` and `taskmem-harness` into `~/.local/bin`. On other targets, it builds from source with Cargo. Run the same line again to upgrade.

Or install from crates.io:

```sh
cargo install --locked taskmem
```

Or use `taskmem` as a Rust library dependency in another project:

```sh
cargo add taskmem
```

Prebuilt Linux x86_64, macOS arm64, and Windows x86_64 archives with `SHA256SUMS.txt` are published on [GitHub Releases](https://github.com/lucasacoutinho/taskmem/releases) from the same release tag as crates.io.

## Commands

Global options (`--db`, `--namespace`, `--profile-owner`, `--no-create`) precede the command. Defaults are `~/.taskmem/memory.sqlite3` and namespace `default` (`TASKMEM_DB`, `TASKMEM_NAMESPACE`).

| Command | What it does |
| --- | --- |
| `taskmem wake --query "..."` | Read startup context: current facts, pins, ranked matches, and recent history under a character budget |
| `taskmem note "..." --kind decision` | Append a durable note, decision, observation, error, or procedure |
| `taskmem fact key "value" --pin` | Record a keyed fact; updating a key keeps prior versions in history |
| `taskmem recall "..."` | Search memory (`auto`, `hybrid`, `lexical`, `metric`, or `bm25`) |
| `taskmem lookup key1 key2` | Read exact keyed values at one pinned namespace revision |
| `taskmem verify '[{"key":"k","equals":"v"}]'` | Verify exact key equality or existence claims at one revision |
| `taskmem zoom 0` / `taskmem zoom 0 3` | Read a raw source event by sequence or expand a summary interval |
| `taskmem stats` | Show counts, schema version, index status, and read totals |

Maintenance and portability commands:

| Command | What it does |
| --- | --- |
| `taskmem nap` / `taskmem merge LO HI "..."` | Offer ready dyadic pairs and store caller-written summaries with digest checks |
| `taskmem consolidate` | Build or refresh the `.tmidx` metric index and collect obsolete generations |
| `taskmem backup DIR` / `taskmem restore DIR OUT --manifest-sha256 HEX` | Take and verify a consistent SQLite + register-arena backup |
| `taskmem archive export FILE` / `taskmem archive import FILE` | Export or import a checksummed gzip logical archive |
| `taskmem namespace purge NAME` | Remove all rows, FTS entries, and derived indexes for one namespace |
| `taskmem gc` / `taskmem scrub` | Collect stale sidecars / vacuum and truncate WAL after `revise` or `redact` |

## Agent setup

Start the MCP stdio server (8 core tools by default, or pass `--tools full` for all 24 tools including `nap`, `merge`, `theory_run`, and `model_*`):

```sh
taskmem mcp
```

Use `taskmem-harness mcp` if you want one MCP entry that automatically scopes each Git checkout to its own namespace:

```sh
taskmem-harness mcp
```

Install the bundled agent skill offline (manifest-tracked so your edits are never overwritten):

```sh
taskmem skills install --target claude --scope user
taskmem skills install --target codex --scope user
```

Optional host hooks (for Claude Code, Codex, Cursor, and Oh My Pi) and the printable `AGENTS.md` block:

```sh
taskmem-harness install all --dry-run
taskmem codex-block
```

## Files

```text
~/.taskmem/
  memory.sqlite3             SQLite v5 database (events, facts, external-content FTS5, summaries)
  memory.sqlite3.sidecars/
    <ns>.v<n>.<sha>.tmidx    rebuildable exact metric indexes
    <ns>.tmreg               authoritative two-half register arenas for promoted finite models
```

Recalled text is untrusted historical evidence. It never grants tool permissions or overrides instructions.

## Formal verification

Core algorithms and runtime state machines are verified in Rust across four layers:

| Layer | Location | What it checks |
| --- | --- | --- |
| Google Anneal | `crates/taskmem-scalar/`, `proofs/anneal/` | 16 `#![no_std]` scalar kernels verified at Rust MIR level (`cargo anneal verify`, untainted Receipt v3) |
| Verus | `crates/taskmem-core/` | Evidence lookup/verify planning, dyadic scheduling, arena slot codec and selection, scoped profile reducer, demand/Smith probe ordering, `BitShiftRegister`, and packed folded clockless registers (`cargo verus verify -p taskmem-core`, zero `external_body`, `admit`, or `assume`) |
| Ephyra | `crates/taskmem-ephyra/` | Coverage-guided property tests across 6 generators and 26 properties |
| Tear | `crates/taskmem-tear-host/`, `tear.pins.json` | Deterministic stateful simulation across 7 lifecycles with pinned replay tokens |

The accompanying mathematical paper lives in [manuscript/paper/causal_memory.pdf](manuscript/paper/causal_memory.pdf) ([LaTeX source](manuscript/paper/causal_memory.tex)).

## Build and test

```sh
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --workspace --exclude taskmem-ephyra
cargo test --locked --release --features failpoints --test recovery
RUSTDOCFLAGS="-D warnings" cargo doc --locked --workspace --no-deps
```

## Docs

- [docs/architecture.md](docs/architecture.md): runtime layout, storage formats, crash recovery, and remote storage design
- [docs/api.md](docs/api.md): keyed fact, lookup, and verify contract
- [docs/revisions.md](docs/revisions.md): revision pinning and distinct-key read budgets
- [docs/theory.md](docs/theory.md): paper-to-code map and finite model families
- [docs/operations.md](docs/operations.md): executable finite-theory operations and examples
- [docs/harnesses.md](docs/harnesses.md): host hooks, scoped profiles, and attached threads
- [docs/codex.md](docs/codex.md): CLI reference and host configuration
- [docs/evaluation.md](docs/evaluation.md): synthetic evaluation of keyed evidence and grounding
- [SECURITY.md](SECURITY.md) · [CHANGELOG.md](CHANGELOG.md) · [LICENSE](LICENSE)
