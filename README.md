# TaskMem 1.0.0

**Local source-preserving, multiscale memory for coding agents, written in Rust.**

TaskMem keeps an agent's evidence in a local SQLite database with versioned keyed facts, revision-pinned verification, source-preserving metric indexing, executable finite models from *Causal Memory Under Future Tasks*, an MCP stdio server, host hooks, and an offline skill installer. There are no embedding API calls, model API keys, background model jobs, or telemetry.

- **Architecture & remote memory design:** [docs/architecture.md](docs/architecture.md) (module boundaries, data flows, Rust dependencies, and future distributed-storage design)
- **Paper & unified Lean 4 project:** [manuscript/README.md](manuscript/README.md) · [PDF](manuscript/paper/causal_memory.pdf) · [LaTeX](manuscript/paper/causal_memory.tex)
- **Agent instructions:** [AGENTS.md](AGENTS.md) · [CLAUDE.md](CLAUDE.md) · [Portable skill](assets/skills/taskmem/SKILL.md)
- **Security & license:** [SECURITY.md](SECURITY.md) · [LICENSE](LICENSE)

## Repository layout

| Path | Contents |
| --- | --- |
| `src/` | Rust library and two binaries: `taskmem` (CLI + MCP stdio server + skill installer) and `taskmem-harness` (host hooks, scoped profiles, attached lcode threads). |
| `crates/` | Workspace verification crates: `taskmem-scalar` (Anneal `#![no_std]` kernel), `taskmem-core` (Verus-verified core algorithms), `taskmem-ephyra` (Ephyra coverage-guided properties), and `taskmem-tear-host` (Tear stateful simulations). |
| `proofs/anneal/` | Lean 4 specification and proof (`Spec.lean`, `Proof.lean`) verifying `taskmem-scalar` through `cargo-anneal`. |
| `manuscript/` | One unified Lake project holding the paper (`manuscript/paper/`), all Lean 4 proofs (`CausalMemory`, `TaskMemManuscript`, `TaskMemBounded`), axiom audits, and the `interpret`, `profile`, and `bounded` executables. |
| `assets/skills/taskmem/` | Portable TaskMem agent skill published by `taskmem skills install`. |
| `docs/` | Architecture, API and revision contracts, theory mapping, operations reference, and host guides. |
| `integrations/` | Example Codex MCP config and Oh My Pi host extension. |
| `scripts/` | Reversible local installer (`scripts/install.sh`) and Tear replay pin checker (`scripts/check-tear-pins.py`). |
| `tear.pins.json` | Pinned Tear regression replay tokens verified on double replay in CI. |
| `tests/` | Standalone Rust unit, integration, crash-recovery, proof-correspondence, and register-refinement suites. |
| `.local/benchmarks/`, `benchmarks/` | Git-ignored local benchmark drivers, corpora, raw measurements, and acceptance receipts. |

## Platform support

| Platform | Evidence store, CLI, MCP and SQL-backed models | Packed model arenas |
| --- | --- | --- |
| Linux and WSL2 on a Linux filesystem | Supported | Eligible file-backed register and machine models can use two-half `.tmreg` slots. |
| macOS | Supported | SQL-backed models are the portable choice. Native arena crash recovery requires separate platform qualification. |
| Windows | Supported | Use SQL-backed models. Existing authoritative POSIX arenas require a compatible host. |

To keep new file-backed models in SQLite, start MCP with `--register-promotion off` or set `StoreConfig::register_promotion` to `RegisterPromotionMode::Off` in Rust. A model already in an arena needs its matching arena file for recovery.

## Install

Install both binaries (`taskmem` and `taskmem-harness`) with Cargo:

```sh
cargo install --locked --path .
```

Or install into a dedicated prefix with optional explicit Codex MCP registration:

```sh
sh scripts/install.sh --prefix "$HOME/.local/share/taskmem" \
  --db "$HOME/.taskmem/memory.sqlite3" --namespace my-project \
  --register-codex taskmem
```

The installer never alters shell startup files and refuses to overwrite an existing prefix or Codex server name.

### Install the agent skill

Publish the bundled skill offline for Codex, Claude Code, or portable `.agents` clients:

```sh
taskmem skills install --target claude --scope project --dry-run
taskmem skills install --target claude --scope project
taskmem skills install --target codex --scope user
taskmem skills uninstall --target agents --scope user
```

Claude installs to `.claude/skills/taskmem/`; Codex and portable agents share `.agents/skills/taskmem/`. Every install records an ownership manifest so user edits are never overwritten or deleted.

To print the `AGENTS.md` workflow block without modifying files:

```sh
taskmem codex-block
```

## Quick start

Global options (`--db`, `--namespace`, `--profile-owner`, `--no-create`) precede the subcommand. Defaults are `~/.taskmem/memory.sqlite3` and namespace `default` (overridable via `TASKMEM_DB` and `TASKMEM_NAMESPACE`).

```sh
taskmem --namespace demo note 'Selected SQLite for local persistence.' --kind decision --idempotency-key db-choice
taskmem --namespace demo fact project.database 'SQLite' --pin
taskmem --namespace demo wake --query 'database' --budget-chars 3000
taskmem --namespace demo lookup project.database --max-reads 1
taskmem --namespace demo verify '[{"key":"project.database","equals":"SQLite"}]' --max-reads 1
taskmem --namespace demo recall 'persistence' --mode hybrid
taskmem --namespace demo consolidate --clusters 4
taskmem --namespace demo stats
```

Start the MCP stdio server directly (or register it with Codex / Claude Code / lcode):

```sh
taskmem --db "$HOME/.taskmem/memory.sqlite3" --namespace my-project mcp
```

The slim catalog advertises eight tools: `wake`, `recall`, `note`, `fact`, `lookup`, `verify`, `zoom`, and `stats`. To expose summary maintenance, source feedback, theory and persistent-model operations, register the full server:

```sh
taskmem --db "$HOME/.taskmem/memory.sqlite3" --namespace my-project mcp --tools full
```

### Archive, purge and backup

A logical archive stores the database’s evidence, model state and authoritative register arenas in a checksummed gzip file. Import it into an empty store. Metric indexes can be rebuilt from the restored evidence. Use `namespace purge` to remove one namespace. The store refuses to purge a namespace with an authoritative register arena.

```sh
taskmem archive --help
taskmem namespace purge --help
taskmem --db "$HOME/.taskmem/memory.sqlite3" backup ./backup-dir
taskmem restore ./backup-dir ./restored-dir --manifest-sha256 HEX
```

Use `backup` on a v0 through v4 store before opening it for migration to schema v5. `backup` captures SQLite and all referenced `.tmreg` register arenas consistently and writes a verified manifest. `restore` verifies file hashes, SQLite integrity, event export, and active model states before publishing into a new directory.

### Finite memory models and theory API

```sh
taskmem --namespace reviews model-create regressions register '{"family":"stride","rho":"1/4","epsilon":"13/32","horizon":8,"stride":2}'
taskmem --namespace reviews model-advance regressions 0 1
taskmem --namespace reviews model-advance regressions 1 0
taskmem --namespace reviews model-read regressions 1
```

Explore all 12 scientific families and 67 operations with `taskmem theory catalog`, or export the standalone pinned Lean project with `taskmem export-theory NEW_DIRECTORY`. See [docs/theory.md](docs/theory.md) and [docs/operations.md](docs/operations.md).

### Scoped preferences and host hooks

```sh
export TASKMEM_DB="$HOME/.taskmem/memory.sqlite3" TASKMEM_PROFILE_OWNER=alex
taskmem --namespace project-X interpret --repository X --direct --conversation chat --turn-id 1 'You may commit and push in X.'
taskmem --namespace project-X interpret --repository X --direct --conversation chat --turn-id 2 'I prefer early returns.'
taskmem --namespace project-X interpret --repository X --direct --conversation chat --turn-id 3 'All my projects.'
taskmem --namespace project-Y profile Y
```

Host hook installation and attached lcode conversation evidence are handled by `taskmem-harness`. See [docs/harnesses.md](docs/harnesses.md) and [docs/codex.md](docs/codex.md).

## Build and test

```sh
cargo fmt --all -- --check
cargo clippy --locked --offline --workspace --all-targets -- -D warnings
cargo test --offline --locked --workspace --exclude taskmem-ephyra
cargo test --offline --locked --release --features failpoints --test recovery
RUSTDOCFLAGS="-D warnings" cargo doc --locked --workspace --no-deps
```

Rust verification stack (Anneal, Verus, Ephyra, Tear):

```sh
cargo anneal verify --manifest-path crates/taskmem-scalar/Cargo.toml --proof-dir proofs/anneal --receipt-out proofs/anneal/receipt.json
RUSTUP_TOOLCHAIN=1.100.1 cargo verus verify -p taskmem-core
ephyra check -- -p taskmem-ephyra --features coverage
ephyra test -p taskmem-ephyra --features coverage
python3 scripts/check-tear-pins.py
tear test crates/taskmem-tear-host --runs 100
```

Lean proofs and manuscript (see [manuscript/README.md](manuscript/README.md)):

```sh
cd manuscript
sha256sum -c SHA256SUMS
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/AuditManuscript.lean
lake env lean scripts/AuditRefinement.lean
cd paper && latexmk -pdf -halt-on-error causal_memory.tex
```

## Documentation

- [docs/architecture.md](docs/architecture.md) · runtime architecture, module boundaries, data flows, Rust dependencies, and distributed memory design
- [docs/api.md](docs/api.md) · keyed fact, lookup, and verify contract
- [docs/revisions.md](docs/revisions.md) · revision pinning and read-budget semantics
- [docs/theory.md](docs/theory.md) · paper-to-code map and Lean theorem coverage
- [docs/operations.md](docs/operations.md) · executable finite-theory operations and examples
- [docs/harnesses.md](docs/harnesses.md) · agent harness hooks, profiles, and attached lcode threads
- [docs/codex.md](docs/codex.md) · Codex setup, CLI reference, and troubleshooting
- [docs/evaluation.md](docs/evaluation.md) · synthetic evaluation of the keyed-evidence contract
