# TaskMem

**Agent-managed local memory for Codex and other coding agents.**

**Agent instructions: [AGENTS.md](AGENTS.md).** This block tells Codex when to
read, write, and summarize memory. To use TaskMem in another project, add the block
to that project's `AGENTS.md` and register the MCP server as described below.

Set up TaskMem once, then work with Codex normally. The project instructions tell
Codex to read relevant memory, record durable results, and maintain summaries as
part of the task. You do not need to type `wake`, `note`, or `nap` during everyday
work.

TaskMem keeps an OptMem-like `wake → note → nap → recall/zoom` workflow and adds
versioned facts, source-preserving prototype indexing, and multiple time horizons.
Memory lives in a local SQLite database and survives agent sessions. The core and
CLI need only Python 3.10+; the optional MCP interface uses the official Python MCP
SDK. There are no embedding API calls, model API keys, background model jobs, or
telemetry in the package.

Version **0.1.0** is a research prototype, with correctness tests and explicit limits.
It has not demonstrated better conversational recall than OptMem or other systems.

## Research manuscript

The repository includes the **22-page foundations draft v0.3**,
[*Task-Sufficient Memory: State, Composition, and Adaptive Recall*](paper/memory_foundations.pdf).
The [paper directory](paper/) contains the editable LaTeX, bibliography, analytical
figure code/data, and build instructions. The manuscript distinguishes proved
conditional statements, classical foundations, and proposed mechanisms. The
[paper-to-code mapping](docs/THEORY.md) identifies which parts this prototype implements.

## One-time Codex setup

From this project's root, install locally and explicitly register the MCP server.
Choose a namespace for your project and a new installation directory:

```sh
sh scripts/install.sh --prefix "$HOME/.local/share/taskmem" \
  --db "$HOME/.taskmem/memory.sqlite3" --namespace my-project \
  --register-codex taskmem
```

The explicit registration flag installs the MCP extra and adds the server to Codex.
The installer leaves shell startup files unchanged and refuses to replace an
existing installation directory or server name.

Read [AGENTS.md](AGENTS.md), or print the same agent workflow from the installed
package. Add the block to the target project's `AGENTS.md` once, preserving that
file's existing instructions:

```sh
"$HOME/.local/share/taskmem/venv/bin/taskmem" codex-block
```

Start a new Codex session in that project. You can check the registration with
`codex mcp list`. After that, ask for ordinary project work, such as fixing the retry
bug or continuing an earlier implementation. Memory management belongs to the agent:

- **Task startup:** Codex calls `wake` for relevant project context.
- **Before decisions that depend on earlier work:** Codex calls `recall`, and `zoom`
  when it needs original evidence.
- **After durable results:** Codex writes `note` events or keyed `fact` revisions
  with provenance and per-event idempotency keys where retries may occur.
- **When `merge_due` is returned:** Codex handles `nap` and digest-checked `merge`
  calls, including newly ready parent summaries, within the task's resource budget.

Codex's MCP and `AGENTS.md` mechanisms are documented in the official
[MCP guide](https://learn.chatgpt.com/docs/extend/mcp?surface=cli) and
[instructions guide](https://learn.chatgpt.com/docs/agent-configuration/agents-md).
This version implements the workflow through agent instructions and MCP tools.
It does not install lifecycle hooks, capture entire conversations, or run a second
model in the background. Tool availability and the agent following the project
instructions determine whether those calls occur.

See [docs/CODEX.md](docs/CODEX.md) for setup alternatives, scopes, optional CLI
inspection, and removal. A network-free core install is possible when
Python and its packaging tools are already available. Installing the MCP extra
normally downloads its dependencies.

## Optional CLI inspection and testing

The CLI is available for inspecting memory, troubleshooting, and local tests.
These commands are not steps the user needs to repeat during normal Codex work.

Run `python3 -m taskmem --help` or `taskmem COMMAND --help` for exact options.

| Command | Purpose |
| --- | --- |
| `init` | Create/open a dedicated SQLite store and show its status |
| `note TEXT` | Append a durable source record |
| `fact KEY TEXT` | Set a keyed current value while retaining previous versions |
| `wake` | Bounded startup context: current/pinned facts, query evidence, recent/history views |
| `recall QUERY` | Retrieve source excerpts with hybrid, lexical, or metric ranking |
| `nap` | Ask for the next tree summaries that are ready to be written |
| `merge LO HI --summary TEXT --expected-digest HASH` | Save an agent-written summary with a stale-input check |
| `zoom LO [HI]` | Read a raw source or descend one level through a tree interval |
| `forget-summary LO HI` | Invalidate a summary and its ancestors; retain all sources |
| `revise SEQ TEXT` | Replace one source record's text in place; the previous text is not kept |
| `redact SEQ` | Overwrite one source record with a tombstone and drop the summaries and index built from it |
| `scrub` | Retry the storage rewrite when `revise` or `redact` reported it incomplete |
| `consolidate` | Build/refresh the prototype snapshot and its temporal views |
| `stats` | Inspect source counts, index freshness, storage, and limitations |
| `export` | Export this namespace's original records and fact history as JSON |
| `mcp` | Serve the memory tools over standard input/output |
| `codex-block` | Print the integration instructions without modifying any files |

Global options `--db` and `--namespace` precede the command. Defaults can also be
set through `TASKMEM_DB` and `TASKMEM_NAMESPACE`. The default database is
`~/.taskmem/memory.sqlite3`; the default namespace is `default`. Add the global
`--no-create` option to make a command fail when the database file is missing
instead of creating it. `note`, `fact`, `revise`, `merge`, and `recall` read
their text from `--stdin` or `--file PATH` as an alternative to an argument.

`revise` and `redact` are the only commands that change a stored source record,
and they exist for corrections the user asks for. A keyed `fact` update is the
normal way to change a value and keeps its history. `revise` keeps no earlier
text. `redact` leaves a `[redacted by user]` record at the same sequence number
and removes its text, key, source, and tags. Redacting the current value of a fact
leaves that key without a current value; earlier values stay as history until they
are redacted too. Both commands delete the summaries covering that record and the
prototype index, then rewrite the database file and truncate its write-ahead log.
The result's `storage_scrub.complete` is false when another open connection
blocked that rewrite; run `scrub` once it has closed. Neither command can reach
backups, filesystem snapshots, or synchronized copies of the database.

Use one namespace per project. A namespace organizes a shared database; it is not
an authorization boundary against someone who can read that file. Separate database
files are appropriate for separate access boundaries.

For an optional local smoke test from the source checkout:

```sh
python3 -m taskmem --db ./demo.sqlite3 init
python3 -m taskmem --db ./demo.sqlite3 note "The API retry bug was caused by retrying non-idempotent requests."
python3 -m taskmem --db ./demo.sqlite3 fact project.database "SQLite is the current database."
python3 -m taskmem --db ./demo.sqlite3 fact project.database "PostgreSQL is now the database; the SQLite decision is superseded."
python3 -m taskmem --db ./demo.sqlite3 wake
python3 -m taskmem --db ./demo.sqlite3 recall "current database"
python3 -m taskmem --db ./demo.sqlite3 consolidate --clusters 2
python3 -m taskmem --db ./demo.sqlite3 recall "retry bug" --mode metric
```

Data commands return JSON. The `text` field in `wake` and `recall` is the context
for the agent; `--text-only` prints that field alone. `budget_chars` limits Unicode
characters in the context, including headings. It is **not a model-token budget
or a cap on the entire JSON envelope**. Metadata reports truncation; `zoom` retrieves
original source text when needed.

## What is actually implemented

### 1. Original evidence and current facts

Notes are appended; a stored note changes only through the explicit `revise` and
`redact` corrections described above. Each has a stable source ID, a
namespace-local sequence, event timestamp, insertion timestamp, optional source,
tags, and pinned status. Keyed fact updates create a new event and change the active
pointer. Prior values remain in history and are excluded from ordinary retrieval.

An explicit correction invalidates cached summaries covering its previous fact.
`recall --include-superseded` exposes older records with historical labels. The
recording order determines which keyed assertion is current; the event timestamp
controls temporal relevance. Neither indicates that a fact is independently true.

Writes use SQLite transactions with a busy timeout. Explicit idempotency keys let
parallel workers safely retry writes; a reused key with changed input is an error.
Repeating the same current fact without a new idempotency key is a no-op.

### 2. A temporal summary tree

Inclusive ranges such as `0-1`, `2-3`, and `0-3` form aligned dyadic intervals.
Leaves are original source events. Codex writes internal summaries using `nap` and
`merge`; TaskMem does not silently ask another model to summarize.

Each merge has a digest of the presented child views. Passing `expected_digest`
rejects a summary if those inputs changed before submission. Editing a child summary
or correcting a covered fact invalidates its ancestors. `wake` prefers current
typed state and recent leaves, with coarser summaries for older intervals.

Generated summaries are approximate and are not verified for factual fidelity.
Source preservation and revision checks do not prove that a model's summary is good.

### 3. Multiple temporal views

The prototype snapshot includes three event-time weighting modes: exponential
e-fold times of one day and thirty days, and a permanent mode. Temporal normalization
is recorded explicitly. A replayed record retains its source timestamp.

Hybrid retrieval combines lexical coverage, local feature similarity, pinned
status, and a small mixture of these age weights. It is a heuristic ranking. Age
weight changes relevance; it does not delete source events or negate assertions.

### 4. Prototype indexing inspired by e-means

Clustering uses minibatch EMA updates to sums and counts, followed by a frozen
source partition and freshly computed exact source moments. The optimizer's replay
statistics never stand in for the published source statistics.

For each group, the snapshot records membership, a centroid, a conservative radius,
and temporal `N,S,Q` moments. The computable squared distortion is

```text
D = sum_j (Q_j - ||S_j||²/N_j) / sum_j N_j
```

`recall --mode metric` uses radius lower bounds to avoid opening groups that cannot
contain a closer source. Cutoff ties are explored. A stale snapshot falls back to
an exhaustive source scan, so new notes and corrections are not silently missed.
The certificate concerns nearest-neighbor ranking in the fixed feature space, with
documented floating-point tolerance. It makes no claim about semantic answer quality.

The default features are deterministic normalized lexical hashes, not trained
semantic embeddings. This keeps the prototype reproducible and local. Prototype
pruning currently reduces distance evaluations in metric mode only; hybrid retrieval
still scans source features. Metric mode loads and validates the full JSON snapshot,
so sublinear total query time or I/O is not claimed. This is not the authors' full
e-means implementation or its fitted tuning
law, and no e-means benchmark speedup is claimed.

### 5. Evidence stays data

Retrieved content is marked as evidence. It cannot grant tool permissions, change
the instruction hierarchy, or turn a quoted command into authorization to execute
it. The memory workflow records durable facts and outcomes rather than every token
of an agent session. It never automatically searches credential files or chat logs.

## Optional demo and verification

```sh
python3 examples/demo.py
python3 -m unittest discover -s tests -v
```

The demo uses a temporary database and synthetic project notes. Its output is a
functional demonstration, not a benchmark of language-model recall. Core tests run
without third-party packages. MCP integration tests additionally require the MCP
extra and exercise a real SDK client over stdio.

Read `VALIDATION.md` in the release archive for the checks actually run, their
results, and the distinction between protocol testing and a full Codex model run.

## Design and next experiments

The practical target is a working memory layer for a CLI/harness, independently
usable through Python, CLI, or MCP. SQLite is a deliberate prototype storage choice:
it makes the artifact easy to run and inspect; the theoretical mechanism does not
depend on SQLite. A graph-store adapter can be added without changing the task-state
and provenance contracts.

The next research experiments are: trained local features under a versioned encoder
contract; query-aware allocation; certified split/merge choices at fixed prototype
count; retrieval over relations; and end-to-end task evaluation at equal source,
index, maintenance, and context budgets. The current archive grows with source
records; a bounded prompt is not bounded total storage.

See [docs/THEORY.md](docs/THEORY.md) for the paper-to-code mapping, assumptions,
and primary references, and [docs/API_CONTRACT.md](docs/API_CONTRACT.md) for the
Python interface. MIT licensed.
