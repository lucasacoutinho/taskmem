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
versioned facts, source-preserving prototype indexing, multiple time horizons,
and revision-consistent verification of exact keyed claims.
Memory lives in a local SQLite database and survives agent sessions. The evidence
store needs only Python 3.10+. Scoped profiles use a bundled Lean program. The optional MCP interface uses the official Python MCP
SDK. There are no embedding API calls, model API keys, background model jobs, or
telemetry in the package.

Version **0.3.0** is a research prototype, with correctness tests and explicit limits.
It has not demonstrated better conversational recall than OptMem or other systems.

## Research manuscript

TaskMem ships the Lean project and exposes six families of executable finite models from *Causal Memory Under Future Tasks*. The unified manuscript includes the revision-consistent evidence contract. [Read the paper](paper/causal_memory.pdf) · [Editable LaTeX](paper/causal_memory.tex)
The [paper directory](paper/) contains the editable LaTeX, bibliography, analytical
figure code/data, and build instructions. The manuscript distinguishes proved
conditional statements, classical foundations, and proposed mechanisms. The
[paper-to-code mapping](docs/THEORY.md) identifies which parts this prototype implements.
The revision adds a comparison with close prior work, an end-to-end information-loss
decomposition, a consistent-revision verification contract, and a reproducible
[synthetic evaluation](docs/EVALUATION.md). The evaluation tests the restricted
contract; it does not establish improved natural-language memory or a new clustering
algorithm. Existing detailed mathematical foundations remain in the appendices.

## Using a memory stream

For original evidence in an lcode thread, attach it once from its Git checkout with `taskmem-harness attach-lcode THREAD_ID`. An agent can then read earlier messages, cite exact sources, and recover the latest checked progress after a restart. [Conversation evidence and task status](docs/HARNESSES.md#original-lcode-conversation-evidence)

For a stream of review outcomes, use 1 when a review found a regression and 0 otherwise. This example uses a decay of 1/4 and supports queries up to eight reviews ago with absolute error at most 13/32. The public-clock construction needs five history bits. Changing the family to `phase` charges a sixth bit for the clock phase.

```sh
taskmem --namespace reviews model-create regressions register '{"family":"stride","rho":"1/4","epsilon":"13/32","horizon":8,"stride":2}'
taskmem --namespace reviews model-advance regressions 0 1
taskmem --namespace reviews model-advance regressions 1 0
taskmem --namespace reviews model-read regressions 1
```

The number before each event is its expected version. Resending the most recent successful update returns the same version. SQLite stores the register in one byte. The model catalogue, version, and retry receipt have separate storage costs. Agents can discover streams with `wake` or `model_list` and call the same operations through MCP.

A named temporal stream keeps an exact statistic across sessions. A two-observation rolling sum can be created with `model-create totals temporal '{"kind":"window","width":2}'`. After inputs `3`, `"-1/2"`, and `7`, `model-read totals` returns `13/2`. Its dimension stays two while the encoded byte count depends on the rational values.

To prioritize recent verified demand, pass `--demand-decay 1/2` to `wake` or `recall`. Each new label then weighs twice as much as the previous one. The default weights are uniform. The JSON result exposes the resulting empirical risks. For workloads where the previous verified source helps predict the next one, `--demand-context previous_source` uses past transitions with that predecessor. It falls back to unconditional weighting when there are no matching transitions.

For supplied models, `taskmem theory catalog` describes machine minimization, capacity, migration, temporal kernels, demand estimation, evidence acquisition and planning. `taskmem export-theory NEW_DIRECTORY` exports the Lean sources. [API and runnable examples](taskmem/theory_api.md) · [Theorem coverage and assumptions](docs/THEORY.md)

## General preferences and repository permissions

An agent working in Y can inherit your general review checks while a standing push grant for X stays in X. Set the same profile owner and database for projects that should share preferences. Each project's evidence remains in its own namespace. With the pinned Lean toolchain and Lake installed, run the following from the checkout or use the installed `taskmem` command.

```sh
python3 -m taskmem build-profile
export TASKMEM_DB=/path/to/your/taskmem.sqlite3 TASKMEM_PROFILE_OWNER=alex
python3 -m taskmem --namespace project-X interpret --repository X --direct --conversation chat --turn-id 1 'You may commit and push in X.'
python3 -m taskmem --namespace project-X interpret --repository X --direct --conversation chat --turn-id 2 'I prefer early returns.'
python3 -m taskmem --namespace project-X interpret --repository X --direct --conversation chat --turn-id 3 'All my projects.'
python3 -m taskmem --namespace project-Y profile Y
```

Y returns `style: "early returns"`, `commit: "unspecified"`, and `push: "unspecified"`. A direct “Push this change to Y” with `--change diff-42` produces a decision for that push only. A retry with the same conversation and turn ID suppresses a second action. Use the direct input path only for a turn whose user authorship the host established. Archived notes, quotations and model-written summaries stay on the evidence path. MCP exposes the profile for reading, and `wake --repository Y` includes it beside the budgeted evidence. The local engine returns decisions to the host, which controls tool execution.

The wheel includes the scoped interpreter, its SQLite replay theorem, a separate packed-register executable, and the full proof project. The two native executables use Lean 4.34.1 and its standard library. Checking the paper and the register refinement also requires the pinned mathlib cache. On WSL, the build takes the shared Lean lock and runs under a 1,536 MiB hard cap with swap disabled. [Implementation and proof boundaries](docs/THEORY.md)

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
- **For known stable keys:** Codex uses `lookup` or `verify` for exact values and
  conjunctions of recorded claims, keeping related reads on one returned revision.
- **After durable results:** Codex writes `note` events or keyed `fact` revisions
  with provenance and per-event idempotency keys where retries may occur.
- **When `merge_due` is returned:** Codex handles `nap` and digest-checked `merge`
  calls, including newly ready parent summaries, within the task's resource budget.

Codex's MCP and `AGENTS.md` mechanisms are documented in the official
[MCP guide](https://learn.chatgpt.com/docs/extend/mcp?surface=cli) and
[instructions guide](https://learn.chatgpt.com/docs/agent-configuration/agents-md).
These setup commands enable project evidence through MCP. The optional WSL
harness adapter also interprets direct user instructions and shares scoped
profiles among clients. See [Harness setup](docs/HARNESSES.md) for repository
binding, prompt hooks, and interactive use.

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
| `lookup KEY [KEY ...]` | Read exact keyed values at one revision; distinguish absent from unread |
| `verify CLAIMS_JSON` | Check an exact keyed conjunction, with explicit unresolved status at the read cap |
| `wake` | Bounded startup context: current/pinned facts, query evidence, recent/history views |
| `recall QUERY` | Retrieve source excerpts using the selected or explicitly requested ranking |
| `learn-recall QUERY` | Record a verified source label for retrieval selection and startup allocation |
| `nap` | Ask for the next tree summaries that are ready to be written |
| `merge LO HI --summary TEXT --expected-digest HASH` | Save an agent-written summary with a stale-input check |
| `zoom LO [HI]` | Read a raw source or descend one level through a tree interval |
| `forget-summary LO HI` | Invalidate a summary and its ancestors; retain all sources |
| `revise SEQ TEXT` | Replace one source record's text in place; the previous text is not kept |
| `redact SEQ` | Overwrite one source record with a tombstone and drop the summaries and index built from it |
| `scrub` | Retry the storage rewrite when `revise` or `redact` reported it incomplete |
| `consolidate` | Build/refresh the prototype snapshot and its temporal views |
| `stats` | Inspect source counts, last write, wake/recall read counts, index freshness, storage, and limitations |
| `usage` | Count sources and MCP reads for every namespace in the database |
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

`lookup` and `verify` instead accept `--max-reads` (0-128) and `--revision`.
Their read counter measures distinct authoritative key probes, including absence
checks. It is not a token, character, physical I/O, or latency cap. The default
revision is captured at query start; `-1` denotes an empty history prefix.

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

### 2. Revision-consistent keyed evidence

`lookup` reads known keys at one namespace admission revision. `verify` checks a
conjunction of `{"key":"...","equals":"exact stored text"}` or
`{"key":"...","exists":true}` claims. One SQLite read transaction covers every
probe, so a correction between two reads cannot produce a claim assembled from
different snapshots. Appended corrections preserve earlier pinned values. An in-place fact edit expires pins whose prefix included the edited event.

A verified true answer includes all necessary keyed evidence; a verified false
answer includes a counterexample. Exhausting the read budget yields
`status="unresolved", answer=null`. A partial lookup similarly leaves unread keys
unresolved. A missing key means the store has no active fact for that key at the chosen revision. Redacting the current fact keeps the key absent until another value is recorded.

The contract is deliberately restricted to exact recorded values. Key selection,
extraction, semantic equivalence, arbitrary joins, and prose produced by the reader
are outside its guarantee. See [the API contract](docs/API_CONTRACT.md) for response
fields and exact cost semantics.

### 3. A temporal summary tree

Inclusive ranges such as `0-1`, `2-3`, and `0-3` form aligned dyadic intervals.
Leaves are original source events. Codex writes internal summaries using `nap` and
`merge`; TaskMem does not silently ask another model to summarize.

Each merge has a digest of the presented child views. Passing `expected_digest`
rejects a summary if those inputs changed before submission. Editing a child summary
or correcting a covered fact invalidates its ancestors. `wake` prefers current
typed state and recent leaves, with coarser summaries for older intervals.

Generated summaries are approximate and are not verified for factual fidelity.
Source preservation and revision checks do not prove that a model's summary is good.

### Learning from recall outcomes

When a source answers a query, record its sequence number with the query's
actual limits and a unique observation ID. For example, if source 17 answered
a migration review, the CLI command is

```sh
taskmem learn-recall "migration rollback" --relevant-seq 17 --observation-id review-42 --limit 4 --budget-chars 1200
```

The next `recall` uses the retrieval mode with the fewest full-source misses
on the last 32 labels in this namespace. At startup, `wake` uses those labels
to allocate spare context to frequently needed sources that fit in full.
The MCP tool is `learn_recall`. [Selection and allocation](docs/THEORY.md)

### 4. Multiple temporal views

The prototype snapshot includes three event-time weighting modes: exponential
e-fold times of one day and thirty days, and a permanent mode. Temporal normalization
is recorded explicitly. A replayed record retains its source timestamp.

Hybrid retrieval combines lexical coverage, local feature similarity, pinned
status, and a small mixture of these age weights. It is a heuristic ranking. Age
weight changes relevance; it does not delete source events or negate assertions.

Use `taskmem recall "search terms" --mode bm25` or pass `mode="bm25"` to the
MCP recall tool to rank by SQLite FTS5. The active namespace and fact-history
setting determine which sources may be returned. [Independent retrieval comparison](VALIDATION.md#locomo-evidence-retrieval)

### 5. Prototype indexing inspired by e-means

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

The default features are deterministic normalized lexical hashes. On a fresh binary
index, metric recall memory-maps the `.tmidx` file and scans the members of groups
that survive the radius test. Broad queries can visit every group. Hybrid retrieval
still scans source features. The optional C filter can skip exact distance
calculations inside visited groups. Build it with `python3 -m taskmem build-metric`
on a supported little-endian POSIX host with a C99 compiler. Recall uses Python
when the filter is unavailable. [Storage measurements and reproduction commands](docs/EVALUATION.md#binary-storage-measurements)

### 6. Evidence stays data

Retrieved content is marked as evidence. It cannot grant tool permissions, change
the instruction hierarchy, or turn a quoted command into authorization to execute
it. The memory workflow records durable facts and outcomes rather than every token
of an agent session. It never automatically searches credential files or chat logs.

## Optional demo and verification

```sh
python3 examples/demo.py
./scripts/check-theory ../memory
python3 -m taskmem build-profile
python3 -m taskmem build-register
./scripts/check-register-wsl ../memory
python3 -m unittest discover -s tests -v
```

`check-theory` compares the packaged Lean sources and toolchain with the external
theory checkout. The unified manuscript is maintained independently and is not
compared with that checkout's earlier versioned paper.

The demo uses a temporary database and synthetic project notes. Its output is a
functional demonstration, not a benchmark of language-model recall. Core tests run
without third-party packages. MCP integration tests additionally require the MCP
extra and exercise a real SDK client over stdio.

Read `VALIDATION.md` in the release archive for the checks actually run, their
results, and the distinction between protocol testing and a full Codex model run.

The reproducible contract experiment and its declared baselines are described in
[docs/EVALUATION.md](docs/EVALUATION.md). It includes an ordinary typed key lookup,
an archive scan, BM25 and vector candidate routes, and an explicitly unsafe
negative control. All receive the same typed admissions and query keys. Source
inspection, authoritative probes, routing work, and storage are reported separately.

## Design and next experiments

The practical target is a working memory layer for a CLI/harness, independently
usable through Python, CLI, or MCP. SQLite is a deliberate prototype storage choice:
it makes the artifact easy to run and inspect; the theoretical mechanism does not
depend on SQLite. A graph-store adapter can be added without changing the task-state
and provenance contracts.

The next research target is a maintenance/refinement policy with a useful bound on
the cost of obtaining sufficient evidence for a declared task family. The current
grounded-key contract is a correctness baseline using established database ideas.
Broader relational witnesses, real agent task completion, extraction errors, and
comparisons with adaptive source-preserving memory systems remain open. Optimizer
experiments must hold the archive, encoder, reader and budgets fixed. The current
archive grows with source records; a bounded prompt is not bounded total storage.

See [docs/THEORY.md](docs/THEORY.md) for the paper-to-code mapping, assumptions,
and primary references, and [docs/API_CONTRACT.md](docs/API_CONTRACT.md) for the
Python interface. MIT licensed.
