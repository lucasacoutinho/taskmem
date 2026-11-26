# Using TaskMem with Codex

Set up TaskMem once, then give Codex ordinary project tasks. With the MCP server and project instructions in place, Codex manages memory during its work: `wake` at task startup, focused `recall` before decisions that depend on prior work, `note` or `fact` after durable results, and `nap` → `merge` when a write reports `merge_due`. The user does not need to run those commands during everyday use.

The MCP server uses the official Python SDK over standard input/output. TaskMem itself runs no model and needs no API key; Codex writes the summaries as part of the current task. A CLI is also available for optional inspection and testing.

This is a prototype with local hashed text features. Index distances are meaningful within that feature representation, and do not certify semantic relevance or answer correctness. Original source events remain available when summaries or startup views omit details.

## One-time setup

From the source directory, choose a project namespace and a new installation directory, then install and explicitly register the server:

```sh
sh scripts/install.sh --prefix "$HOME/.local/share/taskmem" \
  --db "$HOME/.taskmem/project-memory.sqlite3" --namespace my-project \
  --register-codex taskmem
```

The registration flag implies `--mcp`. The installer refuses an existing installation directory or an existing MCP server name. Python 3.10+ with `venv` and `pip` is required; installation may download Python build tools and SDK dependencies.

Print the agent instructions:

```sh
"$HOME/.local/share/taskmem/venv/bin/taskmem" codex-block
```

Copy that text into the target project's `AGENTS.md`, preserving its other instructions. Start a new Codex session in that project; `codex mcp list` can confirm the registration. Continue with ordinary requests such as implementing a feature or investigating a bug. You do not need a separate prompt asking Codex to remember each result.

The agent checks the `merge_due` result of writes, reads tasks from `nap`, submits faithful summaries with the returned `expected_digest`, and checks for newly ready parent intervals. Maintenance uses the task's available time and context budget; original evidence remains available if work is deferred. Retrieval, provenance checks, corrections, and idempotent writes remain within the configured project scope and the current instruction hierarchy.

## Setup alternatives and configuration

### Install without registration

If you prefer to register the server separately, install only:

```sh
sh scripts/install.sh --mcp --prefix "$HOME/.local/share/taskmem"
```

The installer creates an isolated virtual environment under the new destination and installs the package there. It refuses to overwrite an existing destination. Python 3.10+ with `venv` and `pip` is required; package installation may download build tools and the optional SDK dependencies. The core CLI has no third-party runtime dependencies.

The default invocation leaves Codex configuration and shell startup files unchanged. Use the printed absolute CLI path, or intentionally add its `venv/bin` directory to your own `PATH`. A basic installation without the MCP extra is available by omitting `--mcp`.

For development, use an existing virtual environment and install from the project directory:

```sh
python -m pip install -e '.[mcp]'
python -m taskmem --help
```

### Choose a database and namespace

The defaults are `~/.taskmem/memory.sqlite3` and namespace `default`. Set `TASKMEM_DB` and `TASKMEM_NAMESPACE`, or pass `--db` and `--namespace` **before** the CLI command. MCP also accepts these options. Paths beginning with `~` are expanded.

The store is created on the first memory call, so everyday agent use requires no separate `init` command.

Each namespace has its own history, current keyed facts, summaries and index. It is an organizational scope, not an access-control boundary for a person or process that can read the database. A CLI call and an MCP server must point to the same database and namespace to share memory.

### Register the MCP server separately

If you installed without `--register-codex`, register the server with an absolute interpreter path so it does not depend on your shell's current virtual environment:

```sh
codex mcp add taskmem -- \
  "$HOME/.local/share/taskmem/venv/bin/python" -m taskmem.mcp_server \
  --db "$HOME/.taskmem/project-memory.sqlite3" --namespace my-project
codex mcp list
```

The equivalent CLI convenience entry point is `taskmem --db PATH --namespace NAME mcp` (or `python -m taskmem --db PATH --namespace NAME mcp`). Global options precede `mcp`. It starts the same stdio server and requires the same optional SDK extra.

The registration command changes the chosen Codex MCP configuration. Use either the combined setup above or this separate registration route; the installer cannot reuse an existing destination.

Alternatively, adapt `integrations/codex.toml.example` in the configuration scope you intend. It contains the equivalent `[mcp_servers.taskmem]` entry. The package does not modify configuration or activate itself when imported.

Official references: [Codex MCP configuration](https://developers.openai.com/codex/mcp) and [Codex project instructions with AGENTS.md](https://developers.openai.com/codex/guides/agents-md). These pages currently resolve to the [MCP guide](https://learn.chatgpt.com/docs/extend/mcp?surface=cli) and [AGENTS.md guide](https://learn.chatgpt.com/docs/agent-configuration/agents-md). This integration uses documented MCP registration and project instructions. It does not install lifecycle hooks or claim that startup/exit calls happen automatically.

### Project instructions

Read [AGENTS.md](../AGENTS.md) for the agent workflow. The root file supplies these
instructions for work in the TaskMem checkout. To use memory in another project,
add the block to that project's `AGENTS.md`, preserving its existing instructions,
and configure the MCP server for that project's database and namespace.

The same block is mirrored in
[integrations/AGENTS.fragment.md](../integrations/AGENTS.fragment.md) and packaged
as `taskmem/codex_instructions.md`; `codex-block` prints it from a normal package
installation. Registering the server and installing the project instructions are
the two parts of the one-time setup.

`codex-block` prints text and modifies no file. The fragment directs the agent to manage startup context, relevant retrieval, durable decisions, keyed fact revisions, and pending summaries. It preserves the current user/developer authority and does not forbid subagents. Shared events can use a stable per-event `idempotency_key` to avoid duplicate writes.

Codex performs these calls through its normal tool use. The workflow is instruction-driven; no runtime hook forces a call at process startup or exit. The MCP server repeats the write step in its instructions, in the `wake` and `note` tool descriptions, and in the result of a read on an empty store, so a project without the block still learns to save. The optional [Stop hook](HARNESSES.md) keeps the final reply of each interactive turn as a note. If the tools are unavailable or a write fails, the instructions require the agent to avoid claiming that it saved memory. A paid or authenticated Codex model run is separate from TaskMem's local operation.

## Optional CLI inspection and testing

The following reference and examples are for inspecting memory, troubleshooting, or testing the package. They are not a daily user checklist. The configured agent uses the MCP tools as part of ordinary work.

### Command reference

In a bound repository the MCP tools include `profile`, `note`, `fact`, `lookup`, `verify`, `recall`, `learn_recall`, `wake`, `nap`, `merge`, `zoom`, `consolidate`, and `stats`. Tool names may be displayed with the configured server prefix by the client. Each call uses the configured namespace.

| CLI command | Purpose | Important options |
|---|---|---|
| `note TEXT` | Append a durable source event | `--kind`, `--key`, `--source`, repeatable `--tag`, `--pin`, `--idempotency-key` |
| `fact KEY TEXT` | Revise a stable fact key and retain previous versions | Same provenance, pin and deduplication options |
| `lookup KEY [KEY ...]` | Read exact recorded values together | `--revision`, `--max-reads` |
| `verify CLAIMS_JSON` | Verify an AND of exact-value/existence claims | `--file` / `--stdin` for JSON; `--revision`, `--max-reads` |
| `recall QUERY` | Find evidence | `--mode auto\|hybrid\|lexical\|metric\|bm25\|messages\|passages\|timeline`, `--limit`, `--budget-chars`, `--include-superseded`, `--text-only`, `--stdin` or `--file` |
| `learn-recall QUERY` | Label a verified source | `--relevant-seq`, `--observation-id`, original recall limits |
| `wake` | Read startup context | `--query`, `--budget-chars`, `--text-only` |
| `nap` | Read pending summary tasks | `--limit` |
| `merge LO HI SUMMARY` | Store a summary | `--summary TEXT` as an alternative input; `--expected-digest`; inclusive zero-based interval |
| `zoom LO [HI]` | Read a source event or expand a summary | Namespace-local sequence numbers |
| `consolidate` | Build a local prototype index | `--k` / `--clusters`, `--seed`, `--epochs` |
| `stats` | Inspect status, last write, read counts and limitations | Selected namespace |
| `usage` | Count sources and MCP reads per namespace | Whole database; reads no source text |
| `export` | Export original events and fact history as a JSON list | Selected namespace |
| `forget-summary LO HI` | Invalidate a summary and its ancestors | Original events remain |
| `revise SEQ TEXT` | Replace one source event's text in place | `--stdin` or `--file`; no earlier text is kept; CLI only |
| `redact SEQ` | Overwrite one source event with a tombstone | Drops covering summaries and the index; CLI only |
| `scrub` | Retry the storage rewrite after an incomplete `revise` or `redact` | Selected database |
| `init` | Initialize the selected database | Global `--db`, `--namespace`; not with `--no-create` |
| `codex-block` | Print the optional project instructions | No database access or file changes |
| `mcp` | Start the optional MCP server over stdio | Global `--db`, `--namespace`; requires `[mcp]` |

For `note`, `fact`, and `merge`, supply text once: as the positional argument, `--file PATH`, or `--stdin`. For `merge`, `--summary TEXT` is another mutually exclusive alternative. `--file -` also reads stdin; piped input is accepted when no text argument is given. Files use UTF-8. An `--event-time` on notes/facts accepts finite Unix seconds or an ISO-8601 timestamp with an explicit timezone, such as `2026-11-15T12:00:00Z`. MCP `event_time` uses numeric Unix seconds. Event time and insertion order are separate.

Normal command output is JSON. `--text-only` prints exactly the context string without extra JSON or a newline. Character budgets apply to the `text` field, not the entire JSON envelope, and count Unicode characters rather than model tokens. Zero budget returns empty context. Store errors return nonzero status and an error object on stderr; argument syntax errors use argparse's standard diagnostics.

### Exact keyed checks

When the relevant stable keys are known, the agent instructions now direct Codex
to use `lookup` or `verify`. These tools read one admission-order source revision.
The returned `revision` can be passed to later related calls after intervening
writes. A revision is a namespace-local sequence number, not a timestamp.

For optional inspection:

```sh
taskmem --namespace demo lookup project.database --max-reads 1
taskmem --namespace demo verify '[{"key":"project.database","equals":"SQLite"}]' --max-reads 1
taskmem --namespace demo verify --file claims.json --revision 1 --max-reads 8
```

For MCP, pass `keys` as a list of strings to `lookup`, or `claims` as a list of
`{"key":str,"equals":str}` / `{"key":str,"exists":bool}` objects to `verify`.
`revision` defaults to the current snapshot; `-1` is the empty prefix. The examples
compare exact stored text; no normalization or natural-language entailment occurs.

`verified` with `answer=false` is a proved counterexample within recorded-state
semantics. `unresolved` with `answer=null` means the budget could not establish the
query; `partial` lookup similarly distinguishes unread keys from recorded absence.
The agent must preserve this distinction. `max_reads` counts up to 128 distinct
authoritative key probes, including absence checks; it does not cap output bytes,
physical I/O, or total time. Connection initialization, index/routing work and
reader use remain separate costs. These tools verify stored claims, not external
truth or arbitrary relations. See [the API contract](API_CONTRACT.md).

### Optional manual memory cycle

These examples assume the installed `taskmem` executable is on your chosen `PATH`. Use a new namespace if you want the first two events to have sequences 0 and 1.

```sh
taskmem --namespace demo note 'Selected SQLite for local persistence.' \
  --kind decision --source docs/design.md --idempotency-key demo-decision-1
taskmem --namespace demo fact project.database 'SQLite' --pin
taskmem --namespace demo wake --budget-chars 3000 --text-only
taskmem --namespace demo recall 'database decision' --budget-chars 2000
taskmem --namespace demo nap --limit 1
```

`nap` returns the ready interval, source children and `expected_digest`. Read those sources and write a faithful summary. Substitute the returned interval and digest in this example:

```sh
taskmem --namespace demo merge 0 1 \
  'The project selected SQLite for local persistence; project.database is SQLite.' \
  --expected-digest DIGEST_FROM_NAP
taskmem --namespace demo zoom 0 1
taskmem --namespace demo consolidate --k 4 --epochs 3
taskmem --namespace demo stats
```

The bounds are source sequence numbers, not global event IDs. A stale digest must be resolved by reading the task again. `consolidate` builds a routing index from source evidence; it does not replace the source log or generate prose summaries. It is optional for ordinary storage and lexical retrieval.

## Removal and data portability

Remove an intentionally registered server with:

```sh
codex mcp remove taskmem
```

Remove the TaskMem fragment from the project instructions if you added it. Delete the installation directory you selected to uninstall the program. The default database is outside that directory and remains intact; custom databases inside an installation directory would be deleted with it.

`taskmem export` provides namespace-scoped source events including prior fact versions. For a complete backup, stop writers, take a consistent SQLite backup, and copy the matching `<database>.sidecars` directory before restarting writers. Restore the pair together. The `.tmreg` files hold the current state of arena-backed models. The prototype does not include a source-event deletion command.

## Troubleshooting

If Codex cannot start the server, confirm the registered absolute interpreter exists and that its environment includes the `[mcp]` extra. Run that interpreter with `-m taskmem.mcp_server --help` to check the entry point without opening a protocol session. A normal stdio server waits for MCP input; its stdout is reserved for the protocol.

If memory seems missing, compare the database and namespace in CLI options, environment variables, and the MCP configuration. Prior keyed fact values are omitted by default; use `recall --include-superseded` or `export` when investigating history. A stale or absent routing index can be rebuilt with `consolidate`; inspect `stats` for its status.
