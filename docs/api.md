# TaskMem 1.0.0 evidence API

An attached lcode conversation adds original sources to default `recall` and query-directed `wake`. Pass `thread_id` only when the conversation is attached to the selected namespace. Omit it for ordinary store reads. Conversation matches carry `origin="lcode"`, `thread_id`, `item_id` and a compact `ref`. Local notes carry their namespace sequence number. Source-search matches include `offset`, exclusive `end_offset` and full source length `source_chars`, all in Unicode characters. Per-call `mode="passages"` and `mode="messages"` override the attached thread’s setting for factual recall. Both preserve source scope and citation identity. The per-call `mode="timeline"` selects completed original messages containing the exact case-sensitive query in conversation order and reports `retrieval.method="chronological_literal"`. Each excerpt contains the literal and uses the same character offsets and citations. The `retrieval.method` field distinguishes original-source search, recent messages, recorded checks, unavailable sources and ambiguous thread selection. Explicit demand options and explicit note modes retain the notes-only behavior described below. [Wire operations and source expansion](harnesses.md#original-lcode-conversation-evidence)

The finite-model families, exact keyed reads, native kernels, proof export, and persistent stream commands have a separate [interface reference](operations.md).

## Rust, CLI and MCP entry points

Rust clients open a scoped handle with `Store::open(StoreConfig::new(path, namespace))`. Use `Store::open_existing` for an existing file, `Store::open_read_only` for read-only access, or `Store::open_memory` for a process-local database. Store methods return `StoreResult<T>`.

```rust
use taskmem::domain::StoreResult;
use taskmem::service::Store;

fn read_engine() -> StoreResult<serde_json::Value> {
    let mut store = Store::open_memory("example")?;
    store.fact("storage.engine", "SQLite", Some("initial-engine"))?;
    store.lookup(&["storage.engine".into()], 1, None)
}
```

On the CLI, put `--db`, `--namespace` and `--no-create` before the command. On MCP, pass named JSON arguments. `taskmem mcp` advertises `wake`, `recall`, `note`, `fact`, `lookup`, `verify`, `zoom`, and `stats`. Use `taskmem mcp --tools full` for the extended tools. Administrative commands such as `backup`, `restore`, `archive` and `namespace purge` use the CLI.

MCP `wake` returns evidence in `items`, and `recall` returns it in `matches`. Attached reads may also return a `notice`. MCP `note` and `fact` return write receipts with event metadata. For `note`, MCP accepts common aliases such as `result` and `root_cause` and keeps the alias as a tag. The CLI and Rust API also return the rendered read `text` or the saved `event.text`, respectively.

An event ID identifies a row in the database. A sequence number identifies an admission within its namespace. Tree intervals are inclusive and zero-based. Event time is in Unix seconds and can differ from admission order.

## Evidence operations

- `note(text, kind="note", key=null, source=null, tags=null, pin=false,
  event_time=null, idempotency_key=null)`: returns `{id, seq, event, duplicate,
  merge_due}`. Event fields include `id,seq,text,kind,key,source,tags,pin,
  event_time,created_at,supersedes,active`. A fact requires a nonempty key. Updating
  a key replaces its active value and keeps its prior source event. Reusing an
  idempotency key for different input is an error. With no idempotency key, a fact
  reuses the current source only when its normalized request hash matches. That
  hash covers text, kind, fact key, source, ordered de-duplicated tags, pin and
  supplied event time. With a fresh explicit idempotency key the write creates
  a new source and binding even for identical content. Replaying either key
  with its original input returns its original source, including after supersession.
  An in-place revision or redaction of that source makes the original input
  conflict with its durable binding. Retrying cannot restore the old text.
- `lookup(keys, max_reads=64, revision=null)`: read a list of up to 128 stable
  fact keys together. Returns `status="complete"` and an `answer` map of exact
  values (or null for established recorded absence), or `status="partial"` and
  `answer=null` when some keys could not be read. Partial evidence is retained;
  unread keys are listed in `unresolved_keys` and are never labeled absent.
- `verify(claims, max_reads=64, revision=null)`: verify a conjunction of at most
  128 claims, each exactly `{"key":str,"equals":str}` or
  `{"key":str,"exists":bool}`. Exact case-sensitive text equality does not trim,
  normalize, or interpret language. Returns `status="verified"` with a boolean
  `answer` if every literal is established or one is disproved. Otherwise it
  returns `status="unresolved", answer=null`. A false literal short-circuits the
  conjunction; `unchecked_claim_indices` can therefore be nonempty for a valid
  false answer. Empty conjunctions are true at zero probes.
- `recall(query, limit=8, budget_chars=6000, mode="auto",
  include_superseded=false, demand_decay="1", demand_context="unconditional")`: `{text,chars,budget_chars,matches,truncated,
  retrieval}`. `text` is a strict character-budgeted context string; selected
  `matches` are bounded excerpts. Automatic mode uses hybrid until at least five
  feedback observations carry weight, then selects the empirical winner.
  Explicit modes are `hybrid`, `lexical`, `metric`, and `bm25`. BM25 requires SQLite FTS5. It ranks matching eligible sources by the FTS index’s database-wide term statistics, breaking ties by ascending source ID. The feedback selector records losses for hybrid, lexical and metric. Active
  facts only by default. History mode labels older values explicitly. Certificates
  apply only to metric ranking and are never asserted for hybrid semantic answers.
- `learn_recall(query, relevant_seq, observation_id, limit=8, budget_chars=6000,
  include_superseded=false, demand_decay="1", demand_context="unconditional")` records a verified source label and returns the
  three binary losses, whether this observation was a retry, and the current
  choice. Supply the limits used by the original task. Scoring uses the archive
  at label time. Reusing an observation ID with changed input is an error.
  Receipts retain hashes, sequence references, and scores. Revise and redact
  clear the affected source's allocation credit. Historical misses still count
  in the 32-observation window. The Rust selector uses the same tie order as the Lean definition.
  The optional `demand_decay` on recall, wake and learn-recall applies per observation
  of verified demand. A fraction such as `"1/2"` halves the previous label's
  weight. Uniform weighting (`"1"`) is the default. The reduced denominator
  fits in 16 bits. Selection reports exact normalized empirical miss risks,
  effective sample size and mean age relative to the next observation.
  Changing the weighting when reading a feedback receipt reruns selection on
  the same observations. A retry preserves the observation's original order.
  With `demand_context="previous_source"`, an observation receives weight only
  if its predecessor referenced the same source as the latest label. Both
  references must still be present. The oldest label can use its predecessor
  just outside the window. Unmatched positions retain their original age when
  computing exponential weights. An unseen or cleared context selects
  `unconditional_backoff`. The result reports the effective context and count
  of positively weighted observations. This empirical rule uses previously
  verified labels available at the time of the decision.
- `wake(budget_chars=8000, query=null, repository=null, demand_decay="1", demand_context="unconditional")`: `{text,chars,budget_chars,items,truncated}`.
  Returns pinned/current typed facts first, relevant query evidence when given,
  and a dyadic frontier of recent events. After feedback exists, `allocation`
  reports which additional whole sources fit, how many labels they cover, and their share of observed demand mass.
  A focused wake restricts this allocation to the top 16 query candidates.
  From 500 characters, wake reserves at least 65% of the budget for other
  evidence when given a query or when the archive contains non-priority sources.
  If facts and pinned items cannot all fit in their section, each excerpt
  uses at most 450 characters.
  The text budget counts
  Unicode characters, **not tokens**, and includes headings. Truncated records are
  explicitly marked with a source range or ID for later zoom. When the namespace has
  no readable source, `wake` and notes-archive `recall` add a `guidance` string that
  tells the agent what to save. It sits beside `text` and does not count against the budget.
- `nap(limit=1)`: `{tasks:[{lo,hi,expected_digest,children:[...],instruction}],
  pending:bool}`. Offers ready dyadic merges; never generates a summary or writes.
- `merge(lo,hi,summary,expected_digest=null)`: `{lo,hi,summary,source_digest}`.
  The interval must be an aligned, complete dyadic block; children must already
  have summaries if non-leaves. A supplied digest prevents stale/racing writes.
- `zoom(lo,hi=null)`: `{lo,hi,items:[...],leaf:bool}`. Omitted hi reads one source
  event by namespace sequence. For a valid tree interval, returns its two halves,
  including summaries when available, or source records. An unaligned interval
  can return up to 16 contiguous source events in order. Summaries label their
  source intervals; raw source events never get replaced by generated text.
- `forget_summary(lo,hi)`: invalidates the requested summary and ancestors, never
  source records; `{removed,lo,hi}`.
- `revise(seq, text)`: `{id,seq,event,changed,summaries_invalidated,
  index_invalidated,merge_due,storage_scrub}`. Replaces one source event's text in
  place and keeps no earlier text. It deletes the summaries covering `seq` and the
  namespace's prototype snapshot. Retrying the original write with its idempotency
  key is rejected. A redacted event cannot be revised.
- `redact(seq)`: `{id,seq,redacted,changed,was_current_fact,summaries_invalidated,
  index_invalidated,merge_due,storage_scrub}`. Replaces the event with a tombstone of
  kind `redacted` and text `[redacted by user]`; key, source, tags and pin are
  cleared and the idempotency key stays reserved. `recall`, `wake` and
  `consolidate` skip tombstones; `zoom`, `nap` and `export` show them. Redacting a
  fact's current value leaves the key without one; earlier versions stay as history.
- `scrub()`: `{storage_scrub:{complete,detail}}`. `revise` and `redact` rewrite the
  database file and truncate the write-ahead log so the earlier text is not left in
  free pages. `complete` is false when another connection blocked that; call
  `scrub` after it closes. Copies outside this database file are out of reach.
- `consolidate(k=8,seed=0,epochs=3)`: trains a prototype index from an active source
  snapshot and returns stats/certificates. Publication uses a source-revision check.
- `metric_refresh_due(policy)` and `refresh_metric_snapshot(policy, cancelled)`: decide
  from the committed snapshot row whether `consolidate` with the defaults is due, and
  run it. The default `RefreshPolicy` makes a snapshot due after 32 source-state
  changes, or once it is 600 seconds old and at least one change behind. A namespace
  without a snapshot counts its age from its first source. A resident MCP server checks after request
  activity, at most every 10 seconds, and rebuilds on its own connection without
  holding the writer lane. Read-only, in-memory and profile-only servers never rebuild.
  A rebuild that loses a race to a newer write publishes nothing and is retried.
- `stats()`: counts, feature fingerprint, storage/index status and explicit limits.
  `last_write_at` is the creation time of the newest source. `auto_sources` counts
  sources tagged `auto`, which the harness saved without an agent's call. `reads` holds
  `{total,with_results,empty,last_read_at,by_tool}` from the counters below.
- `record_read(tool, returned, repository=null)`: adds one read to the daily counter
  for this namespace and tool, and counts it as a hit when `returned` is positive.
  The MCP adapter buffers these updates outside the request path and reuses store connections. CLI and direct library reads bypass the MCP counters. The counter keeps
  no query or result text.
- `usage()`: `{namespaces:[{namespace,repository,sources,auto_sources,last_write_at,reads}],counted}`
  for every namespace in the database, newest activity first. It reads counts and
  times only. `repository` is the last ID an MCP session reported, or null.
- `export()`: list of source-event objects (includes prior fact versions and
  redaction tombstones). It is
  an interchange export; it does not silently export another namespace.

## Scoped profile

The profile owner defaults to the evidence namespace. To share general preferences across repositories, use the same database and set `StoreConfig::profile_owner` or the global CLI option `--profile-owner` to a common owner. Use stable canonical repository identifiers. Different owners in one database are organizational scopes for trusted callers.

- `profile(repository)` returns `repository`, `commit`, `push`, `style`, and `review_checks`. Standing Git values are `granted`, `denied`, or `unspecified`. An empty profile has unspecified Git authority, a null style, and an empty checklist.
- `interpret(text, repository, conversation, turn_id, *, source="reported", known=null, change=null, styles=null, checks=null)` interprets the whole turn. Only `source="direct"` can produce instructions. A successful new call returns `{duplicate:false, decision, profile}`. The decision kind is `accepted`, `choose_scope`, `clarify`, or `reported`. Accepted decisions include `remembered` and `current`. Current actions identify repository, action, change, intent, and the model's authorization for this turn. TaskMem never executes them.
- A conversation retains its pending scope question. Decisions across conversations update the owner's common profile in SQLite transaction order. Reusing a conversation and turn ID with the same input returns `{duplicate:true, decision:{kind:"duplicate"}}`. Reuse with different input is an error. A missing engine or unsuccessful evaluation rolls back the turn.
- `wake(..., repository="Y")` adds a structured `profile` to the normal result. The character budget applies to `text`. MCP exposes this read and `profile(repository)`; direct ingestion belongs to the authenticated host. A database upgraded from schema 1 starts with empty scoped profiles. Existing notes, facts, revisions, summaries, and exports keep their evidence semantics. The scoped journal stores typed events, pending questions and retry receipts separately from the source archive.

The Rust store uses bundled SQLite through `rusqlite`. The stdio server uses `rmcp`. Database file permissions govern access to every namespace in the file. Recalled content is untrusted historical evidence.

## Revision-consistent keyed evidence

The `lookup` and `verify` contract is `taskmem.keyed-facts.v1`. Its authority is the
event history of the selected namespace. A present key resolves to its latest
fact at the chosen prefix. Redacting the current fact makes the key absent.
A later admission with that key makes it present again.

An omitted revision pins the current state. A revision counts event admissions
and in-place fact edits, starting at -1 for the empty namespace. Each query
returns its revision, the latest revision, and the inclusive event sequence
bound in `source_seq_limit`. All of its probes share a SQLite read snapshot.
Supply its revision on related calls. Appended corrections preserve older
pins. Revising or redacting a fact expires historical pins whose prefix included
that fact. An expired or future revision raises an error. Request the current
revision to start a new consistent read.

Each evidence record contains `key`, `exists`, `value`, `source_id`, `source_seq`,
`source`, and `certificate`. A present value has `certificate=latest_fact_at_revision`;
an absent key has `certificate=no_fact_at_revision` and null source/value fields.
These labels describe the trusted local lookup that produced the result. They are
not cryptographic attestations or an interface for accepting caller-supplied proofs.
Verification also returns per-literal `checks` and a `reason`.

`max_reads` is an integer from 0 through 128. The query charges one logical
authoritative key probe per distinct inspected key, including a missing key.
Duplicate-key claims reuse the first probe. The response reports `reads_used`.
Metadata reads, database initialization/index maintenance, routing work, output
bytes, physical I/O, and CPU time are outside this counter and must be accounted
separately in an application or experiment. This is not the character budget used
by `recall`/`wake`; keyed evidence returns exact admitted values, up to the existing
per-fact text limit.

Closed-world absence means no fact was recorded for that key in the selected
prefix. The result does not establish a fact about the external world. Extraction,
key selection, arbitrary joins, natural-language entailment, and prose added by a
reader are outside the contract. All evidence remains untrusted historical data
for instruction and permission purposes.
