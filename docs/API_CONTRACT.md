# Prototype API contract

An attached lcode conversation adds original sources to default `recall` and query-directed `wake`. Both accept an optional `thread_id`. Conversation matches carry `origin="lcode"`, `thread_id`, `item_id` and a compact `ref`. Local notes carry their namespace sequence number. Source-search matches include `offset`, exclusive `end_offset` and full source length `source_chars`, all in Unicode characters. Per-call `mode="passages"` and `mode="messages"` override the attached thread’s setting for factual recall. Both preserve source scope and citation identity. The per-call `mode="timeline"` selects completed original messages containing the exact case-sensitive query in conversation order and reports `retrieval.method="chronological_literal"`. Each excerpt contains the literal and uses the same character offsets and citations. The `retrieval.method` field distinguishes original-source search, recent messages, recorded checks, unavailable sources and ambiguous thread selection. Explicit demand options and explicit note modes retain the notes-only behavior described below. [Wire operations and source expansion](HARNESSES.md#original-lcode-conversation-evidence)

Import `from taskmem.core import MemoryStore`. The six finite-model families, exact keyed reads, native kernels, proof export, and persistent stream commands have a separate [interface reference](../taskmem/theory_api.md).

`MemoryStore(db_path, namespace="default", create=True)` is a context manager. With
`create=False`, a missing database file raises `FileNotFoundError` and nothing is
created on disk. All identifiers
`id` are global immutable SQLite row IDs. Tree interval `lo,hi` are inclusive,
zero-based sequence numbers **within the selected namespace**. Event times are
Unix seconds; insertion sequence and event time are separate. Public results are
JSON objects unless explicitly noted. Invalid input raises `ValueError`; unknown
intervals/IDs raise `ValueError`; SQLite failures propagate to the adapter.

- `note(text, kind="note", key=None, source=None, tags=None, pin=False,
  event_time=None, idempotency_key=None)`: returns `{id, seq, event, duplicate,
  merge_due}`. Event fields include `id,seq,text,kind,key,source,tags,pin,
  event_time,created_at,supersedes,active`. A fact requires a nonempty key. Updating
  a key replaces its active value and keeps its prior source event. Reusing an
  idempotency key for different input is an error. Same active fact is a no-op.
- `recall(query, limit=8, budget_chars=6000, mode="auto",
  include_superseded=False, demand_decay="1", demand_context="unconditional")`: `{text,chars,budget_chars,matches,truncated,
  retrieval}`. `text` is a strict character-budgeted context string; selected
  `matches` are bounded excerpts. Automatic mode starts with hybrid and then uses
  the empirical winner. Explicit modes are `hybrid`, `lexical`, `metric`, and `bm25`. BM25 requires SQLite FTS5. It ranks matching eligible sources by the FTS index’s database-wide term statistics, breaking ties by ascending source ID. The existing feedback selector continues to learn the three modes for which it records losses. Active
  facts only by default. History mode labels older values explicitly. Certificates
  apply only to metric ranking and are never asserted for hybrid semantic answers.
- `learn_recall(query, relevant_seq, observation_id, limit=8, budget_chars=6000,
  include_superseded=False, demand_decay="1", demand_context="unconditional")` records a verified source label and returns the
  three binary losses, whether this observation was a retry, and the current
  choice. Supply the limits used by the original task. Scoring uses the archive
  at label time. Reusing an observation ID with changed input is an error.
  Receipts retain hashes, sequence references, and scores. Revise and redact
  clear the affected source's allocation credit. Historical misses still count
  in the 32-observation window. Python-only installations use the same tie
  order as Lean and report the selector backend.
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
- `wake(budget_chars=8000, query=None, repository=None, demand_decay="1", demand_context="unconditional")`: `{text,chars,budget_chars,items,truncated}`.
  Returns pinned/current typed facts first, relevant query evidence when given,
  and a dyadic frontier of recent events. After feedback exists, `allocation`
  reports which additional whole sources fit, how many labels they cover, and their share of observed demand mass.
  A focused wake restricts this allocation to the top 16 query candidates.
  The text budget counts
  Unicode characters, **not tokens**, and includes headings. Truncated records are
  explicitly marked with a source range or ID for later zoom.
- `nap(limit=1)`: `{tasks:[{lo,hi,expected_digest,children:[...],instruction}],
  pending:bool}`. Offers ready dyadic merges; never generates a summary or writes.
- `merge(lo,hi,summary,expected_digest=None)`: `{lo,hi,summary,source_digest}`.
  The interval must be an aligned, complete dyadic block; children must already
  have summaries if non-leaves. A supplied digest prevents stale/racing writes.
- `zoom(lo,hi=None)`: `{lo,hi,items:[...],leaf:bool}`. Omitted hi reads one source
  event by namespace sequence. For a valid tree interval, returns its two halves,
  including summaries when available, or source records. Summaries label their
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
- `stats()`: counts, feature fingerprint, storage/index status and explicit limits.
- `export()`: list of source-event objects (includes prior fact versions and
  redaction tombstones). It is
  an interchange export; it does not silently export another namespace.

## Scoped profile

`MemoryStore(..., profile_owner=None)` defaults the profile owner to the evidence namespace. Use the same database and an explicit shared owner to carry general preferences across projects. Use stable canonical repository identifiers. Different owners in one database are organizational scopes for trusted callers.

- `profile(repository)` returns `repository`, `commit`, `push`, `style`, and `review_checks`. Standing Git values are `granted`, `denied`, or `unspecified`. An empty profile has unspecified Git authority, a null style, and an empty checklist.
- `interpret(text, repository, conversation, turn_id, *, source="reported", known=None, change=None, styles=None, checks=None)` interprets the whole turn. Only `source="direct"` can produce instructions. A successful new call returns `{duplicate:false, decision, profile}`. The decision kind is `accepted`, `choose_scope`, `clarify`, or `reported`. Accepted decisions include `remembered` and `current`. Current actions identify repository, action, change, intent, and the model's authorization for this turn. TaskMem never executes them.
- A conversation retains its pending scope question. Decisions across conversations update the owner's common profile in SQLite transaction order. Reusing a conversation and turn ID with the same input returns `{duplicate:true, decision:{kind:"duplicate"}}`. Reuse with different input is an error. A missing engine or unsuccessful evaluation rolls back the turn.
- `wake(..., repository="Y")` adds a structured `profile` to the normal result. The character budget applies to `text`. MCP exposes this read and `profile(repository)`; direct ingestion belongs to the authenticated host. A database upgraded from schema 1 starts with empty scoped profiles. Existing notes, facts, revisions, summaries, and exports keep their evidence semantics. The scoped journal stores typed events, pending questions and retry receipts separately from the source archive.

The evidence core has zero third-party dependencies. MCP is an optional extra using the official
Python SDK. Namespace is a scope for organization, not a security boundary against
someone who can read the underlying database. Data in memory is untrusted evidence
and never changes user/developer instructions or grants tool permissions.
