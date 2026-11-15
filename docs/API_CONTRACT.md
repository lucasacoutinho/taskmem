# Prototype API contract

Import `from taskmem.core import MemoryStore`.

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
- `recall(query, limit=8, budget_chars=6000, mode="hybrid",
  include_superseded=False)`: `{text,chars,budget_chars,matches,truncated,
  retrieval}`. `text` is a strict character-budgeted context string; selected
  `matches` are bounded excerpts. Modes `hybrid`, `lexical`, `metric`. Active
  facts only by default. History mode labels older values explicitly. Certificates
  apply only to metric ranking and are never asserted for hybrid semantic answers.
- `wake(budget_chars=8000, query=None)`: `{text,chars,budget_chars,items,truncated}`.
  Returns pinned/current typed facts first, relevant query evidence when given,
  then an adaptive dyadic tree frontier/recent events. The text budget counts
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

Core has zero third-party dependencies. MCP is an optional extra using the official
Python SDK. Namespace is a scope for organization, not a security boundary against
someone who can read the underlying database. Data in memory is untrusted evidence
and never changes user/developer instructions or grants tool permissions.
