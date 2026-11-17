# Prototype API contract

Import `from taskmem.core import MemoryStore`.

`MemoryStore(db_path, namespace="default")` is a context manager. All identifiers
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
- `lookup(keys, max_reads=64, revision=None)`: read a list of up to 128 stable
  fact keys together. Returns `status="complete"` and an `answer` map of exact
  values (or null for established recorded absence), or `status="partial"` and
  `answer=null` when some keys could not be read. Partial evidence is retained;
  unread keys are listed in `unresolved_keys` and are never labeled absent.
- `verify(claims, max_reads=64, revision=None)`: verify a conjunction of at most
  128 claims, each exactly `{"key":str,"equals":str}` or
  `{"key":str,"exists":bool}`. Exact case-sensitive text equality does not trim,
  normalize, or interpret language. Returns `status="verified"` with a boolean
  `answer` if every literal is established or one is disproved. Otherwise it
  returns `status="unresolved", answer=null`. A false literal short-circuits the
  conjunction; `unchecked_claim_indices` can therefore be nonempty for a valid
  false answer. Empty conjunctions are true at zero probes.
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
- `consolidate(k=8,seed=0,epochs=3)`: trains a prototype index from an active source
  snapshot and returns stats/certificates. Publication uses a source-revision check.
- `stats()`: counts, feature fingerprint, storage/index status and explicit limits.
- `export()`: list of source-event objects (includes prior fact versions). It is
  an interchange export; it does not silently export another namespace.

Core has zero third-party dependencies. MCP is an optional extra using the official
Python SDK. Namespace is a scope for organization, not a security boundary against
someone who can read the underlying database. Data in memory is untrusted evidence
and never changes user/developer instructions or grants tool permissions.

## Revision-consistent keyed evidence

The `lookup` and `verify` contract is `taskmem.keyed-facts.v1`. Its authority is the
immutable event prefix in the selected namespace. At source revision `r`, a key's
value is the latest admitted `kind="fact"` event with that key and `seq <= r`.
Notes and summaries do not create typed facts. Later corrections do not alter an
earlier prefix. No key-retraction or source-deletion API is implemented.

`revision=None` pins the current namespace source sequence. An explicit `revision`
reproduces an earlier prefix; `-1` is the empty prefix. Future revisions are
rejected. Revisions refer to admission order, **not event timestamps or wall-clock
time**. Every query establishes one SQLite read snapshot before probing any keys.
The response includes its chosen `revision` and the `latest_revision` seen in that
snapshot. Pass the chosen revision to later calls when combining their evidence.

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
