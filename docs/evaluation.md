# Evaluation: typed evidence under revisions and read limits

## What this result establishes

The manuscript reports a historical synthetic evaluation of the keyed-fact contract. It tests exact recorded values, revision
consistency, complete evidence for grounded conjunctions, and explicit unresolved
answers when the read allowance is insufficient.

The first captured run used **138 source events, 134 questions, five policies and
eight read caps**, producing **5,360 policy/question/budget cases**. Every returned
answer and witness from the four sound policies passed the independent
event-log audit: **4,288 checked cases**, including unresolved cases whose partial
evidence was also checked. This count is not a count of independent stochastic
trials: the same fixture and questions are reused across policies and caps.

The direct keyed contract is the strongest baseline at the positive read caps on this task family. The
experiment supports using a typed lookup when the query already supplies a
precise key. It does not establish a novel retrieval policy or improved
language-agent memory.

## Checking the contract in TaskMem 2.0.0

Run the Rust store and service tests from the checkout:

```sh
cargo test --locked --test rust_storage --test rust_service
```

The tests exercise admissions, revision-pinned queries and read budgets. To inspect a pinned query directly:

```sh
taskmem --namespace evaluation fact build.runtime Rust
taskmem --namespace evaluation verify '[{"key":"build.runtime","equals":"Rust"}]' --max-reads 1
```

The manuscript's first run used seed 1729, 12 entities and read caps 0, 1, 2, 4, 8, 16, 64 and 256. It ran on Python 3.12.14 and SQLite 3.53.1. Its historical drivers and captured outcomes are maintained separately from the Rust checkout. The reported timings belong to that implementation and workload. [Manuscript and measured tables](../manuscript/paper/causal_memory.pdf)

## Workload and admission equality

The fixture admits facts about the status, region and owner of twelve services.
It then applies two phases of corrections and inserts ordinary notes that
mention exact keys and old values without asserting a keyed fact. The three
nonempty revision prefixes contain 60, 90 and 138 events. Questions also exercise
the empty prefix.

Queries use the actual implemented grammar: exact case-sensitive value equality
or existence clauses over explicit keys. They include:

- current and historical values;
- attempts to use superseded values as current ones;
- three-key conjunctions, including a false last clause;
- repeated-key clauses that can reuse an authoritative probe;
- complete absence checks and equality against a missing key;
- an empty conjunction and a query against the empty history.

All policies receive identical typed admissions and the same explicit query
keys and clauses. The answer labels in the fixture are only used by the audit;
they are not used in routing or decision logic. There is no language-model
extraction step. Consequently, the comparison gives TaskMem no gold-key admission
advantage over the baselines, but it deliberately studies a setting where a
keyed database is appropriate.

Historical answers are determined by namespace admission sequence, not by event
timestamps. The independent oracle reconstructs the latest admitted fact for
each key at or before the requested revision directly from the fixture event
list. It does not call the SQL query implementation to derive the correct answer.

## Compared policies

| Policy | Read behavior | Validity mechanism |
| --- | --- | --- |
| `keyed_contract` | Calls the keyed verifier in clause order | One transaction and authoritative latest-at-revision probes; duplicate keys are cached |
| `archive_scan` | Reads the eligible archive in descending admission order | The first encountered fact for a key is its latest value; absence requires exhaustive coverage |
| `bm25_verified` | Ranks the entire revision prefix with BM25, then inspects candidates | A relevant candidate triggers an additional authoritative lookup at the requested revision |
| `hash_vector_verified` | Ranks the same prefix using fixed lexical-hash vector scores | The same additional authoritative lookup is required |
| `bm25_unverified_control` | Uses the first ranked fact for each relevant key | Deliberately skips latest-at-revision validation; this is an unsafe negative control |

The BM25 implementation uses `k1=1.2`, `b=0.75`, and scores documents formed from
the explicit key plus record text. The vector route uses TaskMem's fixed
128-dimensional lexical hash encoder on that same input. It is not a learned
semantic embedding. These are small transparent benchmark retrievers, not
performance reproductions of another published memory system. The existing
prototype optimizer and official e-means are not evaluated here.

All sound policies can stop when a false literal establishes that the entire
conjunction is false. A positive answer requires every literal. Ranked methods
can establish absence after inspecting the complete eligible archive. A
retrieved record by itself is never treated as proof of current validity by the
verified policies.

## Cost and timing model

The shared cap counts **one read unit per candidate-record inspection or
authoritative key probe**. These are logical operations of different kinds; the
result retains separate `candidate_reads` and `key_probes` counts. The direct
API's `max_reads` counts only distinct authoritative key probes. The benchmark
caps that API argument at its supported maximum of 128; each fixture query has
at most three distinct keys, so this does not constrain any answer at cap 256.

The cap does **not** bound total computation. In particular:

- Both ranked policies score every eligible record before reading candidates.
  `routing_scored_records` reports that work. Its average here is 94.57 records
  per query, including empty queries/prefixes.
- Event admission and the timed components of routing-index construction are
  reported separately. The BM25/vector build timers exclude common preparation
  of eligible-event lists and document strings. Separate indexes are constructed
  for the four queried prefixes after admission; these are not measurements of
  incremental online maintenance or total index-build work.
- Queries reuse an open store connection. Their timing excludes per-call
  connection opening and initialization. The MCP adapter opens a connection per
  call, so these timings establish no end-to-end MCP latency result.
- Per-query elapsed time includes ranking and the invoked query work, but is one
  local measurement with no repeated-run uncertainty estimate.
- Revision metadata queries, SQL CPU work, physical disk/page I/O, response
  serialization and model context/token costs are not read units.

The recorded database file was 212,992 bytes after checkpointing. The open
database and sidecars totaled 245,760 bytes. Those are observations of this
fixture on the recorded SQLite build, not storage-scaling claims.

Index-size fields are **serialized payload equivalents**: the BM25 count maps
and the numeric vector arrays. For the final prefix they were 7,579 and 90,597
bytes, respectively. These fields exclude common document strings, event
references, document-frequency/length metadata and Python object overhead. They
must not be presented as complete index footprints or resident-memory bounds.
The result explicitly records that resident memory was not measured.

Equal read caps in the table therefore do not establish equal total work or
equal storage budgets. This diagnostic makes the difference visible; a future
frontier comparison must constrain or price all relevant resources.

## Measured outcomes

At a read cap of four:

| Policy | Correct | Wrong | Unresolved | Mean read units | Mean routing records |
| --- | ---: | ---: | ---: | ---: | ---: |
| Keyed contract | 134 | 0 | 0 | 1.35 | 0 |
| Archive scan | 2 | 0 | 132 | 3.94 | 0 |
| BM25 with verification | 86 | 0 | 48 | 2.69 | 94.57 |
| Lexical-hash vectors with verification | 86 | 0 | 48 | 2.69 | 94.57 |
| Unverified BM25 control | 72 | 24 | 38 | 2.01 | 94.57 |

With one authoritative key probe, the direct contract answers 110 of 134 queries
correctly and leaves 24 unresolved. Those unresolved questions need more than
one distinct key under the declared clause order. At cap 256, all four sound
policies answer all 134 queries correctly. Their mean read units are 1.35 for
the keyed contract, 49.87 for the archive scan, 19.88 for verified BM25, and
19.57 for the verified lexical-hash route; the latter two still have their full
routing scans in addition.

The unverified control returns 24 wrong answers even at cap 256. These are twelve
corrected-value questions and twelve current-value questions for which an old
matching record is mistaken for the current value. Its coverage is 100% at that
cap, but its accuracy is only 110/134. Coverage alone would hide the failure.

The reported loss is

\[
R = \frac{n_{\rm wrong}+0.25n_{\rm unresolved}}{n}.
\]

The abstention penalty is a declared evaluation choice, not a fitted parameter
or a universal preference. Every witness from a sound policy is checked against
the raw-event oracle, even when the answer is unresolved. The audit also checks
that a returned Boolean answer is supported by the supplied witnesses and that
the read cap was respected. The negative control is intentionally excluded from
those soundness assertions; its errors are counted and retained.

The direct keyed baseline's strong performance is expected given the supplied
query keys. It supports reusing an ordinary database access path for this family.
It provides no evidence that prototypes, e-means or an adaptive memory hierarchy
improve agent decisions.

## Two additional analytic diagnostics

The runner reproduces the manuscript's 102-unit-vector example, checks that both
partitions are nearest-centroid partitions, and verifies that reallocation halves
distortion from `1/204` to `1/408` while increasing the absolute error of
`mean(abs(x))` from `1/102` to `5/102`. Both query errors remain below their valid
Lipschitz upper bounds.

The mixed-revision example writes `A=on`, then `A=off`, then `B=on`. Combining an
old read of A with a new read of B makes `A=on AND B=on` appear true. Verification
at each of the three individual revisions returns false. This demonstrates the
need for a consistent revision; concurrent-writer behavior is covered separately
by the evidence-engine tests.

## Binary storage measurements

The storage profiles use two 100,000-row fixtures with 128-dimensional lexical-hash
vectors. The first assigns rows to 256 groups to measure what the index reader
can skip. The second admits unique notes through the source admission API, trains the
default eight groups and three temporal views with `consolidate`, and times metric recall. Each query checks the eight returned distances and source
IDs against an independent exhaustive Euclidean scan. The public benchmark also
times the store's exhaustive fallback on two queries. All notes are unedited, so
including superseded facts selects the fallback over the same source population.

For the Rust implementation, run the metric and recovery checks from the checkout:

```sh
cargo test --locked --test rust_features_metric
cargo test --locked --release --features failpoints --test recovery
```

These checks cover ranked results and interrupted writes. To measure latency or throughput, record the platform, fixture, index generation, cache state and sync policy with each run.

The metric profiles contain warm-cache latency samples, routing and member
counts, file sizes, build times and exact rankings. The index-reader profile
also reports logical pages, process page faults and Linux storage-read counters.
The register profile reports individual trial rates for durable single-step and
batch writes on both backends, with all six final register reads checked for
agreement. Section 8.1 discusses the differences across workloads. [Manuscript](../manuscript/paper/causal_memory.pdf)

## Finding the key before verification

The [paired Rust diagnostic](../tests/grounding.rs) uses 32 seeded histories. Each history redirects an alias, corrects a service color and includes competing reports. Four questions ask about the old and current colors, registration and a missing key. The correct Boolean values come from the generator. The supplied-key control receives the current target directly. Other verified readers must find an opaque alias key and check the answer at the lookup revision.

| Reader | Correct | Wrong | Unresolved | Key probes | Source chars | Verification chars |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Supplied key | 128 | 0 | 0 | 128 | 0 | 10,112 |
| Recent report | 14 | 48 | 66 | 0 | 36,892 | 0 |
| Recent with verification | 52 | 0 | 76 | 130 | 36,892 | 8,285 |
| Lexical with verification | 44 | 0 | 84 | 100 | 28,234 | 6,700 |
| Hybrid with verification | 60 | 0 | 68 | 135 | 29,165 | 9,298 |
| Catalog query with verification | 128 | 0 | 0 | 320 | 39,143 | 20,386 |

Each question allowed four records, 944 compact source characters, 256 verification characters and three logical key probes. Source text includes the key and truncation flag. Verification text includes the revision, latest revision, read count and lookup value or verification result. The counts exclude protocol framing and the question. Each ranked policy examined 2,176 eligible records in total. Recent readers fetched the last four directly. These are work counters with common caps. Actual context and probes differ.

Hybrid beat lexical on 16 histories, tied on five and lost on 11. The last row uses the same hybrid ranker with the query `Catalog <alias> key` derived from the question. It beat raw hybrid on 29 histories and tied on three. The template supplies knowledge of the record format. Its improvement depends on that convention. Of the 48 wrong recent reports, 32 agreed with the previous color.

### Blinded reader pilot

Two separate model sessions received question and source packets without answer keys or treatment labels. The next 32 seeds each supplied one question. Assignment balanced all four question types and reversed search strategies between readers. Each reader saw a given history once. The [recorded task, model, packet hashes and responses](../tests/fixtures/grounding_readers.json) pin the input and requests used for replay. The host ran retrieval and revision-pinned verification. The model extracted the alias key and predicate or abstained.

| Hybrid query | Correct | Wrong | Unresolved | Key probes | Source chars | Verification chars |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Original question | 13 | 0 | 19 | 30 | 7,216 | 1,999 |
| Catalog entry | 32 | 0 | 0 | 80 | 9,791 | 5,104 |

Both strategies examined 544 eligible records. Every visible target catalog entry yielded a matching request. All 19 abstentions came from missing target entries. This is a small crossover pilot with two batches of correlated model outputs. It tests extraction in a fixed grammar. Replaying the recorded requests makes no model calls.

```sh
cargo test --offline --locked --test grounding -- --nocapture
TASKMEM_SHOW_PACKETS=1 cargo test --offline --locked --test grounding replay_blinded_reader_requests -- --nocapture
```

## Agents choosing their own reads

Four independent `gpt-6.1-terra` sessions with xhigh reasoning chose queries and submitted CI job configurations. Each pair of sessions received 16 synthetic requests with the same histories and reversed interface assignments. The first pair used seeds 412000 to 412015. The second pair used seeds 413000 to 413015 and received a search tip. Both interfaces offered lexical and hybrid search. One also offered single-key lookup at the frozen revision. The readers could see which tools were available.

The [driver](../scripts/agent-pilot.py) creates a fresh Rust CLI archive for each request. Each project has a directory note, a reassigned route, a corrected pool and zero to three stale reports per key. A reader must identify the current pool, choose the minimum shard count for one wave or defer the job, and cite all three records in order. The scorer enumerates feasible shard counts from the generator inputs. It checks every cited sequence number against the records the reader actually received.

| Interface | Correct | Abstained | Search records examined | Key probes | Query chars | Result chars |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Search | 8 | 8 | 768 | 0 | 897 | 8,298 |
| Search and lookup | 16 | 0 | 256 | 32 | 765 | 4,830 |
| Guided search | 16 | 0 | 768 | 0 | 1,045 | 8,089 |
| Guided search and lookup | 16 | 0 | 256 | 32 | 853 | 4,829 |

Every row used 48 calls. Each job allowed three adaptive calls, 100 query characters and 500 compact result characters per call. Search returned up to three current records. There were no wrong or unsupported answers. Lookup tied search on eight jobs and won eight in the first crossover, then tied all 16 in the second. Character counts omit protocol framing and model output. Record scans and exact probes are different work units.

In the first crossover both readers searched for bare keys when lookup was unavailable. They abstained on every history with two or three stale reports per key. A post hoc search control used the project name, then the assignment key plus `pool`, then the pool key plus `runner`. Both lexical and hybrid search exposed every required record in 48 calls, using 6,230 and 6,256 result characters respectively. This control measures coverage only.

In the second crossover both readers received the same search tip before seeing the new cases. They completed every job with either interface. This limits the evidence for a general accuracy advantage. The lookup arm still returned less text. The histories and readers changed between crossovers, so the difference cannot be attributed solely to the hint.

### Replay the crossover

The [first recording](../tests/fixtures/agent_pilot.json) and [guided recording](../tests/fixtures/agent_pilot_guided.json) contain packet digests, ordered queries, compact result digests, responses and work counts. Replay uses fresh local databases and makes no model calls. It checks the query limits, operations, hashes, citations and totals.

```sh
cargo build --locked --offline -p taskmem
python3 -B scripts/agent-pilot.py replay
```

For a fresh session, use `prepare DIR READER` with a new directory and reader 0 or 1 for the first packet, 2 or 3 for the guided packet. Give the reader only `packet READER` output and access to `read DIR READER` with JSON on standard input. The sessions used instruction-based separation. The driver contains the answer generator and provides no access control.

## Remaining research work

The studies leave open free-form extraction, unrestricted language answers,
multi-table joins beyond this fixed schema, learned semantic retrieval, automatic Codex
tool invocation on real repositories and production task completion. These studies do not benchmark FlexA-Mem,
MemForest, LongMemEval, or official e-means. Those comparisons need their actual
implementations, matched admission/readers and budgets, pinned datasets and
models, and repeated trials where stochasticity matters.

The present result is a narrow executable contract and a transparent diagnostic.
A stronger contribution would need an algorithm that improves a fully accounted
resource/accuracy frontier beyond appropriate database and archive baselines.

### Checking the reference correspondence

Cargo checks the arithmetic, six-state, and packed-register reference fixtures via `tests/proof_correspondence.rs`, `tests/register_refinement.rs`, and `tests/theory_extensions.rs`.

```sh
cargo test --offline --locked --test proof_correspondence
cargo test --offline --locked --test register_refinement
TASKMEM_LEAN_PROJECT="$PWD/manuscript" cargo test --offline --locked --test theory_extensions --test proof_correspondence --test register_refinement -- --include-ignored --test-threads=1
```
