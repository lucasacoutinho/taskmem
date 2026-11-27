# Evaluation: typed evidence under revisions and read limits

## What this result establishes

The unified manuscript is accompanied by a reproducible synthetic evaluation of the
implemented keyed-fact contract. It tests exact recorded values, revision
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

## Reproduce

From the repository root, using Python 3.10 or newer:

```bash
python -m benchmarks.run_contracts \
  --output-dir benchmarks/results/reproduction-01
```

The output directory must be new. Existing attempts are never overwritten.
The optional `--paper-output PATH` writes a standalone generated LaTeX section;
the unified manuscript embeds its evaluation and does not include that file.
The benchmark needs only the Python standard library and the
local TaskMem package; it makes no network calls or model requests.

The default seed is `1729`, with 12 entities and read caps
`0,1,2,4,8,16,64,256`. The first run used Python 3.12.14 and SQLite 3.53.1. The
machine-readable result records the platform, encoder fingerprint, fixture hash,
and SHA-256 hashes of the actual benchmark, core, evidence and feature sources.
Timing and SQLite file-size values can vary across environments; the typed
answers, operation counts and fixture are the reproducible scientific targets.

Historical benchmark drivers and captured runs live locally in the git-ignored `.local/benchmarks/` directory rather than in version control. The manuscript reproduces the measured summary tables and methodology. [Manuscript](../manuscript/paper/causal_memory.pdf)

No failing benchmark attempt preceded this result. The original stdout/stderr and
execution context are retained with the capture. The run evaluates a working
tree identified by source hashes; the receipt does not assert an independent
human review or formal approval.

The published outcome archive is deterministic gzip (`mtime=0`) of the unchanged
JSONL result. Its decompressed SHA-256 is checked against the original before
publication. This is packaging of the first run, not another experiment. The raw
file remains locally; its compressed equivalent is retained in git. Inspect it
with `gzip -dc benchmarks/results/attempt-01/outcomes.jsonl.gz`, or reproduce the
packaging with:

```bash
python -m benchmarks.archive_outcomes benchmarks/results/reproduction-01
```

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
| `keyed_contract` | Calls the production `MemoryStore.verify` in clause order | One transaction and authoritative latest-at-revision probes; duplicate keys are cached |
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
- Queries reuse an open `MemoryStore` connection. Their timing excludes per-call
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
can skip. The second admits unique notes through `MemoryStore.note`, trains the
default eight groups and three temporal views with `consolidate`, and times
`MemoryStore.recall`. Each query checks the eight returned distances and source
IDs against an independent exhaustive Euclidean scan. The public benchmark also
times the store's exhaustive fallback on two queries. All notes are unedited, so
including superseded facts selects the fallback over the same source population.

Run these commands from the repository root on Linux. They write profiles and
scratch databases into a new temporary directory. The native runs share the
index built for each Python run.

```sh
work=$(mktemp -d)
export XDG_CACHE_HOME="$work/cache"
python3 -m taskmem build-metric
python3 benchmarks/metric_sidecar.py --fixture-dir "$work/index" --repeats 16 --output "$work/index-python.json"
python3 benchmarks/metric_sidecar.py --fixture-dir "$work/index" --reuse --backend native --repeats 16 --output "$work/index-native.json"
python3 benchmarks/store_metric.py --fixture-dir "$work/store" --output "$work/store-python.json"
python3 benchmarks/store_metric.py --fixture-dir "$work/store" --reuse --backend native --output "$work/store-native.json"
for trial in 1 2 3; do
  python3 -m benchmarks.register_arena --steps 10000 --batch-size 100 > "$work/register-$trial.json"
done
```

The metric profiles contain warm-cache latency samples, routing and member
counts, file sizes, build times and exact rankings. The index-reader profile
also reports logical pages, process page faults and Linux storage-read counters.
The register profile reports individual trial rates for durable single-step and
batch writes on both backends, with all six final register reads checked for
agreement. Section 8.1 discusses the differences across workloads. [Manuscript](../manuscript/paper/causal_memory.pdf)

## Remaining research work

The evaluation does not measure extraction errors, unrestricted language answers,
reader mistakes, relational joins, learned semantic retrieval, automatic Codex
tool invocation, or real task completion. It does not benchmark FlexA-Mem,
MemForest, LongMemEval, or official e-means. Those comparisons need their actual
implementations, matched admission/readers and budgets, pinned datasets and
models, and repeated trials where stochasticity matters.

The present result is a narrow executable contract and a transparent diagnostic.
A stronger contribution would need an algorithm that improves a fully accounted
resource/accuracy frontier beyond appropriate database and archive baselines.

### Replaying the manuscript comparison

Run the following from the checkout. Each output path must be new.

```sh
python3 -m benchmarks.run_contracts --output-dir /tmp/taskmem-typed-run
python3 -m benchmarks.manuscript_runtime --driver-dir /tmp/taskmem-typed-run --output /tmp/taskmem-comparison.json
```

The second command recomputes the answers from the admitted records and checks logical read counts. It also compares the public verifier with a direct indexed SQLite query at four probe caps. The eleven input permutations retain the same keyed histories. The checked result contains the input hashes, the differences for each run, and the query and budget for each wrong control answer.

The proof-to-runtime arithmetic and six-state table comparisons run directly through Cargo:

```sh
cargo test --offline --locked --test proof_correspondence
cargo test --offline --locked --test register_refinement
```
