# Typed evidence-contract diagnostic

This is a deterministic synthetic contract/resource evaluation, not an LLM or semantic-memory benchmark.

Queries: 134; events: 138; seed: 1729.
All policies receive identical typed keys, values, and query clauses. The typed keyed baseline has direct access to those keys.

A read unit is a candidate-record inspection or authoritative key probe. Routing scans, index construction, serialized index sizes, and wall time are reported separately; equal read caps do not imply equal total work.

| Policy | Budget | Correct | Wrong | Unresolved | Coverage | Risk | Mean reads | Mean routing records |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| keyed_contract | 0 | 1 | 0 | 133 | 0.007 | 0.248 | 0.00 | 0.00 |
| keyed_contract | 1 | 110 | 0 | 24 | 0.821 | 0.045 | 0.99 | 0.00 |
| keyed_contract | 2 | 110 | 0 | 24 | 0.821 | 0.045 | 1.17 | 0.00 |
| keyed_contract | 4 | 134 | 0 | 0 | 1.000 | 0.000 | 1.35 | 0.00 |
| keyed_contract | 8 | 134 | 0 | 0 | 1.000 | 0.000 | 1.35 | 0.00 |
| keyed_contract | 16 | 134 | 0 | 0 | 1.000 | 0.000 | 1.35 | 0.00 |
| keyed_contract | 64 | 134 | 0 | 0 | 1.000 | 0.000 | 1.35 | 0.00 |
| keyed_contract | 256 | 134 | 0 | 0 | 1.000 | 0.000 | 1.35 | 0.00 |
| archive_scan | 0 | 2 | 0 | 132 | 0.015 | 0.246 | 0.00 | 0.00 |
| archive_scan | 1 | 2 | 0 | 132 | 0.015 | 0.246 | 0.99 | 0.00 |
| archive_scan | 2 | 2 | 0 | 132 | 0.015 | 0.246 | 1.97 | 0.00 |
| archive_scan | 4 | 2 | 0 | 132 | 0.015 | 0.246 | 3.94 | 0.00 |
| archive_scan | 8 | 2 | 0 | 132 | 0.015 | 0.246 | 7.88 | 0.00 |
| archive_scan | 16 | 9 | 0 | 125 | 0.067 | 0.233 | 15.70 | 0.00 |
| archive_scan | 64 | 108 | 0 | 26 | 0.806 | 0.049 | 42.28 | 0.00 |
| archive_scan | 256 | 134 | 0 | 0 | 1.000 | 0.000 | 49.87 | 0.00 |
| bm25_verified | 0 | 2 | 0 | 132 | 0.015 | 0.246 | 0.00 | 94.57 |
| bm25_verified | 1 | 2 | 0 | 132 | 0.015 | 0.246 | 0.99 | 94.57 |
| bm25_verified | 2 | 86 | 0 | 48 | 0.642 | 0.090 | 1.97 | 94.57 |
| bm25_verified | 4 | 86 | 0 | 48 | 0.642 | 0.090 | 2.69 | 94.57 |
| bm25_verified | 8 | 100 | 0 | 34 | 0.746 | 0.063 | 4.00 | 94.57 |
| bm25_verified | 16 | 110 | 0 | 24 | 0.821 | 0.045 | 5.55 | 94.57 |
| bm25_verified | 64 | 118 | 0 | 16 | 0.881 | 0.030 | 13.91 | 94.57 |
| bm25_verified | 256 | 134 | 0 | 0 | 1.000 | 0.000 | 19.88 | 94.57 |
| hash_vector_verified | 0 | 2 | 0 | 132 | 0.015 | 0.246 | 0.00 | 94.57 |
| hash_vector_verified | 1 | 2 | 0 | 132 | 0.015 | 0.246 | 0.99 | 94.57 |
| hash_vector_verified | 2 | 86 | 0 | 48 | 0.642 | 0.090 | 1.97 | 94.57 |
| hash_vector_verified | 4 | 86 | 0 | 48 | 0.642 | 0.090 | 2.69 | 94.57 |
| hash_vector_verified | 8 | 110 | 0 | 24 | 0.821 | 0.045 | 3.81 | 94.57 |
| hash_vector_verified | 16 | 110 | 0 | 24 | 0.821 | 0.045 | 5.25 | 94.57 |
| hash_vector_verified | 64 | 118 | 0 | 16 | 0.881 | 0.030 | 13.60 | 94.57 |
| hash_vector_verified | 256 | 134 | 0 | 0 | 1.000 | 0.000 | 19.57 | 94.57 |
| bm25_unverified_control | 0 | 2 | 0 | 132 | 0.015 | 0.246 | 0.00 | 94.57 |
| bm25_unverified_control | 1 | 62 | 24 | 48 | 0.642 | 0.269 | 0.99 | 94.57 |
| bm25_unverified_control | 2 | 62 | 24 | 48 | 0.642 | 0.269 | 1.34 | 94.57 |
| bm25_unverified_control | 4 | 72 | 24 | 38 | 0.716 | 0.250 | 2.01 | 94.57 |
| bm25_unverified_control | 8 | 84 | 24 | 26 | 0.806 | 0.228 | 2.94 | 94.57 |
| bm25_unverified_control | 16 | 86 | 24 | 24 | 0.821 | 0.224 | 4.39 | 94.57 |
| bm25_unverified_control | 64 | 94 | 24 | 16 | 0.881 | 0.209 | 12.75 | 94.57 |
| bm25_unverified_control | 256 | 110 | 24 | 0 | 1.000 | 0.179 | 18.72 | 94.57 |

Risk = wrong / queries + 0.25 × unresolved / queries. Coverage includes wrong answers; therefore coverage alone is not a correctness metric.

Every sound policy's returned witness and answer was checked against an independent raw-event-log oracle. The unverified control is deliberately excluded from soundness assertions and may return stale answers.

The archive scan reads newest first and only establishes absence after complete coverage. BM25 uses k1=1.2, b=0.75 and ranks the full revision prefix; the vector policy uses the fixed 128-dimensional lexical hash encoder, not learned semantic embeddings. Both verified routes charge an additional key probe to establish the candidate's value at the selected revision. All methods may short-circuit on a false conjunction literal.

Wall times are one local run including routing and query work, without uncertainty estimates or performance claims. No extractor, reader model, Codex session, automatic invocation, summary generation, e-means optimization, learned retrieval policy, or external benchmark was evaluated.

## Analytic diagnostics

The included unit-vector example halves distortion while increasing a supported query's error fivefold. The mixed-revision example combines two individually valid records into a conjunction true at no revision; every pinned query returns false.
