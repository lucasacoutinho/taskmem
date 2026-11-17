# TaskMem 0.2.0 — observed validation

Validated on **16 November 2026 (America/Sao_Paulo)**. Machine receipts use UTC.
This release adds a revision-consistent keyed evidence contract and manuscript
v0.4. The measurements concern recorded typed facts and the stated logical cost
model. They do not establish improved conversational memory or Codex task completion.

## Results

| Requirement / change | Case and retained attempt | Expected | Observed | Status |
| --- | --- | --- | --- | --- |
| Existing and new public contracts | `full-suite-attempt-03` | Complete unittest inventory passes | **70 passed, 0 failures, 0 errors, 0 skips**, 5.504 seconds | Passed |
| Revision consistency, corrections, history, absence and budgets | `engine-development-attempt-01` | Grounded keyed answers match recorded state | 16 focused tests passed; also included in the full 70 | Passed |
| Strict MCP revision and read-budget types | `mcp-integer-probe-attempt-01` | Reject Boolean, float and string coercions | All 12 invalid combinations were initially accepted | Defect found |
| Same MCP boundary after `StrictInt` correction | `mcp-integer-probe-attempt-02` | Reject the same invalid inputs over real stdio | All 12 rejected; linked to the first attempt; regression included in full suite | Fixed and passed |
| Synthetic evidence and cost diagnostic | `benchmark-attempt-01` | Independently audit every sound-policy answer and witness | 138 events, 134 queries, 5,360 cases; **4,288 sound-policy cases audited**, no incorrect certified answers | Passed within declared scope |
| Automatic use in a live Codex model session | `codex-smoke-attempt-01` | Follow project instructions and retrieve corrected keyed state | Hosted app-server failed before session initialization: read-only filesystem | Environment blocked; no model result |
| Manuscript build and references | `paper-build-attempt-03` | PDF compiles with resolved references and no overfull boxes | 31-page PDF; final log contains no overfull/underfull boxes or undefined references | Passed; visual record in `paper/VALIDATION.json` |

Test scope: 21 store tests, 10 feature/prototype tests, 13 CLI/package tests,
5 real MCP SDK stdio tests, 16 evidence-contract tests, and 5 benchmark-auditor
tests. The offline package test exercises an installed package without Python
site packages. The concurrent-read case uses two real SQLite connections and a
writer committing after the reader's first probe.

The first full-suite capture setup was rejected because an input sidecar used its
reserved prefix; **no tests ran** in that setup attempt. The unchanged input
snapshot and setup-error record are retained. The subsequent complete suite used a
fresh prefix. No implementation or test inputs changed during that successful run.

The earlier complete suite passed 69 tests. A final release check then exposed a
CLI version-reporting bug: source execution could report an unrelated installed
distribution version. A controlled stale-metadata regression failed as expected
(`cli-version-attempt-01`), passed after reading the loaded package version
(`cli-version-attempt-02`), and is included in the final 70-test suite. Both full
suite attempts and the linked focused regression are retained.

## What the experiment establishes

At a four-read-unit cap, the keyed contract answered all 134 queries correctly.
BM25 and lexical-hash vector routes with authoritative verification each answered
86 correctly and left 48 unresolved. An archive scan answered 2 and left 132
unresolved. The deliberately unverified BM25 negative control returned 24 stale
false positives. At cap 256 all four sound policies answered every query correctly;
the unsafe control retained its 24 errors.

The direct keyed baseline is strongest at the positive caps because explicit keys
are provided to every policy. Ranked methods additionally score the full eligible
archive (94.57 records per query on average), outside the read cap. Equal caps are
not equal-total-work comparisons. Build timings cover components, not complete or
incremental index construction. Query timings reuse an open connection and exclude
MCP startup. See [the full evaluation](docs/EVALUATION.md) for all definitions,
results, caveats and reproduction commands.

## Retained records and reproduction

The release records are under [validation/v0.2](validation/v0.2/). Receipts identify the
commands, executor (`ChatGPT /root` or the named subagent), environment, start/end
times, exit status and source context. Each `.txt` file is a separate publication
derivative of captured output. Unchanged original streams, commands, source
patches, and exact source/test input snapshots are retained losslessly in
`validation/v0.2/originals.tar.xz.part01` through `.part03`. The parts reconstruct
the byte-identical `originals.tar.xz` archive; `originals-manifest.json` records
every part, the full archive, and the 57 retained original-file hashes.
No failing attempt has been removed. This private repository is the retention
location for this research artifact; no institutional review or approval is claimed.

To reconstruct the archive from `validation/v0.2/`, run:

```sh
cat originals.tar.xz.part01 originals.tar.xz.part02 originals.tar.xz.part03 > originals.tar.xz
sha256sum originals.tar.xz
```

The expected SHA-256 is
`960274670696e99fedc6228d1a63af02cc1ecb91eb110f2c11029b2471221116`.
The reconstruction and every archived file were verified before publication.

The benchmark's fixture, per-policy summaries, source hashes and all individual
outcomes are under [benchmarks/results/attempt-01](benchmarks/results/attempt-01/).
The outcome JSONL is losslessly compressed with a hash-verified archival receipt.
Reproduction creates a fresh output directory instead of overwriting the observed
run. Source and test input hashes were compared with the final runtime files.

Environment: Python 3.12.14; SQLite 3.53.1; MCP SDK 1.29.0; setuptools 84.2.1.
Core runtime dependencies remain empty. `StrictInt` comes from the optional MCP
SDK's Pydantic dependency, imported only when creating that adapter.

## PDF build history

The first attempt could not find the host's `pdflatex.fmt`. The second used the
existing session TeX bootstrap and completed all four build steps. A third build
incorporated the final cost-scope clarification and improved table typography.
All attempt logs are retained. The compiler's disabled-shell-escape warning is
expected; the document uses existing PDF/PNG figures and requires no shell escape.

## Remaining boundaries

The new verifier checks exact recorded key values or existence predicates at one
admission revision. It does not interpret language, verify external references,
perform general joins, retract keys, or certify a reader's subsequent prose.
Logical key probes do not bound physical I/O, CPU, output size or context tokens.
The archive grows with admitted history. Prototype distance guarantees remain
separate from factual-answer guarantees.

A live Codex smoke test was attempted in an isolated synthetic project, with
transient configuration and existing authentication unchanged. It returned:

```text
Error: failed to initialize in-process app-server client: Read-only file system (os error 30)
```

The five real SDK stdio tests passed independently, but a live Codex model session
and automatic invocation behavior remain unvalidated in this hosted environment.
No persistent user Codex configuration was modified.

The prior release's original report remains at
[validation/0.1.0-REPORT.md](validation/0.1.0-REPORT.md), alongside its original evidence.
