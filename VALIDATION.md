# TaskMem 0.1.0 — observed validation

Validated on 15 November 2026. This report records observed implementation behavior,
not a benchmark of conversational recall.

The unit tests, wheel checks, and demo were repeated on the same date after
`revise`, `redact`, `scrub`, and `--no-create` were added, in the environment
listed below. The two Codex rows were observed before that change, at commit
`6090c2f`, and were not repeated; the MCP server module is unchanged since then.

## Results

| Check | Observed result |
| --- | --- |
| Full unittest discovery | **54 passed, 0 failures, 0 errors, 0 skips** in 14.100 seconds |
| Persistent store / fact / tree / race / correction tests | 27 passed |
| CLI and offline package-install tests | 13 passed |
| Real MCP SDK stdio tests | 4 passed, including the CLI-launched server |
| Feature / optimizer / metric tests | 10 passed |
| Wheel build without network or runtime dependencies | Passed |
| Wheel source-to-package comparison | All packaged Python and instruction files match release sources |
| Wheel installation into a disposable environment | Passed |
| Codex MCP configuration parsing | Passed with codex-cli 0.167.0-alpha.4 and command-line overrides; not repeated |
| Full Codex model session | **Blocked before session initialization** by the hosted runtime's read-only filesystem; not repeated |
| Synthetic functional demo | Passed; 11 source events, one active revised fact, three temporal views |

The full Codex attempt returned:

```text
Error: failed to initialize in-process app-server client: Read-only file system (os error 30)
```

This does not establish a successful end-to-end Codex model session. The package's
MCP behavior was exercised independently by a real SDK client over stdio, including
initialization, tool discovery, writes, retrieval, summaries, error handling, fresh
server reconnection, and namespace isolation. The installed Codex accepted the
server's command/argument configuration. No persistent user Codex configuration was
modified during validation.

## Evidence

- `validation/unit-tests.log`: complete original unittest console output.
- `validation/demo.json`: complete synthetic functional example.
- `validation/wheel-install.log`: offline wheel installation output.
- `validation/codex-config-check.log`: parsed stdio server configuration.
- `validation/codex-write-session.stderr.log`: the session startup failure.
- `docs/QA_NOTES.md`: independent test coverage and limitations.

Environment: Python 3.13.12; SQLite 3.50.4; official Python MCP SDK 1.30.0.
The core package itself has no third-party runtime dependency. The offline package
test also exercised installed code with Python site-packages excluded.

## Meaningful invariants checked

- A correction changes the active keyed fact while preserving its earlier event.
- Summaries covering a corrected fact are invalidated; original sources remain.
- `revise` and `redact` leave no copy of the earlier text in the database file,
  its write-ahead log, summaries, or the prototype index, and a retry of the
  original idempotent write does not restore it.
- A redaction during consolidation prevents publication of the index built from
  the earlier text.
- With creation disabled, a read of a missing database fails and writes nothing.
- A stale merge digest is rejected after a child summary or source status changes.
- Concurrent writers preserve unique namespace sequences; idempotent retries do
  not multiply source events.
- Tiny context budgets, including zero and one character, do not overflow.
- New sources make the prototype index stale, with complete exhaustive fallback.
- A source change during consolidation prevents publication of an outdated index.
- Indexed metric rankings match exhaustive rankings, including numerical tie cases.
- Exact source moments and cluster memberships are refreshed after optimizer replay.
- Temporal weight scaling survives extreme ages without erasing the complete view.

The prototype tests include 384 complete metric rankings compared with exhaustive
search and 1,152 capped searches whose certificates are checked when they claim
exactness. These are numerical invariant checks on small generated datasets.

## Corrections made during review

The CLI initially rejected a zero character budget; it now agrees with the core
contract. Indexed and fallback ranking initially used different floating-point
distance formulas; both now use the same Euclidean primitive and source-ID tie rule.
Temporal mass reporting now includes its normalization scale and reference time.
History retrieval is labeled separately from a stale active-source index.

## Limits retained

Generated prose summaries are unverified. Lexical hashes are not trained semantic
embeddings. A distance certificate does not certify answer correctness. Character
budgets exclude the JSON envelope and do not measure tokens. Source storage grows
with the history. Prototype search still loads and validates the full snapshot, so
fewer distance evaluations do not imply sublinear total query time. No recall or
runtime superiority over OptMem, e-means, or another memory system is claimed.
