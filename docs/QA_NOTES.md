# TaskMem prototype QA

## Scope

This document records isolated tests of the TaskMem prototype. Tests use temporary directories and explicit database paths. They do not read or modify a user's Codex configuration, install a persistent MCP server, or invoke a paid model. Passing a local MCP SDK session demonstrates protocol integration, not an actual Codex model run.

## Verified coverage

The test suite uses Python's `unittest`. Core and command-line tests exercise the public API and fresh subprocesses. Optional MCP integration tests use the installed MCP Python SDK with the real stdio transport and a separately launched TaskMem server.

| Area | Invariant to verify |
| --- | --- |
| Persistence | Admitted source text and metadata survive store reopen and remain available in exported history. |
| Corrections | A superseded keyed fact remains in history but cannot be selected as an active keyed answer. |
| Explicit removal | `revise` and `redact` leave no copy of the earlier text in the database file, its write-ahead log, summaries, or the index; a tombstone is skipped by retrieval. |
| Creation | With creation disabled, opening a missing database fails and creates neither the file nor its directory. |
| Chronology | Source intervals, hierarchical summaries, and zoom preserve source order and source provenance. |
| Summary races | A digest checked during summary admission rejects a changed source interval. |
| Isolation | Namespaces cannot recall, summarize, export, or overwrite each other's records. |
| Budgets | Serialized context respects explicit character budgets and reports any omission or truncation according to the API contract. |
| Idempotency | Reusing an idempotency key does not duplicate an admitted event; concurrent independent writers preserve distinct events. |
| CLI | JSON output, text/stdin/file admission, process persistence, and validation work with explicit temporary paths. |
| MCP | A real SDK client initializes, discovers tools, calls write/read tools, and observes persisted source evidence. |
| Routing | Fresh prototype ranking agrees with exhaustive metric ranking; a new source forces exhaustive fallback; a source revision during consolidation rejects publication. |
| Numerical consistency | A recorded zero-query rounding/tie regression has the same source order and distances before and after consolidation. |
| Packaging | An offline installation into a temporary target imports and runs the core without third-party runtime dependencies. |

## Execution record

Final command, from the project root:

```text
python -m unittest discover -s tests -v
```

**Result: 54 passed, 0 failed, 0 errors, 0 skipped; 14.100 seconds.** The complete, unedited console output is retained in [unit-tests.log](../validation/unit-tests.log).

| Test module | Tests | Scope |
| --- | ---: | --- |
| `tests/test_store.py` | 27 | Persistence, corrections, source payloads that change only through `revise` and `redact`, raw-file checks after removal, disabled creation, tree operations, digest races, namespaces, character budgets, concurrent writers, metric-index integration, and core imports without site-packages |
| `tests/test_cli.py` | 13 | Fresh CLI processes, file/stdin payloads, a heredoc query, `--no-create`, `revise` and `redact`, fact history, namespaces, strict text-only budgets, documented aliases, errors, packaged integration text, and offline installation |
| `tests/test_mcp.py` | 4 | Actual SDK stdio initialization, discovery, calls, reconnection, errors, corrections, digested summaries, and server namespace configuration |
| `tests/test_prototypes.py` | 10 | Feature validation, source partitions, exact refreshed moments, conditional aggregate certificates, radii, exhaustive metric comparisons, ties, deterministic seeds, and temporal-weight edge cases |

The earlier store/CLI/MCP subset ran 30 tests successfully in 5.089 seconds. Subsequent additions covered the documented CLI aliases, consolidation integration and publication races, and the numerical tie regression. The final discovery run includes all of them. Nine tests for `revise`, `redact`, `scrub`, `--no-create`, and the standard-input query were added afterwards, and the run recorded here includes them. The feature/prototype module was supplied by its algorithm owner; the store, CLI, and SDK integration tests were written independently against the public contract.

### Environment

| Component | Observed version |
| --- | --- |
| Operating system | Linux |
| Python | 3.13.12 |
| SQLite | 3.50.4 |
| Optional MCP SDK | 1.30.0 |
| Setuptools, used for the offline build | 84.2.1 |
| pip, used for the offline install | 26.3 |

The packaging test copies the project to a temporary staging directory and installs it into a temporary target with `--no-index --no-deps --no-build-isolation --no-cache-dir`. It then starts a new Python process with `-I -S`, adds only the installed target to its module search path, admits a source record, and loads the packaged integration instructions. This verifies a dependency-free core in the tested runtime; MCP remains a separately tested optional dependency. The test does not install into the user's environment or require a package download.

### Findings corrected before final verification

1. CLI character budgets originally rejected zero while the core contract allowed it. The adapter now accepts nonnegative budgets. Tests verify both `wake` and `recall` at budgets 0, 1, and larger values, including text-only output without an extra newline.
2. Exhaustive metric fallback originally sorted a squared-distance calculation that could disagree with the indexed path's distance primitive on rounding ties. The core now uses the same distance primitive. The regression uses two fixed source strings and query `!!!`; both paths return source IDs in ascending order with distances `[1.0, 1.0]`.

The documented `merge --summary`, `consolidate --clusters`, and `taskmem ... mcp` forms were also added and exercised. No failure was hidden by skipping a test in the final run.

## What the results establish

The source archive survives reopening and separate command processes; generated summaries never replace source records. A source record changes only through `revise` or `redact`: afterwards the earlier text is absent from the database file and its write-ahead log, the covering summaries and the index are gone, and a retry of the original idempotent write is rejected. When another connection blocks the file rewrite, the result reports it and `scrub` completes it later. Keyed revisions retain prior values for history, exclude them from current source retrieval, and invalidate affected old summaries. Retrying an older idempotent write after a correction does not restore that older fact as current. Changed child summaries and fact revisions invalidate previously issued merge digests. Concurrent tests use four independent SQLite connections, including distinct events, a shared idempotency key, and competing keyed revisions.

Returned `text` fields honor the requested character budgets, counting headings and truncation markers. Tests include Unicode and very small budgets and check that bounded results do not quietly carry the original large payload in their metadata. The budget applies to that text field; serialized JSON metadata has additional overhead, and a character budget is not a token budget. Exact metric ranking is reported separately from whether context packing returned the complete ranked result.

The MCP tests launch actual server subprocesses and use the official SDK's stdio transport, `initialize`, `tools/list`, and `tools/call`. One path starts the server through the main CLI; others use the server module directly. No HTTP listener, user-level registration, persistent hook, or paid model invocation is part of these tests.

## Limits of this verification

These are local functional and invariant checks in the listed environment. They do not establish improved language-agent recall, semantic understanding of the lexical features, throughput or long-running reliability, behavior on all supported Python versions, or correctness of caller-written summaries. Summary invalidation prevents automatic reuse after a known fact revision; a newly submitted inaccurate summary can still contain an obsolete or unsupported statement. The prototype marks summaries approximate and retains exact sources for inspection.

The conditional aggregate and metric certificates are tested for their stated numerical and geometric scope. They are not certificates of factual answer correctness or sufficiency of retrieved evidence for an arbitrary question. Namespace isolation is an application scope, not an access-control boundary for someone who can read the shared SQLite database. Actual Codex model adoption and an end-to-end paid agent session were not run.
