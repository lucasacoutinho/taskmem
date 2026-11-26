# Changes

## Unreleased

- The MCP server now carries the write workflow. Its instructions, the `wake` and `note` tool descriptions, and the result of a read on an empty store tell the agent to save durable results. A local audit of agent sessions found that agents in other repositories called `wake` and never wrote, because only this repository's `AGENTS.md` told them to.
- MCP `wake` and `recall` calls are counted per namespace, tool and day, with a separate count of calls that returned something. `stats` reports the totals and the last write. The new `usage` command lists every namespace. No query or result text is stored.
- `taskmem-harness HOST` accepts a `Stop` event from any host and saves the final reply of an interactive turn as a tagged note. Codex and Claude Code send it from their `Stop` hook, Cursor from `afterAgentResponse`, and Oh My Pi from the bundled extension. Other hosts send the documented payload with `source: "interactive"`.
- `taskmem-harness lcode-replies` saves the reply that ended each lcode thread's newest finished run, for every lcode driver. It reads unattached threads, so it stays off until the command first runs in a repository.
- `usage` and `stats` report `auto_sources`, the automatically saved replies, apart from what agents wrote.
- The database schema stays at version 2. The new `read_counts` table is additive, so an older server can keep using the same file.

## 0.3.0 — 20 November 2026

- Integrated all six executable v0.8 model families, repository-scoped profiles, source feedback, and evidence retrieval from attached lcode threads.
- Added in-place source correction and redaction. Keyed queries reject pins whose source prefix has been invalidated by a destructive fact edit.
- Published the allowed note kinds and key restrictions in the MCP tool schema. Four fresh confirmation writers saved their handoffs on the first call.
- Retained revision-consistent lookup and verification for append-only fact histories.

## 0.2.0 — 16 November 2026

- Added exact `lookup` and `verify` APIs, CLI commands, and MCP tools for recorded
  keyed facts at one namespace revision. Historical values remain reproducible.
- Added explicit partial/unresolved results, closed-world key absence, per-query
  authoritative evidence and distinct-key read budgets. Claims use exact text
  equality or existence; general relational joins are outside this release.
- Corrected CLI version reporting when a source checkout shadows stale installed
  distribution metadata.
- Added strict MCP integer validation to prevent implicit revision/budget coercion.
- Updated the three matching agent-instruction copies so configured agents use the
  new contract for known keys and preserve a common revision across related calls.
- Added a deterministic synthetic evaluation with independent event-log auditing,
  strong typed-state and archive baselines, explicit routing costs and retained
  individual outcomes. Direct keyed lookup leads at positive caps; no language-
  agent or official e-means improvement is established.
- Reworked manuscript v0.4 around the executable contract, pipeline loss,
  revision soundness, scoped probe bounds, and measured evidence. Added the close
  prior-work comparisons and preserved classical constructions in appendices.
- Retained complete validation history, including the MCP coercion defect and its
  correction, a successful 70-test suite, and the environment-blocked Codex run.

The event schema remains version 1. Initialization adds a key/revision index;
existing event and fact history is retained. Existing installations need the
updated package and refreshed project instruction block to expose the new tools.
