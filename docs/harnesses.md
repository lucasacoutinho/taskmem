# TaskMem 1.0.0 host harnesses

The harness resolves the repository, database and profile owner for each host. `TASKMEM_DB` selects the database for hook capture and attached-conversation reads. For a checkout under the system temporary directory, `/tmp`, `/var/tmp` or `lcode-evals`, provide an explicit database. Set `TASKMEM_ALLOW_TMP=1` only to opt into writing from those checkouts to the home store.

## Original lcode conversation evidence

Pass `thread_id` only for a thread attached to the selected repository. Omit it when querying saved project notes. A small `budget_chars` can hide the body of a strong match. Start with the default and use offsets to read additional source text.

From the thread's Git checkout, run `taskmem-harness attach-lcode THREAD_ID` to allow TaskMem in that repository to read its completed user and assistant messages. TaskMem checks lcode’s workspace on attachment and on every read. It uses `lcode read THREAD_ID --messages`, including for older sessions. The lcode command emits a JSON-lines header with the workspace and thread, followed by the messages in chronological order. Tool calls, hidden reasoning and streaming items are excluded. The temporary search index is discarded after each request. `taskmem-harness detach-lcode THREAD_ID` removes the attachment and its marked checks.

Use `taskmem-harness recall "question" --thread-id THREAD_ID` or the MCP `recall` tool. Both original-source modes rank messages and current repository notes with SQLite FTS5 BM25. The initial setting, `messages`, ranks full sources and returns their prefixes. The `passages` setting ranks shorter sections and can return a verbatim excerpt from the middle or end. When term search selects a long source, adjacent content words can nominate additional sources as phrases. A shared source keeps its term-selected passage before the final character budget is applied. If the source set is identical, the term ranking stands. To select it for this thread, run `taskmem-harness attach-lcode THREAD_ID --retrieval passages`. Use `--retrieval messages` to switch back. To choose for a single recall, pass `mode` to MCP or `--mode` to the CLI. Factual matches give the original length in `source_chars` plus the zero-based start and exclusive end offsets of the excerpt. These fields count Unicode characters. A result identifies its original item ID and gives a compact reference that also appears in text-only output. `taskmem-harness read-task-source THREAD_ID @REF` and full-catalog MCP `read_task_source` expand the original text with a digest, an offset and a character budget. Explicit note-retrieval modes and weighted-demand queries remain available on the notes archive.

To locate a first occurrence, use `taskmem-harness recall "args.py" --thread-id THREAD_ID --mode timeline` or pass `mode="timeline"` to MCP recall. The query is a case-sensitive literal. TaskMem visits completed original messages in conversation order and returns one excerpt around the first occurrence in each matching message, subject to the source and character limits. Check which message documents the event. A prior plan or filename listing may precede it. Saved notes and in-flight messages are excluded.

`taskmem-harness task-status THREAD_ID` and full-catalog MCP `task_status` prefer the newest marked report whose original text is still visible and has the recorded digest. Agents can call `record_task_check` with a completed assistant item ID and verbatim progress, blocker or next-check excerpts. TaskMem verifies that the report contains each excerpt. The agent verifies the underlying work. Without an eligible report, status returns recent completed messages. Passing the user's original prompt avoids echoing that in-flight question and the assistant’s preamble. When the active thread is ambiguous, pass its ID explicitly. Source unavailability is reported in the result.

Installed CLI commands work immediately. New MCP processes advertise the new tools. lcode’s idle-only `loadout apply` preserves the conversation when refreshing a resident process.

Register the installed `taskmem-harness mcp` executable as a user-level stdio
server. Use its absolute path in each client. A server launched in a Git
checkout scopes evidence tools to that repository. Outside a
checkout it offers `profile` with an explicit repository ID. Call `wake` at task
startup or `profile` when current instructions matter.

The default database is `~/.taskmem/memory.sqlite3` and the default harness profile owner is `local-user`.
Evidence is keyed by the Git common directory. Linked worktrees share evidence.
General preferences apply across repositories. Standing commit and push
instructions apply separately to their named repository. Optional aliases in
`~/.taskmem/repositories.json` map canonical absolute Git roots to unique IDs.
Keep those IDs stable once used. Unlisted roots use their absolute path.

| Client | Profile input |
| --- | --- |
| lcode | A new local TUI invokes the executable `$LCODE_HOME/hooks/user-prompt-submit` with acknowledged text-only composer input. Register the server in `loadout.local.json` for new sessions on drivers that inject MCP. Existing threads retain their pinned loadout. |
| Standalone Codex and Claude Code | Register `taskmem-harness codex` or `taskmem-harness claude` on `UserPromptSubmit`. Register the same command on `Stop` to [save final replies](#saved-replies-and-usage-counts). Review each newly registered hook in Codex with `/hooks`. |
| Standalone Cursor Agent | Register `taskmem-harness cursor` on `beforeSubmitPrompt`. Capture requires a single workspace root. Use explicit scope in the original instruction or use the interactive terminal command for a scope question. The agent can read the result with `profile`. |
| Oh My Pi | Install `integrations/omp-taskmem.ts` in the user extensions directory. It forwards text from interactive UI input. |
| Amp and OpenCode | The MCP server supplies the profile and project evidence. Enter an instruction with the local terminal command below. |

If Codex already registers the same TaskMem command in its own `config.toml`, let Codex start it. On installations affected by the name-only comparison, include `"where": {"drivers": ["claude", "acp", "grok"]}` on the TaskMem entry in `loadout.local.json` to request injection on those drivers. Check `codex mcp get taskmem --json` in each Codex home before adopting this scope. New sessions read the new declaration. For a thread that needs its saved loadout refreshed, `lcode loadout apply THREAD_ID` takes effect on its next session and requires the thread to be idle. [lcode issue 801](https://github.com/lucasacoutinho/lcode/issues/801)

## Saved replies and usage counts

TaskMem saves the reply that ended a turn as a note in the repository's namespace.
The note is tagged `handoff` and `auto`, its source is `HOST/SESSION_ID`, and its
text starts with a line that says it was captured automatically. A retry of the
same turn saves nothing new. Capture skips routine status chatter, such as a reply that only says a job is still running. Substantive results, decisions and verification details belong in handoffs. A reply shorter than 200 characters is skipped, and a
longer one retains 1,500 characters with a marker. Use `taskmem revise` or
`taskmem redact` on a saved reply like any other source.

Any host can send a completed turn to `taskmem-harness HOST`, where `HOST` is a
lowercase name of its choice. Stdin carries one JSON object:

```json
{"hook_event_name": "Stop", "session_id": "...", "cwd": "/absolute/path",
 "last_assistant_message": "...", "turn_id": "optional", "source": "interactive"}
```

`cwd` must be inside a Git checkout. `source` must be `interactive`; scripted,
print-mode and subagent runs should not send the event. Codex, Claude Code and
Cursor are the exception. TaskMem recognises their interactive processes, ignores
`source`, and skips their delegated, SDK and print-mode sessions. The command
prints nothing for this event. An unlisted host can send replies only. Its prompts
are never read as user instructions.

| Client | How a reply reaches TaskMem |
| --- | --- |
| Codex and Claude Code | Their `Stop` hook already sends this payload. Subagents and continuations requested by another Stop hook are skipped. |
| Cursor Agent | Register `taskmem-harness cursor` on `afterAgentResponse`. Cursor sends all assistant text of the turn in one string, so a long turn keeps its last 1,500 characters. Capture requires a single workspace root. |
| Oh My Pi | `integrations/omp-taskmem.ts` sends the payload on `agent_end` in TUI mode. |
| lcode | See below. lcode's Claude driver loads no user hooks and its other drivers have none, so TaskMem reads lcode's own messages. |
| Antigravity, Amp, OpenCode | No adapter. Antigravity's `Stop` hook does not deliver the reply text or say whether the run is interactive. The OpenCode 2 plugin contract was not verified. Amp has no hooks. Their agents write through MCP. |

### lcode threads

`taskmem-harness lcode-replies`, run in a checkout or given a checkout's absolute
path, lists the repository's lcode threads with `lcode threads --json` and saves the reply that ended each thread's
newest finished run. It reads a thread again only after its output time or idle
state changes. For a thread that is still working or waiting on the user, it saves
the reply of the run before. A deliberate note, decision, observation, or fact
saved in the same namespace within 120 seconds of the output time suppresses
the automatic copy. Delegated child threads are skipped. One pass reads at
most eight threads, and a second pass within a minute does nothing. The first pass
that reaches lcode in a repository saves the two newest replies and marks the other
threads as seen, so an existing history is not imported.

This reads threads that were never attached with `attach-lcode`. It is off until
the command first runs in a repository. To run it on every lcode prompt, start it
in the background from `$LCODE_HOME/hooks/user-prompt-submit`:

```sh
#!/bin/sh
"$HOME/.local/share/taskmem/bin/taskmem-harness" lcode-replies >/dev/null 2>&1 &
exec "$HOME/.local/share/taskmem/bin/taskmem-harness" lcode
```

The command prints one JSON object with `saved` and `changed_threads`. It adds
`unreadable` when lcode could not export a thread, and `skipped` with a `detail`
when the pass did not run or lcode's thread list failed. Redirect the output to a
file instead of `/dev/null` to keep the result of the last pass.

Once a repository has had a pass, `taskmem-harness mcp` also starts one in the
background when it launches there, so a new session in any client wakes to the
latest lcode replies. `taskmem-harness lcode-replies off` stops that for the
current repository and forgets which threads were seen.

### Usage counts

Each MCP `wake` and `recall` adds one to a daily counter for its tool and
namespace, and records whether the call returned anything. No query or result text
is stored. `stats` reports the totals for one namespace. `taskmem-harness usage`
lists every namespace with its source count, last write and read counts, and names
the repositories it can identify from MCP sessions or `repositories.json`.
`auto_sources` counts the automatically saved replies, so `sources` minus
`auto_sources` is what agents and people wrote. CLI reads are not counted.

From a terminal in the checkout, run `taskmem-harness profile` to read its
effective instructions. Run `taskmem-harness remember` to enter a preference
or repository instruction. If it asks for scope, answer in the same conversation.
For example, “I generally prefer early returns.” sets a general style.
“You may push here.” sets standing push permission in the current repository.
For a different repository with no previous instruction, push remains
`unspecified`. Host action permissions still govern execution.

The parser recognizes the scoped instruction forms in the paper. The prompt
hooks receive new input. They do not import old transcripts. When a host
supplies no change identifier, a request about “this change” needs clarification.
A note or summary entered through MCP cannot change the profile. The adapters
run as the local OS user and share its filesystem access.
