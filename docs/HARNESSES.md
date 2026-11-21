# TaskMem in WSL agent harnesses

## Original lcode conversation evidence

From the thread's Git checkout, run `taskmem-harness attach-lcode THREAD_ID` to allow TaskMem in that repository to read its completed user and assistant messages. TaskMem checks lcode’s workspace on attachment and on every read. It uses `lcode read THREAD_ID --messages`, including for older sessions. The lcode command emits a JSON-lines header with the workspace and thread, followed by the messages in chronological order. Tool calls, hidden reasoning and streaming items are excluded. The temporary search index is discarded after each request. `taskmem-harness detach-lcode THREAD_ID` removes the attachment and its marked checks.

Use `taskmem-harness recall "question" --thread-id THREAD_ID` or the MCP `recall` tool. Both original-source modes rank messages and current repository notes with SQLite FTS5 BM25. The initial setting, `messages`, ranks full sources and returns their prefixes. The `passages` setting ranks shorter sections and can return a verbatim excerpt from the middle or end. When term search selects a long source, adjacent content words can nominate additional sources as phrases. A shared source keeps its term-selected passage before the final character budget is applied. If the source set is identical, the term ranking stands. To select it for this thread, run `taskmem-harness attach-lcode THREAD_ID --retrieval passages`. Use `--retrieval messages` to switch back. To choose for a single recall, pass `mode` to MCP or `--mode` to the CLI. Factual matches give the original length in `source_chars` plus the zero-based start and exclusive end offsets of the excerpt. These fields count Unicode characters. A result identifies its original item ID and gives a compact reference that also appears in text-only output. `taskmem-harness read-task-source THREAD_ID @REF` and MCP `read_task_source` expand the original text with a digest, an offset and a character budget. Explicit note-retrieval modes and weighted-demand queries remain available on the notes archive.

To locate a first occurrence, use `taskmem-harness recall "args.py" --thread-id THREAD_ID --mode timeline` or pass `mode="timeline"` to MCP recall. The query is a case-sensitive literal. TaskMem visits completed original messages in conversation order and returns one excerpt around the first occurrence in each matching message, subject to the source and character limits. Check which message documents the event. A prior plan or filename listing may precede it. Saved notes and in-flight messages are excluded.

`taskmem-harness task-status THREAD_ID` and MCP `task_status` prefer the newest marked report whose original text is still visible and has the recorded digest. Agents can call `record_task_check` with a completed assistant item ID and verbatim progress, blocker or next-check excerpts. TaskMem verifies that the report contains each excerpt. The agent verifies the underlying work. Without an eligible report, status returns recent completed messages. Passing the user's original prompt avoids echoing that in-flight question and the assistant’s preamble. When the active thread is ambiguous, pass its ID explicitly. Source unavailability is reported in the result.

Installed CLI commands work immediately. New MCP processes advertise the new tools. lcode’s idle-only `loadout apply` preserves the conversation when refreshing a resident process.

Register the installed `taskmem-harness mcp` executable as a user-level stdio
server. Use its absolute path in each client. A server launched in a Git
checkout offers `wake`, `profile`, and the project evidence tools. Outside a
checkout it offers `profile` with an explicit repository ID. Call `wake` at task
startup or `profile` when current instructions matter.

All adapters use `~/.taskmem/memory.sqlite3` and profile owner `local-user`.
Evidence is keyed by the Git common directory. Linked worktrees share evidence.
General preferences apply across repositories. Standing commit and push
instructions apply separately to their named repository. Optional aliases in
`~/.taskmem/repositories.json` map canonical absolute Git roots to unique IDs.
Keep those IDs stable once used. Unlisted roots use their absolute path.

| Client | Profile input |
| --- | --- |
| lcode | A new local TUI invokes the executable `$LCODE_HOME/hooks/user-prompt-submit` with acknowledged text-only composer input. Register the server in `loadout.local.json` for new sessions on drivers that inject MCP. Existing threads retain their pinned loadout. |
| Standalone Codex and Claude Code | Register `taskmem-harness codex` or `taskmem-harness claude` on `UserPromptSubmit`. Review the newly registered hook in Codex with `/hooks`. |
| Standalone Cursor Agent | Register `taskmem-harness cursor` on `beforeSubmitPrompt`. Capture requires a single workspace root. Use explicit scope in the original instruction or use the interactive terminal command for a scope question. The agent can read the result with `profile`. |
| Oh My Pi | Install `integrations/omp-taskmem.ts` in the user extensions directory. It forwards text from interactive UI input. |
| Amp and OpenCode | The MCP server supplies the profile and project evidence. Enter an instruction with the local terminal command below. |

If Codex already registers the same TaskMem command in its own `config.toml`, let Codex start it. On installations affected by the name-only comparison, include `"where": {"drivers": ["claude", "acp", "grok"]}` on the TaskMem entry in `loadout.local.json` to request injection on those drivers. Check `codex mcp get taskmem --json` in each Codex home before adopting this scope. New sessions read the new declaration. For a thread that needs its saved loadout refreshed, `lcode loadout apply THREAD_ID` takes effect on its next session and requires the thread to be idle. [lcode issue 801](https://github.com/lucasacoutinho/lcode/issues/801)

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
