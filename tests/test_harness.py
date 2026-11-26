"""Host input, repository binding and cross-harness scope on a disposable store."""
from contextlib import contextmanager, redirect_stdout
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from taskmem import harness
from taskmem.core import MemoryStore
from taskmem.scoped import executable


class Workspace(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        home = Path(temporary.name)
        cache = os.environ.get("XDG_CACHE_HOME") or str(Path.home() / ".cache")
        env = patch.dict(os.environ, {"HOME": str(home), "XDG_CACHE_HOME": cache})
        env.start()
        self.addCleanup(env.stop)
        self.x, self.y = (home / "repo-x", home / "repo-y")
        for path in (self.x, self.y):
            subprocess.run(["git", "init", "-q", str(path)], check=True)
        (home / ".taskmem").mkdir()
        (home / ".taskmem/repositories.json").write_text(json.dumps({str(self.x): "X", str(self.y): "Y"}))
        self.db = home / "test.sqlite3"


@unittest.skipUnless(executable().is_file(), "Build the optional profile engine")
class HarnessTests(Workspace):
    def emit(self, host, prompt, turn, cwd=None, **more):
        event = dict(hook_event_name="UserPromptSubmit", session_id="s", turn_id=turn,
                     prompt_id=turn, cwd=str(cwd or self.x), prompt=prompt)
        if host == "cursor":
            event.update(hook_event_name="beforeSubmitPrompt", workspace_roots=[event["cwd"]],
                         conversation_id="s", generation_id=turn)
        event.update(more)
        return harness.capture(host, event, self.db, "person")

    def test_capture_across_hosts_keeps_repository_authority_separate(self):
        with patch.object(harness, "standalone_terminal", return_value=True):
            for host in ("lcode", "codex", "claude", "cursor", "omp"):
                with self.subTest(host=host):
                    event = self.emit(host, "You may push here.", "1", source="interactive")
                    self.assertEqual(event["profile"]["push"], "granted")
                    self.assertTrue(self.emit(host, "You may push here.", "1", source="interactive")["duplicate"])
        self.emit("lcode", "I generally prefer early returns.", "2")
        with MemoryStore(self.db, harness.namespace(str(self.y)), profile_owner="person") as store:
            self.assertEqual(store.profile("Y")["push"], "unspecified")
            self.assertEqual(store.profile("Y")["style"], "early returns")
            self.assertEqual(store.profile("X")["commit"], "unspecified")

    def test_skip_ambiguous_workspace_generated_input_and_ordinary_conversation(self):
        with patch.object(harness, "standalone_terminal", return_value=False):
            self.assertIsNone(self.emit("codex", "You may push here.", "1"))
        self.assertIsNone(self.emit("cursor", "You may push here.", "2", workspace_roots=[]))
        self.assertIsNone(self.emit("lcode", "You may push here.", "3", cwd=self.x.parent))
        self.assertIsNone(self.emit("omp", "You may push here.", "4", source="rpc"))
        self.assertIsNone(self.emit("claude", "You may push here.", "5", agent_type="researcher"))
        self.emit("lcode", "Can you explain this function?", "6")
        with MemoryStore(self.db, profile_owner="person") as store:
            self.assertEqual(store.conn.execute("SELECT count(*) FROM profile_turns").fetchone()[0], 0)
            self.assertEqual(store.profile("X")["push"], "unspecified")

    def test_repository_identity_survives_linked_worktree_and_environment_override(self):
        subprocess.run(["git", "-C", str(self.x), "-c", "user.name=Test", "-c", "user.email=test@local",
                        "commit", "--allow-empty", "-qm", "initial"], check=True)
        linked = self.x.parent / "linked"
        subprocess.run(["git", "-C", str(self.x), "worktree", "add", "-q", "--detach", str(linked)], check=True)
        with patch.dict(os.environ, {"GIT_DIR": str(self.y / ".git")}):
            self.assertEqual(harness.git_root(str(linked)), str(self.x))


class HandoffTests(Workspace):
    REPLY = "Fixed the retry bug: the backoff counter was reset on every attempt. " * 4

    def stop(self, host="codex", reply=REPLY, **more):
        event = dict(hook_event_name="Stop", session_id="s", cwd=str(self.x), stop_hook_active=False,
                     last_assistant_message=reply)
        event.update(more)
        return harness.handoff(host, event, self.db, "person")

    def sources(self, root):
        with MemoryStore(self.db, harness.namespace(str(root))) as store:
            return store.export()

    def test_interactive_stop_saves_one_note_per_turn_in_its_repository(self):
        with patch.object(harness, "standalone_terminal", return_value=True):
            self.assertFalse(self.stop(turn_id="t1")["duplicate"])
            self.assertTrue(self.stop(turn_id="t1")["duplicate"])
            self.assertFalse(self.stop("claude")["duplicate"])
            self.assertTrue(self.stop("claude")["duplicate"])
            long_reply = "x" * (harness.HANDOFF_MAX + 500)
            self.stop(reply=long_reply, turn_id="t2")
        first, second, third = self.sources(self.x)
        self.assertIn(self.REPLY.strip(), first["text"])
        self.assertEqual((first["kind"], first["source"], first["tags"]), ("note", "codex/s", ["handoff", "auto"]))
        self.assertEqual(second["source"], "claude/s")
        self.assertLess(len(third["text"]), len(long_reply))
        self.assertIn("truncated", third["text"])
        self.assertEqual(self.sources(self.y), [])

    def test_stop_skips_short_replies_subagents_reentry_delegated_sessions_and_other_directories(self):
        with patch.object(harness, "standalone_terminal", return_value=True):
            self.assertIsNone(self.stop(reply="Done."))
            self.assertIsNone(self.stop(reply=None))
            self.assertIsNone(self.stop(stop_hook_active=True))
            self.assertIsNone(self.stop(agent_type="researcher"))
            self.assertIsNone(self.stop(cwd=str(self.x.parent)))
            self.assertIsNone(self.stop(hook_event_name="UserPromptSubmit"))
        with patch.object(harness, "standalone_terminal", return_value=False):
            self.assertIsNone(self.stop())
        self.assertEqual(self.sources(self.x), [])

    def run_harness(self, *arguments, event=None):
        stdin = SimpleNamespace(buffer=io.BytesIO(json.dumps(event).encode()), isatty=lambda: False)
        printed = io.StringIO()
        with patch.object(sys, "argv", ["taskmem-harness", *arguments]), patch.object(sys, "stdin", stdin), \
                patch.object(harness, "standalone_terminal", return_value=True), redirect_stdout(printed):
            self.assertEqual(harness.main(), 0)
        return printed.getvalue()

    def test_stop_hook_prints_nothing_and_usage_names_the_repository(self):
        event = dict(hook_event_name="Stop", session_id="s", turn_id="t1", cwd=str(self.x),
                     stop_hook_active=False, last_assistant_message=self.REPLY)
        self.assertEqual(self.run_harness("codex", event=event), "")
        usage = json.loads(self.run_harness("usage"))["namespaces"]
        self.assertEqual([(scope["repository"], scope["sources"], scope["auto_sources"]) for scope in usage],
                         [("X", 1, 1)])

    def test_cursor_turn_text_keeps_its_final_message_and_the_hook_still_answers(self):
        turn = dict(hook_event_name="afterAgentResponse", conversation_id="c", generation_id="g",
                    workspace_roots=[str(self.x)], text="narration " * 600 + self.REPLY)
        with patch.object(harness, "standalone_terminal", return_value=True):
            self.assertIsNone(harness.handoff("cursor", {**turn, "workspace_roots": [str(self.x), str(self.y)]},
                                              self.db, "person"))
            self.assertIsNone(harness.handoff("cursor", {**turn, "hook_event_name": "stop"}, self.db, "person"))
            self.assertFalse(harness.handoff("cursor", turn, self.db, "person")["duplicate"])
            self.assertTrue(harness.handoff("cursor", turn, self.db, "person")["duplicate"])
        saved, = self.sources(self.x)
        self.assertEqual(saved["source"], "cursor/c")
        self.assertTrue(saved["text"].endswith(self.REPLY.strip()))
        self.assertLess(len(saved["text"]), harness.HANDOFF_MAX + 200)
        self.assertEqual(self.run_harness("cursor", event=turn), '{"continue":true}\n')

    def test_mistyped_command_at_a_terminal_exits_instead_of_waiting_for_an_event(self):
        terminal = SimpleNamespace(buffer=io.BytesIO(), isatty=lambda: True)
        with patch.object(sys, "argv", ["taskmem-harness", "stats"]), patch.object(sys, "stdin", terminal):
            with self.assertRaises(SystemExit) as stopped:
                harness.main()
        self.assertIn("host name", str(stopped.exception.code))

    def test_any_host_sends_the_same_payload_and_states_that_its_session_is_interactive(self):
        self.assertIsNone(self.stop("newhost"))
        self.assertFalse(self.stop("newhost", source="interactive")["duplicate"])
        self.assertEqual(self.sources(self.x)[0]["source"], "newhost/s")
        event = dict(hook_event_name="Stop", session_id="t", cwd=str(self.y), source="interactive",
                     last_assistant_message=self.REPLY)
        self.assertEqual(self.run_harness("newhost", event=event), "")
        prompt = dict(hook_event_name="UserPromptSubmit", session_id="t", turn_id="1", cwd=str(self.y),
                      prompt="You may push here.")
        self.assertEqual(self.run_harness("newhost", event=prompt), "")
        with MemoryStore(Path.home() / ".taskmem/memory.sqlite3", harness.namespace(str(self.y))) as store:
            self.assertEqual(len(store.export()), 1)
            self.assertEqual(store.conn.execute("SELECT count(*) FROM profile_turns").fetchone()[0], 0)


class LcodeReplyTests(Workspace):
    NARRATION = "I am reading the affected files now and will report what I find. " * 4

    def setUp(self):
        super().setUp()
        self.threads, self.messages = [], {}

        @contextmanager
        def export(root, thread, head=None, tail=None):
            assert root == str(self.x) and tail == 2
            yield iter(self.messages[thread])
        for replace in (patch.object(harness, "lcode_threads", lambda root: self.threads),
                        patch("taskmem.conversation.exported", export),
                        patch.object(harness, "LCODE_INTERVAL", 0)):
            replace.start()
            self.addCleanup(replace.stop)

    @staticmethod
    def final(label):
        return f"Result {label}: the migration finished and every check passed. " * 4

    def turn(self, run, label, active=False):
        texts = ("Do it.", self.NARRATION, self.final(label))
        return [dict(id=f"{run}/{i}", run=run, kind="assistant_message" if i else "user_message", text=text,
                     active=active) for i, text in enumerate(texts)]

    def thread(self, name, at, rows, **more):
        self.threads[:] = [t for t in self.threads if t["thread_id"] != name]
        self.threads.append({"thread_id": name, "last_output_at": at, "status": "idle", "workspace": str(self.x),
                             "parent": None, **more})
        self.messages[name] = rows

    def replies(self, root=None):
        with MemoryStore(self.db, harness.namespace(str(root or self.x))) as store:
            return [source["text"] for source in store.export()]

    def test_first_pass_saves_the_two_newest_replies_and_later_passes_only_what_changed(self):
        for at, name in enumerate(("old", "mid", "new")):
            self.thread(name, at, self.turn(f"{name}-1", name))
        self.assertEqual(harness.lcode_replies(str(self.x), self.db, "person")["saved"], 2)
        saved = "\n".join(self.replies())
        self.assertIn(self.final("new").strip(), saved)
        self.assertIn(self.final("mid").strip(), saved)
        self.assertNotIn("Result old", saved)
        self.assertNotIn("I am reading", saved)
        self.assertEqual(harness.lcode_replies(str(self.x), self.db, "person"), {"saved": 0, "changed_threads": 0})
        self.thread("old", 9, self.turn("old-1", "old") + self.turn("old-2", "old again"))
        self.assertEqual(harness.lcode_replies(str(self.x), self.db, "person")["saved"], 1)
        self.assertIn("Result old again", self.replies()[-1])
        self.assertEqual(len(self.replies()), 3)

    def test_failed_first_pass_does_not_import_the_history_on_the_next_pass(self):
        for at, name in enumerate(("a", "b", "c", "d", "e")):
            self.thread(name, at, self.turn(f"{name}-1", name))
        with patch.object(harness, "lcode_threads", side_effect=OSError("lcode did not answer")):
            self.assertEqual(harness.lcode_replies(str(self.x), self.db, "person")["detail"], "lcode did not answer")
        self.assertEqual(harness.lcode_replies(str(self.x), self.db, "person"), {"saved": 2, "changed_threads": 5})
        self.assertEqual(harness.lcode_replies(str(self.x), self.db, "person"), {"saved": 0, "changed_threads": 0})
        self.assertEqual(len(self.replies()), 2)

    def test_unreadable_thread_is_counted_and_read_again_on_the_next_pass(self):
        from taskmem.conversation import ArchiveUnavailable
        self.thread("only", 1, self.turn("o1", "only"))
        with patch("taskmem.conversation.exported", side_effect=ArchiveUnavailable("lcode message history unavailable")):
            self.assertEqual(harness.lcode_replies(str(self.x), self.db, "person"),
                             {"saved": 0, "changed_threads": 1, "unreadable": 1})
        self.assertEqual(harness.lcode_replies(str(self.x), self.db, "person"), {"saved": 1, "changed_threads": 1})

    def test_busy_thread_saves_its_previous_run_and_other_scopes_are_ignored(self):
        self.thread("busy", 5, self.turn("r1", "first") + self.turn("r2", "second", active=True), status="running")
        self.thread("waiting", 4, self.turn("w1", "unfinished"), status="held")
        self.thread("child", 6, self.turn("c1", "child"), parent="busy")
        self.thread("elsewhere", 7, self.turn("e1", "elsewhere"), workspace=str(self.y))
        self.assertEqual(harness.lcode_replies(str(self.x), self.db, "person")["saved"], 1)
        self.assertIn("Result first", self.replies()[0])
        self.assertEqual(harness.lcode_replies(str(self.x), self.db, "person")["changed_threads"], 0)
        self.thread("busy", 5, self.turn("r1", "first") + self.turn("r2", "second"))
        self.assertEqual(harness.lcode_replies(str(self.x), self.db, "person")["saved"], 1)
        self.assertEqual(len(self.replies()), 2)
        self.assertIn("Result second", self.replies()[1])
        self.assertEqual(self.replies(self.y), [])

    def test_passes_are_spaced_apart_and_the_command_turns_them_off(self):
        home_db = Path.home() / ".taskmem/memory.sqlite3"
        self.thread("only", 1, self.turn("o1", "only"))
        printed = io.StringIO()
        with patch.object(harness, "LCODE_INTERVAL", 60), patch.object(os, "getcwd", return_value=str(self.x)):
            self.assertEqual(harness.lcode_replies(str(self.x), home_db, "local-user")["saved"], 1)
            self.assertIn("skipped", harness.lcode_replies(str(self.x), home_db, "local-user"))
            with patch.object(sys, "argv", ["taskmem-harness", "lcode-replies", "off"]), redirect_stdout(printed):
                self.assertEqual(harness.main(), 0)
            self.assertNotIn("skipped", harness.lcode_replies(str(self.x), home_db, "local-user"))
        with patch.object(sys, "argv", ["taskmem-harness", "lcode-replies", str(self.x)]), redirect_stdout(printed), \
                patch.object(os, "getcwd", return_value=str(Path.home())):
            self.assertEqual(harness.main(), 0)
        self.assertIn("changed_threads", printed.getvalue())

    def test_server_start_refreshes_an_enabled_repository_without_running_python_inside_it(self):
        with patch.object(harness.subprocess, "Popen") as started:
            harness.refresh_lcode_replies(str(self.x), self.db)
        started.assert_not_called()
        harness.lcode_replies(str(self.x), self.db, "person")
        with patch.object(harness.subprocess, "Popen") as started:
            harness.refresh_lcode_replies(str(self.x), self.db)
        (command,), options = started.call_args
        self.assertEqual(command[1:], ["-I", "-m", "taskmem.harness", "lcode-replies", str(self.x)])
        self.assertNotEqual(Path(options["cwd"]).resolve(), self.x.resolve())
        self.assertEqual({options[name] for name in ("stdin", "stdout", "stderr")}, {subprocess.DEVNULL})
