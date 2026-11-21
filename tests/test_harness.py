"""Host input, repository binding and cross-harness scope on a disposable store."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from taskmem import harness
from taskmem.core import MemoryStore
from taskmem.scoped import executable


@unittest.skipUnless(executable().is_file(), "Build the optional profile engine")
class HarnessTests(unittest.TestCase):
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
