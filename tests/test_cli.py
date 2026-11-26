"""Real subprocess and offline-package checks without user configuration changes."""

from datetime import datetime, timezone
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


PROJECT_ROOT = Path(__file__).resolve().parents[1]


class CommandLineTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="taskmem-cli-test-")
        self.addCleanup(self.temp.cleanup)
        self.directory = Path(self.temp.name)
        self.db = self.directory / "memory.sqlite3"
        self.env = os.environ.copy()
        self.env["PYTHONPATH"] = str(PROJECT_ROOT)

    def cli(self, *arguments, input_text=None, namespace="cli-test", check=True):
        completed = subprocess.run(
            [sys.executable, "-m", "taskmem", "--db", str(self.db), "--namespace", namespace, *map(str, arguments)],
            input=input_text, capture_output=True, text=True,
            cwd=self.directory, env=self.env, timeout=30,
        )
        if check:
            self.assertEqual(completed.returncode, 0, completed.stdout + completed.stderr)
        return completed

    def json_cli(self, *arguments, **kwargs):
        completed = self.cli(*arguments, **kwargs)
        try:
            return json.loads(completed.stdout)
        except json.JSONDecodeError:
            self.fail(f"Expected one JSON value on stdout: {completed.stdout!r}; stderr={completed.stderr!r}")

    def test_theory_and_model_commands_from_separate_processes(self):
        result = self.json_cli("theory", "temporal", "realize", "--stdin", input_text='{"kind":"window","width":4}')
        self.assertEqual(result["dimension"], 4)
        self.assertIn("StrideCapacity", self.json_cli("theory", "catalog")["lean_modules"])
        self.assertFalse(self.db.exists())
        exported = self.directory / "Lean"
        self.json_cli("export-theory", exported)
        self.assertTrue((exported / "CausalMemory" / "Capacity.lean").is_file())
        spec = '{"family":"phase","horizon":8,"rho":"1/4","epsilon":"13/32","stride":2}'
        self.assertEqual(self.json_cli("model-create", "review", "register", spec)["payload_bits"], 6)
        self.json_cli("model-advance", "review", "0", "1")
        read = self.json_cli("model-read", "review", "0")
        self.assertEqual(read["answer"]["error_bound"], {"numerator": 13, "denominator": 32})
        self.assertEqual(self.json_cli("model-list")["models"][0]["version"], 1)
        self.assertEqual(self.json_cli("read-fact", "git.push")["status"], "absent")
        self.assertNotEqual(self.cli("model-advance", "review", "0", "0", check=False).returncode, 0)

    def test_label_and_recall_from_separate_processes(self):
        seq = self.json_cli("note", "Rollback tested.")["seq"]
        result = self.json_cli("learn-recall", "--relevant-seq", seq, "--observation-id", "review", "--stdin",
                               input_text="rollback\n")
        self.assertEqual(result["observation_misses"], {"hybrid": 0, "lexical": 0, "metric": 0})
        self.assertEqual(self.json_cli("recall", "rollback")["retrieval"]["selection"]["observations"], 1)
        self.assertEqual(self.json_cli("recall", "rollback", "--mode", "bm25")["matches"][0]["seq"], seq)
        self.assertEqual(self.json_cli("wake", "--query", "rollback", "--demand-decay", "2/3")["query_selection"]["demand_decay"], "2/3")
        backoff = self.json_cli("recall", "rollback", "--demand-context", "previous_source")
        self.assertEqual(backoff["retrieval"]["selection"]["demand_context"], "unconditional_backoff")

    def test_temporal_statistic_from_separate_processes(self):
        self.json_cli("model-create", "last-two", "temporal", '{"kind":"window","width":2}')
        for i, x in enumerate(["3", '"-1/2"', "7"]):
            self.json_cli("model-advance", "last-two", str(i), x)
        self.assertEqual(self.json_cli("model-read", "last-two")["answer"], {"dimension": 2, "output": "13/2"})

    def test_model_batch_from_separate_processes(self):
        self.json_cli("model-create", "total", "temporal", '{"kind":"sum"}')
        first = self.json_cli("model-advance-batch", "total", "0", "--stdin", input_text='[5,"-3/4"]')
        self.assertEqual(first["version"], 2)
        self.assertFalse(first["duplicate"])
        self.assertTrue(self.json_cli("model-advance-batch", "total", "0", '[5,"-3/4"]')["duplicate"])
        self.assertNotEqual(self.cli("model-advance", "total", "0", "5", check=False).returncode, 0)
        for events in ('[]', '[true]', '[5, 1.5]', '[5, null]'):
            self.assertNotEqual(self.cli("model-advance-batch", "total", "2", events, check=False).returncode, 0)
        self.assertEqual(self.json_cli("model-read", "total")["answer"]["output"], "17/4")

    def test_cli_reads_direct_turn_and_shared_profile(self):
        from taskmem.scoped import executable
        if not executable().is_file():
            self.skipTest("Run taskmem build-profile first")
        owner = ["--profile-owner", "case-owner"]
        ctx = ["interpret", "--repository", "X", "--conversation", "chat"]
        quoted = self.json_cli(*owner, *ctx, "--turn-id", "1", "You may push in X.")
        self.assertEqual(quoted["decision"]["kind"], "reported")
        direct = self.json_cli(*owner, *ctx, "--turn-id", "2", "--direct", "--stdin",
                               input_text="In every code review, check migrations.\n")
        self.assertEqual(direct["profile"]["review_checks"], ["migrations"])
        wake = self.json_cli(*owner, "wake", "--repository", "Y", namespace="another-project")
        self.assertEqual(wake["profile"]["review_checks"], ["migrations"])
        self.assertEqual(wake["profile"]["push"], "unspecified")

    def test_note_recall_and_export_persist_across_processes(self):
        note = self.json_cli(
            "note", "CLI source café 🔬 remains exact.", "--source", "unit://cli/source",
            "--tag", "science", "--pin", "--event-time", "2026-11-15T12:00:00Z",
        )
        self.assertEqual(note["seq"], 0)
        exported = self.json_cli("export")
        self.assertEqual(len(exported), 1)
        self.assertEqual(exported[0]["text"], "CLI source café 🔬 remains exact.")
        self.assertEqual(exported[0]["source"], "unit://cli/source")
        self.assertEqual(exported[0]["tags"], ["science"])
        self.assertEqual(exported[0]["event_time"], datetime(2026, 11, 15, 12, tzinfo=timezone.utc).timestamp())
        recalled = self.json_cli("recall", "CLI source", "--mode", "lexical")
        self.assertIn("CLI source café 🔬 remains exact.", recalled["text"])

    def test_file_and_stdin_preserve_exact_source_payloads(self):
        from_file = "File evidence\n  Indented second line.\n"
        from_stdin = "Stdin evidence\nLiteral $(not-a-command) and `backticks`.\n"
        source = self.directory / "evidence.txt"
        source.write_text(from_file, encoding="utf-8")
        self.json_cli("note", "--file", source)
        self.json_cli("note", "--stdin", input_text=from_stdin)
        self.json_cli("note", "--file", "-", input_text="Dash input evidence.")
        exported = self.json_cli("export")
        self.assertEqual([event["text"] for event in exported], [from_file, from_stdin, "Dash input evidence."])

    def test_fact_correction_history_and_idempotency(self):
        first = self.json_cli("fact", "project.port", "Service port is 8080.", "--idempotency-key", "old-port")
        retry = self.json_cli("fact", "project.port", "Service port is 8080.", "--idempotency-key", "old-port")
        self.assertTrue(retry["duplicate"])
        self.assertEqual(first["id"], retry["id"])
        self.json_cli("fact", "project.port", "Service port is 9090.")
        current = self.json_cli("recall", "Service port", "--mode", "lexical")
        self.assertIn("9090", current["text"])
        self.assertNotIn("8080", current["text"])
        history = self.json_cli("recall", "Service port", "--mode", "lexical", "--include-superseded")
        self.assertIn("8080", history["text"])
        self.assertRegex(history["text"].lower(), r"superseded|historical|inactive")
        self.assertEqual(len(self.json_cli("export")), 2)

    def test_namespace_option_isolates_shared_database(self):
        self.json_cli("note", "Alpha project code ALPHA-42.", namespace="alpha")
        self.json_cli("note", "Beta project code BETA-51.", namespace="beta")
        alpha = self.json_cli("export", namespace="alpha")
        beta = self.json_cli("export", namespace="beta")
        self.assertEqual([e["seq"] for e in alpha], [0])
        self.assertEqual([e["seq"] for e in beta], [0])
        self.assertNotIn("BETA-51", json.dumps(alpha))
        self.assertNotIn("ALPHA-42", json.dumps(beta))

    def test_exact_lookup_and_verification_across_source_revisions(self):
        first = self.json_cli("fact", "service.port", "8080")
        second = self.json_cli("fact", "service.port", "9090")
        latest = self.json_cli("lookup", "service.port", "missing.key")
        self.assertEqual(latest["status"], "complete")
        self.assertEqual(latest["answer"], {"service.port": "9090", "missing.key": None})
        self.assertEqual(latest["revision"], second["seq"])
        prior = self.json_cli("lookup", "service.port", "--revision", first["seq"])
        self.assertEqual(prior["answer"], {"service.port": "8080"})
        claims = json.dumps([{"key": "service.port", "equals": "8080"}])
        self.assertFalse(self.json_cli("verify", claims)["answer"])
        historical = self.json_cli("verify", claims, "--revision", first["seq"])
        self.assertEqual(historical["status"], "verified")
        self.assertTrue(historical["answer"])
        self.assertEqual(historical["evidence"][0]["source_id"], first["id"])
        empty = self.json_cli("lookup", "service.port", "--revision", -1)
        self.assertIsNone(empty["answer"]["service.port"])

    def test_verification_json_payload_and_unresolved_budget(self):
        self.json_cli("fact", "build.target", "café\nrelease")
        claims = [{"key": "build.target", "equals": "café\nrelease"},
                  {"key": "deploy.ready", "exists": False}]
        payload = json.dumps(claims, ensure_ascii=False)
        incomplete = self.json_cli("verify", "--stdin", "--max-reads", 1, input_text=payload)
        self.assertEqual(incomplete["status"], "unresolved")
        self.assertIsNone(incomplete["answer"])
        self.assertEqual(incomplete["reads_used"], 1)
        path = self.directory / "claims.json"
        path.write_text(payload, encoding="utf-8")
        completed = self.json_cli("verify", "--file", path, "--max-reads", 2)
        self.assertEqual(completed["status"], "verified")
        self.assertTrue(completed["answer"])
        self.assertEqual(completed["reads_used"], 2)
        duplicate = self.json_cli("verify", json.dumps([claims[0], claims[0]]), "--max-reads", 1)
        self.assertTrue(duplicate["answer"])
        self.assertEqual(duplicate["reads_used"], 1)
        for value in ("not JSON", '{"key":"build.target"}',
                      '[{"key":"build.target","equals":1}]'):
            rejected = self.cli("verify", value, check=False)
            self.assertEqual(rejected.returncode, 2)
            self.assertNotIn("Traceback", rejected.stderr)
        self.assertEqual(len(self.json_cli("export")), 1)

    def test_budgeted_text_only_output_adds_no_newline(self):
        self.json_cli("note", "Budgeted evidence café 🔬 " * 100, "--pin")
        for command in (("wake",), ("recall", "Budgeted evidence")):
            for budget in (0, 1, 80):
                with self.subTest(command=command, budget=budget):
                    payload = self.json_cli(*command, "--budget-chars", budget)
                    text_only = self.cli(*command, "--budget-chars", budget, "--text-only")
                    self.assertEqual(text_only.stdout, payload["text"])
                    self.assertLessEqual(len(text_only.stdout), budget)

    def test_digested_summary_workflow_and_zoom(self):
        self.json_cli("note", "The telescope was calibrated.", "--source", "unit://calibration")
        self.json_cli("note", "The telescope observed Saturn.", "--source", "unit://observation")
        task = self.json_cli("nap")["tasks"][0]
        merged = self.json_cli(
            "merge", task["lo"], task["hi"], "Calibrated telescope, then observed Saturn.",
            "--expected-digest", task["expected_digest"],
        )
        self.assertEqual(merged["source_digest"], task["expected_digest"])
        zoom = self.json_cli("zoom", 0, 1)
        self.assertIn("unit://calibration", json.dumps(zoom))
        self.assertIn("unit://observation", json.dumps(zoom))
        stale = self.cli("merge", 0, 1, "Must not commit.", "--expected-digest", "invalid-digest", check=False)
        self.assertNotEqual(stale.returncode, 0)
        self.assertNotIn("Traceback", stale.stderr)
        self.assertEqual(len(self.json_cli("export")), 2)

    def test_documented_summary_and_cluster_aliases(self):
        self.json_cli("note", "First source for the documented workflow.")
        self.json_cli("note", "Second source for the documented workflow.")
        task = self.json_cli("nap")["tasks"][0]
        merged = self.json_cli(
            "merge", 0, 1, "--summary", "Two source records in admission order.",
            "--expected-digest", task["expected_digest"],
        )
        self.assertEqual(merged["summary"], "Two source records in admission order.")
        conflict = self.cli("merge", 0, 1, "Positional summary.", "--summary", "Conflicting summary.", check=False)
        self.assertNotEqual(conflict.returncode, 0)
        consolidated = self.json_cli("consolidate", "--clusters", 2, "--epochs", 1)
        self.assertTrue(consolidated["published"])
        self.assertEqual(consolidated["source_count"], 2)

    def test_validation_errors_do_not_write_partial_events(self):
        source = self.directory / "text.txt"
        source.write_text("File input.", encoding="utf-8")
        cases = [
            ("note", "Inline input.", "--file", str(source)),
            ("note", "Input.", "--event-time", "nan"),
            ("note", "Input.", "--event-time", "2026-11-15T12:00:00"),
            ("fact", "", "Input."),
            ("recall", "query", "--budget-chars", "-1"),
        ]
        for arguments in cases:
            with self.subTest(arguments=arguments):
                result = self.cli(*arguments, check=False)
                self.assertNotEqual(result.returncode, 0)
                self.assertNotIn("Traceback", result.stderr)
        empty = self.cli("note", "--stdin", input_text="  \n", check=False)
        self.assertNotEqual(empty.returncode, 0)
        self.assertEqual(self.json_cli("export"), [])

    def test_codex_block_prints_resource_without_creating_database(self):
        block = self.cli("codex-block")
        self.assertTrue(block.stdout.strip())
        self.assertEqual(block.stdout, (PROJECT_ROOT / "AGENTS.md").read_text(encoding="utf-8"))
        self.assertEqual(block.stdout, (PROJECT_ROOT / "integrations/AGENTS.fragment.md").read_text(encoding="utf-8"))
        self.assertIn("verify", block.stdout)
        self.assertFalse(self.db.exists())

    def test_version_identifies_loaded_code_despite_stale_distribution_metadata(self):
        from taskmem import __version__

        # A source checkout can shadow an older installed distribution. The
        # executable must identify its own code, not unrelated package metadata.
        stale = self.directory / "taskmem_prototype-0.0.0.dist-info"
        stale.mkdir()
        (stale / "METADATA").write_text(
            "Metadata-Version: 2.1\nName: taskmem-prototype\nVersion: 0.0.0\n",
            encoding="utf-8",
        )
        self.assertEqual(self.cli("--version").stdout, f"TaskMem {__version__}\n")
        self.assertFalse(self.db.exists())

    def test_offline_installation_in_temporary_target_runs_without_site_packages(self):
        staging = self.directory / "package-source"
        target = self.directory / "installed"
        shutil.copytree(
            PROJECT_ROOT, staging,
            ignore=shutil.ignore_patterns("__pycache__", "*.egg-info", "build", "dist", ".git"),
        )
        installed = subprocess.run(
            [sys.executable, "-m", "pip", "install", "--no-index", "--no-deps", "--no-build-isolation",
             "--no-cache-dir", "--target", str(target), str(staging)],
            capture_output=True, text=True, cwd=self.directory, timeout=60,
        )
        self.assertEqual(installed.returncode, 0, installed.stdout + installed.stderr)
        program = "import runpy,sys; sys.path.insert(0,sys.argv.pop(1)); runpy.run_module('taskmem',run_name='__main__')"
        installed_db = self.directory / "installed.sqlite3"
        probe = subprocess.run(
            [sys.executable, "-I", "-S", "-c", program, str(target), "--db", str(installed_db),
             "--namespace", "installed", "note", "Installed package source proof."],
            capture_output=True, text=True, cwd=self.directory, timeout=20,
        )
        self.assertEqual(probe.returncode, 0, probe.stdout + probe.stderr)
        self.assertEqual(json.loads(probe.stdout)["event"]["text"], "Installed package source proof.")
        resource = subprocess.run(
            [sys.executable, "-I", "-S", "-c", program, str(target), "--db", str(installed_db), "codex-block"],
            capture_output=True, text=True, cwd=self.directory, timeout=20,
        )
        self.assertEqual(resource.returncode, 0, resource.stdout + resource.stderr)
        self.assertTrue(resource.stdout.strip())
        from taskmem.scoped import INPUTS, SOURCE
        for name in INPUTS:
            self.assertEqual((target / "taskmem" / "lean" / name).read_bytes(), (SOURCE / name).read_bytes())

    def test_no_create_reads_never_make_a_database(self):
        missing = self.directory / "absent" / "memory.sqlite3"
        completed = subprocess.run(
            [sys.executable, "-m", "taskmem", "--db", str(missing), "--no-create", "recall", "anything"],
            capture_output=True, text=True, cwd=self.directory, env=self.env, timeout=30,
        )
        self.assertEqual(completed.returncode, 1, completed.stdout + completed.stderr)
        self.assertEqual(json.loads(completed.stderr)["type"], "FileNotFoundError")
        self.assertFalse(missing.parent.exists())
        refused = self.cli("--no-create", "init", check=False)
        self.assertEqual(refused.returncode, 2)
        self.assertFalse(self.db.exists())

    def test_heredoc_query_matches_as_a_phrase(self):
        self.json_cli("note", "The cache key is $(whoami)-`date` exactly.")
        self.json_cli("note", "An unrelated remark, exactly once.")
        script = (
            '"$1" -m taskmem --db "$2" --namespace cli-test recall --stdin --mode lexical <<\'TASKMEM_QUERY\'\n'
            "$(whoami)-`date` exactly\n"
            "TASKMEM_QUERY\n"
        )
        completed = subprocess.run(
            ["sh", "-c", script, "sh", sys.executable, str(self.db)],
            capture_output=True, text=True, cwd=self.directory, env=self.env, timeout=30,
        )
        self.assertEqual(completed.returncode, 0, completed.stdout + completed.stderr)
        matches = json.loads(completed.stdout)["matches"]
        self.assertEqual(matches[0]["seq"], 0)
        # Full token coverage scores 2; only the exact phrase lifts a match past 3.
        self.assertGreater(matches[0]["score"], 3)
        self.assertLess(matches[1]["score"], 2)

    def test_revise_and_redact_accept_displayed_sequence_references(self):
        self.json_cli("note", "The first value is amberheron5521.")
        self.json_cli("note", "The second value is slatefinch8842.")
        revised = self.json_cli("revise", "#0", "--stdin", input_text="The first value is corrected.")
        self.assertTrue(revised["changed"])
        self.assertTrue(revised["storage_scrub"]["complete"])
        redacted = self.json_cli("redact", "#1")
        self.assertTrue(redacted["redacted"])
        exported = self.json_cli("export")
        self.assertEqual([event["text"] for event in exported], ["The first value is corrected.", "[redacted by user]"])
        self.assertEqual(self.json_cli("zoom", "#1")["items"][0]["kind"], "redacted")
        self.assertTrue(self.json_cli("scrub")["storage_scrub"]["complete"])
        stored = b"".join(
            path.read_bytes() for path in self.directory.iterdir() if path.name.startswith(self.db.name)
        )
        self.assertNotIn(b"amberheron5521", stored)
        self.assertNotIn(b"slatefinch8842", stored)


if __name__ == "__main__":
    unittest.main()
