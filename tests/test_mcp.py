"""Exercise a real optional MCP SDK stdio client/server pair in temporary scopes."""

from contextlib import asynccontextmanager
from datetime import timedelta
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest

try:
    from mcp import ClientSession, StdioServerParameters
    from mcp.client.stdio import stdio_client
except ImportError:
    MCP_AVAILABLE = False
else:
    MCP_AVAILABLE = True


PROJECT_ROOT = Path(__file__).resolve().parents[1]


@unittest.skipUnless(MCP_AVAILABLE, "Optional MCP SDK is not installed")
class MCPStdioTests(unittest.IsolatedAsyncioTestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="taskmem-mcp-test-")
        self.addCleanup(self.temp.cleanup)
        self.directory = Path(self.temp.name)
        self.db = self.directory / "memory.sqlite3"

    @asynccontextmanager
    async def session(self, namespace="mcp-test", via_cli=False):
        environment = os.environ.copy()
        environment["PYTHONPATH"] = str(PROJECT_ROOT)
        arguments = ["-m", "taskmem.mcp_server", "--db", str(self.db), "--namespace", namespace]
        if via_cli:
            arguments = ["-m", "taskmem", "--db", str(self.db), "--namespace", namespace, "mcp"]
        server = StdioServerParameters(
            command=sys.executable,
            args=arguments,
            env=environment,
            cwd=self.directory,
        )
        with tempfile.TemporaryFile(mode="w+", encoding="utf-8") as error_log:
            try:
                async with stdio_client(server, errlog=error_log) as (read, write):
                    async with ClientSession(read, write, read_timeout_seconds=timedelta(seconds=15)) as client:
                        initialized = await client.initialize()
                        self.assertEqual(initialized.serverInfo.name, "TaskMem")
                        self.assertTrue(initialized.protocolVersion)
                        yield client
            except BaseException as error:
                error_log.seek(0)
                captured = error_log.read()
                if captured and hasattr(error, "add_note"):
                    error.add_note("TaskMem server stderr:\n" + captured)
                raise

    def payload(self, result):
        self.assertFalse(result.isError, str(result))
        structured = getattr(result, "structuredContent", None)
        if structured is not None:
            self.assertIsInstance(structured, dict)
            return structured
        texts = [item.text for item in result.content if getattr(item, "type", None) == "text"]
        self.assertTrue(texts, str(result))
        return json.loads("\n".join(texts))

    async def test_initialize_discover_call_and_reopen(self):
        async with self.session(via_cli=True) as client:
            listing = await client.list_tools()
            tools = {tool.name: tool for tool in listing.tools}
            self.assertTrue({"note", "fact", "recall", "wake", "nap", "merge", "zoom", "stats", "consolidate", "lookup", "verify"}.issubset(tools))
            self.assertIn("text", tools["note"].inputSchema.get("required", []))
            self.assertTrue(tools["recall"].annotations.readOnlyHint)
            self.assertTrue(tools["verify"].annotations.readOnlyHint)
            self.assertTrue(tools["lookup"].annotations.readOnlyHint)
            self.assertFalse(tools["note"].annotations.readOnlyHint)
            source = "MCP source evidence: lunar sample ID LM-731."
            args = {"text": source, "source": "unit://mcp/sample", "idempotency_key": "mcp-request"}
            created = self.payload(await client.call_tool("note", args))
            retry = self.payload(await client.call_tool("note", args))
            self.assertEqual(created["id"], retry["id"])
            self.assertTrue(retry["duplicate"])
            recalled = self.payload(await client.call_tool("recall", {"query": "lunar sample", "mode": "lexical"}))
            self.assertIn("LM-731", recalled["text"])
            zoom = self.payload(await client.call_tool("zoom", {"lo": 0}))
            self.assertIn("unit://mcp/sample", json.dumps(zoom))
            self.assertIn(source, json.dumps(zoom))
        async with self.session() as reopened:
            persisted = self.payload(await reopened.call_tool("zoom", {"lo": 0}))
            self.assertIn("LM-731", json.dumps(persisted))

    async def test_fact_history_tiny_budgets_and_validation(self):
        async with self.session() as client:
            self.payload(await client.call_tool("fact", {"key": "service.port", "text": "Service port is 8080."}))
            self.payload(await client.call_tool("fact", {"key": "service.port", "text": "Service port is 9090."}))
            current = self.payload(await client.call_tool("recall", {"query": "Service port", "mode": "lexical"}))
            self.assertIn("9090", current["text"])
            self.assertNotIn("8080", current["text"])
            historical = self.payload(await client.call_tool("recall", {
                "query": "Service port", "mode": "lexical", "include_superseded": True,
            }))
            self.assertIn("8080", historical["text"])
            self.assertRegex(historical["text"].lower(), r"superseded|historical|inactive")
            for budget in (0, 1, 32):
                result = self.payload(await client.call_tool("wake", {"budget_chars": budget}))
                self.assertEqual(result["chars"], len(result["text"]))
                self.assertLessEqual(result["chars"], budget)
            bad = await client.call_tool("note", {"text": ""})
            self.assertTrue(bad.isError)
            # A rejected tool call must not terminate the protocol session.
            self.payload(await client.call_tool("stats", {}))

    async def test_digested_summary_roundtrip_over_stdio(self):
        async with self.session() as client:
            self.payload(await client.call_tool("note", {"text": "First chronological source.", "source": "unit://first"}))
            self.payload(await client.call_tool("note", {"text": "Second chronological source.", "source": "unit://second"}))
            task = self.payload(await client.call_tool("nap", {"limit": 1}))["tasks"][0]
            merged = self.payload(await client.call_tool("merge", {
                "lo": task["lo"], "hi": task["hi"], "summary": "First source followed by the second.",
                "expected_digest": task["expected_digest"],
            }))
            self.assertEqual(merged["source_digest"], task["expected_digest"])
            zoom = self.payload(await client.call_tool("zoom", {"lo": 0, "hi": 1}))
            self.assertIn("unit://first", json.dumps(zoom))
            self.assertIn("unit://second", json.dumps(zoom))
            rejected = await client.call_tool("merge", {
                "lo": 0, "hi": 1, "summary": "Stale overwrite must fail.", "expected_digest": "wrong-digest",
            })
            self.assertTrue(rejected.isError)
            self.payload(await client.call_tool("stats", {}))

    async def test_exact_claims_revision_and_abstention_over_stdio(self):
        async with self.session() as client:
            first = self.payload(await client.call_tool("fact", {"key": "project.database", "text": "SQLite"}))
            second = self.payload(await client.call_tool("fact", {"key": "project.database", "text": "PostgreSQL"}))
            current = self.payload(await client.call_tool("lookup", {"keys": ["project.database"]}))
            self.assertEqual(current["answer"], {"project.database": "PostgreSQL"})
            self.assertEqual(current["revision"], second["seq"])
            claims = [{"key": "project.database", "equals": "SQLite"}]
            old = self.payload(await client.call_tool("verify", {"claims": claims, "revision": first["seq"]}))
            self.assertEqual(old["status"], "verified")
            self.assertTrue(old["answer"])
            self.assertEqual(old["evidence"][0]["source_id"], first["id"])
            revised = self.payload(await client.call_tool("verify", {"claims": claims}))
            self.assertEqual(revised["status"], "verified")
            self.assertFalse(revised["answer"])
            unresolved = self.payload(await client.call_tool("verify", {"claims": claims, "max_reads": 0}))
            self.assertEqual(unresolved["status"], "unresolved")
            self.assertIsNone(unresolved["answer"])
            absent = self.payload(await client.call_tool("verify", {
                "claims": [{"key": "never.recorded", "exists": False}], "max_reads": 1,
            }))
            self.assertTrue(absent["answer"])
            malformed = await client.call_tool("verify", {"claims": [{"key": "project.database", "equals": "SQLite", "exists": True}]})
            self.assertTrue(malformed.isError)
            # The SDK must not coerce true/1.0/"1" into a revision or read budget
            # before the core can apply the strict integer contract.
            for name, args in (("lookup", {"keys": ["project.database"]}),
                               ("verify", {"claims": claims})):
                for field in ("revision", "max_reads"):
                    for invalid in (True, 1.0, "1"):
                        with self.subTest(tool=name, field=field, invalid=invalid):
                            rejected = await client.call_tool(name, {**args, field: invalid})
                            self.assertTrue(rejected.isError)
            self.payload(await client.call_tool("stats", {}))

    async def test_server_namespace_configuration_isolates_sources(self):
        async with self.session(namespace="alpha") as alpha:
            self.payload(await alpha.call_tool("note", {"text": "Alpha source ALPHA-981."}))
        async with self.session(namespace="beta") as beta:
            created = self.payload(await beta.call_tool("note", {"text": "Beta source BETA-672."}))
            self.assertEqual(created["seq"], 0)
            result = self.payload(await beta.call_tool("wake", {}))
            self.assertIn("BETA-672", result["text"])
            self.assertNotIn("ALPHA-981", json.dumps(result))
        async with self.session(namespace="alpha") as alpha:
            result = self.payload(await alpha.call_tool("wake", {}))
            self.assertIn("ALPHA-981", result["text"])
            self.assertNotIn("BETA-672", json.dumps(result))


if __name__ == "__main__":
    unittest.main()
