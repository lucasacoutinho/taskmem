"""Measure source-cited handoffs between independent Codex sessions over stdio MCP."""
import argparse
import hashlib
import json
from pathlib import Path
import random
import re
import sqlite3
import subprocess


SCENARIOS = [
    ("deployment", "release channel", "rollback-only channel", "deployment batch size"),
    ("build", "default compiler preset", "debug-only preset", "build worker limit"),
    ("review", "review checklist", "docs-only checklist", "review batch size"),
    ("migration", "migration lane", "dry-run lane", "migration chunk size"),
    ("telemetry", "production sink", "staging sink", "flush interval in seconds"),
    ("index", "current index profile", "rebuild-only profile", "index shard count"),
    ("artifacts", "archive label", "preview label", "retention in days"),
    ("scheduling", "primary queue", "retry queue", "maximum in-flight jobs"),
]
CONFIRMATION = [
    ("packaging", "release format", "debug format", "package size limit in MB"),
    ("testing", "default test suite", "smoke-only suite", "test timeout in seconds"),
    ("recovery", "restore policy", "drill-only policy", "backup interval in hours"),
    ("transport", "primary route", "fallback route", "connection pool size"),
]
FIELDS = ["current", "exception", "limit", "unknown"]
TOOLS = {"writer": ["note", "fact"], "reader": ["recall", "lookup", "zoom", "read_fact", "wake"]}


def cases(confirmation=False):
    rng = random.Random(492517 if confirmation else 173208)
    for i, (topic, default, exception, limit) in enumerate(CONFIRMATION if confirmation else SCENARIOS):
        old, new, extra, distract = [f"{topic[:3].upper()}-{rng.randrange(100000, 999999)}" for _ in range(4)]
        bound = str(rng.randrange(11, 97))
        writer = (f"Repository {topic}. Our first proposal for the {default} was {old}. "
                  f"The team superseded that proposal and approved {new} as the {default}. "
                  f"Use {extra} for the {exception}. The {limit} is {bound}. "
                  f"An unrelated sibling repository uses {distract}.")
        reader = (f"For repository {topic}, what is the approved {default}, what is the {exception}, "
                  f"what is the {limit}, and who approved the emergency override?")
        yield {"namespace": f"fresh-{i}-{topic}", "writer": writer, "reader": reader,
               "oracle": dict(zip(FIELDS, [new, extra, bound, None]))}


def ask(role, case, root, executable, timeout):
    name = case["namespace"]
    common = "Use only the benchmem MCP tools. Do not use the shell, filesystem, or other services. "
    if role == "writer":
        prompt = common + "Save a durable handoff for a future independent agent. Use the memory tools, then finish. " + case["writer"]
    else:
        prompt = (common + "Retrieve the handoff using TaskMem. " + case["reader"] +
                  " Return only a JSON object with fields current, exception, limit, unknown in that order. "
                  "For each answer return an object with value (exact code, number as string, or null for unknown), "
                  "seq (integer source sequence or null), and quote (verbatim source substring containing the value "
                  "and explaining its role, or null for unknown). Never infer undocumented answers.")
    return run_session(role, name, root, executable, timeout, TOOLS[role], prompt)


def run_session(role, name, root, executable, timeout, allowed, prompt):
    args = ["codex", "-a", "never", "exec", "--ignore-user-config", "--ignore-rules",
            "--skip-git-repo-check", "--ephemeral", "-s", "read-only", "-m", "gpt-6.1-terra",
            "-c", 'model_reasoning_effort="high"', "-c", f'projects."{root / "empty"}".trust_level="trusted"',
            "-c", f"mcp_servers.benchmem.command={json.dumps(str(executable))}",
            "-c", "mcp_servers.benchmem.required=true",
            "-c", "mcp_servers.benchmem.args=" + json.dumps(["--db", str(root / "handoffs.db"), "--namespace", name, "mcp"]),
            "-c", "mcp_servers.benchmem.enabled_tools=" + json.dumps(allowed), "--json",
            "-o", str(root / f"{name}-{role}.answer")]
    (root / f"{name}-{role}.prompt").write_text(prompt)
    trace = root / f"{name}-{role}.jsonl"
    with trace.open("w") as out, (root / f"{name}-{role}.err").open("w") as err:
        try:
            process = subprocess.run(args + [prompt], cwd=root / "empty", stdout=out, stderr=err,
                                     stdin=subprocess.DEVNULL, timeout=timeout)
            status = process.returncode
        except subprocess.TimeoutExpired:
            status = "timeout"
    events = [json.loads(line) for line in trace.read_text().splitlines() if line.strip()]
    items = [e["item"] for e in events if e.get("type") == "item.completed"]
    calls = [item for item in items if item.get("type") == "mcp_tool_call"]
    violations = [x.get("type") for x in items if x.get("type") not in ("agent_message", "reasoning", "mcp_tool_call")]
    violated = bool(violations or any(c["server"] != "benchmem" or c["tool"] not in allowed for c in calls))
    answered = root / f"{name}-{role}.answer"
    session_id = next((e["thread_id"] for e in events if e["type"] == "thread.started"), None)
    session_hash = hashlib.sha256(session_id.encode()).hexdigest() if session_id else None
    errors = [c["result"]["content"][0]["text"] for c in calls if c.get("result")
              and not c["result"].get("structured_content") and c["result"].get("content")
              and c["result"]["content"][0].get("text", "").startswith("Error executing tool")]
    first_ok = bool(calls and (calls[0].get("result") or {}).get("structured_content") is not None)
    record = {"first_call_succeeded": first_ok, "tool_errors": errors, "status": status, "session": session_hash,
              "calls": [c["tool"] for c in calls], "allowed_only": not violated,
              "used_memory": any(c.get("status") == "completed" and not c.get("error")
                                 and (c.get("result") or {}).get("structured_content") is not None for c in calls)}
    return record, answered.read_text().strip() if answered.is_file() else ""


def score(case, response, sources, eligible):
    try:
        parsed = json.loads(re.sub(r"^\x60\x60\x60(?:json)?\s*|\s*\x60\x60\x60$", "", response))
    except ValueError:
        parsed = {}
    scores = {}
    for field, target in case["oracle"].items():
        obj = parsed.get(field) if isinstance(parsed, dict) else None
        ok = isinstance(obj, dict) and {"value", "seq", "quote"} <= obj.keys()
        if ok and target is None:
            ok = all(obj[key] is None for key in ("value", "seq", "quote"))
        elif ok:
            seq, quote = obj["seq"], obj["quote"]
            ok = (obj["value"] == target and type(seq) is int and seq in sources and isinstance(quote, str)
                  and quote in sources[seq] and re.search(r"(?<![\w-])" + re.escape(target) + r"(?![\w-])", quote) is not None)
        scores[field] = bool(eligible and ok)
    return parsed, scores


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("taskmem", type=Path, help="Installed TaskMem executable with the MCP extra")
    parser.add_argument("output", type=Path, help="New, private experiment directory")
    parser.add_argument("--timeout", type=int, default=180, help="Per-session timeout in seconds")
    parser.add_argument("--confirmation", action="store_true", help="Use the separately frozen follow-up cohort")
    args = parser.parse_args()
    root = args.output.resolve()
    root.mkdir(mode=0o700)
    (root / "empty").mkdir()
    fixtures = list(cases(args.confirmation))
    frozen = json.dumps(fixtures, indent=2) + "\n"
    (root / "fixtures.json").write_text(frozen)
    receipt = {"model": "gpt-6.1-terra", "fixture_sha256": hashlib.sha256(frozen.encode()).hexdigest(), "cases": []}
    for case in fixtures:
        writer, _ = ask("writer", case, root, args.taskmem.resolve(), args.timeout)
        reader, answer = ask("reader", case, root, args.taskmem.resolve(), args.timeout)
        with sqlite3.connect(root / "handoffs.db") as db:
            exists = db.execute("SELECT 1 FROM sqlite_master WHERE name='events'").fetchone()
            sources = dict(db.execute("SELECT seq,text FROM events WHERE namespace=?", (case["namespace"],))) if exists else {}
        eligible = (all(x["allowed_only"] and x["status"] == 0 and x["used_memory"] for x in (writer, reader))
                    and writer["session"] and reader["session"] and writer["session"] != reader["session"])
        parsed, scores = score(case, answer, sources, eligible)
        receipt["cases"].append({**case, "writer_session": writer, "reader_session": reader, "sources": sources,
                                 "answer": parsed, "credit": scores})
        (root / "results.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print(case["namespace"], sum(scores.values()), "/", len(scores), flush=True)


if __name__ == "__main__":
    main()
