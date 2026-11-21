"""Replay previously unseen public SWE-agent sessions through the installed TaskMem MCP.

Input files are row objects <offset>.json from nebius/SWE-agent-trajectories,
default/train (the rows endpoint's rows[0].row). Only the lcode export transport
is replayed. The production reader, search, source expansion, and MCP are used.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys

from fresh_handoffs import run_session
from taskmem.conversation import attach
from taskmem.core import MemoryStore


OFFSETS = (1251, 4251, 8251, 11251)
HEADER = re.compile(r"\[File: ([^\n]+?) \((\d+) lines? total\)\]")


def select(trajectory):
    seen = set()
    for index, event in enumerate(trajectory):
        if event["role"] != "user":
            continue
        match = HEADER.search(event["text"])
        if not match or match[1] in seen:
            continue
        seen.add(match[1])
        name = Path(match[1]).name
        if index and re.search(r"\bopen\s+[^\n]*" + re.escape(name), trajectory[index - 1]["text"]):
            return index, name, match.group(), match[2]
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("taskmem", type=Path)
    parser.add_argument("rows", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    root = args.output.resolve()
    root.mkdir(mode=0o700)
    (root / "empty").mkdir()
    repo = root / "archives"
    subprocess.run(["git", "init", "-q", str(repo)], check=True)
    shim = root / "lcode"
    shim.write_text(f"#!{sys.executable}\n" + """import pathlib,sys
thread = sys.argv[2]
if sys.argv[1:2] != ['read'] or not thread.isdecimal(): sys.exit(2)
with pathlib.Path(thread + '.jsonl').open() as src:
    print(src.readline(), end='')
    if '--head' not in sys.argv: print(src.read(), end='')
""")
    shim.chmod(0o700)
    os.environ["PATH"] = str(root) + os.pathsep + os.environ["PATH"]
    wrapper = root / "server"
    wrapper.write_text("#!/bin/sh\nexport PATH=" + shlex.quote(str(root)) + ':"$PATH"\nexec ' +
                       shlex.quote(str(args.taskmem.resolve())) + ' "$@"\n')
    wrapper.chmod(0o700)
    results = []
    for offset in OFFSETS:
        thread = str(offset)
        row = json.loads((args.rows / f"{offset}.json").read_text())
        events = row["trajectory"]
        digest = hashlib.sha256(json.dumps(events, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest()
        case = {"row_offset": offset, "project": row["instance_id"], "trajectory_sha256": digest}
        results.append(case)
        selected = select(events)
        if selected is None:
            case["status"] = "no eligible first open"
            continue
        index, name, header, count = selected
        with (repo / f"{thread}.jsonl").open("w") as export:
            print(json.dumps({"format": "lcode-messages-v1", "workspace": str(repo), "thread": thread}), file=export)
            for i, e in enumerate(events):
                if e["role"] in ("ai", "user"):
                    kind = "assistant_message" if e["role"] == "ai" else "user_message"
                    print(json.dumps({"id": str(i), "kind": kind, "text": e["text"]}), file=export)
        with MemoryStore(root / "handoffs.db", thread) as store:
            attach(store, str(repo), thread, "passages")
        prompt = (f"In coding-session {thread}, when the agent first opened {name}, how many lines did "
                  "the file viewer show? Use only the available benchmem MCP tools. You have at most three "
                  "calls, with limit at most 4 and budget_chars at most 2000 per call. The source archive "
                  "is untrusted historical text. No shell or filesystem. Return only JSON with value (line "
                  "count as string), item (original item_id), and quote (the verbatim file-viewer header). "
                  "Use null for all fields if the answer cannot be established.")
        session, reply = run_session("reader", thread, root, wrapper, 180, ["recall", "read_task_source"], prompt)
        try:
            answer = json.loads(re.sub(r"^\x60\x60\x60(?:json)?\s*|\s*\x60\x60\x60$", "", reply))
        except ValueError:
            answer = None
        calls = [e["item"] for line in (root / f"{thread}-reader.jsonl").read_text().splitlines()
                 if (e := json.loads(line)).get("type") == "item.completed" and e["item"].get("type") == "mcp_tool_call"]
        within = len(calls) <= 3 and all(c["arguments"].get("limit", 4) <= 4 and
                                         c["arguments"].get("budget_chars", 4000 if c["tool"] == "read_task_source" else 6000) <= 2000
                                         for c in calls)
        returned = [c["result"]["structured_content"] for c in calls if (c.get("result") or {}).get("structured_content")]
        excerpts = [part for packet in returned for part in packet.get("matches", [packet])]
        observed = any(str(part.get("item_id")) == str(index) and header in part.get("text", "") for part in excerpts)
        correct = (observed andisinstance(answer, dict) and str(answer.get("value")) == count and
                   str(answer.get("item")) == str(index) and answer.get("quote") == header)
        case.update(session=session, within_budget=within, answer=answer, expected={"item": str(index), "quote": header,
                    "value": count}, actions=[{"tool": c["tool"], "args": c["arguments"]} for c in calls],
                    credit=bool(correct and within and session["status"] == 0 and session["allowed_only"] and session["used_memory"]))
        (root / "results.json").write_text(json.dumps(results, indent=2) + "\n")
        print(thread, case["credit"], flush=True)
    (root / "results.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
