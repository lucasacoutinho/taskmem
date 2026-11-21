"""Local harness entry points. Only the host's original interactive text enters interpret()."""
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
from uuid import uuid4

from .core import MemoryStore
from .mcp_server import create_server


def git_root(cwd):
    if not isinstance(cwd, str) or not Path(cwd).is_absolute():
        return None
    # A linked worktree and its primary checkout share one repository identity.
    clean_env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    result = subprocess.run(["git", "-C", cwd, "rev-parse", "--path-format=absolute", "--git-common-dir"],
                            capture_output=True, text=True, timeout=3, env=clean_env)
    if result.returncode:
        return None
    common = Path(result.stdout.rstrip("\n")).resolve()
    return str(common.parent if common.name == ".git" else common)


def standalone_terminal(host):
    """Exclude delegated, RPC, SDK and print-mode prompts from automatic writes on Linux."""
    pid = os.getppid()
    interactive = False
    while pid > 1:
        proc = Path("/proc") / str(pid)
        try:
            args = (proc / "cmdline").read_bytes().decode(errors="replace").rstrip("\0").split("\0")
            fields = (proc / "stat").read_text().rsplit(")", 1)[1].split()
            pid, tty = int(fields[1]), int(fields[4])
        except (OSError, IndexError, ValueError):
            return False
        if any(a.endswith("/lcode/packages/cli/src/main.ts") for a in args[:6]):
            return False
        program = Path(args[0]).name
        matches = program == host or (host == "claude" and "/share/claude/versions/" in args[0]) or (host == "cursor" and (
            program in ("agent", "cursor-agent") or any("/cursor-agent/versions/" in a for a in args[:3])))
        if matches:
            if any(a.split("=", 1)[0] in {"-p", "--print", "--headless", "--acp", "acp",
                                         "exec", "app-server", "--sdk-url", "--output-format"}
                   for a in args[1:]):
                return False
            interactive = interactive or bool(tty)
    return interactive


def repository_settings(root):
    config = Path.home() / ".taskmem" / "repositories.json"
    aliases = json.loads(config.read_text()) if config.is_file() else {}
    if not isinstance(aliases, dict) or any(not isinstance(k, str) or not isinstance(v, str) for k, v in aliases.items()):
        raise ValueError("Invalid TaskMem repository aliases")
    if len({v.casefold() for v in aliases.values()}) != len(aliases):
        raise ValueError("Ambiguous TaskMem repository aliases")
    return aliases.get(root, root), sorted(aliases.values())


def capture(host, message, db, owner):
    if host == "cursor":
        roots = message.get("workspace_roots")
        if not isinstance(roots, list) or len(roots) != 1:
            return None
        cwd, session, turn = roots[0], message.get("conversation_id"), message.get("generation_id")
        event = "beforeSubmitPrompt"
    else:
        cwd, session = message.get("cwd"), message.get("session_id")
        turn = message.get("prompt_id") if host == "claude" else message.get("turn_id")
        event = "UserPromptSubmit"
    text = message.get("prompt")
    if message.get("hook_event_name") != event or message.get("agent_id") or message.get("agent_type"):
        return None
    if any(not isinstance(v, str) or not v.strip() for v in (text, session, turn, cwd)):
        return None
    if host == "omp" and message.get("source") != "interactive":
        return None
    if host in ("codex", "claude", "cursor") and not standalone_terminal(host):
        return None
    root = git_root(cwd)
    if root is None:
        return None
    repo, known = repository_settings(root)
    with MemoryStore(db, namespace=namespace(root), profile_owner=owner) as store:
        return store.interpret(text, repo, host + "/" + session, turn, source="direct",
                               known=known, ignore_unrecognized=True)


def namespace(root):
    return "git-" + hashlib.sha256(os.fsencode(root)).hexdigest()


def context(result, *, include_profile=True):
    if not result or result.get("duplicate"):
        return ""
    decision = result["decision"]
    if decision["kind"] == "choose_scope":
        return decision["question"]
    p = result["profile"]
    if decision["kind"] == "accepted":
        return "TaskMem saved the instruction. " + json.dumps(p, ensure_ascii=False)
    if decision["kind"] == "clarify" and decision["reason"] != "wording":
        return "TaskMem needs clarification about " + decision["reason"] + "."
    if include_profile and (p["style"] or p["review_checks"] or
                            any(p[k] != "unspecified" for k in ("push", "commit"))):
        return "TaskMem user profile (existing host permissions apply): " + json.dumps(p, ensure_ascii=False)
    return ""


def terminal_profile(command, db, owner):
    root = git_root(os.getcwd())
    if root is None:
        raise SystemExit("Open a Git checkout to select a repository.")
    repo, known = repository_settings(root)
    with MemoryStore(db, namespace=namespace(root), profile_owner=owner) as store:
        if command == "profile":
            print(json.dumps(store.profile(repo), ensure_ascii=False, indent=2))
            return 0
        if not sys.stdin.isatty():
            raise SystemExit("Type the instruction in an interactive terminal.")
        conversation = "terminal/" + str(uuid4())
        question = f"TaskMem ({repo}) > "
        while True:
            try:
                text = input(question).strip()
            except EOFError:
                return 0
            if not text:
                return 0
            result = store.interpret(text, repo, conversation, str(uuid4()), source="direct",
                                     known=known, ignore_unrecognized=True)
            if result["decision"]["kind"] != "choose_scope":
                print(json.dumps(result, ensure_ascii=False, indent=2))
                return 0
            question = result["decision"]["question"] + " "


def main():
    args = sys.argv[1:]
    db = str(Path.home() / ".taskmem" / "memory.sqlite3")
    owner = "local-user"
    if args and args[0] in ("recall", "wake", "read-task-source", "task-status"):
        from .cli import main as taskmem_cli
        root = git_root(os.getcwd())
        if root is None:
            raise SystemExit("Open a Git checkout to select its evidence namespace.")
        return taskmem_cli(["--db", db, "--namespace", namespace(root), "--profile-owner", owner, *args])
    configure = len(args) == 4 and args[0] == "attach-lcode" and args[2] == "--retrieval"
    if configure or (len(args) == 2 and args[0] in ("attach-lcode", "detach-lcode")):
        from .conversation import attach
        root = git_root(os.getcwd())
        if root is None:
            raise SystemExit("Open the thread's Git checkout first.")
        with MemoryStore(db, namespace(root)) as store:
            if args[0] == "attach-lcode":
                print(json.dumps(attach(store, root, args[1], args[3] if configure else None)))
            else:
                with store._transaction(write=True):
                    removed = store.conn.execute("DELETE FROM lcode_threads WHERE namespace=? AND thread=?",
                                                 (store.namespace, args[1])).rowcount
                print(json.dumps({"thread_id": args[1], "detached": bool(removed)}))
        return 0
    if len(args) == 1 and args[0] in ("profile", "remember"):
        return terminal_profile(args[0], db, owner)
    if args == ["mcp"]:
        root = git_root(os.getcwd())
        repo, _ = repository_settings(root)
        server = create_server(db, namespace(root) if root else "unbound", owner,
                               repository=repo, profile_only=root is None)
        server.run(transport="stdio")
        return 0
    if len(args) != 1 or args[0] not in ("lcode", "codex", "claude", "cursor", "omp"):
        raise SystemExit("Expected mcp, profile, remember or a registered prompt hook name")
    host = args[0]
    line = sys.stdin.buffer.read(1024 * 1024 + 1)
    note = ""
    if len(line) <= 1024 * 1024:
        try:
            event = json.loads(line)
            if isinstance(event, dict):
                result = capture(host, event, db, owner)
                note = context(result, include_profile=host in ("codex", "claude"))
        except (OSError, sqlite3.Error, ValueError, RuntimeError, subprocess.TimeoutExpired) as e:
            print("TaskMem prompt hook unavailable (" + type(e).__name__ + ")", file=sys.stderr)
    if host == "cursor":
        print('{"continue":true}')
    elif host in ("lcode", "omp"):
        print(note)
    elif note:
        print(json.dumps({"hookSpecificOutput": {"hookEventName": "UserPromptSubmit", "additionalContext": note}}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
