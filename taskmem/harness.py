"""Local harness entry points. Only the host's original interactive text enters interpret()."""
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
import time
from uuid import uuid4

from .core import MemoryStore
from .mcp_server import create_server

# A shorter final reply is rarely a result worth keeping; a longer one is cut to this many characters.
HANDOFF_MIN, HANDOFF_MAX = 200, 4000
# These hosts are recognised by their processes. Any other host states that its session is interactive.
PROCESS_HOSTS = ("codex", "claude", "cursor")
REPLY_EVENTS = ("Stop", "afterAgentResponse")
PROMPT_HOSTS = ("lcode", "codex", "claude", "cursor", "omp")
# Seconds between two passes over one repository's lcode threads, and the threads one pass may read.
LCODE_INTERVAL, LCODE_READS = 60, 8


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


def repository_aliases():
    config = Path.home() / ".taskmem" / "repositories.json"
    aliases = json.loads(config.read_text()) if config.is_file() else {}
    if not isinstance(aliases, dict) or any(not isinstance(k, str) or not isinstance(v, str) for k, v in aliases.items()):
        raise ValueError("Invalid TaskMem repository aliases")
    if len({v.casefold() for v in aliases.values()}) != len(aliases):
        raise ValueError("Ambiguous TaskMem repository aliases")
    return aliases


def repository_settings(root):
    aliases = repository_aliases()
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


def save_reply(store, origin, host, session, turn, text, keep_end=False):
    """Store one final reply as a tagged note. A retry of the same turn stores nothing new."""
    if len(text) > HANDOFF_MAX:
        cut = f"[truncated; the reply had {len(text)} characters]"
        text = f"{cut} … {text[-HANDOFF_MAX:]}" if keep_end else f"{text[:HANDOFF_MAX]} … {cut}"
    return store.note(f"Automatically captured final reply of {origin}:\n{text}",
                      source=f"{host}/{session}", tags=["handoff", "auto"],
                      idempotency_key=f"handoff/{host}/{session}/{turn}")


def handoff(host, message, db, owner):
    """Save the reply that ended an interactive turn, so a later session can wake to it."""
    if host == "cursor":
        roots = message.get("workspace_roots")
        if message.get("hook_event_name") != "afterAgentResponse" or not isinstance(roots, list) or len(roots) != 1:
            return None
        text, session, cwd, turn = message.get("text"), message.get("conversation_id"), roots[0], message.get("generation_id")
    else:
        if message.get("hook_event_name") != "Stop" or message.get("stop_hook_active"):
            return None
        text, session, cwd, turn = (message.get(k) for k in ("last_assistant_message", "session_id", "cwd", "turn_id"))
    if message.get("agent_id") or message.get("agent_type"):
        return None
    if any(not isinstance(v, str) or not v.strip() for v in (text, session, cwd)):
        return None
    text = text.strip()
    if len(text) < HANDOFF_MIN:
        return None
    if not (standalone_terminal(host) if host in PROCESS_HOSTS else message.get("source") == "interactive"):
        return None
    root = git_root(cwd)
    if root is None:
        return None
    # A host that does not name the turn is retried with the same reply text.
    if not isinstance(turn, str) or not turn.strip():
        turn = hashlib.sha256(text.encode()).hexdigest()[:16]
    with MemoryStore(db, namespace=namespace(root), profile_owner=owner) as store:
        # Cursor sends all assistant text of the turn in one string. The final message is at its end.
        return save_reply(store, f"an interactive {host} turn", host, session, turn, text, keep_end=host == "cursor")


def final_reply(rows, busy):
    """Return the ID and text of the reply that ended the newest finished run.

    A busy thread's newest run is unfinished even when lcode marks none of its messages active,
    as it does for a run that waits on the user.
    """
    runs = {}
    for row in rows:
        runs.setdefault(row.get("run"), []).append(row)
    for messages in reversed(list(runs.values())[:-1 if busy else None]):
        replies = [m for m in messages if m.get("kind") == "assistant_message" and isinstance(m.get("text"), str)]
        if replies and not any(m.get("active") for m in messages):
            return replies[-1].get("id"), replies[-1]["text"].strip()
    return None


def lcode_threads(root):
    listing = subprocess.run(["lcode", "threads", "--json"], cwd=root, stdin=subprocess.DEVNULL,
                             capture_output=True, text=True, timeout=30, check=True)
    return json.loads(listing.stdout)


def lcode_replies(root, db, owner):
    """Save the final reply of each lcode thread in this repository whose output changed since the last pass.

    lcode keeps every driver's messages, so this covers threads whose driver runs no hook. A thread is read
    again only after its output time or idle state changes. Until a pass has marked a thread, a pass saves
    the two newest replies and marks the other threads as seen, so an existing history is not imported.
    """
    from .conversation import ArchiveUnavailable, exported
    now = int(time.time() * 1000)
    with MemoryStore(db, namespace=namespace(root), profile_owner=owner) as store:
        def mark(thread, at):
            with store._transaction(write=True):
                store.conn.execute("""INSERT INTO lcode_replies VALUES(?,?,?) ON CONFLICT(namespace,thread)
                    DO UPDATE SET output_at=excluded.output_at""", (store.namespace, thread, at))

        with store._transaction(write=True):
            seen = dict(store.conn.execute("SELECT thread,output_at FROM lcode_replies WHERE namespace=?",
                                           (store.namespace,)).fetchall())
            last = seen.pop("", None)
            if last is not None and now - last < LCODE_INTERVAL * 1000:
                return {"saved": 0, "skipped": "A pass over this repository ran less than a minute ago."}
            store.conn.execute("""INSERT INTO lcode_replies VALUES(?,'',?) ON CONFLICT(namespace,thread)
                DO UPDATE SET output_at=excluded.output_at""", (store.namespace, now))
        try:
            threads = lcode_threads(root)
        except (OSError, subprocess.SubprocessError, ValueError) as exc:
            return {"saved": 0, "skipped": "The lcode thread list is unavailable.", "detail": str(exc)[:200]}
        roots, changed = {}, []
        for thread in threads if isinstance(threads, list) else []:
            if not isinstance(thread, dict) or thread.get("parent") is not None:
                continue
            name, at, workspace = thread.get("thread_id"), thread.get("last_output_at"), thread.get("workspace")
            if not isinstance(name, str) or not name or not isinstance(at, int) or not isinstance(workspace, str):
                continue
            if workspace not in roots:
                roots[workspace] = git_root(workspace)
            # A busy thread is marked with a negative time, so it is read once more when it becomes idle.
            state = at if thread.get("status") == "idle" else -at
            if roots[workspace] == root and seen.get(name) != state:
                changed.append((at, name, state))
        changed.sort(reverse=True)
        saved, unreadable = 0, 0
        for position, (_, name, state) in enumerate(changed):
            if position < (2 if not seen else LCODE_READS):
                try:
                    # Two turns reach the previous reply of a thread whose newest run is still in progress.
                    with exported(root, name, tail=2) as rows:
                        reply = final_reply(list(rows), busy=state < 0)
                except ArchiveUnavailable:
                    unreadable += 1
                    continue
                except ValueError:
                    reply = None
                if reply and isinstance(reply[0], str) and len(reply[1]) >= HANDOFF_MIN:
                    saved += not save_reply(store, "an lcode thread", "lcode", name, reply[0], reply[1])["duplicate"]
            elif seen:
                break
            mark(name, state)
        return {"saved": saved, "changed_threads": len(changed), **({"unreadable": unreadable} if unreadable else {})}


def refresh_lcode_replies(root, db):
    """Start a detached pass when this repository already saves lcode replies. It must not touch stdio.

    The repository may hold untrusted files. The child runs in isolated mode from another directory,
    so Python never imports a module from the repository.
    """
    try:
        with MemoryStore(db, namespace=namespace(root)) as store:
            enabled = store.conn.execute("SELECT 1 FROM lcode_replies WHERE namespace=? AND thread=''",
                                         (store.namespace,)).fetchone()
        if enabled:
            subprocess.Popen([sys.executable, "-I", "-m", "taskmem.harness", "lcode-replies", root],
                             cwd=os.path.dirname(sys.executable), stdin=subprocess.DEVNULL,
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
    except (OSError, sqlite3.Error):
        pass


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
    if args == ["usage"]:
        try:
            with MemoryStore(db, "unbound", create=False) as store:
                report = store.usage()
        except FileNotFoundError as e:
            raise SystemExit(str(e))
        names = {namespace(root): alias for root, alias in repository_aliases().items()}
        for scope in report["namespaces"]:
            scope["repository"] = scope["repository"] or names.get(scope["namespace"])
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return 0
    if args and args[0] == "lcode-replies" and len(args) <= 2:
        off = args[1:] == ["off"]
        root = git_root(os.getcwd() if off or len(args) == 1 else args[1])
        if root is None:
            raise SystemExit("Open a Git checkout, or name one by its absolute path, to select its lcode threads.")
        if not off:
            print(json.dumps(lcode_replies(root, db, owner)))
        else:
            with MemoryStore(db, namespace(root)) as store, store._transaction(write=True):
                store.conn.execute("DELETE FROM lcode_replies WHERE namespace=?", (store.namespace,))
            print(json.dumps({"lcode_replies": "off"}))
        return 0
    if args == ["mcp"]:
        root = git_root(os.getcwd())
        repo, _ = repository_settings(root)
        if root:
            refresh_lcode_replies(root, db)
        server = create_server(db, namespace(root) if root else "unbound", owner,
                               repository=repo, profile_only=root is None)
        server.run(transport="stdio")
        return 0
    # A hook always pipes its event. A terminal on stdin means a mistyped command, which must not wait for input.
    if len(args) != 1 or not re.fullmatch(r"[a-z][a-z0-9-]{0,31}", args[0]) or sys.stdin.isatty():
        raise SystemExit("Expected mcp, profile, remember, usage, lcode-replies or a hook's host name with its event on stdin")
    host = args[0]
    line = sys.stdin.buffer.read(1024 * 1024 + 1)
    note = ""
    if len(line) <= 1024 * 1024:
        try:
            event = json.loads(line)
            if isinstance(event, dict):
                if event.get("hook_event_name") in REPLY_EVENTS:
                    handoff(host, event, db, owner)
                    if host != "cursor":
                        # Codex and Claude Code read a Stop hook's stdout as a decision, so this path prints nothing.
                        return 0
                elif host in PROMPT_HOSTS:
                    result = capture(host, event, db, owner)
                    note = context(result, include_profile=host in ("codex", "claude"))
        except (OSError, sqlite3.Error, ValueError, RuntimeError, subprocess.TimeoutExpired) as e:
            print("TaskMem hook unavailable (" + type(e).__name__ + ")", file=sys.stderr)
    if host == "cursor":
        print('{"continue":true}')
    elif host in ("lcode", "omp"):
        print(note)
    elif note:
        print(json.dumps({"hookSpecificOutput": {"hookEventName": "UserPromptSubmit", "additionalContext": note}}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
