"""Standard-library command line adapter for TaskMem."""

from __future__ import annotations

import argparse
from datetime import datetime
from importlib import resources
import json
import math
import os
from pathlib import Path
import sqlite3
import sys
from typing import Any, Sequence


DEFAULT_DB = "~/.taskmem/memory.sqlite3"


def add_store_options(parser: argparse.ArgumentParser) -> None:
    """Share the same configuration convention with the stdio server."""
    parser.add_argument(
        "--db", default=os.environ.get("TASKMEM_DB", DEFAULT_DB), metavar="PATH",
        help="SQLite path (TASKMEM_DB; default: ~/.taskmem/memory.sqlite3)",
    )
    parser.add_argument(
        "--namespace", default=os.environ.get("TASKMEM_NAMESPACE", "default"),
        help="Memory scope (TASKMEM_NAMESPACE; default: default)",
    )


def resolve_db(db: str) -> str:
    return str(Path(db).expanduser().resolve())


def _positive_int(value: str) -> int:
    try:
        number = int(value)
    except ValueError as exc:
        raise argparse.ArgumentTypeError("must be an integer") from exc
    if number <= 0:
        raise argparse.ArgumentTypeError("must be greater than zero")
    return number


def _sequence_number(value: str) -> int:
    try:
        number = int(value)
    except ValueError as exc:
        raise argparse.ArgumentTypeError("must be an integer") from exc
    if number < 0:
        raise argparse.ArgumentTypeError("must be a zero-based, nonnegative sequence number")
    return number


def _budget_chars(value: str) -> int:
    try:
        number = int(value)
    except ValueError as exc:
        raise argparse.ArgumentTypeError("must be an integer") from exc
    if not 0 <= number <= 100000:
        raise argparse.ArgumentTypeError("character budget must be between 0 and 100000")
    return number


def _revision_number(value: str) -> int:
    try:
        number = int(value)
    except ValueError as exc:
        raise argparse.ArgumentTypeError("must be an integer") from exc
    if number < -1:
        raise argparse.ArgumentTypeError("revision must be -1 (empty history) or a nonnegative source sequence")
    return number


def _evidence_options(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--revision", type=_revision_number,
                        help="Source sequence to inspect; default pins current state; -1 means empty history")
    parser.add_argument("--max-reads", type=_sequence_number, default=64,
                        help="Maximum distinct authoritative key probes, 0-128 (default: 64); not an I/O or token cap")


def _event_time(value: str) -> float:
    """Accept Unix seconds or ISO-8601 with an explicit timezone."""
    try:
        timestamp = float(value)
    except ValueError:
        try:
            parsed = datetime.fromisoformat(value.strip().replace("Z", "+00:00"))
        except ValueError as exc:
            raise argparse.ArgumentTypeError(
                "use Unix seconds or ISO-8601 with a timezone, e.g. 2026-11-15T12:00:00Z"
            ) from exc
        if parsed.tzinfo is None:
            raise argparse.ArgumentTypeError("ISO-8601 event time must include a timezone")
        timestamp = parsed.timestamp()
    if not math.isfinite(timestamp):
        raise argparse.ArgumentTypeError("event time must be finite")
    return timestamp


def _payload_options(parser: argparse.ArgumentParser, name: str = "text") -> None:
    parser.add_argument(name, nargs="?", help="Text; alternatively read a UTF-8 file or stdin")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--file", metavar="PATH", help="Read text from a UTF-8 file; '-' means stdin")
    group.add_argument("--stdin", action="store_true", help="Read text from standard input")


def _note_options(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--source", help="Provenance such as a file, URL, or task identifier")
    parser.add_argument("--tag", action="append", dest="tags", help="Tag; may be repeated")
    parser.add_argument("--pin", action="store_true", help="Prioritize this event in startup context")
    parser.add_argument("--event-time", type=_event_time, help="Unix seconds or timezone-aware ISO-8601")
    parser.add_argument("--idempotency-key", help="Stable event key to deduplicate retried/shared writes")


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="taskmem",
        description="Local source-preserving memory. Options --db/--namespace precede the command.",
    )
    add_store_options(parser)
    # Report the code being executed even when a source checkout shadows an
    # older distribution's metadata elsewhere on sys.path.
    from . import __version__
    parser.add_argument("--version", action="version", version=f"TaskMem {__version__}")
    commands = parser.add_subparsers(dest="command", required=True)

    note = commands.add_parser("note", help="Append a source event")
    _payload_options(note)
    _note_options(note)
    note.add_argument("--kind", default="note", help="Event kind accepted by the store (default: note)")
    note.add_argument("--key", help="Stable key; required when kind is fact")

    fact = commands.add_parser("fact", help="Write/revise a keyed fact while retaining prior versions")
    fact.add_argument("key", help="Stable fact key, e.g. project.database")
    _payload_options(fact)
    _note_options(fact)

    lookup = commands.add_parser("lookup", help="Read exact keyed values together at one source revision")
    lookup.add_argument("keys", nargs="*", help="Fact keys; an absent recorded key returns null")
    _evidence_options(lookup)

    verify = commands.add_parser("verify", help="Verify a conjunction of exact keyed claims at one revision")
    _payload_options(verify, "claims")
    _evidence_options(verify)
    verify.epilog = 'Claims JSON: [{"key":"project.database","equals":"SQLite"}, {"key":"deploy.ready","exists":true}]. Values compare exact text; unresolved is not false.'

    recall = commands.add_parser("recall", help="Retrieve evidence for a query")
    recall.add_argument("query")
    recall.add_argument("--limit", type=_positive_int, default=8)
    recall.add_argument("--budget-chars", type=_budget_chars, default=6000)
    recall.add_argument("--mode", choices=("hybrid", "lexical", "metric"), default="hybrid")
    recall.add_argument("--include-superseded", action="store_true", help="Include explicitly labeled fact history")
    recall.add_argument("--text-only", action="store_true", help="Print only the budgeted context, without JSON metadata")

    wake = commands.add_parser("wake", help="Get budgeted startup context")
    wake.add_argument("--budget-chars", type=_budget_chars, default=8000)
    wake.add_argument("--query", help="Optional query to focus startup context")
    wake.add_argument("--text-only", action="store_true", help="Print only the budgeted context")

    nap = commands.add_parser("nap", help="Offer pending summary tasks; does not generate or write summaries")
    nap.add_argument("--limit", type=_positive_int, default=1)

    merge = commands.add_parser("merge", help="Store an externally written summary for a ready dyadic interval")
    merge.add_argument("lo", type=_sequence_number)
    merge.add_argument("hi", type=_sequence_number)
    _payload_options(merge, "summary")
    merge.add_argument("--summary", dest="summary_option", help="Summary text; alternative to the positional summary")
    merge.add_argument("--expected-digest", help="Source digest from nap; prevents stale summary writes")

    zoom = commands.add_parser("zoom", help="Read a source event or expand a summarized interval")
    zoom.add_argument("lo", type=_sequence_number)
    zoom.add_argument("hi", nargs="?", type=_sequence_number)

    consolidate = commands.add_parser("consolidate", help="Build the local prototype index from a source snapshot")
    consolidate.add_argument("--k", "--clusters", dest="k", type=_positive_int, default=8)
    consolidate.add_argument("--seed", type=int, default=0)
    consolidate.add_argument("--epochs", type=_positive_int, default=3)

    commands.add_parser("stats", help="Inspect counts, index status, and limitations")
    commands.add_parser("export", help="Export this namespace's original events, including fact history, as JSON")
    commands.add_parser("init", help="Initialize the selected local database and namespace")
    commands.add_parser("codex-block", help="Print the optional AGENTS.md integration text; changes no files")
    commands.add_parser("mcp", help="Run the optional MCP stdio server (requires the [mcp] extra)")

    forget = commands.add_parser("forget-summary", help="Invalidate a cached summary and its ancestors; keep source events")
    forget.add_argument("lo", type=_sequence_number)
    forget.add_argument("hi", type=_sequence_number)
    return parser


def _read_payload(args: argparse.Namespace, name: str = "text") -> str:
    inline = getattr(args, name, None)
    option = getattr(args, f"{name}_option", None)
    file_name = getattr(args, "file", None)
    from_stdin = bool(getattr(args, "stdin", False))
    supplied = int(inline is not None) + int(option is not None) + int(file_name is not None) + int(from_stdin)
    if supplied > 1:
        alias = f", --{name}" if hasattr(args, f"{name}_option") else ""
        raise ValueError(f"supply {name} once: positional text{alias}, --file, or --stdin")
    if option is not None:
        inline = option
    if inline is not None:
        result = inline
    elif file_name is not None and file_name != "-":
        result = Path(file_name).expanduser().read_text(encoding="utf-8")
    elif from_stdin or file_name == "-" or not sys.stdin.isatty():
        result = sys.stdin.read()
    else:
        raise ValueError(f"{name} is required; use positional text, --file PATH, or --stdin")
    if not result.strip():
        raise ValueError(f"{name} must not be empty")
    return result


def codex_instructions() -> str:
    return resources.files("taskmem").joinpath("codex_instructions.md").read_text(encoding="utf-8")


def _run(args: argparse.Namespace) -> Any:
    # Lazy import keeps --help and codex-block usable independently of database startup.
    from .core import MemoryStore

    command = args.command
    payload = None
    if command in ("note", "fact"):
        payload = _read_payload(args)
    elif command == "merge":
        payload = _read_payload(args, "summary")
    elif command == "verify":
        payload = json.loads(_read_payload(args, "claims"))

    db = resolve_db(args.db)
    with MemoryStore(db, namespace=args.namespace) as store:
        if command in ("note", "fact"):
            return store.note(
                payload, kind="fact" if command == "fact" else args.kind,
                key=args.key, source=args.source, tags=args.tags, pin=args.pin,
                event_time=args.event_time, idempotency_key=args.idempotency_key,
            )
        if command == "lookup":
            return store.lookup(args.keys, max_reads=args.max_reads, revision=args.revision)
        if command == "verify":
            return store.verify(payload, max_reads=args.max_reads, revision=args.revision)
        if command == "recall":
            return store.recall(
                args.query, limit=args.limit, budget_chars=args.budget_chars,
                mode=args.mode, include_superseded=args.include_superseded,
            )
        if command == "wake":
            return store.wake(budget_chars=args.budget_chars, query=args.query)
        if command == "nap":
            return store.nap(limit=args.limit)
        if command == "merge":
            return store.merge(args.lo, args.hi, payload, expected_digest=args.expected_digest)
        if command == "zoom":
            return store.zoom(args.lo, args.hi)
        if command == "consolidate":
            return store.consolidate(k=args.k, seed=args.seed, epochs=args.epochs)
        if command == "stats":
            return store.stats()
        if command == "export":
            return store.export()
        if command == "init":
            return {"initialized": True, "db": db, "namespace": args.namespace, "stats": store.stats()}
        if command == "forget-summary":
            return store.forget_summary(args.lo, args.hi)
    raise ValueError(f"unknown command: {command}")


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    try:
        if args.command == "mcp":
            from .mcp_server import main as mcp_main

            return mcp_main(["--db", args.db, "--namespace", args.namespace])
        if args.command == "codex-block":
            sys.stdout.write(codex_instructions())
            return 0
        result = _run(args)
        if getattr(args, "text_only", False):
            sys.stdout.write(result["text"])
        else:
            print(json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False))
        return 0
    except BrokenPipeError:
        return 0
    except KeyboardInterrupt:
        return 130
    except (ValueError, OSError, sqlite3.Error) as exc:
        print(json.dumps({"error": str(exc), "type": type(exc).__name__}, ensure_ascii=False), file=sys.stderr)
        return 2 if isinstance(exc, ValueError) else 1


if __name__ == "__main__":
    raise SystemExit(main())
