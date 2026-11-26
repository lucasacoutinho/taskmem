"""Read completed messages from an lcode thread of this repository in its original order."""
from contextlib import closing, contextmanager
from hashlib import sha256
import json
import re
import sqlite3
import subprocess
import tempfile

from .core import _integer, _string


class ArchiveUnavailable(RuntimeError):
    pass


def status_question(query):
    words = re.sub(r"[^\w]+", " ", query.casefold()).strip()
    return bool(re.fullmatch(r"so+|so+ are we (?:done|finished)|are we (?:done|finished)|"
                             r"(?:any |quick |current |task |project )?(?:status|update)s?|"
                             r"how(?: s| is) (?:it|this|the task) going|where (?:are we|do we stand)|"
                             r"what(?: s| is) (?:the |our )?(?:status|latest|progress)", words))


def header(store, thread):
    return store.conn.execute("""SELECT workspace,coalesce(granularity,'messages') AS granularity
        FROM lcode_threads LEFT JOIN lcode_retrieval USING(namespace,thread)
        WHERE namespace=? AND thread=?""", (store.namespace, thread)).fetchone()


def attach(store, root, thread, granularity=None):
    # Resolve the workspace with lcode before granting read access in this namespace.
    if granularity is not None and granularity not in ("messages", "passages"):
        raise ValueError("Source search must use messages or passages")
    with exported(root, thread, head=0):
        with store._transaction(write=True):
            store.conn.execute("INSERT OR IGNORE INTO lcode_threads VALUES(?,?,?)", (store.namespace, thread, root))
            if granularity is not None:
                store.conn.execute("""INSERT INTO lcode_retrieval VALUES(?,?,?) ON CONFLICT(namespace,thread)
                    DO UPDATE SET granularity=excluded.granularity""", (store.namespace, thread, granularity))
            selected = header(store, thread)["granularity"]
    return {"thread_id": thread, "repository": root, "granularity": selected}


@contextmanager
def exported(root, thread, head=None, tail=None):
    from .harness import git_root
    _string(thread, "thread_id", 200)
    if thread.startswith("-"):
        raise ValueError("Invalid thread ID")
    args = ["lcode", "read", thread, "--messages"]
    if head is not None:
        args.extend(["--head", str(head)])
    if tail is not None:
        args.extend(["--tail", str(tail)])
    # Keep even large exports outside process memory. An incomplete command is never a snapshot.
    with tempfile.TemporaryFile(mode="w+", encoding="utf-8") as out:
        try:
            subprocess.run(args, cwd=root, stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.DEVNULL,
                           timeout=60, check=True)
        except (OSError, subprocess.SubprocessError) as exc:
            raise ArchiveUnavailable("lcode message history unavailable") from exc
        out.seek(0)
        meta = json.loads(out.readline())
        if (meta.get("format") != "lcode-messages-v1" or meta.get("thread") != thread
                or git_root(meta.get("workspace")) != root):
            raise ValueError("lcode thread workspace differs from the attached repository")
        yield (json.loads(line) for line in out)


def bindings(store):
    return [row[0] for row in store.conn.execute(
        "SELECT thread FROM lcode_threads WHERE namespace=? ORDER BY thread", (store.namespace,))]


def retrieve(store, query, limit, budget_chars, thread, *, exclude_notes=(), task_status=False, granularity=None):
    _string(query, "query", 16000)
    _integer(limit, "limit", 1, 128)
    _integer(budget_chars, "budget_chars")
    options = bindings(store)
    status = task_status or (granularity != "timeline" and status_question(query))
    implicit = thread is None

    def request_thread():
        message = "Select the active task's thread_id to read its original conversation."
        text = message[:budget_chars]
        return {"text": text, "chars": len(text), "budget_chars": budget_chars, "matches": [],
                "truncated": len(text) < len(message),
                "available_threads": options, "retrieval": {"method": "thread_required"}}

    if implicit:
        if len(options) != 1:
            return request_thread()
        thread = options[0]
    try:
        with opened(store, thread, exclude_notes=exclude_notes, granularity=granularity) as archive:
            before = archive.before_prompt(query)
            if implicit and status and before is None:
                return request_thread()
            mark = archive.latest_check(store, before) if status else None
            return archive.search(query, limit, budget_chars, status=status, check=mark, before=before)
    except ArchiveUnavailable:
        text = "Original lcode messages are unavailable for this task."[:budget_chars]
        return {"text": text, "chars": len(text), "budget_chars": budget_chars, "matches": [],
                "truncated": len(text) < len("Original lcode messages are unavailable for this task."),
                "retrieval": {"method": "source_unavailable", "thread_id": thread}}


def fingerprint(text):
    return sha256(text.encode()).hexdigest()


_PASSAGE_CHARS = 420
_WHOLE_SOURCE_CHARS = 650
_BOUNDARY = re.compile(r"\n\s*\n|(?<=[.!?])\s+|\n")
_FUNCTION_WORDS = frozenset(
    "a an the is was were are be been being did does do of for at in into from by on to it that "
    "which with as and or how what when where who whom whose why many much".split()
)


def passage_ranges(text):
    """Partition the unmodified source at sentence, line or word boundaries."""
    start = 0
    while start < len(text):
        end = min(start + _PASSAGE_CHARS, len(text))
        if end < len(text):
            boundaries = (m.end() for m in _BOUNDARY.finditer(text, start, end)
                          if m.end() > start + _PASSAGE_CHARS // 3)
            word_end = text.rfind(" ", start + _PASSAGE_CHARS // 2, end) + 1
            end = max(boundaries, default=word_end or end)
        yield start, end
        start = end


class Conversation:
    """Temporary disk-backed search over one original-message snapshot and current repository notes."""
    def __init__(self, conn, thread, messages, notes=(), *, granularity="messages", phrase_search=True):
        self.conn = conn
        self.thread = thread
        if granularity not in ("messages", "passages", "timeline"):
            raise ValueError("Unknown source search mode")
        self.granularity = granularity
        self.phrase_search = phrase_search
        conn.row_factory = sqlite3.Row
        conn.execute("""CREATE TABLE source (pos INTEGER PRIMARY KEY, item TEXT UNIQUE, ref TEXT,
            role TEXT, seq INTEGER, active INTEGER, text TEXT NOT NULL)""")
        conn.execute("CREATE INDEX source_ref ON source(ref)")
        conn.execute("CREATE VIRTUAL TABLE passage USING fts5(text, source_pos UNINDEXED, start UNINDEXED, end UNINDEXED)")
        self._indexed_to = 0
        for m in messages:
            if m["kind"] in ("user_message", "assistant_message") and m["text"].strip():
                self.add(m["id"], m["kind"], None, m["text"], m.get("active", False))
        for note in notes:
            self.add(None, note["kind"], note["seq"], note["text"])

    def add(self, item, role, seq, text, active=False):
        ref = "@" + fingerprint(item)[:20] if item is not None else None
        self.conn.execute("INSERT INTO source(item,ref,role,seq,active,text) VALUES(?,?,?,?,?,?)",
                          (item, ref, role, seq, active, text))

    def exact(self, item):
        rows = self.conn.execute("""SELECT item,ref,text,role FROM source
            WHERE item=? OR ref=? LIMIT 2""", (item, item)).fetchall()
        if len(rows) != 1:
            raise ValueError("Source is absent or ambiguous in this thread snapshot")
        return rows[0]

    def before_prompt(self, query):
        last = self.conn.execute("""SELECT pos,text,active FROM source
            WHERE item IS NOT NULL AND role='user_message' ORDER BY pos DESC LIMIT 1""").fetchone()
        if last and last["active"] and last["text"].strip().casefold() == query.strip().casefold():
            return last["pos"]
        return None

    def latest_check(self, store, before=None):
        marks = store.conn.execute("SELECT * FROM lcode_checks WHERE namespace=? AND thread=?",
                                   (store.namespace, self.thread))
        from . import scoped
        candidates, by_position = [], {}
        for mark in marks:
            row = self.conn.execute("SELECT pos,text FROM source WHERE item=?",
                                    (mark["item"],)).fetchone()
            if row and (before is None or row["pos"] < before):
                candidates.append({"position": row["pos"], "recorded": mark["digest"], "visible": fingerprint(row["text"])})
                by_position[row["pos"]] = mark
        return by_position.get(scoped.latest_check(candidates)) if candidates else None

    def record(self, store, item, progress, blocker, next_check):
        source = self.exact(item)
        item = source["item"]
        if source["role"] != "assistant_message":
            raise ValueError("A task check requires a completed assistant report")
        _string(progress, "progress", 2000)
        for excerpt in (progress, blocker, next_check):
            if excerpt is not None:
                _string(excerpt, "excerpt", 2000)
                if excerpt not in source["text"]:
                    raise ValueError("Each supplied excerpt must occur verbatim in the original report")
        values = (store.namespace, self.thread, item, fingerprint(source["text"]), progress, blocker, next_check)
        with store._transaction(write=True):
            store.conn.execute("INSERT OR IGNORE INTO lcode_checks VALUES(?,?,?,?,?,?,?)", values)
            row = store.conn.execute("SELECT * FROM lcode_checks WHERE namespace=? AND thread=? AND item=?",
                                     values[:3]).fetchone()
            if tuple(row) != values:
                raise ValueError("This source already carries a different check")
        return {"thread_id": self.thread, "item_id": item, "source_sha256": values[3]}

    def _first_passages(self, expr, limit, before):
        rows = self.conn.execute("""SELECT source_pos,start,end FROM passage JOIN source ON pos=source_pos
            WHERE passage MATCH ? AND (item IS NULL OR ? IS NULL OR pos < ?)
            ORDER BY rank,passage.rowid""", (expr, before, before))
        selected = {}
        for pos, start, end in rows:
            selected.setdefault(pos, (start, end))
            if len(selected) == limit:
                break
        return selected

    def _ranked_passages(self, query, limit, before):
        words = re.findall(r"\w+", query.casefold())
        tokens = list(dict.fromkeys(words))[:32]
        if not tokens:
            return
        for pos, text in self.conn.execute("SELECT pos,text FROM source WHERE pos>? ORDER BY pos", (self._indexed_to,)):
            ranges = passage_ranges(text) if self.granularity == "passages" else [(0, len(text))]
            self.conn.executemany("INSERT INTO passage VALUES(?,?,?,?)",
                                  ((text[a:b], pos, a, b) for a, b in ranges))
            self._indexed_to = pos
        expr = " OR ".join(f'"{term}"' for term in tokens)
        selected = self._first_passages(expr, limit, before)
        if self.phrase_search and self.granularity == "passages" and selected:
            phrases = dict.fromkeys(f'"{a} {b}"' for a, b in zip(words[:31], words[1:32])
                                    if a not in _FUNCTION_WORDS and b not in _FUNCTION_WORDS)
            if phrases:
                slots = ",".join("?" for _ in selected)
                long_source = self.conn.execute(f"SELECT 1 FROM source WHERE pos IN ({slots}) "
                                                "AND length(text)>? LIMIT 1", (*selected, _WHOLE_SOURCE_CHARS)).fetchone()
                if long_source:
                    expanded = self._first_passages(" OR ".join((expr, *phrases)), limit, before)
                    # Phrases nominate sources. Keep the term-selected offsets for sources both searches found.
                    if expanded.keys() != selected.keys():
                        selected = {pos: selected.get(pos, span) for pos, span in expanded.items()}
        for pos, (start, end) in selected.items():
            source = self.conn.execute("SELECT item,ref,role,seq,text FROM source WHERE pos=?", (pos,)).fetchone()
            yield {**source, "start": start, "end": end}

    def search(self, query, limit, budget_chars, *, status=False, check=None, before=None):
        _string(query, "query", 16000)
        _integer(limit, "limit", 1, 128)
        _integer(budget_chars, "budget_chars")
        if status and check is not None:
            body = "\n".join(f"{key}: {check[key]}" for key in ("progress", "blocker", "next_check")
                             if check[key] is not None)
            rows = [{"item": check["item"], "ref": "@" + fingerprint(check["item"])[:20],
                     "role": "assistant_message", "seq": None, "text": body}]
            method = "recorded_check"
        elif status:
            rows = self.conn.execute("""SELECT item,ref,role,seq,text FROM source
                WHERE item IS NOT NULL AND (? IS NULL OR pos < ?) ORDER BY pos DESC LIMIT ?""", (before, before, limit))
            method = "recent_messages"
        elif self.granularity == "timeline":
            rows = self.conn.execute("""SELECT item,ref,role,seq,text,instr(text, ?) - 1 AS anchor FROM source
                WHERE item IS NOT NULL AND active=0 AND (? IS NULL OR pos < ?) AND instr(text, ?) > 0
                ORDER BY pos LIMIT ?""", (query, before, before, query, limit))
            method = "chronological_literal"
        else:
            rows = self._ranked_passages(query, limit, before)
            method = "passage_bm25" if self.granularity == "passages" else "source_bm25"
        text = "Recorded evidence. Check the cited source before acting."[:budget_chars]
        excerpt_budget = (budget_chars - len(text)) // limit
        whole_source_limit = max(_WHOLE_SOURCE_CHARS, excerpt_budget)
        matches = []
        truncated = len(text) < len("Recorded evidence. Check the cited source before acting.")
        for row in rows:
            is_note = row["item"] is None
            label = f"note #{row['seq']}" if is_note else f"{row['role']} {row['ref']}"
            prefix = f"\n[{label}] "
            room = budget_chars - len(text) - len(prefix)
            if room <= 0:
                truncated = True
                break
            start, end = 0, len(row["text"])
            if method == "chronological_literal":
                if room < len(query):
                    truncated = True
                    break
                width = min(room, max(len(query), excerpt_budget - len(prefix)))
                start = max(0, min(row["anchor"] - (width - len(query)) // 2, end - width))
                end = start + width
            elif not status and end > min(whole_source_limit, room):
                start, end = row["start"], row["end"]
            excerpt = row["text"][start:min(end, start + room)]
            partial = len(excerpt) < len(row["text"])
            truncated |= partial
            text += prefix + excerpt
            ref = {"origin": "note", "seq": row["seq"]} if is_note else {
                "origin": "lcode", "thread_id": self.thread, "item_id": row["item"], "ref": row["ref"], "role": row["role"]}
            match = {**ref, "text": excerpt, "excerpt_truncated": partial}
            if not status:
                match.update(offset=start, end_offset=start + len(excerpt), source_chars=len(row["text"]))
            matches.append(match)
        return {"text": text, "chars": len(text), "budget_chars": budget_chars, "matches": matches,
                "truncated": truncated, "retrieval": {"method": method, "thread_id": self.thread,
                                                     "semantic_guarantee": False}}


@contextmanager
def opened(store, thread, *, exclude_notes=(), granularity=None):
    binding = header(store, thread)
    if not binding:
        raise ValueError("Thread is not attached to this repository")
    with exported(binding[0], thread) as messages, closing(sqlite3.connect("")) as conn:
        current_notes = store.conn.execute("""SELECT seq,kind,text FROM events e
            WHERE namespace=? AND kind!='redacted' AND (kind!='fact' OR EXISTS (
            SELECT 1 FROM facts f WHERE f.namespace=e.namespace AND f.event_id=e.id)) ORDER BY seq""",
                                           (store.namespace,))
        notes = (row for row in current_notes if row["seq"] not in exclude_notes)
        yield Conversation(conn, thread, messages, notes, granularity=granularity or binding["granularity"])


def task_source(store, thread, item, offset, budget_chars):
    _integer(offset, "offset", 0, 2**53)
    _integer(budget_chars, "budget_chars", 1)
    with opened(store, thread) as archive:
        row = archive.exact(item)
    body = row["text"]
    if offset > len(body):
        raise ValueError("Source offset is past the end")
    end = min(len(body), offset + budget_chars)
    return {"thread_id": thread, "item_id": row["item"], "ref": row["ref"], "role": row["role"], "text": body[offset:end],
            "source_sha256": fingerprint(body), "source_chars": len(body), "next_offset": end if end < len(body) else None}
