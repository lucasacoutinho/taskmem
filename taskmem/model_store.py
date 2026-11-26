"""Durable stream state. The catalogue, version and retry receipt are accounted separately."""
import json
from copy import deepcopy

from . import register_arena
from .core import _digest, _integer, _json, _string


MAX_VERSION = 2**63 - 1


def _payload(value, bits):
    if type(value) is not int or value < 0 or value.bit_length() > bits:
        raise ValueError("model state is outside its configured payload width")
    return value.to_bytes((bits + 7) // 8, "big")


def _row(store, name):
    row = store.conn.execute("SELECT * FROM finite_models WHERE namespace=? AND name=?",
                             (store.namespace, name)).fetchone()
    if row is None:
        raise ValueError("Unknown finite model in this namespace")
    return row


def _inspect(row):
    return {"name": row["name"], "family": row["family"], "version": row["version"],
            "payload_bits": row["bits"], "payload_bytes": len(row["payload"]),
            "catalogue_bytes": len(row["config"].encode()),
            "encoding": "rational-vector-json" if row["family"] == "temporal" else "packed-bits",
            "accounting": "Payload excludes the fixed catalogue, SQLite metadata, version clock and retry digest."}


def _path(store):
    return register_arena.path_for(store.path, store.namespace)


def _eligible(store, row):
    return (store.use_register_arena and store.path != ":memory:" and register_arena.supported()
            and row["family"] in ("register", "machine") and row["bits"] <= 256)


def _allocate(store, row):
    """Caller holds BEGIN IMMEDIATE. Publish the durable record before its SQL pointer."""
    highest, = store.conn.execute("""SELECT MAX(slot_index) FROM finite_models
        WHERE namespace=? AND slot_index IS NOT NULL""", (store.namespace,)).fetchone()
    index = 0 if highest is None else highest + 1
    register_arena.initialize(_path(store), index, row["bits"], row["version"], row["payload"],
                              row["last_request"], allow_create=highest is None)
    store.conn.execute("UPDATE finite_models SET slot_index=? WHERE namespace=? AND name=?",
                       (index, store.namespace, row["name"]))


def _current(store, row):
    if row["slot_index"] is None:
        return row
    _, version, payload, _ = register_arena.read(_path(store), row["slot_index"], row["bits"])
    return {**row, "version": version, "payload": payload}


def list_models(store, limit, after):
    _integer(limit, "limit", 1, 128)
    if after != "":
        _string(after, "after", 160)
    rows = store.conn.execute("""SELECT name, family, bits, version, slot_index FROM finite_models
        WHERE namespace=? AND name>? ORDER BY name LIMIT ?""", (store.namespace, after, limit + 1)).fetchall()
    models = []
    for row in rows[:limit]:
        models.append({"name": row["name"], "family": row["family"], "payload_bits": row["bits"],
                       "version": _current(store, row)["version"]})
    return {"models": models, "next_after": models[-1]["name"] if len(rows) > limit else None}


def create(store, name, family, specification):
    from . import machines, registers, theory
    _string(name, "name", 160)
    if not isinstance(specification, dict):
        raise ValueError("specification must be a JSON object")
    digest = _digest([family, specification])
    with store._transaction(write=True):
        existing = store.conn.execute("SELECT * FROM finite_models WHERE namespace=? AND name=?",
                                      (store.namespace, name)).fetchone()
        if existing:
            if existing["spec_hash"] != digest:
                raise ValueError("model name already identifies a different configuration")
            return {**_inspect(_current(store, existing)), "created": False}
        if family == "register":
            config = dict(registers.run("start", specification)["state"])
            initial, bits = config.pop("payload"), config["width"]
            payload = _payload(initial, bits)
        elif family == "machine":
            config = machines.run("plan", specification)
            state = machines.operate(config, "start", {})
            bits = (len(config["old"]["transitions"]) - 1).bit_length() + config["bits"]
            initial = (state["old"] << config["bits"]) | state["aux"]
            payload = _payload(initial, bits)
        elif family == "temporal":
            config = theory.run("temporal", "realize", specification)
            if not config["finite_realization"]:
                raise ValueError("this kernel has no finite realization; supply a finite recurrence or exponential mixture")
            payload = _json([str(x) for x in config.pop("state")]).encode()
            bits = 8 * len(payload)
        else:
            raise ValueError("persistent families are register, machine and temporal")
        store.conn.execute("""INSERT INTO finite_models
            (namespace, name, family, spec_hash, config, bits, payload, version) VALUES(?,?,?,?,?,?,?,0)""",
            (store.namespace, name, family, digest, _json(config), bits, payload))
        row = _row(store, name)
        if _eligible(store, row):
            _allocate(store, row)
        return {**_inspect(row), "created": True}


def _config(store, row):
    key = (store.namespace, row["name"], row["spec_hash"])
    if key not in store._model_configs:
        store._model_configs[key] = json.loads(row["config"])
    return store._model_configs[key]


def _machine_state(config, value):
    width = config["bits"]
    return {"old": value >> width, "aux": value % (1 << width)}


def _apply(store, row, events, batch):
    from . import bounded_engine, machines, registers, temporal
    config = _config(store, row)
    bits = row["bits"]
    backend = "python"
    if row["family"] == "temporal":
        state = json.loads(row["payload"])
        for event in events:
            state = temporal.run("step", {**config, "state": state, "input": event})["state"]
        payload = _json(state).encode()
        bits = 8 * len(payload)
    else:
        value = int.from_bytes(row["payload"], "big")
        if row["family"] == "register":
            native = bounded_engine if not batch and store._register_executable.is_file() else None
            value, backend = registers.advance_stored(config, value, events, row["version"], native=native)
        else:
            state = _machine_state(config, value)
            for event in events:
                state = machines.operate(config, "step", {"state": state, "event": event})
            value = (state["old"] << config["bits"]) | state["aux"]
        payload = _payload(value, bits)
    return {**row, "payload": payload, "bits": bits, "version": row["version"] + len(events)}, backend


def _duplicate(version, receipt, expected, count, request):
    if version == expected + count and receipt == request:
        return True
    if version != expected:
        raise ValueError("stale model version")
    return False


def _advance(store, name, expected, events, *, batch):
    _string(name, "name", 160)
    _integer(expected, "expected_version", hi=MAX_VERSION - len(events))
    request = _digest(["batch", expected, events] if batch else [expected, events[0]])
    row = _row(store, name)
    if row["slot_index"] is None:
        with store._transaction(write=True):
            # Another writer may have promoted this model while we acquired the lock.
            row = _row(store, name)
            if row["slot_index"] is None:
                if _eligible(store, row):
                    _allocate(store, row)
                    row = _row(store, name)
                else:
                    return _advance_sql(store, row, expected, events, request, batch)
    index = row["slot_index"]
    with register_arena.locked(_path(store)) as fd:
        half, version, payload, receipt = register_arena.read_locked(fd, index, row["bits"])
        row = {**row, "version": version, "payload": payload}
        if _duplicate(version, receipt, expected, len(events), bytes.fromhex(request)[:12]):
            # Retry can follow an ambiguous fdatasync failure on the original write.
            register_arena.sync(fd)
            return {**_inspect(row), "duplicate": True}
        updated, backend = _apply(store, row, events, batch)
        register_arena.publish(fd, index, half, updated["bits"], updated["version"], updated["payload"], request)
    return {**_inspect(updated), "duplicate": False, "backend": backend}


def _advance_sql(store, row, expected, events, request, batch):
    if _duplicate(row["version"], row["last_request"], expected, len(events), request):
        return {**_inspect(row), "duplicate": True}
    updated, backend = _apply(store, row, events, batch)
    store.conn.execute("""UPDATE finite_models SET payload=?,bits=?,version=?,last_request=?
        WHERE namespace=? AND name=?""",
        (updated["payload"], updated["bits"], updated["version"], request, store.namespace, row["name"]))
    return {**_inspect(updated), "duplicate": False, "backend": backend}


def advance(store, name, expected_version, event):
    return _advance(store, name, expected_version, [event], batch=False)


def advance_batch(store, name, expected_version, events):
    from .machines import MAX_EVENTS
    if not isinstance(events, list) or not 1 <= len(events) <= MAX_EVENTS:
        raise ValueError(f"events must be a list of 1 to {MAX_EVENTS} events")
    return _advance(store, name, expected_version, events, batch=True)


def read(store, name, query=None):
    from . import machines, registers
    _string(name, "name", 160)
    with store._transaction():
        row = _current(store, _row(store, name))
        result = _inspect(row)
        if row["family"] == "temporal":
            if query is not None:
                raise ValueError("omit query to read the current temporal output")
            state = json.loads(row["payload"])
            return {**result, "answer": {"output": state[0] if state else "0", "dimension": len(state)}}
        if query is None:
            return result
        config = _config(store, row)
        value = int.from_bytes(row["payload"], "big")
        if row["family"] == "register":
            state = {**config, "payload": value}
            answer = registers.evaluate("query", {"state": state, "time": row["version"], "age": query})
        else:
            state = _machine_state(config, value)
            answer = machines.operate(config, "decode", {"state": state, "candidate": query})
            answer["output"] = deepcopy(answer["output"])
        return {**result, "answer": answer}
