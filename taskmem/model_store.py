"""Durable stream state. The catalogue, version and retry receipt are accounted separately."""
import json

from .core import _digest, _integer, _json, _string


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
            return {**_inspect(existing), "created": False}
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
        return {**_inspect(_row(store, name)), "created": True}


def _state(row):
    config = json.loads(row["config"])
    if row["family"] == "temporal":
        return config, json.loads(row["payload"])
    value = int.from_bytes(row["payload"], "big")
    if row["family"] == "register":
        return config, {**config, "payload": value}
    width = config["bits"]
    return config, {"old": value >> width, "aux": value % (1 << width)}


def advance(store, name, expected_version, event):
    from . import machines, registers, temporal
    _string(name, "name", 160)
    _integer(expected_version, "expected_version", hi=2**63 - 2)
    request = _digest([expected_version, event])
    with store._transaction(write=True):
        row = _row(store, name)
        if row["version"] == expected_version + 1 and row["last_request"] == request:
            return {**_inspect(row), "duplicate": True}
        if row["version"] != expected_version:
            raise ValueError("stale model version")
        config, state = _state(row)
        bits = row["bits"]
        if row["family"] == "register":
            next_state = registers.evaluate("step", {"state": state, "event": event, "time": expected_version + 1})
            payload = _payload(next_state["state"]["payload"], bits)
        elif row["family"] == "temporal":
            next_state = temporal.run("step", {**config, "state": state, "input": event})
            payload = _json(next_state["state"]).encode()
            bits = 8 * len(payload)
        else:
            next_state = machines.operate(config, "step", {"state": state, "event": event})
            value = (next_state["old"] << config["bits"]) | next_state["aux"]
            payload = _payload(value, bits)
        store.conn.execute("""UPDATE finite_models SET payload=?,bits=?,version=?,last_request=?
            WHERE namespace=? AND name=?""",
            (payload, bits, expected_version + 1, request, store.namespace, name))
        return {**_inspect(_row(store, name)), "duplicate": False, "backend": next_state.get("backend", "python")}


def read(store, name, query=None):
    from . import machines, registers
    _string(name, "name", 160)
    with store._transaction():
        row = _row(store, name)
        result = _inspect(row)
        if row["family"] == "temporal":
            if query is not None:
                raise ValueError("omit query to read the current temporal output")
            _, state = _state(row)
            return {**result, "answer": {"output": state[0] if state else "0", "dimension": len(state)}}
        if query is None:
            return result
        config, state = _state(row)
        if row["family"] == "register":
            answer = registers.evaluate("query", {"state": state, "time": row["version"], "age": query})
        else:
            answer = machines.operate(config, "decode", {"state": state, "candidate": query})
        return {**result, "answer": answer}
