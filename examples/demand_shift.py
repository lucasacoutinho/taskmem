"""Score each recall before providing its verified target in a two-source demand model."""
import json
from taskmem.core import MemoryStore


def evaluate(targets):
    query = "rollback migration"
    policies = {"hybrid": {"mode": "hybrid"}, "lexical": {"mode": "lexical"},
                "metric": {"mode": "metric"}, "uniform": {"mode": "auto"},
                "half_decay": {"mode": "auto", "demand_decay": "1/2"},
                "previous_source": {"mode": "auto", "demand_context": "previous_source"}}
    misses = dict.fromkeys(policies, 0)
    with MemoryStore(":memory:") as store:
        store.note("rollback migration")
        store.note("rollback migration with several extra irrelevant terms and a long duplication", pin=True)
        for i, target in enumerate(targets):
            for name, options in policies.items():
                result = store.recall(query, limit=1, budget_chars=320, **options)
                hit = any(item["seq"] == target and not item["excerpt_truncated"] for item in result["matches"])
                misses[name] += int(not hit)
            store.learn_recall(query, target, str(i), limit=1, budget_chars=320)
    return {"queries": len(targets), "misses": misses}


if __name__ == "__main__":
    scenarios = {"constant_0": [0]*24, "constant_1": [1]*24,
                 "one_switch": [1]*12 + [0]*12, "alternating": [1, 0]*12}
    print(json.dumps({name: evaluate(targets) for name, targets in scenarios.items()}, indent=2))
