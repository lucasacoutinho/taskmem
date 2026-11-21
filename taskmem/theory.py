"""Public finite-model operations and the complete pinned Lean proof project."""
from importlib import import_module
from pathlib import Path
import shutil

FORMAL = Path(__file__).with_name("formal")
MODULES = {"register": "registers", "machine": "machines", "temporal": "temporal",
           "risk": "risk", "evidence": "evidence_planning", "planning": "planning"}
OPERATIONS = {
    "register": ("plan", "start", "step", "query", "indexed", "resolution"),
    "machine": ("present", "quotient", "monoid", "effect", "compose", "cover_verify",
                "cover_synthesize", "window", "static_migration", "plan", "start", "step", "decode"),
    "temporal": ("realize", "step", "hankel", "inverse_approx", "affine", "chunk_error", "markov"),
    "risk": ("quantize", "select", "allocation", "moments", "drifting_aggregate"),
    "evidence": ("decision", "acquire", "refine", "robust_reader", "log_loss", "frontier",
                 "source_cover", "tolerance", "decision_bound"),
    "planning": ("joint_plans", "rate_allocation"),
}


def catalog():
    return {"edition": "0.8", "families": list(MODULES), "operations": OPERATIONS.copy(),
            "lean_modules": sorted(p.stem for p in (FORMAL / "CausalMemory").glob("*.lean")),
            "interface": Path(__file__).with_name("theory_api.md").read_text(encoding="utf-8")}


def export_project(destination):
    """Copy a stand-alone Lean project to a fresh directory without touching existing work."""
    destination = Path(destination).expanduser().resolve()
    if destination.is_relative_to(FORMAL.resolve()):
        raise ValueError("choose a destination outside the installed proof project")
    if destination.exists():
        raise ValueError("proof export requires a new directory")
    try:
        shutil.copytree(FORMAL, destination, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
    except FileExistsError:
        raise ValueError("proof export destination already exists") from None
    (destination / "scripts/check-wsl").chmod(0o755)
    return {"directory": str(destination), "lean_toolchain": (destination / "lean-toolchain").read_text().strip()}


def run(family, operation, arguments):
    if not isinstance(family, str) or family not in MODULES:
        raise ValueError(f"family must be one of {', '.join(MODULES)}")
    if not isinstance(operation, str) or not isinstance(arguments, dict):
        raise ValueError("supply an operation name and a JSON object of arguments")
    if operation not in OPERATIONS[family]:
        raise ValueError(f"unknown {family} operation {operation!r}")
    module = import_module("." + MODULES[family], __package__)
    try:
        return (module.evaluate if family == "register" else module.run)(operation, arguments)
    except KeyError as exc:
        raise ValueError(f"{family}.{operation} needs field {exc.args[0]!r}") from exc
