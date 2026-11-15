#!/bin/sh
# Local, reversible installation. No shell startup or Codex configuration changes
# unless --register-codex is explicitly supplied.
set -eu

taskmem_usage() {
    cat <<'USAGE'
Usage: scripts/install.sh [OPTIONS]

  --prefix PATH           New installation directory (default: XDG_DATA_HOME/taskmem,
                          or ~/.local/share/taskmem)
  --python COMMAND        Python 3.10+ executable (default: python3)
  --mcp                   Install the optional official MCP SDK extra
  --db PATH               Database used in printed/registered commands
                          (default: TASKMEM_DB or ~/.taskmem/memory.sqlite3)
  --namespace NAME        Namespace (default: TASKMEM_NAMESPACE or default)
  --register-codex NAME   Explicitly register this stdio server with Codex;
                          implies --mcp and refuses an existing server name
  -h, --help              Show this help

Requires Python with venv and pip. Package installation may download Python build
tools; --mcp also installs SDK dependencies. No root, sudo, curl, model, or API key
is used. Existing installation destinations are never overwritten.
USAGE
}

taskmem_prefix="${XDG_DATA_HOME:-$HOME/.local/share}/taskmem"
taskmem_python=python3
taskmem_with_mcp=0
taskmem_register=
taskmem_db="${TASKMEM_DB:-$HOME/.taskmem/memory.sqlite3}"
taskmem_namespace="${TASKMEM_NAMESPACE:-default}"

while [ "$#" -gt 0 ]; do
    case "$1" in
        --prefix|--python|--db|--namespace|--register-codex)
            if [ "$#" -lt 2 ]; then
                printf 'Missing value for %s\n' "$1" >&2
                exit 2
            fi
            case "$1" in
                --prefix) taskmem_prefix=$2 ;;
                --python) taskmem_python=$2 ;;
                --db) taskmem_db=$2 ;;
                --namespace) taskmem_namespace=$2 ;;
                --register-codex) taskmem_register=$2; taskmem_with_mcp=1 ;;
            esac
            shift 2
            ;;
        --mcp) taskmem_with_mcp=1; shift ;;
        -h|--help) taskmem_usage; exit 0 ;;
        *) printf 'Unknown option: %s\n' "$1" >&2; taskmem_usage >&2; exit 2 ;;
    esac
done

if ! command -v "$taskmem_python" >/dev/null 2>&1; then
    printf 'Python executable not found: %s\n' "$taskmem_python" >&2
    exit 1
fi
"$taskmem_python" -c 'import sys; sys.exit("Python 3.10 or newer is required") if sys.version_info < (3, 10) else None'
taskmem_source=$(CDPATH= cd -P "$(dirname "$0")/.." && pwd)
if [ ! -f "$taskmem_source/pyproject.toml" ] || [ ! -d "$taskmem_source/taskmem" ]; then
    printf 'Run this installer from an intact TaskMem source distribution.\n' >&2
    exit 1
fi
taskmem_prefix=$("$taskmem_python" -c 'import pathlib,sys; print(pathlib.Path(sys.argv[1]).expanduser().resolve())' "$taskmem_prefix")
taskmem_db=$("$taskmem_python" -c 'import pathlib,sys; print(pathlib.Path(sys.argv[1]).expanduser().resolve())' "$taskmem_db")
if [ -e "$taskmem_prefix" ] || [ -L "$taskmem_prefix" ]; then
    printf 'Installation destination already exists: %s\nChoose a new --prefix; nothing was overwritten.\n' "$taskmem_prefix" >&2
    exit 1
fi
if [ -n "$taskmem_register" ]; then
    if ! command -v codex >/dev/null 2>&1; then
        printf 'Codex is required for --register-codex. Install locally without this option first.\n' >&2
        exit 1
    fi
    if codex mcp get "$taskmem_register" >/dev/null 2>&1; then
        printf 'Codex already has a server named %s. Choose another name or intentionally remove that entry first.\n' "$taskmem_register" >&2
        exit 1
    fi
fi

mkdir -p "$taskmem_prefix"
printf 'TaskMem local installation\nSource: %s\n' "$taskmem_source" > "$taskmem_prefix/INSTALLATION.txt"
"$taskmem_python" -m venv --prompt taskmem "$taskmem_prefix/venv"
if [ "$taskmem_with_mcp" -eq 1 ]; then
    "$taskmem_prefix/venv/bin/python" -m pip install "${taskmem_source}[mcp]"
else
    "$taskmem_prefix/venv/bin/python" -m pip install "$taskmem_source"
fi

if [ -n "$taskmem_register" ]; then
    codex mcp add "$taskmem_register" -- "$taskmem_prefix/venv/bin/python" -m taskmem.mcp_server --db "$taskmem_db" --namespace "$taskmem_namespace"
    printf '%s\n' "$taskmem_register" > "$taskmem_prefix/codex-server-name.txt"
fi

"$taskmem_prefix/venv/bin/python" - "$taskmem_prefix" "$taskmem_db" "$taskmem_namespace" "$taskmem_with_mcp" "$taskmem_register" <<'PY'
import shlex
import sys

prefix, db, namespace, with_mcp, registered = sys.argv[1:]
print("\nInstalled TaskMem in " + prefix)
print("Initialize memory with:")
print(shlex.join([prefix + "/venv/bin/taskmem", "--db", db, "--namespace", namespace, "init"]))
if with_mcp == "1" and not registered:
    print("Optional Codex registration (only if you choose to change its configuration):")
    print(shlex.join(["codex", "mcp", "add", "taskmem", "--", prefix + "/venv/bin/python", "-m", "taskmem.mcp_server", "--db", db, "--namespace", namespace]))
if registered:
    print("Registered Codex MCP server: " + registered)
    print("To remove that registration:")
    print(shlex.join(["codex", "mcp", "remove", registered]))
print("No PATH or shell startup file was changed. To uninstall the program:")
print(shlex.join(["rm", "-rf", "--", prefix]))
print("Database files outside that installation directory are retained.")
PY
