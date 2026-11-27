#!/bin/sh
# Local, reversible installation of the Rust TaskMem binaries.
# No shell startup or host configuration changes unless --register-codex is supplied.
set -eu

taskmem_usage() {
    cat <<'USAGE'
Usage: scripts/install.sh [OPTIONS]

  --prefix PATH           New installation directory (default: XDG_DATA_HOME/taskmem,
                          or ~/.local/share/taskmem)
  --db PATH               Database used in printed/registered commands
                          (default: TASKMEM_DB or ~/.taskmem/memory.sqlite3)
  --namespace NAME        Namespace (default: TASKMEM_NAMESPACE or default)
  --mcp                   Print Codex MCP registration instructions
  --register-codex NAME   Explicitly register this stdio server with Codex;
                          implies --mcp and refuses an existing server name
  -h, --help              Show this help

Builds and installs the `taskmem` and `taskmem-harness` binaries from this checkout
using Cargo. Existing installation destinations are never overwritten.
USAGE
}

taskmem_prefix="${XDG_DATA_HOME:-$HOME/.local/share}/taskmem"
taskmem_with_mcp=0
taskmem_register=
taskmem_db="${TASKMEM_DB:-$HOME/.taskmem/memory.sqlite3}"
taskmem_namespace="${TASKMEM_NAMESPACE:-default}"

while [ "$#" -gt 0 ]; do
    case "$1" in
        --prefix|--db|--namespace|--register-codex)
            if [ "$#" -lt 2 ]; then
                printf 'Missing value for %s\n' "$1" >&2
                exit 2
            fi
            case "$1" in
                --prefix) taskmem_prefix=$2 ;;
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

expand_path() {
    case "$1" in
        "~") printf '%s\n' "$HOME" ;;
        "~/"*) printf '%s/%s\n' "$HOME" "${1#~/}" ;;
        /*) printf '%s\n' "$1" ;;
        *) printf '%s/%s\n' "$(pwd -P)" "$1" ;;
    esac
}

if ! command -v cargo >/dev/null 2>&1; then
    printf 'Cargo is required to build TaskMem from source.\n' >&2
    exit 1
fi

taskmem_source=$(CDPATH= cd -P "$(dirname "$0")/.." && pwd)
if [ ! -f "$taskmem_source/Cargo.toml" ] || [ ! -d "$taskmem_source/src" ]; then
    printf 'Run this installer from an intact TaskMem Rust source checkout.\n' >&2
    exit 1
fi

taskmem_prefix=$(expand_path "$taskmem_prefix")
taskmem_db=$(expand_path "$taskmem_db")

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
if ! cargo install --locked --offline --path "$taskmem_source" --root "$taskmem_prefix" >/dev/null 2>&1; then
    cargo install --locked --path "$taskmem_source" --root "$taskmem_prefix"
fi
printf 'TaskMem local installation\nSource: %s\n' "$taskmem_source" > "$taskmem_prefix/INSTALLATION.txt"

if [ -n "$taskmem_register" ]; then
    codex mcp add "$taskmem_register" -- "$taskmem_prefix/bin/taskmem" --db "$taskmem_db" --namespace "$taskmem_namespace" mcp
    printf '%s\n' "$taskmem_register" > "$taskmem_prefix/codex-server-name.txt"
fi

printf '\nInstalled TaskMem in %s\n' "$taskmem_prefix"
printf 'Initialize memory with:\n'
printf '  "%s/bin/taskmem" --db "%s" --namespace "%s" init\n' "$taskmem_prefix" "$taskmem_db" "$taskmem_namespace"
printf 'Install the portable agent skill with:\n'
printf '  "%s/bin/taskmem" skills install --target codex --scope user\n' "$taskmem_prefix"
if [ "$taskmem_with_mcp" -eq 1 ] && [ -z "$taskmem_register" ]; then
    printf 'Optional Codex registration (only if you choose to change its configuration):\n'
    printf '  codex mcp add taskmem -- "%s/bin/taskmem" --db "%s" --namespace "%s" mcp\n' "$taskmem_prefix" "$taskmem_db" "$taskmem_namespace"
fi
if [ -n "$taskmem_register" ]; then
    printf 'Registered Codex MCP server: %s\n' "$taskmem_register"
    printf 'To remove that registration:\n'
    printf '  codex mcp remove "%s"\n' "$taskmem_register"
fi
printf 'No PATH or shell startup file was changed. To uninstall the program:\n'
printf '  rm -rf -- "%s"\n' "$taskmem_prefix"
printf 'Database files outside that installation directory are retained.\n'
