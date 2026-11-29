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
            if [ "$#" -lt 2 ] || [ -z "$2" ]; then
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
        "~/"*) printf '%s/%s\n' "$HOME" "${1#\~/}" ;;
        /*) printf '%s\n' "$1" ;;
        *) printf '%s/%s\n' "$(pwd -P)" "$1" ;;
    esac
}

taskmem_source=$(CDPATH= cd -P "$(dirname "$0")/.." && pwd)
if [ ! -f "$taskmem_source/Cargo.toml" ] || [ ! -d "$taskmem_source/src" ]; then
    printf 'Run this installer from an intact TaskMem Rust source checkout.\n' >&2
    exit 1
fi

taskmem_prefix=$(expand_path "$taskmem_prefix")
taskmem_db=$(expand_path "$taskmem_db")

registration_request() {
    printf '%s\0' "$taskmem_source" "$taskmem_register" "$taskmem_db" "$taskmem_namespace"
}

taskmem_resume=0
if [ -e "$taskmem_prefix" ] || [ -L "$taskmem_prefix" ]; then
    if [ -n "$taskmem_register" ] && [ ! -L "$taskmem_prefix" ] &&
       [ -x "$taskmem_prefix/bin/taskmem" ] && [ -x "$taskmem_prefix/bin/taskmem-harness" ] &&
       [ -f "$taskmem_prefix/.registration-pending" ] &&
       registration_request | cmp -s - "$taskmem_prefix/.registration-pending"; then
        taskmem_resume=1
    else
        printf 'Installation destination already exists: %s\nChoose a new --prefix; nothing was overwritten.\n' "$taskmem_prefix" >&2
        exit 1
    fi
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

build_installation() (
    if ! command -v cargo >/dev/null 2>&1; then
        printf 'Cargo is required to build TaskMem from source.\n' >&2
        exit 1
    fi
    # Build before reserving the destination. Even a hard interruption during Cargo leaves
    # the requested prefix available for a retry.
    taskmem_parent=$(dirname "$taskmem_prefix")
    mkdir -p "$taskmem_parent"
    taskmem_reserved=0
    taskmem_staging_dir=
    cleanup() {
        if [ -n "$taskmem_staging_dir" ]; then rm -rf -- "$taskmem_staging_dir"; fi
        if [ "$taskmem_reserved" -eq 1 ]; then rmdir "$taskmem_prefix" 2>/dev/null || :; fi
    }
    trap cleanup EXIT
    trap 'exit 1' HUP INT TERM
    taskmem_staging_dir=$(mktemp -d "$taskmem_parent/.taskmem-install-XXXXXXXX")
    taskmem_stage=$taskmem_staging_dir/$(basename "$taskmem_prefix")

    # Only fetch online if the locked dependency graph is unavailable offline.
    set -- --locked --path "$taskmem_source" --root "$taskmem_stage"
    cd "$taskmem_source"
    if cargo metadata --manifest-path "$taskmem_source/Cargo.toml" --format-version 1 --locked --offline >/dev/null 2>&1; then
        set -- "$@" --offline
    fi
    if ! cargo install "$@"; then
        printf 'Cargo install failed. Retry with the same --prefix after resolving the build error.\n' >&2
        exit 1
    fi
    for taskmem_binary in taskmem taskmem-harness; do
        if [ ! -x "$taskmem_stage/bin/$taskmem_binary" ]; then
            printf 'Cargo did not install the expected executable: %s\n' "$taskmem_binary" >&2
            exit 1
        fi
    done
    printf 'TaskMem local installation\nSource: %s\n' "$taskmem_source" > "$taskmem_stage/INSTALLATION.txt"
    if [ -n "$taskmem_register" ]; then
        registration_request > "$taskmem_stage/.registration-pending"
    fi
    if ! mkdir "$taskmem_prefix"; then
        printf 'Could not reserve installation destination: %s\n' "$taskmem_prefix" >&2
        exit 1
    fi
    taskmem_reserved=1
    # Both directories are on the same filesystem. Rename the complete installation
    # over our empty reservation. A nonempty destination makes the rename fail.
    if ! mv "$taskmem_stage" "$taskmem_parent/"; then
        printf 'Could not publish TaskMem into %s. Check the destination and retry.\n' "$taskmem_prefix" >&2
        exit 1
    fi
    rmdir "$taskmem_staging_dir"
    trap - EXIT HUP INT TERM
)

if [ "$taskmem_resume" -eq 0 ]; then build_installation; fi

shell_word() {
    printf "'"
    printf '%s' "$1" | sed "s/'/'\\\\''/g"
    printf "'"
}
print_command() {
    printf '  '
    for taskmem_arg do
        shell_word "$taskmem_arg"
        printf ' '
    done
    printf '\n'
}

if [ -n "$taskmem_register" ]; then
    set -- codex mcp add "$taskmem_register" -- "$taskmem_prefix/bin/taskmem" --db "$taskmem_db" --namespace "$taskmem_namespace" mcp
    if ! "$@"; then
        printf 'Binaries are installed in %s. Check Codex registration with:\n' "$taskmem_prefix" >&2
        print_command codex mcp get "$taskmem_register" >&2
        printf 'If the server is absent, rerun this installer with the same options, or register directly with:\n' >&2
        print_command "$@" >&2
        exit 1
    fi
    printf '%s\n' "$taskmem_register" > "$taskmem_prefix/codex-server-name.txt"
    rm -- "$taskmem_prefix/.registration-pending"
fi

printf '\nInstalled TaskMem in %s\n' "$taskmem_prefix"
printf 'Initialize memory with:\n'
print_command "$taskmem_prefix/bin/taskmem" --db "$taskmem_db" --namespace "$taskmem_namespace" init
printf 'Install the portable agent skill with:\n'
print_command "$taskmem_prefix/bin/taskmem" skills install --target codex --scope user
if [ "$taskmem_with_mcp" -eq 1 ] && [ -z "$taskmem_register" ]; then
    printf 'Optional Codex registration (only if you choose to change its configuration):\n'
    print_command codex mcp add taskmem -- "$taskmem_prefix/bin/taskmem" --db "$taskmem_db" --namespace "$taskmem_namespace" mcp
fi
if [ -n "$taskmem_register" ]; then
    printf 'Registered Codex MCP server: %s\n' "$taskmem_register"
    printf 'To remove that registration:\n'
    print_command codex mcp remove "$taskmem_register"
fi
printf 'No PATH or shell startup file was changed. To uninstall the program:\n'
print_command rm -rf -- "$taskmem_prefix"
printf 'Database files outside that installation directory are retained.\n'
