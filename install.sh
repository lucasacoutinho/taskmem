#!/bin/sh
# One-line installer for TaskMem (Linux x86_64 prebuilt archive with SHA-256 check,
# falling back to Cargo from source on macOS and other targets).
# Safe to run again to upgrade. Never modifies shell startup files.
set -eu

REPO="lucasacoutinho/taskmem"
VERSION="${TASKMEM_VERSION:-2.1.1}"
PREFIX="${TASKMEM_PREFIX:-${XDG_DATA_HOME:-$HOME/.local/share}/taskmem}"
BIN_LINK_DIR="${TASKMEM_BIN_DIR:-$HOME/.local/bin}"

os=$(uname -s)
arch=$(uname -m)

install_from_release() {
    target="$1"
    archive="taskmem-${VERSION}-${target}.tar.gz"
    base_url="https://github.com/${REPO}/releases/download/v${VERSION}"
    tmp=$(mktemp -d "${TMPDIR:-/tmp}/taskmem-install.XXXXXX")
    trap 'rm -rf -- "$tmp"' EXIT

    printf 'Downloading TaskMem v%s (%s)...\n' "$VERSION" "$target"
    curl -fsSL "${base_url}/${archive}" -o "${tmp}/${archive}"
    curl -fsSL "${base_url}/SHA256SUMS.txt" -o "${tmp}/SHA256SUMS.txt"

    expected=$(awk -v f="$archive" '$2 == f { print $1 }' "${tmp}/SHA256SUMS.txt")
    if [ -z "$expected" ]; then
        printf 'Could not find %s in SHA256SUMS.txt\n' "$archive" >&2
        return 1
    fi
    if command -v sha256sum >/dev/null 2>&1; then
        actual=$(sha256sum "${tmp}/${archive}" | awk '{ print $1 }')
    elif command -v shasum >/dev/null 2>&1; then
        actual=$(shasum -a 256 "${tmp}/${archive}" | awk '{ print $1 }')
    else
        printf 'Neither sha256sum nor shasum found; cannot verify archive checksum.\n' >&2
        return 1
    fi
    if [ "$actual" != "$expected" ]; then
        printf 'Checksum mismatch for %s\n  expected: %s\n  actual:   %s\n' "$archive" "$expected" "$actual" >&2
        exit 1
    fi

    tar -xzf "${tmp}/${archive}" -C "$tmp"
    extracted="${tmp}/taskmem-${VERSION}-${target}"
    mkdir -p "${PREFIX}/bin" "$BIN_LINK_DIR"
    for bin in taskmem taskmem-harness; do
        cp "${extracted}/${bin}" "${PREFIX}/bin/${bin}.new"
        chmod 755 "${PREFIX}/bin/${bin}.new"
        mv -f "${PREFIX}/bin/${bin}.new" "${PREFIX}/bin/${bin}"
        ln -sf "${PREFIX}/bin/${bin}" "${BIN_LINK_DIR}/${bin}"
    done
    rm -rf -- "$tmp"
    trap - EXIT
}

install_from_cargo() {
    if ! command -v cargo >/dev/null 2>&1; then
        printf 'No prebuilt archive for %s/%s and Cargo is not installed.\n' "$os" "$arch" >&2
        printf 'Install Rust (https://rustup.rs) and run:\n' >&2
        printf '  cargo install --locked --git https://github.com/%s --tag v%s\n' "$REPO" "$VERSION" >&2
        exit 1
    fi
    printf 'Building TaskMem v%s from source with Cargo...\n' "$VERSION"
    mkdir -p "$PREFIX" "$BIN_LINK_DIR"
    cargo install --locked --force taskmem --version "$VERSION" --root "$PREFIX" \
        || cargo install --locked --force --git "https://github.com/${REPO}" --tag "v${VERSION}" --root "$PREFIX"
    for bin in taskmem taskmem-harness; do
        ln -sf "${PREFIX}/bin/${bin}" "${BIN_LINK_DIR}/${bin}"
    done
}

if [ "$os" = "Linux" ] && [ "$arch" = "x86_64" ] && command -v curl >/dev/null 2>&1; then
    install_from_release "x86_64-unknown-linux-gnu" || install_from_cargo
elif [ "$os" = "Darwin" ] && [ "$arch" = "arm64" ] && command -v curl >/dev/null 2>&1; then
    install_from_release "aarch64-apple-darwin" || install_from_cargo
else
    install_from_cargo
fi

printf '\nInstalled %s\n' "$("${PREFIX}/bin/taskmem" --version)"
printf '  binaries: %s/bin/{taskmem,taskmem-harness}\n' "$PREFIX"
printf '  symlinks: %s/{taskmem,taskmem-harness}\n\n' "$BIN_LINK_DIR"

case ":${PATH}:" in
    *":${BIN_LINK_DIR}:"*) ;;
    *)
        printf 'Add %s to your PATH, for example:\n  export PATH="%s:$PATH"\n\n' "$BIN_LINK_DIR" "$BIN_LINK_DIR"
        ;;
esac

cat <<'NEXT'
Next steps:
  1. Register the MCP server in your agent host:
       taskmem mcp
     Or use the repository-aware harness (auto-scopes by Git checkout):
       taskmem-harness mcp
  2. Install the agent skill (Claude Code, Codex, or portable .agents):
       taskmem skills install --target claude --scope user
       taskmem skills install --target codex --scope user
  3. Print the optional AGENTS.md block:
       taskmem codex-block
NEXT
