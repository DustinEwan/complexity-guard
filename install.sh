#!/bin/sh
# ComplexityGuard (cx) installer for Linux and macOS.
# Downloads the prebuilt release archive from GitHub Releases, verifies its
# SHA-256 checksum against SHA256SUMS.txt, and installs `cx` atomically.
#
# Environment overrides:
#   CX_VERSION      Tag to install (e.g. v1.0.0 or v1.0.0-rc.1). Default: latest
#   CX_INSTALL_DIR  Target directory. Default: $HOME/.local/bin

set -eu

REPO="DustinEwan/complexity-guard"
INSTALL_DIR="${CX_INSTALL_DIR:-$HOME/.local/bin}"
VERSION="${CX_VERSION:-latest}"

fail() {
  printf 'error: %s\n' "$1" >&2
  exit 1
}

need_cmd() {
  command -v "$1" >/dev/null 2>&1 || fail "required command '$1' not found"
}

need_cmd curl
need_cmd tar
need_cmd mktemp
need_cmd uname

OS_RAW="$(uname -s)"
ARCH_RAW="$(uname -m)"

case "$OS_RAW" in
  Linux)  OS="linux" ;;
  Darwin) OS="darwin" ;;
  *)      fail "unsupported OS '$OS_RAW' (supported: Linux, macOS; use install.ps1 on Windows)" ;;
esac

case "$ARCH_RAW" in
  x86_64|amd64)  ARCH="x86_64" ;;
  aarch64|arm64) ARCH="aarch64" ;;
  *)             fail "unsupported architecture '$ARCH_RAW' (supported: x86_64, aarch64/arm64)" ;;
esac

ARCHIVE="cx-${OS}-${ARCH}.tar.gz"

if [ "$VERSION" = "latest" ]; then
  BASE_URL="https://github.com/${REPO}/releases/latest/download"
else
  case "$VERSION" in
    v*) TAG="$VERSION" ;;
    *)  TAG="v${VERSION}" ;;
  esac
  BASE_URL="https://github.com/${REPO}/releases/download/${TAG}"
fi

TMPDIR_WORK="$(mktemp -d)"
cleanup() {
  rm -rf "$TMPDIR_WORK"
}
trap cleanup EXIT INT TERM

printf 'Downloading %s (%s)...\n' "$ARCHIVE" "$VERSION"
curl -fsSL "${BASE_URL}/${ARCHIVE}" -o "${TMPDIR_WORK}/${ARCHIVE}" \
  || fail "failed to download ${BASE_URL}/${ARCHIVE}"
curl -fsSL "${BASE_URL}/SHA256SUMS.txt" -o "${TMPDIR_WORK}/SHA256SUMS.txt" \
  || fail "failed to download ${BASE_URL}/SHA256SUMS.txt"

EXPECTED_LINE="$(grep "[[:space:]]\*\{0,1\}${ARCHIVE}\$" "${TMPDIR_WORK}/SHA256SUMS.txt" || true)"
[ -n "$EXPECTED_LINE" ] || fail "checksum entry for ${ARCHIVE} not found in SHA256SUMS.txt"

printf 'Verifying SHA-256 checksum...\n'
if command -v sha256sum >/dev/null 2>&1; then
  (cd "$TMPDIR_WORK" && printf '%s\n' "$EXPECTED_LINE" | sha256sum -c - >/dev/null) \
    || fail "SHA-256 checksum verification failed for ${ARCHIVE}"
elif command -v shasum >/dev/null 2>&1; then
  (cd "$TMPDIR_WORK" && printf '%s\n' "$EXPECTED_LINE" | shasum -a 256 -c - >/dev/null) \
    || fail "SHA-256 checksum verification failed for ${ARCHIVE}"
else
  fail "neither 'sha256sum' nor 'shasum' is available to verify download integrity"
fi

tar -xzf "${TMPDIR_WORK}/${ARCHIVE}" -C "$TMPDIR_WORK"
[ -f "${TMPDIR_WORK}/cx" ] || fail "archive did not contain expected 'cx' binary"

mkdir -p "$INSTALL_DIR"
STAGED="${INSTALL_DIR}/.cx.install.$$"
cp "${TMPDIR_WORK}/cx" "$STAGED"
chmod 0755 "$STAGED"
mv -f "$STAGED" "${INSTALL_DIR}/cx"

printf 'Installed %s -> %s\n' "$("${INSTALL_DIR}/cx" --version)" "${INSTALL_DIR}/cx"

case ":${PATH}:" in
  *":${INSTALL_DIR}:"*) ;;
  *)
    printf '\nNote: %s is not currently on your PATH. Add it to your shell profile:\n' "$INSTALL_DIR"
    printf '  export PATH="%s:$PATH"\n' "$INSTALL_DIR"
    ;;
esac
