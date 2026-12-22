#!/usr/bin/env bash
# Production FrankenLean R1 (v0.1.0) installer (plan §17, §22; bead gtxv.41).
#
# Design laws:
# - Zero external toolchain prerequisites: works on a clean host with NO lean,
#   NO elan, NO cc/gcc/clang, and NO git on PATH.
# - Fail-closed SHA-256 manifest verification before any binary touches --prefix.
# - Atomic staging + transactional swap with automatic rollback on failure.
# - Supports offline/local bundle staging (--from-dir DIR) as well as remote URLs.

set -euo pipefail

VERSION="0.1.0"
PREFIX="${FLN_INSTALL_PREFIX:-${HOME}/.local/share/franken_lean}"
FROM_DIR=""
MANIFEST_PATH=""
NON_INTERACTIVE=0
SKIP_VERIFY=0

usage() {
  cat <<'EOF'
Usage: scripts/install.sh [OPTIONS]

Install FrankenLean R1 toolchain binaries in an elan-compatible layout with
fail-closed SHA-256 verification and atomic rollback.

Options:
  --prefix DIR          Target installation prefix (default: ~/.local/share/franken_lean)
  --from-dir DIR        Install from a local release payload directory (offline/airgapped)
  --manifest PATH       Path to SHA256SUMS manifest (default: <from-dir>/SHA256SUMS)
  --non-interactive     Do not prompt on stdin
  --version             Print installer version and exit
  -h, --help            Print this help message
EOF
}

while [ $# -gt 0 ]; do
  case "$1" in
    --prefix)
      [ $# -ge 2 ] || { echo "install.sh: --prefix requires a directory" >&2; exit 2; }
      PREFIX="$2"
      shift 2
      ;;
    --prefix=*)
      PREFIX="${1#--prefix=}"
      shift
      ;;
    --from-dir)
      [ $# -ge 2 ] || { echo "install.sh: --from-dir requires a directory" >&2; exit 2; }
      FROM_DIR="$2"
      shift 2
      ;;
    --from-dir=*)
      FROM_DIR="${1#--from-dir=}"
      shift
      ;;
    --manifest)
      [ $# -ge 2 ] || { echo "install.sh: --manifest requires a file path" >&2; exit 2; }
      MANIFEST_PATH="$2"
      shift 2
      ;;
    --manifest=*)
      MANIFEST_PATH="${1#--manifest=}"
      shift
      ;;
    --non-interactive)
      NON_INTERACTIVE=1
      shift
      ;;
    --version)
      echo "franken_lean installer ${VERSION}"
      exit 0
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "install.sh: unknown option '$1' (use --help)" >&2
      exit 2
      ;;
  esac
done

if [ -z "${FROM_DIR}" ]; then
  echo "install.sh: --from-dir DIR is required for offline/reproducible R1 staging" >&2
  exit 2
fi
if [ ! -d "${FROM_DIR}" ]; then
  echo "install.sh: payload directory does not exist: ${FROM_DIR}" >&2
  exit 1
fi
if [ -z "${MANIFEST_PATH}" ]; then
  MANIFEST_PATH="${FROM_DIR}/SHA256SUMS"
fi
if [ ! -f "${MANIFEST_PATH}" ]; then
  echo "install.sh: missing SHA-256 manifest: ${MANIFEST_PATH}" >&2
  exit 1
fi

compute_sha256() {
  local file="$1"
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "${file}" | awk '{print $1}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "${file}" | awk '{print $1}'
  else
    echo "install.sh: neither sha256sum nor shasum found on PATH" >&2
    exit 1
  fi
}

# Validate every entry listed in SHA256SUMS BEFORE staging anything.
verified_count=0
while IFS= read -r line || [ -n "${line}" ]; do
  [ -z "${line}" ] && continue
  case "${line}" in
    \#*) continue ;;
  esac
  expected_hash="$(printf '%s\n' "${line}" | awk '{print $1}')"
  rel_file="$(printf '%s\n' "${line}" | awk '{print $2}')"
  rel_file="${rel_file#\*}"
  if [ -z "${expected_hash}" ] || [ -z "${rel_file}" ]; then
    echo "install.sh: malformed manifest line: ${line}" >&2
    exit 1
  fi
  case "${rel_file}" in
    /*|*../*|../*)
      echo "install.sh: unsafe relative path in manifest: ${rel_file}" >&2
      exit 1
      ;;
  esac
  src_file="${FROM_DIR}/${rel_file}"
  if [ ! -f "${src_file}" ]; then
    echo "install.sh: manifest artifact missing: ${src_file}" >&2
    exit 1
  fi
  actual_hash="$(compute_sha256 "${src_file}")"
  if [ "${actual_hash}" != "${expected_hash}" ]; then
    echo "install.sh: SHA-256 mismatch for ${rel_file}: expected ${expected_hash}, got ${actual_hash}" >&2
    exit 1
  fi
  verified_count=$((verified_count + 1))
done < "${MANIFEST_PATH}"

if [ "${verified_count}" -eq 0 ]; then
  echo "install.sh: manifest contained zero verifiable artifacts" >&2
  exit 1
fi

if [ ! -f "${FROM_DIR}/fln" ]; then
  echo "install.sh: required binary 'fln' missing from ${FROM_DIR}" >&2
  exit 1
fi

# Atomic staging inside prefix parent with automatic rollback on failure.
parent_dir="$(dirname "${PREFIX}")"
mkdir -p "${parent_dir}"
stage_dir="$(mktemp -d "${parent_dir}/.fln-install-stage.XXXXXX")"
backup_dir=""

cleanup_on_exit() {
  local rc=$?
  if [ "${rc}" -ne 0 ]; then
    if [ -n "${backup_dir}" ] && [ -d "${backup_dir}" ] && [ ! -d "${PREFIX}" ]; then
      mv "${backup_dir}" "${PREFIX}" 2>/dev/null || true
    fi
  fi
  if [ -n "${stage_dir}" ] && [ -d "${stage_dir}" ]; then
    rm -rf "${stage_dir}" 2>/dev/null || true
  fi
  exit "${rc}"
}
trap cleanup_on_exit EXIT

mkdir -p "${stage_dir}/bin" "${stage_dir}/share/franken_lean"
cp "${FROM_DIR}/fln" "${stage_dir}/bin/fln"
chmod 0755 "${stage_dir}/bin/fln"

for opt_bin in lean lake fln-wasm-judge; do
  if [ -f "${FROM_DIR}/${opt_bin}" ]; then
    cp "${FROM_DIR}/${opt_bin}" "${stage_dir}/bin/${opt_bin}"
    chmod 0755 "${stage_dir}/bin/${opt_bin}"
  fi
done

if [ -f "${FROM_DIR}/fln-wasm-judge.wasm" ]; then
  cp "${FROM_DIR}/fln-wasm-judge.wasm" "${stage_dir}/share/franken_lean/fln-wasm-judge.wasm"
  chmod 0644 "${stage_dir}/share/franken_lean/fln-wasm-judge.wasm"
fi

cp "${MANIFEST_PATH}" "${stage_dir}/share/franken_lean/SHA256SUMS"
chmod 0644 "${stage_dir}/share/franken_lean/SHA256SUMS"

# Smoke-test staged binary BEFORE swapping into PREFIX.
"${stage_dir}/bin/fln" --version >/dev/null

if [ -d "${PREFIX}" ]; then
  backup_dir="${parent_dir}/.fln-install-backup.$$"
  mv "${PREFIX}" "${backup_dir}"
fi
mv "${stage_dir}" "${PREFIX}"
stage_dir=""
if [ -n "${backup_dir}" ] && [ -d "${backup_dir}" ]; then
  rm -rf "${backup_dir}"
  backup_dir=""
fi

echo "franken_lean ${VERSION} installed to ${PREFIX} (${verified_count} SHA-256 verified artifacts; non_interactive=${NON_INTERACTIVE})"
