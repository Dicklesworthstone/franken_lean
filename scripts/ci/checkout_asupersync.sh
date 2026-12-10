#!/usr/bin/env bash
# Provision every linked FrankenSuite repository, for CI and for local builds.
# Cargo's relative paths and SUITE.lock's commits are both authoritative.
#
# The linked repositories are derived from SUITE.lock, never listed here: every `suite` row whose
# path is a DEDICATED checkout, .../franken_lean-suite/<repository>. Each lives beside this
# repository at ../franken_lean-suite/<repository>, detached at its SUITE.lock commit. It is never
# the live developer checkout (../<repository>): other agents commit there continuously, and
# structure-guard requires each bound checkout's HEAD to equal its pin. A dedicated checkout that
# is clean and detached is advanced to its pinned commit; a checkout on a branch, or one with local
# changes, is refused rather than touched.
#
# (The file keeps its historical name, from when asupersync was the only linked repository.)
set -euo pipefail

repo_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)"
suite_root="$(dirname -- "$repo_root")/franken_lean-suite"
user_agent='franken_lean-agent (+https://github.com/Dicklesworthstone/franken_lean)'

# "<repository> <commit>" for every dedicated-checkout suite row, in SUITE.lock order.
mapfile -t linked < <(
  awk '$1 == "suite" {
    commit = ""; path = ""
    for (i = 3; i <= NF; i++) {
      if ($i ~ /^commit=/) commit = substr($i, 8)
      if ($i ~ /^path=/) path = substr($i, 6)
    }
    suffix = "/franken_lean-suite/" $2
    if (length(path) > length(suffix) && substr(path, length(path) - length(suffix) + 1) == suffix)
      print $2, commit
  }' "$repo_root/SUITE.lock"
)
if [[ "${#linked[@]}" -eq 0 ]]; then
  echo "SUITE.lock names no dedicated franken_lean-suite checkout" >&2
  exit 2
fi

# Every row is validated before any checkout is touched.
declare -A seen=()
for row in "${linked[@]}"; do
  read -r name revision <<< "$row"
  if [[ ! "$name" =~ ^[A-Za-z0-9_.-]+$ ]]; then
    echo "unexpected suite repository name in SUITE.lock: $name" >&2
    exit 2
  fi
  if [[ -n "${seen[$name]:-}" || ! "${revision:-}" =~ ^[0-9a-f]{40}$ ]]; then
    echo "expected exactly one $name commit in SUITE.lock" >&2
    exit 2
  fi
  seen[$name]=1
done

provision() {
  local name="$1" revision="$2"
  local dependency_root="$suite_root/$name"
  local upstream="https://github.com/Dicklesworthstone/$name.git"

  fetch_pinned() {
    git -c http.userAgent="$user_agent" \
      -C "$dependency_root" fetch --quiet --depth=1 "$upstream" "$revision"
    git -C "$dependency_root" checkout --quiet --detach "$revision"
  }

  if [[ -e "$dependency_root" || -L "$dependency_root" ]]; then
    if [[ -L "$dependency_root" || ! -d "$dependency_root/.git" ]]; then
      echo "$name must be a real Git checkout: $dependency_root" >&2
      exit 2
    fi
    if [[ -n "$(git -C "$dependency_root" status --porcelain --untracked-files=normal)" ]]; then
      echo "$name checkout contains local changes: $dependency_root" >&2
      exit 2
    fi
    # Empty when HEAD is unborn: a `git init` whose first fetch failed. It holds nothing to
    # lose, so it is fetched into rather than refused as a branch checkout.
    local current
    current="$(git -C "$dependency_root" rev-parse --verify --quiet 'HEAD^{commit}' || true)"
    if [[ "$current" != "$revision" ]]; then
      if [[ -n "$current" ]] && git -C "$dependency_root" symbolic-ref --quiet HEAD > /dev/null; then
        echo "$name checkout is on a branch, not a dedicated pin checkout: $dependency_root" >&2
        exit 2
      fi
      fetch_pinned
    fi
  else
    mkdir -p "$suite_root"
    git init --quiet "$dependency_root"
    fetch_pinned
  fi

  local actual
  actual="$(git -C "$dependency_root" rev-parse --verify 'HEAD^{commit}')"
  if [[ "$actual" != "$revision" ]]; then
    echo "$name checkout mismatch: $actual != $revision" >&2
    exit 2
  fi
  if [[ -n "$(git -C "$dependency_root" status --porcelain --untracked-files=normal)" ]]; then
    echo "$name checkout contains local changes: $dependency_root" >&2
    exit 2
  fi
  if [[ ! -f "$dependency_root/Cargo.toml" ]]; then
    echo "$name checkout at $revision has no Cargo.toml: $dependency_root" >&2
    exit 2
  fi
  printf '%s: %s at %s\n' "$name" "$actual" "$dependency_root"
}

for row in "${linked[@]}"; do
  read -r name revision <<< "$row"
  provision "$name" "${revision:-}"
done
