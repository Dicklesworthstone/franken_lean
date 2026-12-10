#!/usr/bin/env bash
# Provision the one currently linked FrankenSuite repository, for CI and for local builds.
# Cargo's relative path and SUITE.lock's commit are both authoritative.
#
# The checkout lives in a DEDICATED directory, ../franken_lean-suite/asupersync beside this
# repository, detached at the SUITE.lock commit. It is never the live developer checkout
# (../asupersync): other agents commit there continuously, and structure-guard requires the
# bound checkout's HEAD to equal the pin. A dedicated checkout that is clean and detached is
# advanced to the pinned commit; a checkout on a branch, or one with local changes, is
# refused rather than touched.
set -euo pipefail

repo_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)"
mapfile -t revisions < <(
  awk '$1 == "suite" && $2 == "asupersync" {
    for (i = 3; i <= NF; i++)
      if ($i ~ /^commit=/) print substr($i, 8)
  }' "$repo_root/SUITE.lock"
)
if [[ "${#revisions[@]}" -ne 1 ]] || [[ ! "${revisions[0]}" =~ ^[0-9a-f]{40}$ ]]; then
  echo "expected exactly one asupersync commit in SUITE.lock" >&2
  exit 2
fi
revision="${revisions[0]}"
suite_root="$(dirname -- "$repo_root")/franken_lean-suite"
dependency_root="$suite_root/asupersync"
upstream=https://github.com/Dicklesworthstone/asupersync.git

fetch_pinned() {
  git -c http.userAgent='franken_lean-agent (+https://github.com/Dicklesworthstone/franken_lean)' \
    -C "$dependency_root" fetch --quiet --depth=1 "$upstream" "$revision"
  git -C "$dependency_root" checkout --quiet --detach "$revision"
}

if [[ -e "$dependency_root" || -L "$dependency_root" ]]; then
  if [[ -L "$dependency_root" || ! -d "$dependency_root/.git" ]]; then
    echo "asupersync must be a real Git checkout: $dependency_root" >&2
    exit 2
  fi
  if [[ -n "$(git -C "$dependency_root" status --porcelain --untracked-files=normal)" ]]; then
    echo "asupersync checkout contains local changes: $dependency_root" >&2
    exit 2
  fi
  current="$(git -C "$dependency_root" rev-parse --verify 'HEAD^{commit}')"
  if [[ "$current" != "$revision" ]]; then
    if git -C "$dependency_root" symbolic-ref --quiet HEAD > /dev/null; then
      echo "asupersync checkout is on a branch, not a dedicated pin checkout: $dependency_root" >&2
      exit 2
    fi
    fetch_pinned
  fi
else
  mkdir -p "$suite_root"
  git init --quiet "$dependency_root"
  fetch_pinned
fi

actual="$(git -C "$dependency_root" rev-parse --verify 'HEAD^{commit}')"
if [[ "$actual" != "$revision" ]]; then
  echo "asupersync checkout mismatch: $actual != $revision" >&2
  exit 2
fi
if [[ -n "$(git -C "$dependency_root" status --porcelain --untracked-files=normal)" ]]; then
  echo "asupersync checkout contains local changes: $dependency_root" >&2
  exit 2
fi
test -f "$dependency_root/Cargo.toml"
printf 'asupersync: %s at %s\n' "$actual" "$dependency_root"
