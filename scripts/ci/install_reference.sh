#!/usr/bin/env bash
# Install the Reference toolchain pinned in SUITE.lock on a CI runner, for tests that read its
# library or compare with its `lean`. The later steps of the job find it through ELAN_HOME,
# FLN_REFERENCE_LIB and FLN_REFERENCE_LEAN; FLN_REQUIRE_REFERENCE turns a skip into a failure.
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.."
: "${RUNNER_TEMP:?is set on a CI runner}" "${GITHUB_ENV:?is set on a CI runner}"

tool_root="$RUNNER_TEMP/reference-elan-bin"
archive="$RUNNER_TEMP/reference-elan.tar.gz"
mkdir -p "$tool_root"
curl --user-agent 'franken_lean-agent (+https://github.com/Dicklesworthstone/franken_lean)' \
  --fail --location --retry 3 --output "$archive" \
  https://github.com/leanprover/elan/releases/download/v4.2.1/elan-x86_64-unknown-linux-gnu.tar.gz
printf '%s  %s\n' \
  4e717523217af592fa2d7b9c479410a31816c065d66ccbf0c2149337cfec0f5c \
  "$archive" | sha256sum --check
tar -xzf "$archive" -C "$tool_root"
# elan's own place, where scripts/extract/census_materialize.sh looks for the Reference.
export ELAN_HOME="$HOME/.elan"
test ! -e "$ELAN_HOME"
"$tool_root/elan-init" -y --no-modify-path --default-toolchain none

mapfile -t rows < <(grep -E '^reference ' SUITE.lock)
test "${#rows[@]}" -eq 1
tag="$(sed -nE 's/.* tag=([^ ]+).*/\1/p' <<<"${rows[0]}")"
commit="$(sed -nE 's/.* commit=([0-9a-f]{40}).*/\1/p' <<<"${rows[0]}")"
[[ "$tag" =~ ^v[0-9]+\.[0-9]+\.[0-9]+([.-][A-Za-z0-9.-]+)?$ ]]
test -n "$commit"
"$ELAN_HOME/bin/elan" toolchain install "leanprover/lean4:$tag"
toolchain="$ELAN_HOME/toolchains/leanprover--lean4---$tag"
test "$("$toolchain/bin/lean" --githash)" = "$commit"
for suffix in olean olean.server olean.private; do
  test -s "$toolchain/lib/lean/Init/Prelude.$suffix"
done

{
  printf 'ELAN_HOME=%s\n' "$ELAN_HOME"
  printf 'FLN_REFERENCE_LIB=%s/lib/lean\n' "$toolchain"
  printf 'FLN_REFERENCE_LEAN=%s/bin/lean\n' "$toolchain"
  printf 'FLN_REQUIRE_REFERENCE=1\n'
} >> "$GITHUB_ENV"
