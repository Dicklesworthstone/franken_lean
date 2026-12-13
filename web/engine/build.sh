#!/usr/bin/env bash
# Build everything the site's in-browser demos run, into web/engine/dist/:
#
#   fln-engine.wasm.gz      this directory's engine: Vellum, the source door and Crucible
#                           (wasm32-wasip1-threads)
#   fln-wasm-judge.wasm.gz  the product's own Judge binary, crates/fln-wasm, unmodified
#                           (wasm32-wasip1)
#   init-core.flnpack.gz    Lean's Init.Core and its five imports from the pinned Reference
#                           toolchain, sealed by `fln seal-capsule`
#   init-core.index.json    every declaration in that capsule, as the shipped Judge lists it
#   init-core.toolchain.json the Reference release and library the capsule's modules came from; the
#                           site build refuses a capsule from another release than SUITE.lock's pin
#   engine.compiled.json    every repository file compiled into either binary, with its sha256; the
#                           site build refuses binaries built from other bytes than its commit holds
#
# The site build copies them from here. Set FLN_SITE_CARGO to a cargo that builds locally,
# FLN_SITE_FLN to a native `fln` binary (default: release/fln under CARGO_TARGET_DIR, else
# under the repository's target/), and CARGO_TARGET_DIR as usual: the binaries build in a
# subdirectory of it that belongs to this checkout.
#
# Every output is written to dist/.next/ first and moved into dist/ only once all of them
# built, so a failure part-way leaves the previous set intact rather than a mix of two.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd "$here/../.." && pwd)"
# rustup picks the toolchain from the working directory's rust-toolchain.toml, not from
# --manifest-path, so run from the repository to get the pinned channel.
cd "$repo"
out="$here/dist"
next="$out/.next"
mkdir -p "$next"

# The site build refuses an engine built from other sources than the engine directory now holds.
# This records them (the engine's own files; engine.compiled.json, below, covers the repository crates),
# once before the build and once after, so an edit made while cargo ran is refused too.
sources() {
  local sep="" f
  printf '{\n'
  while IFS= read -r f; do
    printf '%s  "%s": "%s"' "$sep" "$f" "$(sha256sum <"$here/$f" | cut -d' ' -f1)"
    sep=$',\n'
  done < <(cd "$here" && { printf '%s\n' Cargo.toml Cargo.lock build.rs; find src -type f; } | LC_ALL=C sort)
  printf '\n}\n'
}
sources >"$next/engine.sources.json"

cargo_bin="${FLN_SITE_CARGO:-cargo}"
# Cargo judges freshness by mtime, and it gives a crate inside its workspace (the Judge's crates) the same
# build identity in every checkout, so a target directory two checkouts share hands one checkout's Judge to
# another whose files differ but are older, as a `git archive` extract's are; engine.compiled.json, below,
# would then record bytes the binary was not built from. (The engine is its own workspace, and cargo keys
# crates outside a workspace's root by absolute path, so its crates are per checkout already.) So each
# checkout builds in its own subdirectory, and cargo's build directory, where the fingerprints live, goes
# there too.
target_dir="${CARGO_TARGET_DIR:-$here/target}/fln-site-$(printf '%s' "$repo" | sha256sum | cut -c1-16)"
build() {
  CARGO_TARGET_DIR="$target_dir" CARGO_BUILD_BUILD_DIR="$target_dir" "$cargo_bin" build --offline --locked --release "$@"
}
build --manifest-path "$here/Cargo.toml" --target wasm32-wasip1-threads
if ! sources | cmp -s - "$next/engine.sources.json"; then
  echo "build.sh: the engine's sources changed while it was being built; build again" >&2
  exit 1
fi
build --manifest-path "$repo/Cargo.toml" -p fln-wasm --bin fln-wasm-judge --target wasm32-wasip1
gzip -9 -n -c "$target_dir/wasm32-wasip1-threads/release/fln-site-engine.wasm" >"$next/fln-engine.wasm.gz"
cp "$target_dir/wasm32-wasip1/release/fln-wasm-judge.wasm" "$next/fln-wasm-judge.wasm"
gzip -9 -n -c "$next/fln-wasm-judge.wasm" >"$next/fln-wasm-judge.wasm.gz"

# The page names the commit it was built from, and the site build refuses binaries compiled from other
# repository bytes than that commit holds. Cargo's dep-info lists every file compiled into each binary,
# its dependencies' included; this records the ones inside the repository with their digests. Each path
# is normalised lexically first, so one that leaves the repository through `..` counts as outside it,
# like the toolchain's own sources; files under the target directory are build outputs, not sources.
dep_infos=("$target_dir/wasm32-wasip1-threads/release/fln-site-engine.d" "$target_dir/wasm32-wasip1/release/fln-wasm-judge.d")
for d in "${dep_infos[@]}"; do
  [ -s "$d" ] || { echo "build.sh: no dep-info at $d" >&2; exit 1; }
done
target_rel="$(realpath -s -m --relative-to="$repo" "$target_dir")"
mapfile -t compiled_files < <(
  for d in "${dep_infos[@]}"; do head -n 1 "$d" | sed 's/^[^:]*: //' | tr ' ' '\n'; done |
    grep -v '^$' | xargs -r -d '\n' realpath -s -m --relative-to="$repo" |
    awk -v t="$target_rel/" 'index($0, "../") != 1 && index($0, t) != 1' | LC_ALL=C sort -u
)
[ "${#compiled_files[@]}" -gt 0 ] || { echo "build.sh: dep-info named no repository file" >&2; exit 1; }
{
  printf '{\n'
  sep=""
  for f in "${compiled_files[@]}"; do
    printf '%s  "%s": "%s"' "$sep" "$f" "$(sha256sum <"$repo/$f" | cut -d' ' -f1)"
    sep=$',\n'
  done
  printf '\n}\n'
} >"$next/engine.compiled.json"
# Recorded after the build, so a file edited while cargo ran would be recorded with bytes the binary was
# not built from. Cargo rebuilds exactly then: refuse if a second build moves either binary.
before="$(sha256sum "$target_dir/wasm32-wasip1-threads/release/fln-site-engine.wasm" "$target_dir/wasm32-wasip1/release/fln-wasm-judge.wasm")"
build --manifest-path "$here/Cargo.toml" --target wasm32-wasip1-threads
build --manifest-path "$repo/Cargo.toml" -p fln-wasm --bin fln-wasm-judge --target wasm32-wasip1
if [ "$before" != "$(sha256sum "$target_dir/wasm32-wasip1-threads/release/fln-site-engine.wasm" "$target_dir/wasm32-wasip1/release/fln-wasm-judge.wasm")" ]; then
  echo "build.sh: repository sources changed while the binaries were being built; build again" >&2
  exit 1
fi

pin="$(sed -n 's/^reference leanprover\/lean4 tag=\([^ ]*\) .*/\1/p' "$repo/SUITE.lock")"
lib="${FLN_SITE_LEAN_LIB:-$HOME/.elan/toolchains/leanprover--lean4---$pin/lib/lean}"
fln="${FLN_SITE_FLN:-${CARGO_TARGET_DIR:-$repo/target}/release/fln}"
if [ ! -x "$fln" ]; then
  echo "build.sh: no fln binary at $fln; build it (cargo build --release -p fln-cli --bins) or set FLN_SITE_FLN" >&2
  exit 1
fi
stage="$out/init-core"
mkdir -p "$stage/Init"
modules=(Prelude Coe Notation SizeOf Tactics Core)
for module in "${modules[@]}"; do
  for part in olean olean.server olean.private; do
    cp "$lib/Init/$module.$part" "$stage/Init/$module.$part"
  done
done
# The stage is reused between builds; refuse to seal anything a previous build left there.
staged="$(find "$stage" -type f | wc -l)"
if [ "$staged" -ne $((${#modules[@]} * 3)) ]; then
  echo "build.sh: $stage holds $staged files, expected $((${#modules[@]} * 3)); move the extras aside first" >&2
  exit 1
fi
"$fln" seal-capsule --json --output "$next/init-core.flnpack" "$stage" >"$next/init-core.seal.json"
printf '{"pin":"%s","lib":"%s"}\n' "$pin" "$lib" >"$next/init-core.toolchain.json"
gzip -9 -n -c "$next/init-core.flnpack" >"$next/init-core.flnpack.gz"
node --no-warnings "$here/index.mjs" "$next/fln-wasm-judge.wasm" "$next/init-core.flnpack" "$next/init-core.index.json"

for file in engine.sources.json engine.compiled.json fln-engine.wasm.gz fln-wasm-judge.wasm fln-wasm-judge.wasm.gz init-core.flnpack init-core.seal.json init-core.toolchain.json init-core.flnpack.gz init-core.index.json; do
  mv "$next/$file" "$out/$file"
done
echo "engine: $(wc -c <"$out/fln-engine.wasm.gz") gz bytes; judge: $(wc -c <"$out/fln-wasm-judge.wasm.gz"); capsule: $(wc -c <"$out/init-core.flnpack.gz") (Init.Core closure, $pin)"
