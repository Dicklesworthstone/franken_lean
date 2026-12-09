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
#
# The site build copies them from here. Set FLN_SITE_CARGO to a cargo that builds locally,
# FLN_SITE_FLN to a native `fln` binary, and CARGO_TARGET_DIR as usual.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd "$here/../.." && pwd)"
out="$here/dist"
mkdir -p "$out"

# The repository's rust-toolchain.toml pins the channel for any cargo run under it.
cargo_bin="${FLN_SITE_CARGO:-cargo}"
target_dir="${CARGO_TARGET_DIR:-$here/target}"
CARGO_TARGET_DIR="$target_dir" "$cargo_bin" build --offline --release \
  --manifest-path "$here/Cargo.toml" --target wasm32-wasip1-threads
CARGO_TARGET_DIR="$target_dir" "$cargo_bin" build --offline --release \
  --manifest-path "$repo/Cargo.toml" -p fln-wasm --bin fln-wasm-judge --target wasm32-wasip1
gzip -9 -n -c "$target_dir/wasm32-wasip1-threads/release/fln-site-engine.wasm" >"$out/fln-engine.wasm.gz"
cp "$target_dir/wasm32-wasip1/release/fln-wasm-judge.wasm" "$out/fln-wasm-judge.wasm"
gzip -9 -n -c "$out/fln-wasm-judge.wasm" >"$out/fln-wasm-judge.wasm.gz"

pin="$(sed -n 's/^reference leanprover\/lean4 tag=\([^ ]*\) .*/\1/p' "$repo/SUITE.lock")"
lib="${FLN_SITE_LEAN_LIB:-$HOME/.elan/toolchains/leanprover--lean4---$pin/lib/lean}"
fln="${FLN_SITE_FLN:-$repo/target/release/fln}"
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
"$fln" seal-capsule --json --output "$out/init-core.flnpack" "$stage" >"$out/init-core.seal.json"
gzip -9 -n -c "$out/init-core.flnpack" >"$out/init-core.flnpack.gz"
node --no-warnings "$here/index.mjs" "$out/fln-wasm-judge.wasm" "$out/init-core.flnpack" "$out/init-core.index.json"
echo "engine: $(wc -c <"$out/fln-engine.wasm.gz") gz bytes; judge: $(wc -c <"$out/fln-wasm-judge.wasm.gz"); capsule: $(wc -c <"$out/init-core.flnpack.gz") (Init.Core closure, $pin)"
