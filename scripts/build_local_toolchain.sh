#!/usr/bin/env bash
# Build a relocatable development prefix from already built FrankenLean binaries.
# Keep the inputs and reports next to the prefix, outside its library search path.
set -euo pipefail

if [[ $# != 2 ]]; then
    echo "Usage: bash scripts/build_local_toolchain.sh BIN_DIRECTORY NEW_DIRECTORY" >&2
    exit 2
fi
repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
bin=$(cd -- "$1" && pwd -P)
for tool in fln lean leanc lake; do
    if [[ ! -x "$bin/$tool" || ! -f "$bin/$tool" ]]; then
        echo "Missing binary $bin/$tool" >&2
        exit 1
    fi
done

# Refuse a previously populated prefix, including one with old import records.
mkdir -- "$2"
out=$(cd -- "$2" && pwd -P)
if [[ $out == *:* ]]; then
    echo "A colon in the build directory would split LEAN_PATH" >&2
    exit 2
fi
work=$out/build
prefix=$out/toolchain
library=$prefix/lib/lean
mkdir -p "$work"/{bin,home,records,base/Init,extensions/Init} "$library"
cp -- "$bin"/{fln,lean,leanc,lake} "$work/bin/"

native() {
    local tool=$1
    shift
    env -i HOME="$work/home" PATH="$work/bin" LEAN_PATH="$library" \
        FLN_IMPORT_REUSE_DIR="$work/records" "$work/bin/$tool" "$@"
}

report() {
    local file=$work/$1.json
    shift
    native "$@" > "$file" || { cat "$file" >&2; exit 1; }
}

cd -- "$work"
native fln identity --json > identity.json
for tool in lean leanc lake; do
    version=$(native "$tool" --version)
    if [[ $version != *FrankenLean* ]]; then
        echo "Expected the FrankenLean $tool binary" >&2
        exit 1
    fi
    echo "$version"
done

# The only Lean inputs are vendored source files. Build Prelude in isolation,
# then import its actual artifact in the second package.
src=$repo/vendor/lean4-src
cp -- "$src/src/Init/Prelude.lean" base/Init/
printf '%s\n' 'name = "base"' '[[lean_lib]]' 'name = "Init"' > base/lakefile.toml
cd base
report base lake --json build --jobs 1 +Init.Prelude:olean
cp -R .lake/build/lib/lean/Init "$library/"

cd "$work/extensions"
modules=(Coe Data/Cast Data/Option/Coe Data/OfScientific/Basic MethodSpecsSimp)
targets=()
{
    printf '%s\n' 'name = "extensions"' '[[lean_lib]]' 'name = "Selected"'
    printf 'roots = ['
    separator=
    for path in "${modules[@]}"; do
        mkdir -p -- "Init/$(dirname -- "$path")"
        cp -- "$src/src/Init/$path.lean" "Init/$path.lean"
        module=Init.${path//\//.}
        printf '%s"%s"' "$separator" "$module"
        separator=', '
        targets+=("+$module:olean")
    done
    printf ']\n'
} > lakefile.toml
report extensions lake --json build --jobs 1 "${targets[@]}"
cp -R .lake/build/lib/lean/Init/. "$library/Init/"

cd "$work"
for path in Prelude "${modules[@]}"; do
    for part in olean olean.server olean.private; do
        test -s "$library/Init/$path.$part"
    done
done
report checked fln check-olean --json --policy release "$library"
mkdir -p "$prefix/share/franken_lean"
cp -- "$repo"/{LICENSE,SUITE.lock} "$prefix/"
cp -- "$repo/vendor/NOTICE" "$src"/{LICENSE,LICENSES} "$prefix/share/franken_lean/"
cp -R bin "$prefix/"
echo "Built $prefix with six Init modules. Use prelude and explicit imports."
