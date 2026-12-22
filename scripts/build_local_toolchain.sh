#!/usr/bin/env bash
# Build a relocatable development prefix from already built FrankenLean binaries.
# Keep the inputs and reports next to the prefix, outside its library search path.
set -euo pipefail

marrow=false
if [[ ${1-} == --with-marrow ]]; then
    marrow=true
    shift
fi
if [[ $# != 2 ]]; then
    echo "Usage: bash scripts/build_local_toolchain.sh [--with-marrow] BIN_DIRECTORY NEW_DIRECTORY" >&2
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
archive=libfln_unsafe_abi.a
if [[ $marrow == true && ( ! -f $bin/$archive || ! -s $bin/$archive || -L $bin/$archive ) ]]; then
    echo "Expected a regular Marrow static library at $bin/$archive" >&2
    exit 1
fi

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
share=$prefix/share/franken_lean
mkdir -p "$work"/{bin,home,records,base/Init,extensions/Init} "$library" "$share"

# Artifact-only macro imports discover this policy relative to the executable.
# Verify the installed bytes before publishing any binaries in the prefix.
partition=$repo/contracts/builtin_partition.tsv
if [[ -e $partition || -L $partition ]]; then
    if [[ ! -f $partition || -L $partition ]]; then
        echo "Expected a regular file at $partition" >&2
        exit 1
    fi
    expected=$(awk -F '\t' '$1 == "builtin-partition-sha256" {print $2}' \
        "$repo/contracts/EXTERN_BUILTIN_ENVIRONMENT.txt")
    cp -- "$partition" "$share/builtin_partition.tsv"
    actual=$(sha256sum < "$share/builtin_partition.tsv")
    if [[ ! $expected =~ ^[0-9a-f]{64}$ || ${actual%% *} != "$expected" ]]; then
        echo "Installed builtin partition does not match EXTERN_BUILTIN_ENVIRONMENT.txt" >&2
        exit 1
    fi
else
    echo "Building without the builtin partition. For compiled macro imports, run bash scripts/extract/census_materialize.sh before building." >&2
fi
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

# The default source-only prefix needs no host C compiler. For an explicit
# native runtime install, check the staged header and archive through our C
# driver before the expensive source build. Only the caller runs the probe.
if [[ $marrow == true ]]; then
    cp -- "$bin/$archive" "$library/"
    cmp -- "$bin/$archive" "$library/$archive"
    headers=$prefix/include/lean
    mkdir -p "$headers"
    cp -- "$repo/crates/fln-unsafe-abi/include/lean/lean.h" "$headers/"
    python3 -I -S "$repo/scripts/extract/gen_abi_contract.py" --marrow-header > "$headers/fln_abi.h"
    test -s "$headers/fln_abi.h"
    cat > marrow.c <<'EOF'
#include <lean/lean.h>
int main(void) {
    lean_initialize_runtime_module();
    lean_object *max = lean_uint64_to_nat(UINT64_MAX);
    lean_object *sum = lean_nat_add(max, lean_box(1));
    lean_object *keep = lean_nat_mod(max, lean_box(0));
    lean_dec(max);
    if (lean_uint64_of_nat(keep) != UINT64_MAX) return 1;
    lean_dec(keep);
    lean_object *factor = lean_box(UINT64_C(1) << 32);
    lean_object *square = lean_nat_mul(factor, factor);
    if (lean_nat_shiftr(square, lean_box(64)) != lean_box(1) ||
        lean_nat_shiftr(sum, lean_box(64)) != lean_box(1)) return 2;
    lean_dec(square);
    lean_dec(sum);
    lean_object *text = lean_mk_string_unchecked("a\0b", 3, 3);
    lean_object *error = lean_io_result_mk_error(text);
    lean_inc(error);
    lean_dec(error);
    /* Generated C can store the same owner in several constructor fields. */
    lean_inc_n(lean_box(0), SIZE_MAX);
    lean_inc_n(error, 0);
    if (error->m_rc != 1) return 4;
    lean_inc_n(error, 2);
    if (error->m_rc != 3) return 5;
    lean_inc_ref_n(error, 3);
    if (error->m_rc != 6) return 6;
    for (int i = 0; i < 5; ++i) lean_dec_ref(error);
    if (error->m_rc != 1) return 7;
    if (!lean_io_result_is_error(error) || lean_io_result_get_error(error) != text ||
        lean_string_len(text) != 3 || lean_string_size(text) != 4 ||
        lean_string_cstr(text)[2] != 'b') return 3;
    lean_dec(error);
    return 0;
}
EOF
    env -i HOME="$work/home" PATH=/usr/bin:/bin LEAN_CC="${LEAN_CC-}" LEAN_SYSROOT="$prefix" \
        "$work/bin/leanc" -std=c11 -O2 -Wall -Wextra -Werror marrow.c -o marrow
    test -x marrow
fi

# The only Lean inputs are vendored source files. Build Prelude in isolation,
# then import its actual artifact in the second package.
src=$repo/vendor/lean4-src
cp -- "$src/src/Init/Prelude.lean" base/Init/
printf '%s\n' 'name = "base"' '[[lean_lib]]' 'name = "Init"' > base/lakefile.toml
cd base
report base lake --json build --jobs 1 +Init.Prelude:olean
cp -R .lake/build/lib/lean/Init "$library/"

cd "$work/extensions"
modules=(
    Coe Data/Cast Data/Option/Coe Data/OfScientific/Basic MethodSpecsSimp
    Notation LetFun Grind/Annotated Internal/Order/Tactic Control/Lawful/MonadLift/Basic
)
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
        targets+=("+$module:ir")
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
for path in "${modules[@]}"; do
    test -s "$library/Init/$path.ir"
    test -s "$library/Init/$path.ir.sig"
done
report checked fln check-olean --json --policy release "$library"
cp -- "$repo"/{LICENSE,SUITE.lock} "$prefix/"
cp -- "$repo/vendor/NOTICE" "$src"/{LICENSE,LICENSES} "$share/"
cp -R bin "$prefix/"
echo "Built $prefix with $((1 + ${#modules[@]})) Init modules. Use prelude and explicit imports."
