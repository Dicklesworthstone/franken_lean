/* Derivation program for the runtime's file-error decoders: drives the
 * Reference's own exported lean_decode_uv_error and lean_decode_io_error over
 * every code 1..=5000, with and without a filename. It prints every row up to
 * 200, and above that the rows libuv names (UV_EOF is 4095); the `swept` line
 * records the range, so an absent row above 200 means "unknown", not "not
 * asked". A named errno list is not enough: libuv maps codes the io.cpp
 * decoder never names.
 *
 * Link it ONLY against libleanshared: the output is a measured contract table,
 * mined from the pin per D5/D9, never hand-transcribed.
 *
 *   gcc -O1 -DNDEBUG -Wall -Werror -I "$ELAN_TC/include" \
 *     tribunal/fixtures/c4/uv_error_extract.c \
 *     -L "$ELAN_TC/lib/lean" -lleanshared -Wl,-rpath,"$ELAN_TC/lib/lean" \
 *     -o uv_error_extract && ./uv_error_extract > \
 *     tribunal/fixtures/c4/uv_error_contract.txt
 *
 * First rows:   pin <LEAN_VERSION_STRING>, swept <FULL> <LAST>
 * Row grammar:  <uv|io> <named|bare> <errno> <variant_tag> <oscode> <file>
 *               <details>
 * `uv` rows pass -errno, `io` rows pass errno. `named` rows pass a filename,
 * `bare` rows pass NULL. <file> is what the error stores: `path` (the String),
 * `empty` (the String ""), `some` (Option.some path), `none` (Option.none), or
 * `-` for a variant without a file field.
 */
#include <lean/lean.h>
#include <lean/version.h>
#include <stdio.h>
#include <string.h>

extern void lean_initialize_runtime_module(void);
extern lean_object *lean_decode_uv_error(int errnum, lean_object *fname);
extern lean_object *lean_decode_io_error(int errnum, lean_object *fname);

enum { FULL = 200, LAST = 5000 };

static const char *PATH = "/tmp/fln-uv-extract-fixture";

static const char *file_field(lean_object *err, unsigned nobjs) {
    if (nobjs < 2) return "-";
    lean_object *field = lean_ctor_get(err, 0);
    if (lean_is_scalar(field)) return "none";
    if (lean_is_string(field))
        return lean_string_cstr(field)[0] == 0 ? "empty" : "path";
    return "some";
}

static void row(const char *which, int e, int named) {
    lean_object *fname = named ? lean_mk_string(PATH) : NULL;
    lean_object *err = which[0] == 'u' ? lean_decode_uv_error(-e, fname)
                                       : lean_decode_io_error(e, fname);
    unsigned nobjs = lean_ctor_num_objs(err);
    lean_object *details = lean_ctor_get(err, nobjs - 1);
    uint32_t code = lean_ctor_get_uint32(err, nobjs * sizeof(void *));
    if (e <= FULL || lean_ptr_tag(err) != 1 ||
        strncmp(lean_string_cstr(details), "Unknown system error", 20) != 0)
        printf("%s %s %d %u %u %s %s\n", which, named ? "named" : "bare", e,
           lean_ptr_tag(err), code, file_field(err, nobjs),
           lean_string_cstr(details));
    lean_dec(err);
    if (fname) lean_dec(fname);
}

int main(void) {
    lean_initialize_runtime_module();
    printf("pin %s\nswept %d %d\n", LEAN_VERSION_STRING, FULL, LAST);
    for (int named = 1; named >= 0; named--) {
        for (int e = 1; e <= LAST; e++) row("uv", e, named);
        for (int e = 1; e <= LAST; e++) row("io", e, named);
    }
    return 0;
}
