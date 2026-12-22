/* Native Marrow interface for the C emitted by FrankenLean's Lake driver.
 * The installation generates fln_abi.h from the pinned ABI inventory.
 * Arithmetic operands are borrowed. Constructors consume their fields. */
#ifndef FLN_LEAN_H
#define FLN_LEAN_H

#include <limits.h>
#include <stdlib.h>

#ifdef __cplusplus
extern "C" {
#endif

#include "fln_abi.h"

#if UINTPTR_MAX != UINT64_MAX || !defined(__BYTE_ORDER__) || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error "This Marrow installation requires a 64-bit little-endian target"
#endif
#define LEAN_EXPORT __attribute__((visibility("default")))
void lean_initialize_runtime_module(void);

static inline uint8_t lean_is_scalar(lean_object *o) {
    return (uint8_t)((uintptr_t)o & 1);
}

static inline lean_object *lean_box(size_t n) {
    return (lean_object *)((n << 1) | 1);
}

static inline size_t lean_unbox(lean_object *o) {
    return (uintptr_t)o >> 1;
}

static inline unsigned lean_obj_tag(lean_object *o) {
    return lean_is_scalar(o) ? (unsigned)lean_unbox(o) : o->m_tag;
}

/* Marrow's increment handles persistent objects, overflow and sharing.
 * Only the exclusively owned, non-final decrement can skip its cold path. */
static inline void lean_inc_ref_n(lean_object *o, size_t n) {
    lean_inc_ref_huge_n(o, n);
}

static inline void lean_inc_ref(lean_object *o) {
    lean_inc_ref_n(o, 1);
}

static inline void lean_dec_ref(lean_object *o) {
    int count = __atomic_load_n(&o->m_rc, __ATOMIC_RELAXED);
    if (count > 1)
        o->m_rc = count - 1;
    else if (count != 0)
        lean_dec_ref_cold(o);
}

static inline void lean_inc_n(lean_object *o, size_t n) {
    if (!lean_is_scalar(o)) lean_inc_ref_n(o, n);
}

static inline void lean_inc(lean_object *o) {
    lean_inc_n(o, 1);
}

static inline void lean_dec(lean_object *o) {
    if (!lean_is_scalar(o)) lean_dec_ref(o);
}

static inline lean_object *lean_alloc_ctor(unsigned tag, unsigned fields, unsigned bytes) {
    if (tag > LeanMaxCtorTag || fields > LEAN_MAX_CTOR_NUM_OBJS ||
        bytes > LEAN_MAX_CTOR_SCALARS_SIZE)
        abort();
    size_t size = sizeof(lean_ctor_object) + fields * sizeof(lean_object *) + bytes;
    size_t units = (size + LEAN_OBJECT_SIZE_DELTA - 1) / LEAN_OBJECT_SIZE_DELTA;
    size_t rounded = units * LEAN_OBJECT_SIZE_DELTA;
    if (rounded > LEAN_MAX_SMALL_OBJECT_SIZE) abort();
    lean_object *o = lean_alloc_small_object_core((unsigned)rounded);
    /* The allocator already recorded the rounded size in m_cs_sz. */
    o->m_rc = 1;
    o->m_tag = (unsigned char)tag;
    o->m_other = (unsigned char)fields;
    return o;
}

static inline lean_object **lean_ctor_obj_cptr(lean_object *o) {
    return ((lean_ctor_object *)o)->m_objs;
}

static inline b_lean_obj_res lean_ctor_get(b_lean_obj_arg o, unsigned index) {
    return lean_ctor_obj_cptr(o)[index];
}

static inline void lean_ctor_set(b_lean_obj_arg o, unsigned index, lean_obj_arg value) {
    lean_ctor_obj_cptr(o)[index] = value;
}

static inline lean_obj_res lean_io_result_mk_ok(lean_obj_arg value) {
    lean_object *r = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(r, 0, value);
    return r;
}

static inline lean_obj_res lean_io_result_mk_error(lean_obj_arg error) {
    lean_object *r = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(r, 0, error);
    return r;
}

static inline bool lean_io_result_is_error(b_lean_obj_arg r) { return r->m_tag == 1; }
static inline bool lean_io_result_is_ok(b_lean_obj_arg r) { return r->m_tag == 0; }
static inline b_lean_obj_res lean_io_result_get_value(b_lean_obj_arg r) {
    return lean_ctor_get(r, 0);
}
static inline b_lean_obj_res lean_io_result_get_error(b_lean_obj_arg r) {
    return lean_ctor_get(r, 0);
}

static inline char const *lean_string_cstr(b_lean_obj_arg s) {
    return ((lean_string_object *)s)->m_data;
}
static inline size_t lean_string_len(b_lean_obj_arg s) {
    return ((lean_string_object *)s)->m_length;
}
static inline size_t lean_string_size(b_lean_obj_arg s) {
    return ((lean_string_object *)s)->m_size;
}
static inline size_t lean_string_byte_size(lean_object *s) {
    return sizeof(lean_string_object) + ((lean_string_object *)s)->m_capacity;
}

static inline lean_obj_res lean_uint64_to_nat(uint64_t n) {
    return n <= (UINTPTR_MAX >> 1) ? lean_box(n) : lean_big_uint64_to_nat(n);
}
static inline uint64_t lean_uint64_of_nat(b_lean_obj_arg n) {
    return lean_is_scalar(n) ? lean_unbox(n) : lean_uint64_of_big_nat(n);
}

static inline lean_obj_res lean_nat_add(b_lean_obj_arg x, b_lean_obj_arg y) {
    /* A sum of two unboxed scalars always fits the full unsigned word. */
    if (lean_is_scalar(x) && lean_is_scalar(y))
        return lean_uint64_to_nat(lean_unbox(x) + lean_unbox(y));
    return lean_nat_big_add(x, y);
}

static inline lean_obj_res lean_nat_sub(b_lean_obj_arg x, b_lean_obj_arg y) {
    if (!lean_is_scalar(x) || !lean_is_scalar(y)) return lean_nat_big_sub(x, y);
    size_t a = lean_unbox(x), b = lean_unbox(y);
    return lean_box(a > b ? a - b : 0);
}

static inline lean_obj_res lean_nat_mul(b_lean_obj_arg x, b_lean_obj_arg y) {
    if (!lean_is_scalar(x) || !lean_is_scalar(y)) return lean_nat_big_mul(x, y);
    size_t a = lean_unbox(x), b = lean_unbox(y), product;
    if (__builtin_mul_overflow(a, b, &product)) return lean_nat_overflow_mul(a, b);
    return lean_uint64_to_nat(product);
}

static inline lean_obj_res lean_nat_div(b_lean_obj_arg x, b_lean_obj_arg y) {
    if (!lean_is_scalar(x) || !lean_is_scalar(y)) return lean_nat_big_div(x, y);
    size_t divisor = lean_unbox(y);
    return divisor ? lean_box(lean_unbox(x) / divisor) : lean_box(0);
}

static inline lean_obj_res lean_nat_mod(b_lean_obj_arg x, b_lean_obj_arg y) {
    if (!lean_is_scalar(x) || !lean_is_scalar(y)) return lean_nat_big_mod(x, y);
    size_t divisor = lean_unbox(y);
    return divisor ? lean_box(lean_unbox(x) % divisor) : x;
}

static inline lean_obj_res lean_nat_land(b_lean_obj_arg x, b_lean_obj_arg y) {
    if (lean_is_scalar(x) && lean_is_scalar(y)) return lean_box(lean_unbox(x) & lean_unbox(y));
    return lean_nat_big_land(x, y);
}
static inline lean_obj_res lean_nat_lor(b_lean_obj_arg x, b_lean_obj_arg y) {
    if (lean_is_scalar(x) && lean_is_scalar(y)) return lean_box(lean_unbox(x) | lean_unbox(y));
    return lean_nat_big_lor(x, y);
}
static inline lean_obj_res lean_nat_lxor(b_lean_obj_arg x, b_lean_obj_arg y) {
    if (lean_is_scalar(x) && lean_is_scalar(y)) return lean_box(lean_unbox(x) ^ lean_unbox(y));
    return lean_nat_big_xor(x, y);
}
static inline lean_obj_res lean_nat_shiftr(b_lean_obj_arg x, b_lean_obj_arg y) {
    if (!lean_is_scalar(x) || !lean_is_scalar(y)) return lean_nat_big_shiftr(x, y);
    size_t shift = lean_unbox(y);
    return lean_box(shift < sizeof(size_t) * CHAR_BIT ? lean_unbox(x) >> shift : 0);
}

#ifdef __cplusplus
}
#endif
#endif
