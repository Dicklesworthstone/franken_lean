# ABI_CONTRACT.md — the `lean_object` ABI at the pin

> **@generated** by `scripts/extract/gen_abi_contract.py` (Rule D5/D9, plan Appendix B). DO NOT EDIT.
> Layout constants are derived, never remembered; regenerate with the script.
>
> pin: `leanprover/lean4` `v4.36.0` commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
> — tree `0110413ada2cdec045b398b219cf2916dbcb8831`
> — the tag and commit above are **transcribed from `SUITE.lock`** and this
>   extractor verifies neither. The **tree is established at the producer**:
>   every run, before anything is rendered, invokes the one predicate in this
>   repository that establishes it — `scripts/evidence.py vendor-binding`,
>   the same one `scripts/verify_vendor_tree.sh` runs lane-side — which
>   recomputes the staged `vendor/lean4-src` tree and refuses unless it equals
>   the pinned tree. The extractor calls that predicate rather than
>   reimplementing tree hashing, so no second copy of it exists.
> — the **outcome is typed on stderr and is deliberately NOT rendered here**,
>   in three states: `established`; `inconclusive`, where the repository
>   `.git` is absent or is not a directory so the predicate cannot run at all
>   — an FL-INV-07 environment fault, never a verdict about the tree and
>   never a silent pass; and a hard failure, which *is* a verdict and stops
>   extraction. These bytes do not vary with that outcome on purpose: a cold
>   root built by `git archive` has no `.git`, so an artifact that varied
>   would report `--check` DRIFT for the ENVIRONMENT rather than for the
>   contract. The artifact states the rule; the run states the result.
> — so what remains UNESTABLISHED here is narrow and named: a run whose
>   establishment came back `inconclusive` renders these same bytes, and
>   only its stderr says so. Bead
>   `franken_lean-contract-pin-tree-producer-side-f8zo`.
> — what this extractor **does** establish: the vendored source below is
>   byte-identical to the installed pinned toolchain's own copy of it, and the
>   extraction fails if they differ. That source set is complete — this
>   extractor reads exactly one vendored file and records exactly one sha256,
>   which is the one dimension in which it is NOT short where the `.olean`
>   extractor was (bead `franken_lean-contract-pin-tree-unestablished-monc`).
> source: `vendor/lean4-src/src/include/lean/lean.h` (3813 lines, sha256 `dbccdab3a0036f41494f22762adce633875e34cf8f6f7cfa2186175b0e964aa4`)
> inventory: `contracts/abi_inventory.json` sha256 `156ac890029fd518df0dae2c80b0d1ecbd1b174e32da9d8a9b953ee0d5971e91`
> rust: `crates/fln-rt/src/abi.rs` (rendered from the same inventory)
> rust (boundary): `crates/fln-unsafe-abi/src/contract.rs` (layout partition, `pub(crate)`, same inventory)

Scope of this slice (bead franken_lean-53v): object tags, layout constants,
object-header and object-struct field layouts, ownership conventions, and the
full `lean.h` function census with per-parameter ownership classes. The
per-symbol status taxonomy (NativeSafe / RawPlatform / CompatWrapper /
ReferenceSemanticAdapter / Unsupported) is a reviewed **policy join** against
this census and lands with the Marrow implementation beads — no symbol below
is implicitly classified by its absence.

## 1. Object tags

| tag | value | provenance |
|---|---|---|
| `LeanMaxCtorTag` | 243 | `vendor/lean4-src/src/include/lean/lean.h:113` |
| `LeanPromise` | 244 | `vendor/lean4-src/src/include/lean/lean.h:114` |
| `LeanClosure` | 245 | `vendor/lean4-src/src/include/lean/lean.h:115` |
| `LeanArray` | 246 | `vendor/lean4-src/src/include/lean/lean.h:116` |
| `LeanStructArray` | 247 | `vendor/lean4-src/src/include/lean/lean.h:117` |
| `LeanScalarArray` | 248 | `vendor/lean4-src/src/include/lean/lean.h:118` |
| `LeanString` | 249 | `vendor/lean4-src/src/include/lean/lean.h:119` |
| `LeanMPZ` | 250 | `vendor/lean4-src/src/include/lean/lean.h:120` |
| `LeanThunk` | 251 | `vendor/lean4-src/src/include/lean/lean.h:121` |
| `LeanTask` | 252 | `vendor/lean4-src/src/include/lean/lean.h:122` |
| `LeanRef` | 253 | `vendor/lean4-src/src/include/lean/lean.h:123` |
| `LeanExternal` | 254 | `vendor/lean4-src/src/include/lean/lean.h:124` |
| `LeanReserved` | 255 | `vendor/lean4-src/src/include/lean/lean.h:125` |

Constructor objects use tags `0..=LeanMaxCtorTag`; every value above is a
special object category.

## 2. Layout constants

| constant | value | provenance |
|---|---|---|
| `LEAN_CLOSURE_MAX_ARGS` | 16 | `vendor/lean4-src/src/include/lean/lean.h:43` |
| `LEAN_OBJECT_SIZE_DELTA` | 8 | `vendor/lean4-src/src/include/lean/lean.h:44` |
| `LEAN_MAX_SMALL_OBJECT_SIZE` | 4096 | `vendor/lean4-src/src/include/lean/lean.h:45` |
| `LEAN_MAX_CTOR_NUM_OBJS` | 255 | `vendor/lean4-src/src/include/lean/lean.h:128` |
| `LEAN_MAX_CTOR_SCALARS_SIZE` | 1023 | `vendor/lean4-src/src/include/lean/lean.h:129` |
| `LEAN_TASK_STATE_WAITING` | 0 | `vendor/lean4-src/src/include/lean/lean.h:1631` |
| `LEAN_TASK_STATE_RUNNING` | 1 | `vendor/lean4-src/src/include/lean/lean.h:1632` |
| `LEAN_TASK_STATE_FINISHED` | 2 | `vendor/lean4-src/src/include/lean/lean.h:1633` |
| `LEAN_MAX_SMALL_NAT` | `(SIZE_MAX >> 1)` (expression) | `vendor/lean4-src/src/include/lean/lean.h:1670` |
| `LEAN_MAX_SMALL_INT` | `(sizeof(void*) == 8 ? INT_MAX : (INT_MAX >> 1))` (expression) | `vendor/lean4-src/src/include/lean/lean.h:1881` |
| `LEAN_MIN_SMALL_INT` | `(sizeof(void*) == 8 ? INT_MIN : (INT_MIN >> 1))` (expression) | `vendor/lean4-src/src/include/lean/lean.h:1882` |

## 3. Ownership conventions

| typedef | meaning | provenance |
|---|---|---|
| `lean_obj_arg` | Standard object argument. | `vendor/lean4-src/src/include/lean/lean.h:207` |
| `b_lean_obj_arg` | Borrowed object argument. | `vendor/lean4-src/src/include/lean/lean.h:208` |
| `u_lean_obj_arg` | Unique (aka non shared) object argument. | `vendor/lean4-src/src/include/lean/lean.h:209` |
| `lean_obj_res` | Standard object result. | `vendor/lean4-src/src/include/lean/lean.h:210` |
| `b_lean_obj_res` | Borrowed object result. | `vendor/lean4-src/src/include/lean/lean.h:211` |

The reference-count field `m_rc` encodes thread-state: `> 0` single-threaded,
`< 0` multi-threaded (atomic), `== 0` persistent (no RC; compacted regions).

## 4. Object structs

### `lean_object` — `vendor/lean4-src/src/include/lean/lean.h:174-179`

| field | C type | bits | array | line |
|---|---|---|---|---|
| `m_rc` | `int` | — | — | 175 |
| `m_cs_sz` | `unsigned` | 16 | — | 176 |
| `m_other` | `unsigned` | 8 | — | 177 |
| `m_tag` | `unsigned` | 8 | — | 178 |

### `lean_ctor_object` — `vendor/lean4-src/src/include/lean/lean.h:213-216`

| field | C type | bits | array | line |
|---|---|---|---|---|
| `m_header` | `lean_object` | — | — | 214 |
| `m_objs` | `lean_object *` | — | `[]` | 215 |

### `lean_array_object` — `vendor/lean4-src/src/include/lean/lean.h:219-224`

| field | C type | bits | array | line |
|---|---|---|---|---|
| `m_header` | `lean_object` | — | — | 220 |
| `m_size` | `size_t` | — | — | 221 |
| `m_capacity` | `size_t` | — | — | 222 |
| `m_data` | `lean_object *` | — | `[]` | 223 |

### `lean_sarray_object` — `vendor/lean4-src/src/include/lean/lean.h:227-232`

| field | C type | bits | array | line |
|---|---|---|---|---|
| `m_header` | `lean_object` | — | — | 228 |
| `m_size` | `size_t` | — | — | 229 |
| `m_capacity` | `size_t` | — | — | 230 |
| `m_data` | `uint8_t` | — | `[]` | 231 |

### `lean_string_object` — `vendor/lean4-src/src/include/lean/lean.h:234-240`

| field | C type | bits | array | line |
|---|---|---|---|---|
| `m_header` | `lean_object` | — | — | 235 |
| `m_size` | `size_t` | — | — | 236 |
| `m_capacity` | `size_t` | — | — | 237 |
| `m_length` | `size_t` | — | — | 238 |
| `m_data` | `char` | — | `[]` | 239 |

### `lean_closure_object` — `vendor/lean4-src/src/include/lean/lean.h:246-252`

| field | C type | bits | array | line |
|---|---|---|---|---|
| `m_header` | `lean_object` | — | — | 247 |
| `m_fun` | `void *` | — | — | 248 |
| `m_arity` | `uint16_t` | — | — | 249 |
| `m_num_fixed` | `uint16_t` | — | — | 250 |
| `m_objs` | `lean_object *` | — | `[]` | 251 |

### `lean_ref_object` — `vendor/lean4-src/src/include/lean/lean.h:254-257`

| field | C type | bits | array | line |
|---|---|---|---|---|
| `m_header` | `lean_object` | — | — | 255 |
| `m_value` | `lean_object *` | — | — | 256 |

### `lean_thunk_object` — `vendor/lean4-src/src/include/lean/lean.h:259-263`

| field | C type | bits | array | line |
|---|---|---|---|---|
| `m_header` | `lean_object` | — | — | 260 |
| `m_value` | `_Atomic(lean_object *)` | — | — | 261 |
| `m_closure` | `_Atomic(lean_object *)` | — | — | 262 |

### `lean_task_imp` — `vendor/lean4-src/src/include/lean/lean.h:269-279`

| field | C type | bits | array | line |
|---|---|---|---|---|
| `m_closure` | `lean_object *` | — | — | 270 |
| `m_head_dep` | `struct lean_task *` | — | — | 271 |
| `m_next_dep` | `struct lean_task *` | — | — | 272 |
| `m_prio` | `unsigned` | — | — | 273 |
| `m_canceled` | `_Atomic(uint8_t)` | — | — | 275 |
| `m_keep_alive` | `uint8_t` | — | — | 277 |
| `m_deleted` | `uint8_t` | — | — | 278 |

### `lean_task_object` — `vendor/lean4-src/src/include/lean/lean.h:332-337`

| field | C type | bits | array | line |
|---|---|---|---|---|
| `m_header` | `lean_object` | — | — | 333 |
| `m_value` | `_Atomic(lean_object *)` | — | — | 334 |
| `m_imp` | `_Atomic(lean_task_imp *)` | — | — | 336 |

### `lean_promise_object` — `vendor/lean4-src/src/include/lean/lean.h:339-342`

| field | C type | bits | array | line |
|---|---|---|---|---|
| `m_header` | `lean_object` | — | — | 340 |
| `m_result` | `lean_task_object *` | — | — | 341 |

### `lean_external_class` — `vendor/lean4-src/src/include/lean/lean.h:347-350`

| field | C type | bits | array | line |
|---|---|---|---|---|
| `m_finalize` | `lean_external_finalize_proc` | — | — | 348 |
| `m_foreach` | `lean_external_foreach_proc` | — | — | 349 |

### `lean_external_object` — `vendor/lean4-src/src/include/lean/lean.h:355-359`

| field | C type | bits | array | line |
|---|---|---|---|---|
| `m_header` | `lean_object` | — | — | 356 |
| `m_class` | `lean_external_class *` | — | — | 357 |
| `m_data` | `void *` | — | — | 358 |

## 5. Function census

216 `LEAN_EXPORT` prototypes; 599 `static inline` definitions.
Ownership classes: `owned_arg`/`borrowed_arg`/`unique_arg` (`lean_obj_arg`/
`b_lean_obj_arg`/`u_lean_obj_arg`), `owned_res`/`borrowed_res`, `raw_object`
(bare `lean_object *`), `value` (non-object). Duplicate names arise from
platform `#if` branches and are intentional; rows are keyed by (name, line).

| symbol | linkage | signature (ownership) | line |
|---|---|---|---|
| `lean_align` | inline | (v: value, a: value) -> value | 493 |
| `lean_alloc_array` | inline | (size: value, capacity: value) -> owned_res | 1022 |
| `lean_alloc_closure` | inline | (fun: value, arity: value, num_fixed: value) -> owned_res | 974 |
| `lean_alloc_ctor` | inline | (tag: value, num_objs: value, scalar_sz: value) -> raw_object | 853 |
| `lean_alloc_ctor_memory` | inline | (sz: value) -> raw_object | 545 |
| `lean_alloc_external` | inline | (cls: value, data: value) -> raw_object | 1641 |
| `lean_alloc_object` | export | (sz: value) -> raw_object | 600 |
| `lean_alloc_sarray` | inline | (elem_size: value, size: value, capacity: value) -> owned_res | 1230 |
| `lean_alloc_sarray_would_overflow` | inline | (elem_size: value, capacity: value) -> value | 1220 |
| `lean_alloc_small_object` | inline | (sz: value) -> raw_object | 522 |
| `lean_alloc_small_object_core` | export | (sz: value) -> raw_object | 515 |
| `lean_alloc_string` | inline | (size: value, capacity: value, len: value) -> owned_res | 1421 |
| `lean_apply_1` | export | (f: raw_object, a1: raw_object) -> raw_object | 1001 |
| `lean_apply_10` | export | (f: raw_object, a1: raw_object, a2: raw_object, a3: raw_object, a4: raw_object, a5: raw_object, a6: raw_object, a7: raw_object, a8: raw_object, a9: raw_object, a10: raw_object) -> raw_object | 1010 |
| `lean_apply_11` | export | (f: raw_object, a1: raw_object, a2: raw_object, a3: raw_object, a4: raw_object, a5: raw_object, a6: raw_object, a7: raw_object, a8: raw_object, a9: raw_object, a10: raw_object, a11: raw_object) -> raw_object | 1011 |
| `lean_apply_12` | export | (f: raw_object, a1: raw_object, a2: raw_object, a3: raw_object, a4: raw_object, a5: raw_object, a6: raw_object, a7: raw_object, a8: raw_object, a9: raw_object, a10: raw_object, a11: raw_object, a12: raw_object) -> raw_object | 1012 |
| `lean_apply_13` | export | (f: raw_object, a1: raw_object, a2: raw_object, a3: raw_object, a4: raw_object, a5: raw_object, a6: raw_object, a7: raw_object, a8: raw_object, a9: raw_object, a10: raw_object, a11: raw_object, a12: raw_object, a13: raw_object) -> raw_object | 1013 |
| `lean_apply_14` | export | (f: raw_object, a1: raw_object, a2: raw_object, a3: raw_object, a4: raw_object, a5: raw_object, a6: raw_object, a7: raw_object, a8: raw_object, a9: raw_object, a10: raw_object, a11: raw_object, a12: raw_object, a13: raw_object, a14: raw_object) -> raw_object | 1014 |
| `lean_apply_15` | export | (f: raw_object, a1: raw_object, a2: raw_object, a3: raw_object, a4: raw_object, a5: raw_object, a6: raw_object, a7: raw_object, a8: raw_object, a9: raw_object, a10: raw_object, a11: raw_object, a12: raw_object, a13: raw_object, a14: raw_object, a15: raw_object) -> raw_object | 1015 |
| `lean_apply_16` | export | (f: raw_object, a1: raw_object, a2: raw_object, a3: raw_object, a4: raw_object, a5: raw_object, a6: raw_object, a7: raw_object, a8: raw_object, a9: raw_object, a10: raw_object, a11: raw_object, a12: raw_object, a13: raw_object, a14: raw_object, a15: raw_object, a16: raw_object) -> raw_object | 1016 |
| `lean_apply_2` | export | (f: raw_object, a1: raw_object, a2: raw_object) -> raw_object | 1002 |
| `lean_apply_3` | export | (f: raw_object, a1: raw_object, a2: raw_object, a3: raw_object) -> raw_object | 1003 |
| `lean_apply_4` | export | (f: raw_object, a1: raw_object, a2: raw_object, a3: raw_object, a4: raw_object) -> raw_object | 1004 |
| `lean_apply_5` | export | (f: raw_object, a1: raw_object, a2: raw_object, a3: raw_object, a4: raw_object, a5: raw_object) -> raw_object | 1005 |
| `lean_apply_6` | export | (f: raw_object, a1: raw_object, a2: raw_object, a3: raw_object, a4: raw_object, a5: raw_object, a6: raw_object) -> raw_object | 1006 |
| `lean_apply_7` | export | (f: raw_object, a1: raw_object, a2: raw_object, a3: raw_object, a4: raw_object, a5: raw_object, a6: raw_object, a7: raw_object) -> raw_object | 1007 |
| `lean_apply_8` | export | (f: raw_object, a1: raw_object, a2: raw_object, a3: raw_object, a4: raw_object, a5: raw_object, a6: raw_object, a7: raw_object, a8: raw_object) -> raw_object | 1008 |
| `lean_apply_9` | export | (f: raw_object, a1: raw_object, a2: raw_object, a3: raw_object, a4: raw_object, a5: raw_object, a6: raw_object, a7: raw_object, a8: raw_object, a9: raw_object) -> raw_object | 1009 |
| `lean_apply_m` | export | (f: raw_object, n: value, args: raw_object) -> raw_object | 1019 |
| `lean_apply_n` | export | (f: raw_object, n: value, args: raw_object) -> raw_object | 1017 |
| `lean_array_byte_size` | inline | (o: raw_object) -> value | 1031 |
| `lean_array_capacity` | inline | (o: borrowed_arg) -> value | 1030 |
| `lean_array_cptr` | inline | (o: raw_object) -> raw_object | 1037 |
| `lean_array_data_byte_size` | inline | (o: raw_object) -> value | 1034 |
| `lean_array_fget` | inline | (a: borrowed_arg, i: borrowed_arg) -> owned_res | 1097 |
| `lean_array_fget_borrowed` | inline | (a: borrowed_arg, i: borrowed_arg) -> owned_res | 1101 |
| `lean_array_fset` | inline | (a: owned_arg, i: borrowed_arg, v: owned_arg) -> raw_object | 1166 |
| `lean_array_fswap` | inline | (a: owned_arg, i: borrowed_arg, j: borrowed_arg) -> raw_object | 1202 |
| `lean_array_get` | inline | (def_val: borrowed_arg, a: borrowed_arg, i: borrowed_arg) -> raw_object | 1107 |
| `lean_array_get_borrowed` | inline | (def_val: borrowed_arg, a: borrowed_arg, i: borrowed_arg) -> raw_object | 1122 |
| `lean_array_get_core` | inline | (o: borrowed_arg, i: value) -> borrowed_res | 1044 |
| `lean_array_get_panic` | export | (def_val: owned_arg) -> owned_res | 1105 |
| `lean_array_get_size` | inline | (a: borrowed_arg) -> raw_object | 1075 |
| `lean_array_is_marked_linear` | inline | (o: borrowed_arg) -> value | 1055 |
| `lean_array_mark_linear` | inline | (a: owned_arg) -> owned_res | 1147 |
| `lean_array_mark_linear_core` | inline | (o: unique_arg) -> value | 1059 |
| `lean_array_mk` | export | (l: owned_arg) -> raw_object | 1064 |
| `lean_array_pop` | inline | (a: owned_arg) -> raw_object | 1181 |
| `lean_array_propagate_mark` | inline | (src: borrowed_arg, dst: owned_arg) -> owned_res | 1153 |
| `lean_array_push` | export | (a: owned_arg, v: owned_arg) -> raw_object | 1215 |
| `lean_array_set` | inline | (a: owned_arg, i: borrowed_arg, v: owned_arg) -> raw_object | 1172 |
| `lean_array_set_core` | inline | (o: unique_arg, i: value, v: owned_arg) -> value | 1048 |
| `lean_array_set_panic` | export | (a: owned_arg, v: owned_arg) -> owned_res | 1170 |
| `lean_array_set_size` | inline | (o: unique_arg, sz: value) -> value | 1038 |
| `lean_array_size` | inline | (o: borrowed_arg) -> value | 1029 |
| `lean_array_swap` | inline | (a: owned_arg, i: borrowed_arg, j: borrowed_arg) -> raw_object | 1206 |
| `lean_array_sz` | inline | (a: owned_arg) -> raw_object | 1069 |
| `lean_array_to_list` | export | (a: owned_arg) -> raw_object | 1065 |
| `lean_array_uget` | inline | (a: borrowed_arg, i: value) -> raw_object | 1088 |
| `lean_array_uget_borrowed` | inline | (a: borrowed_arg, i: value) -> borrowed_res | 1093 |
| `lean_array_uset` | inline | (a: owned_arg, i: value, v: owned_arg) -> raw_object | 1158 |
| `lean_array_uswap` | inline | (a: owned_arg, i: value, j: value) -> raw_object | 1193 |
| `lean_big_int64_to_int` | export | (n: value) -> raw_object | 1900 |
| `lean_big_int_to_int` | export | (n: value) -> raw_object | 1898 |
| `lean_big_int_to_nat` | export | (a: owned_arg) -> owned_res | 2160 |
| `lean_big_size_t_to_int` | export | (n: value) -> raw_object | 1899 |
| `lean_big_uint64_to_nat` | export | (n: value) -> owned_res | 1689 |
| `lean_big_usize_to_nat` | export | (n: value) -> owned_res | 1688 |
| `lean_bool_to_int16` | inline | (a: value) -> value | 2200 |
| `lean_bool_to_int32` | inline | (a: value) -> value | 2201 |
| `lean_bool_to_int64` | inline | (a: value) -> value | 2202 |
| `lean_bool_to_int8` | inline | (a: value) -> value | 2199 |
| `lean_bool_to_isize` | inline | (a: value) -> value | 2203 |
| `lean_bool_to_uint16` | inline | (a: value) -> value | 2195 |
| `lean_bool_to_uint32` | inline | (a: value) -> value | 2196 |
| `lean_bool_to_uint64` | inline | (a: value) -> value | 2197 |
| `lean_bool_to_uint8` | inline | (a: value) -> value | 2194 |
| `lean_bool_to_usize` | inline | (a: value) -> value | 2198 |
| `lean_box` | inline | (n: value) -> raw_object | 362 |
| `lean_box_float` | inline | (v: value) -> owned_res | 3192 |
| `lean_box_float32` | inline | (v: value) -> owned_res | 3202 |
| `lean_box_uint32` | inline | (v: value) -> owned_res | 3150 |
| `lean_box_uint64` | inline | (v: value) -> owned_res | 3172 |
| `lean_box_usize` | inline | (v: value) -> owned_res | 3182 |
| `lean_byte_array_compare` | export | (s1: borrowed_arg, s2: borrowed_arg) -> value | 1354 |
| `lean_byte_array_data` | export | (a: owned_arg) -> owned_res | 1299 |
| `lean_byte_array_dec_lt` | inline | (s1: borrowed_arg, s2: borrowed_arg) -> value | 1355 |
| `lean_byte_array_fget` | inline | (a: borrowed_arg, i: borrowed_arg) -> value | 1323 |
| `lean_byte_array_fset` | inline | (a: owned_arg, i: borrowed_arg, b: value) -> owned_res | 1349 |
| `lean_byte_array_get` | inline | (a: borrowed_arg, i: borrowed_arg) -> value | 1314 |
| `lean_byte_array_hash` | export | (a: borrowed_arg) -> value | 1300 |
| `lean_byte_array_lt` | export | (s1: borrowed_arg, s2: borrowed_arg) -> value | 1353 |
| `lean_byte_array_mk` | export | (a: owned_arg) -> owned_res | 1298 |
| `lean_byte_array_push` | export | (a: owned_arg, b: value) -> owned_res | 1327 |
| `lean_byte_array_set` | inline | (a: owned_arg, i: borrowed_arg, b: value) -> owned_res | 1336 |
| `lean_byte_array_size` | inline | (a: borrowed_arg) -> owned_res | 1307 |
| `lean_byte_array_uget` | inline | (a: borrowed_arg, i: value) -> value | 1310 |
| `lean_byte_array_uset` | inline | (a: owned_arg, i: value, v: value) -> raw_object | 1329 |
| `lean_char_default_value` | inline | (()) -> value | 1434 |
| `lean_closure_arg_cptr` | inline | (o: raw_object) -> raw_object | 973 |
| `lean_closure_arity` | inline | (o: raw_object) -> value | 971 |
| `lean_closure_byte_size` | inline | (o: raw_object) -> value | 992 |
| `lean_closure_data_byte_size` | inline | (o: raw_object) -> value | 996 |
| `lean_closure_fun` | inline | (o: raw_object) -> value | 970 |
| `lean_closure_get` | inline | (o: borrowed_arg, i: value) -> borrowed_res | 984 |
| `lean_closure_num_fixed` | inline | (o: raw_object) -> value | 972 |
| `lean_closure_set` | inline | (o: unique_arg, i: value, a: owned_arg) -> value | 988 |
| `lean_copy_expand_array` | export | (a: owned_arg, expand: value) -> owned_res | 1137 |
| `lean_copy_expand_array_nonlinear` | export | (a: owned_arg, expand: value) -> owned_res | 1140 |
| `lean_copy_sarray` | export | (a: owned_arg, cap: value) -> owned_res | 1266 |
| `lean_copy_sarray_nonlinear` | export | (a: owned_arg, cap: value) -> owned_res | 1269 |
| `lean_copy_string` | export | (s: owned_arg, cap: value) -> owned_res | 1456 |
| `lean_copy_string_nonlinear` | export | (s: owned_arg, cap: value) -> owned_res | 1459 |
| `lean_cstr_to_int` | export | (n: value) -> raw_object | 1897 |
| `lean_cstr_to_nat` | export | (n: value) -> owned_res | 1687 |
| `lean_ctor_get` | inline | (o: borrowed_arg, i: value) -> borrowed_res | 860 |
| `lean_ctor_get_float` | inline | (o: borrowed_arg, offset: value) -> value | 923 |
| `lean_ctor_get_float32` | inline | (o: borrowed_arg, offset: value) -> value | 928 |
| `lean_ctor_get_uint16` | inline | (o: borrowed_arg, offset: value) -> value | 908 |
| `lean_ctor_get_uint32` | inline | (o: borrowed_arg, offset: value) -> value | 913 |
| `lean_ctor_get_uint64` | inline | (o: borrowed_arg, offset: value) -> value | 918 |
| `lean_ctor_get_uint8` | inline | (o: borrowed_arg, offset: value) -> value | 903 |
| `lean_ctor_get_usize` | inline | (o: borrowed_arg, i: value) -> value | 898 |
| `lean_ctor_num_objs` | inline | (o: raw_object) -> value | 838 |
| `lean_ctor_obj_cptr` | inline | (o: raw_object) -> raw_object | 843 |
| `lean_ctor_release` | inline | (o: borrowed_arg, i: value) -> value | 887 |
| `lean_ctor_scalar_cptr` | inline | (o: raw_object) -> value | 848 |
| `lean_ctor_set` | inline | (o: borrowed_arg, i: value, v: owned_arg) -> value | 877 |
| `lean_ctor_set_float` | inline | (o: borrowed_arg, offset: value, v: value) -> value | 958 |
| `lean_ctor_set_float32` | inline | (o: borrowed_arg, offset: value, v: value) -> value | 963 |
| `lean_ctor_set_tag` | inline | (o: borrowed_arg, new_tag: value) -> value | 882 |
| `lean_ctor_set_uint16` | inline | (o: borrowed_arg, offset: value, v: value) -> value | 943 |
| `lean_ctor_set_uint32` | inline | (o: borrowed_arg, offset: value, v: value) -> value | 948 |
| `lean_ctor_set_uint64` | inline | (o: borrowed_arg, offset: value, v: value) -> value | 953 |
| `lean_ctor_set_uint8` | inline | (o: borrowed_arg, offset: value, v: value) -> value | 938 |
| `lean_ctor_set_usize` | inline | (o: borrowed_arg, i: value, v: value) -> value | 933 |
| `lean_dbg_sleep` | export | (ms: value, fn: owned_arg) -> raw_object | 3215 |
| `lean_dbg_trace` | export | (s: owned_arg, fn: owned_arg) -> raw_object | 3214 |
| `lean_dbg_trace_if_shared` | export | (s: borrowed_arg, a: owned_arg) -> raw_object | 3216 |
| `lean_dec` | inline | (o: raw_object) -> value | 743 |
| `lean_dec_ref` | inline | (o: raw_object) -> value | 734 |
| `lean_dec_ref_cold` | export | (o: raw_object) -> value | 731 |
| `lean_dec_ref_known` | inline | (o: raw_object, objs: value) -> value | 865 |
| `lean_decode_io_error` | export | (errnum: value, fname: borrowed_arg) -> owned_res | 3220 |
| `lean_decode_uv_error` | export | (errnum: value, fname: borrowed_arg) -> owned_res | 3221 |
| `lean_del_object` | inline | (o: raw_object) -> value | 604 |
| `lean_ensure_exclusive_array` | inline | (a: owned_arg) -> owned_res | 1142 |
| `lean_expr_data` | inline | (expr: owned_arg) -> value | 3649 |
| `lean_finalize_task_manager` | export | (()) -> value | 1604 |
| `lean_float32_add` | inline | (a: value, b: value) -> value | 3534 |
| `lean_float32_beq` | inline | (a: value, b: value) -> value | 3539 |
| `lean_float32_decLe` | inline | (a: value, b: value) -> value | 3540 |
| `lean_float32_decLt` | inline | (a: value, b: value) -> value | 3541 |
| `lean_float32_div` | inline | (a: value, b: value) -> value | 3537 |
| `lean_float32_frexp` | export | (a: value) -> owned_res | 3146 |
| `lean_float32_isfinite` | export | (a: value) -> value | 3144 |
| `lean_float32_isinf` | export | (a: value) -> value | 3145 |
| `lean_float32_isnan` | export | (a: value) -> value | 3143 |
| `lean_float32_maximum` | inline | (a: value, b: value) -> value | 3598 |
| `lean_float32_maximum_number` | inline | (a: value, b: value) -> value | 3617 |
| `lean_float32_minimum` | inline | (a: value, b: value) -> value | 3556 |
| `lean_float32_minimum_number` | inline | (a: value, b: value) -> value | 3575 |
| `lean_float32_mul` | inline | (a: value, b: value) -> value | 3536 |
| `lean_float32_negate` | inline | (a: value) -> value | 3538 |
| `lean_float32_of_bits` | export | (u: value) -> value | 3532 |
| `lean_float32_once` | inline | (loc: value, tok: value, value) -> value | 3793 |
| `lean_float32_once_cold` | export | (loc: value, tok: value, value) -> value | 3791 |
| `lean_float32_scaleb` | export | (a: value, b: borrowed_arg) -> value | 3142 |
| `lean_float32_sub` | inline | (a: value, b: value) -> value | 3535 |
| `lean_float32_to_bits` | export | (d: value) -> value | 3533 |
| `lean_float32_to_float` | inline | (a: value) -> value | 3554 |
| `lean_float32_to_int16` | inline | (a: value) -> value | 3501 |
| `lean_float32_to_int32` | inline | (a: value) -> value | 3507 |
| `lean_float32_to_int64` | inline | (a: value) -> value | 3513 |
| `lean_float32_to_int8` | inline | (a: value) -> value | 3495 |
| `lean_float32_to_isize` | inline | (a: value) -> value | 3519 |
| `lean_float32_to_string` | export | (a: value) -> owned_res | 3141 |
| `lean_float32_to_uint16` | inline | (a: value) -> value | 3480 |
| `lean_float32_to_uint32` | inline | (a: value) -> value | 3483 |
| `lean_float32_to_uint64` | inline | (a: value) -> value | 3486 |
| `lean_float32_to_uint8` | inline | (a: value) -> value | 3477 |
| `lean_float32_to_usize` | inline | (a: value) -> value | 3489 |
| `lean_float_add` | inline | (a: value, b: value) -> value | 3373 |
| `lean_float_array_cptr` | inline | (a: borrowed_arg) -> value | 1371 |
| `lean_float_array_data` | export | (a: owned_arg) -> owned_res | 1360 |
| `lean_float_array_fget` | inline | (a: borrowed_arg, i: borrowed_arg) -> value | 1379 |
| `lean_float_array_fset` | inline | (a: owned_arg, i: borrowed_arg, d: value) -> owned_res | 1402 |
| `lean_float_array_get` | inline | (a: borrowed_arg, i: borrowed_arg) -> value | 1383 |
| `lean_float_array_mk` | export | (a: owned_arg) -> owned_res | 1359 |
| `lean_float_array_push` | export | (a: owned_arg, d: value) -> owned_res | 1393 |
| `lean_float_array_set` | inline | (a: owned_arg, i: borrowed_arg, d: value) -> owned_res | 1406 |
| `lean_float_array_size` | inline | (a: borrowed_arg) -> owned_res | 1367 |
| `lean_float_array_uget` | inline | (a: borrowed_arg, i: value) -> value | 1375 |
| `lean_float_array_uset` | inline | (a: owned_arg, i: value, d: value) -> owned_res | 1395 |
| `lean_float_beq` | inline | (a: value, b: value) -> value | 3378 |
| `lean_float_decLe` | inline | (a: value, b: value) -> value | 3379 |
| `lean_float_decLt` | inline | (a: value, b: value) -> value | 3380 |
| `lean_float_div` | inline | (a: value, b: value) -> value | 3376 |
| `lean_float_frexp` | export | (a: value) -> owned_res | 3137 |
| `lean_float_isfinite` | export | (a: value) -> value | 3135 |
| `lean_float_isinf` | export | (a: value) -> value | 3136 |
| `lean_float_isnan` | export | (a: value) -> value | 3134 |
| `lean_float_maximum` | inline | (a: value, b: value) -> value | 3434 |
| `lean_float_maximum_number` | inline | (a: value, b: value) -> value | 3453 |
| `lean_float_minimum` | inline | (a: value, b: value) -> value | 3392 |
| `lean_float_minimum_number` | inline | (a: value, b: value) -> value | 3411 |
| `lean_float_mul` | inline | (a: value, b: value) -> value | 3375 |
| `lean_float_negate` | inline | (a: value) -> value | 3377 |
| `lean_float_of_bits` | export | (u: value) -> value | 3371 |
| `lean_float_once` | inline | (loc: value, tok: value, value) -> value | 3802 |
| `lean_float_once_cold` | export | (loc: value, tok: value, value) -> value | 3800 |
| `lean_float_scaleb` | export | (a: value, b: borrowed_arg) -> value | 3133 |
| `lean_float_sub` | inline | (a: value, b: value) -> value | 3374 |
| `lean_float_to_bits` | export | (d: value) -> value | 3372 |
| `lean_float_to_float32` | inline | (a: value) -> value | 3553 |
| `lean_float_to_int16` | inline | (a: value) -> value | 3340 |
| `lean_float_to_int32` | inline | (a: value) -> value | 3346 |
| `lean_float_to_int64` | inline | (a: value) -> value | 3352 |
| `lean_float_to_int8` | inline | (a: value) -> value | 3334 |
| `lean_float_to_isize` | inline | (a: value) -> value | 3358 |
| `lean_float_to_string` | export | (a: value) -> owned_res | 3132 |
| `lean_float_to_uint16` | inline | (a: value) -> value | 3319 |
| `lean_float_to_uint32` | inline | (a: value) -> value | 3322 |
| `lean_float_to_uint64` | inline | (a: value) -> value | 3325 |
| `lean_float_to_uint8` | inline | (a: value) -> value | 3316 |
| `lean_float_to_usize` | inline | (a: value) -> value | 3328 |
| `lean_free_object` | export | (o: raw_object) -> value | 601 |
| `lean_free_small_object` | inline | (o: raw_object) -> value | 589 |
| `lean_get_external_class` | inline | (o: raw_object) -> value | 1649 |
| `lean_get_external_data` | inline | (o: raw_object) -> value | 1653 |
| `lean_get_max_ctor_num_objs` | inline | (_unit: owned_arg) -> owned_res | 3660 |
| `lean_get_max_ctor_scalars_size` | inline | (_unit: owned_arg) -> owned_res | 3664 |
| `lean_get_max_ctor_tag` | inline | (_unit: owned_arg) -> owned_res | 3672 |
| `lean_get_rc_mt_addr` | inline | (o: raw_object) -> value | 648 |
| `lean_get_slot_idx` | inline | (sz: value) -> value | 497 |
| `lean_get_usize_size` | inline | (_unit: owned_arg) -> owned_res | 3668 |
| `lean_has_rc` | inline | (o: raw_object) -> value | 644 |
| `lean_hashmap_mk_idx` | inline | (sz: owned_arg, hash: value) -> value | 3641 |
| `lean_hashset_mk_idx` | inline | (sz: owned_arg, hash: value) -> value | 3645 |
| `lean_inc` | inline | (o: raw_object) -> value | 741 |
| `lean_inc_heartbeat` | export | (()) -> value | 503 |
| `lean_inc_n` | inline | (o: raw_object, n: value) -> value | 742 |
| `lean_inc_ref` | inline | (o: raw_object) -> value | 727 |
| `lean_inc_ref_huge_n` | export | (o: raw_object, n: value) -> value | 704 |
| `lean_inc_ref_n` | inline | (o: raw_object, n: value) -> value | 707 |
| `lean_init_task_manager` | export | (()) -> value | 1602 |
| `lean_init_task_manager_using` | export | (num_workers: value) -> value | 1603 |
| `lean_int16_abs` | inline | (a: value) -> value | 2672 |
| `lean_int16_add` | inline | (a1: value, a2: value) -> value | 2600 |
| `lean_int16_complement` | inline | (a: value) -> value | 2666 |
| `lean_int16_dec_eq` | inline | (a1: value, a2: value) -> value | 2677 |
| `lean_int16_dec_le` | inline | (a1: value, a2: value) -> value | 2691 |
| `lean_int16_dec_lt` | inline | (a1: value, a2: value) -> value | 2684 |
| `lean_int16_div` | inline | (a1: value, a2: value) -> value | 2615 |
| `lean_int16_land` | inline | (a1: value, a2: value) -> value | 2631 |
| `lean_int16_lor` | inline | (a1: value, a2: value) -> value | 2638 |
| `lean_int16_mod` | inline | (a1: value, a2: value) -> value | 2623 |
| `lean_int16_mul` | inline | (a1: value, a2: value) -> value | 2610 |
| `lean_int16_neg` | inline | (a: value) -> value | 2595 |
| `lean_int16_of_big_int` | export | (a: borrowed_arg) -> value | 2565 |
| `lean_int16_of_int` | inline | (a: borrowed_arg) -> value | 2566 |
| `lean_int16_of_nat` | inline | (a: borrowed_arg) -> value | 2578 |
| `lean_int16_shift_left` | inline | (a1: value, a2: value) -> value | 2659 |
| `lean_int16_shift_right` | inline | (a1: value, a2: value) -> value | 2652 |
| `lean_int16_sub` | inline | (a1: value, a2: value) -> value | 2605 |
| `lean_int16_to_float` | inline | (a: value) -> value | 3387 |
| `lean_int16_to_float32` | inline | (a: value) -> value | 3548 |
| `lean_int16_to_int` | inline | (a: value) -> owned_res | 2590 |
| `lean_int16_to_int32` | inline | (a: value) -> value | 2700 |
| `lean_int16_to_int64` | inline | (a: value) -> value | 2701 |
| `lean_int16_to_int8` | inline | (a: value) -> value | 2699 |
| `lean_int16_to_isize` | inline | (a: value) -> value | 2702 |
| `lean_int16_xor` | inline | (a1: value, a2: value) -> value | 2645 |
| `lean_int32_abs` | inline | (a: value) -> value | 2812 |
| `lean_int32_add` | inline | (a1: value, a2: value) -> value | 2740 |
| `lean_int32_complement` | inline | (a: value) -> value | 2806 |
| `lean_int32_dec_eq` | inline | (a1: value, a2: value) -> value | 2817 |
| `lean_int32_dec_le` | inline | (a1: value, a2: value) -> value | 2831 |
| `lean_int32_dec_lt` | inline | (a1: value, a2: value) -> value | 2824 |
| `lean_int32_div` | inline | (a1: value, a2: value) -> value | 2755 |
| `lean_int32_land` | inline | (a1: value, a2: value) -> value | 2771 |
| `lean_int32_lor` | inline | (a1: value, a2: value) -> value | 2778 |
| `lean_int32_mod` | inline | (a1: value, a2: value) -> value | 2763 |
| `lean_int32_mul` | inline | (a1: value, a2: value) -> value | 2750 |
| `lean_int32_neg` | inline | (a: value) -> value | 2735 |
| `lean_int32_of_big_int` | export | (a: borrowed_arg) -> value | 2705 |
| `lean_int32_of_int` | inline | (a: borrowed_arg) -> value | 2706 |
| `lean_int32_of_nat` | inline | (a: borrowed_arg) -> value | 2718 |
| `lean_int32_shift_left` | inline | (a1: value, a2: value) -> value | 2799 |
| `lean_int32_shift_right` | inline | (a1: value, a2: value) -> value | 2792 |
| `lean_int32_sub` | inline | (a1: value, a2: value) -> value | 2745 |
| `lean_int32_to_float` | inline | (a: value) -> value | 3388 |
| `lean_int32_to_float32` | inline | (a: value) -> value | 3549 |
| `lean_int32_to_int` | inline | (a: value) -> owned_res | 2730 |
| `lean_int32_to_int16` | inline | (a: value) -> value | 2840 |
| `lean_int32_to_int64` | inline | (a: value) -> value | 2841 |
| `lean_int32_to_int8` | inline | (a: value) -> value | 2839 |
| `lean_int32_to_isize` | inline | (a: value) -> value | 2842 |
| `lean_int32_xor` | inline | (a1: value, a2: value) -> value | 2785 |
| `lean_int64_abs` | inline | (a: value) -> value | 2954 |
| `lean_int64_add` | inline | (a1: value, a2: value) -> value | 2880 |
| `lean_int64_complement` | inline | (a: value) -> value | 2948 |
| `lean_int64_dec_eq` | inline | (a1: value, a2: value) -> value | 2959 |
| `lean_int64_dec_le` | inline | (a1: value, a2: value) -> value | 2973 |
| `lean_int64_dec_lt` | inline | (a1: value, a2: value) -> value | 2966 |
| `lean_int64_div` | inline | (a1: value, a2: value) -> value | 2895 |
| `lean_int64_land` | inline | (a1: value, a2: value) -> value | 2913 |
| `lean_int64_lor` | inline | (a1: value, a2: value) -> value | 2920 |
| `lean_int64_mod` | inline | (a1: value, a2: value) -> value | 2904 |
| `lean_int64_mul` | inline | (a1: value, a2: value) -> value | 2890 |
| `lean_int64_neg` | inline | (a: value) -> value | 2875 |
| `lean_int64_of_big_int` | export | (a: borrowed_arg) -> value | 2845 |
| `lean_int64_of_int` | inline | (a: borrowed_arg) -> value | 2846 |
| `lean_int64_of_nat` | inline | (a: borrowed_arg) -> value | 2858 |
| `lean_int64_shift_left` | inline | (a1: value, a2: value) -> value | 2941 |
| `lean_int64_shift_right` | inline | (a1: value, a2: value) -> value | 2934 |
| `lean_int64_sub` | inline | (a1: value, a2: value) -> value | 2885 |
| `lean_int64_to_float` | inline | (a: value) -> value | 3389 |
| `lean_int64_to_float32` | inline | (a: value) -> value | 3550 |
| `lean_int64_to_int` | inline | (n: value) -> owned_res | 1911 |
| `lean_int64_to_int16` | inline | (a: value) -> value | 2982 |
| `lean_int64_to_int32` | inline | (a: value) -> value | 2983 |
| `lean_int64_to_int8` | inline | (a: value) -> value | 2981 |
| `lean_int64_to_int_sint` | inline | (a: value) -> owned_res | 2870 |
| `lean_int64_to_isize` | inline | (a: value) -> value | 2984 |
| `lean_int64_xor` | inline | (a1: value, a2: value) -> value | 2927 |
| `lean_int8_abs` | inline | (a: value) -> value | 2531 |
| `lean_int8_add` | inline | (a1: value, a2: value) -> value | 2459 |
| `lean_int8_complement` | inline | (a: value) -> value | 2525 |
| `lean_int8_dec_eq` | inline | (a1: value, a2: value) -> value | 2536 |
| `lean_int8_dec_le` | inline | (a1: value, a2: value) -> value | 2550 |
| `lean_int8_dec_lt` | inline | (a1: value, a2: value) -> value | 2543 |
| `lean_int8_div` | inline | (a1: value, a2: value) -> value | 2474 |
| `lean_int8_land` | inline | (a1: value, a2: value) -> value | 2490 |
| `lean_int8_lor` | inline | (a1: value, a2: value) -> value | 2497 |
| `lean_int8_mod` | inline | (a1: value, a2: value) -> value | 2482 |
| `lean_int8_mul` | inline | (a1: value, a2: value) -> value | 2469 |
| `lean_int8_neg` | inline | (a: value) -> value | 2454 |
| `lean_int8_of_big_int` | export | (a: borrowed_arg) -> value | 2424 |
| `lean_int8_of_int` | inline | (a: borrowed_arg) -> value | 2425 |
| `lean_int8_of_nat` | inline | (a: borrowed_arg) -> value | 2437 |
| `lean_int8_shift_left` | inline | (a1: value, a2: value) -> value | 2518 |
| `lean_int8_shift_right` | inline | (a1: value, a2: value) -> value | 2511 |
| `lean_int8_sub` | inline | (a1: value, a2: value) -> value | 2464 |
| `lean_int8_to_float` | inline | (a: value) -> value | 3386 |
| `lean_int8_to_float32` | inline | (a: value) -> value | 3547 |
| `lean_int8_to_int` | inline | (a: value) -> owned_res | 2449 |
| `lean_int8_to_int16` | inline | (a: value) -> value | 2558 |
| `lean_int8_to_int32` | inline | (a: value) -> value | 2559 |
| `lean_int8_to_int64` | inline | (a: value) -> value | 2560 |
| `lean_int8_to_isize` | inline | (a: value) -> value | 2561 |
| `lean_int8_xor` | inline | (a1: value, a2: value) -> value | 2504 |
| `lean_int_add` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 1961 |
| `lean_int_big_add` | export | (a1: raw_object, a2: raw_object) -> raw_object | 1884 |
| `lean_int_big_div` | export | (a1: raw_object, a2: raw_object) -> raw_object | 1887 |
| `lean_int_big_div_exact` | export | (a1: raw_object, a2: raw_object) -> raw_object | 1888 |
| `lean_int_big_ediv` | export | (a1: raw_object, a2: raw_object) -> raw_object | 1890 |
| `lean_int_big_emod` | export | (a1: raw_object, a2: raw_object) -> raw_object | 1891 |
| `lean_int_big_eq` | export | (a1: raw_object, a2: raw_object) -> value | 1892 |
| `lean_int_big_le` | export | (a1: raw_object, a2: raw_object) -> value | 1893 |
| `lean_int_big_lt` | export | (a1: raw_object, a2: raw_object) -> value | 1894 |
| `lean_int_big_mod` | export | (a1: raw_object, a2: raw_object) -> raw_object | 1889 |
| `lean_int_big_mul` | export | (a1: raw_object, a2: raw_object) -> raw_object | 1886 |
| `lean_int_big_neg` | export | (a: raw_object) -> raw_object | 1883 |
| `lean_int_big_nonneg` | export | (a: raw_object) -> value | 1895 |
| `lean_int_big_sub` | export | (a1: raw_object, a2: raw_object) -> raw_object | 1885 |
| `lean_int_dec_eq` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> value | 2179 |
| `lean_int_dec_le` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> value | 2181 |
| `lean_int_dec_lt` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> value | 2183 |
| `lean_int_dec_nonneg` | inline | (a: borrowed_arg) -> value | 2185 |
| `lean_int_div` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 1985 |
| `lean_int_div_exact` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 2009 |
| `lean_int_ediv` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 2066 |
| `lean_int_emod` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 2100 |
| `lean_int_eq` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> value | 2132 |
| `lean_int_le` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> value | 2144 |
| `lean_int_lt` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> value | 2152 |
| `lean_int_mod` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 2033 |
| `lean_int_mul` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 1977 |
| `lean_int_ne` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> value | 2140 |
| `lean_int_neg` | inline | (a: borrowed_arg) -> owned_res | 1946 |
| `lean_int_neg_succ_of_nat` | inline | (a: owned_arg) -> owned_res | 1954 |
| `lean_int_sub` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 1969 |
| `lean_int_to_int` | inline | (n: value) -> owned_res | 1902 |
| `lean_int_to_nat` | inline | (a: owned_arg) -> owned_res | 2161 |
| `lean_internal_add_rc` | inline | (o: raw_object, add: value) -> value | 403 |
| `lean_internal_get_rc` | inline | (o: raw_object) -> value | 379 |
| `lean_internal_is_stage0` | inline | (_unit: owned_arg) -> value | 3708 |
| `lean_internal_panic` | export | (msg: value) -> value | 439 |
| `lean_internal_panic_out_of_memory` | export | (()) -> value | 440 |
| `lean_internal_panic_overflow` | export | (()) -> value | 443 |
| `lean_internal_panic_rc_overflow` | export | (()) -> value | 442 |
| `lean_internal_panic_unreachable` | export | (()) -> value | 441 |
| `lean_internal_set_rc` | inline | (o: raw_object, rc: value) -> value | 391 |
| `lean_internal_sub_rc` | inline | (o: raw_object, sub: value) -> value | 419 |
| `lean_io_cancel_core` | export | (t: borrowed_arg) -> value | 1629 |
| `lean_io_check_canceled_core` | export | (()) -> value | 1627 |
| `lean_io_get_task_state_core` | export | (t: borrowed_arg) -> value | 1635 |
| `lean_io_mark_end_initialization` | export | (()) -> value | 3244 |
| `lean_io_mk_world` | inline | (()) -> owned_res | 3223 |
| `lean_io_result_get_error` | inline | (r: borrowed_arg) -> borrowed_res | 3233 |
| `lean_io_result_get_value` | inline | (r: borrowed_arg) -> borrowed_res | 3232 |
| `lean_io_result_is_error` | inline | (r: borrowed_arg) -> value | 3231 |
| `lean_io_result_is_ok` | inline | (r: borrowed_arg) -> value | 3230 |
| `lean_io_result_mk_error` | inline | (e: owned_arg) -> owned_res | 3250 |
| `lean_io_result_mk_ok` | inline | (a: owned_arg) -> owned_res | 3245 |
| `lean_io_result_show_error` | export | (r: borrowed_arg) -> value | 3243 |
| `lean_io_result_take_value` | inline | (r: owned_arg) -> owned_res | 3235 |
| `lean_io_wait_any_core` | export | (task_list: borrowed_arg) -> borrowed_res | 1637 |
| `lean_is_array` | inline | (o: raw_object) -> value | 747 |
| `lean_is_big_object_tag` | inline | (tag: value) -> value | 131 |
| `lean_is_closure` | inline | (o: raw_object) -> value | 746 |
| `lean_is_ctor` | inline | (o: raw_object) -> value | 745 |
| `lean_is_exclusive` | inline | (o: raw_object) -> value | 776 |
| `lean_is_exclusive_obj` | inline | (o: raw_object) -> value | 784 |
| `lean_is_external` | inline | (o: raw_object) -> value | 754 |
| `lean_is_marked_linear_core` | inline | (o: borrowed_arg) -> value | 796 |
| `lean_is_mpz` | inline | (o: raw_object) -> value | 750 |
| `lean_is_mt` | inline | (o: raw_object) -> value | 631 |
| `lean_is_never_freed` | inline | (o: raw_object) -> value | 679 |
| `lean_is_persistent` | inline | (o: raw_object) -> value | 640 |
| `lean_is_promise` | inline | (o: raw_object) -> value | 753 |
| `lean_is_ref` | inline | (o: raw_object) -> value | 755 |
| `lean_is_sarray` | inline | (o: raw_object) -> value | 748 |
| `lean_is_scalar` | inline | (o: raw_object) -> value | 361 |
| `lean_is_shared` | inline | (o: raw_object) -> value | 788 |
| `lean_is_st` | inline | (o: raw_object) -> value | 635 |
| `lean_is_string` | inline | (o: raw_object) -> value | 749 |
| `lean_is_task` | inline | (o: raw_object) -> value | 752 |
| `lean_is_thunk` | inline | (o: raw_object) -> value | 751 |
| `lean_is_unstuck_mt` | inline | (o: raw_object) -> value | 671 |
| `lean_isize_abs` | inline | (a: value) -> value | 3098 |
| `lean_isize_add` | inline | (a1: value, a2: value) -> value | 3022 |
| `lean_isize_complement` | inline | (a: value) -> value | 3092 |
| `lean_isize_dec_eq` | inline | (a1: value, a2: value) -> value | 3103 |
| `lean_isize_dec_le` | inline | (a1: value, a2: value) -> value | 3117 |
| `lean_isize_dec_lt` | inline | (a1: value, a2: value) -> value | 3110 |
| `lean_isize_div` | inline | (a1: value, a2: value) -> value | 3037 |
| `lean_isize_land` | inline | (a1: value, a2: value) -> value | 3055 |
| `lean_isize_lor` | inline | (a1: value, a2: value) -> value | 3062 |
| `lean_isize_mod` | inline | (a1: value, a2: value) -> value | 3046 |
| `lean_isize_mul` | inline | (a1: value, a2: value) -> value | 3032 |
| `lean_isize_neg` | inline | (a: value) -> value | 3017 |
| `lean_isize_of_big_int` | export | (a: borrowed_arg) -> value | 2987 |
| `lean_isize_of_int` | inline | (a: borrowed_arg) -> value | 2988 |
| `lean_isize_of_nat` | inline | (a: borrowed_arg) -> value | 3000 |
| `lean_isize_shift_left` | inline | (a1: value, a2: value) -> value | 3084 |
| `lean_isize_shift_right` | inline | (a1: value, a2: value) -> value | 3076 |
| `lean_isize_sub` | inline | (a1: value, a2: value) -> value | 3027 |
| `lean_isize_to_float` | inline | (a: value) -> value | 3390 |
| `lean_isize_to_float32` | inline | (a: value) -> value | 3551 |
| `lean_isize_to_int` | inline | (a: value) -> owned_res | 3012 |
| `lean_isize_to_int16` | inline | (a: value) -> value | 3126 |
| `lean_isize_to_int32` | inline | (a: value) -> value | 3127 |
| `lean_isize_to_int64` | inline | (a: value) -> value | 3128 |
| `lean_isize_to_int8` | inline | (a: value) -> value | 3125 |
| `lean_isize_xor` | inline | (a1: value, a2: value) -> value | 3069 |
| `lean_manual_get_root` | inline | (_unit: owned_arg) -> owned_res | 3716 |
| `lean_mark_linear_core` | inline | (o: unique_arg) -> value | 801 |
| `lean_mark_mt` | export | (o: raw_object) -> value | 806 |
| `lean_mark_persistent` | export | (o: raw_object) -> value | 807 |
| `lean_mk_array` | export | (n: owned_arg, v: owned_arg) -> raw_object | 1216 |
| `lean_mk_ascii_string_unchecked` | export | (s: value) -> owned_res | 1438 |
| `lean_mk_empty_array` | inline | (()) -> raw_object | 1079 |
| `lean_mk_empty_array_with_capacity` | inline | (capacity: borrowed_arg) -> raw_object | 1083 |
| `lean_mk_empty_byte_array` | inline | (capacity: borrowed_arg) -> owned_res | 1302 |
| `lean_mk_empty_float_array` | inline | (capacity: borrowed_arg) -> owned_res | 1362 |
| `lean_mk_io_error_already_exists` | export | (value, owned_arg) -> owned_res | 3256 |
| `lean_mk_io_error_already_exists_file` | export | (owned_arg, value, owned_arg) -> owned_res | 3257 |
| `lean_mk_io_error_eof` | export | (owned_arg) -> owned_res | 3258 |
| `lean_mk_io_error_hardware_fault` | export | (value, owned_arg) -> owned_res | 3259 |
| `lean_mk_io_error_illegal_operation` | export | (value, owned_arg) -> owned_res | 3260 |
| `lean_mk_io_error_inappropriate_type` | export | (value, owned_arg) -> owned_res | 3261 |
| `lean_mk_io_error_inappropriate_type_file` | export | (owned_arg, value, owned_arg) -> owned_res | 3262 |
| `lean_mk_io_error_interrupted` | export | (owned_arg, value, owned_arg) -> owned_res | 3263 |
| `lean_mk_io_error_invalid_argument` | export | (value, owned_arg) -> owned_res | 3264 |
| `lean_mk_io_error_invalid_argument_file` | export | (owned_arg, value, owned_arg) -> owned_res | 3265 |
| `lean_mk_io_error_no_file_or_directory` | export | (owned_arg, value, owned_arg) -> owned_res | 3266 |
| `lean_mk_io_error_no_such_thing` | export | (value, owned_arg) -> owned_res | 3267 |
| `lean_mk_io_error_no_such_thing_file` | export | (owned_arg, value, owned_arg) -> owned_res | 3268 |
| `lean_mk_io_error_other_error` | export | (value, owned_arg) -> owned_res | 3269 |
| `lean_mk_io_error_permission_denied` | export | (value, owned_arg) -> owned_res | 3270 |
| `lean_mk_io_error_permission_denied_file` | export | (owned_arg, value, owned_arg) -> owned_res | 3271 |
| `lean_mk_io_error_protocol_error` | export | (value, owned_arg) -> owned_res | 3272 |
| `lean_mk_io_error_resource_busy` | export | (value, owned_arg) -> owned_res | 3273 |
| `lean_mk_io_error_resource_exhausted` | export | (value, owned_arg) -> owned_res | 3274 |
| `lean_mk_io_error_resource_exhausted_file` | export | (owned_arg, value, owned_arg) -> owned_res | 3275 |
| `lean_mk_io_error_resource_vanished` | export | (value, owned_arg) -> owned_res | 3276 |
| `lean_mk_io_error_time_expired` | export | (value, owned_arg) -> owned_res | 3277 |
| `lean_mk_io_error_unsatisfied_constraints` | export | (value, owned_arg) -> owned_res | 3278 |
| `lean_mk_io_error_unsupported_operation` | export | (value, owned_arg) -> owned_res | 3279 |
| `lean_mk_io_user_error` | export | (str: owned_arg) -> owned_res | 3280 |
| `lean_mk_string` | export | (s: value) -> owned_res | 1439 |
| `lean_mk_string_from_bytes` | export | (s: value, sz: value) -> owned_res | 1436 |
| `lean_mk_string_from_bytes_unchecked` | export | (s: value, sz: value) -> owned_res | 1437 |
| `lean_mk_string_unchecked` | export | (s: value, sz: value, len: value) -> owned_res | 1435 |
| `lean_mk_thunk` | inline | (c: owned_arg) -> owned_res | 1568 |
| `lean_name_eq` | export | (n1: borrowed_arg, n2: borrowed_arg) -> value | 3294 |
| `lean_name_hash` | inline | (n: borrowed_arg) -> value | 3301 |
| `lean_name_hash_ptr` | inline | (n: borrowed_arg) -> value | 3296 |
| `lean_nat_abs` | inline | (i: borrowed_arg) -> owned_res | 2170 |
| `lean_nat_add` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 1713 |
| `lean_nat_big_add` | export | (a1: raw_object, a2: raw_object) -> raw_object | 1673 |
| `lean_nat_big_div` | export | (a1: raw_object, a2: raw_object) -> raw_object | 1677 |
| `lean_nat_big_div_exact` | export | (a1: raw_object, a2: raw_object) -> raw_object | 1678 |
| `lean_nat_big_eq` | export | (a1: raw_object, a2: raw_object) -> value | 1680 |
| `lean_nat_big_land` | export | (a1: raw_object, a2: raw_object) -> raw_object | 1683 |
| `lean_nat_big_le` | export | (a1: raw_object, a2: raw_object) -> value | 1681 |
| `lean_nat_big_lor` | export | (a1: raw_object, a2: raw_object) -> raw_object | 1684 |
| `lean_nat_big_lt` | export | (a1: raw_object, a2: raw_object) -> value | 1682 |
| `lean_nat_big_mod` | export | (a1: raw_object, a2: raw_object) -> raw_object | 1679 |
| `lean_nat_big_mul` | export | (a1: raw_object, a2: raw_object) -> raw_object | 1675 |
| `lean_nat_big_shiftr` | export | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 1860 |
| `lean_nat_big_sub` | export | (a1: raw_object, a2: raw_object) -> raw_object | 1674 |
| `lean_nat_big_succ` | export | (a: raw_object) -> raw_object | 1672 |
| `lean_nat_big_xor` | export | (a1: raw_object, a2: raw_object) -> raw_object | 1685 |
| `lean_nat_dec_eq` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> value | 1799 |
| `lean_nat_dec_le` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> value | 1817 |
| `lean_nat_dec_lt` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> value | 1831 |
| `lean_nat_div` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 1749 |
| `lean_nat_div_exact` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 1763 |
| `lean_nat_eq` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> value | 1789 |
| `lean_nat_gcd` | export | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 1863 |
| `lean_nat_land` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 1835 |
| `lean_nat_le` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> value | 1807 |
| `lean_nat_log2` | export | (a: borrowed_arg) -> owned_res | 1864 |
| `lean_nat_lor` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 1843 |
| `lean_nat_lt` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> value | 1821 |
| `lean_nat_lxor` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 1851 |
| `lean_nat_mod` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 1776 |
| `lean_nat_mul` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 1733 |
| `lean_nat_ne` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> value | 1803 |
| `lean_nat_overflow_mul` | export | (a1: value, a2: value) -> raw_object | 1676 |
| `lean_nat_pow` | export | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 1861 |
| `lean_nat_powmod` | export | (b: borrowed_arg, e: borrowed_arg, m: borrowed_arg) -> owned_res | 1862 |
| `lean_nat_pred` | inline | (n: borrowed_arg) -> owned_res | 3712 |
| `lean_nat_shiftl` | export | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 1859 |
| `lean_nat_shiftr` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 1868 |
| `lean_nat_size_in_bytes` | export | (a: borrowed_arg) -> value | 1866 |
| `lean_nat_sub` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> owned_res | 1720 |
| `lean_nat_succ` | inline | (a: borrowed_arg) -> owned_res | 1706 |
| `lean_nat_to_int` | inline | (a: owned_arg) -> owned_res | 1934 |
| `lean_notify_assert` | export | (fileName: value, line: value, condition: value) -> value | 87 |
| `lean_obj_once` | inline | (loc: raw_object, tok: value, raw_object) -> raw_object | 3739 |
| `lean_obj_once_cold` | export | (loc: raw_object, tok: value, raw_object) -> raw_object | 3737 |
| `lean_obj_tag` | inline | (o: raw_object) -> value | 757 |
| `lean_obj_tag_nat` | inline | (o: borrowed_arg) -> raw_object | 761 |
| `lean_object_byte_size` | export | (o: raw_object) -> value | 622 |
| `lean_object_data_byte_size` | export | (o: raw_object) -> value | 629 |
| `lean_panic` | export | (msg: value, force_stderr: value) -> value | 435 |
| `lean_panic_fn` | export | (default_val: raw_object, msg: raw_object) -> raw_object | 436 |
| `lean_panic_fn_borrowed` | export | (default_val: borrowed_arg, msg: raw_object) -> raw_object | 437 |
| `lean_ptr_addr` | inline | (a: borrowed_arg) -> value | 3291 |
| `lean_ptr_other` | inline | (o: raw_object) -> value | 614 |
| `lean_ptr_tag` | inline | (o: raw_object) -> value | 610 |
| `lean_register_external_class` | export | (value, value) -> value | 352 |
| `lean_run_main` | export | (raw_object, argc: value, argv: value) -> raw_object | 3809 |
| `lean_runtime_hold` | inline | (a: borrowed_arg) -> owned_res | 3720 |
| `lean_sarray_byte_size` | inline | (o: raw_object) -> value | 1244 |
| `lean_sarray_capacity` | inline | (o: raw_object) -> value | 1243 |
| `lean_sarray_cptr` | inline | (o: raw_object) -> value | 1256 |
| `lean_sarray_data_byte_size` | inline | (o: raw_object) -> value | 1248 |
| `lean_sarray_dec_eq` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> value | 1292 |
| `lean_sarray_elem_size` | inline | (o: raw_object) -> value | 1239 |
| `lean_sarray_ensure_exclusive` | inline | (a: owned_arg) -> owned_res | 1271 |
| `lean_sarray_eq` | inline | (a1: borrowed_arg, a2: borrowed_arg) -> value | 1288 |
| `lean_sarray_eq_cold` | export | (a1: borrowed_arg, a2: borrowed_arg) -> value | 1287 |
| `lean_sarray_is_marked_linear` | inline | (o: borrowed_arg) -> value | 1257 |
| `lean_sarray_mark_linear` | inline | (a: owned_arg) -> owned_res | 1276 |
| `lean_sarray_mark_linear_core` | inline | (o: unique_arg) -> value | 1261 |
| `lean_sarray_propagate_mark` | inline | (src: borrowed_arg, dst: owned_arg) -> owned_res | 1282 |
| `lean_sarray_set_size` | inline | (o: unique_arg, sz: value) -> value | 1251 |
| `lean_sarray_size` | inline | (o: borrowed_arg) -> value | 1247 |
| `lean_scalar_to_int` | inline | (a: borrowed_arg) -> value | 1926 |
| `lean_scalar_to_int64` | inline | (a: borrowed_arg) -> value | 1918 |
| `lean_set_exit_on_panic` | export | (flag: value) -> value | 431 |
| `lean_set_external_data` | inline | (o: raw_object, data: value) -> raw_object | 1657 |
| `lean_set_non_heap_header` | inline | (o: raw_object, sz: value, tag: value, other: value) -> value | 821 |
| `lean_set_non_heap_header_for_big` | inline | (o: raw_object, tag: value, other: value) -> value | 832 |
| `lean_set_panic_messages` | export | (flag: value) -> value | 433 |
| `lean_set_st_header` | inline | (o: raw_object, tag: value, other: value) -> value | 809 |
| `lean_slice_dec_lt` | export | (s1: borrowed_arg, s2: borrowed_arg) -> value | 1564 |
| `lean_slice_hash` | export | (borrowed_arg) -> value | 1563 |
| `lean_small_object_size` | inline | (o: raw_object) -> value | 568 |
| `lean_st_mk_ref` | export | (owned_arg) -> owned_res | 3284 |
| `lean_st_ref_get` | export | (borrowed_arg) -> owned_res | 3285 |
| `lean_st_ref_put` | export | (borrowed_arg, owned_arg) -> owned_res | 3286 |
| `lean_st_ref_swap` | export | (borrowed_arg, owned_arg) -> owned_res | 3288 |
| `lean_st_ref_take` | export | (borrowed_arg) -> owned_res | 3287 |
| `lean_strict_and` | inline | (b1: value, b2: value) -> value | 3680 |
| `lean_strict_or` | inline | (b1: value, b2: value) -> value | 3676 |
| `lean_string_append` | export | (s1: owned_arg, s2: borrowed_arg) -> owned_res | 1512 |
| `lean_string_byte_size` | inline | (o: raw_object) -> value | 1432 |
| `lean_string_capacity` | inline | (o: raw_object) -> value | 1431 |
| `lean_string_compare` | export | (s1: borrowed_arg, s2: borrowed_arg) -> value | 1557 |
| `lean_string_cstr` | inline | (o: borrowed_arg) -> value | 1440 |
| `lean_string_data` | export | (s: owned_arg) -> owned_res | 1515 |
| `lean_string_data_byte_size` | inline | (o: raw_object) -> value | 1446 |
| `lean_string_dec_eq` | inline | (s1: borrowed_arg, s2: borrowed_arg) -> value | 1558 |
| `lean_string_dec_lt` | inline | (s1: borrowed_arg, s2: borrowed_arg) -> value | 1559 |
| `lean_string_ensure_exclusive` | inline | (s: owned_arg) -> owned_res | 1461 |
| `lean_string_eq` | inline | (s1: borrowed_arg, s2: borrowed_arg) -> value | 1552 |
| `lean_string_eq_cold` | export | (s1: borrowed_arg, s2: borrowed_arg) -> value | 1551 |
| `lean_string_get_byte_fast` | inline | (s: borrowed_arg, i: borrowed_arg) -> value | 1525 |
| `lean_string_hash` | export | (borrowed_arg) -> value | 1560 |
| `lean_string_is_marked_linear` | inline | (o: borrowed_arg) -> value | 1447 |
| `lean_string_len` | inline | (o: borrowed_arg) -> value | 1445 |
| `lean_string_length` | inline | (s: borrowed_arg) -> owned_res | 1513 |
| `lean_string_lt` | export | (s1: borrowed_arg, s2: borrowed_arg) -> value | 1556 |
| `lean_string_mark_linear` | inline | (s: owned_arg) -> owned_res | 1466 |
| `lean_string_mark_linear_core` | inline | (o: unique_arg) -> value | 1451 |
| `lean_string_memcmp` | export | (s1: borrowed_arg, s2: borrowed_arg, lstart: borrowed_arg, rstart: borrowed_arg, len: borrowed_arg) -> value | 1562 |
| `lean_string_mk` | export | (cs: owned_arg) -> owned_res | 1514 |
| `lean_string_ne` | inline | (s1: borrowed_arg, s2: borrowed_arg) -> value | 1555 |
| `lean_string_of_usize` | export | (value) -> owned_res | 1561 |
| `lean_string_propagate_mark` | inline | (src: borrowed_arg, dst: owned_arg) -> owned_res | 1472 |
| `lean_string_push` | inline | (s: owned_arg, c: value) -> owned_res | 1478 |
| `lean_string_push_cold` | export | (s: owned_arg, c: value) -> owned_res | 1477 |
| `lean_string_size` | inline | (o: borrowed_arg) -> value | 1444 |
| `lean_string_uget_byte_fast` | inline | (s: borrowed_arg, i: value) -> value | 1530 |
| `lean_string_utf8_at_end` | inline | (s: borrowed_arg, i: borrowed_arg) -> value | 1546 |
| `lean_string_utf8_byte_size` | inline | (s: borrowed_arg) -> owned_res | 1550 |
| `lean_string_utf8_extract` | export | (s: borrowed_arg, b: borrowed_arg, e: borrowed_arg) -> owned_res | 1549 |
| `lean_string_utf8_get` | export | (s: borrowed_arg, i: borrowed_arg) -> value | 1516 |
| `lean_string_utf8_get_fast` | inline | (s: borrowed_arg, i: borrowed_arg) -> value | 1518 |
| `lean_string_utf8_get_fast_cold` | export | (str: value, i: value, size: value, c: value) -> value | 1517 |
| `lean_string_utf8_next` | export | (s: borrowed_arg, i: borrowed_arg) -> owned_res | 1534 |
| `lean_string_utf8_next_fast` | inline | (s: borrowed_arg, i: borrowed_arg) -> owned_res | 1536 |
| `lean_string_utf8_next_fast_cold` | export | (i: value, c: value) -> owned_res | 1535 |
| `lean_string_utf8_prev` | export | (s: borrowed_arg, i: borrowed_arg) -> owned_res | 1544 |
| `lean_string_utf8_set` | export | (s: owned_arg, i: borrowed_arg, c: value) -> owned_res | 1545 |
| `lean_system_platform_target` | inline | (_unit: owned_arg) -> owned_res | 3704 |
| `lean_task_bind` | inline | (x: owned_arg, f: owned_arg, prio: owned_arg, sync: value) -> owned_res | 1613 |
| `lean_task_bind_core` | export | (x: owned_arg, f: owned_arg, prio: value, sync: value, keep_alive: value) -> owned_res | 1611 |
| `lean_task_get` | export | (t: borrowed_arg) -> borrowed_res | 1617 |
| `lean_task_get_own` | inline | (t: owned_arg) -> owned_res | 1619 |
| `lean_task_map` | inline | (f: owned_arg, t: owned_arg, prio: owned_arg, sync: value) -> owned_res | 1616 |
| `lean_task_map_core` | export | (f: owned_arg, t: owned_arg, prio: value, sync: value, keep_alive: value) -> owned_res | 1614 |
| `lean_task_pure` | export | (a: owned_arg) -> owned_res | 1610 |
| `lean_task_spawn` | inline | (c: owned_arg, prio: owned_arg) -> owned_res | 1608 |
| `lean_task_spawn_core` | export | (c: owned_arg, prio: value, keep_alive: value) -> owned_res | 1606 |
| `lean_thunk_get` | inline | (t: borrowed_arg) -> borrowed_res | 1587 |
| `lean_thunk_get_core` | export | (t: raw_object) -> raw_object | 1585 |
| `lean_thunk_get_own` | inline | (t: borrowed_arg) -> owned_res | 1594 |
| `lean_thunk_pure` | inline | (v: owned_arg) -> owned_res | 1577 |
| `lean_to_array` | inline | (o: raw_object) -> value | 767 |
| `lean_to_closure` | inline | (o: raw_object) -> value | 766 |
| `lean_to_ctor` | inline | (o: raw_object) -> value | 765 |
| `lean_to_external` | inline | (o: raw_object) -> value | 774 |
| `lean_to_promise` | inline | (o: raw_object) -> value | 772 |
| `lean_to_ref` | inline | (o: raw_object) -> value | 773 |
| `lean_to_sarray` | inline | (o: raw_object) -> value | 768 |
| `lean_to_string` | inline | (o: raw_object) -> value | 769 |
| `lean_to_task` | inline | (o: raw_object) -> value | 771 |
| `lean_to_thunk` | inline | (o: raw_object) -> value | 770 |
| `lean_uint16_add` | inline | (a1: value, a2: value) -> value | 2251 |
| `lean_uint16_complement` | inline | (a: value) -> value | 2261 |
| `lean_uint16_dec_eq` | inline | (a1: value, a2: value) -> value | 2271 |
| `lean_uint16_dec_le` | inline | (a1: value, a2: value) -> value | 2273 |
| `lean_uint16_dec_lt` | inline | (a1: value, a2: value) -> value | 2272 |
| `lean_uint16_div` | inline | (a1: value, a2: value) -> value | 2254 |
| `lean_uint16_land` | inline | (a: value, b: value) -> value | 2256 |
| `lean_uint16_log2` | inline | (a: value) -> value | 2263 |
| `lean_uint16_lor` | inline | (a: value, b: value) -> value | 2257 |
| `lean_uint16_mod` | inline | (a1: value, a2: value) -> value | 2255 |
| `lean_uint16_mul` | inline | (a1: value, a2: value) -> value | 2253 |
| `lean_uint16_neg` | inline | (a: value) -> value | 2262 |
| `lean_uint16_of_big_nat` | export | (a: borrowed_arg) -> value | 2246 |
| `lean_uint16_of_nat` | inline | (a: borrowed_arg) -> value | 2247 |
| `lean_uint16_of_nat_mk` | inline | (a: owned_arg) -> value | 2249 |
| `lean_uint16_once` | inline | (loc: value, tok: value, value) -> value | 3757 |
| `lean_uint16_once_cold` | export | (loc: value, tok: value, value) -> value | 3755 |
| `lean_uint16_shift_left` | inline | (a: value, b: value) -> value | 2259 |
| `lean_uint16_shift_right` | inline | (a: value, b: value) -> value | 2260 |
| `lean_uint16_sub` | inline | (a1: value, a2: value) -> value | 2252 |
| `lean_uint16_to_float` | inline | (a: value) -> value | 3382 |
| `lean_uint16_to_float32` | inline | (a: value) -> value | 3543 |
| `lean_uint16_to_nat` | inline | (a: value) -> owned_res | 2250 |
| `lean_uint16_to_uint32` | inline | (a: value) -> value | 2277 |
| `lean_uint16_to_uint64` | inline | (a: value) -> value | 2278 |
| `lean_uint16_to_uint8` | inline | (a: value) -> value | 2276 |
| `lean_uint16_to_usize` | inline | (a: value) -> value | 2279 |
| `lean_uint16_xor` | inline | (a: value, b: value) -> value | 2258 |
| `lean_uint32_add` | inline | (a1: value, a2: value) -> value | 2288 |
| `lean_uint32_complement` | inline | (a: value) -> value | 2298 |
| `lean_uint32_dec_eq` | inline | (a1: value, a2: value) -> value | 2308 |
| `lean_uint32_dec_le` | inline | (a1: value, a2: value) -> value | 2310 |
| `lean_uint32_dec_lt` | inline | (a1: value, a2: value) -> value | 2309 |
| `lean_uint32_div` | inline | (a1: value, a2: value) -> value | 2291 |
| `lean_uint32_land` | inline | (a: value, b: value) -> value | 2293 |
| `lean_uint32_log2` | inline | (a: value) -> value | 2300 |
| `lean_uint32_lor` | inline | (a: value, b: value) -> value | 2294 |
| `lean_uint32_mod` | inline | (a1: value, a2: value) -> value | 2292 |
| `lean_uint32_mul` | inline | (a1: value, a2: value) -> value | 2290 |
| `lean_uint32_neg` | inline | (a: value) -> value | 2299 |
| `lean_uint32_of_big_nat` | export | (a: borrowed_arg) -> value | 2283 |
| `lean_uint32_of_nat` | inline | (a: borrowed_arg) -> value | 2284 |
| `lean_uint32_of_nat_mk` | inline | (a: owned_arg) -> value | 2286 |
| `lean_uint32_once` | inline | (loc: value, tok: value, value) -> value | 3766 |
| `lean_uint32_once_cold` | export | (loc: value, tok: value, value) -> value | 3764 |
| `lean_uint32_shift_left` | inline | (a: value, b: value) -> value | 2296 |
| `lean_uint32_shift_right` | inline | (a: value, b: value) -> value | 2297 |
| `lean_uint32_sub` | inline | (a1: value, a2: value) -> value | 2289 |
| `lean_uint32_to_float` | inline | (a: value) -> value | 3383 |
| `lean_uint32_to_float32` | inline | (a: value) -> value | 3544 |
| `lean_uint32_to_nat` | inline | (a: value) -> owned_res | 2287 |
| `lean_uint32_to_uint16` | inline | (a: value) -> value | 2314 |
| `lean_uint32_to_uint64` | inline | (a: value) -> value | 2315 |
| `lean_uint32_to_uint8` | inline | (a: value) -> value | 2313 |
| `lean_uint32_to_usize` | inline | (a: value) -> value | 2316 |
| `lean_uint32_xor` | inline | (a: value, b: value) -> value | 2295 |
| `lean_uint64_add` | inline | (a1: value, a2: value) -> value | 2325 |
| `lean_uint64_complement` | inline | (a: value) -> value | 2335 |
| `lean_uint64_dec_eq` | inline | (a1: value, a2: value) -> value | 2345 |
| `lean_uint64_dec_le` | inline | (a1: value, a2: value) -> value | 2347 |
| `lean_uint64_dec_lt` | inline | (a1: value, a2: value) -> value | 2346 |
| `lean_uint64_div` | inline | (a1: value, a2: value) -> value | 2328 |
| `lean_uint64_land` | inline | (a: value, b: value) -> value | 2330 |
| `lean_uint64_log2` | inline | (a: value) -> value | 2337 |
| `lean_uint64_lor` | inline | (a: value, b: value) -> value | 2331 |
| `lean_uint64_mix_hash` | inline | (h: value, k: value) -> value | 2348 |
| `lean_uint64_mod` | inline | (a1: value, a2: value) -> value | 2329 |
| `lean_uint64_mul` | inline | (a1: value, a2: value) -> value | 2327 |
| `lean_uint64_neg` | inline | (a: value) -> value | 2336 |
| `lean_uint64_of_big_nat` | export | (a: borrowed_arg) -> value | 2321 |
| `lean_uint64_of_nat` | inline | (a: borrowed_arg) -> value | 2322 |
| `lean_uint64_of_nat_mk` | inline | (a: owned_arg) -> value | 2324 |
| `lean_uint64_once` | inline | (loc: value, tok: value, value) -> value | 3775 |
| `lean_uint64_once_cold` | export | (loc: value, tok: value, value) -> value | 3773 |
| `lean_uint64_shift_left` | inline | (a: value, b: value) -> value | 2333 |
| `lean_uint64_shift_right` | inline | (a: value, b: value) -> value | 2334 |
| `lean_uint64_sub` | inline | (a1: value, a2: value) -> value | 2326 |
| `lean_uint64_to_float` | inline | (a: value) -> value | 3384 |
| `lean_uint64_to_float32` | inline | (a: value) -> value | 3545 |
| `lean_uint64_to_nat` | inline | (n: value) -> owned_res | 1699 |
| `lean_uint64_to_uint16` | inline | (a: value) -> value | 2361 |
| `lean_uint64_to_uint32` | inline | (a: value) -> value | 2362 |
| `lean_uint64_to_uint8` | inline | (a: value) -> value | 2360 |
| `lean_uint64_to_usize` | inline | (a: value) -> value | 2363 |
| `lean_uint64_xor` | inline | (a: value, b: value) -> value | 2332 |
| `lean_uint8_add` | inline | (a1: value, a2: value) -> value | 2213 |
| `lean_uint8_complement` | inline | (a: value) -> value | 2223 |
| `lean_uint8_dec_eq` | inline | (a1: value, a2: value) -> value | 2233 |
| `lean_uint8_dec_le` | inline | (a1: value, a2: value) -> value | 2235 |
| `lean_uint8_dec_lt` | inline | (a1: value, a2: value) -> value | 2234 |
| `lean_uint8_div` | inline | (a1: value, a2: value) -> value | 2216 |
| `lean_uint8_land` | inline | (a: value, b: value) -> value | 2218 |
| `lean_uint8_log2` | inline | (a: value) -> value | 2225 |
| `lean_uint8_lor` | inline | (a: value, b: value) -> value | 2219 |
| `lean_uint8_mod` | inline | (a1: value, a2: value) -> value | 2217 |
| `lean_uint8_mul` | inline | (a1: value, a2: value) -> value | 2215 |
| `lean_uint8_neg` | inline | (a: value) -> value | 2224 |
| `lean_uint8_of_big_nat` | export | (a: borrowed_arg) -> value | 2208 |
| `lean_uint8_of_nat` | inline | (a: borrowed_arg) -> value | 2209 |
| `lean_uint8_of_nat_mk` | inline | (a: owned_arg) -> value | 2211 |
| `lean_uint8_once` | inline | (loc: value, tok: value, value) -> value | 3748 |
| `lean_uint8_once_cold` | export | (loc: value, tok: value, value) -> value | 3746 |
| `lean_uint8_shift_left` | inline | (a: value, b: value) -> value | 2221 |
| `lean_uint8_shift_right` | inline | (a: value, b: value) -> value | 2222 |
| `lean_uint8_sub` | inline | (a1: value, a2: value) -> value | 2214 |
| `lean_uint8_to_float` | inline | (a: value) -> value | 3381 |
| `lean_uint8_to_float32` | inline | (a: value) -> value | 3542 |
| `lean_uint8_to_nat` | inline | (a: value) -> owned_res | 2212 |
| `lean_uint8_to_uint16` | inline | (a: value) -> value | 2239 |
| `lean_uint8_to_uint32` | inline | (a: value) -> value | 2240 |
| `lean_uint8_to_uint64` | inline | (a: value) -> value | 2241 |
| `lean_uint8_to_usize` | inline | (a: value) -> value | 2242 |
| `lean_uint8_xor` | inline | (a: value, b: value) -> value | 2220 |
| `lean_unbox` | inline | (o: raw_object) -> value | 363 |
| `lean_unbox_float` | inline | (o: borrowed_arg) -> value | 3198 |
| `lean_unbox_float32` | inline | (o: borrowed_arg) -> value | 3208 |
| `lean_unbox_uint32` | inline | (o: borrowed_arg) -> value | 3162 |
| `lean_unbox_uint64` | inline | (o: borrowed_arg) -> value | 3178 |
| `lean_unbox_usize` | inline | (o: borrowed_arg) -> value | 3188 |
| `lean_unsigned_to_nat` | inline | (n: value) -> owned_res | 1696 |
| `lean_usize_add` | inline | (a1: value, a2: value) -> value | 2371 |
| `lean_usize_add_checked` | inline | (a: value, b: value) -> value | 478 |
| `lean_usize_add_would_overflow` | inline | (a: value, b: value) -> value | 454 |
| `lean_usize_complement` | inline | (a: value) -> value | 2381 |
| `lean_usize_dec_eq` | inline | (a1: value, a2: value) -> value | 2391 |
| `lean_usize_dec_le` | inline | (a1: value, a2: value) -> value | 2393 |
| `lean_usize_dec_lt` | inline | (a1: value, a2: value) -> value | 2392 |
| `lean_usize_div` | inline | (a1: value, a2: value) -> value | 2374 |
| `lean_usize_land` | inline | (a: value, b: value) -> value | 2376 |
| `lean_usize_log2` | inline | (a: value) -> value | 2383 |
| `lean_usize_lor` | inline | (a: value, b: value) -> value | 2377 |
| `lean_usize_mod` | inline | (a1: value, a2: value) -> value | 2375 |
| `lean_usize_mul` | inline | (a1: value, a2: value) -> value | 2373 |
| `lean_usize_mul_checked` | inline | (a: value, b: value) -> value | 463 |
| `lean_usize_mul_would_overflow` | inline | (a: value, b: value) -> value | 445 |
| `lean_usize_neg` | inline | (a: value) -> value | 2382 |
| `lean_usize_of_big_nat` | export | (a: borrowed_arg) -> value | 2367 |
| `lean_usize_of_nat` | inline | (a: borrowed_arg) -> value | 2368 |
| `lean_usize_of_nat_mk` | inline | (a: owned_arg) -> value | 2370 |
| `lean_usize_once` | inline | (loc: value, tok: value, value) -> value | 3784 |
| `lean_usize_once_cold` | export | (loc: value, tok: value, value) -> value | 3782 |
| `lean_usize_shift_left` | inline | (a: value, b: value) -> value | 2379 |
| `lean_usize_shift_right` | inline | (a: value, b: value) -> value | 2380 |
| `lean_usize_sub` | inline | (a1: value, a2: value) -> value | 2372 |
| `lean_usize_to_float` | inline | (a: value) -> value | 3385 |
| `lean_usize_to_float32` | inline | (a: value) -> value | 3546 |
| `lean_usize_to_nat` | inline | (n: value) -> owned_res | 1690 |
| `lean_usize_to_uint16` | inline | (a: value) -> value | 2399 |
| `lean_usize_to_uint32` | inline | (a: value) -> value | 2400 |
| `lean_usize_to_uint64` | inline | (a: value) -> value | 2401 |
| `lean_usize_to_uint8` | inline | (a: value) -> value | 2398 |
| `lean_usize_xor` | inline | (a: value, b: value) -> value | 2378 |
| `lean_utf8_n_strlen` | export | (str: value, n: value) -> value | 1430 |
| `lean_utf8_strlen` | export | (str: value) -> value | 1429 |
| `lean_version_get_is_release` | inline | (_unit: owned_arg) -> value | 3696 |
| `lean_version_get_major` | inline | (_unit: owned_arg) -> owned_res | 3684 |
| `lean_version_get_minor` | inline | (_unit: owned_arg) -> owned_res | 3688 |
| `lean_version_get_patch` | inline | (_unit: owned_arg) -> owned_res | 3692 |
| `lean_version_get_special_desc` | inline | (_unit: owned_arg) -> owned_res | 3700 |
| `lean_void_mk` | inline | (a: owned_arg) -> owned_res | 3225 |

