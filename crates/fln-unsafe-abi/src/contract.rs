//! Marrow boundary-crate layout contract — **@generated** by `scripts/extract/gen_abi_contract.py`. DO NOT EDIT.
//!
//! Extracted from the pinned Reference header `vendor/lean4-src/src/include/lean/lean.h`
//! (leanprover/lean4 v4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9).
//! Layout partition only (tags, layout constants, struct field tables);
//! the function census is single-sourced in `fln-rt::abi`. Rendered
//! `pub(crate)` for the D3 boundary crate; same inventory, same digest,
//! drift-checked together with the other three artifacts.

// Generated tables are referenced from tests and layout asserts; items that
// are provenance-only (pin binding) may be unused in some build profiles.
#![allow(dead_code)]

/// SHA-256 of `contracts/abi_inventory.json` this module was rendered from.
pub(crate) const INVENTORY_DIGEST: &str = "156ac890029fd518df0dae2c80b0d1ecbd1b174e32da9d8a9b953ee0d5971e91";
/// The Reference pin this contract is extracted from.
pub(crate) const PIN_TAG: &str = "v4.36.0";
pub(crate) const PIN_COMMIT: &str = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9";
/// SHA-256 of the pinned `lean.h` these constants were derived from.
pub(crate) const LEAN_H_SHA256: &str = "dbccdab3a0036f41494f22762adce633875e34cf8f6f7cfa2186175b0e964aa4";

// ---- object tags (lean.h tag block) ------------------------------------
/// `#define LeanMaxCtorTag 243` — vendor/lean4-src/src/include/lean/lean.h:113
pub(crate) const TAG_MAX_CTOR_TAG: u8 = 243;
/// `#define LeanPromise 244` — vendor/lean4-src/src/include/lean/lean.h:114
pub(crate) const TAG_PROMISE: u8 = 244;
/// `#define LeanClosure 245` — vendor/lean4-src/src/include/lean/lean.h:115
pub(crate) const TAG_CLOSURE: u8 = 245;
/// `#define LeanArray 246` — vendor/lean4-src/src/include/lean/lean.h:116
pub(crate) const TAG_ARRAY: u8 = 246;
/// `#define LeanStructArray 247` — vendor/lean4-src/src/include/lean/lean.h:117
pub(crate) const TAG_STRUCT_ARRAY: u8 = 247;
/// `#define LeanScalarArray 248` — vendor/lean4-src/src/include/lean/lean.h:118
pub(crate) const TAG_SCALAR_ARRAY: u8 = 248;
/// `#define LeanString 249` — vendor/lean4-src/src/include/lean/lean.h:119
pub(crate) const TAG_STRING: u8 = 249;
/// `#define LeanMPZ 250` — vendor/lean4-src/src/include/lean/lean.h:120
pub(crate) const TAG_MPZ: u8 = 250;
/// `#define LeanThunk 251` — vendor/lean4-src/src/include/lean/lean.h:121
pub(crate) const TAG_THUNK: u8 = 251;
/// `#define LeanTask 252` — vendor/lean4-src/src/include/lean/lean.h:122
pub(crate) const TAG_TASK: u8 = 252;
/// `#define LeanRef 253` — vendor/lean4-src/src/include/lean/lean.h:123
pub(crate) const TAG_REF: u8 = 253;
/// `#define LeanExternal 254` — vendor/lean4-src/src/include/lean/lean.h:124
pub(crate) const TAG_EXTERNAL: u8 = 254;
/// `#define LeanReserved 255` — vendor/lean4-src/src/include/lean/lean.h:125
pub(crate) const TAG_RESERVED: u8 = 255;

// ---- layout constants ---------------------------------------------------
/// `#define LEAN_CLOSURE_MAX_ARGS` — vendor/lean4-src/src/include/lean/lean.h:43
pub(crate) const CLOSURE_MAX_ARGS: usize = 16;
/// `#define LEAN_OBJECT_SIZE_DELTA` — vendor/lean4-src/src/include/lean/lean.h:44
pub(crate) const OBJECT_SIZE_DELTA: usize = 8;
/// `#define LEAN_MAX_SMALL_OBJECT_SIZE` — vendor/lean4-src/src/include/lean/lean.h:45
pub(crate) const MAX_SMALL_OBJECT_SIZE: usize = 4096;
/// `#define LEAN_MAX_CTOR_NUM_OBJS` — vendor/lean4-src/src/include/lean/lean.h:128
pub(crate) const MAX_CTOR_NUM_OBJS: usize = 255;
/// `#define LEAN_MAX_CTOR_SCALARS_SIZE` — vendor/lean4-src/src/include/lean/lean.h:129
pub(crate) const MAX_CTOR_SCALARS_SIZE: usize = 1023;
/// `#define LEAN_TASK_STATE_WAITING` — vendor/lean4-src/src/include/lean/lean.h:1631
pub(crate) const TASK_STATE_WAITING: usize = 0;
/// `#define LEAN_TASK_STATE_RUNNING` — vendor/lean4-src/src/include/lean/lean.h:1632
pub(crate) const TASK_STATE_RUNNING: usize = 1;
/// `#define LEAN_TASK_STATE_FINISHED` — vendor/lean4-src/src/include/lean/lean.h:1633
pub(crate) const TASK_STATE_FINISHED: usize = 2;
/// `#define LEAN_MAX_SMALL_NAT (SIZE_MAX >> 1)` — vendor/lean4-src/src/include/lean/lean.h:1670 (expression; platform-dependent width)
pub(crate) const MAX_SMALL_NAT_EXPR: &str = "(SIZE_MAX >> 1)";
/// `#define LEAN_MAX_SMALL_INT (sizeof(void*) == 8 ? INT_MAX : (INT_MAX >> 1))` — vendor/lean4-src/src/include/lean/lean.h:1881 (expression; platform-dependent width)
pub(crate) const MAX_SMALL_INT_EXPR: &str = "(sizeof(void*) == 8 ? INT_MAX : (INT_MAX >> 1))";
/// `#define LEAN_MIN_SMALL_INT (sizeof(void*) == 8 ? INT_MIN : (INT_MIN >> 1))` — vendor/lean4-src/src/include/lean/lean.h:1882 (expression; platform-dependent width)
pub(crate) const MIN_SMALL_INT_EXPR: &str = "(sizeof(void*) == 8 ? INT_MIN : (INT_MIN >> 1))";

// ---- object layout tables ----------------------------------------------
/// One C struct field of the object model, with provenance.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct FieldSpec {
    pub(crate) name: &'static str,
    pub(crate) c_type: &'static str,
    /// bit width when the field is a C bitfield
    pub(crate) bits: Option<u8>,
    /// `Some("[]")`/`Some("[N]")` for array fields (flexible arrays are `[]`)
    pub(crate) array: Option<&'static str>,
    /// 1-based line in `vendor/lean4-src/src/include/lean/lean.h`
    pub(crate) line: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct StructSpec {
    pub(crate) name: &'static str,
    pub(crate) fields: &'static [FieldSpec],
    /// 1-based start line in `vendor/lean4-src/src/include/lean/lean.h`
    pub(crate) line: u32,
}

/// `lean_object` — vendor/lean4-src/src/include/lean/lean.h:174-179
pub(crate) const LEAN_OBJECT_FIELDS: &[FieldSpec] = &[
    FieldSpec { name: "m_rc", c_type: "int", bits: None, array: None, line: 175 },
    FieldSpec { name: "m_cs_sz", c_type: "unsigned", bits: Some(16), array: None, line: 176 },
    FieldSpec { name: "m_other", c_type: "unsigned", bits: Some(8), array: None, line: 177 },
    FieldSpec { name: "m_tag", c_type: "unsigned", bits: Some(8), array: None, line: 178 },
];
/// `lean_ctor_object` — vendor/lean4-src/src/include/lean/lean.h:213-216
pub(crate) const LEAN_CTOR_OBJECT_FIELDS: &[FieldSpec] = &[
    FieldSpec { name: "m_header", c_type: "lean_object", bits: None, array: None, line: 214 },
    FieldSpec { name: "m_objs", c_type: "lean_object *", bits: None, array: Some("[]"), line: 215 },
];
/// `lean_array_object` — vendor/lean4-src/src/include/lean/lean.h:219-224
pub(crate) const LEAN_ARRAY_OBJECT_FIELDS: &[FieldSpec] = &[
    FieldSpec { name: "m_header", c_type: "lean_object", bits: None, array: None, line: 220 },
    FieldSpec { name: "m_size", c_type: "size_t", bits: None, array: None, line: 221 },
    FieldSpec { name: "m_capacity", c_type: "size_t", bits: None, array: None, line: 222 },
    FieldSpec { name: "m_data", c_type: "lean_object *", bits: None, array: Some("[]"), line: 223 },
];
/// `lean_sarray_object` — vendor/lean4-src/src/include/lean/lean.h:227-232
pub(crate) const LEAN_SARRAY_OBJECT_FIELDS: &[FieldSpec] = &[
    FieldSpec { name: "m_header", c_type: "lean_object", bits: None, array: None, line: 228 },
    FieldSpec { name: "m_size", c_type: "size_t", bits: None, array: None, line: 229 },
    FieldSpec { name: "m_capacity", c_type: "size_t", bits: None, array: None, line: 230 },
    FieldSpec { name: "m_data", c_type: "uint8_t", bits: None, array: Some("[]"), line: 231 },
];
/// `lean_string_object` — vendor/lean4-src/src/include/lean/lean.h:234-240
pub(crate) const LEAN_STRING_OBJECT_FIELDS: &[FieldSpec] = &[
    FieldSpec { name: "m_header", c_type: "lean_object", bits: None, array: None, line: 235 },
    FieldSpec { name: "m_size", c_type: "size_t", bits: None, array: None, line: 236 },
    FieldSpec { name: "m_capacity", c_type: "size_t", bits: None, array: None, line: 237 },
    FieldSpec { name: "m_length", c_type: "size_t", bits: None, array: None, line: 238 },
    FieldSpec { name: "m_data", c_type: "char", bits: None, array: Some("[]"), line: 239 },
];
/// `lean_closure_object` — vendor/lean4-src/src/include/lean/lean.h:246-252
pub(crate) const LEAN_CLOSURE_OBJECT_FIELDS: &[FieldSpec] = &[
    FieldSpec { name: "m_header", c_type: "lean_object", bits: None, array: None, line: 247 },
    FieldSpec { name: "m_fun", c_type: "void *", bits: None, array: None, line: 248 },
    FieldSpec { name: "m_arity", c_type: "uint16_t", bits: None, array: None, line: 249 },
    FieldSpec { name: "m_num_fixed", c_type: "uint16_t", bits: None, array: None, line: 250 },
    FieldSpec { name: "m_objs", c_type: "lean_object *", bits: None, array: Some("[]"), line: 251 },
];
/// `lean_ref_object` — vendor/lean4-src/src/include/lean/lean.h:254-257
pub(crate) const LEAN_REF_OBJECT_FIELDS: &[FieldSpec] = &[
    FieldSpec { name: "m_header", c_type: "lean_object", bits: None, array: None, line: 255 },
    FieldSpec { name: "m_value", c_type: "lean_object *", bits: None, array: None, line: 256 },
];
/// `lean_thunk_object` — vendor/lean4-src/src/include/lean/lean.h:259-263
pub(crate) const LEAN_THUNK_OBJECT_FIELDS: &[FieldSpec] = &[
    FieldSpec { name: "m_header", c_type: "lean_object", bits: None, array: None, line: 260 },
    FieldSpec { name: "m_value", c_type: "_Atomic(lean_object *)", bits: None, array: None, line: 261 },
    FieldSpec { name: "m_closure", c_type: "_Atomic(lean_object *)", bits: None, array: None, line: 262 },
];
/// `lean_task_imp` — vendor/lean4-src/src/include/lean/lean.h:269-279
pub(crate) const LEAN_TASK_IMP_FIELDS: &[FieldSpec] = &[
    FieldSpec { name: "m_closure", c_type: "lean_object *", bits: None, array: None, line: 270 },
    FieldSpec { name: "m_head_dep", c_type: "struct lean_task *", bits: None, array: None, line: 271 },
    FieldSpec { name: "m_next_dep", c_type: "struct lean_task *", bits: None, array: None, line: 272 },
    FieldSpec { name: "m_prio", c_type: "unsigned", bits: None, array: None, line: 273 },
    FieldSpec { name: "m_canceled", c_type: "_Atomic(uint8_t)", bits: None, array: None, line: 275 },
    FieldSpec { name: "m_keep_alive", c_type: "uint8_t", bits: None, array: None, line: 277 },
    FieldSpec { name: "m_deleted", c_type: "uint8_t", bits: None, array: None, line: 278 },
];
/// `lean_task_object` — vendor/lean4-src/src/include/lean/lean.h:332-337
pub(crate) const LEAN_TASK_OBJECT_FIELDS: &[FieldSpec] = &[
    FieldSpec { name: "m_header", c_type: "lean_object", bits: None, array: None, line: 333 },
    FieldSpec { name: "m_value", c_type: "_Atomic(lean_object *)", bits: None, array: None, line: 334 },
    FieldSpec { name: "m_imp", c_type: "_Atomic(lean_task_imp *)", bits: None, array: None, line: 336 },
];
/// `lean_promise_object` — vendor/lean4-src/src/include/lean/lean.h:339-342
pub(crate) const LEAN_PROMISE_OBJECT_FIELDS: &[FieldSpec] = &[
    FieldSpec { name: "m_header", c_type: "lean_object", bits: None, array: None, line: 340 },
    FieldSpec { name: "m_result", c_type: "lean_task_object *", bits: None, array: None, line: 341 },
];
/// `lean_external_class` — vendor/lean4-src/src/include/lean/lean.h:347-350
pub(crate) const LEAN_EXTERNAL_CLASS_FIELDS: &[FieldSpec] = &[
    FieldSpec { name: "m_finalize", c_type: "lean_external_finalize_proc", bits: None, array: None, line: 348 },
    FieldSpec { name: "m_foreach", c_type: "lean_external_foreach_proc", bits: None, array: None, line: 349 },
];
/// `lean_external_object` — vendor/lean4-src/src/include/lean/lean.h:355-359
pub(crate) const LEAN_EXTERNAL_OBJECT_FIELDS: &[FieldSpec] = &[
    FieldSpec { name: "m_header", c_type: "lean_object", bits: None, array: None, line: 356 },
    FieldSpec { name: "m_class", c_type: "lean_external_class *", bits: None, array: None, line: 357 },
    FieldSpec { name: "m_data", c_type: "void *", bits: None, array: None, line: 358 },
];

/// Every object-model struct, in contract order.
pub(crate) const OBJECT_STRUCTS: &[StructSpec] = &[
    StructSpec { name: "lean_object", fields: LEAN_OBJECT_FIELDS, line: 174 },
    StructSpec { name: "lean_ctor_object", fields: LEAN_CTOR_OBJECT_FIELDS, line: 213 },
    StructSpec { name: "lean_array_object", fields: LEAN_ARRAY_OBJECT_FIELDS, line: 219 },
    StructSpec { name: "lean_sarray_object", fields: LEAN_SARRAY_OBJECT_FIELDS, line: 227 },
    StructSpec { name: "lean_string_object", fields: LEAN_STRING_OBJECT_FIELDS, line: 234 },
    StructSpec { name: "lean_closure_object", fields: LEAN_CLOSURE_OBJECT_FIELDS, line: 246 },
    StructSpec { name: "lean_ref_object", fields: LEAN_REF_OBJECT_FIELDS, line: 254 },
    StructSpec { name: "lean_thunk_object", fields: LEAN_THUNK_OBJECT_FIELDS, line: 259 },
    StructSpec { name: "lean_task_imp", fields: LEAN_TASK_IMP_FIELDS, line: 269 },
    StructSpec { name: "lean_task_object", fields: LEAN_TASK_OBJECT_FIELDS, line: 332 },
    StructSpec { name: "lean_promise_object", fields: LEAN_PROMISE_OBJECT_FIELDS, line: 339 },
    StructSpec { name: "lean_external_class", fields: LEAN_EXTERNAL_CLASS_FIELDS, line: 347 },
    StructSpec { name: "lean_external_object", fields: LEAN_EXTERNAL_OBJECT_FIELDS, line: 355 },
];

