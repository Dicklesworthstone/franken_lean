//! fln-lld slice-1 verification: layout tests GENERATED from the contract
//! tables (never hand-written offsets), RC balance property tests, ownership
//! shadow mutation kills, tri-state transitions, bounded-stack teardown, and
//! the Marrow half of the C4 native-ABI probe rig.
//!
//! Every test takes the crate-wide lock: the shadow registry is global state
//! and the membrane consults it on every release.

use crate::contract::{self, FieldSpec};
use crate::handle::{EXTERNAL_FINALIZED, Obj};
use crate::layout::*;
use crate::membrane::align_obj_size;
use crate::shadow::{self, EventKind};
use crate::tagged;
use std::mem::offset_of;
use std::sync::atomic::Ordering;
use std::sync::{Mutex, MutexGuard};

static TEST_LOCK: Mutex<()> = Mutex::new(());

#[test]
fn fallible_constructor_scalar_reads_check_width_and_offset() {
    let _guard = lock();
    shadow::enable();
    {
        let bits = 0x8000_0000_0000_0001_u64;
        let value = Obj::mk_ctor(0, Vec::new(), &bits.to_ne_bytes());
        assert_eq!(value.try_ctor_scalar_u64(0), Some(bits));
        assert_eq!(value.try_ctor_scalar_u32(0), Some(1));
        assert_eq!(value.try_ctor_scalar_u32(4), Some(0x8000_0000));
        assert_eq!(value.try_ctor_scalar_u64(1), None);
        assert_eq!(value.try_ctor_scalar_u32(5), None);
        assert_eq!(value.try_ctor_scalar_u32(usize::MAX), None);
        assert_eq!(value.try_ctor_scalar_u64(usize::MAX), None);

        let payload = [3_u8, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14];
        let with_field = Obj::mk_ctor(0, vec![Obj::mk_nat(1)], &payload);
        let start = size_of::<*const ()>();
        assert_eq!(with_field.try_ctor_scalar_u32(0), None);
        assert_eq!(with_field.try_ctor_scalar_u64(0), None);
        assert_eq!(with_field.try_ctor_scalar_u32(start + 1), Some(0x0706_0504));
        assert_eq!(
            with_field.try_ctor_scalar_u64(start + 1),
            Some(0x0b0a_0908_0706_0504)
        );
        for invalid in [
            Obj::mk_nat(0),
            Obj::mk_string("not a constructor"),
            Obj::mk_ctor(0, Vec::new(), &[]),
            Obj::mk_array(Vec::new()),
        ] {
            assert_eq!(invalid.try_ctor_scalar_u32(0), None);
            assert_eq!(invalid.try_ctor_scalar_u64(0), None);
        }
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0);
    assert!(events.iter().all(|event| !matches!(
        event.kind,
        EventKind::DoubleRelease | EventKind::ForeignPointer
    )));
}

/// The serialization every shadow-observing test holds. Dropping it first releases this
/// thread's current stdio streams, then the mutex: libtest runs each test on its own thread,
/// and the thread-exit release of those slots would otherwise run after the lock is gone,
/// inside whichever test holds the shadow next, as a `ForeignPointer` that is not its traffic.
/// Measured: with that release outside the lock, 2 to 4 shadow tests failed in every parallel
/// run of this crate, and none with `--test-threads=1`, where every test shares the main thread.
pub(crate) struct TestLock(#[allow(dead_code)] MutexGuard<'static, ()>);

impl Drop for TestLock {
    fn drop(&mut self) {
        // Runs before the field's MutexGuard drops, so still inside the critical section.
        crate::stdio::settle_current_streams();
    }
}

pub(crate) fn lock() -> TestLock {
    TestLock(TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner()))
}

// ================================================================ layout law

/// (size, align) of a contract C type on the certified 64-bit LE targets.
fn c_type_info(c_type: &str) -> (usize, usize) {
    if c_type.contains('*') || c_type.ends_with("_proc") {
        return (8, 8);
    }
    match c_type {
        "int" | "unsigned" | "uint32_t" => (4, 4),
        "size_t" => (8, 8),
        "uint16_t" => (2, 2),
        "uint8_t" | "_Atomic(uint8_t)" | "char" => (1, 1),
        "lean_object" => (8, 4),
        other => panic!("layout computer: unmapped C type {other:?}"),
    }
}

fn align_up(v: usize, a: usize) -> usize {
    v.div_ceil(a) * a
}

/// Compute field byte offsets and struct size from the generated contract
/// field specs, per the C layout rules (natural alignment; bitfield runs
/// packed LSB-first into their declared unit — G0-1 item 3).
fn c_struct_layout(fields: &[FieldSpec]) -> (Vec<(&'static str, usize)>, usize) {
    let mut offsets = Vec::new();
    let mut cur = 0usize;
    let mut max_align = 1usize;
    let mut i = 0;
    while i < fields.len() {
        let f = &fields[i];
        if let Some(_bits) = f.bits {
            // A run of bitfields sharing one unit of the declared type.
            let (unit_sz, unit_align) = c_type_info(f.c_type);
            let unit_off = align_up(cur, unit_align);
            max_align = max_align.max(unit_align);
            let mut bit_cursor = 0usize;
            while i < fields.len() {
                let Some(b) = fields[i].bits else { break };
                let b = usize::from(b);
                assert!(
                    b.is_multiple_of(8),
                    "contract bitfield {} not byte-aligned",
                    fields[i].name
                );
                assert!(bit_cursor + b <= unit_sz * 8, "bitfield unit overflow");
                offsets.push((fields[i].name, unit_off + bit_cursor / 8));
                bit_cursor += b;
                i += 1;
            }
            cur = unit_off + unit_sz;
            continue;
        }
        let (sz, al) = c_type_info(f.c_type);
        let off = align_up(cur, al);
        offsets.push((f.name, off));
        max_align = max_align.max(al);
        if f.array == Some("[]") {
            // Flexible array member: contributes offset and alignment only.
            cur = off;
        } else {
            cur = off + sz;
        }
        i += 1;
    }
    (offsets, align_up(cur, max_align))
}

/// The mirror registry: contract struct name -> (Rust size, field offsets).
/// The OFFSETS come from the compiler; the EXPECTATIONS come from the
/// contract tables — nothing here is a remembered constant.
fn mirror_layout(name: &str) -> (usize, Vec<(&'static str, usize)>) {
    match name {
        "lean_object" => (
            size_of::<LeanObject>(),
            vec![
                ("m_rc", offset_of!(LeanObject, m_rc)),
                ("m_cs_sz", offset_of!(LeanObject, m_cs_sz)),
                ("m_other", offset_of!(LeanObject, m_other)),
                ("m_tag", offset_of!(LeanObject, m_tag)),
            ],
        ),
        "lean_ctor_object" => (
            size_of::<LeanCtorObject>(),
            vec![
                ("m_header", offset_of!(LeanCtorObject, m_header)),
                ("m_objs", offset_of!(LeanCtorObject, m_objs)),
            ],
        ),
        "lean_array_object" => (
            size_of::<LeanArrayObject>(),
            vec![
                ("m_header", offset_of!(LeanArrayObject, m_header)),
                ("m_size", offset_of!(LeanArrayObject, m_size)),
                ("m_capacity", offset_of!(LeanArrayObject, m_capacity)),
                ("m_data", offset_of!(LeanArrayObject, m_data)),
            ],
        ),
        "lean_sarray_object" => (
            size_of::<LeanSarrayObject>(),
            vec![
                ("m_header", offset_of!(LeanSarrayObject, m_header)),
                ("m_size", offset_of!(LeanSarrayObject, m_size)),
                ("m_capacity", offset_of!(LeanSarrayObject, m_capacity)),
                ("m_data", offset_of!(LeanSarrayObject, m_data)),
            ],
        ),
        "lean_string_object" => (
            size_of::<LeanStringObject>(),
            vec![
                ("m_header", offset_of!(LeanStringObject, m_header)),
                ("m_size", offset_of!(LeanStringObject, m_size)),
                ("m_capacity", offset_of!(LeanStringObject, m_capacity)),
                ("m_length", offset_of!(LeanStringObject, m_length)),
                ("m_data", offset_of!(LeanStringObject, m_data)),
            ],
        ),
        "lean_closure_object" => (
            size_of::<LeanClosureObject>(),
            vec![
                ("m_header", offset_of!(LeanClosureObject, m_header)),
                ("m_fun", offset_of!(LeanClosureObject, m_fun)),
                ("m_arity", offset_of!(LeanClosureObject, m_arity)),
                ("m_num_fixed", offset_of!(LeanClosureObject, m_num_fixed)),
                ("m_objs", offset_of!(LeanClosureObject, m_objs)),
            ],
        ),
        "lean_ref_object" => (
            size_of::<LeanRefObject>(),
            vec![
                ("m_header", offset_of!(LeanRefObject, m_header)),
                ("m_value", offset_of!(LeanRefObject, m_value)),
            ],
        ),
        "lean_thunk_object" => (
            size_of::<LeanThunkObject>(),
            vec![
                ("m_header", offset_of!(LeanThunkObject, m_header)),
                ("m_value", offset_of!(LeanThunkObject, m_value)),
                ("m_closure", offset_of!(LeanThunkObject, m_closure)),
            ],
        ),
        "lean_task_imp" => (
            size_of::<LeanTaskImp>(),
            vec![
                ("m_closure", offset_of!(LeanTaskImp, m_closure)),
                ("m_head_dep", offset_of!(LeanTaskImp, m_head_dep)),
                ("m_next_dep", offset_of!(LeanTaskImp, m_next_dep)),
                ("m_prio", offset_of!(LeanTaskImp, m_prio)),
                ("m_canceled", offset_of!(LeanTaskImp, m_canceled)),
                ("m_keep_alive", offset_of!(LeanTaskImp, m_keep_alive)),
                ("m_deleted", offset_of!(LeanTaskImp, m_deleted)),
            ],
        ),
        "lean_task_object" => (
            size_of::<LeanTaskObject>(),
            vec![
                ("m_header", offset_of!(LeanTaskObject, m_header)),
                ("m_value", offset_of!(LeanTaskObject, m_value)),
                ("m_imp", offset_of!(LeanTaskObject, m_imp)),
            ],
        ),
        "lean_promise_object" => (
            size_of::<LeanPromiseObject>(),
            vec![
                ("m_header", offset_of!(LeanPromiseObject, m_header)),
                ("m_result", offset_of!(LeanPromiseObject, m_result)),
            ],
        ),
        "lean_external_class" => (
            size_of::<LeanExternalClass>(),
            vec![
                ("m_finalize", offset_of!(LeanExternalClass, m_finalize)),
                ("m_foreach", offset_of!(LeanExternalClass, m_foreach)),
            ],
        ),
        "lean_external_object" => (
            size_of::<LeanExternalObject>(),
            vec![
                ("m_header", offset_of!(LeanExternalObject, m_header)),
                ("m_class", offset_of!(LeanExternalObject, m_class)),
                ("m_data", offset_of!(LeanExternalObject, m_data)),
            ],
        ),
        other => panic!("no mirror registered for contract struct {other:?}"),
    }
}

/// Layout tests generated FROM the contract module: every struct, every
/// field, offsets and sizes computed from the generated field specs and
/// compared against the compiler's view of the repr(C) mirrors.
#[test]
fn layout_mirrors_match_contract_tables() {
    let _g = lock();
    for spec in contract::OBJECT_STRUCTS {
        let (expected_fields, expected_size) = c_struct_layout(spec.fields);
        let (mirror_size, mirror_fields) = mirror_layout(spec.name);
        assert_eq!(
            mirror_size, expected_size,
            "sizeof({}) mirror vs contract-computed",
            spec.name
        );
        assert_eq!(
            mirror_fields.len(),
            expected_fields.len(),
            "field count of {} (contract line {})",
            spec.name,
            spec.line
        );
        for ((mf, moff), (cf, coff)) in mirror_fields.iter().zip(expected_fields.iter()) {
            assert_eq!(mf, cf, "field order in {}", spec.name);
            assert_eq!(moff, coff, "offsetof({}, {})", spec.name, mf);
        }
    }
}

/// The header packing law (G0-1 item 3): `m_rc` low word, then
/// `m_cs_sz:16 | m_other:8 | m_tag:8` low-to-high in the second word.
#[test]
fn header_bitfield_packing() {
    let _g = lock();
    assert_eq!(size_of::<LeanObject>(), 8);
    assert_eq!(offset_of!(LeanObject, m_rc), 0);
    assert_eq!(offset_of!(LeanObject, m_cs_sz), 4);
    assert_eq!(offset_of!(LeanObject, m_other), 6);
    assert_eq!(offset_of!(LeanObject, m_tag), 7);
}

// ================================================================ tagged

#[test]
fn tagged_pointer_law() {
    let _g = lock();
    for n in [0usize, 1, 2, 41, 1 << 20, tagged::MAX_SMALL_NAT] {
        let b = Obj::mk_nat(n);
        assert!(b.is_scalar());
        assert_eq!(b.unbox(), n);
        assert_eq!(b.obj_tag(), n); // lean_obj_tag on scalars is the value
    }
}

#[test]
fn signed_int_constructor_normalizes_small_and_heap_values() {
    let _g = lock();
    for value in [i32::MIN, -7, 0, 9, i32::MAX] {
        let object = Obj::mk_int(i64::from(value));
        assert!(object.is_scalar());
        assert_eq!(object.unbox() as u32 as i32, value);
    }

    for value in [
        i64::MIN,
        i64::from(i32::MIN) - 1,
        i64::from(i32::MAX) + 1,
        i64::MAX,
    ] {
        let object = Obj::mk_int(value);
        assert!(!object.is_scalar());
        let (allocation, size, limbs) = object.mpz_view();
        assert_eq!(allocation, 1);
        assert_eq!(size, if value.is_negative() { -1 } else { 1 });
        assert_eq!(limbs, &[value.unsigned_abs()]);
    }
}

// ================================================================ objects

#[test]
fn ctor_header_and_scalar_facts() {
    let _g = lock();
    let c = Obj::mk_ctor(
        5,
        vec![Obj::mk_nat(1), Obj::mk_nat(2)],
        &[0xAB, 0xCD, 3, 4, 5, 6, 7, 8, 9],
    );
    let h = c.header();
    assert_eq!(h.tag, 5);
    assert_eq!(h.other, 2, "m_other = pointer-field count");
    assert_eq!(h.rc, 1);
    // Small path under the pin's LEAN_MIMALLOC config: m_cs_sz = aligned size.
    let raw = 8 + 2 * 8 + 9;
    assert_eq!(usize::from(h.cs_sz), align_obj_size(raw));
    assert_eq!(c.byte_size(), align_obj_size(raw));
    assert_eq!(c.ctor_child(0).unbox(), 1);
    assert_eq!(c.ctor_child(1).unbox(), 2);
    // Scalar area begins after the object slots (G0-1 packing law).
    let first = c.ctor_scalar_u64(2 * 8);
    assert_eq!(first & 0xFF, 0xAB);
    assert_eq!((first >> 8) & 0xFF, 0xCD);
}

#[test]
fn ctor_retag_and_scalar_write() {
    let _g = lock();
    let c = Obj::mk_ctor(1, vec![Obj::mk_nat(0)], &[0u8; 8]);
    assert_eq!(c.header().tag, 1);
    c.ctor_retag(9);
    assert_eq!(c.header().tag, 9, "lean_ctor_set_tag semantics");
    c.ctor_scalar_set_u64(8, 0x0123_4567_89AB_CDEF);
    assert_eq!(c.ctor_scalar_u64(8), 0x0123_4567_89AB_CDEF);
}

/// The sharing-maximizer zero law: alignment padding of ctor memory is
/// deterministically zeroed (`lean.h:441-451`).
#[test]
fn ctor_padded_word_is_zeroed() {
    let _g = lock();
    // 8 (header) + 8 (one slot) + 1 (scalar) = 17 -> aligned 24; the final
    // word (bytes 16..24 of the block, i.e. scalar offset 8) must read as the
    // written byte with all padding bytes zero.
    let c = Obj::mk_ctor(0, vec![Obj::mk_nat(3)], &[0x7F]);
    assert_eq!(c.ctor_scalar_u64(8), 0x7F);
}

#[test]
fn string_facts_utf8() {
    let _g = lock();
    let s = Obj::mk_string("héllo∀");
    let bytes = "héllo∀".as_bytes();
    let (size, cap, len, data) = s.string_view();
    assert_eq!(size, bytes.len() + 1, "m_size includes the NUL");
    assert_eq!(cap, bytes.len() + 1);
    assert_eq!(len, 6, "m_length is the codepoint count");
    assert_eq!(&data[..bytes.len()], bytes);
    assert_eq!(data[bytes.len()], 0);
    // Strings ride the big path: m_cs_sz = 0.
    assert_eq!(s.header().cs_sz, 0);

    let empty = Obj::mk_string("");
    let (size, _, len, data) = empty.string_view();
    assert_eq!(
        (size, len),
        (1, 0),
        "empty string stores its NUL (G0-1 item 8)"
    );
    assert_eq!(data, vec![0]);
}

#[test]
fn array_and_sarray_facts() {
    let _g = lock();
    let a = Obj::mk_array(vec![Obj::mk_nat(10), Obj::mk_string("x"), Obj::mk_nat(30)]);
    assert_eq!(a.array_view(), (3, 3));
    assert_eq!(a.header().cs_sz, 0, "arrays ride the big path");
    assert_eq!(a.array_child(0).unbox(), 10);
    assert_eq!(a.array_child(2).unbox(), 30);
    assert_eq!(a.byte_size(), size_of::<LeanArrayObject>() + 3 * 8);

    let sa = Obj::mk_sarray(4, &[1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0]);
    let h = sa.header();
    assert_eq!(h.other, 4, "element size lives in m_other");
    assert_eq!(h.cs_sz, 0);
    assert_eq!(sa.byte_size(), size_of::<LeanSarrayObject>() + 12);
}

#[test]
fn owned_array_updates_reuse_storage_and_preserve_shared_values() {
    let _guard = lock();
    shadow::enable();
    {
        let mut array = Obj::mk_array(Vec::new());
        let mut growths = 0;
        for value in 0..1000 {
            let identity = array.identity_token();
            let (size, capacity) = array.array_view();
            array = array
                .try_array_push(Obj::mk_nat(value))
                .unwrap_or_else(|_| panic!("a well-formed array must support push"));
            assert_eq!(array.array_view().0, size + 1);
            if size < capacity {
                assert_eq!(array.identity_token(), identity);
            } else {
                growths += 1;
                assert_eq!(array.array_view().1, (capacity + 1) * 2);
            }
        }
        assert!(
            growths < 16,
            "push must grow geometrically, not per element"
        );
        let identity = array.identity_token();
        array = array.try_array_set(3, Obj::mk_nat(42)).unwrap();
        array = array.try_array_swap(3, 999).unwrap();
        array = array.try_array_pop().unwrap();
        assert_eq!(array.identity_token(), identity);
        assert_eq!(array.array_child(3).unbox(), 999);
        assert_eq!(array.array_view().0, 999);

        let original = Obj::mk_array(vec![Obj::mk_string("first"), Obj::mk_string("last")]);
        let pushed = original
            .clone_ref()
            .try_array_push(Obj::mk_string("new"))
            .unwrap_or_else(|_| panic!("a shared array must support push"));
        let set = original
            .clone_ref()
            .try_array_set(0, Obj::mk_string("new"))
            .unwrap();
        let swapped = original.clone_ref().try_array_swap(0, 1).unwrap();
        let popped = original.clone_ref().try_array_pop().unwrap();
        assert_eq!(original.array_view().0, 2);
        assert_eq!(original.array_child(0).string_view().3, b"first\0");
        assert_eq!(original.array_child(1).string_view().3, b"last\0");
        assert_eq!(pushed.array_view().0, 3);
        assert_eq!(set.array_child(0).string_view().3, b"new\0");
        assert_eq!(swapped.array_child(0).string_view().3, b"last\0");
        assert_eq!(popped.array_view().0, 1);
        for changed in [&pushed, &set, &swapped, &popped] {
            assert_ne!(changed.identity_token(), original.identity_token());
        }
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0);
    assert!(events.iter().all(|event| !matches!(
        event.kind,
        EventKind::DoubleRelease | EventKind::ForeignPointer
    )));
}

#[test]
fn shared_array_updates_preserve_reserved_capacity() {
    let _guard = lock();
    shadow::enable();
    for multithreaded in [false, true] {
        let mut original = Obj::mk_array(Vec::new());
        for value in 0..3 {
            original = original
                .try_array_push(Obj::mk_nat(value))
                .unwrap_or_else(|_| panic!("a well-formed array must support push"));
        }
        let (size, capacity) = original.array_view();
        assert!(capacity > size);
        if multithreaded {
            original.make_mt();
        }
        let updates = [
            original
                .clone_ref()
                .try_array_set(0, Obj::mk_nat(42))
                .unwrap(),
            original.clone_ref().try_array_swap(0, 2).unwrap(),
            original.clone_ref().try_array_pop().unwrap(),
        ];
        for updated in updates {
            assert_eq!(updated.array_view().1, capacity);
            let identity = updated.identity_token();
            let pushed = updated
                .try_array_push(Obj::mk_nat(9))
                .unwrap_or_else(|_| panic!("a copied array must support push"));
            assert_eq!(pushed.identity_token(), identity);
            assert_eq!(pushed.array_view().1, capacity);
        }
        assert_eq!(original.array_view(), (size, capacity));
        for index in 0..size {
            assert_eq!(original.array_child(index).unbox(), index);
        }
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0);
    assert!(events.iter().all(|event| !matches!(
        event.kind,
        EventKind::DoubleRelease | EventKind::ForeignPointer
    )));
}

#[test]
fn owned_array_updates_check_bounds_and_release_each_removed_child_once() {
    let _guard = lock();
    shadow::enable();
    {
        let child = Obj::mk_string("owned child");
        let array = Obj::mk_array(vec![child.clone_ref()]);
        assert_eq!(child.header().rc, 2);
        let array = array.try_array_set(0, Obj::mk_nat(3)).unwrap();
        assert_eq!(child.header().rc, 1);
        let array = array
            .try_array_push(child.clone_ref())
            .unwrap_or_else(|_| panic!("an owned child must be transferred"));
        assert_eq!(child.header().rc, 2);
        let array = array.try_array_pop().unwrap();
        assert_eq!(child.header().rc, 1);
        assert!(
            array
                .clone_ref()
                .try_array_set(1, child.clone_ref())
                .is_none()
        );
        assert!(array.clone_ref().try_array_swap(0, usize::MAX).is_none());
        assert_eq!(
            child.header().rc,
            1,
            "rejected replacement releases its value"
        );
        assert_eq!(array.array_child(0).unbox(), 3);
        for invalid in [Obj::mk_nat(0), Obj::mk_string("not an array")] {
            assert!(
                invalid
                    .clone_ref()
                    .try_array_push(child.clone_ref())
                    .is_err()
            );
            assert!(
                invalid
                    .clone_ref()
                    .try_array_set(0, child.clone_ref())
                    .is_none()
            );
            assert!(invalid.clone_ref().try_array_swap(0, 0).is_none());
            assert!(invalid.try_array_pop().is_none());
        }
        let empty = Obj::mk_array(Vec::new());
        let identity = empty.identity_token();
        assert_eq!(empty.try_array_pop().unwrap().identity_token(), identity);

        let mt = Obj::mk_array(vec![child.clone_ref()]);
        mt.make_mt();
        let identity = mt.identity_token();
        let changed = mt.try_array_set(0, Obj::mk_nat(7)).unwrap();
        assert_ne!(changed.identity_token(), identity, "MT objects must copy");
        assert_eq!(child.header().rc, -1, "the child retains one MT reference");
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0);
    assert!(events.iter().all(|event| !matches!(
        event.kind,
        EventKind::DoubleRelease | EventKind::ForeignPointer
    )));
}

#[test]
fn closure_ref_thunk_task_mpz_facts() {
    let _g = lock();
    let cl = Obj::mk_closure(3, vec![Obj::mk_nat(9), Obj::mk_string("fixed")]);
    assert_eq!(cl.closure_view(), (3, 2));
    let (arity, fixed) = cl
        .closure_shell_parts()
        .expect("mk_closure produces an inspectable shell");
    assert_eq!(arity, 3);
    assert_eq!(fixed.len(), 2);
    assert_eq!(fixed[0].unbox(), 9);
    assert_eq!(cl.header().cs_sz, 0, "closures ride the big path");
    drop(cl);
    let (size, _, _, bytes) = fixed[1].string_view();
    assert_eq!(
        &bytes[..size],
        b"fixed\0",
        "retained shell children outlive the original closure handle"
    );

    let r = Obj::mk_ref(Obj::mk_string("cell"));
    assert_eq!(
        usize::from(r.header().cs_sz),
        align_obj_size(size_of::<LeanRefObject>())
    );
    let alias = r.clone_ref();
    assert!(r.ref_ptr_eq(&alias));
    let distinct = Obj::mk_ref(Obj::mk_string("cell"));
    assert!(
        !r.ref_ptr_eq(&distinct),
        "equal contents do not collapse reference identity"
    );
    let before = r.ref_get();
    let old = r.ref_swap(Obj::mk_string("swapped"));
    let after = alias.ref_get();
    let (_, _, _, before_bytes) = before.string_view();
    let (_, _, _, old_bytes) = old.string_view();
    let (_, _, _, after_bytes) = after.string_view();
    assert_eq!(before_bytes, b"cell\0");
    assert_eq!(old_bytes, b"cell\0");
    assert_eq!(after_bytes, b"swapped\0");
    alias.ref_set(Obj::mk_string("set"));
    let set = r.ref_get();
    let (_, _, _, set_bytes) = set.string_view();
    assert_eq!(set_bytes, b"set\0");

    let t = Obj::mk_thunk_value(Obj::mk_string("thunk"));
    assert_eq!(t.obj_tag(), usize::from(contract::TAG_THUNK));
    let thunk_value = t
        .evaluated_thunk_value()
        .expect("Thunk.pure is already evaluated");
    drop(t);
    let (_, _, _, thunk_bytes) = thunk_value.string_view();
    assert_eq!(
        thunk_bytes, b"thunk\0",
        "retained thunk payload outlives its container"
    );

    let delayed = Obj::mk_thunk_closure(Obj::mk_closure(1, Vec::new()));
    assert!(delayed.evaluated_thunk_value().is_none());
    let claimed = delayed
        .claim_thunk_closure()
        .expect("the delayed closure is claimed exactly once");
    assert_eq!(claimed.closure_view(), (1, 0));
    assert!(
        delayed.claim_thunk_closure().is_none(),
        "a second force sees the in-flight state"
    );
    drop(claimed);
    assert!(delayed.complete_claimed_thunk(Obj::mk_string("forced")));
    assert!(
        !delayed.complete_claimed_thunk(Obj::mk_string("discarded")),
        "a completed thunk cannot be overwritten"
    );
    let delayed_value = delayed
        .evaluated_thunk_value()
        .expect("the completed payload is retained");
    let (_, _, _, delayed_bytes) = delayed_value.string_view();
    assert_eq!(delayed_bytes, b"forced\0");

    let task = Obj::mk_task_pure(Obj::mk_string("task"));
    assert_eq!(task.obj_tag(), usize::from(contract::TAG_TASK));
    let task_value = task
        .finished_task_value()
        .expect("Task.pure is already finished");
    drop(task);
    let (_, _, _, task_bytes) = task_value.string_view();
    assert_eq!(
        task_bytes, b"task\0",
        "retained task payload outlives its container"
    );

    let m = Obj::mk_mpz(&[0xDEAD_BEEF, 0x1], true);
    let (alloc, size, limbs) = m.mpz_view();
    assert_eq!(alloc, 2);
    assert_eq!(size, -2, "sign of the value is the sign of m_size");
    assert_eq!(limbs, &[0xDEAD_BEEF, 0x1]);
}

#[test]
fn ref_take_transfers_the_exact_cell_token_and_refill_restores_ownership() {
    let _g = lock();
    shadow::enable();
    {
        let payload = Obj::mk_string("single-threaded");
        let payload_identity = payload.identity_token();
        let cell = Obj::mk_ref(payload);
        let taken = cell.ref_take();
        assert_eq!(
            taken.identity_token(),
            payload_identity,
            "take transfers the cell token without retaining or replacing it"
        );
        cell.ref_set(Obj::mk_string("refilled"));
        let refilled = cell.ref_get();
        let (_, _, _, refilled_bytes) = refilled.string_view();
        assert_eq!(refilled_bytes, b"refilled\0");

        let shared_payload = Obj::mk_string("shared");
        let shared_identity = shared_payload.identity_token();
        let shared_cell = Obj::mk_ref(shared_payload);
        let shared_alias = shared_cell.clone_ref();
        shared_cell.make_mt();
        let shared_taken = shared_alias.ref_take();
        assert_eq!(
            shared_taken.identity_token(),
            shared_identity,
            "the atomic lane transfers the same owned cell token"
        );
        shared_cell.ref_set(Obj::mk_string("shared-refill"));
        let shared_refilled = shared_alias.ref_get();
        let (_, _, _, shared_bytes) = shared_refilled.string_view();
        assert_eq!(shared_bytes, b"shared-refill\0");

        let drop_payload = Obj::mk_string("outlives-empty-cell");
        let drop_identity = drop_payload.identity_token();
        let empty_cell = Obj::mk_ref(drop_payload);
        let survivor = empty_cell.ref_take();
        drop(empty_cell);
        assert_eq!(
            survivor.identity_token(),
            drop_identity,
            "dropping an empty cell does not release the transferred token"
        );
        let (_, _, _, survivor_bytes) = survivor.string_view();
        assert_eq!(survivor_bytes, b"outlives-empty-cell\0");
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "take and refill leave no live ABI allocation");
    assert!(
        events.iter().all(|event| {
            event.kind != EventKind::DoubleRelease && event.kind != EventKind::ForeignPointer
        }),
        "take and refill preserve exact cell ownership"
    );
}

#[test]
fn mt_ref_cell_operations_preserve_owned_values_on_the_atomic_lane() {
    let _g = lock();
    shadow::enable();
    {
        let cell = Obj::mk_ref(Obj::mk_string("old"));
        let alias = cell.clone_ref();
        cell.make_mt();
        assert_eq!(cell.header().rc, -2);

        cell.ref_set(Obj::mk_string("new"));
        let retained = alias.ref_get();
        assert!(
            retained.header().rc <= -2,
            "the cell and owned read retain distinct MT references"
        );
        let previous = cell.ref_swap(Obj::mk_string("final"));
        assert_eq!(
            retained.identity_token(),
            previous.identity_token(),
            "swap transfers the exact previous ABI object"
        );
        let (_, _, _, previous_bytes) = previous.string_view();
        assert_eq!(previous_bytes, b"new\0");
        let current = alias.ref_get();
        let (_, _, _, current_bytes) = current.string_view();
        assert_eq!(current_bytes, b"final\0");
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0);
    assert!(
        events.iter().all(|event| {
            event.kind != EventKind::DoubleRelease && event.kind != EventKind::ForeignPointer
        }),
        "the atomic ref lane preserves exact ownership"
    );
}

#[test]
fn mpz_view_is_zero_copy_normalized_and_excludes_negative_zero() {
    let _g = lock();
    let m = Obj::mk_mpz(&[0xDEAD_BEEF, 0x1], false);
    let (alloc, size, first) = m.mpz_view();
    let (_, _, second) = m.mpz_view();
    assert_eq!((alloc, size), (2, 2));
    assert_eq!(first.as_ptr(), second.as_ptr(), "the view must not copy");
    let magnitude = fln_bignum::nat::BigNatView::from_limbs_le(first);
    assert_eq!(
        magnitude.limbs_le().as_ptr(),
        first.as_ptr(),
        "the bignum view must alias the ABI limb buffer"
    );

    let normalized = Obj::mk_mpz(&[7, 0, 0], true);
    let (alloc, size, limbs) = normalized.mpz_view();
    assert_eq!((alloc, size, limbs), (1, -1, &[7][..]));

    let zero = Obj::mk_mpz(&[0, 0], true);
    let (alloc, size, limbs) = zero.mpz_view();
    assert_eq!((alloc, size), (0, 0), "negative zero is impossible");
    assert!(limbs.is_empty());
}

#[test]
fn structural_mpz_naturals_obey_the_scalar_abi_without_changing_the_input() {
    use crate::handle::{AbiNatBinOp, AbiNatCmp};
    let _g = lock();
    for value in [0, 1, 17, tagged::MAX_SMALL_NAT] {
        let heap = Obj::mk_mpz(&[value as u64, 0], false);
        let scalar = Obj::mk_nat(value);
        let zero = Obj::mk_mpz(&[], false);
        assert!(heap.abi_nat_cmp(AbiNatCmp::Eq, &scalar));
        assert!(scalar.abi_nat_cmp(AbiNatCmp::Le, &heap));
        assert!(!scalar.abi_nat_cmp(AbiNatCmp::Lt, &heap));
        for (left, right) in [(&heap, &zero), (&zero, &scalar), (&scalar, &zero)] {
            let sum = left.abi_nat_binop(AbiNatBinOp::Add, right);
            assert!(sum.is_scalar());
            assert_eq!(sum.unbox(), value);
        }
        assert_eq!(heap.abi_nat_binop(AbiNatBinOp::Mul, &zero).unbox(), 0);
        assert_eq!(heap.abi_nat_binop(AbiNatBinOp::Mod, &zero).unbox(), value);
        assert_eq!(
            heap.abi_nat_log2().unbox(),
            value.checked_ilog2().unwrap_or(0) as usize
        );
        assert!(heap.try_mpz_view().is_some());
    }
    let max = Obj::mk_mpz(&[tagged::MAX_SMALL_NAT as u64], false);
    let one = Obj::mk_mpz(&[1], false);
    let large = max.abi_nat_binop(AbiNatBinOp::Add, &one);
    assert_eq!(large.mpz_view().2, &[tagged::MAX_SMALL_NAT as u64 + 1]);
    assert!(max.abi_nat_cmp(AbiNatCmp::Lt, &large));
    assert_eq!(
        large.abi_nat_binop(AbiNatBinOp::Sub, &one).unbox(),
        tagged::MAX_SMALL_NAT
    );
}

#[test]
fn try_mpz_view_refuses_hostile_headers() {
    let _g = lock();
    let well = Obj::mk_mpz(&[7], false);
    let (alloc, size, limbs) = well.try_mpz_view().expect("a well-formed mpz is viewable");
    assert_eq!((alloc, size, limbs), (1, 1, &[7][..]));

    assert!(
        Obj::mk_nat(3).try_mpz_view().is_none(),
        "a scalar is not an mpz"
    );
    assert!(
        Obj::mk_string("n").try_mpz_view().is_none(),
        "a string is not an mpz"
    );

    well.plant_negative_mpz_alloc();
    assert!(
        well.try_mpz_view().is_none(),
        "a negative alloc count is not a view"
    );
    well.restore_mpz_alloc(1);
}

#[test]
fn borrowed_string_view_aliases_owned_storage_without_copying() {
    let _g = lock();
    shadow::enable();
    {
        for text in ["", "héllo∀", "a\0💧\0z"] {
            let value = Obj::mk_string(text);
            let alias = value.clone_ref();
            let rc_before = value.header().rc;
            let (size, cap, len, first) = value
                .try_borrow_string_view()
                .expect("a minted string has a borrowed view");
            let (_, _, _, second) = value.try_borrow_string_view().unwrap();
            let (_, _, _, aliased) = alias.try_borrow_string_view().unwrap();
            assert_eq!(
                (size, cap, len),
                (text.len() + 1, text.len() + 1, text.chars().count())
            );
            assert_eq!(&first[..size - 1], text.as_bytes());
            assert_eq!(first[size - 1], 0);
            assert_eq!(first.as_ptr(), second.as_ptr());
            assert_eq!(first.as_ptr(), aliased.as_ptr());
            assert_eq!(
                first.as_ptr() as usize,
                value.identity_token() + offset_of!(LeanStringObject, m_data),
                "the view borrows the actual inline buffer, not an observer cache"
            );
            assert_eq!(
                value.header().rc,
                rc_before,
                "a byte borrow adds no owned reference"
            );

            let (_, _, _, mut copy) = value.try_string_view().unwrap();
            assert_eq!(copy, first);
            assert_ne!(
                copy.as_ptr(),
                first.as_ptr(),
                "the old API still owns its copy"
            );
            copy[size - 1] = b'x';
            assert_eq!(
                first[size - 1],
                0,
                "mutating the copy leaves the borrow intact"
            );

            drop(alias);
            assert_eq!(
                &first[..size - 1],
                text.as_bytes(),
                "the owning handle retains the buffer"
            );
        }
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0);
    assert!(events.iter().all(|event| !matches!(
        event.kind,
        EventKind::DoubleRelease | EventKind::ForeignPointer
    )));
}

#[test]
fn try_string_view_refuses_hostile_headers() {
    let _g = lock();
    let well = Obj::mk_string("hi");
    let (size, cap, len, bytes) = well
        .try_string_view()
        .expect("a well-formed string is viewable");
    assert_eq!((size, cap, len), (3, 3, 2));
    assert_eq!(&bytes[..size - 1], b"hi");
    assert_eq!(bytes[size - 1], 0);
    assert_eq!(
        well.try_borrow_string_view(),
        Some((size, cap, len, bytes.as_slice()))
    );

    assert!(
        Obj::mk_nat(3).try_string_view().is_none(),
        "a scalar is not a string"
    );
    assert!(Obj::mk_nat(3).try_borrow_string_view().is_none());
    assert!(
        Obj::mk_mpz(&[7], false).try_string_view().is_none(),
        "an mpz is not a string"
    );
    assert!(Obj::mk_mpz(&[7], false).try_borrow_string_view().is_none());

    well.plant_string_size(0);
    assert!(
        well.try_string_view().is_none(),
        "a zero m_size is not a view"
    );
    assert!(well.try_borrow_string_view().is_none());
    well.restore_string_size(3);

    well.plant_string_size(4);
    assert!(
        well.try_string_view().is_none(),
        "m_size past m_capacity is not a view"
    );
    assert!(well.try_borrow_string_view().is_none());
    well.restore_string_size(3);

    well.plant_string_terminator(b'x');
    assert!(
        well.try_string_view().is_none(),
        "a missing NUL terminator is not a view"
    );
    assert!(well.try_borrow_string_view().is_none());
    well.plant_string_terminator(0);
    assert_eq!(well.try_borrow_string_view(), Some((3, 3, 2, &b"hi\0"[..])));
}

#[test]
fn try_array_view_refuses_hostile_headers() {
    let _g = lock();
    let empty = Obj::mk_array(Vec::new());
    assert_eq!(
        empty.try_array_view(),
        Some((0, 0)),
        "an empty array is well-formed"
    );

    let well = Obj::mk_array(vec![Obj::mk_nat(1), Obj::mk_nat(2)]);
    assert_eq!(well.try_array_view(), Some((2, 2)));

    assert!(
        Obj::mk_nat(3).try_array_view().is_none(),
        "a scalar is not an array"
    );
    assert!(
        Obj::mk_string("n").try_array_view().is_none(),
        "a string is not an array"
    );

    well.plant_array_size(3);
    assert!(
        well.try_array_view().is_none(),
        "m_size past m_capacity is not a view"
    );
    well.restore_array_size(2);
}

#[test]
fn try_sarray_view_refuses_hostile_headers() {
    let _g = lock();
    let empty = Obj::mk_sarray(4, &[]);
    let (elem, size, cap, bytes) = empty
        .try_sarray_view()
        .expect("an empty sarray with a positive element size is well-formed");
    assert_eq!((elem, size, cap), (4, 0, 0));
    assert!(bytes.is_empty());

    let well = Obj::mk_sarray(4, &[1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0]);
    let (elem, size, cap, bytes) = well
        .try_sarray_view()
        .expect("a well-formed sarray is viewable");
    assert_eq!((elem, size, cap), (4, 3, 3));
    assert_eq!(bytes, vec![1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0]);

    assert!(
        Obj::mk_nat(3).try_sarray_view().is_none(),
        "a scalar is not an sarray"
    );
    assert!(
        Obj::mk_string("n").try_sarray_view().is_none(),
        "a string is not an sarray"
    );
    assert!(
        Obj::mk_array(vec![Obj::mk_nat(1)])
            .try_sarray_view()
            .is_none(),
        "an object array is not a scalar array"
    );

    well.plant_sarray_size(4);
    assert!(
        well.try_sarray_view().is_none(),
        "m_size past m_capacity is not a view"
    );
    well.restore_sarray_size(3);

    well.plant_sarray_elem(0);
    assert!(
        well.try_sarray_view().is_none(),
        "a zero element size is not a view"
    );
    well.plant_sarray_elem(4);
}

#[test]
fn try_ref_get_refuses_an_empty_or_non_ref_cell() {
    let _g = lock();
    let cell = Obj::mk_ref(Obj::mk_nat(7));
    let occupant = cell.try_ref_get().expect("a well-formed ref is readable");
    assert_eq!(occupant.unbox(), 7);

    assert!(
        Obj::mk_nat(3).try_ref_get().is_none(),
        "a scalar is not a ref"
    );
    assert!(
        Obj::mk_string("n").try_ref_get().is_none(),
        "a string is not a ref"
    );

    let taken = cell.ref_take();
    assert_eq!(taken.unbox(), 7);
    assert!(
        cell.try_ref_get().is_none(),
        "a taken cell is empty, not an abort"
    );
    cell.ref_set(Obj::mk_nat(8));
    assert_eq!(
        cell.try_ref_get()
            .expect("refill restores the occupant")
            .unbox(),
        8
    );
}

#[test]
fn try_promise_result_refuses_a_non_promise() {
    let _g = lock();
    let task = Obj::mk_task_pure(Obj::mk_nat(3));
    let promise = Obj::mk_promise(task);
    let result = promise
        .try_promise_result()
        .expect("a well-formed promise has a result");
    assert_eq!(
        result
            .finished_task_value()
            .expect("the attached task is finished")
            .unbox(),
        3
    );
    assert!(
        Obj::mk_nat(3).try_promise_result().is_none(),
        "a scalar is not a promise"
    );
    assert!(
        Obj::mk_string("n").try_promise_result().is_none(),
        "a string is not a promise"
    );
    assert!(
        Obj::mk_task_pure(Obj::mk_nat(1))
            .try_promise_result()
            .is_none(),
        "a task is not a promise"
    );
}

#[test]
fn try_ref_take_refuses_an_empty_or_non_ref_cell() {
    let _g = lock();
    let cell = Obj::mk_ref(Obj::mk_nat(7));
    let occupant = cell.try_ref_take().expect("a well-formed ref is takeable");
    assert_eq!(occupant.unbox(), 7);
    assert!(
        cell.try_ref_take().is_none(),
        "a second take of an empty cell is not an abort"
    );
    assert!(
        Obj::mk_nat(3).try_ref_take().is_none(),
        "a scalar is not a ref"
    );
    assert!(
        Obj::mk_string("n").try_ref_take().is_none(),
        "a string is not a ref"
    );
    cell.ref_set(Obj::mk_nat(8));
    assert_eq!(
        cell.try_ref_take()
            .expect("refill restores a takeable occupant")
            .unbox(),
        8
    );
}

#[test]
fn try_ctor_child_refuses_slots_past_the_allocation() {
    let _g = lock();
    let well = Obj::mk_ctor(1, vec![Obj::mk_nat(1), Obj::mk_nat(2)], &[]);
    assert!(well.try_ctor_child(0).is_some());
    assert!(well.try_ctor_child(1).is_some());
    assert!(
        well.try_ctor_child(2).is_none(),
        "a well-formed two-slot ctor has no third child"
    );
    assert!(
        Obj::mk_nat(3).try_ctor_child(0).is_none(),
        "a scalar is not a ctor"
    );
    assert!(
        Obj::mk_string("n").try_ctor_child(0).is_none(),
        "a string is not a ctor"
    );

    well.plant_ctor_other(10);
    assert!(
        well.try_ctor_child(0).is_some(),
        "slots inside the minted object stay readable"
    );
    assert!(
        well.try_ctor_child(2).is_none(),
        "an inflated m_other must not index past the allocation"
    );
    well.restore_ctor_other(2);
}

#[test]
fn external_finalizer_runs_exactly_once() {
    let _g = lock();
    let before = EXTERNAL_FINALIZED.load(Ordering::SeqCst);
    let e = Obj::mk_external_counting();
    assert_eq!(e.obj_tag(), usize::from(contract::TAG_EXTERNAL));
    drop(e);
    assert_eq!(EXTERNAL_FINALIZED.load(Ordering::SeqCst), before + 1);
}

// ================================================================ tri-state RC

#[test]
fn rc_clone_and_drop_balance() {
    let _g = lock();
    let s = Obj::mk_string("shared");
    assert_eq!(s.header().rc, 1);
    let a = s.clone_ref();
    let b = s.clone_ref();
    assert_eq!(s.header().rc, 3);
    drop(a);
    assert_eq!(s.header().rc, 2);
    drop(b);
    assert_eq!(s.header().rc, 1);
}

#[test]
fn persistent_objects_are_never_counted() {
    let _g = lock();
    let s = Obj::mk_string("immortal");
    s.make_persistent();
    assert_eq!(s.header().rc, 0);
    let c = s.clone_ref();
    assert_eq!(s.header().rc, 0, "inc on persistent is a no-op");
    drop(c);
    assert_eq!(s.header().rc, 0, "dec on persistent is a no-op");
    // The object is deliberately immortal from here on (upstream semantics);
    // Obj's final drop is also a no-op.
}

#[test]
fn mark_persistent_traverses_the_graph() {
    let _g = lock();
    let inner = Obj::mk_string("leaf");
    let keep = inner.clone_ref();
    let c = Obj::mk_ctor(1, vec![inner, Obj::mk_nat(2)], &[]);
    c.make_persistent();
    assert_eq!(c.header().rc, 0);
    assert_eq!(
        keep.header().rc,
        0,
        "children are zeroed too (object.cpp:553)"
    );
}

#[test]
fn mark_mt_negates_and_atomics_conserve() {
    let _g = lock();
    let s = Obj::mk_string("concurrent");
    let extra = s.clone_ref();
    assert_eq!(s.header().rc, 2);
    s.make_mt();
    assert_eq!(s.header().rc, -2, "mark_mt negates the ST count in place");
    s.stress_mt(8, 2000);
    assert_eq!(s.header().rc, -2, "balanced MT traffic conserves the count");
    drop(extra);
    assert_eq!(s.header().rc, -1, "MT dec via atomic fetch_add");
}

/// An ST refcount that overflows must FAULT, not wrap (D3; FL-INV-07).
///
/// A wrapped positive count does not become "a very large count" — it becomes a
/// NEGATIVE one, and `m_rc < 0` *is* the multi-threaded encoding in this ABI.
/// `mark_mt_negates_and_atomics_conserve` above asserts exactly that negation,
/// so an overflow silently reclassifies an object's threading discipline: every
/// later dec takes the atomic MT path on an object nothing is synchronizing,
/// and the tri-state invariant the whole RC surface rests on is gone.
///
/// The site's only guard was a `debug_assert!` sitting next to a
/// `wrapping_add`, which is to say there was no guard in a release build at
/// all — the shape this test exists to keep out.
///
/// Reachability: `lean_inc_ref_n` takes a caller-supplied `size_t n` at the pin
/// (`lean.h:556`, and it is already specified in `fln_rt::abi::FUNCTION_CENSUS`),
/// so once that export is wired this is one hostile call from C. Today it is
/// only reachable internally, where `n` is always 1.
#[test]
#[should_panic(expected = "single-threaded RC overflow")]
fn st_refcount_overflow_faults_rather_than_wrapping_into_the_mt_encoding() {
    let _g = lock();
    let s = Obj::mk_string("overflow");
    assert_eq!(s.header().rc, 1);
    // rc is 1, so one increment of i32::MAX carries it past i32::MAX.
    // UNSAFE-LEDGER: FLN-UL-0180
    #[allow(unsafe_code)]
    unsafe {
        // SAFETY: `s` keeps the object alive for the call; the pointer is this
        // handle's own address. The call is expected to fault before it writes,
        // leaving rc at 1 so the handle still drops cleanly.
        crate::rc::inc_ref_n(s.identity_token() as *mut LeanObject, i32::MAX as usize);
    }
}

#[test]
#[should_panic(expected = "multi-threaded RC overflow")]
fn mt_refcount_overflow_faults_rather_than_wrapping_into_the_st_encoding() {
    let _g = lock();
    let s = Obj::mk_string("mt-overflow");
    s.make_mt();
    let c = s.clone_ref();
    assert_eq!(s.header().rc, -2);
    // rc is -2, so subtracting i32::MAX crosses i32::MIN and would wrap to a
    // positive ST refcount without checked arithmetic.
    // UNSAFE-LEDGER: FLN-UL-0687
    #[allow(unsafe_code)]
    unsafe {
        // SAFETY: `s` and `c` keep the MT object alive for the call. The guard
        // panics before mutating `m_rc`, leaving rc at -2 so both handles drop
        // cleanly during unwind.
        crate::rc::inc_ref_n(s.identity_token() as *mut LeanObject, i32::MAX as usize);
    }
    drop(c);
}

#[test]
fn mt_object_dies_on_last_dec() {
    let _g = lock();
    shadow::enable();
    {
        let s = Obj::mk_string("mt-death");
        s.make_mt();
        let c = s.clone_ref();
        drop(s);
        drop(c);
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "the MT object was released exactly once");
    let releases = events
        .iter()
        .filter(|e| e.kind == EventKind::Release)
        .count();
    assert_eq!(releases, 1);
    assert!(
        events
            .iter()
            .all(|e| e.kind != EventKind::DoubleRelease && e.kind != EventKind::ForeignPointer)
    );
}

/// RC balance property: a seeded random object soup — builds, shares, and
/// drops — must tear down completely with zero ownership faults.
///
/// MANDATED MUTANT (AGENTS testing policy: "dropped retain"): neutering
/// `rc::inc_ref_n` fails this test at `rc.rs`'s ownership-fault check. Verified
/// by planting it on 2026-07-26 (bead
/// `fln-mandated-mutant-join-unwatched-uagk`), not by inspection —
/// `mt_object_dies_on_last_dec` and `rc_clone_and_drop_balance` also die, the
/// latter by SIGABRT rather than a clean assertion. The marker is what joins
/// this test to §18's list; without it the kill was real but nothing recorded
/// which obligation it discharged.
#[test]
fn rc_balance_property_random_graphs() {
    let _g = lock();
    // xorshift64* — deterministic, dependency-free.
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    let mut next = move || {
        state ^= state >> 12;
        state ^= state << 25;
        state ^= state >> 27;
        state = state.wrapping_mul(0x2545_F491_4F6C_DD1D);
        state
    };
    shadow::enable();
    {
        let mut pool: Vec<Obj> = Vec::new();
        for step in 0..400u64 {
            match next() % 6 {
                0 => pool.push(Obj::mk_nat((next() % 1000) as usize)),
                1 => pool.push(Obj::mk_string("prop")),
                2 if !pool.is_empty() => {
                    let i = (next() as usize) % pool.len();
                    pool.push(pool[i].clone_ref());
                }
                3 if pool.len() >= 2 => {
                    let a = pool.remove((next() as usize) % pool.len());
                    let b = pool.remove((next() as usize) % pool.len());
                    let tag = (next() % 4) as u8;
                    pool.push(Obj::mk_ctor(tag, vec![a, b], &[(step & 0xFF) as u8]));
                }
                4 if pool.len() >= 3 => {
                    let a = pool.remove((next() as usize) % pool.len());
                    let b = pool.remove((next() as usize) % pool.len());
                    let c = pool.remove((next() as usize) % pool.len());
                    pool.push(Obj::mk_array(vec![a, b, c]));
                }
                _ if !pool.is_empty() => {
                    let i = (next() as usize) % pool.len();
                    drop(pool.remove(i));
                }
                _ => {}
            }
        }
        drop(pool);
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "every allocation released exactly once");
    assert!(
        events
            .iter()
            .all(|e| e.kind != EventKind::DoubleRelease && e.kind != EventKind::ForeignPointer),
        "no ownership faults in a balanced script"
    );
}

/// Teardown of a deep chain must not recurse: run on a deliberately small
/// stack (the dev-box `ulimit -s unlimited` masks overflow bugs otherwise).
#[test]
fn deep_chain_teardown_bounded_stack() {
    let _g = lock();
    std::thread::Builder::new()
        .name("bounded-teardown".into())
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut o = Obj::mk_nat(0);
            for _ in 0..100_000 {
                o = Obj::mk_ctor(0, vec![o], &[]);
            }
            drop(o); // iterative worklist, or this overflows 256 KiB
        })
        .expect("spawn")
        .join()
        .expect("deep teardown must not overflow the bounded stack");
}

// ================================================================ shadows

#[test]
fn shadow_kills_double_release() {
    let _g = lock();
    shadow::enable();
    Obj::probe_double_release();
    let (events, _) = shadow::disable_and_drain();
    assert!(
        events.iter().any(|e| e.kind == EventKind::DoubleRelease),
        "seeded double release must be detected"
    );
}

#[test]
fn shadow_kills_cold_double_release() {
    let _g = lock();
    shadow::enable();
    Obj::probe_cold_double_release();
    let (events, _) = shadow::disable_and_drain();
    assert!(
        events.iter().any(|e| e.kind == EventKind::DoubleRelease),
        "the cold path must detect a double release like every sibling"
    );
}

#[test]
fn ctor_scalar_bounds_refuse_every_escape() {
    let _g = lock();
    // One child slot and a 16-byte scalar area: the object extent is
    // header(8) + slot(8) + 16, so scalar bytes span [8, 24) from obj_cptr.
    let obj = Obj::mk_ctor(1, vec![Obj::mk_nat(1)], &[0xAB; 16]);
    // Control first: the valid ends of the area read and write cleanly.
    obj.ctor_scalar_set_u64(8, 0x1122_3344_5566_7788);
    obj.ctor_scalar_set_u64(16, 0x8877_6655_4433_2211);
    assert_eq!(obj.ctor_scalar_u64(8), 0x1122_3344_5566_7788);
    assert_eq!(obj.ctor_scalar_u64(16), 0x8877_6655_4433_2211);

    for bad in [0usize, 24, 128, usize::MAX - 8] {
        let read =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| obj.ctor_scalar_u64(bad)));
        assert!(
            read.is_err(),
            "an out-of-area read at {bad} must refuse, not escape"
        );
        let write = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            obj.ctor_scalar_set_u64(bad, 0)
        }));
        assert!(
            write.is_err(),
            "an out-of-area write at {bad} must refuse, not escape"
        );
    }
}

#[test]
fn stress_mt_refuses_a_single_threaded_object() {
    let _g = lock();
    let st = Obj::mk_ctor(0, vec![], &[]);
    assert!(st.header().rc > 0, "the fixture is single-threaded");
    let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| st.stress_mt(2, 8)));
    let payload = unwound.expect_err("an ST object must refuse the MT storm");
    let message = payload
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| payload.downcast_ref::<&str>().copied())
        .unwrap_or("<non-string payload>");
    assert!(
        message.contains("MT or persistent"),
        "the refusal must name the precondition, got: {message}"
    );
}

#[test]
fn shadow_kills_foreign_pointer() {
    let _g = lock();
    shadow::enable();
    Obj::probe_foreign_pointer();
    let (events, _) = shadow::disable_and_drain();
    assert!(
        events.iter().any(|e| e.kind == EventKind::ForeignPointer),
        "seeded foreign-pointer misuse must be detected"
    );
}

#[test]
fn shadow_quarantine_poisons_headers() {
    let _g = lock();
    shadow::enable();
    let tag = Obj::probe_quarantine_poison();
    let (_, _) = shadow::disable_and_drain();
    assert_eq!(
        tag,
        contract::TAG_RESERVED,
        "quarantined objects read as poisoned"
    );
}

/// Replay determinism: the same operation script yields the same event
/// stream (kinds and provenance tags), independent of addresses.
#[test]
fn shadow_replay_is_deterministic() {
    let _g = lock();
    let script = || {
        shadow::enable();
        let a = Obj::mk_string("replay");
        let b = a.clone_ref();
        let c = Obj::mk_ctor(2, vec![Obj::mk_nat(1)], &[]);
        drop(b);
        drop(c);
        drop(a);
        shadow::disable_and_drain()
    };
    let (run1, live1) = script();
    let (run2, live2) = script();
    assert_eq!(live1, live2);
    assert_eq!(
        run1, run2,
        "event streams must be bit-identical across runs"
    );
}

// ================================================================ C4 probe

/// The Marrow half of the C4 native-ABI probe rig (corpus family C4,
/// plan §18): emits layout and behavior facts as NDJSON when
/// `FLN_C4_EMIT` names an output file. The e2e scenario
/// (`scripts/e2e/marrow_abi_probes.sh`) diffs this against the same facts
/// emitted by a C program compiled against the pinned toolchain's `lean.h`
/// and linked to the real Reference runtime.
#[test]
fn c4_probe_emit_facts() {
    let _g = lock();
    let facts = collect_c4_facts();
    // Internal coherence regardless of emission.
    assert!(!facts.is_empty());
    if let Ok(path) = std::env::var("FLN_C4_EMIT") {
        let mut out = String::new();
        for (k, v) in &facts {
            out.push_str(&format!(
                "{{\"schema\":\"fln-c4-abi-probe/1\",\"probe\":\"{k}\",\"value\":{v}}}\n"
            ));
        }
        std::fs::write(&path, out).expect("write C4 facts");
    }
}

fn collect_c4_facts() -> Vec<(String, i64)> {
    let mut f: Vec<(String, i64)> = Vec::new();
    let mut fact = |k: &str, v: usize| f.push((k.to_string(), i64::try_from(v).expect("fact")));

    // Layout facts: every contract struct, every field, plus sizeof.
    for spec in contract::OBJECT_STRUCTS {
        let (size, fields) = mirror_layout(spec.name);
        fact(&format!("sizeof.{}", spec.name), size);
        for (name, off) in fields {
            fact(&format!("offsetof.{}.{}", spec.name, name), off);
        }
    }

    // Tagged scalars.
    for n in [0usize, 1, 41, 1 << 20] {
        let b = Obj::mk_nat(n);
        fact(&format!("box.{n}.bits"), b.unbox() * 2 + 1);
        fact(&format!("box.{n}.tag"), b.obj_tag());
    }

    // Ctor: header facts + scalar packing + the padded-zero law.
    let c = Obj::mk_ctor(
        7,
        vec![Obj::mk_nat(1), Obj::mk_nat(2)],
        &[0xAB, 0xCD, 0, 0, 0, 0, 0, 0],
    );
    let h = c.header();
    fact("ctor.7_2_8.rc", usize::try_from(h.rc).expect("rc"));
    fact("ctor.7_2_8.cs_sz", usize::from(h.cs_sz));
    fact("ctor.7_2_8.other", usize::from(h.other));
    fact("ctor.7_2_8.tag", usize::from(h.tag));
    fact(
        "ctor.7_2_8.scalar_u64",
        usize::try_from(c.ctor_scalar_u64(16)).expect("scalar"),
    );

    // Padded word: 1 slot + 1 scalar byte -> aligned block, upper bytes zero.
    let p = Obj::mk_ctor(0, vec![Obj::mk_nat(3)], &[0x7F]);
    fact(
        "ctor.padzero.scalar_u64",
        usize::try_from(p.ctor_scalar_u64(8)).expect("pad"),
    );

    // String semantics.
    let s = Obj::mk_string("héllo∀");
    let (size, cap, len, data) = s.string_view();
    fact("string.hello.size", size);
    fact("string.hello.capacity", cap);
    fact("string.hello.length", len);
    fact("string.hello.cs_sz", usize::from(s.header().cs_sz));
    fact("string.hello.byte0", usize::from(data[0]));
    fact("string.hello.nul", usize::from(*data.last().expect("nul")));
    let e = Obj::mk_string("");
    let (size, _, len, _) = e.string_view();
    fact("string.empty.size", size);
    fact("string.empty.length", len);

    // Array / sarray.
    let a = Obj::mk_array(vec![Obj::mk_nat(1), Obj::mk_nat(2), Obj::mk_nat(3)]);
    fact("array.3.size", a.array_view().0);
    fact("array.3.capacity", a.array_view().1);
    fact("array.3.cs_sz", usize::from(a.header().cs_sz));
    let sa = Obj::mk_sarray(4, &[9, 0, 0, 0, 8, 0, 0, 0]);
    fact("sarray.4_2.elem_size", usize::from(sa.header().other));
    fact("sarray.4_2.cs_sz", usize::from(sa.header().cs_sz));

    // Closure.
    let cl = Obj::mk_closure(3, vec![Obj::mk_nat(1)]);
    fact("closure.3_1.arity", usize::from(cl.closure_view().0));
    fact("closure.3_1.num_fixed", usize::from(cl.closure_view().1));
    fact("closure.3_1.cs_sz", usize::from(cl.header().cs_sz));

    // Tri-state RC transitions.
    let r = Obj::mk_string("rc-probe");
    let r2 = r.clone_ref();
    let r3 = r.clone_ref();
    fact(
        "rc.st.after_2inc",
        usize::try_from(r.header().rc).expect("rc"),
    );
    drop(r3);
    fact(
        "rc.st.after_dec",
        usize::try_from(r.header().rc).expect("rc"),
    );
    drop(r2);
    let pers = Obj::mk_string("persist-probe");
    pers.make_persistent();
    fact(
        "rc.persistent.value",
        usize::try_from(pers.header().rc).expect("rc"),
    );
    let keep = pers.clone_ref();
    drop(keep);
    fact(
        "rc.persistent.after_incdec",
        usize::try_from(pers.header().rc).expect("rc"),
    );
    let mt = Obj::mk_string("mt-probe");
    mt.make_mt();
    fact(
        "rc.mt.after_mark",
        usize::try_from(-mt.header().rc).expect("rc"),
    );
    let mtc = mt.clone_ref();
    fact(
        "rc.mt.after_inc",
        usize::try_from(-mt.header().rc).expect("rc"),
    );
    drop(mtc);
    fact(
        "rc.mt.after_dec",
        usize::try_from(-mt.header().rc).expect("rc"),
    );

    f
}

// ================================================================ the C export surface (bead franken_lean-83r)
// Parity of the exported census-signatured wrappers against the internal
// twins, the size-prefixed small heap, and the pin's UTF-8 quirk vectors.
// Panic-message printing is disabled around the panic_fn cases so the suite
// output stays clean; the process-exit behaviors live in the gauntlet lane
// (scripts/e2e/marrow_stage0_gauntlet.sh), not here.

#[test]
fn export_small_heap_prefix_roundtrip() {
    let _g = lock();
    use crate::export::{
        export_lean_alloc_small, export_lean_free_small, export_lean_inc_heartbeat,
        export_lean_small_mem_size, export_mi_free, export_mi_malloc_small,
    };
    let before = crate::membrane::get_num_heartbeats();
    // mi twin: size preserved through the prefix, pointer 8-aligned.
    let p = export_mi_malloc_small(24);
    assert!(!p.is_null());
    assert_eq!(p.addr() % 8, 0, "objects are 8-aligned");
    assert_eq!(export_lean_small_mem_size(p), 24);
    export_mi_free(p);
    // free(NULL) is a no-op, exactly like free.
    export_mi_free(core::ptr::null_mut());
    // malloc(0): unique releasable block.
    let z = export_mi_malloc_small(0);
    assert!(!z.is_null());
    export_mi_free(z);
    assert_eq!(
        crate::membrane::get_num_heartbeats(),
        before,
        "the raw mimalloc shim is downstream of lean.h's explicit bump"
    );
    // The distributed lean.h path performs this exact composition:
    // lean_inc_heartbeat(), then mi_malloc_small(). It must charge once.
    export_lean_inc_heartbeat();
    let composed = export_mi_malloc_small(16);
    assert!(!composed.is_null());
    export_mi_free(composed);
    assert_eq!(
        crate::membrane::get_num_heartbeats(),
        before + 1,
        "the distributed lean.h small-allocation path must not double-charge"
    );
    // SMALL_ALLOCATOR surface: aligned size + slot-idx law.
    let q = export_lean_alloc_small(32, 3);
    assert!(!q.is_null());
    assert_eq!(export_lean_small_mem_size(q), 32);
    export_lean_free_small(q);
    assert_eq!(
        crate::membrane::get_num_heartbeats(),
        before + 2,
        "the small-allocator entry point owns exactly one bump"
    );
    // v4.36.0 lean.h small-object core: heartbeat++ + small_alloc_raw + m_cs_sz init.
    let core_obj = crate::export::export_lean_alloc_small_object_core(24);
    assert!(!core_obj.is_null());
    assert_eq!(core_obj.addr() % 8, 0, "objects are 8-aligned");
    assert_eq!(export_lean_small_mem_size(core_obj.cast()), 24);
    export_mi_free(core_obj.cast());
    assert_eq!(
        crate::membrane::get_num_heartbeats(),
        before + 3,
        "lean_alloc_small_object_core owns exactly one heartbeat bump"
    );
    // v4.36.0 lean.h >MI_SMALL_SIZE_MAX inline path calls mi_malloc directly.
    let med = crate::export::export_mi_malloc(1032);
    assert!(!med.is_null());
    assert_eq!(med.addr() % 8, 0, "objects are 8-aligned");
    assert_eq!(export_lean_small_mem_size(med), 1032);
    export_mi_free(med);
    assert_eq!(
        crate::membrane::get_num_heartbeats(),
        before + 3,
        "mi_malloc is downstream of lean.h's explicit heartbeat bump"
    );
    // v4.36.0 lean_string_push_cold slow path delegates cleanly on shared strings.
    // SAFETY: `base` and `pushed` are fresh live strings owned exclusively here
    // and `pushed` is released below (`export_lean_string_push_cold` consumes `base`).
    // UNSAFE-LEDGER: FLN-UL-0691
    #[allow(unsafe_code)]
    unsafe {
        let base = crate::object::mk_string_unchecked(b"hi", 2);
        let pushed = crate::export::export_lean_string_push_cold(base, u32::from(b'!'));
        let (_, _, slen, sbytes) = crate::object::string_fields(pushed);
        assert_eq!(slen, 3);
        assert_eq!(&sbytes[..3], b"hi!");
        crate::rc::dec_ref(pushed);
    }
}

#[test]
fn small_heap_bins_are_bounded_lifo_and_cross_thread_adoptable() {
    let _g = lock();
    use crate::export::{export_lean_small_mem_size, export_mi_free, export_mi_malloc_small};

    assert_eq!(crate::membrane::small_class_for_test(1), Some((0, 8)));
    assert_eq!(crate::membrane::small_class_for_test(8), Some((0, 8)));
    assert_eq!(crate::membrane::small_class_for_test(9), Some((1, 16)));
    assert_eq!(
        crate::membrane::small_class_for_test(4096),
        Some((511, 4096))
    );
    assert_eq!(crate::membrane::small_class_for_test(4097), None);
    assert!(
        crate::membrane::small_bin_metadata_bytes_for_test() <= 10 * 1024,
        "intrusive heads plus one current-page pointer per class keep per-thread allocator metadata bounded"
    );

    for size in [1usize, 8, 9, 4095, 4096, 4097] {
        let block = export_mi_malloc_small(size);
        assert!(!block.is_null());
        assert_eq!(
            export_lean_small_mem_size(block),
            u32::try_from(size).expect("test size fits c_uint"),
            "the hidden prefix preserves logical size across every class edge"
        );
        export_mi_free(block);
    }

    let capacity = crate::membrane::small_bin_capacity_for_test();
    assert_eq!(
        capacity, 8,
        "Marrow's per-class deferred-free cache is fixed at the reviewed eight-block bound"
    );
    let mut held = Vec::new();
    for _ in 0..capacity + 3 {
        let block = export_mi_malloc_small(9);
        assert!(!block.is_null());
        held.push(block);
    }
    assert_eq!(
        crate::membrane::small_bin_depth_for_test(9),
        0,
        "holding more than one full bin drains every prior cached block"
    );

    let recycled = held.pop().expect("one held class-16 block");
    let recycled_address = recycled.addr();
    export_mi_free(recycled);
    assert_eq!(crate::membrane::small_bin_depth_for_test(9), 1);

    let reused = export_mi_malloc_small(15);
    assert_eq!(
        reused.addr(),
        recycled_address,
        "same-class allocation reuses the most recently deferred block"
    );
    assert_eq!(
        export_lean_small_mem_size(reused),
        15,
        "reuse rewrites the logical-size prefix"
    );
    export_mi_free(reused);
    for block in held {
        export_mi_free(block);
    }
    assert_eq!(
        crate::membrane::small_bin_depth_for_test(9),
        capacity,
        "each thread-local class is bounded exactly"
    );

    let cross_thread = export_mi_malloc_small(24);
    assert!(!cross_thread.is_null());
    let cross_thread_address = cross_thread.expose_provenance();
    std::thread::spawn(move || {
        let block =
            core::ptr::with_exposed_provenance_mut::<core::ffi::c_void>(cross_thread_address);
        export_mi_free(block);
        assert_eq!(
            crate::membrane::small_bin_depth_for_test(24),
            1,
            "a foreign-thread release is adopted by the freeing thread"
        );
        let reused = export_mi_malloc_small(17);
        assert_eq!(
            reused.addr(),
            cross_thread_address,
            "the adopting thread owns the next same-class reuse"
        );
        assert_eq!(export_lean_small_mem_size(reused), 17);
        export_mi_free(reused);
    })
    .join()
    .expect("cross-thread small-bin reuse");
}

#[test]
fn small_heap_pages_reclaim_after_deferred_blocks_drain() {
    let _g = lock();
    let (before, after) = std::thread::spawn(|| {
        use crate::export::{export_mi_free, export_mi_malloc_small};

        let before = crate::membrane::small_page_local_metrics_for_test();
        let mut blocks = Vec::new();
        for _ in 0..32 {
            let block = export_mi_malloc_small(9);
            assert!(!block.is_null());
            blocks.push(block);
        }
        for block in blocks {
            export_mi_free(block);
        }
        assert_eq!(
            crate::membrane::small_bin_depth_for_test(9),
            crate::membrane::small_bin_capacity_for_test(),
            "the bounded deferred-free cache retains only its configured tail"
        );

        crate::membrane::drain_small_bins_for_test();
        (before, crate::membrane::small_page_local_metrics_for_test())
    })
    .join()
    .expect("isolated page-reclamation worker");
    assert_eq!(
        after.0,
        before.0 + 1,
        "one class page served the allocation burst"
    );
    assert_eq!(
        after.1,
        before.1 + 1,
        "draining the final deferred blocks reclaims its page"
    );
}

#[test]
fn small_heap_pages_reclaim_across_every_size_class() {
    let _g = lock();
    use crate::export::{export_mi_free, export_mi_malloc_small};

    crate::membrane::drain_small_bins_for_test();
    // THIS thread's counters: the process-wide pair admits a foreign
    // thread's TLS-teardown page release between the two reads (measured
    // flaky at 80 tests), which is exactly what the local metrics were
    // built to exclude.
    let before = crate::membrane::small_page_local_metrics_for_test();
    let mut blocks = Vec::new();
    for size in (8..=4096).step_by(8) {
        let block = export_mi_malloc_small(size);
        assert!(!block.is_null(), "class {size} allocation must succeed");
        blocks.push(block);
    }
    for block in blocks {
        export_mi_free(block);
    }

    crate::membrane::drain_small_bins_for_test();
    let after = crate::membrane::small_page_local_metrics_for_test();
    assert_eq!(
        after.0,
        before.0 + 512,
        "one page backs the first allocation in every exact 8-byte class"
    );
    assert_eq!(
        after.1,
        before.1 + 512,
        "draining all class bins releases every corresponding page"
    );
}

#[test]
fn small_heap_pages_reclaim_across_repeated_all_class_epochs() {
    let _g = lock();
    use crate::export::{export_mi_free, export_mi_malloc_small};

    const EPOCHS: usize = 8;
    const CLASS_COUNT: usize = 512;

    crate::membrane::drain_small_bins_for_test();
    let baseline = crate::membrane::small_page_local_metrics_for_test();
    for epoch in 0..EPOCHS {
        let before = crate::membrane::small_page_local_metrics_for_test();
        let mut blocks = Vec::with_capacity(CLASS_COUNT);
        for size in (8..=4096).step_by(8) {
            let block = export_mi_malloc_small(size);
            assert!(
                !block.is_null(),
                "epoch {epoch}, class {size} allocation must succeed"
            );
            blocks.push(block);
        }
        for block in blocks {
            export_mi_free(block);
        }

        crate::membrane::drain_small_bins_for_test();
        let after = crate::membrane::small_page_local_metrics_for_test();
        assert_eq!(
            after.0,
            before.0 + CLASS_COUNT,
            "epoch {epoch} allocates one page per exact class"
        );
        assert_eq!(
            after.1,
            before.1 + CLASS_COUNT,
            "epoch {epoch} drains every class page before the next epoch"
        );
    }

    let final_metrics = crate::membrane::small_page_local_metrics_for_test();
    assert_eq!(
        final_metrics.0,
        baseline.0 + EPOCHS * CLASS_COUNT,
        "every epoch allocated the full class set"
    );
    assert_eq!(
        final_metrics.1,
        baseline.1 + EPOCHS * CLASS_COUNT,
        "every epoch reclaimed the full class set"
    );
}

#[test]
fn small_heap_page_outlives_creator_until_foreign_deferred_free_drains() {
    let _g = lock();
    use crate::export::{export_mi_free, export_mi_malloc_small};

    crate::membrane::drain_small_bins_for_test();
    let before = crate::membrane::small_page_local_metrics_for_test();
    let address = std::thread::spawn(|| {
        let creator_before = crate::membrane::small_page_local_metrics_for_test();
        let block = export_mi_malloc_small(24);
        assert!(!block.is_null());
        assert_eq!(
            crate::membrane::small_page_local_metrics_for_test().0,
            creator_before.0 + 1,
            "the creator minted one class page (its own thread's counter)"
        );
        block.expose_provenance()
    })
    .join()
    .expect("creator thread");

    // The creator's TLS destructor surrendered its page-owner token, but this
    // live block retains the low state token. The foreign thread may defer it
    // normally, and its own drain is the sole page-reclaim transition.
    let block = core::ptr::with_exposed_provenance_mut::<core::ffi::c_void>(address);
    export_mi_free(block);
    assert_eq!(crate::membrane::small_bin_depth_for_test(24), 1);
    crate::membrane::drain_small_bins_for_test();

    let after = crate::membrane::small_page_local_metrics_for_test();
    assert_eq!(
        after.0, before.0,
        "this thread minted no page; the creator's is counted on its own thread"
    );
    assert_eq!(
        after.1,
        before.1 + 1,
        "the foreign drain reclaims only after the creator has exited"
    );
}

#[test]
fn small_heap_cross_thread_page_handoffs_reclaim_at_1_8_32_creators() {
    let _g = lock();
    use crate::export::{export_mi_free, export_mi_malloc_small};

    // One representative from six distinct 8-byte size classes, including
    // both ends of Marrow's small-allocation range.
    const SIZES: [usize; 6] = [1, 9, 17, 255, 1025, 4089];

    for width in [1, 8, 32] {
        crate::membrane::drain_small_bins_for_test();
        let parent_before = crate::membrane::small_page_local_metrics_for_test();
        let start = std::sync::Arc::new(std::sync::Barrier::new(width));
        let finish = std::sync::Arc::new(std::sync::Barrier::new(width));
        let mut creators = Vec::with_capacity(width);
        for _ in 0..width {
            let start = std::sync::Arc::clone(&start);
            let finish = std::sync::Arc::clone(&finish);
            creators.push(std::thread::spawn(move || {
                start.wait();
                let before = crate::membrane::small_page_local_metrics_for_test();
                let blocks = SIZES.map(|size| {
                    let block = export_mi_malloc_small(size);
                    assert!(!block.is_null(), "class {size} allocation must succeed");
                    block.expose_provenance()
                });
                let after = crate::membrane::small_page_local_metrics_for_test();
                // Keep every creator's page owner live until all peers have
                // allocated. `join` then proves its TLS destructor releases
                // that owner before the foreign thread frees the blocks.
                finish.wait();
                (blocks, before, after)
            }));
        }

        let blocks = creators
            .into_iter()
            .flat_map(|creator| {
                let (blocks, before, after) = creator.join().expect("small-page creator");
                assert_eq!(
                    after.0,
                    before.0 + SIZES.len(),
                    "width {width} creates one local page per creator and class"
                );
                assert_eq!(
                    after.1, before.1,
                    "width {width} creator keeps every page live while foreign blocks remain"
                );
                blocks
            })
            .collect::<Vec<_>>();

        for address in blocks {
            let block = core::ptr::with_exposed_provenance_mut::<core::ffi::c_void>(address);
            export_mi_free(block);
        }
        crate::membrane::drain_small_bins_for_test();

        let after = crate::membrane::small_page_local_metrics_for_test();
        assert_eq!(
            after.0, parent_before.0,
            "the foreign-draining parent does not mint a page"
        );
        assert_eq!(
            after.1,
            parent_before.1 + width * SIZES.len(),
            "width {width} reclaims every creator page only after its foreign handoffs drain"
        );
    }
}

#[test]
fn small_heap_concurrent_ring_handoffs_reclaim_at_1_8_32_threads() {
    let _g = lock();
    use crate::export::{export_mi_free, export_mi_malloc_small};

    // These represent six distinct classes. Nine blocks per class pressure
    // the eight-block deferred-free cache while fitting even the largest class
    // into one 64 KiB page.
    const SIZES: [usize; 6] = [1, 9, 17, 255, 1025, 4089];
    const BLOCKS_PER_CLASS: usize = 9;

    for width in [1, 8, 32] {
        crate::membrane::drain_small_bins_for_test();
        let start = std::sync::Arc::new(std::sync::Barrier::new(width));
        let allocations_ready = std::sync::Arc::new(std::sync::Barrier::new(width));
        let mut senders = Vec::with_capacity(width);
        let mut receivers = Vec::with_capacity(width);
        for _ in 0..width {
            let (sender, receiver) = std::sync::mpsc::channel::<Vec<usize>>();
            senders.push(sender);
            receivers.push(receiver);
        }

        senders.rotate_left(1);
        let mut workers = Vec::with_capacity(width);
        for (receiver, successor) in receivers.into_iter().zip(senders) {
            let start = std::sync::Arc::clone(&start);
            let allocations_ready = std::sync::Arc::clone(&allocations_ready);
            workers.push(std::thread::spawn(move || {
                let before = crate::membrane::small_page_local_metrics_for_test();
                start.wait();
                let mut blocks = Vec::with_capacity(SIZES.len() * BLOCKS_PER_CLASS);
                for size in SIZES {
                    for _ in 0..BLOCKS_PER_CLASS {
                        let block = export_mi_malloc_small(size);
                        assert!(!block.is_null(), "class {size} allocation must succeed");
                        blocks.push(block.expose_provenance());
                    }
                }

                // Every thread owns a live page set before the ring exchange;
                // each receiver then frees a peer's allocations concurrently.
                allocations_ready.wait();
                successor.send(blocks).expect("ring successor is live");
                for address in receiver.recv().expect("ring predecessor is live") {
                    let block =
                        core::ptr::with_exposed_provenance_mut::<core::ffi::c_void>(address);
                    export_mi_free(block);
                }
                crate::membrane::drain_small_bins_for_test();
                (before, crate::membrane::small_page_local_metrics_for_test())
            }));
        }

        let mut reclaimed_pages = 0;
        for worker in workers {
            let (before, after) = worker.join().expect("concurrent small-page handoff worker");
            assert_eq!(
                after.0,
                before.0 + SIZES.len(),
                "width {width}: each worker creates one page per class"
            );
            reclaimed_pages += after.1 - before.1;
        }
        assert_eq!(
            reclaimed_pages,
            width * SIZES.len(),
            "width {width}: concurrent owner and block releases reclaim every page exactly once"
        );
    }
}

#[test]
fn small_heap_all_class_ring_handoffs_reclaim_at_1_8_32_threads() {
    let _g = lock();
    use crate::export::{export_lean_alloc_small, export_lean_free_small};

    const CLASS_COUNT: usize = 512;

    for width in [1, 8, 32] {
        crate::membrane::drain_small_bins_for_test();
        let round_start = std::sync::Arc::new(std::sync::Barrier::new(width));
        let allocations_ready = std::sync::Arc::new(std::sync::Barrier::new(width));
        let round_finished = std::sync::Arc::new(std::sync::Barrier::new(width));
        let mut senders = Vec::with_capacity(width);
        let mut receivers = Vec::with_capacity(width);
        for _ in 0..width {
            let (sender, receiver) = std::sync::mpsc::channel::<usize>();
            senders.push(sender);
            receivers.push(receiver);
        }

        let senders = std::sync::Arc::new(senders);
        let mut workers = Vec::with_capacity(width);
        for (worker_index, receiver) in receivers.into_iter().enumerate() {
            let round_start = std::sync::Arc::clone(&round_start);
            let allocations_ready = std::sync::Arc::clone(&allocations_ready);
            let round_finished = std::sync::Arc::clone(&round_finished);
            let senders = std::sync::Arc::clone(&senders);
            workers.push(std::thread::spawn(move || {
                let before = crate::membrane::small_page_local_metrics_for_test();
                crate::membrane::set_heartbeats(0);
                for (class_index, size) in (8usize..=4096).step_by(8).enumerate() {
                    // One class at a time bounds the peak live-page footprint
                    // to `width`, while still forcing every exact class
                    // through a concurrent owner-to-foreign-free handoff.
                    // Each addition modulo `width` is a permutation, so the
                    // class-varying stride keeps one incoming block per
                    // worker while covering more than one fixed neighbor.
                    round_start.wait();
                    let size = u32::try_from(size).expect("small class fits c_uint");
                    let block = export_lean_alloc_small(size, size / 8 - 1);
                    assert!(!block.is_null(), "class {size} allocation must succeed");
                    allocations_ready.wait();
                    let stride = if width == 1 {
                        0
                    } else {
                        class_index % (width - 1) + 1
                    };
                    senders[(worker_index + stride) % width]
                        .send(block.expose_provenance())
                        .expect("ring successor is live");
                    let foreign = receiver.recv().expect("ring predecessor is live");
                    let foreign =
                        core::ptr::with_exposed_provenance_mut::<core::ffi::c_void>(foreign);
                    export_lean_free_small(foreign);
                    crate::membrane::drain_small_bins_for_test();
                    round_finished.wait();
                }
                (
                    before,
                    crate::membrane::small_page_local_metrics_for_test(),
                    crate::membrane::get_num_heartbeats(),
                )
            }));
        }

        let mut allocated_pages = 0;
        let mut reclaimed_pages = 0;
        for worker in workers {
            let (before, after, heartbeats) = worker.join().expect("all-class ring handoff worker");
            assert_eq!(
                after.0,
                before.0 + CLASS_COUNT,
                "width {width}: every exact class creates one local page"
            );
            allocated_pages += after.0 - before.0;
            // A page's terminal release may be attributed to its creator
            // rather than the worker that drained the foreign free, so only
            // the matrix-wide sum is a stable semantic observation.
            reclaimed_pages += after.1 - before.1;
            assert_eq!(
                heartbeats, CLASS_COUNT as u64,
                "width {width}: foreign freeing cannot lose, add, or share a semantic small-allocation heartbeat"
            );
        }
        assert_eq!(
            allocated_pages,
            width * CLASS_COUNT,
            "width {width}: every exact class creates one page per worker"
        );
        assert_eq!(
            reclaimed_pages,
            width * CLASS_COUNT,
            "width {width}: every foreign handoff drains and reclaims each class page exactly once"
        );
    }
}

#[test]
fn small_heap_reentrant_tls_borrow_uses_individual_fallback() {
    let _g = lock();
    use crate::export::{export_lean_small_mem_size, export_mi_free};

    crate::membrane::drain_small_bins_for_test();
    let before = crate::membrane::small_page_local_metrics_for_test();
    let block = crate::membrane::reentrant_small_alloc_for_test(17).cast::<core::ffi::c_void>();
    assert!(
        !block.is_null(),
        "a reentrant small allocation keeps the raw heap contract"
    );
    assert_eq!(
        export_lean_small_mem_size(block),
        17,
        "the individual fallback retains the logical-size prefix"
    );
    assert_eq!(
        crate::membrane::small_page_local_metrics_for_test(),
        before,
        "a reentrant fallback does not mint a TLS-owned page"
    );

    export_mi_free(block);
    assert_eq!(
        crate::membrane::small_bin_depth_for_test(17),
        1,
        "the normal free path may defer the individually-owned fallback"
    );
    crate::membrane::drain_small_bins_for_test();
    assert_eq!(
        crate::membrane::small_page_local_metrics_for_test(),
        before,
        "draining the fallback cannot affect page ownership metrics"
    );
}

#[test]
fn small_heap_reentrant_tls_borrow_charges_one_semantic_tick() {
    let _g = lock();
    use crate::export::{export_lean_free_small, export_lean_small_mem_size};

    let before = crate::membrane::get_num_heartbeats();
    let block = crate::membrane::reentrant_alloc_small_for_test(17).cast::<core::ffi::c_void>();
    assert!(!block.is_null(), "the semantic small allocator stays live");
    assert_eq!(
        export_lean_small_mem_size(block),
        24,
        "alloc_small preserves the aligned small-object size through fallback"
    );
    assert_eq!(
        crate::membrane::get_num_heartbeats(),
        before + 1,
        "the semantic small-allocation entry charges exactly once despite re-entry"
    );

    export_lean_free_small(block);
    assert_eq!(
        crate::membrane::get_num_heartbeats(),
        before + 1,
        "freeing the fallback does not perturb the allocation-linked tick"
    );
    crate::membrane::drain_small_bins_for_test();
}

#[test]
fn native_scaleb_preserves_subnormal_rounding_and_canonicalizes_nan_payloads() {
    use crate::export::{export_lean_float_scaleb, export_lean_float32_scaleb};

    let exponent = |n: i32| tagged::boxi(n as u32 as usize);
    assert_eq!(
        export_lean_float_scaleb(f64::from_bits(1.0_f64.to_bits() + 1), exponent(-1075)).to_bits(),
        1
    );
    assert_eq!(
        export_lean_float32_scaleb(f32::from_bits(1.0_f32.to_bits() + 1), exponent(-150)).to_bits(),
        1
    );
    assert_eq!(
        export_lean_float_scaleb(f64::from_bits(0xfff8_0000_0000_1234), exponent(0)).to_bits(),
        0x7ff8_0000_0000_0000
    );
    assert_eq!(
        export_lean_float32_scaleb(f32::from_bits(0xffc0_1234), exponent(0)).to_bits(),
        0x7fc0_0000
    );
}

/// Every exported math function gives what its deterministic counterpart gives.
///
/// The exports are called where the compiler does not see which one it is: it may answer a call to
/// a function called `sin` itself.
#[test]
fn deterministic_bare_float_exports_route_every_pinned_symbol() {
    use crate::libm_symbols as symbols;
    use fln_libm::f32 as single;
    use std::hint::black_box;

    type Row<F> = (extern "C" fn(F) -> F, fn(F) -> F, F);
    type PairRow<F> = (extern "C" fn(F, F) -> F, fn(F, F) -> F, F, F);

    let double: [Row<f64>; 23] = [
        (symbols::export_fabs, fln_libm::abs, -2.5),
        (symbols::export_acos, fln_libm::acos, 0.25),
        (symbols::export_acosh, fln_libm::acosh, 1.25),
        (symbols::export_asin, fln_libm::asin, 0.25),
        (symbols::export_asinh, fln_libm::asinh, 0.25),
        (symbols::export_atan, fln_libm::atan, 0.25),
        (symbols::export_atanh, fln_libm::atanh, 0.25),
        (symbols::export_cbrt, fln_libm::cbrt, 8.0),
        (symbols::export_ceil, fln_libm::ceil, -2.5),
        (symbols::export_cos, fln_libm::cos, 0.25),
        (symbols::export_cosh, fln_libm::cosh, 0.25),
        (symbols::export_exp, fln_libm::exp, 0.25),
        (symbols::export_exp2, fln_libm::exp2, 0.25),
        (symbols::export_floor, fln_libm::floor, -2.5),
        (symbols::export_log, fln_libm::log, 1.25),
        (symbols::export_log10, fln_libm::log10, 1.25),
        (symbols::export_log2, fln_libm::log2, 1.25),
        (symbols::export_round, fln_libm::round, -2.5),
        (symbols::export_sin, fln_libm::sin, 0.25),
        (symbols::export_sinh, fln_libm::sinh, 0.25),
        (symbols::export_sqrt, fln_libm::sqrt, 4.0),
        (symbols::export_tan, fln_libm::tan, 0.25),
        (symbols::export_tanh, fln_libm::tanh, 0.25),
    ];
    for (row, (exported, ours, x)) in double.into_iter().enumerate() {
        let answer = black_box(exported)(x);
        assert_eq!(answer.to_bits(), ours(x).to_bits(), "f64 row {row}");
    }
    let double_pairs: [PairRow<f64>; 2] = [
        (symbols::export_atan2, fln_libm::atan2, 1.0, -1.0),
        (symbols::export_pow, fln_libm::pow, 2.0, 3.0),
    ];
    for (row, (exported, ours, x, y)) in double_pairs.into_iter().enumerate() {
        let answer = black_box(exported)(x, y);
        assert_eq!(answer.to_bits(), ours(x, y).to_bits(), "f64 pair {row}");
    }

    let singles: [Row<f32>; 23] = [
        (symbols::export_fabsf, single::abs, -2.5),
        (symbols::export_acosf, single::acos, 0.25),
        (symbols::export_acoshf, single::acosh, 1.25),
        (symbols::export_asinf, single::asin, 0.25),
        (symbols::export_asinhf, single::asinh, 0.25),
        (symbols::export_atanf, single::atan, 0.25),
        (symbols::export_atanhf, single::atanh, 0.25),
        (symbols::export_cbrtf, single::cbrt, 8.0),
        (symbols::export_ceilf, single::ceil, -2.5),
        (symbols::export_cosf, single::cos, 0.25),
        (symbols::export_coshf, single::cosh, 0.25),
        (symbols::export_expf, single::exp, 0.25),
        (symbols::export_exp2f, single::exp2, 0.25),
        (symbols::export_floorf, single::floor, -2.5),
        (symbols::export_logf, single::log, 1.25),
        (symbols::export_log10f, single::log10, 1.25),
        (symbols::export_log2f, single::log2, 1.25),
        (symbols::export_roundf, single::round, -2.5),
        (symbols::export_sinf, single::sin, 0.25),
        (symbols::export_sinhf, single::sinh, 0.25),
        (symbols::export_sqrtf, single::sqrt, 4.0),
        (symbols::export_tanf, single::tan, 0.25),
        (symbols::export_tanhf, single::tanh, 0.25),
    ];
    for (row, (exported, ours, x)) in singles.into_iter().enumerate() {
        let answer = black_box(exported)(x);
        assert_eq!(answer.to_bits(), ours(x).to_bits(), "f32 row {row}");
    }
    let single_pairs: [PairRow<f32>; 2] = [
        (symbols::export_atan2f, single::atan2, 1.0, -1.0),
        (symbols::export_powf, single::pow, 2.0, 3.0),
    ];
    for (row, (exported, ours, x, y)) in single_pairs.into_iter().enumerate() {
        let answer = black_box(exported)(x, y);
        assert_eq!(answer.to_bits(), ours(x, y).to_bits(), "f32 pair {row}");
    }
}

#[test]
fn small_heap_reentrant_semantic_fallback_is_one_tick_in_every_class() {
    let _g = lock();
    use crate::export::{export_lean_free_small, export_lean_small_mem_size};

    let (before_ticks, after_ticks, before_pages, after_pages) = std::thread::spawn(|| {
        let before_ticks = crate::membrane::get_num_heartbeats();
        let before_pages = crate::membrane::small_page_local_metrics_for_test();
        for size in (8usize..=4096).step_by(8) {
            let block =
                crate::membrane::reentrant_alloc_small_for_test(size).cast::<core::ffi::c_void>();
            assert!(
                !block.is_null(),
                "class {size} must allocate through fallback"
            );
            assert_eq!(
                export_lean_small_mem_size(block),
                u32::try_from(size).expect("small class fits c_uint"),
                "class {size} preserves its aligned ABI size"
            );
            export_lean_free_small(block);
        }
        crate::membrane::drain_small_bins_for_test();
        (
            before_ticks,
            crate::membrane::get_num_heartbeats(),
            before_pages,
            crate::membrane::small_page_local_metrics_for_test(),
        )
    })
    .join()
    .expect("all-class reentrant semantic fallback worker");

    assert_eq!(
        after_ticks,
        before_ticks + 512,
        "every exact small class charges one semantic allocation tick"
    );
    assert_eq!(
        after_pages, before_pages,
        "the reentrant individual fallbacks mint no TLS-owned pages"
    );
}

#[test]
fn small_allocator_ticks_are_width_invariant_at_1_8_32_threads() {
    let _g = lock();
    use crate::export::{export_lean_alloc_small, export_lean_free_small};

    const ROUNDS: u64 = 1_000;
    let run = |width: usize| {
        let mut workers = Vec::with_capacity(width);
        for _ in 0..width {
            workers.push(std::thread::spawn(|| {
                crate::membrane::set_heartbeats(0);
                for round in 0..ROUNDS {
                    let size = [8u32, 16, 24, 64, 4096][(round as usize) % 5];
                    let block = export_lean_alloc_small(size, size / 8 - 1);
                    assert!(!block.is_null());
                    export_lean_free_small(block);
                }
                crate::membrane::get_num_heartbeats()
            }));
        }
        workers
            .into_iter()
            .map(|worker| worker.join().expect("allocator worker"))
            .collect::<Vec<_>>()
    };

    for width in [1, 8, 32] {
        let totals = run(width);
        assert_eq!(totals.len(), width);
        assert!(
            totals.iter().all(|&ticks| ticks == ROUNDS),
            "every worker at width {width} must report exactly one tick per real small allocation: {totals:?}"
        );
    }
}

/// FL-INV-01 for fuel, stated the way `fln-8w8` states it: *"same input, same
/// tick totals"* at {1, 8, 32}.
///
/// The sibling test above is a correct and useful per-thread charging test, and
/// it is NOT this property. `HEARTBEAT` is `thread_local!`, each worker resets
/// and reads its own cell, and each performs a constant `ROUNDS` allocations —
/// so `ticks == ROUNDS` holds by construction at every width. There is no shared
/// state for the width to perturb, and the total input SCALES with the width
/// rather than being held fixed, so that assertion cannot fail for a
/// width-dependent reason.
///
/// This one holds the WORK FIXED and varies only how it is distributed: the same
/// `TOTAL` small allocations are split across 1, 8 and 32 threads, and the SUM of
/// the per-thread counters must be identical in all three cases. That is the
/// quantity a fuel-parity claim is about — a schedule-independent total — and it
/// is the one an accounting bug that double-charges under contention, or loses a
/// charge to a race on a shared backing structure, would actually move.
#[test]
fn small_allocator_tick_totals_are_schedule_independent_for_fixed_work() {
    let _g = lock();
    use crate::export::{export_lean_alloc_small, export_lean_free_small};

    // Divisible by every width under test, so each cell does the SAME work.
    const TOTAL: u64 = 3_072;

    let run_total = |width: u64| -> u64 {
        let per_worker = TOTAL / width;
        assert_eq!(
            per_worker * width,
            TOTAL,
            "work must divide evenly across {width}"
        );
        let mut workers = Vec::new();
        for _ in 0..width {
            workers.push(std::thread::spawn(move || {
                crate::membrane::set_heartbeats(0);
                for round in 0..per_worker {
                    let size = [8u32, 16, 24, 64, 4096][(round as usize) % 5];
                    let block = export_lean_alloc_small(size, size / 8 - 1);
                    assert!(!block.is_null());
                    export_lean_free_small(block);
                }
                crate::membrane::get_num_heartbeats()
            }));
        }
        workers
            .into_iter()
            .map(|worker| worker.join().expect("allocator worker"))
            .sum()
    };

    let one = run_total(1);
    assert_eq!(
        one, TOTAL,
        "the single-threaded control must charge exactly one tick per allocation; \
         without this the equalities below could hold at a uniformly wrong value"
    );
    for width in [8u64, 32] {
        assert_eq!(
            run_total(width),
            one,
            "the same {TOTAL} allocations split across {width} threads charged a \
             different total than at width 1; fuel is schedule-dependent"
        );
    }
}

#[test]
fn small_allocator_all_class_fuel_wraps_at_1_8_32_threads() {
    let _g = lock();
    use crate::export::{export_lean_alloc_small, export_lean_free_small};

    const CLASSES: u64 = 512;
    const WRAP_SEED: u64 = u64::MAX - (CLASSES - 1);
    let run = |width: usize| {
        let mut workers = Vec::with_capacity(width);
        for _ in 0..width {
            workers.push(std::thread::spawn(|| {
                crate::membrane::set_heartbeats(WRAP_SEED);
                for size in (8u32..=4096).step_by(8) {
                    let block = export_lean_alloc_small(size, size / 8 - 1);
                    assert!(!block.is_null(), "class {size} remains allocatable at wrap");
                    export_lean_free_small(block);
                }
                crate::membrane::get_num_heartbeats()
            }));
        }
        workers
            .into_iter()
            .map(|worker| worker.join().expect("fuel-wrap allocator worker"))
            .collect::<Vec<_>>()
    };

    for width in [1, 8, 32] {
        let totals = run(width);
        assert_eq!(totals.len(), width);
        assert!(
            totals.iter().all(|&ticks| ticks == 0),
            "all {CLASSES} exact small classes must wrap the unsigned heartbeat at width {width}: {totals:?}"
        );
    }
}

#[test]
fn export_alloc_object_marks_big_path_and_frees() {
    let _g = lock();
    use crate::export::{export_lean_alloc_object, export_lean_free_object};
    let o = export_lean_alloc_object(64);
    assert!(!o.is_null());
    // Header init through the internal twin, then release through the
    // exported category dispatch.
    // SAFETY: `o` was minted by this crate's own exported allocator and
    // asserted non-null above; the test owns it exclusively until it frees it
    // below, and `lock()` serialises the heap-observing tests.
    // UNSAFE-LEDGER: FLN-UL-0103
    #[allow(unsafe_code)]
    unsafe {
        assert_eq!(
            (&raw const (*o).m_cs_sz).read(),
            0,
            "big path marks cs_sz=0"
        );
        crate::rc::init_st_header(o, contract::TAG_SCALAR_ARRAY, 1);
        let a = o.cast::<LeanSarrayObject>();
        (&raw mut (*a).m_size).write(0);
        (&raw mut (*a).m_capacity).write(64 - size_of::<LeanSarrayObject>());
    }
    export_lean_free_object(o);
}

#[test]
fn export_string_constructors_match_pin_semantics() {
    let _g = lock();
    use crate::export::{
        export_lean_dec_ref_cold, export_lean_mk_ascii_string_unchecked, export_lean_mk_string,
        export_lean_mk_string_from_bytes, export_lean_object_byte_size,
        export_lean_object_data_byte_size, export_lean_string_eq_cold,
    };
    // SAFETY: every object here is minted by this crate's own constructors from
    // literals that satisfy their contracts, is owned exclusively by this test,
    // and is released through the exported cold path before the block ends;
    // `lock()` serialises the heap-observing tests.
    // UNSAFE-LEDGER: FLN-UL-0104
    #[allow(unsafe_code)]
    unsafe {
        // Valid UTF-8: codepoints counted, NUL appended, size = bytes + 1.
        let s = export_lean_mk_string(c"h\u{e9}llo".as_ptr());
        let (size, cap, len, bytes) = crate::object::string_fields(s);
        assert_eq!((size, cap, len), (7, 7, 5), "é is two bytes, five chars");
        assert_eq!(&bytes[..6], "héllo".as_bytes());
        assert_eq!(bytes[6], 0);
        assert_eq!(
            export_lean_object_byte_size(s),
            size_of::<LeanStringObject>() + 7
        );
        assert_eq!(
            export_lean_object_data_byte_size(s),
            size_of::<LeanStringObject>() + 7
        );
        // eq_cold: equal bytes true, same-size different bytes false.
        let t = export_lean_mk_string(c"h\u{e9}llo".as_ptr());
        let u = export_lean_mk_string(c"h\u{e9}llp".as_ptr());
        assert!(export_lean_string_eq_cold(s, t));
        assert!(!export_lean_string_eq_cold(s, u));
        // ASCII unchecked: byte count is the codepoint count by fiat.
        let a = export_lean_mk_ascii_string_unchecked(c"abc".as_ptr());
        let (asize, _, alen, _) = crate::object::string_fields(a);
        assert_eq!((asize, alen), (4, 3));
        for o in [s, t, u, a] {
            export_lean_dec_ref_cold(o);
        }
        // Lossy recovery vectors (object.cpp:1989-2012 semantics):
        // one invalid byte mid-string -> U+FFFD, count includes it.
        let v1 = b"ab\xFFcd";
        let r1 = export_lean_mk_string_from_bytes(v1.as_ptr().cast(), v1.len());
        let (_, _, l1, b1) = crate::object::string_fields(r1);
        assert_eq!(&b1[..b1.len() - 1], "ab\u{FFFD}cd".as_bytes());
        assert_eq!(l1, 5);
        // stray continuation at the start.
        let v2 = b"\x80abc";
        let r2 = export_lean_mk_string_from_bytes(v2.as_ptr().cast(), v2.len());
        let (_, _, l2, b2) = crate::object::string_fields(r2);
        assert_eq!(&b2[..b2.len() - 1], "\u{FFFD}abc".as_bytes());
        assert_eq!(l2, 4);
        // truncated 4-byte sequence: continuations are skipped as one char.
        let v3 = b"\xF0\x9F\x92";
        let r3 = export_lean_mk_string_from_bytes(v3.as_ptr().cast(), v3.len());
        let (_, _, l3, b3) = crate::object::string_fields(r3);
        assert_eq!(&b3[..b3.len() - 1], "\u{FFFD}".as_bytes());
        assert_eq!(l3, 1);
        for o in [r1, r2, r3] {
            export_lean_dec_ref_cold(o);
        }
    }
}

#[test]
fn export_utf8_strlen_quirks_are_bug_compatible() {
    let _g = lock();
    use crate::export::{export_lean_utf8_n_strlen, export_lean_utf8_strlen};
    // Valid text: codepoints.
    assert_eq!(export_lean_utf8_strlen(c"h\u{e9}llo".as_ptr()), 5);
    assert_eq!(export_lean_utf8_strlen(c"".as_ptr()), 0);
    // The pin's quirk (utf8.cpp:29-32): 0xFF is size 1, so garbage counts.
    let g1 = b"\xFFabc";
    assert_eq!(export_lean_utf8_n_strlen(g1.as_ptr().cast(), g1.len()), 4);
    // A lead byte overstating its size jumps the cursor PAST the buffer end
    // and the walk still terminates with the partial count (bounded variant).
    let g2 = b"a\xC3";
    assert_eq!(export_lean_utf8_n_strlen(g2.as_ptr().cast(), g2.len()), 2);
    let g3 = b"ab\xE2\x82";
    assert_eq!(export_lean_utf8_n_strlen(g3.as_ptr().cast(), g3.len()), 3);
}

#[test]
fn export_panic_fn_balances_ownership_and_returns_default() {
    let _g = lock();
    use crate::export::{
        export_lean_dec_ref_cold, export_lean_mk_string, export_lean_panic_fn,
        export_lean_panic_fn_borrowed, export_lean_set_panic_messages,
    };
    // Quiet: the message plane is exercised by the gauntlet lane with real
    // process boundaries; here we assert the ownership contract only.
    export_lean_set_panic_messages(false);
    // SAFETY: both objects are minted by this crate's own constructors and owned
    // exclusively by this test; the ownership contract under assertion is
    // exactly which of them the exported panic path consumes, and each is
    // released once. `lock()` serialises the heap-observing tests.
    // UNSAFE-LEDGER: FLN-UL-0105
    #[allow(unsafe_code)]
    unsafe {
        let default_val = crate::object::alloc_ctor(0, 0, 0);
        let msg = export_lean_mk_string(c"boom".as_ptr());
        // Consuming form: msg is freed, default passes through untouched.
        let out = export_lean_panic_fn(default_val, msg);
        assert_eq!(out, default_val);
        assert_eq!(crate::rc::read_header(default_val).rc, 1);
        // Borrowed form: default retained before delegation.
        let msg2 = export_lean_mk_string(c"boom2".as_ptr());
        let out2 = export_lean_panic_fn_borrowed(default_val, msg2);
        assert_eq!(out2, default_val);
        assert_eq!(crate::rc::read_header(default_val).rc, 2);
        crate::rc::dec_ref(default_val);
        export_lean_dec_ref_cold(default_val);
    }
    export_lean_set_panic_messages(true);
}

#[test]
fn export_heartbeat_is_thread_local_counting() {
    let _g = lock();
    use crate::export::{
        export_lean_big_uint64_to_nat, export_lean_dec_ref_cold, export_lean_inc_heartbeat,
        export_lean_io_get_num_heartbeats, export_lean_io_set_heartbeats,
        export_lean_uint64_of_big_nat,
    };

    let unit = export_lean_io_set_heartbeats(tagged::boxi(0));
    assert_eq!(tagged::unbox(unit), 0);
    for _ in 0..5 {
        export_lean_inc_heartbeat();
    }
    assert_eq!(crate::membrane::get_num_heartbeats(), 5);
    assert_eq!(tagged::unbox(export_lean_io_get_num_heartbeats()), 5);

    // A fresh thread starts its own counter (LEAN_THREAD_VALUE semantics).
    std::thread::spawn(|| {
        assert_eq!(tagged::unbox(export_lean_io_get_num_heartbeats()), 0);
        export_lean_inc_heartbeat();
        assert_eq!(tagged::unbox(export_lean_io_get_num_heartbeats()), 1);
        let unit = export_lean_io_set_heartbeats(tagged::boxi(9));
        assert_eq!(tagged::unbox(unit), 0);
        assert_eq!(tagged::unbox(export_lean_io_get_num_heartbeats()), 9);
    })
    .join()
    .expect("heartbeat thread");
    assert_eq!(crate::membrane::get_num_heartbeats(), 5);

    // The u64 boundary takes the heap-Nat arm. The getter snapshots first,
    // then its returned big Nat is itself one small allocation: MAX wraps to
    // zero in the live counter while the returned value remains MAX.
    let maximum = export_lean_big_uint64_to_nat(u64::MAX);
    let unit = export_lean_io_set_heartbeats(maximum);
    assert_eq!(tagged::unbox(unit), 0);
    let snapshot = export_lean_io_get_num_heartbeats();
    assert!(!tagged::is_scalar(snapshot));
    assert_eq!(export_lean_uint64_of_big_nat(snapshot), u64::MAX);
    assert_eq!(crate::membrane::get_num_heartbeats(), 0);
    export_lean_dec_ref_cold(snapshot);

    let unit = export_lean_io_set_heartbeats(tagged::boxi(0));
    assert_eq!(tagged::unbox(unit), 0);
}

#[test]
fn marrow_small_objects_charge_and_big_objects_do_not() {
    let _g = lock();
    let before = crate::membrane::get_num_heartbeats();

    let small = Obj::mk_ref(Obj::mk_nat(7));
    assert_eq!(
        crate::membrane::get_num_heartbeats(),
        before + 1,
        "a Marrow small-object constructor charges one allocation tick"
    );
    drop(small);

    let big = Obj::mk_array(Vec::new());
    assert_eq!(
        crate::membrane::get_num_heartbeats(),
        before + 1,
        "the Reference heartbeat law does not charge a big allocation"
    );
    drop(big);
}

#[test]
fn export_dec_ref_cold_tears_down_graphs() {
    let _g = lock();
    use crate::export::export_lean_dec_ref_cold;
    // SAFETY: the whole object graph is built here by this crate's own
    // constructors and is owned exclusively by this test; the single
    // `dec_ref_cold` at the root is the only release, which is the property
    // under test. `lock()` serialises the heap-observing tests.
    // UNSAFE-LEDGER: FLN-UL-0106
    #[allow(unsafe_code)]
    unsafe {
        // ctor(ctor(string), string) torn down through the exported cold path.
        let inner_s = crate::object::mk_string_unchecked(b"leaf", 4);
        let inner = crate::object::alloc_ctor(1, 1, 0);
        crate::object::ctor_set(inner, 0, inner_s);
        let outer_s = crate::object::mk_string_unchecked(b"leaf2", 5);
        let outer = crate::object::alloc_ctor(0, 2, 0);
        crate::object::ctor_set(outer, 0, inner);
        crate::object::ctor_set(outer, 1, outer_s);
        export_lean_dec_ref_cold(outer);
    }
}

#[test]
fn export_mark_persistent_via_c_surface() {
    let _g = lock();
    use crate::export::export_lean_mark_persistent;
    // SAFETY: the string and ctor are minted by this crate's own constructors
    // and owned exclusively by this test; marking them persistent is the
    // operation under test and is applied to objects this block created.
    // `lock()` serialises the heap-observing tests.
    // UNSAFE-LEDGER: FLN-UL-0107
    #[allow(unsafe_code)]
    unsafe {
        let s = crate::object::mk_string_unchecked(b"p", 1);
        let o = crate::object::alloc_ctor(0, 1, 0);
        crate::object::ctor_set(o, 0, s);
        export_lean_mark_persistent(o);
        assert_eq!(crate::rc::read_header(o).rc, 0);
        assert_eq!(crate::rc::read_header(s).rc, 0);
        // Persistent objects are never freed; the blocks leak by design here
        // exactly as compact-region residents would.
    }
}

#[test]
fn export_platform_and_byte_array_roundtrip() {
    let _g = lock();
    use crate::export::{
        export_lean_dec_ref_cold, export_lean_mk_string, export_lean_string_from_utf8_unchecked,
        export_lean_string_to_utf8, export_lean_system_platform_nbits,
    };
    assert_eq!(
        tagged::unbox(export_lean_system_platform_nbits(tagged::boxi(0))),
        64
    );
    // SAFETY: the string is minted from a NUL-terminated literal through this
    // crate's own exported constructor and is owned exclusively by this test;
    // each conversion in the roundtrip consumes or borrows exactly as its
    // contract states. `lock()` serialises the heap-observing tests.
    // UNSAFE-LEDGER: FLN-UL-0112
    #[allow(unsafe_code)]
    unsafe {
        // String -> ByteArray -> String roundtrip; both conversions consume, so
        // the caller keeps its string only by holding a reference of its own.
        let s = export_lean_mk_string(c"h\u{e9}llo".as_ptr());
        crate::rc::inc_ref_n(s, 1);
        let ba = export_lean_string_to_utf8(s);
        assert!(
            (&raw const (*s).m_rc).read() == 1,
            "the conversion released its reference"
        );
        let (elem, size, _cap, _) = crate::object::sarray_fields(ba);
        assert_eq!((elem, size), (1, 6), "content bytes only, no NUL");
        let s2 = export_lean_string_from_utf8_unchecked(ba);
        let (sz2, _, len2, bytes2) = crate::object::string_fields(s2);
        assert_eq!((sz2, len2), (7, 5));
        assert_eq!(&bytes2[..6], "héllo".as_bytes());
        export_lean_dec_ref_cold(s);
        export_lean_dec_ref_cold(s2);
    }
}

/// An index beyond a machine word is past every end, and the result is owned by
/// the caller even then: `s` itself is only borrowed.
#[test]
fn export_string_extract_owns_its_result_for_huge_indices() {
    let _g = lock();
    use crate::export::{
        export_lean_dec_ref_cold, export_lean_mk_string, export_lean_nat_pow,
        export_lean_string_utf8_extract,
    };
    // SAFETY: every object is minted here and released once; `s` is borrowed by
    // each call. `lock()` serialises the heap-observing tests.
    // UNSAFE-LEDGER: FLN-UL-0737
    #[allow(unsafe_code)]
    unsafe {
        let s = export_lean_mk_string(c"h\u{e9}llo".as_ptr());
        let huge = export_lean_nat_pow(tagged::boxi(2), tagged::boxi(70));
        assert!(!tagged::is_scalar(huge));
        for (start, end, expected) in [
            (tagged::boxi(1), huge, "\u{e9}llo"),
            (tagged::boxi(0), huge, "h\u{e9}llo"),
            (huge, huge, ""),
            (huge, tagged::boxi(3), ""),
        ] {
            let part = export_lean_string_utf8_extract(s, start, end);
            assert_ne!(part, s, "the borrowed string is never handed out");
            let (size, _, _, bytes) = crate::object::string_fields(part);
            assert_eq!(&bytes[..size - 1], expected.as_bytes());
            export_lean_dec_ref_cold(part);
        }
        export_lean_dec_ref_cold(huge);
        export_lean_dec_ref_cold(s);
    }
}

/// The pin answers the powers of 0 and 1 at any exponent, where every other
/// base panics above `UINT_MAX`.
#[test]
fn export_nat_pow_answers_bases_zero_and_one_at_any_exponent() {
    let _g = lock();
    use crate::export::export_lean_nat_pow;
    let big = tagged::boxi(u32::MAX as usize + 1);
    for base in [0, 1] {
        assert_eq!(
            export_lean_nat_pow(tagged::boxi(base), big),
            tagged::boxi(base)
        );
        let one = tagged::boxi(1);
        assert_eq!(
            export_lean_nat_pow(tagged::boxi(base), tagged::boxi(0)),
            one
        );
    }
    assert_eq!(
        export_lean_nat_pow(tagged::boxi(3), tagged::boxi(4)),
        tagged::boxi(81)
    );
}

// ================================================================ slice 2: array/byte-array/string-conversion exports

#[test]
fn export_array_list_roundtrip_and_push_laws() {
    let _g = lock();
    use crate::export::{
        export_lean_array_mk, export_lean_array_push, export_lean_array_to_list,
        export_lean_dec_ref_cold,
    };
    // SAFETY: the list is built here from boxed scalars, so every node is this
    // test's own and exclusively owned; the Array/List conversions consume and
    // produce objects of the shapes their contracts require, and the result is
    // released once. `lock()` serialises the heap-observing tests.
    // UNSAFE-LEDGER: FLN-UL-0131
    #[allow(unsafe_code)]
    unsafe {
        // List [10, 20, 30] (boxed) -> Array -> List roundtrip.
        let mut lst = tagged::boxi(0);
        for v in [30usize, 20, 10] {
            let cell = crate::object::alloc_ctor(1, 2, 0);
            crate::object::ctor_set(cell, 0, tagged::boxi(v));
            crate::object::ctor_set(cell, 1, lst);
            lst = cell;
        }
        let a = export_lean_array_mk(lst);
        let (sz, cap) = crate::object::array_fields(a);
        assert_eq!((sz, cap), (3, 3));
        assert_eq!(tagged::unbox(crate::object::array_get(a, 0)), 10);
        assert_eq!(tagged::unbox(crate::object::array_get(a, 2)), 30);
        let back = export_lean_array_to_list(a);
        let mut cur = back;
        let mut seen = Vec::new();
        while !tagged::is_scalar(cur) {
            seen.push(tagged::unbox(crate::object::ctor_get(cur, 0)));
            cur = crate::object::ctor_get(cur, 1);
        }
        assert_eq!(seen, vec![10, 20, 30]);
        export_lean_dec_ref_cold(back);

        // Push growth law from (0,0): (cap+1)*2 exactly when full (exclusive).
        let mut arr = crate::object::alloc_array(0, 0);
        for (i, expect_cap) in [(0usize, 2usize), (1, 2), (2, 6)] {
            arr = export_lean_array_push(arr, tagged::boxi(i));
            let (s, c) = crate::object::array_fields(arr);
            assert_eq!((s, c), (i + 1, expect_cap), "push {i}");
        }
        // Shared push: retain, push -> nonlinear copy, original untouched.
        crate::rc::inc_ref_n(arr, 1);
        let pushed = export_lean_array_push(arr, tagged::boxi(9));
        assert_ne!(pushed, arr, "shared push copies");
        assert_eq!(crate::object::array_fields(arr).0, 3);
        let (psz, pcap) = crate::object::array_fields(pushed);
        assert_eq!((psz, pcap), (4, 14), "nonlinear expand law (6+1)*2");
        export_lean_dec_ref_cold(pushed);
        export_lean_dec_ref_cold(arr);
    }
}

#[test]
fn owned_array_push_reuses_capacity_and_preserves_aliases() {
    let _guard = lock();
    shadow::enable();
    {
        let mut array = Obj::mk_array(Vec::new());
        for index in 0..2048 {
            array = array
                .try_array_push(Obj::mk_nat(index))
                .unwrap_or_else(|_| panic!("a well-formed array must support push"));
        }
        assert_eq!(array.array_view().0, 2048);
        for index in 0..2048 {
            assert_eq!(array.array_child(index).unbox(), index);
        }
        let array = array
            .try_array_push(Obj::mk_string("old element"))
            .unwrap_or_else(|_| panic!("owned child must be transferred"));
        let alias = array.clone_ref();
        let pushed = array
            .try_array_push(Obj::mk_string("new element"))
            .unwrap_or_else(|_| panic!("a shared array must support push"));
        assert_eq!(alias.array_view().0, 2049);
        assert_eq!(alias.array_child(2047).unbox(), 2047);
        assert_eq!(alias.array_child(2048).string_view().3, b"old element\0");
        assert_eq!(pushed.array_view().0, 2050);
        assert_eq!(pushed.array_child(2048).string_view().3, b"old element\0");
        assert_eq!(pushed.array_child(2049).string_view().3, b"new element\0");
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0);
    let allocations = events
        .iter()
        .filter(|event| {
            event.kind == EventKind::Alloc && event.category == Some(contract::TAG_ARRAY)
        })
        .count();
    assert!(
        allocations <= 16,
        "push copied on every append: {allocations}"
    );
    assert!(events.iter().all(|event| !matches!(
        event.kind,
        EventKind::DoubleRelease | EventKind::ForeignPointer
    )));
}

#[test]
fn owned_array_push_returns_invalid_inputs_without_consuming_them() {
    let _guard = lock();
    for invalid in [Obj::mk_nat(3), Obj::mk_string("not an array")] {
        let (original, element) = invalid
            .try_array_push(Obj::mk_string("retained"))
            .err()
            .expect("the array category must be checked before transfer");
        assert!(original.try_array_view().is_none());
        assert_eq!(element.string_view().3, b"retained\0");
    }
    let array = Obj::mk_array(vec![Obj::mk_nat(9)]);
    array.plant_array_size(2);
    let (original, element) = array
        .try_array_push(Obj::mk_nat(10))
        .err()
        .expect("an inconsistent header must retain both input handles");
    original.restore_array_size(1);
    assert_eq!(original.array_child(0).unbox(), 9);
    assert_eq!(element.unbox(), 10);
}

#[test]
fn owned_byte_array_push_reuses_capacity_and_preserves_aliases() {
    let _guard = lock();
    shadow::enable();
    {
        let array = Obj::mk_sarray(1, &[])
            .try_byte_array_push(0)
            .unwrap_or_else(|_| panic!("an empty byte array must support push"));
        assert_eq!(
            array.try_borrow_sarray_view().unwrap(),
            (1, 1, 2, [0].as_slice())
        );
        let identity = array.identity_token();
        let mut array = array
            .try_byte_array_push(1)
            .unwrap_or_else(|_| panic!("exclusive spare capacity must support push"));
        assert_eq!(array.identity_token(), identity);
        for index in 2..2048 {
            array = array
                .try_byte_array_push(u8::try_from(index % 256).unwrap())
                .unwrap_or_else(|_| panic!("a well-formed byte array must support push"));
        }
        let (element_size, size, capacity, bytes) = array.try_borrow_sarray_view().unwrap();
        assert_eq!((element_size, size, capacity), (1, 2048, 4094));
        for (index, &byte) in bytes.iter().enumerate() {
            assert_eq!(usize::from(byte), index % 256);
        }
        let alias = array.clone_ref();
        let pushed = array
            .try_byte_array_push(255)
            .unwrap_or_else(|_| panic!("a shared byte array must support push"));
        let (_, old_size, old_capacity, old) = alias.try_borrow_sarray_view().unwrap();
        let (_, new_size, new_capacity, new) = pushed.try_borrow_sarray_view().unwrap();
        assert_eq!((old_size, old_capacity), (2048, 4094));
        assert_eq!((new_size, new_capacity), (2049, 4094));
        assert_ne!(alias.identity_token(), pushed.identity_token());
        assert_eq!(&new[..old_size], old);
        assert_eq!(new[old_size], 255);
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0);
    let allocations = events
        .iter()
        .filter(|event| {
            event.kind == EventKind::Alloc && event.category == Some(contract::TAG_SCALAR_ARRAY)
        })
        .count();
    assert!(
        allocations <= 16,
        "byte push copied on every append: {allocations}"
    );
    assert!(events.iter().all(|event| !matches!(
        event.kind,
        EventKind::DoubleRelease | EventKind::ForeignPointer
    )));
}

#[test]
fn owned_byte_array_push_returns_invalid_inputs_without_consuming_them() {
    let _guard = lock();
    for invalid in [
        Obj::mk_nat(3),
        Obj::mk_string("not a byte array"),
        Obj::mk_array(Vec::new()),
        Obj::mk_sarray(2, &[1, 2]),
        Obj::mk_sarray(8, &[0; 8]),
    ] {
        let identity = invalid.identity_token();
        let original = invalid
            .try_byte_array_push(7)
            .err()
            .expect("category and byte width must be checked before transfer");
        assert_eq!(original.identity_token(), identity);
    }
    let array = Obj::mk_sarray(1, &[9]);
    array.plant_sarray_size(2);
    let original = array
        .try_byte_array_push(10)
        .err()
        .expect("an inconsistent header must retain the input handle");
    original.restore_sarray_size(1);
    assert_eq!(original.try_borrow_sarray_view().unwrap().3, &[9]);

    let array = Obj::mk_sarray(1, &[11]);
    array.plant_sarray_elem(0);
    let original = array
        .try_byte_array_push(12)
        .err()
        .expect("zero element width must retain the input handle");
    original.plant_sarray_elem(1);
    assert_eq!(original.try_borrow_sarray_view().unwrap().3, &[11]);
}

#[test]
fn export_byte_array_families_match_pin_laws() {
    let _g = lock();
    use crate::export::{
        export_lean_byte_array_data, export_lean_byte_array_mk, export_lean_byte_array_push,
        export_lean_dec_ref_cold,
    };
    // SAFETY: the array is allocated here with matching size and capacity and
    // every slot is written before it is read; the ByteArray conversions
    // consume and produce objects of the shapes their contracts require.
    // `lock()` serialises the heap-observing tests.
    // UNSAFE-LEDGER: FLN-UL-0132
    #[allow(unsafe_code)]
    unsafe {
        // Array of boxed bytes -> ByteArray -> Array roundtrip.
        let a = crate::object::alloc_array(3, 3);
        for (i, b) in [7usize, 8, 9].into_iter().enumerate() {
            crate::object::array_set_core(a, i, tagged::boxi(b));
        }
        let ba = export_lean_byte_array_mk(a);
        let (elem, sz, _, data) = crate::object::sarray_fields(ba);
        assert_eq!((elem, sz), (1, 3));
        assert_eq!(
            core::slice::from_raw_parts(data, 3),
            &[7, 8, 9],
            "byte content"
        );
        let arr2 = export_lean_byte_array_data(ba);
        assert_eq!(tagged::unbox(crate::object::array_get(arr2, 1)), 8);
        export_lean_dec_ref_cold(arr2);

        // Push growth: (size+1)*2 capacity when full.
        let mut b = crate::object::alloc_sarray(1, 0, 0);
        b = export_lean_byte_array_push(b, 0xAB);
        let (_, s1, c1, _) = crate::object::sarray_fields(b);
        assert_eq!((s1, c1), (1, 2), "min_cap*2 growth");
        b = export_lean_byte_array_push(b, 0xCD);
        let (_, s2, c2, d2) = crate::object::sarray_fields(b);
        assert_eq!((s2, c2), (2, 2));
        assert_eq!(core::slice::from_raw_parts(d2, 2), &[0xAB, 0xCD]);
        export_lean_dec_ref_cold(b);
    }
}

#[test]
fn export_string_list_roundtrip_and_hash() {
    let _g = lock();
    use crate::export::{
        export_lean_dec_ref_cold, export_lean_mk_string, export_lean_string_data,
        export_lean_string_eq_cold, export_lean_string_hash, export_lean_string_mk,
    };
    // SAFETY: the string is minted from a NUL-terminated literal through this
    // crate's own exported constructor; the extra reference this test takes is
    // matched by the releases below, so every borrow is live for its use.
    // `lock()` serialises the heap-observing tests.
    // UNSAFE-LEDGER: FLN-UL-0133
    #[allow(unsafe_code)]
    unsafe {
        let s = export_lean_mk_string(c"h\u{e9}llo".as_ptr());
        crate::rc::inc_ref_n(s, 1);
        let lst = export_lean_string_data(s); // consumes one ref
        let mut codes = Vec::new();
        let mut cur = lst;
        while !tagged::is_scalar(cur) {
            codes.push(tagged::unbox(crate::object::ctor_get(cur, 0)) as u32);
            cur = crate::object::ctor_get(cur, 1);
        }
        assert_eq!(codes, vec![0x68, 0xE9, 0x6C, 0x6C, 0x6F]);
        let s2 = export_lean_string_mk(lst); // consumes the list
        assert!(export_lean_string_eq_cold(s, s2));
        // Hash: deterministic, content-sensitive (exact parity vs the
        // Reference is pinned by the gauntlet differential).
        let t = export_lean_mk_string(c"h\u{e9}llp".as_ptr());
        assert_eq!(export_lean_string_hash(s), export_lean_string_hash(s2));
        assert_ne!(export_lean_string_hash(s), export_lean_string_hash(t));
        for o in [s, s2, t] {
            export_lean_dec_ref_cold(o);
        }
    }
}

// ================================================================ slice 3: bignum-backed Nat families

#[test]
fn export_nat_big_arithmetic_normalization_and_truncation() {
    let _g = lock();
    use crate::export::{
        export_lean_big_uint64_to_nat, export_lean_big_usize_to_nat, export_lean_cstr_to_nat,
        export_lean_dec_ref_cold, export_lean_nat_big_add, export_lean_nat_big_div,
        export_lean_nat_big_div_exact, export_lean_nat_big_eq, export_lean_nat_big_land,
        export_lean_nat_big_le, export_lean_nat_big_lor, export_lean_nat_big_lt,
        export_lean_nat_big_mod, export_lean_nat_big_mul, export_lean_nat_big_shiftr,
        export_lean_nat_big_sub, export_lean_nat_big_succ, export_lean_nat_big_xor,
        export_lean_nat_gcd, export_lean_nat_log2, export_lean_nat_overflow_mul,
        export_lean_nat_shiftl, export_lean_string_of_usize, export_lean_uint8_of_big_nat,
        export_lean_uint64_of_big_nat, export_lean_usize_of_big_nat,
    };
    // SAFETY: every value here is either a boxed scalar, which carries no
    // pointer, or an mpz minted by this crate's own constructor and owned
    // exclusively by this test; each arithmetic entry point is handed operands
    // of the shape it documents. `lock()` serialises the heap-observing tests.
    // UNSAFE-LEDGER: FLN-UL-0160
    #[allow(unsafe_code)]
    unsafe {
        let mpz_copy = |object| {
            let (alloc, size, pointer, live) = crate::object::mpz_fields(object);
            assert!(alloc >= 0 && live <= alloc as usize);
            let limbs = if live == 0 {
                Vec::new()
            } else {
                assert!(!pointer.is_null());
                core::slice::from_raw_parts(pointer, live).to_vec()
            };
            (size, limbs)
        };

        // Boundary law: MAX_SMALL_NAT boxes, MAX_SMALL_NAT+1 mints mpz.
        let max_small = tagged::MAX_SMALL_NAT;
        assert!(tagged::is_scalar(export_lean_big_usize_to_nat(max_small)));
        let big = export_lean_big_uint64_to_nat(u64::MAX);
        assert!(!tagged::is_scalar(big), "2^64-1 exceeds MAX_SMALL_NAT");
        let (sz, limbs) = mpz_copy(big);
        assert_eq!((sz, limbs.as_slice()), (1, &[u64::MAX][..]));

        // add: big + 1 = 2^64 (stays mpz, _core arm).
        let big2 = export_lean_nat_big_add(big, tagged::boxi(1));
        let (sz2, limbs2) = mpz_copy(big2);
        assert_eq!((sz2, limbs2.as_slice()), (2, &[0, 1][..]));

        // sub: 2^64 - (2^64-1) = 1 -> NORMALIZED to a boxed scalar.
        let one = export_lean_nat_big_sub(big2, big);
        assert!(tagged::is_scalar(one));
        assert_eq!(tagged::unbox(one), 1);
        // scalar - big = 0 (caller-guaranteed arm).
        assert_eq!(
            tagged::unbox(export_lean_nat_big_sub(tagged::boxi(5), big)),
            0
        );

        // mul: 0 * big normalizes to 0; big * big stays mpz.
        assert_eq!(
            tagged::unbox(export_lean_nat_big_mul(tagged::boxi(0), big)),
            0
        );
        let sq = export_lean_nat_big_mul(big, big);
        assert!(!tagged::is_scalar(sq));

        // div: scalar/big = 0; x/0 returns the boxed-zero divisor; big/big.
        assert_eq!(
            tagged::unbox(export_lean_nat_big_div(tagged::boxi(7), big)),
            0
        );
        assert_eq!(
            tagged::unbox(export_lean_nat_big_div(big, tagged::boxi(0))),
            0
        );
        assert_eq!(tagged::unbox(export_lean_nat_big_div(big2, big)), 1);

        // The remaining pinned Nat bignum surface is wired to the same
        // zero-copy views: exact division, bitwise, shifts, gcd, log2, succ.
        let succ = export_lean_nat_big_succ(big);
        assert!(export_lean_nat_big_eq(succ, big2));
        let exact = export_lean_nat_big_div_exact(big2, tagged::boxi(2));
        assert_eq!(export_lean_uint64_of_big_nat(exact), 1u64 << 63);
        assert_eq!(tagged::unbox(export_lean_nat_big_land(big2, big)), 0);
        let lor = export_lean_nat_big_lor(big2, big);
        let xor = export_lean_nat_big_xor(big2, big);
        assert!(export_lean_nat_big_eq(lor, xor));
        assert_eq!(export_lean_uint64_of_big_nat(lor), u64::MAX);
        let shifted = export_lean_nat_shiftl(tagged::boxi(3), tagged::boxi(65));
        assert_eq!(export_lean_uint64_of_big_nat(shifted), 0);
        assert_eq!(
            tagged::unbox(export_lean_nat_big_shiftr(big2, tagged::boxi(64))),
            1
        );
        assert_eq!(tagged::unbox(export_lean_nat_gcd(big2, big)), 1);
        assert_eq!(tagged::unbox(export_lean_nat_log2(big2)), 64);

        // mod: scalar%big = the scalar; x%0 returns the RETAINED input.
        assert_eq!(
            tagged::unbox(export_lean_nat_big_mod(tagged::boxi(9), big)),
            9
        );
        let before = crate::rc::read_header(big).rc;
        let same = export_lean_nat_big_mod(big, tagged::boxi(0));
        assert_eq!(same, big);
        assert_eq!(crate::rc::read_header(big).rc, before + 1, "x%0 retains");
        crate::rc::dec_ref(big);
        assert_eq!(tagged::unbox(export_lean_nat_big_mod(big2, big)), 1);

        // comparisons: representation-invariant arms + real big compares.
        assert!(!export_lean_nat_big_eq(tagged::boxi(3), big));
        assert!(export_lean_nat_big_eq(big, big));
        assert!(export_lean_nat_big_le(tagged::boxi(3), big));
        assert!(!export_lean_nat_big_le(big, tagged::boxi(3)));
        assert!(export_lean_nat_big_lt(big, big2) && !export_lean_nat_big_lt(big2, big));

        // overflow_mul: 2^40 * 2^40 = 2^80.
        let of = export_lean_nat_overflow_mul(1 << 40, 1 << 40);
        let (osz, olimbs) = mpz_copy(of);
        assert_eq!((osz, olimbs.as_slice()), (2, &[0, 1 << 16][..]));

        // cstr parse: small and 2^128 + 1.
        assert_eq!(tagged::unbox(export_lean_cstr_to_nat(c"123".as_ptr())), 123);
        let c128 = export_lean_cstr_to_nat(c"340282366920938463463374607431768211457".as_ptr());
        let (csz, climbs) = mpz_copy(c128);
        assert_eq!((csz, climbs.as_slice()), (3, &[1, 0, 1][..]));
        assert_eq!(
            tagged::unbox(export_lean_nat_shiftl(tagged::boxi(0), c128)),
            0,
            "zero short-circuits before the heap-exponent refusal"
        );
        assert_eq!(
            tagged::unbox(export_lean_nat_big_shiftr(big2, c128)),
            0,
            "the pin treats a heap right-shift exponent as clearing the value"
        );

        // truncations: lowest limb / low bits.
        assert_eq!(export_lean_uint64_of_big_nat(big), u64::MAX);
        assert_eq!(export_lean_uint8_of_big_nat(big2), 0);
        assert_eq!(export_lean_usize_of_big_nat(c128), 1);

        // string_of_usize.
        let s = export_lean_string_of_usize(9007199254740993);
        let (ssz, _, slen, sbytes) = crate::object::string_fields(s);
        assert_eq!((ssz, slen), (17, 16));
        assert_eq!(&sbytes[..16], b"9007199254740993");

        for o in [big, big2, succ, exact, lor, xor, shifted, sq, of, c128, s] {
            export_lean_dec_ref_cold(o);
        }
    }
}

#[test]
fn export_int_big_arithmetic_division_and_truncation_match_pin_laws() {
    let _g = lock();
    use crate::export::{
        export_lean_big_int_to_int, export_lean_big_int_to_nat, export_lean_big_int64_to_int,
        export_lean_big_size_t_to_int, export_lean_cstr_to_int, export_lean_dec_ref_cold,
        export_lean_int_big_add, export_lean_int_big_div, export_lean_int_big_div_exact,
        export_lean_int_big_ediv, export_lean_int_big_emod, export_lean_int_big_eq,
        export_lean_int_big_le, export_lean_int_big_lt, export_lean_int_big_mod,
        export_lean_int_big_mul, export_lean_int_big_neg, export_lean_int_big_nonneg,
        export_lean_int_big_sub, export_lean_int8_of_big_int, export_lean_int16_of_big_int,
        export_lean_int32_of_big_int, export_lean_int64_of_big_int, export_lean_isize_of_big_int,
        export_lean_uint64_of_big_nat,
    };
    // SAFETY: every heap value is minted by this crate, borrowed exactly for
    // arithmetic, and released once. The sole owned-input conversion is not
    // released again after it consumes its source. `lock()` serialises the
    // heap-observing assertions.
    // UNSAFE-LEDGER: FLN-UL-0559
    #[allow(unsafe_code)]
    unsafe {
        let scalar_int = |object| i64::from(tagged::unbox(object) as u32 as i32);
        let mpz_copy = |object| {
            let (alloc, size, pointer, live) = crate::object::mpz_fields(object);
            assert!(alloc >= 0 && live <= alloc as usize);
            let limbs = if live == 0 {
                Vec::new()
            } else {
                assert!(!pointer.is_null());
                core::slice::from_raw_parts(pointer, live).to_vec()
            };
            (size, limbs)
        };

        let pos = export_lean_cstr_to_int(c"340282366920938463463374607431768211457".as_ptr());
        let neg = export_lean_cstr_to_int(c"-340282366920938463463374607431768211457".as_ptr());
        assert_eq!(mpz_copy(pos), (3, vec![1, 0, 1]));
        assert_eq!(mpz_copy(neg), (-3, vec![1, 0, 1]));
        assert!(export_lean_int_big_nonneg(pos));
        assert!(!export_lean_int_big_nonneg(neg));

        let negated = export_lean_int_big_neg(pos);
        assert!(export_lean_int_big_eq(negated, neg));
        assert_eq!(
            scalar_int(export_lean_int_big_add(pos, neg)),
            0,
            "opposite magnitudes cancel and normalize"
        );
        let twice = export_lean_int_big_sub(pos, neg);
        assert_eq!(mpz_copy(twice), (3, vec![2, 0, 2]));

        let product = export_lean_int_big_mul(pos, tagged::boxi(3));
        assert_eq!(scalar_int(export_lean_int_big_div(product, pos)), 3);
        assert_eq!(scalar_int(export_lean_int_big_div_exact(product, pos)), 3);
        assert_eq!(
            scalar_int(export_lean_int_big_mod(neg, tagged::boxi(10))),
            -7,
            "truncating remainder keeps the dividend sign"
        );
        let euclidean_q = export_lean_int_big_ediv(neg, tagged::boxi(10));
        let euclidean_r = export_lean_int_big_emod(neg, tagged::boxi(10));
        assert_eq!(scalar_int(euclidean_r), 3);
        let q_times_ten = export_lean_int_big_mul(euclidean_q, tagged::boxi(10));
        let reconstructed = export_lean_int_big_add(q_times_ten, euclidean_r);
        assert!(export_lean_int_big_eq(reconstructed, neg));

        let before = crate::rc::read_header(neg).rc;
        let retained = export_lean_int_big_mod(neg, tagged::boxi(0));
        assert_eq!(retained, neg);
        assert_eq!(crate::rc::read_header(neg).rc, before + 1);
        crate::rc::dec_ref(retained);
        assert_eq!(crate::rc::read_header(neg).rc, before);

        assert!(export_lean_int_big_eq(pos, pos));
        assert!(!export_lean_int_big_eq(pos, neg));
        assert!(!export_lean_int_big_eq(tagged::boxi(1), pos));
        assert!(export_lean_int_big_le(neg, tagged::boxi(0)));
        assert!(export_lean_int_big_lt(neg, pos));
        assert_eq!(export_lean_int8_of_big_int(neg), -1);
        assert_eq!(export_lean_int16_of_big_int(neg), -1);
        assert_eq!(export_lean_int32_of_big_int(neg), -1);
        assert_eq!(export_lean_int64_of_big_int(neg), -1);
        assert_eq!(export_lean_isize_of_big_int(neg), -1);

        assert_eq!(
            export_lean_int_big_div(neg, tagged::boxi(0)),
            tagged::boxi(0)
        );
        assert_eq!(
            export_lean_int_big_ediv(neg, tagged::boxi(0)),
            tagged::boxi(0)
        );
        let before = crate::rc::read_header(neg).rc;
        let retained = export_lean_int_big_emod(neg, tagged::boxi(0));
        assert_eq!(retained, neg);
        assert_eq!(crate::rc::read_header(neg).rc, before + 1);
        crate::rc::dec_ref(retained);
        assert_eq!(crate::rc::read_header(neg).rc, before);

        let minus_three = export_lean_big_int64_to_int(-3);
        assert_eq!(scalar_int(export_lean_int_big_div(minus_three, neg)), 0);
        assert_eq!(scalar_int(export_lean_int_big_mod(minus_three, neg)), -3);
        assert_eq!(scalar_int(export_lean_int_big_ediv(minus_three, neg)), 1);
        let mixed_remainder = export_lean_int_big_emod(minus_three, neg);
        assert!(export_lean_int_big_nonneg(mixed_remainder));
        let mixed_product = export_lean_int_big_mul(tagged::boxi(1), neg);
        let mixed_reconstructed = export_lean_int_big_add(mixed_product, mixed_remainder);
        assert_eq!(scalar_int(mixed_reconstructed), -3);
        export_lean_dec_ref_cold(mixed_product);
        export_lean_dec_ref_cold(mixed_remainder);

        let small_boundary = if cfg!(target_pointer_width = "64") {
            i64::from(i32::MAX)
        } else {
            i64::from(i32::MAX / 2)
        };
        let normalized_small = export_lean_big_int64_to_int(small_boundary);
        assert!(tagged::is_scalar(normalized_small));
        assert_eq!(scalar_int(normalized_small), small_boundary);
        let min64 = export_lean_big_int64_to_int(i64::MIN);
        assert_eq!(export_lean_int64_of_big_int(min64), i64::MIN);

        let core_small = export_lean_big_int_to_int(-1);
        assert_eq!(mpz_copy(core_small), (-1, vec![1]));
        let size_int = export_lean_big_size_t_to_int(usize::MAX);
        assert_eq!(mpz_copy(size_int), (1, vec![usize::MAX as u64]));

        let to_nat_source =
            export_lean_cstr_to_int(c"340282366920938463463374607431768211457".as_ptr());
        let nat = export_lean_big_int_to_nat(to_nat_source);
        assert_eq!(export_lean_uint64_of_big_nat(nat), 1);

        for object in [
            pos,
            neg,
            negated,
            twice,
            product,
            euclidean_q,
            q_times_ten,
            reconstructed,
            min64,
            core_small,
            size_int,
            nat,
        ] {
            export_lean_dec_ref_cold(object);
        }
    }
}

#[test]
fn export_name_eq_walks_prefixes_exactly() {
    let _g = lock();
    use crate::export::{
        export_lean_big_uint64_to_nat, export_lean_dec_ref_cold, export_lean_name_eq,
    };
    // SAFETY: the Name node is built here with the field and scalar counts the
    // ctor layout requires, so the cached-hash slot this test reads is inside
    // the allocation, and the graph is owned exclusively by this test and
    // released once. `lock()` serialises the heap-observing tests.
    // UNSAFE-LEDGER: FLN-UL-0161
    #[allow(unsafe_code)]
    unsafe {
        // Name.str node: ctor tag 1, fields (parent, string), cached hash at
        // scalar offset 16 (lean_name_hash_ptr law).
        let mk_str_name = |parent: *mut LeanObject, text: &[u8], hash: u64| {
            let s = crate::object::mk_string_unchecked(text, text.len());
            let n = crate::object::alloc_ctor(1, 2, 8);
            crate::object::ctor_set(n, 0, parent);
            crate::object::ctor_set(n, 1, s);
            crate::object::ctor_set_scalar::<u64>(n, 16, hash);
            n
        };
        let anon = tagged::boxi(0);
        let n1 = mk_str_name(anon, b"foo", 0x1234);
        let n2 = mk_str_name(anon, b"foo", 0x1234);
        let n3 = mk_str_name(anon, b"bar", 0x1234); // same hash, different text
        let n4 = mk_str_name(anon, b"foo", 0x9999); // different hash: fast reject
        assert_eq!(export_lean_name_eq(n1, n1), 1, "pointer fast path");
        assert_eq!(export_lean_name_eq(n1, n2), 1, "structural equality");
        assert_eq!(export_lean_name_eq(n1, n3), 0, "text differs despite hash");
        assert_eq!(export_lean_name_eq(n1, n4), 0, "hash fast reject");
        assert_eq!(export_lean_name_eq(anon, n1), 0, "scalar vs node");

        // Name.num node (tag 2) with a BIG Nat component: the walk must use
        // the big-eq arm.
        let big_a = export_lean_big_uint64_to_nat(u64::MAX);
        let big_b = export_lean_big_uint64_to_nat(u64::MAX);
        let mk_num_name = |parent: *mut LeanObject, nat: *mut LeanObject, hash: u64| {
            let n = crate::object::alloc_ctor(2, 2, 8);
            crate::object::ctor_set(n, 0, parent);
            crate::object::ctor_set(n, 1, nat);
            crate::object::ctor_set_scalar::<u64>(n, 16, hash);
            n
        };
        let m1 = mk_num_name(n1, big_a, 0x77);
        let m2 = mk_num_name(n2, big_b, 0x77);
        assert_eq!(export_lean_name_eq(m1, m2), 1, "big-nat component + prefix");
        for o in [m1, m2] {
            export_lean_dec_ref_cold(o);
        }
    }
}

// ================================================================ slice 4: apply membrane + once cells

/// Closure targets for the apply tests: real extern "C" functions whose
/// pointers live in closure objects exactly as compiled Lean code's would.
mod apply_targets {
    use crate::layout::LeanObject;
    use crate::tagged;

    pub(crate) extern "C" fn add2(a: *mut LeanObject, b: *mut LeanObject) -> *mut LeanObject {
        tagged::boxi(tagged::unbox(a) + tagged::unbox(b))
    }
    pub(crate) extern "C" fn pair_sum3(
        a: *mut LeanObject,
        b: *mut LeanObject,
        c: *mut LeanObject,
    ) -> *mut LeanObject {
        tagged::boxi(tagged::unbox(a) * 100 + tagged::unbox(b) * 10 + tagged::unbox(c))
    }
    /// arity-1 returning a NEW closure (for the over-application arm).
    pub(crate) extern "C" fn make_adder(a: *mut LeanObject) -> *mut LeanObject {
        // SAFETY: reached only as a closure target invoked by the apply arms in
        // this module, which pass `a` as an owned argument. The closure is
        // allocated here with the arity and fixed-argument count `add2`
        // declares, and takes ownership of `a` in slot 0.
        // UNSAFE-LEDGER: FLN-UL-0176
        #[allow(unsafe_code)]
        unsafe {
            let c = crate::object::alloc_closure(add2 as *mut core::ffi::c_void, 2, 1);
            crate::object::closure_set(c, 0, a);
            c
        }
    }
}

#[test]
fn export_apply_arms_match_generated_semantics() {
    let _g = lock();
    use crate::export::{export_lean_apply_1, export_lean_apply_2, export_lean_apply_3};
    // SAFETY: each closure is allocated here with an arity and fixed-argument
    // count matching the `extern "C"` target it wraps, which is what makes the
    // apply arms well-formed; every closure and result is owned exclusively by
    // this test. `lock()` serialises the heap-observing tests.
    // UNSAFE-LEDGER: FLN-UL-0177
    #[allow(unsafe_code)]
    unsafe {
        // Exact application, no fixed args.
        let f = crate::object::alloc_closure(apply_targets::add2 as *mut core::ffi::c_void, 2, 0);
        let r = export_lean_apply_2(f, tagged::boxi(30), tagged::boxi(12));
        assert_eq!(tagged::unbox(r), 42);

        // Under-application: fix one arg, then exact application of the rest.
        let f =
            crate::object::alloc_closure(apply_targets::pair_sum3 as *mut core::ffi::c_void, 3, 0);
        let g = export_lean_apply_1(f, tagged::boxi(1)); // fixes a=1
        let h = crate::rc::read_header(g);
        assert_eq!(h.tag, contract::TAG_CLOSURE, "under-application curries");
        let r = export_lean_apply_2(g, tagged::boxi(2), tagged::boxi(3));
        assert_eq!(tagged::unbox(r), 123);

        // Exact application through fixed args on a SHARED closure: fixed
        // args are retained, the closure survives.
        let f =
            crate::object::alloc_closure(apply_targets::pair_sum3 as *mut core::ffi::c_void, 3, 1);
        let boxed = crate::object::mk_string_unchecked(b"witness", 7); // rc-carrying fixed arg
        crate::object::closure_set(f, 0, boxed);
        crate::rc::inc_ref_n(f, 1); // shared
        // pair_sum3 unboxes its first arg; use a boxed scalar instead:
        // rebuild with scalar fixed arg for the arithmetic, keep `boxed`
        // reachable via a second closure slot pattern instead.
        crate::rc::dec_ref(f); // undo share of the string-carrying probe
        crate::rc::dec_ref(f); // release it entirely (string freed too)
        let f =
            crate::object::alloc_closure(apply_targets::pair_sum3 as *mut core::ffi::c_void, 3, 1);
        crate::object::closure_set(f, 0, tagged::boxi(9));
        crate::rc::inc_ref_n(f, 1); // rc = 2: shared application path
        let r = export_lean_apply_2(f, tagged::boxi(8), tagged::boxi(7));
        assert_eq!(tagged::unbox(r), 987);
        assert_eq!(
            crate::rc::read_header(f).rc,
            1,
            "shared apply yields one ref"
        );
        crate::rc::dec_ref(f);

        // Over-application: arity-1 closure applied to two args — curry
        // then re-apply (apply.cpp else-if arm).
        let f =
            crate::object::alloc_closure(apply_targets::make_adder as *mut core::ffi::c_void, 1, 0);
        let r = export_lean_apply_2(f, tagged::boxi(40), tagged::boxi(2));
        assert_eq!(tagged::unbox(r), 42);

        // Erased proof: scalar f returns itself, args dropped.
        let s = crate::object::mk_string_unchecked(b"dropme", 6);
        let r = export_lean_apply_3(tagged::boxi(0), s, tagged::boxi(1), tagged::boxi(2));
        assert_eq!(tagged::unbox(r), 0);
    }
}

#[test]
fn export_once_cells_initialize_exactly_once() {
    let _g = lock();
    use crate::export::{export_lean_obj_once_cold, export_lean_uint64_once_cold};
    use std::sync::atomic::{AtomicU64, Ordering as O};
    static CALLS: AtomicU64 = AtomicU64::new(0);
    extern "C" fn init_u64() -> u64 {
        CALLS.fetch_add(1, O::SeqCst);
        0xFEED
    }
    extern "C" fn init_obj() -> *mut LeanObject {
        // SAFETY: reached only as the once-initialisation target invoked by the
        // test below. It takes no arguments and mints a fresh string from a
        // static literal whose length it states correctly, so the constructor's
        // contract is satisfied by construction.
        // UNSAFE-LEDGER: FLN-UL-0178
        #[allow(unsafe_code)]
        unsafe {
            crate::object::mk_string_unchecked(b"once", 4)
        }
    }
    // SAFETY: `cell` is a local array owned by this test, so the pointer handed
    // to the once-initialisation entry point is valid, aligned and exclusively
    // borrowed for the call; it stands in for the C-side static and outlives
    // every use here. `lock()` serialises the heap-observing tests.
    // UNSAFE-LEDGER: FLN-UL-0179
    #[allow(unsafe_code)]
    unsafe {
        // The C-side static cell: {state: i32, lock: i32} zeroed.
        let mut cell = [0i32; 2];
        let mut slot = 0u64;
        CALLS.store(0, O::SeqCst);
        let a = export_lean_uint64_once_cold(&raw mut slot, (&raw mut cell).cast(), init_u64);
        let b = export_lean_uint64_once_cold(&raw mut slot, (&raw mut cell).cast(), init_u64);
        assert_eq!((a, b, slot), (0xFEED, 0xFEED, 0xFEED));
        assert_eq!(CALLS.load(O::SeqCst), 1, "initializer ran exactly once");
        assert_eq!(cell, [1, 0], "state set, lock released");

        // Object cells persist their graph (rc = 0).
        let mut ocell = [0i32; 2];
        let mut oslot: *mut LeanObject = core::ptr::null_mut();
        let o = export_lean_obj_once_cold(&raw mut oslot, (&raw mut ocell).cast(), init_obj);
        assert_eq!(o, oslot);
        assert_eq!(
            crate::rc::read_header(o).rc,
            0,
            "once objects are persistent"
        );

        // The float pair (fln-3gv slice 8e): same core, float slots.
        use crate::export::{export_lean_float_once_cold, export_lean_float32_once_cold};
        static FCALLS: AtomicU64 = AtomicU64::new(0);
        extern "C" fn init_f32() -> f32 {
            FCALLS.fetch_add(1, O::SeqCst);
            1.5f32
        }
        extern "C" fn init_f64() -> f64 {
            FCALLS.fetch_add(1, O::SeqCst);
            2.25f64
        }
        let mut f32cell = [0i32; 2];
        let mut f32slot = 0.0f32;
        FCALLS.store(0, O::SeqCst);
        let fa =
            export_lean_float32_once_cold(&raw mut f32slot, (&raw mut f32cell).cast(), init_f32);
        let fb =
            export_lean_float32_once_cold(&raw mut f32slot, (&raw mut f32cell).cast(), init_f32);
        assert_eq!((fa, fb, f32slot), (1.5, 1.5, 1.5));
        let mut f64cell = [0i32; 2];
        let mut f64slot = 0.0f64;
        let da = export_lean_float_once_cold(&raw mut f64slot, (&raw mut f64cell).cast(), init_f64);
        let db = export_lean_float_once_cold(&raw mut f64slot, (&raw mut f64cell).cast(), init_f64);
        assert_eq!((da, db, f64slot), (2.25, 2.25, 2.25));
        assert_eq!(
            FCALLS.load(O::SeqCst),
            2,
            "each float initializer ran exactly once"
        );
    }
}

// ---------------------------------------------------------------------------
// G0-3: the closures-corpus semantics through the SAFE surface, with the RC
// shadow asserting balance per cell (bead franken_lean-7xe; the raw arms are
// 83r slice 4's, held by export_apply_arms_match_generated_semantics — these
// cells hold the covenant surface and acceptance (c) in the same breath).
// ---------------------------------------------------------------------------

mod corpus_targets {
    use crate::layout::LeanObject;
    use crate::tagged;

    /// `addN`'s body under the boxed convention: `fun n x => x + n` at
    /// saturation (fixed `n`, applied `x`).
    pub(crate) extern "C" fn add2(n: *mut LeanObject, x: *mut LeanObject) -> *mut LeanObject {
        tagged::boxi(tagged::unbox(n) + tagged::unbox(x))
    }

    /// `(· * 2)`.
    pub(crate) extern "C" fn double(x: *mut LeanObject) -> *mut LeanObject {
        tagged::boxi(tagged::unbox(x) * 2)
    }

    /// `fun x y z => x * y + z` — the corpus's ternary lambda.
    pub(crate) extern "C" fn mul_add3(
        x: *mut LeanObject,
        y: *mut LeanObject,
        z: *mut LeanObject,
    ) -> *mut LeanObject {
        tagged::boxi(tagged::unbox(x) * tagged::unbox(y) + tagged::unbox(z))
    }

    /// `fun _ => 6 * 7` — tasks.lean's `Task.spawn` body (the unit argument
    /// is the boxed scalar the manager applies).
    pub(crate) extern "C" fn six_times_seven(_u: *mut LeanObject) -> *mut LeanObject {
        tagged::boxi(6 * 7)
    }

    /// `(· + 1)` — tasks.lean's `Task.map` body.
    pub(crate) extern "C" fn succ(x: *mut LeanObject) -> *mut LeanObject {
        tagged::boxi(tagged::unbox(x) + 1)
    }
}

#[test]
fn handle_apply_reproduces_the_closures_corpus_semantics_with_rc_balance() {
    let _g = lock();
    use crate::handle::Obj;
    shadow::enable();
    {
        // corpus closures.lean line 3: `compose (addN 5) (· * 2) 10` = 25.
        // compose = fun f g x => f (g x), evaluated by chaining the safe
        // surface exactly as the corpus's saturated call tree does.
        let add5 = Obj::mk_closure_fn2(corpus_targets::add2, vec![Obj::mk_nat(5)]);
        let doubled =
            Obj::mk_closure_fn1(corpus_targets::double, vec![]).apply(vec![Obj::mk_nat(10)]);
        let composed = add5.apply(vec![doubled]);
        assert_eq!(composed.unbox(), 25, "compose (addN 5) (.*2) 10");

        // corpus line 4 shape: under-application curries — `addN 100` alone is
        // a closure with one fixed slot, and applying it later completes.
        let add100 =
            Obj::mk_closure_fn2(corpus_targets::add2, vec![]).apply(vec![Obj::mk_nat(100)]);
        assert!(!add100.is_scalar(), "under-application yields a closure");
        assert_eq!(
            add100.header().tag,
            crate::contract::TAG_CLOSURE,
            "curried value is a closure object"
        );
        assert_eq!(
            add100.apply(vec![Obj::mk_nat(4)]).unbox(),
            104,
            "addN 100 applied to 4"
        );

        // corpus line 5: `(fun x y z => x * y + z) 2 3 4` = 10 — saturation in
        // one call, and the same result arg-by-arg (over-application re-entry
        // through the chunked safe path).
        let f3 = Obj::mk_closure_fn3(corpus_targets::mul_add3, vec![]);
        assert_eq!(
            f3.apply(vec![Obj::mk_nat(2), Obj::mk_nat(3), Obj::mk_nat(4)])
                .unbox(),
            10
        );
        let g3 = Obj::mk_closure_fn3(corpus_targets::mul_add3, vec![]);
        assert_eq!(
            g3.apply(vec![Obj::mk_nat(2)])
                .apply(vec![Obj::mk_nat(3)])
                .apply(vec![Obj::mk_nat(4)])
                .unbox(),
            10,
            "one-at-a-time currying agrees with saturation"
        );
    }
    // Acceptance (c)'s instrument: every closure allocated above was freed
    // exactly once — no leak, no double-free — under the debug ownership
    // shadow. Scalars are unboxed and never enter the shadow, so live=0 is
    // the whole balance claim.
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "RC balance: every apply cell freed its objects");
}

#[test]
fn handle_apply_reproduces_the_arrays_and_strings_corpus_slices_with_rc_balance() {
    let _g = lock();
    use crate::handle::Obj;
    shadow::enable();
    {
        // arrays.lean line 3 shape: `#[1,2,3,4].map (· * 2) |>.foldl (· + ·) 0`
        // = 20 — map as apply-per-element through the safe surface, fold as a
        // chained binary apply, exactly Golem's dispatch shape.
        let arr = Obj::mk_array(vec![
            Obj::mk_nat(1),
            Obj::mk_nat(2),
            Obj::mk_nat(3),
            Obj::mk_nat(4),
        ]);
        let (size, capacity) = arr.array_view();
        assert_eq!((size, capacity), (4, 4), "capacity == size by construction");
        let mut mapped = Vec::new();
        for i in 0..size {
            let doubler = Obj::mk_closure_fn1(corpus_targets::double, vec![]);
            mapped.push(doubler.apply(vec![arr.array_child(i)]));
        }
        let mut acc = Obj::mk_nat(0);
        for m in mapped {
            let adder = Obj::mk_closure_fn2(corpus_targets::add2, vec![]);
            acc = adder.apply(vec![acc, m]);
        }
        assert_eq!(acc.unbox(), 20, "map-then-fold over the ABI array");

        // strings.lean semantics natively: the UTF-8 length law ("héllo" is 5
        // chars / 6 bytes, m_size includes NUL) and append reproducing the
        // corpus's byte-and-char accounting.
        let s = Obj::mk_string("héllo");
        let (m_size, m_capacity, m_length, bytes) = s.string_view();
        assert_eq!(m_length, 5, "char length (the corpus's .length observable)");
        assert_eq!(m_size, 7, "byte size includes the NUL");
        assert!(m_capacity >= m_size);
        assert_eq!(&bytes[..6], "héllo".as_bytes());
        let appended = Obj::mk_string(&format!("{}{}", "franken", "lean"));
        let (_, _, app_len, app_bytes) = appended.string_view();
        assert_eq!(app_len, 11);
        assert_eq!(&app_bytes[..11], b"frankenlean");

        // The ctor slice: Tree.node Tree.leaf Tree.leaf from the corpus's
        // inductive, traversed back out through ctor_child.
        let leaf = || Obj::mk_ctor(0, vec![], &[]);
        let node = Obj::mk_ctor(1, vec![leaf(), leaf()], &[]);
        assert_eq!(node.header().tag, 1);
        assert_eq!(node.ctor_child(0).header().tag, 0);
        assert_eq!(node.ctor_child(1).header().tag, 0);
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "RC balance across arrays, strings, and ctors");
}

#[test]
fn export_string_append_matches_upstream_arms() {
    let _g = lock();
    use crate::export::export_lean_string_append;
    shadow::enable();
    // SAFETY: every string below is allocated here and settled here: owned
    // references are yielded to the append exactly per lean.h:1225 (s1 owned,
    // s2 borrowed), borrowed ones dec'd at the end; field reads are within
    // live objects. `lock()` serialises the heap-observing tests.
    // UNSAFE-LEDGER: FLN-UL-0185
    #[allow(unsafe_code)]
    unsafe {
        // SHARED arm (object.cpp:2084-2096): a second reference forces the
        // fresh-alloc path — capacity EXACTLY mk_capacity(new_sz) = 2*new_sz,
        // and the shared original survives with its bytes intact.
        let s1 = crate::object::mk_string_unchecked(b"franken", 7);
        crate::rc::inc_ref_n(s1, 1); // the keeper reference
        let s2 = crate::object::mk_string_unchecked(b"lean", 4);
        let appended = export_lean_string_append(s1, s2);
        assert_ne!(appended, s1, "shared arm allocates fresh");
        let (a_size, a_cap, a_len, a_bytes) = crate::object::string_fields(appended);
        assert_eq!(&a_bytes[..11], b"frankenlean");
        assert_eq!(
            (a_size, a_len),
            (12, 11),
            "combined bytes + NUL / char count"
        );
        assert_eq!(a_cap, 24, "shared arm: capacity == 2 * new_sz exactly");
        let (_, _, _, kept) = crate::object::string_fields(s1);
        assert_eq!(&kept[..7], b"franken", "the shared original is untouched");
        crate::rc::dec_ref(s1); // drop the keeper

        // EXCLUSIVE arm, in-place: `appended` is exclusively owned with
        // capacity 24 and size 12 — room for the tail, so identity holds.
        let bang = crate::object::mk_string_unchecked(b"!", 1);
        let grown = export_lean_string_append(appended, bang);
        assert_eq!(grown, appended, "exclusive fit reuses the block in place");
        let (g_size, g_cap, g_len, g_bytes) = crate::object::string_fields(grown);
        assert_eq!(&g_bytes[..12], b"frankenlean!");
        assert_eq!((g_size, g_cap, g_len), (13, 24, 12));
        crate::rc::dec_ref(grown);
        crate::rc::dec_ref(bang);

        // EXCLUSIVE arm, grow (string_ensure_capacity, object.cpp:1966): a
        // fresh exact-capacity string must reallocate at cap + sz1 + extra,
        // and the old identity dies.
        let tight = crate::object::mk_string_unchecked(b"ab", 2); // size 3, cap 3
        let add = crate::object::mk_string_unchecked(b"cd", 2); // sz2 = 3, extra = 2
        let g2 = export_lean_string_append(tight, add);
        assert_ne!(g2, tight, "exclusive grow reallocates");
        let (z_size, z_cap, z_len, z_bytes) = crate::object::string_fields(g2);
        assert_eq!(&z_bytes[..4], b"abcd");
        assert_eq!((z_size, z_len), (5, 4));
        assert_eq!(z_cap, 3 + 3 + 2, "grow law: cap + sz1 + extra");
        crate::rc::dec_ref(g2);
        crate::rc::dec_ref(add);
        crate::rc::dec_ref(s2);
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "RC balance across all three append arms");
}

#[test]
fn export_assert_violation_format_matches_upstream() {
    let _g = lock();
    // debug.cpp:48-55 byte-for-byte: four lines, each newline-terminated, the
    // condition bare on its own line. The abort half is the crash path and is
    // deliberately not crossed in-process; the format is the testable half.
    assert_eq!(
        crate::export::format_assert_violation("plug.c", 42, "x != NULL"),
        "LEAN ASSERTION VIOLATION\nFile: plug.c\nLine: 42\nx != NULL\n"
    );
}

#[test]
#[cfg(target_os = "linux")]
fn door_loads_a_reference_built_plugin_end_to_end() {
    let _g = lock();
    use crate::door::{LoadedPlugin, RTLD_GLOBAL, RTLD_NOW};
    use std::ffi::CString;
    use std::process::Command;

    // Env-gated on the pinned toolchain (the kernel_replay pattern): the
    // committed fixture is the SOURCE plus the build protocol; the .so is
    // regenerable platform-bound output, never committed. When
    // `FLN_REQUIRE_REFERENCE` is set, a missing toolchain fails closed rather
    // than returning a hollow green (bead `franken_lean-z8j.1.22`).
    let tag = crate::contract::PIN_TAG;
    let has_toolchain =
        |dir: &std::path::Path| dir.join("lean").is_file() && dir.join("leanc").is_file();
    let bin = std::env::var_os("FLN_REFERENCE_LEAN")
        .map(std::path::PathBuf::from)
        .and_then(|p| p.parent().map(std::path::Path::to_path_buf))
        .filter(|d| has_toolchain(d))
        .or_else(|| {
            std::env::var_os("FLN_REFERENCE_LIB")
                .map(std::path::PathBuf::from)
                .and_then(|lib| lib.parent()?.parent().map(|root| root.join("bin")))
                .filter(|d| has_toolchain(d))
        })
        .or_else(|| {
            std::env::var_os("ELAN_HOME")
                .map(std::path::PathBuf::from)
                .or_else(|| {
                    std::env::var_os("HOME").map(|h| std::path::PathBuf::from(h).join(".elan"))
                })
                .map(|root| {
                    root.join("toolchains")
                        .join(format!("leanprover--lean4---{tag}"))
                        .join("bin")
                })
                .filter(|d| has_toolchain(d))
        });
    let Some(bin) = bin else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "FLN_REQUIRE_REFERENCE is set but pinned Reference toolchain {tag} (lean + leanc) is absent"
        );
        eprintln!(
            "SKIP: pinned Reference toolchain {tag} not installed (set FLN_REQUIRE_REFERENCE=1 to fail)"
        );
        return;
    };
    let plug_lean = g03_fixture("plug.lean");
    let work = std::env::temp_dir().join(format!("fln-g03-door-{}", std::process::id()));
    std::fs::create_dir_all(&work).expect("workdir");
    std::fs::copy(&plug_lean, work.join("plug.lean")).expect("fixture copy");

    let run = |cmd: &mut Command| {
        let out = cmd.output().expect("spawn");
        assert!(
            out.status.success(),
            "{:?} failed:\n{}",
            cmd,
            String::from_utf8_lossy(&out.stderr)
        );
    };
    // The receipt protocol from the plugin import census, verbatim.
    run(Command::new(bin.join("lean"))
        .current_dir(&work)
        .env_remove("LEAN_PATH")
        .env_remove("LEAN_SYSROOT")
        .env("LC_ALL", "C")
        .args(["plug.lean", "-c", "plug.c"]));
    run(Command::new(bin.join("leanc")).current_dir(&work).args([
        "-DLEAN_EXPORTING",
        "-shared",
        "-fPIC",
        "plug.c",
        "-o",
        "plug.so",
    ]));
    // The initializer shim: initialize_Init served as a leanc-compiled object
    // whose io-result construction resolves against THIS binary's exports.
    std::fs::write(
        work.join("shim.c"),
        "#include <lean/lean.h>\nLEAN_EXPORT lean_object * initialize_Init(uint8_t builtin) {\n  (void)builtin;\n  return lean_io_result_mk_ok(lean_box(0));\n}\n",
    )
    .expect("shim");
    run(Command::new(bin.join("leanc")).current_dir(&work).args([
        "-DLEAN_EXPORTING",
        "-shared",
        "-fPIC",
        "shim.c",
        "-o",
        "shim.so",
    ]));

    // Pre-seed the process-immortal stdio streams before enabling the allocation
    // shadow: v4.36.0 generated `initialize_plug` calls `lean_initialize_runtime_module()`,
    // which otherwise allocates those OnceLock-immortal streams inside the shadow window
    // when this test runs first in isolation.
    crate::stdio::initialize_streams();
    shadow::enable();
    {
        // RTLD_NOW on both loads: every undefined symbol — the census demand
        // list — must resolve at bind time against this test binary's
        // -rdynamic export surface, or the loader names the first miss.
        let cpath =
            |p: std::path::PathBuf| CString::new(p.into_os_string().into_encoded_bytes()).unwrap();
        let _shim = LoadedPlugin::open(&cpath(work.join("shim.so")), RTLD_NOW | RTLD_GLOBAL)
            .expect("the initializer shim binds against Marrow's exports");
        let plug = LoadedPlugin::open(&cpath(work.join("plug.so")), RTLD_NOW)
            .expect("the REAL Reference-built plugin binds against Marrow's exports");

        let init = plug
            .symbol(&CString::new("initialize_plug").unwrap())
            .expect("initializer");
        let add = plug
            .symbol(&CString::new("plug_add_five").unwrap())
            .expect("plug_add_five");
        let greet = plug
            .symbol(&CString::new("plug_greet").unwrap())
            .expect("plug_greet");
        // SAFETY: the census-declared signatures — initializer (uint8_t) ->
        // lean_object*, and the two boxed-convention exports; every returned
        // object is owned here and released here.
        // UNSAFE-LEDGER: FLN-UL-0189
        #[allow(unsafe_code)]
        unsafe {
            let f: extern "C" fn(u8) -> *mut LeanObject = core::mem::transmute(init);
            let res = f(1);
            assert!(!tagged::is_scalar(res), "io-result is a heap object");
            assert_eq!(crate::rc::read_header(res).tag, 0, "ok-branch ctor tag");
            crate::rc::dec_ref(res);

            // The exported functions are callable from the host over ABI
            // values: the corpus meaning holds through a REAL plugin.
            let fa: extern "C" fn(*mut LeanObject) -> *mut LeanObject = core::mem::transmute(add);
            assert_eq!(
                tagged::unbox(fa(tagged::boxi(37))),
                42,
                "addFive 37 through the membrane"
            );

            let fg: extern "C" fn(*mut LeanObject) -> *mut LeanObject = core::mem::transmute(greet);
            let s = crate::object::mk_string_unchecked(b"hello", 5);
            let out = fg(s);
            let (_, _, olen, obytes) = crate::object::string_fields(out);
            assert_eq!(&obytes[..21], b"hello from the plugin");
            assert_eq!(olen, 21, "the plugin's append ran on OUR wrapper");
            crate::rc::dec_ref(out);
        }
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "RC balance across the whole plugin round trip");
    // The per-pid workdir is scratch: reclaimed on the passing path (the census's
    // SELF_CLEANING class; a failed assert leaves it for forensics, which is the
    // class's own shape, not an accident).
    let _ = std::fs::remove_dir_all(&work);
}

#[test]
fn export_st_ref_family_matches_upstream_arms() {
    let _g = lock();
    use crate::export::{
        export_lean_st_mk_ref, export_lean_st_ref_get, export_lean_st_ref_ptr_eq,
        export_lean_st_ref_put, export_lean_st_ref_set, export_lean_st_ref_swap,
        export_lean_st_ref_take,
    };
    shadow::enable();
    // SAFETY: every object is allocated and settled here; the ref exports'
    // ownership contracts (io.cpp:1423-1532) are exercised token-for-token,
    // and `lock()` serialises the heap-observing tests.
    // UNSAFE-LEDGER: FLN-UL-0216
    #[allow(unsafe_code)]
    unsafe {
        // ST fast path: mk consumes, get duplicates, set displaces + releases.
        let v1 = crate::object::mk_string_unchecked(b"alpha", 5);
        let cell = export_lean_st_mk_ref(v1);
        let got = export_lean_st_ref_get(cell);
        assert_eq!(got, v1, "ST get returns the stored object identity");
        crate::rc::dec_ref(got);
        let v2 = crate::object::mk_string_unchecked(b"beta", 4);
        let unit = export_lean_st_ref_set(cell, v2);
        assert_eq!(crate::tagged::unbox(unit), 0, "set returns box(0)");
        // swap returns the old token and installs the new value.
        let v3 = crate::object::mk_string_unchecked(b"gamma", 5);
        let old = export_lean_st_ref_swap(cell, v3);
        let (_, _, _, old_bytes) = crate::object::string_fields(old);
        assert_eq!(&old_bytes[..4], b"beta", "swap yields the displaced value");
        crate::rc::dec_ref(old);
        // take moves the token out and leaves the slot null until re-set.
        let taken = export_lean_st_ref_take(cell);
        let (_, _, _, taken_bytes) = crate::object::string_fields(taken);
        assert_eq!(&taken_bytes[..5], b"gamma");
        let refill = crate::object::mk_string_unchecked(b"delta", 5);
        let unit2 = export_lean_st_ref_put(cell, refill);
        assert_eq!(crate::tagged::unbox(unit2), 0);
        crate::rc::dec_ref(taken);
        // identity, never value equality.
        let other_v = crate::object::mk_string_unchecked(b"delta", 5);
        let other = export_lean_st_mk_ref(other_v);
        assert_eq!(export_lean_st_ref_ptr_eq(cell, cell), 1);
        assert_eq!(
            export_lean_st_ref_ptr_eq(cell, other),
            0,
            "equal values in distinct cells are not ptr-equal"
        );
        // The maybe-mt arm: a PERSISTENT cell must take the atomic path and
        // mark stored values multi-threaded (io.cpp's global-Ref law). The
        // observable: the value stored into a persistent cell leaves the ST
        // rc regime (m_rc no longer positive after mark_mt).
        crate::rc::mark_persistent(other);
        let mt_v = crate::object::mk_string_unchecked(b"epsilon", 7);
        let unit3 = export_lean_st_ref_set(other, mt_v);
        assert_eq!(crate::tagged::unbox(unit3), 0);
        let back = export_lean_st_ref_get(other);
        let (_, _, _, back_bytes) = crate::object::string_fields(back);
        assert_eq!(
            &back_bytes[..7],
            b"epsilon",
            "persistent-cell get round-trips"
        );
        assert!(
            (&raw const (*back).m_rc).read() < 0,
            "a value stored into a persistent cell is marked multi-threaded"
        );
        crate::rc::dec_ref(back);
        crate::rc::dec_ref(cell);
        // `other` is persistent: never counted, deliberately not dec'd.
    }
    let _ = shadow::disable_and_drain();
}

#[test]
fn export_string_utf8_get_set_match_upstream_arms() {
    let _g = lock();
    use crate::export::{export_lean_string_utf8_get, export_lean_string_utf8_set};
    shadow::enable();
    // SAFETY: strings allocated and settled here; get borrows, set consumes,
    // per lean.h:1229/1255.
    // UNSAFE-LEDGER: FLN-UL-0217
    #[allow(unsafe_code)]
    unsafe {
        // h(0x68) é(0xC3 0xA9) l l o — the same vector family the hash and
        // lossy suites pin.
        let s = crate::object::mk_string_unchecked(b"h\xc3\xa9llo", 5);
        let get =
            |st: *mut LeanObject, i: usize| export_lean_string_utf8_get(st, crate::tagged::boxi(i));
        assert_eq!(get(s, 0), u32::from(b'h'));
        assert_eq!(get(s, 1), 0xE9, "two-byte scalar decodes at its first byte");
        assert_eq!(
            get(s, 2),
            u32::from('A'),
            "continuation byte is the default char"
        );
        assert_eq!(get(s, 3), u32::from(b'l'));
        assert_eq!(
            get(s, 99),
            u32::from('A'),
            "out of range is the default char"
        );
        // Exclusive ASCII-over-ASCII: in place, identity preserved.
        let s2 = export_lean_string_utf8_set(s, crate::tagged::boxi(0), u32::from(b'H'));
        assert_eq!(s2, s, "exclusive ASCII set writes in place");
        assert_eq!(get(s2, 0), u32::from(b'H'));
        // Multi-byte replacement rebuilds; codepoint length is preserved.
        let s3 = export_lean_string_utf8_set(s2, crate::tagged::boxi(1), 0x2603 /* SNOWMAN */);
        let (size3, _, len3, bytes3) = crate::object::string_fields(s3);
        assert_eq!(&bytes3[..size3 - 1], b"H\xe2\x98\x83llo");
        assert_eq!(len3, 5, "codepoint count survives the rebuild");
        assert_eq!(get(s3, 1), 0x2603);
        // Non-first-byte target returns the string unchanged.
        let s4 = export_lean_string_utf8_set(s3, crate::tagged::boxi(2), u32::from(b'x'));
        assert_eq!(s4, s3, "a continuation-byte index is a no-op");
        crate::rc::dec_ref(s4);
    }
    let _ = shadow::disable_and_drain();
}

/// fln-3gv slice 2 apply targets — safe bodies only; ownership passthrough
/// carries the non-scalar arm without touching rc.
mod task_state_targets {
    use crate::layout::LeanObject;

    /// `id` under the boxed convention: consumes `x` by returning it.
    pub(crate) extern "C" fn ident(x: *mut LeanObject) -> *mut LeanObject {
        x
    }

    /// Spawn target `fun _ => 42` under the boxed convention.
    pub(crate) extern "C" fn forty_two(_w: *mut LeanObject) -> *mut LeanObject {
        crate::tagged::boxi(42)
    }

    /// Bind target `fun v => t_captured`: releases the owned input value and
    /// returns the captured task, exercising the re-arm arm.
    // UNSAFE-LEDGER: FLN-UL-0251
    #[allow(unsafe_code)]
    pub(crate) extern "C" fn return_captured_task(
        t: *mut LeanObject,
        v: *mut LeanObject,
    ) -> *mut LeanObject {
        if !crate::tagged::is_scalar(v) {
            // SAFETY: v is the owned input value this closure consumes.
            unsafe { crate::rc::dec_ref(v) };
        }
        t
    }

    /// `fun a => pure (a * 2)` under the compiled BaseIO convention (bare
    /// result, world token ignored).
    pub(crate) extern "C" fn io_double(a: *mut LeanObject, _w: *mut LeanObject) -> *mut LeanObject {
        crate::tagged::boxi(crate::tagged::unbox(a) * 2)
    }

    /// `fun a => pure (Task.pure (a + 1))` — the bindTask target returning
    /// a task, through the safe export wrapper.
    pub(crate) extern "C" fn io_task_succ(
        a: *mut LeanObject,
        _w: *mut LeanObject,
    ) -> *mut LeanObject {
        crate::export::export_lean_task_pure(crate::tagged::boxi(crate::tagged::unbox(a) + 1))
    }

    /// Wrap a value as `Except.ok` (ctor index 1) — the shape an `IO.asTask`
    /// action's compiled `toBaseIO` composition publishes as its bare
    /// BaseIO result at this pin.
    // UNSAFE-LEDGER: FLN-UL-0265
    #[allow(unsafe_code)]
    pub(crate) fn mk_except_ok(v: *mut LeanObject) -> *mut LeanObject {
        // SAFETY: a fresh 1-field ctor is allocated and its single slot
        // initialized with the consumed `v` before the object escapes.
        unsafe {
            let r = crate::object::alloc_ctor(1, 1, 0);
            crate::object::ctor_set(r, 0, v);
            r
        }
    }

    /// `pure (a + b)` seen through `IO.asTask`: the action computes on the
    /// worker and publishes `Except.ok (a + b)` (tasks.lean line 2's shape).
    pub(crate) extern "C" fn except_ok_add(
        a: *mut LeanObject,
        b: *mut LeanObject,
        _w: *mut LeanObject,
    ) -> *mut LeanObject {
        mk_except_ok(crate::tagged::boxi(
            crate::tagged::unbox(a) + crate::tagged::unbox(b),
        ))
    }

    /// `pure (a * b)` seen through `IO.asTask` (tasks.lean line 3's shape).
    pub(crate) extern "C" fn except_ok_mul(
        a: *mut LeanObject,
        b: *mut LeanObject,
        _w: *mut LeanObject,
    ) -> *mut LeanObject {
        mk_except_ok(crate::tagged::boxi(
            crate::tagged::unbox(a) * crate::tagged::unbox(b),
        ))
    }
}

#[test]
fn export_task_promise_state_family_matches_upstream_arms() {
    let _g = lock();
    use crate::export::{
        export_lean_io_get_task_state, export_lean_option_get_or_block, export_lean_task_get,
        export_lean_task_map_core, export_lean_task_pure,
    };
    shadow::enable();
    // SAFETY: every object is allocated and settled here; the family's live
    // (managerless) arms — object.cpp:1162/1176-eager/1187-finished,
    // io.cpp:1627-some — are exercised with the shadow oracle watching the
    // ownership balance. The refusal arms terminate the process by design
    // and belong to the gauntlet's panic-parity lane, not to in-process
    // cells.
    // UNSAFE-LEDGER: FLN-UL-0226
    #[allow(unsafe_code)]
    unsafe {
        // Task.pure over a scalar: Finished at birth, single-threaded header,
        // borrowed get, state 2 before any manager is consulted.
        let t = export_lean_task_pure(crate::tagged::boxi(21));
        assert_eq!(
            export_lean_io_get_task_state(t),
            2,
            "Task.pure is born Finished (m_imp == NULL answers 2, object.cpp:1260-1263)"
        );
        assert_eq!(
            crate::export::export_lean_io_get_task_state_core(t),
            export_lean_io_get_task_state(t),
            "the _core symbol and its wrapper agree (fln-3gv slice 8e; one copy of the logic)"
        );
        assert!(
            (&raw const (*t).m_rc).read() > 0,
            "Task.pure is born single-threaded (alloc_task's lean_set_st_header arm)"
        );
        let v = export_lean_task_get(t);
        assert_eq!(
            crate::tagged::unbox(v),
            21,
            "task_get returns m_value borrowed"
        );
        let v2 = export_lean_task_get(t);
        assert_eq!(v, v2, "task_get does not consume the task or the value");

        // map_core's managerless-eager arm over a scalar payload:
        // task_pure(apply_1(f, get_own(t))) with f = (· * 2).
        let double =
            crate::object::alloc_closure(corpus_targets::double as *mut core::ffi::c_void, 1, 0);
        let t2 = export_lean_task_map_core(double, t, 0, false, false);
        assert_eq!(
            export_lean_io_get_task_state(t2),
            2,
            "the eager arm funnels through task_pure, so the result is Finished"
        );
        assert_eq!(
            crate::tagged::unbox(export_lean_task_get(t2)),
            42,
            "map_core applied f eagerly on the calling thread (object.cpp:1176)"
        );
        crate::rc::dec_ref(t2);

        // map_core over a NON-scalar payload — the arm class whose scalar
        // guards the slice-1 differential had to teach us; here the value
        // rides through get_own's inc/dec with the shadow oracle watching.
        // sync and keep_alive are both silently ignored on this arm,
        // exactly as the pin ignores them (object.cpp:1175-1178).
        let s = crate::object::mk_string_unchecked(b"alpha", 5);
        let ts = export_lean_task_pure(s);
        let ident =
            crate::object::alloc_closure(task_state_targets::ident as *mut core::ffi::c_void, 1, 0);
        let t3 = export_lean_task_map_core(ident, ts, 0, true, true);
        let out = export_lean_task_get(t3);
        assert_eq!(
            out, s,
            "identity map hands the same object through the eager arm"
        );
        assert!(
            (&raw const (*out).m_rc).read() > 0,
            "the eager arm never marks the value multi-threaded (task_pure's deliberate exception)"
        );
        crate::rc::dec_ref(t3);

        // option_get_or_block's `some` arm: the value is stolen out of the
        // consumed cell (io.cpp:1627-1631's option_ref discipline).
        let s2 = crate::object::mk_string_unchecked(b"beta", 4);
        let some = crate::object::alloc_ctor(1, 1, 0);
        crate::object::ctor_set(some, 0, s2);
        let r = export_lean_option_get_or_block(some);
        assert_eq!(
            r, s2,
            "getOrBlock! steals the value out of the consumed some cell"
        );
        crate::rc::dec_ref(r);
    }
    let _ = shadow::disable_and_drain();
}

#[test]
fn export_task_manager_family_matches_upstream_arms() {
    let _g = lock();
    use crate::export::{
        export_lean_finalize_task_manager, export_lean_init_task_manager_using,
        export_lean_io_get_task_state, export_lean_io_promise_new, export_lean_io_promise_resolve,
        export_lean_io_promise_result_opt, export_lean_task_bind_core, export_lean_task_get,
        export_lean_task_map_core, export_lean_task_spawn_core,
    };
    shadow::enable();
    /// Finalize on every exit path, so a failing assertion cannot leak a
    /// live manager into the other cells (the manager is process-global and
    /// flips the rc teardown arms).
    struct Fin;
    impl Drop for Fin {
        fn drop(&mut self) {
            export_lean_finalize_task_manager();
        }
    }
    // SAFETY: every object is allocated and settled here; the manager arms
    // of object.cpp:727-1312 are exercised end to end with the shadow
    // oracle watching, and the sync-priority cells pin the pin's
    // inline-execution ordering guarantees.
    // UNSAFE-LEDGER: FLN-UL-0252
    #[allow(unsafe_code)]
    unsafe {
        export_lean_init_task_manager_using(2);
        let _fin = Fin;

        // spawn + get: Queued -> Running -> Finished on a pooled worker;
        // get blocks until the value is published (object.cpp:1152-1160,
        // 1187-1203).
        let c = crate::object::alloc_closure(
            task_state_targets::forty_two as *mut core::ffi::c_void,
            1,
            0,
        );
        let t = export_lean_task_spawn_core(c, 0, false);
        let v = export_lean_task_get(t);
        assert_eq!(
            crate::tagged::unbox(v),
            42,
            "spawned closure ran on a worker and get returned its value"
        );
        assert_eq!(export_lean_io_get_task_state(t), 2, "finished after get");
        crate::rc::dec_ref(t);

        // The promise lifecycle: Promised (state 1) -> resolve publishes
        // some(value), marked multi-threaded, first call wins
        // (object.cpp:960-972, 1271-1312).
        let p = export_lean_io_promise_new();
        let rt = export_lean_io_promise_result_opt(p);
        assert_eq!(
            export_lean_io_get_task_state(rt),
            1,
            "an unresolved promise's task reports running (closure-less imp)"
        );
        let s = crate::object::mk_string_unchecked(b"gamma", 5);
        let unit = export_lean_io_promise_resolve(s, p);
        assert!(crate::tagged::is_scalar(unit), "resolve returns unit");
        assert_eq!(export_lean_io_get_task_state(rt), 2, "resolved is finished");
        let some_v = export_lean_task_get(rt);
        assert_eq!(
            crate::object::ctor_get(some_v, 0),
            s,
            "the resolved payload is some(value) around the exact object"
        );
        assert!(
            (&raw const (*some_v).m_rc).read() < 0,
            "resolve_core marked the published value multi-threaded (object.cpp:893)"
        );
        let s2 = crate::object::mk_string_unchecked(b"delta", 5);
        export_lean_io_promise_resolve(s2, p);
        assert_eq!(
            export_lean_task_get(rt),
            some_v,
            "the second resolve is silently dropped — only the first has an effect"
        );
        crate::rc::dec_ref(rt);
        crate::rc::dec_ref(p);

        // sync := true on an UNFINISHED promise task: the dependent joins
        // the graph Waiting (state 0), and resolve runs it INLINE before
        // returning — the ordering CancelToken.onSet relies on
        // (enqueue_core's LEAN_SYNC_PRIO arm, object.cpp:758-763).
        let p2 = export_lean_io_promise_new();
        let rt2 = export_lean_io_promise_result_opt(p2);
        let fident =
            crate::object::alloc_closure(task_state_targets::ident as *mut core::ffi::c_void, 1, 0);
        let mapped = export_lean_task_map_core(fident, rt2, 0, true, false);
        assert_eq!(
            export_lean_io_get_task_state(mapped),
            0,
            "a sync dependent of an unresolved promise is Waiting (closure present)"
        );
        export_lean_io_promise_resolve(crate::tagged::boxi(9), p2);
        assert_eq!(
            export_lean_io_get_task_state(mapped),
            2,
            "the sync dependent ran inline during resolve, before it returned"
        );
        let got = export_lean_task_get(mapped);
        assert_eq!(
            crate::tagged::unbox(crate::object::ctor_get(got, 0)),
            9,
            "identity map over some(9)"
        );
        crate::rc::dec_ref(mapped);
        crate::rc::dec_ref(p2);

        // Dropping an unresolved promise resolves its task to none
        // (deactivate_promise, object.cpp:1314-1318).
        let p3 = export_lean_io_promise_new();
        let rt3 = export_lean_io_promise_result_opt(p3);
        crate::rc::dec_ref(p3);
        assert_eq!(export_lean_io_get_task_state(rt3), 2);
        assert!(
            crate::tagged::is_scalar(export_lean_task_get(rt3)),
            "a dropped unresolved promise publishes none"
        );
        crate::rc::dec_ref(rt3);

        // bind through the RE-ARM path, made deterministic with sync:
        // resolve(p4) runs bind_fn1 inline, f returns p5's still-unfinished
        // task, so the bound task re-arms on it (run_task's NULL-sentinel
        // arm, object.cpp:874-885); resolve(p5) then finishes it inline.
        let p4 = export_lean_io_promise_new();
        let rt4 = export_lean_io_promise_result_opt(p4);
        let p5 = export_lean_io_promise_new();
        let rt5 = export_lean_io_promise_result_opt(p5);
        let fbind = crate::object::alloc_closure(
            task_state_targets::return_captured_task as *mut core::ffi::c_void,
            2,
            1,
        );
        crate::object::closure_set(fbind, 0, rt5);
        let bound = export_lean_task_bind_core(rt4, fbind, 0, true, false);
        export_lean_io_promise_resolve(crate::tagged::boxi(1), p4);
        assert_eq!(
            export_lean_io_get_task_state(bound),
            0,
            "after the outer resolve the bound task is re-armed Waiting on the nested one (its continuation closure is installed)"
        );
        export_lean_io_promise_resolve(crate::tagged::boxi(7), p5);
        let bv = export_lean_task_get(bound);
        assert_eq!(
            crate::tagged::unbox(crate::object::ctor_get(bv, 0)),
            7,
            "the re-armed bind carries the nested task's published value"
        );
        crate::rc::dec_ref(bound);
        crate::rc::dec_ref(p4);
        crate::rc::dec_ref(p5);

        drop(_fin); // join the workers before the shadow drain
    }
    let _ = shadow::disable_and_drain();
}

#[test]
fn export_io_task_wrapper_family_matches_upstream_arms() {
    let _g = lock();
    use crate::export::{
        export_lean_finalize_task_manager, export_lean_init_task_manager_using,
        export_lean_io_as_task, export_lean_io_bind_task, export_lean_io_cancel,
        export_lean_io_check_canceled, export_lean_io_get_task_state, export_lean_io_map_task,
        export_lean_io_promise_new, export_lean_io_promise_result_opt, export_lean_io_wait,
        export_lean_io_wait_any, export_lean_io_wait_any_core, export_lean_task_pure,
    };
    shadow::enable();
    struct Fin;
    impl Drop for Fin {
        fn drop(&mut self) {
            export_lean_finalize_task_manager();
        }
    }
    // SAFETY: every object is allocated and settled here; the io.cpp wrapper
    // family (io.cpp:1534-1592) is exercised over the live manager and the
    // managerless finished-scan arm, with the shadow oracle watching.
    // UNSAFE-LEDGER: FLN-UL-0264
    #[allow(unsafe_code)]
    unsafe {
        export_lean_init_task_manager_using(2);
        let _fin = Fin;

        // asTask: the BaseIO action's bare result becomes the task value;
        // keep_alive means the task runs even if its reference is dropped.
        let act = crate::object::alloc_closure(
            task_state_targets::forty_two as *mut core::ffi::c_void,
            1,
            0,
        );
        let t1 = export_lean_io_as_task(act, crate::tagged::boxi(0));
        assert_eq!(
            crate::tagged::unbox(export_lean_io_wait(t1)),
            42,
            "asTask ran the action on a worker; wait consumed the task"
        );

        // mapTask: f applied to the value and the world token, bare result.
        let f2 = crate::object::alloc_closure(
            task_state_targets::io_double as *mut core::ffi::c_void,
            2,
            0,
        );
        let t2 = export_lean_io_map_task(
            f2,
            export_lean_task_pure(crate::tagged::boxi(21)),
            crate::tagged::boxi(0),
            0,
        );
        assert_eq!(
            crate::tagged::unbox(export_lean_io_wait(t2)),
            42,
            "mapTask applied f through io_bind_task_fn"
        );

        // bindTask: f returns a Task; the bound task continues as it.
        let f3 = crate::object::alloc_closure(
            task_state_targets::io_task_succ as *mut core::ffi::c_void,
            2,
            0,
        );
        let t3 = export_lean_io_bind_task(
            export_lean_task_pure(crate::tagged::boxi(5)),
            f3,
            crate::tagged::boxi(0),
            0,
        );
        assert_eq!(
            crate::tagged::unbox(export_lean_io_wait(t3)),
            6,
            "bindTask continued as f's task"
        );

        // waitAny: the first FINISHED member in list order — the unresolved
        // promise task is skipped, the pure task answers.
        let pw = export_lean_io_promise_new();
        let pwt = export_lean_io_promise_result_opt(pw);
        let fin3 = export_lean_task_pure(crate::tagged::boxi(3));
        let nil = crate::tagged::boxi(0);
        let l2 = crate::object::alloc_ctor(1, 2, 0);
        crate::object::ctor_set(l2, 0, fin3);
        crate::object::ctor_set(l2, 1, nil);
        let l1 = crate::object::alloc_ctor(1, 2, 0);
        crate::object::ctor_set(l1, 0, pwt);
        crate::object::ctor_set(l1, 1, l2);
        assert_eq!(
            crate::tagged::unbox(export_lean_io_wait_any(l1)),
            3,
            "waitAny returns the first finished member's value in list order"
        );
        crate::rc::dec_ref(l1);
        crate::rc::dec_ref(pw);

        // cancel wrapper on a finished task is a unit no-op; the check
        // wrapper answers false off-task.
        let fc = export_lean_task_pure(crate::tagged::boxi(1));
        assert!(crate::tagged::is_scalar(export_lean_io_cancel(fc)));
        assert_eq!(
            export_lean_io_get_task_state(fc),
            2,
            "cancel of a finished task is the pin's pre-manager no-op"
        );
        crate::rc::dec_ref(fc);
        assert_eq!(export_lean_io_check_canceled(), 0, "false off-task");

        drop(_fin); // join the workers, then exercise the managerless arm
        let lone = export_lean_task_pure(crate::tagged::boxi(4));
        let nil2 = crate::tagged::boxi(0);
        let l3 = crate::object::alloc_ctor(1, 2, 0);
        crate::object::ctor_set(l3, 0, lone);
        crate::object::ctor_set(l3, 1, nil2);
        let w = export_lean_io_wait_any_core(l3);
        assert_eq!(
            crate::tagged::unbox(crate::object::task_fields(w).0),
            4,
            "managerless wait_any_core still answers from the finished scan"
        );
        crate::rc::dec_ref(l3);
    }
    let _ = shadow::disable_and_drain();
}

/// The G0-3 parity-corpus fixture directory (fln-vm's committed corpus),
/// resolved from this crate's manifest location — the file's single raw
/// manifest-dir site, declared in tree_identity's residue at count 1.
fn g03_fixture(name: &str) -> std::path::PathBuf {
    fln_core::checked_manifest_dir!()
        .join("../fln-vm/fixtures/g03")
        .join(name)
}

// ---------------------------------------------------------------------------
// fln-3gv slice 4: the G0-3 tasks.lean corpus cell on the LIVE task plane —
// the io/tasks residue franken_lean-7xe recorded as waiting on this bead's
// effect runtime (7xe comment 1739: "the io/tasks/panics cells, which need
// fln-3gv's effect runtime"). The corpus observables are computed through
// the exports exactly as the compiled file would call them, and bound
// byte-for-byte to the committed .expected oracle so the cell cannot drift
// from the fixture it claims to reproduce.
// ---------------------------------------------------------------------------

#[test]
fn export_task_plane_reproduces_the_tasks_corpus_slice_with_rc_balance() {
    let _g = lock();
    use crate::export::{
        export_lean_finalize_task_manager, export_lean_init_task_manager_using,
        export_lean_io_as_task, export_lean_io_wait, export_lean_task_map_core,
        export_lean_task_spawn_core,
    };

    // The pinned oracle first: fixtures/g03/tasks.lean.expected carries the
    // Reference's own double-run output, byte-deterministic. Reading it here
    // binds this cell's computed observables to those bytes — the join is
    // the committed file, never a transcribed constant.
    let expected =
        std::fs::read_to_string(g03_fixture("tasks.lean.expected")).expect("pinned oracle");
    let lines: Vec<&str> = expected.lines().collect();
    assert_eq!(
        lines.len(),
        3,
        "one header line + the two corpus observables"
    );
    assert!(
        lines[0].starts_with("# exit=0 "),
        "the pinned Reference run exited 0"
    );

    shadow::enable();
    struct Fin;
    impl Drop for Fin {
        fn drop(&mut self) {
            export_lean_finalize_task_manager();
        }
    }
    // SAFETY: every object is allocated and settled here; the corpus file's
    // task plane (asTask/get, spawn/map/get) runs over the live manager with
    // the shadow oracle watching, and the manager is finalized on every exit
    // path (Fin guard) so worker-side frees complete before the drain.
    // UNSAFE-LEDGER: FLN-UL-0266
    #[allow(unsafe_code)]
    unsafe {
        export_lean_init_task_manager_using(2);
        let _fin = Fin;

        // tasks.lean:2-3 — `let t1 <- IO.asTask (pure (2 + 3) : IO Nat)`,
        // `let t2 <- IO.asTask (pure (10 * 4) : IO Nat)`: each compiled
        // action computes ON A WORKER and publishes the Except.ok shape.
        let a1 = crate::object::alloc_closure(
            task_state_targets::except_ok_add as *mut core::ffi::c_void,
            3,
            2,
        );
        crate::object::closure_set(a1, 0, crate::tagged::boxi(2));
        crate::object::closure_set(a1, 1, crate::tagged::boxi(3));
        let t1 = export_lean_io_as_task(a1, crate::tagged::boxi(0));
        let a2 = crate::object::alloc_closure(
            task_state_targets::except_ok_mul as *mut core::ffi::c_void,
            3,
            2,
        );
        crate::object::closure_set(a2, 0, crate::tagged::boxi(10));
        crate::object::closure_set(a2, 1, crate::tagged::boxi(4));
        let t2 = export_lean_io_as_task(a2, crate::tagged::boxi(0));

        // tasks.lean:4-5 — `IO.ofExcept t?.get`: `Task.get` is the lean.h
        // `lean_task_get_own` inline, whose body is exactly `lean_io_wait`'s
        // at this pin; ofExcept's ok-arm takes field 0 of the Except ctor.
        let e1 = export_lean_io_wait(t1);
        let e2 = export_lean_io_wait(t2);
        assert_eq!(
            (&raw const (*e1).m_tag).read(),
            1,
            "the published action result is Except.ok (ctor index 1)"
        );
        let a = crate::tagged::unbox(crate::object::ctor_get(e1, 0));
        let b = crate::tagged::unbox(crate::object::ctor_get(e2, 0));

        // tasks.lean:6 — `IO.println s!"sum {a + b}"`, against the oracle.
        assert_eq!(
            format!("sum {}", a + b),
            lines[1],
            "tasks.lean:6's observable equals the pinned oracle bytes"
        );
        crate::rc::dec_ref(e1);
        crate::rc::dec_ref(e2);

        // tasks.lean:7 — `Task.spawn (fun _ => 6 * 7) |>.map (· + 1)`:
        // spawn is the lean.h inline over spawn_core (keep_alive=false),
        // map the inline over map_core (sync=false, keep_alive=false).
        let sp = export_lean_task_spawn_core(
            crate::object::alloc_closure(
                corpus_targets::six_times_seven as *mut core::ffi::c_void,
                1,
                0,
            ),
            0,
            false,
        );
        let ch = export_lean_task_map_core(
            crate::object::alloc_closure(corpus_targets::succ as *mut core::ffi::c_void, 1, 0),
            sp,
            0,
            false,
            false,
        );
        let chained = crate::tagged::unbox(export_lean_io_wait(ch));

        // tasks.lean:8 — `IO.println s!"chained {chained.get}"`.
        assert_eq!(
            format!("chained {chained}"),
            lines[2],
            "tasks.lean:8's observable equals the pinned oracle bytes"
        );
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "RC balance across the tasks-corpus cell");
}

#[test]
fn export_stdio_reproduces_the_io_println_corpus_slice_with_swap_capture() {
    let _g = lock();
    use crate::export::{
        export_lean_apply_1, export_lean_apply_2, export_lean_get_set_stdout,
        export_lean_get_stdout, export_lean_io_prim_handle_mk, export_lean_stream_of_handle,
        export_lean_string_append,
    };

    // The pinned oracle: io_println.lean.expected — an exit=0 header plus
    // the three corpus observables, compared as BYTES at the end.
    let expected =
        std::fs::read_to_string(g03_fixture("io_println.lean.expected")).expect("pinned oracle");
    let lines: Vec<&str> = expected.lines().collect();
    assert_eq!(lines.len(), 4, "one header line + three corpus observables");
    assert!(
        lines[0].starts_with("# exit=0 "),
        "the pinned Reference run exited 0"
    );
    let body = format!("{}\n{}\n{}\n", lines[1], lines[2], lines[3]);

    // Seed the process-initial trio BEFORE the shadow window: those three
    // streams are persistent and immortal (the pin's initialize_io half),
    // so their one-time allocations must not enter this cell's balance.
    crate::stdio::initialize_streams();

    let capture = std::env::temp_dir().join(format!("fln-g03-println-{}", std::process::id()));
    let capture_str = capture.to_str().expect("temp path is UTF-8").to_string();

    shadow::enable();
    // SAFETY: every object is allocated and settled here; the corpus file's
    // println path runs through the exports over the pin's own capture seam
    // (a stream over a temp-file handle installed via get_set_stdout, the
    // withStdout shape), with the shadow oracle watching.
    // UNSAFE-LEDGER: FLN-UL-0311
    #[allow(unsafe_code)]
    unsafe {
        // io_println's implicit Handle.mk: mode 1 is the pin's
        // O_WRONLY|O_CREAT|O_TRUNC write arm (io.cpp:398).
        let fname =
            crate::object::mk_string_unchecked(capture_str.as_bytes(), capture_str.chars().count());
        let r = export_lean_io_prim_handle_mk(fname, 1);
        assert_eq!(
            (&raw const (*r).m_tag).read(),
            0,
            "handle_mk answered the io_result ok arm"
        );
        let h = crate::object::ctor_get(r, 0);
        crate::rc::inc_ref_n(h, 1);
        crate::rc::dec_ref(r);
        crate::rc::dec_ref(fname);

        // The capture seam: our stream becomes this thread's stdout.
        let stream = export_lean_stream_of_handle(h);
        let old = export_lean_get_set_stdout(stream);

        // (Both closures inherit this block's unsafe context.)
        let mk = |s: &str| crate::object::mk_string_unchecked(s.as_bytes(), s.chars().count());
        // Each println is getStdout >>= putStr on the CURRENT stream —
        // fetched per line exactly as the compiled file does; cur is a
        // fresh reference, put duplicated out of it and consumed by the
        // apply along with s and the world token.
        let put_line = |s: *mut crate::layout::LeanObject| {
            let cur = export_lean_get_stdout();
            let put = crate::object::ctor_get(cur, 4);
            crate::rc::inc_ref_n(put, 1);
            let res = export_lean_apply_2(put, s, crate::tagged::boxi(0));
            assert_eq!((&raw const (*res).m_tag).read(), 0, "putStr ok");
            crate::rc::dec_ref(res);
            crate::rc::dec_ref(cur);
        };
        // io_println.lean:2 — a plain literal.
        put_line(mk("first\n"));
        // io_println.lean:3 — s!"second {1 + 1}": the interpolation's
        // compiled shape is the live append arm (s1 owned, s2 borrowed).
        let two = mk("2\n");
        let second = export_lean_string_append(mk("second "), two);
        crate::rc::dec_ref(two);
        put_line(second);
        // io_println.lean:4 — a plain literal.
        put_line(mk("third\n"));

        // Flush through the stream's own flush field (field 0), then
        // restore the initial stdout and drop the capture stream — the
        // handle's finalizer fcloses the FILE*.
        let cur = export_lean_get_stdout();
        let fl = crate::object::ctor_get(cur, 0);
        crate::rc::inc_ref_n(fl, 1);
        let fres = export_lean_apply_1(fl, crate::tagged::boxi(0));
        assert_eq!((&raw const (*fres).m_tag).read(), 0, "flush ok");
        crate::rc::dec_ref(fres);
        crate::rc::dec_ref(cur);
        let mine = export_lean_get_set_stdout(old);
        crate::rc::dec_ref(mine);
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "RC balance across the io_println cell");

    // The observable: the captured bytes equal the pinned oracle body.
    let got = std::fs::read_to_string(&capture).expect("captured output");
    std::fs::remove_file(&capture).ok();
    assert_eq!(
        got, body,
        "io_println.lean's observables equal the pinned oracle bytes"
    );
}

#[test]
fn export_stdio_reproduces_the_io_file_corpus_slice_with_roundtrip() {
    let _g = lock();
    use crate::export::{
        export_lean_io_prim_handle_mk, export_lean_io_prim_handle_put_str,
        export_lean_io_prim_handle_read,
    };

    // The pinned oracle: io_file.lean.expected's LAST line is the runtime
    // observable; the lines above it are ELABORATOR diagnostics (a
    // String.trim deprecation warning) an ABI cell cannot and must not
    // fabricate — bound here to the runtime line only, disclosed.
    let expected =
        std::fs::read_to_string(g03_fixture("io_file.lean.expected")).expect("pinned oracle");
    let lines: Vec<&str> = expected.lines().collect();
    assert!(
        lines[0].starts_with("# exit=0 "),
        "the pinned Reference run exited 0"
    );
    let runtime_line = *lines.last().expect("runtime observable");
    assert!(
        runtime_line.starts_with("read back: "),
        "the last oracle line is the runtime observable"
    );

    crate::stdio::initialize_streams();
    let scratch = std::env::temp_dir().join(format!("fln-g03-file-{}", std::process::id()));
    let scratch_str = scratch.to_str().expect("temp path is UTF-8").to_string();
    // io_file.lean:2's payload, byte-exact.
    let payload = "roundtrip payload \u{2200}\n";

    shadow::enable();
    // SAFETY: every object is allocated and settled here; the corpus file's
    // write-then-read roundtrip runs through the exports exactly as the
    // compiled writeFile/readFile would drive them, with the shadow oracle
    // watching.
    // UNSAFE-LEDGER: FLN-UL-0320
    #[allow(unsafe_code)]
    unsafe {
        let mk = |s: &str| crate::object::mk_string_unchecked(s.as_bytes(), s.chars().count());

        // io_file.lean:2 — `IO.FS.writeFile`: Handle.mk (write) + putStr +
        // drop; the drop's finalizer fcloses, which is what publishes the
        // bytes (writeFile never flushes explicitly).
        let fname = mk(&scratch_str);
        let wr = export_lean_io_prim_handle_mk(fname, 1);
        assert_eq!((&raw const (*wr).m_tag).read(), 0, "write-handle mk ok");
        let wh = crate::object::ctor_get(wr, 0);
        crate::rc::inc_ref_n(wh, 1);
        crate::rc::dec_ref(wr);
        let content = mk(payload);
        let pres = export_lean_io_prim_handle_put_str(wh, content);
        assert_eq!((&raw const (*pres).m_tag).read(), 0, "putStr ok");
        crate::rc::dec_ref(pres);
        crate::rc::dec_ref(content);
        crate::rc::dec_ref(wh); // finalizer fcloses — the publish point

        // io_file.lean:3 — `IO.FS.readFile`: Handle.mk (read) + the read
        // loop; one 1024-byte chunk holds the whole payload, and a second
        // read exercises the pin's EOF arm (empty array, ok).
        let fname2 = mk(&scratch_str);
        let rr = export_lean_io_prim_handle_mk(fname2, 0);
        assert_eq!((&raw const (*rr).m_tag).read(), 0, "read-handle mk ok");
        let rh = crate::object::ctor_get(rr, 0);
        crate::rc::inc_ref_n(rh, 1);
        crate::rc::dec_ref(rr);
        crate::rc::dec_ref(fname2);
        let chunk = export_lean_io_prim_handle_read(rh, 1024);
        assert_eq!((&raw const (*chunk).m_tag).read(), 0, "read ok");
        let ba = crate::object::ctor_get(chunk, 0);
        let (_, n, _, data) = crate::object::sarray_fields(ba);
        assert_eq!(n, payload.len(), "the whole payload in one chunk");
        let bytes = core::slice::from_raw_parts(data, n).to_vec();
        let eof = export_lean_io_prim_handle_read(rh, 1024);
        assert_eq!((&raw const (*eof).m_tag).read(), 0, "EOF arm answers ok");
        let eba = crate::object::ctor_get(eof, 0);
        assert_eq!(
            crate::object::sarray_fields(eba).1,
            0,
            "EOF yields the empty array (io.cpp:598-601)"
        );
        crate::rc::dec_ref(eof);
        crate::rc::dec_ref(chunk);
        crate::rc::dec_ref(rh);
        crate::rc::dec_ref(fname);

        // io_file.lean:4 — the content String's accounting and the
        // observable: readFile validates UTF-8 (cell-side via str), trim
        // drops the trailing newline (pure library logic), length counts
        // CHARS including the newline.
        let content_str = core::str::from_utf8(&bytes).expect("valid UTF-8 roundtrip");
        assert_eq!(content_str, payload, "byte-exact roundtrip");
        let trimmed = content_str.trim_end_matches('\n');
        let computed = format!(
            "read back: {} ({} chars)",
            trimmed,
            content_str.chars().count()
        );
        assert_eq!(
            computed, runtime_line,
            "io_file.lean:4's observable equals the pinned oracle's runtime line"
        );
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "RC balance across the io_file cell");
    std::fs::remove_file(&scratch).ok();
}

#[test]
fn export_stdio_reproduces_the_get_line_arms_with_lossy_recovery() {
    let _g = lock();
    use crate::export::{export_lean_io_prim_handle_get_line, export_lean_io_prim_handle_mk};

    // The pin's four getLine arms (io.cpp:635-659) over one scratch file:
    // a terminated line (newline RETAINED), a line carrying an invalid
    // UTF-8 byte (the ok arms run mk_string_from_bytes, so 0xFF recovers
    // lossily as U+FFFD), an unterminated tail (the EOF partial-line arm,
    // feof cleared), and a read at EOF (the empty string, still ok).
    let scratch = std::env::temp_dir().join(format!("fln-get-line-{}", std::process::id()));
    let scratch_str = scratch.to_str().expect("temp path is UTF-8").to_string();
    let mut content: Vec<u8> = b"first line\n".to_vec();
    content.extend_from_slice(&[b'f', b'o', 0xFF, b'o', b'\n']);
    content.extend_from_slice(b"tail without newline");
    std::fs::write(&scratch, &content).expect("scratch file written");

    crate::stdio::initialize_streams();
    shadow::enable();
    // SAFETY: every object is allocated and settled here; the four arms run
    // through the export exactly as the compiled Handle.getLine would drive
    // them, with the shadow oracle watching.
    // UNSAFE-LEDGER: FLN-UL-0332
    #[allow(unsafe_code)]
    unsafe {
        let mk = |s: &str| crate::object::mk_string_unchecked(s.as_bytes(), s.chars().count());
        let fname = mk(&scratch_str);
        let rr = export_lean_io_prim_handle_mk(fname, 0);
        assert_eq!((&raw const (*rr).m_tag).read(), 0, "read-handle mk ok");
        let rh = crate::object::ctor_get(rr, 0);
        crate::rc::inc_ref_n(rh, 1);
        crate::rc::dec_ref(rr);
        crate::rc::dec_ref(fname);

        let take = |rh: *mut crate::layout::LeanObject, what: &str| -> (Vec<u8>, usize) {
            let res = export_lean_io_prim_handle_get_line(rh);
            assert_eq!((&raw const (*res).m_tag).read(), 0, "{what}: ok arm");
            let s = crate::object::ctor_get(res, 0);
            let (m_size, _, chars, bytes) = crate::object::string_fields(s);
            assert_eq!(bytes[m_size - 1], 0, "{what}: NUL-terminated");
            let out = (bytes[..m_size - 1].to_vec(), chars);
            crate::rc::dec_ref(res);
            out
        };

        let (l1, c1) = take(rh, "terminated line");
        assert_eq!(l1, b"first line\n", "newline retained (io.cpp:643-646)");
        assert_eq!(c1, "first line\n".chars().count(), "char accounting");

        let (l2, c2) = take(rh, "invalid-UTF-8 line");
        assert_eq!(
            l2,
            "fo\u{FFFD}o\n".as_bytes(),
            "0xFF recovers lossily as U+FFFD (object.cpp:2049-2051)"
        );
        assert_eq!(c2, "fo\u{FFFD}o\n".chars().count(), "char accounting");

        let (l3, _) = take(rh, "unterminated tail");
        assert_eq!(
            l3, b"tail without newline",
            "the EOF partial-line arm answers ok (io.cpp:651-654)"
        );

        let (l4, _) = take(rh, "read at EOF");
        assert_eq!(l4, b"", "EOF yields the empty string, still ok");

        crate::rc::dec_ref(rh);
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "RC balance across the get_line cell");
    std::fs::remove_file(&scratch).ok();
}

#[test]
fn export_stdio_reproduces_the_handle_ctl_arms_with_lock_contention() {
    let _g = lock();
    use crate::export::{
        export_lean_io_prim_handle_lock, export_lean_io_prim_handle_mk,
        export_lean_io_prim_handle_put_str, export_lean_io_prim_handle_read,
        export_lean_io_prim_handle_rewind, export_lean_io_prim_handle_truncate,
        export_lean_io_prim_handle_try_lock, export_lean_io_prim_handle_unlock,
    };

    // The remaining handle prims (fln-3gv slice 5d): rewind and truncate as
    // a roundtrip on one r+ handle (io.cpp:560-582), and the flock family
    // as a REAL contention pair — flock is per open file description, so a
    // second open of the same path observes the first's exclusive lock
    // (io.cpp:480-512, non-Windows arms).
    let scratch = std::env::temp_dir().join(format!("fln-handle-ctl-{}", std::process::id()));
    let scratch_str = scratch.to_str().expect("temp path is UTF-8").to_string();

    crate::stdio::initialize_streams();
    shadow::enable();
    // SAFETY: every object is allocated and settled here; the arms run
    // through the exports exactly as compiled Handle code would drive them,
    // with the shadow oracle watching.
    // UNSAFE-LEDGER: FLN-UL-0343
    #[allow(unsafe_code)]
    unsafe {
        let mk = |s: &str| crate::object::mk_string_unchecked(s.as_bytes(), s.chars().count());
        let open = |path: &str, mode: u8, what: &str| -> *mut crate::layout::LeanObject {
            let fname = mk(path);
            let r = export_lean_io_prim_handle_mk(fname, mode);
            assert_eq!((&raw const (*r).m_tag).read(), 0, "{what}: mk ok");
            let h = crate::object::ctor_get(r, 0);
            crate::rc::inc_ref_n(h, 1);
            crate::rc::dec_ref(r);
            crate::rc::dec_ref(fname);
            h
        };
        let expect_unit = |r: *mut crate::layout::LeanObject, what: &str| {
            assert_eq!((&raw const (*r).m_tag).read(), 0, "{what}: ok arm");
            crate::rc::dec_ref(r);
        };

        // -- rewind + truncate roundtrip on one r+ handle (mode 3).
        std::fs::write(&scratch, b"").expect("scratch seeded");
        let h = open(&scratch_str, 3, "ctl handle");
        let payload = mk("hello world");
        expect_unit(export_lean_io_prim_handle_put_str(h, payload), "putStr");
        crate::rc::dec_ref(payload);
        expect_unit(export_lean_io_prim_handle_rewind(h), "rewind");
        let chunk = export_lean_io_prim_handle_read(h, 5);
        assert_eq!((&raw const (*chunk).m_tag).read(), 0, "read-5 ok");
        let ba = crate::object::ctor_get(chunk, 0);
        let (_, n, _, data) = crate::object::sarray_fields(ba);
        assert_eq!(core::slice::from_raw_parts(data, n), b"hello", "seek+read");
        crate::rc::dec_ref(chunk);
        expect_unit(export_lean_io_prim_handle_truncate(h), "truncate");
        crate::rc::dec_ref(h); // finalizer fcloses
        assert_eq!(
            std::fs::read(&scratch).expect("truncated file"),
            b"hello",
            "truncate cut at the current offset (io.cpp:570-582)"
        );

        // -- the flock contention pair over two opens of one path.
        let h1 = open(&scratch_str, 0, "lock holder");
        let h2 = open(&scratch_str, 0, "lock prober");
        expect_unit(export_lean_io_prim_handle_lock(h1, 1), "exclusive lock");
        let busy = export_lean_io_prim_handle_try_lock(h2, 1);
        assert_eq!((&raw const (*busy).m_tag).read(), 0, "tryLock held: ok arm");
        assert_eq!(
            crate::object::ctor_get(busy, 0),
            crate::tagged::boxi(0),
            "held elsewhere is ok FALSE, never an error (io.cpp:495-499)"
        );
        crate::rc::dec_ref(busy);
        expect_unit(export_lean_io_prim_handle_unlock(h1), "unlock");
        let free = export_lean_io_prim_handle_try_lock(h2, 1);
        assert_eq!((&raw const (*free).m_tag).read(), 0, "tryLock free: ok arm");
        assert_eq!(
            crate::object::ctor_get(free, 0),
            crate::tagged::boxi(1),
            "acquisition is ok TRUE"
        );
        crate::rc::dec_ref(free);
        expect_unit(export_lean_io_prim_handle_unlock(h2), "prober unlock");
        crate::rc::dec_ref(h2);
        crate::rc::dec_ref(h1);
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "RC balance across the handle-ctl cell");
    std::fs::remove_file(&scratch).ok();
}

#[test]
fn export_stdio_reproduces_the_fs_dir_family_with_error_arms() {
    let _g = lock();
    use crate::export::{
        export_lean_chmod, export_lean_io_create_dir, export_lean_io_current_dir,
        export_lean_io_read_dir, export_lean_io_realpath, export_lean_io_remove_dir,
        export_lean_io_rename,
    };

    // The errno-decoded fs family (fln-3gv slice 6a) over one scratch tree:
    // create_dir, read_dir (dot entries skipped, DirEntry shape), rename,
    // realpath (OWNED argument), chmod, current_dir, remove_dir — plus the
    // error arms the pin distinguishes: create-existing (EEXIST ->
    // alreadyExists), read-missing (errno decode), realpath-missing
    // (noFileOrDirectory with EMPTY details, io.cpp:85-90), and the shared
    // embedded-NUL refusal.
    let base = std::env::temp_dir().join(format!("fln-fs-dir-{}", std::process::id()));
    let base_str = base.to_str().expect("temp path is UTF-8").to_string();
    std::fs::remove_dir_all(&base).ok();
    std::fs::create_dir(&base).expect("scratch base");

    crate::stdio::initialize_streams();
    shadow::enable();
    // SAFETY: every object is allocated and settled here; the family runs
    // through the exports exactly as compiled IO.FS code would drive them,
    // with the shadow oracle watching.
    // UNSAFE-LEDGER: FLN-UL-0360
    #[allow(unsafe_code)]
    unsafe {
        let mk = |s: &str| crate::object::mk_string_unchecked(s.as_bytes(), s.chars().count());
        let take_str = |res: *mut crate::layout::LeanObject, what: &str| -> Vec<u8> {
            assert_eq!((&raw const (*res).m_tag).read(), 0, "{what}: ok arm");
            let s = crate::object::ctor_get(res, 0);
            let (m_size, _, _, bytes) = crate::object::string_fields(s);
            let out = bytes[..m_size - 1].to_vec();
            crate::rc::dec_ref(res);
            out
        };
        let expect_unit = |r: *mut crate::layout::LeanObject, what: &str| {
            assert_eq!((&raw const (*r).m_tag).read(), 0, "{what}: ok arm");
            crate::rc::dec_ref(r);
        };

        // create_dir + the EEXIST arm (alreadyExists, tag 0 of IO.Error).
        let sub = format!("{base_str}/child");
        let sub_obj = mk(&sub);
        expect_unit(export_lean_io_create_dir(sub_obj), "create_dir");
        let dup = export_lean_io_create_dir(sub_obj);
        assert_eq!(
            (&raw const (*dup).m_tag).read(),
            1,
            "create-existing: error arm"
        );
        let dup_err = crate::object::ctor_get(dup, 0);
        assert_eq!(
            (&raw const (*dup_err).m_tag).read(),
            0,
            "EEXIST decodes to alreadyExists (io.cpp:decode, EEXIST family)"
        );
        crate::rc::dec_ref(dup);

        // Plant two files, then read_dir: exactly the two entries, no dot
        // entries, each a two-field DirEntry whose root is the dirname.
        std::fs::write(format!("{sub}/alpha.txt"), b"a").expect("planted alpha");
        std::fs::write(format!("{sub}/beta.txt"), b"b").expect("planted beta");
        let rd = export_lean_io_read_dir(sub_obj);
        assert_eq!((&raw const (*rd).m_tag).read(), 0, "read_dir: ok arm");
        let arr = crate::object::ctor_get(rd, 0);
        let (n_entries, _) = crate::object::array_fields(arr);
        assert_eq!(n_entries, 2, "two planted entries, dot entries skipped");
        let mut names: Vec<String> = Vec::new();
        for i in 0..n_entries {
            let e = crate::object::array_get(arr, i);
            let root = crate::object::ctor_get(e, 0);
            let (rs, _, _, rb) = crate::object::string_fields(root);
            assert_eq!(
                &rb[..rs - 1],
                sub.as_bytes(),
                "DirEntry.root is the dirname"
            );
            let fname = crate::object::ctor_get(e, 1);
            let (fs_, _, _, fb) = crate::object::string_fields(fname);
            names.push(String::from_utf8(fb[..fs_ - 1].to_vec()).expect("entry name"));
        }
        names.sort();
        assert_eq!(
            names,
            ["alpha.txt", "beta.txt"],
            "exactly the planted names"
        );
        crate::rc::dec_ref(rd);

        // read_dir on a missing path: errno decode with the dirname.
        let missing = mk(&format!("{base_str}/nope"));
        let rd_err = export_lean_io_read_dir(missing);
        assert_eq!(
            (&raw const (*rd_err).m_tag).read(),
            1,
            "read-missing: error arm"
        );
        crate::rc::dec_ref(rd_err);

        // rename + realpath of the renamed path (realpath consumes OWNED).
        let sub2 = format!("{base_str}/renamed");
        let sub2_obj = mk(&sub2);
        expect_unit(export_lean_io_rename(sub_obj, sub2_obj), "rename");
        crate::rc::inc_ref_n(sub2_obj, 1); // realpath consumes one token
        let rp = take_str(export_lean_io_realpath(sub2_obj), "realpath");
        assert!(
            rp.ends_with(b"/renamed"),
            "realpath resolves the renamed path"
        );
        // realpath of a missing path: noFileOrDirectory with EMPTY details.
        let rp_err = export_lean_io_realpath(missing);
        assert_eq!(
            (&raw const (*rp_err).m_tag).read(),
            1,
            "realpath-missing: error arm"
        );
        let rp_e = crate::object::ctor_get(rp_err, 0);
        assert_eq!(
            (&raw const (*rp_e).m_tag).read(),
            crate::stdio::ERR_NO_FILE_OR_DIRECTORY,
            "the pin's mk_file_not_found_error variant (io.cpp:85-90)"
        );
        let rp_details = crate::object::ctor_get(rp_e, 1);
        assert_eq!(
            crate::object::string_fields(rp_details).0,
            1,
            "EMPTY details, never a strerror decode"
        );
        crate::rc::dec_ref(rp_err);

        // chmod: read-only then restored, both ok arms.
        expect_unit(export_lean_chmod(sub2_obj, 0o500), "chmod 0500");
        expect_unit(export_lean_chmod(sub2_obj, 0o755), "chmod 0755");

        // current_dir agrees with the process's own answer.
        let cwd = take_str(export_lean_io_current_dir(), "current_dir");
        assert_eq!(
            cwd,
            std::env::current_dir()
                .expect("process cwd")
                .to_str()
                .expect("cwd is UTF-8")
                .as_bytes(),
            "getcwd equals the process's own view"
        );

        // The shared embedded-NUL refusal, through one representative.
        let nul_path = crate::object::mk_string_unchecked(b"bad\0path", 8);
        let nul_err = export_lean_io_create_dir(nul_path);
        assert_eq!(
            (&raw const (*nul_err).m_tag).read(),
            1,
            "embedded NUL: error arm"
        );
        crate::rc::dec_ref(nul_err);
        crate::rc::dec_ref(nul_path);

        // remove_dir after clearing the planted files.
        std::fs::remove_file(format!("{sub2}/alpha.txt")).expect("clear alpha");
        std::fs::remove_file(format!("{sub2}/beta.txt")).expect("clear beta");
        expect_unit(export_lean_io_remove_dir(sub2_obj), "remove_dir");

        crate::rc::dec_ref(sub2_obj);
        crate::rc::dec_ref(missing);
        crate::rc::dec_ref(sub_obj);
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "RC balance across the fs-dir cell");
    std::fs::remove_dir_all(&base).ok();
}

#[test]
fn export_stdio_reproduces_the_uv_decoded_pair() {
    let _g = lock();
    use crate::export::{export_lean_io_hard_link, export_lean_io_remove_file};

    // The uv-decoded pair (fln-3gv slice 6b): the pin routes removeFile and
    // hardLink through libuv, so a failure carries uv_strerror's lowercase
    // details, not glibc's. The osCode is the errno. Both are measured from the
    // Reference in tribunal/fixtures/c4/uv_error_contract.txt.
    let base = std::env::temp_dir().join(format!("fln-uv-pair-{}", std::process::id()));
    let base_str = base.to_str().expect("temp path is UTF-8").to_string();
    let orig = format!("{base_str}-orig");
    let linked = format!("{base_str}-link");
    std::fs::remove_file(&orig).ok();
    std::fs::remove_file(&linked).ok();
    std::fs::write(&orig, b"payload").expect("orig seeded");

    crate::stdio::initialize_streams();
    shadow::enable();
    // SAFETY: every object is allocated and settled here.
    // UNSAFE-LEDGER: FLN-UL-0366
    #[allow(unsafe_code)]
    unsafe {
        let mk = |s: &str| crate::object::mk_string_unchecked(s.as_bytes(), s.chars().count());
        let orig_obj = mk(&orig);
        let link_obj = mk(&linked);

        // hard_link then read through the second name.
        let hl = export_lean_io_hard_link(orig_obj, link_obj);
        assert_eq!((&raw const (*hl).m_tag).read(), 0, "hard_link: ok arm");
        crate::rc::dec_ref(hl);
        assert_eq!(
            std::fs::read(&linked).expect("linked name readable"),
            b"payload",
            "both names reach the same inode"
        );

        // remove_file through the export, then the MISSING arm: the uv
        // shape end to end.
        let rm = export_lean_io_remove_file(link_obj);
        assert_eq!((&raw const (*rm).m_tag).read(), 0, "remove_file: ok arm");
        crate::rc::dec_ref(rm);
        assert!(!std::path::Path::new(&linked).exists(), "link removed");
        let rm2 = export_lean_io_remove_file(link_obj);
        assert_eq!(
            (&raw const (*rm2).m_tag).read(),
            1,
            "remove-missing: error arm"
        );
        let err = crate::object::ctor_get(rm2, 0);
        assert_eq!(
            (&raw const (*err).m_tag).read(),
            crate::stdio::ERR_NO_FILE_OR_DIRECTORY,
            "noFileOrDirectory variant"
        );
        let code = crate::object::ctor_get_scalar::<u32>(err, 2 * size_of::<usize>());
        assert_eq!(
            code,
            crate::stdio::ENOENT as u32,
            "osCode is the errno, not libuv's negated code"
        );
        let details = crate::object::ctor_get(err, 1);
        let (dsz, _, _, dbytes) = crate::object::string_fields(details);
        assert_eq!(
            &dbytes[..dsz - 1],
            b"no such file or directory",
            "uv_strerror's lowercase string, not glibc's capitalized one"
        );
        crate::rc::dec_ref(rm2);

        // Clean up the original through the prim too (second ok arm).
        let rm3 = export_lean_io_remove_file(orig_obj);
        assert_eq!((&raw const (*rm3).m_tag).read(), 0, "orig removed");
        crate::rc::dec_ref(rm3);

        crate::rc::dec_ref(link_obj);
        crate::rc::dec_ref(orig_obj);
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "RC balance across the uv-pair cell");
}

#[test]
fn export_stdio_reproduces_the_temp_family_pair_and_dir() {
    let _g = lock();
    use crate::export::{
        export_lean_io_create_tempdir, export_lean_io_create_tempfile,
        export_lean_io_prim_handle_put_str, export_lean_io_remove_file,
    };

    // The temp family (fln-3gv slice 6c): createTempFile answers the pin's
    // (Handle x FilePath) pair over mkostemp; createTempDir answers the
    // created path over mkdtemp; both under the uv_os_tmpdir probe order
    // with the pin's tmp.XXXXXXXX template.
    crate::stdio::initialize_streams();
    let tmp_base = std::env::temp_dir();
    shadow::enable();
    // SAFETY: every object is allocated and settled here.
    // UNSAFE-LEDGER: FLN-UL-0371
    #[allow(unsafe_code)]
    unsafe {
        let mk = |s: &str| crate::object::mk_string_unchecked(s.as_bytes(), s.chars().count());

        // -- createTempFile: pair shape, live handle, template-shaped path.
        let tf = export_lean_io_create_tempfile(crate::tagged::boxi(0));
        assert_eq!((&raw const (*tf).m_tag).read(), 0, "tempfile: ok arm");
        let pair = crate::object::ctor_get(tf, 0);
        let handle = crate::object::ctor_get(pair, 0);
        let path_obj = crate::object::ctor_get(pair, 1);
        let (psz, _, _, pbytes) = crate::object::string_fields(path_obj);
        let path = String::from_utf8(pbytes[..psz - 1].to_vec()).expect("temp path UTF-8");
        let fname = std::path::Path::new(&path)
            .file_name()
            .expect("has a filename")
            .to_str()
            .expect("UTF-8");
        assert!(
            fname.starts_with("tmp.") && fname.len() == 12,
            "the pin's tmp.XXXXXXXX template shape, got {fname:?}"
        );
        assert!(
            std::path::Path::new(&path).starts_with(&tmp_base),
            "under the resolved tmpdir"
        );
        // The handle is live: write through the stdio prim and verify on
        // disk after the flush the finalizer performs.
        let payload = mk("temp payload");
        let put = export_lean_io_prim_handle_put_str(handle, payload);
        assert_eq!(
            (&raw const (*put).m_tag).read(),
            0,
            "putStr on the pair handle"
        );
        crate::rc::dec_ref(put);
        crate::rc::dec_ref(payload);
        crate::rc::inc_ref_n(path_obj, 1);
        crate::rc::dec_ref(tf); // drops pair + handle -> fclose publishes
        assert_eq!(
            std::fs::read(&path).expect("temp file readable"),
            b"temp payload",
            "the pair's handle wrote the pair's path"
        );
        let rm = export_lean_io_remove_file(path_obj);
        assert_eq!((&raw const (*rm).m_tag).read(), 0, "temp file removed");
        crate::rc::dec_ref(rm);
        crate::rc::dec_ref(path_obj);

        // -- createTempDir: created, template-shaped, writable, removed.
        let td = export_lean_io_create_tempdir(crate::tagged::boxi(0));
        assert_eq!((&raw const (*td).m_tag).read(), 0, "tempdir: ok arm");
        let dpath_obj = crate::object::ctor_get(td, 0);
        let (dsz, _, _, dbytes) = crate::object::string_fields(dpath_obj);
        let dpath = String::from_utf8(dbytes[..dsz - 1].to_vec()).expect("dir path UTF-8");
        assert!(
            std::path::Path::new(&dpath).is_dir(),
            "the answered path exists as a directory"
        );
        std::fs::write(format!("{dpath}/probe"), b"x").expect("dir writable");
        std::fs::remove_file(format!("{dpath}/probe")).expect("probe removed");
        crate::rc::dec_ref(td);
        std::fs::remove_dir(&dpath).expect("tempdir removed");
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "RC balance across the temp-family cell");
}

#[test]
fn export_stdio_reproduces_the_metadata_family_with_symlink_split() {
    let _g = lock();
    use crate::export::{export_lean_io_metadata, export_lean_io_symlink_metadata};

    // The metadata family (fln-3gv slice 6d): byteSize/nlink/type over a
    // planted file, type-dir over a directory, and the stat-vs-lstat split
    // over a symlink — metadata follows (file, 1), symlink_metadata does
    // not (symlink, 2). Timestamps land inside the test's own clock window.
    let base = std::env::temp_dir().join(format!("fln-md-{}", std::process::id()));
    let base_str = base.to_str().expect("temp path is UTF-8").to_string();
    std::fs::remove_dir_all(&base).ok();
    std::fs::create_dir(&base).expect("scratch base");
    let file = format!("{base_str}/file.bin");
    let sym = format!("{base_str}/sym");
    let before = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock")
        .as_secs() as i64;
    std::fs::write(&file, [7u8; 137]).expect("planted file");
    std::os::unix::fs::symlink(&file, &sym).expect("planted symlink");

    crate::stdio::initialize_streams();
    shadow::enable();
    // SAFETY: every object is allocated and settled here.
    // UNSAFE-LEDGER: FLN-UL-0378
    #[allow(unsafe_code)]
    unsafe {
        let mk = |s: &str| crate::object::mk_string_unchecked(s.as_bytes(), s.chars().count());
        let take_md = |res: *mut crate::layout::LeanObject, what: &str| -> (u64, u64, u8, i64) {
            assert_eq!((&raw const (*res).m_tag).read(), 0, "{what}: ok arm");
            let md = crate::object::ctor_get(res, 0);
            let size = crate::object::ctor_get_scalar::<u64>(md, 2 * size_of::<usize>());
            let nlink = crate::object::ctor_get_scalar::<u64>(
                md,
                2 * size_of::<usize>() + size_of::<u64>(),
            );
            let ftype = crate::object::ctor_get_scalar::<u8>(
                md,
                2 * size_of::<usize>() + 2 * size_of::<u64>(),
            );
            let mtime = crate::object::ctor_get(md, 1);
            let sec_box = crate::object::ctor_get(mtime, 0);
            let sec = crate::tagged::unbox(sec_box) as u32 as i32 as i64;
            let out = (size, nlink, ftype, sec);
            crate::rc::dec_ref(res);
            out
        };

        let file_obj = mk(&file);
        let (size, nlink, ftype, sec) = take_md(export_lean_io_metadata(file_obj), "file");
        assert_eq!(size, 137, "byteSize is the planted length");
        assert_eq!(nlink, 1, "one hard link");
        assert_eq!(ftype, 1, "FileType.file");
        let after = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("clock")
            .as_secs() as i64;
        assert!(
            (before..=after).contains(&sec),
            "mtime sec {sec} within the test's own window [{before}, {after}]"
        );

        let dir_obj = mk(&base_str);
        let (_, _, dtype, _) = take_md(export_lean_io_metadata(dir_obj), "dir");
        assert_eq!(dtype, 0, "FileType.dir");
        crate::rc::dec_ref(dir_obj);

        let sym_obj = mk(&sym);
        let (ssize, _, stype, _) = take_md(export_lean_io_metadata(sym_obj), "sym via stat");
        assert_eq!(stype, 1, "metadata FOLLOWS the symlink");
        assert_eq!(ssize, 137, "and reports the target's size");
        let (_, _, ltype, _) = take_md(export_lean_io_symlink_metadata(sym_obj), "sym via lstat");
        assert_eq!(ltype, 2, "symlink_metadata answers FileType.symlink");
        crate::rc::dec_ref(sym_obj);

        // The missing arm keeps the uv shape.
        let missing = mk(&format!("{base_str}/nope"));
        let err = export_lean_io_metadata(missing);
        assert_eq!((&raw const (*err).m_tag).read(), 1, "missing: error arm");
        let e = crate::object::ctor_get(err, 0);
        assert_eq!(
            (&raw const (*e).m_tag).read(),
            crate::stdio::ERR_NO_FILE_OR_DIRECTORY,
            "noFileOrDirectory through the uv decoder"
        );
        crate::rc::dec_ref(err);
        crate::rc::dec_ref(missing);
        crate::rc::dec_ref(file_obj);
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "RC balance across the metadata cell");
    std::fs::remove_dir_all(&base).ok();
}

#[test]
fn export_stdio_reproduces_the_env_misc_family() {
    let _g = lock();
    use crate::export::{
        export_lean_io_app_path, export_lean_io_get_random_bytes, export_lean_io_get_tid,
        export_lean_io_getenv, export_lean_io_initializing, export_lean_io_mark_end_initialization,
        export_lean_io_mono_ms_now, export_lean_io_mono_nanos_now, export_lean_io_process_get_pid,
    };

    // The env/misc family (fln-3gv slice 7a): getenv's three arms, the
    // monotone clocks, tid/pid, app_path, the init flag, and random bytes.
    crate::stdio::initialize_streams();
    let probe_var = format!("FLN_ENV_PROBE_{}", std::process::id());
    // SAFETY: single-threaded at this point under the suite lock; no
    // other thread reads the environment.
    // UNSAFE-LEDGER: FLN-UL-0399
    #[allow(unsafe_code)]
    unsafe {
        std::env::set_var(&probe_var, "probe value \u{2200}")
    };

    shadow::enable();
    // SAFETY: every object is allocated and settled here.
    // UNSAFE-LEDGER: FLN-UL-0398
    #[allow(unsafe_code)]
    unsafe {
        let mk = |s: &str| crate::object::mk_string_unchecked(s.as_bytes(), s.chars().count());

        // getenv: present -> some with the exact bytes.
        let name_obj = mk(&probe_var);
        let some = export_lean_io_getenv(name_obj);
        assert!(!crate::tagged::is_scalar(some), "present var answers some");
        let val = crate::object::ctor_get(some, 0);
        let (vs, _, _, vb) = crate::object::string_fields(val);
        assert_eq!(
            &vb[..vs - 1],
            "probe value \u{2200}".as_bytes(),
            "the exact env bytes through the validating constructor"
        );
        crate::rc::dec_ref(some);
        crate::rc::dec_ref(name_obj);
        // absent -> none; embedded NUL -> none, NOT an error.
        let absent = mk("FLN_ENV_PROBE_DEFINITELY_ABSENT");
        assert_eq!(
            export_lean_io_getenv(absent),
            crate::tagged::boxi(0),
            "absent var answers none"
        );
        crate::rc::dec_ref(absent);
        let nul_name = crate::object::mk_string_unchecked(b"A\0B", 3);
        assert_eq!(
            export_lean_io_getenv(nul_name),
            crate::tagged::boxi(0),
            "embedded NUL answers none (io.cpp:966-968), never an error"
        );
        crate::rc::dec_ref(nul_name);

        // The monotone clocks: two reads never go backwards, and the nanos
        // read dominates the ms read's grain.
        let ms1 = crate::tagged::unbox(export_lean_io_mono_ms_now());
        let ns = crate::tagged::unbox(export_lean_io_mono_nanos_now());
        let ms2 = crate::tagged::unbox(export_lean_io_mono_ms_now());
        assert!(ms1 <= ms2, "mono ms never goes backwards");
        assert!(ns / 1_000_000 >= ms1, "nanos and ms share the clock");

        // tid/pid.
        assert_ne!(export_lean_io_get_tid(), 0, "tid nonzero");
        assert_eq!(
            export_lean_io_process_get_pid(),
            std::process::id(),
            "pid equals the process's own"
        );

        // app_path resolves to this very test binary.
        let ap = export_lean_io_app_path();
        assert_eq!((&raw const (*ap).m_tag).read(), 0, "app_path: ok arm");
        let ap_s = crate::object::ctor_get(ap, 0);
        let (asz, _, _, ab) = crate::object::string_fields(ap_s);
        let ap_path = String::from_utf8(ab[..asz - 1].to_vec()).expect("path UTF-8");
        assert_eq!(
            std::fs::canonicalize(&ap_path).expect("app path exists"),
            std::env::current_exe()
                .and_then(std::fs::canonicalize)
                .expect("current exe"),
            "readlink /proc/pid/exe names this binary"
        );
        crate::rc::dec_ref(ap);

        // The init flag reads true until the flip, false after —
        // restored so no other cell observes the flip.
        assert_eq!(export_lean_io_initializing(), 1, "initializing starts true");
        export_lean_io_mark_end_initialization();
        assert_eq!(export_lean_io_initializing(), 0, "the flip sticks");
        crate::fs::reset_initializing_for_tests();

        // Random bytes: exact fill, zero-byte fast path, and two draws
        // that differ (2^-256 flake bound).
        let z = export_lean_io_get_random_bytes(0);
        assert_eq!((&raw const (*z).m_tag).read(), 0, "zero-byte arm ok");
        assert_eq!(
            crate::object::sarray_fields(crate::object::ctor_get(z, 0)).1,
            0,
            "empty array"
        );
        crate::rc::dec_ref(z);
        let draw = |n: usize| -> Vec<u8> {
            let r = export_lean_io_get_random_bytes(n);
            assert_eq!((&raw const (*r).m_tag).read(), 0, "random ok");
            let ba = crate::object::ctor_get(r, 0);
            let (_, sz, _, data) = crate::object::sarray_fields(ba);
            assert_eq!(sz, n, "exact fill");
            let out = core::slice::from_raw_parts(data, sz).to_vec();
            crate::rc::dec_ref(r);
            out
        };
        assert_ne!(draw(32), draw(32), "two 32-byte draws differ");
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "RC balance across the env-misc cell");
    // Release this thread's cached small-heap pages inside the lock, so
    // thread-teardown page release cannot race a later census cell's two
    // snapshots.
    crate::membrane::drain_small_bins_for_test();
    // SAFETY: as the set_var above — still under the suite lock.
    // UNSAFE-LEDGER: FLN-UL-0400
    #[allow(unsafe_code)]
    unsafe {
        std::env::remove_var(&probe_var)
    };
}

#[test]
fn export_runtime_skins_and_byte_array_copy_slice() {
    let _g = lock();
    use crate::export::{
        export_lean_byte_array_copy_slice, export_lean_runtime_forget,
        export_lean_runtime_mark_multi_threaded, export_lean_runtime_mark_persistent,
        export_lean_string_validate_utf8,
    };

    crate::stdio::initialize_streams();
    // The mark skins run pre-shadow: a persistent object is immortal by
    // design (process-lifetime residue, like the initial stream trio).
    // SAFETY: fresh objects; marking never frees.
    // UNSAFE-LEDGER: FLN-UL-0409
    #[allow(unsafe_code)]
    unsafe {
        let a = crate::object::alloc_ctor(0, 0, 8);
        assert_eq!(
            export_lean_runtime_mark_multi_threaded(a),
            a,
            "the mt skin answers its own argument (io.cpp:1602-1605)"
        );
        let b = crate::object::alloc_ctor(0, 0, 8);
        assert_eq!(
            export_lean_runtime_mark_persistent(b),
            b,
            "the persistent skin answers its own argument"
        );
    }

    shadow::enable();
    // SAFETY: every object below is settled or DELIBERATELY leaked where
    // the pin's operation is the leak.
    // UNSAFE-LEDGER: FLN-UL-0410
    #[allow(unsafe_code)]
    unsafe {
        let mk_ba = |bytes: &[u8]| -> *mut crate::layout::LeanObject {
            let a = crate::object::alloc_sarray(1, bytes.len(), bytes.len().max(1));
            let (_, _, _, data) = crate::object::sarray_fields(a);
            core::ptr::copy_nonoverlapping(bytes.as_ptr(), data, bytes.len());
            a
        };

        // validate_utf8: both verdicts over borrowed ByteArrays.
        let ok = mk_ba("payload \u{2200}".as_bytes());
        assert_eq!(export_lean_string_validate_utf8(ok), 1, "valid bytes");
        let bad = mk_ba(&[b'a', 0xFF, b'b']);
        assert_eq!(export_lean_string_validate_utf8(bad), 0, "invalid byte");
        crate::rc::dec_ref(bad);
        crate::rc::dec_ref(ok);

        // copy_slice: the main arm — clamps, grow-to-max, exclusive copy.
        let src = mk_ba(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]);
        let dest = mk_ba(&[0, 0, 0, 0]);
        let r = export_lean_byte_array_copy_slice(
            src,
            crate::tagged::boxi(2),
            dest,
            crate::tagged::boxi(1),
            crate::tagged::boxi(5),
            true,
        );
        let (_, rsz, _, rdata) = crate::object::sarray_fields(r);
        assert_eq!(rsz, 6, "new size = max(dsz, dest_off + len)");
        assert_eq!(
            core::slice::from_raw_parts(rdata, rsz),
            &[0, 3, 4, 5, 6, 7],
            "prefix preserved, five source bytes from offset 2"
        );
        // src-offset beyond the source answers dest unchanged.
        let dest2 = mk_ba(&[9, 9]);
        let r2 = export_lean_byte_array_copy_slice(
            src,
            crate::tagged::boxi(100),
            dest2,
            crate::tagged::boxi(0),
            crate::tagged::boxi(1),
            true,
        );
        assert_eq!(r2, dest2, "out-of-range src offset is the identity arm");
        let (_, r2sz, _, r2data) = crate::object::sarray_fields(r2);
        assert_eq!(core::slice::from_raw_parts(r2data, r2sz), &[9, 9]);
        // length clamps to the source remainder.
        let dest3 = mk_ba(&[]);
        let r3 = export_lean_byte_array_copy_slice(
            src,
            crate::tagged::boxi(8),
            dest3,
            crate::tagged::boxi(0),
            crate::tagged::boxi(100),
            false,
        );
        let (_, r3sz, _, r3data) = crate::object::sarray_fields(r3);
        assert_eq!(
            core::slice::from_raw_parts(r3data, r3sz),
            &[9, 10],
            "len clamps to ssz - src_off"
        );
        crate::rc::dec_ref(r3);
        crate::rc::dec_ref(r2);
        crate::rc::dec_ref(r);
        crate::rc::dec_ref(src);

        // forget: unit answered, the argument LEAKED — the operation.
        let leaked = crate::object::alloc_ctor(0, 0, 8);
        assert_eq!(
            export_lean_runtime_forget(leaked),
            crate::tagged::boxi(0),
            "forget answers unit"
        );
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 1,
        "exactly the forgotten object survives — the leak IS the observable"
    );
    crate::membrane::drain_small_bins_for_test();
}

#[test]
fn export_stdio_reproduces_the_error_to_string_arms() {
    let _g = lock();
    use crate::export::export_lean_io_error_to_string;

    // The IO.Error pretty-printer (fln-3gv slice 8a): every arm shape of
    // Init/System/IOError.lean:271-298, with the ctor objects built here by
    // an INDEPENDENT transcription of the generated layout (raw tags and
    // offsets from IOError.c), so a drift in the module's tag constants
    // cannot silently agree with itself.
    crate::stdio::initialize_streams();
    shadow::enable();
    // SAFETY: every object is allocated and settled here; each error is
    // consumed exactly once by the printer.
    // UNSAFE-LEDGER: FLN-UL-0416
    #[allow(unsafe_code)]
    unsafe {
        let mk = |s: &str| crate::object::mk_string_unchecked(s.as_bytes(), s.chars().count());
        let take = |e: *mut crate::layout::LeanObject| -> String {
            let s = export_lean_io_error_to_string(e);
            let (sz, _, _, b) = crate::object::string_fields(s);
            let out = String::from_utf8(b[..sz - 1].to_vec()).expect("printer output is UTF-8");
            crate::rc::dec_ref(s);
            out
        };
        // The (osCode, details) family: 1 obj field, u32 after it.
        let err1 = |tag: u8, details: &str, code: u32| {
            let r = crate::object::alloc_ctor(tag, 1, 4);
            crate::object::ctor_set(r, 0, mk(details));
            crate::object::ctor_set_scalar::<u32>(r, size_of::<usize>(), code);
            r
        };
        // The (filename : String) and (filename : Option String) families:
        // 2 obj fields, u32 after them.
        let err2 = |tag: u8, f0: *mut crate::layout::LeanObject, details: &str, code: u32| {
            let r = crate::object::alloc_ctor(tag, 2, 4);
            crate::object::ctor_set(r, 0, f0);
            crate::object::ctor_set(r, 1, mk(details));
            crate::object::ctor_set_scalar::<u32>(r, 2 * size_of::<usize>(), code);
            r
        };
        let some = |s: &str| {
            let c = crate::object::alloc_ctor(1, 1, 0);
            crate::object::ctor_set(c, 0, mk(s));
            c
        };

        // unexpectedEof arrives boxed and prints the constant.
        assert_eq!(take(crate::tagged::boxi(17)), "end of file");

        // userError answers its OWN msg object, bytes untouched — never
        // decapitalized (the generated default arm, IOError.c:1683-1690).
        let msg = mk("Msg Stays Capitalized");
        crate::rc::inc_ref_n(msg, 1);
        let ue = crate::object::alloc_ctor(18, 1, 0);
        crate::object::ctor_set(ue, 0, msg);
        let s = export_lean_io_error_to_string(ue);
        assert_eq!(s, msg, "userError answers the msg object itself");
        let (usz, _, _, ub) = crate::object::string_fields(s);
        assert_eq!(&ub[..usz - 1], b"Msg Stays Capitalized");
        crate::rc::dec_ref(s);
        crate::rc::dec_ref(msg);

        // otherError: the DETAILS is the gist, decapitalized first char only.
        assert_eq!(
            take(err1(1, "Some Odd Error", 5)),
            "some Odd Error (error code: 5)"
        );
        // resourceBusy: literal gist, details decapitalized and printed.
        assert_eq!(
            take(err1(2, "Device Or Resource Busy", 16)),
            "resource busy (error code: 16, device Or Resource Busy)"
        );
        // hardwareFault and unsatisfiedConstraints DROP their details.
        assert_eq!(
            take(err1(5, "Dropped Details", 5)),
            "hardware fault (error code: 5)"
        );
        assert_eq!(
            take(err1(6, "Dropped Too", 39)),
            "directory not empty (error code: 39)"
        );
        // A non-ASCII first char is untouched; an empty details prints empty.
        assert_eq!(
            take(err1(1, "\u{2200} Details", 0)),
            "\u{2200} Details (error code: 0)"
        );
        assert_eq!(
            take(err1(3, "", 32)),
            "resource vanished (error code: 32, )"
        );

        // The bare-filename family: interrupted prints details, noFileOr-
        // Directory drops them, both carry the "\n  file: " trailer.
        assert_eq!(
            take(err2(10, mk("F.txt"), "Interrupted System Call", 4)),
            "interrupted system call (error code: 4, interrupted System Call)\n  file: F.txt"
        );
        assert_eq!(
            take(err2(11, mk("/nope/x"), "Ignored", 2)),
            "no such file or directory (error code: 2)\n  file: /nope/x"
        );

        // The Option-filename family, both arms.
        assert_eq!(
            take(err2(12, some("cfg.txt"), "Invalid Argument", 22)),
            "invalid argument (error code: 22, invalid Argument)\n  file: cfg.txt"
        );
        assert_eq!(
            take(err2(12, crate::tagged::boxi(0), "Invalid Argument", 22)),
            "invalid argument (error code: 22, invalid Argument)"
        );
        // permissionDenied: the details IS the gist — decapitalized on its
        // FIRST char only — and never reprints as a details clause.
        assert_eq!(
            take(err2(13, some("/root/f"), "Permission Denied", 13)),
            "permission Denied (error code: 13)\n  file: /root/f"
        );
        assert_eq!(
            take(err2(13, crate::tagged::boxi(0), "Permission Denied", 13)),
            "permission Denied (error code: 13)"
        );
        assert_eq!(
            take(err2(0, some("f"), "File Exists", 17)),
            "already exists (error code: 17, file Exists)\n  file: f"
        );

        // End to end through the LIVE errno decoder: the arm a real prim
        // produces prints the pin's exact shape (glibc details dropped by
        // the noFileOrDirectory arm, so the string is host-independent).
        let fname = mk("/fln/errstr/nope");
        let live_err = crate::stdio::decode_io_error(2, fname);
        crate::rc::dec_ref(fname);
        assert_eq!(
            take(live_err),
            "no such file or directory (error code: 2)\n  file: /fln/errstr/nope"
        );

        // show_error's core: the borrowed error-arm result, the exact
        // prefix, the pretty-printed error, one newline. The export hands
        // this the process stderr; the gauntlet probe binds those bytes
        // cross-runtime through a captured fd 2.
        let res = crate::stdio::io_result_mk_error(err1(1, "Boom Goes The Error", 7));
        let mut sink: Vec<u8> = Vec::new();
        crate::stdio::io_result_show_error_core(res, &mut sink);
        assert_eq!(
            sink, b"uncaught exception: boom Goes The Error (error code: 7)\n",
            "io.cpp:61-67's exact bytes"
        );
        crate::rc::dec_ref(res);
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "RC balance across the pretty-printer cell");
    crate::membrane::drain_small_bins_for_test();
}

#[test]
fn export_stdio_reproduces_get_line_over_the_process_stdin() {
    let _g = lock();
    use crate::export::{export_lean_io_prim_handle_get_line, export_lean_io_prim_handle_mk};

    // The stdin cell (fln-3gv slice 8c): the subject is FD 0 ITSELF. A
    // fixture is dup2'd onto stdin under the suite lock, the handle opens
    // /dev/stdin through the real mk prim, and getLine's four arms run
    // against the process's own standard input — the path the stdin
    // stream's getLine field wraps, minus the closure hop that is 7xe's.
    crate::stdio::initialize_streams();
    // UNSAFE-LEDGER: FLN-UL-0421
    #[allow(unsafe_code)]
    unsafe extern "C" {
        fn dup(fd: i32) -> i32;
        fn dup2(old: i32, new: i32) -> i32;
        fn close(fd: i32) -> i32;
    }
    let base = std::env::temp_dir().join(format!("fln-stdin-cell-rs-{}", std::process::id()));
    std::fs::write(&base, b"stdin one\nb\xFFr\nend").expect("seed fixture");

    shadow::enable();
    // SAFETY: fd 0 is process-global; the suite lock serializes the swap,
    // and the saved descriptor restores it before the cell ends. Every
    // object is settled.
    // UNSAFE-LEDGER: FLN-UL-0422
    #[allow(unsafe_code)]
    unsafe {
        use std::os::unix::io::IntoRawFd;
        let fixture = std::fs::File::open(&base)
            .expect("open fixture")
            .into_raw_fd();
        let saved0 = dup(0);
        assert!(saved0 >= 0 && fixture >= 0, "descriptor apparatus ready");
        assert_eq!(dup2(fixture, 0), 0, "fixture onto fd 0");
        close(fixture);

        let mk = |s: &str| crate::object::mk_string_unchecked(s.as_bytes(), s.chars().count());
        let fname = mk("/dev/stdin");
        let mres = export_lean_io_prim_handle_mk(fname, 0);
        assert_eq!((&raw const (*mres).m_tag).read(), 0, "/dev/stdin opens");
        let h = crate::object::ctor_get(mres, 0);
        crate::rc::inc_ref_n(h, 1);
        crate::rc::dec_ref(mres);
        crate::rc::dec_ref(fname);

        let take_line = |h: *mut crate::layout::LeanObject| -> Vec<u8> {
            let res = export_lean_io_prim_handle_get_line(h);
            assert_eq!((&raw const (*res).m_tag).read(), 0, "getLine ok arm");
            let s = crate::object::ctor_get(res, 0);
            let (sz, _, _, b) = crate::object::string_fields(s);
            let out = b[..sz - 1].to_vec();
            crate::rc::dec_ref(res);
            out
        };
        assert_eq!(
            take_line(h),
            b"stdin one\n",
            "terminated line, newline retained"
        );
        assert_eq!(
            take_line(h),
            "b\u{FFFD}r\n".as_bytes(),
            "the raw 0xFF recovers lossily as U+FFFD on stdin exactly as on a file"
        );
        assert_eq!(take_line(h), b"end", "EOF partial line answers ok");
        assert_eq!(
            take_line(h),
            b"",
            "read at EOF is the empty string, still ok"
        );
        crate::rc::dec_ref(h);

        assert_eq!(dup2(saved0, 0), 0, "fd 0 restored");
        close(saved0);
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "RC balance across the stdin cell");
    std::fs::remove_file(&base).ok();
    crate::membrane::drain_small_bins_for_test();
}

static FOREIGN_SUM: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);
/// The capturing putStr target for the foreign-closure control: sums the
/// delivered bytes (plus 1000x the length) and answers ok(unit).
extern "C" fn foreign_put_str_capture(
    s: *mut crate::layout::LeanObject,
    _w: *mut crate::layout::LeanObject,
) -> *mut crate::layout::LeanObject {
    // SAFETY: s is the live string the applied closure receives (consumed);
    // the fresh ok-result is settled by the applying caller.
    // UNSAFE-LEDGER: FLN-UL-0530
    #[allow(unsafe_code)]
    unsafe {
        let (n, _, _, b) = crate::object::string_fields(s);
        let sum: u64 =
            b[..n - 1].iter().map(|&x| u64::from(x)).sum::<u64>() + 1000 * ((n - 1) as u64);
        FOREIGN_SUM.store(sum, core::sync::atomic::Ordering::SeqCst);
        crate::rc::dec_ref(s);
        let ok = crate::object::alloc_ctor(0, 1, 0);
        crate::object::ctor_set(ok, 0, crate::tagged::boxi(0));
        ok
    }
}

#[test]
fn export_stdio_routes_nonfatal_panic_through_the_current_stderr_stream() {
    let _g = lock();
    use crate::export::{export_lean_panic_fn, export_lean_set_panic_messages};

    // The panic-hook seam's native half (fln-3gv slice 8d, seam measured in
    // bead comment 2111): a NON-FATAL panic's message routes through the
    // thread-current stderr stream — one putStr of msg ++ "\n" — when that
    // stream's putStr is this crate's native closure; a foreign-closure
    // stream falls back to the process stderr (the disclosed 7xe boundary);
    // and panic_messages=false silences both arms.
    crate::stdio::initialize_streams();
    // The 8h backtrace block would append its lines to every capture below;
    // suppressed via the pin's own env gate, exactly as the probe does.
    // SAFETY: single-threaded under the suite lock.
    // UNSAFE-LEDGER: FLN-UL-0532
    #[allow(unsafe_code)]
    unsafe {
        std::env::set_var("LEAN_BACKTRACE", "0")
    };
    let base = std::env::temp_dir().join(format!("fln-panic-stream-{}", std::process::id()));

    shadow::enable();
    // SAFETY: stream and handle objects settled; fd/stream state restored
    // before the cell ends; the panic under test is non-fatal by
    // construction (exit_on_panic false, no abort env).
    // UNSAFE-LEDGER: FLN-UL-0424
    #[allow(unsafe_code)]
    unsafe {
        let mk = |s: &str| crate::object::mk_string_unchecked(s.as_bytes(), s.chars().count());

        // A writable handle-backed stream becomes the current stderr.
        let fname = mk(base.to_str().expect("utf8 temp path"));
        let mres = crate::stdio::prim_handle_mk(fname, 1);
        assert_eq!((&raw const (*mres).m_tag).read(), 0, "scratch handle opens");
        let h = crate::object::ctor_get(mres, 0);
        crate::rc::inc_ref_n(h, 1);
        crate::rc::dec_ref(mres);
        crate::rc::dec_ref(fname);
        let stream = crate::stdio::stream_of_handle(h);
        let old = crate::stdio::get_set_stderr(stream);

        // The non-fatal panic: message into the STREAM, default answered.
        let r = export_lean_panic_fn(crate::tagged::boxi(0), mk("boom via stream"));
        assert_eq!(r, crate::tagged::boxi(0), "panic_fn answers its default");

        // panic_messages=false silences the stream arm too.
        export_lean_set_panic_messages(false);
        let r2 = export_lean_panic_fn(crate::tagged::boxi(0), mk("silenced"));
        assert_eq!(r2, crate::tagged::boxi(0));
        export_lean_set_panic_messages(true);

        // Restore and settle: the finalizer fcloses, publishing the bytes.
        let mine = crate::stdio::get_set_stderr(old);
        crate::rc::dec_ref(mine);
        let got = std::fs::read(&base).expect("stream file readable");
        assert_eq!(
            got, b"boom via stream\n",
            "one putStr of msg ++ newline — IO.eprintln's exact bytes, and the silenced line absent"
        );

        // A FOREIGN-closure stream is APPLIED since slice 8g: the capturing
        // closure receives msg ++ newline exactly as the pin's io_eprintln
        // delivers it.
        FOREIGN_SUM.store(0, core::sync::atomic::Ordering::SeqCst);
        let foreign = crate::object::alloc_ctor(0, 6, 0);
        for i in 0..6 {
            let c = crate::object::alloc_closure(
                foreign_put_str_capture as *mut core::ffi::c_void,
                2,
                0,
            );
            crate::object::ctor_set(foreign, i, c);
        }
        let old2 = crate::stdio::get_set_stderr(foreign);
        let r3 = export_lean_panic_fn(crate::tagged::boxi(0), mk("via foreign"));
        assert_eq!(r3, crate::tagged::boxi(0));
        let mine_f = crate::stdio::get_set_stderr(old2);
        crate::rc::dec_ref(mine_f);
        let expect: u64 = "via foreign\n".bytes().map(u64::from).sum::<u64>()
            + 1000 * ("via foreign\n".len() as u64);
        assert_eq!(
            FOREIGN_SUM.load(core::sync::atomic::Ordering::SeqCst),
            expect,
            "the foreign putStr closure received msg ++ newline via apply"
        );
        // The MALFORMED control: non-closure fields still fall back to the
        // process stderr (one disclosed control line on the test log).
        let old2 = {
            let broken = crate::object::alloc_ctor(0, 6, 0);
            for i in 0..6 {
                crate::object::ctor_set(broken, i, crate::tagged::boxi(0));
            }
            crate::stdio::get_set_stderr(broken)
        };
        let r3b = export_lean_panic_fn(
            crate::tagged::boxi(0),
            mk("fln-panic-malformed-control (expected on the test log)"),
        );
        assert_eq!(
            r3b,
            crate::tagged::boxi(0),
            "malformed stream: fallback, no crash"
        );
        let mine2 = crate::stdio::get_set_stderr(old2);
        crate::rc::dec_ref(mine2);
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "RC balance across the panic-stream cell");
    // SAFETY: single-threaded under the suite lock.
    // UNSAFE-LEDGER: FLN-UL-0533
    #[allow(unsafe_code)]
    unsafe {
        std::env::remove_var("LEAN_BACKTRACE")
    };
    std::fs::remove_file(&base).ok();
    crate::membrane::drain_small_bins_for_test();
}

#[test]
fn export_error_decoders_and_user_error_serve_the_pins_names() {
    let _g = lock();
    use crate::export::{
        export_lean_decode_io_error, export_lean_decode_uv_error, export_lean_io_error_to_string,
        export_lean_mk_io_user_error,
    };

    // The decode/mk-error export trio (franken_lean-83r export slice over
    // the 6a/6b/8a cores): the decoders answer under the pin's exported
    // names, and each result prints through the landed pretty-printer, so
    // the shapes are asserted at the byte level rather than by tag alone.
    crate::stdio::initialize_streams();
    shadow::enable();
    // SAFETY: every object is allocated and settled here; borrowed fnames
    // are settled by this cell after the borrowing calls return.
    // UNSAFE-LEDGER: FLN-UL-0431
    #[allow(unsafe_code)]
    unsafe {
        let mk = |s: &str| crate::object::mk_string_unchecked(s.as_bytes(), s.chars().count());
        let take = |e: *mut crate::layout::LeanObject| -> String {
            let s = export_lean_io_error_to_string(e);
            let (sz, _, _, b) = crate::object::string_fields(s);
            let out = String::from_utf8(b[..sz - 1].to_vec()).expect("printer output is UTF-8");
            crate::rc::dec_ref(s);
            out
        };

        // errno decoder: the optfile arm with and without a filename
        // (EINVAL 22), and the bare-fname EINTR arm (4).
        let f = mk("cfg.txt");
        assert_eq!(
            take(export_lean_decode_io_error(22, f)),
            "invalid argument (error code: 22, invalid argument)\n  file: cfg.txt"
        );
        assert_eq!(
            take(export_lean_decode_io_error(22, core::ptr::null_mut())),
            "invalid argument (error code: 22, invalid argument)"
        );
        assert_eq!(
            take(export_lean_decode_io_error(4, f)),
            "interrupted system call (error code: 4, interrupted system call)\n  file: cfg.txt"
        );

        // uv decoder: libuv's code -ENOENT stores the errno.
        assert_eq!(
            take(export_lean_decode_uv_error(-2, f)),
            "no such file or directory (error code: 2)\n  file: cfg.txt"
        );
        // i32::MIN must never panic/abort on `-neg` across the C ABI boundary.
        // libuv cuts the text at 31 bytes, so the last digit is missing.
        assert_eq!(
            take(export_lean_decode_uv_error(i32::MIN, core::ptr::null_mut())),
            "unknown system error -214748364 (error code: 2147483648)"
        );
        crate::rc::dec_ref(f);

        // userError: the ctor answers its own msg through the printer.
        let ue = export_lean_mk_io_user_error(mk("User Boom"));
        assert_eq!((&raw const (*ue).m_tag).read(), 18, "tag-18 userError");
        assert_eq!(
            take(ue),
            "User Boom",
            "toString answers the msg bytes untouched"
        );
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "RC balance across the decoder-export cell");
    crate::membrane::drain_small_bins_for_test();
}

/// Every row of the contract the pinned runtime produced, for both decoders,
/// with and without a filename. The contract names the pin it was measured at,
/// so moving the pin without measuring again fails here.
#[test]
fn the_error_decoders_match_the_measured_contract() {
    // Read when the test runs: a compiled-in copy would lie outside what the
    // admission authority digests of this crate.
    let root = fln_core::checked_workspace_root!();
    let read = |path: &str| std::fs::read_to_string(root.join(path)).expect("a checked-in file");
    let contract = read("tribunal/fixtures/c4/uv_error_contract.txt");
    let suite_lock = read("SUITE.lock");
    const PATH: &str = "/tmp/fln-uv-extract-fixture";
    let _g = lock();
    let mut lines = contract.lines();
    let measured_at = lines
        .next()
        .and_then(|line| line.strip_prefix("pin "))
        .expect("the contract names its pin");
    assert!(
        suite_lock.contains(&format!("reference leanprover/lean4 tag=v{measured_at} ")),
        "uv_error_contract.txt was measured at v{measured_at}, which is not the pin; run \
         tribunal/fixtures/c4/uv_error_extract.c against the pinned runtime"
    );
    let swept: Vec<i32> = lines
        .next()
        .and_then(|line| line.strip_prefix("swept "))
        .expect("the contract names its range")
        .split(' ')
        .map(|n| n.parse().expect("range bound"))
        .collect();
    let mut rows = std::collections::HashMap::new();
    for line in lines {
        let f: Vec<&str> = line.splitn(7, ' ').collect();
        let key = (f[0] == "uv", f[1] == "named", f[2].parse::<i32>().unwrap());
        let value = (
            f[3].parse::<u8>().unwrap(),
            f[4].parse::<u32>().unwrap(),
            f[5].to_owned(),
            f[6].to_owned(),
        );
        assert!(rows.insert(key, value).is_none(), "duplicate row {line}");
    }
    let mut used = 0;

    shadow::enable();
    // SAFETY: every object is allocated and settled in this block; the
    // decoders borrow the filename, which is released at the end.
    // UNSAFE-LEDGER: FLN-UL-0736
    #[allow(unsafe_code)]
    unsafe {
        let text = |o: *mut crate::layout::LeanObject| {
            let (size, _, _, bytes) = crate::object::string_fields(o);
            String::from_utf8(bytes[..size - 1].to_vec()).expect("UTF-8")
        };
        let path = crate::object::mk_string_unchecked(PATH.as_bytes(), PATH.len());
        for uv in [true, false] {
            for named in [true, false] {
                for errnum in 1..=swept[1] {
                    let fname = if named { path } else { core::ptr::null_mut() };
                    let error = if uv {
                        crate::fs::decode_uv_error(-errnum, fname)
                    } else {
                        crate::fs::decode_io_error(errnum, fname)
                    };
                    let tag = (&raw const (*error).m_tag).read();
                    let fields = usize::from((&raw const (*error).m_other).read());
                    let file = if fields < 2 {
                        "-"
                    } else {
                        let field = crate::object::ctor_get(error, 0);
                        if crate::tagged::is_scalar(field) {
                            "none"
                        } else if matches!(tag, 10 | 11) {
                            let stored = text(field);
                            assert_eq!(stored, if named { PATH } else { "" });
                            if named { "path" } else { "empty" }
                        } else {
                            assert_eq!(text(crate::object::ctor_get(field, 0)), PATH);
                            "some"
                        }
                    };
                    let ours = (
                        tag,
                        crate::object::ctor_get_scalar::<u32>(error, fields * size_of::<usize>()),
                        file.to_owned(),
                        text(crate::object::ctor_get(error, fields - 1)),
                    );
                    crate::rc::dec_ref(error);
                    let key = (uv, named, errnum);
                    let pin = rows.get(&key).cloned().unwrap_or_else(|| {
                        assert!(errnum > swept[0], "missing contract row {key:?}");
                        let details = format!("Unknown system error -{errnum}");
                        (1, errnum as u32, "-".to_owned(), details)
                    });
                    used += usize::from(rows.contains_key(&key));
                    assert_eq!(ours, pin, "(uv, named, errno) = {key:?}");
                }
            }
        }
        crate::rc::dec_ref(path);
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "each decoder retains the filename exactly once");
    assert_eq!(used, rows.len(), "every contract row was compared");
}

#[test]
fn export_dbg_trio_and_mk_io_error_family_serve_the_pins_names() {
    let _g = lock();
    use crate::export::{
        export_lean_dbg_sleep, export_lean_dbg_trace, export_lean_dbg_trace_if_shared,
        export_lean_io_error_to_string, export_lean_mk_io_error_already_exists,
        export_lean_mk_io_error_eof, export_lean_mk_io_error_no_file_or_directory,
    };

    // franken_lean-83r batch: the dbg trio through a captured stderr stream
    // (exact bytes) and the mk_io_error family spot-checked one per shape
    // class — the sweeps + decode cells already pin the layouts.
    crate::stdio::initialize_streams();
    let base = std::env::temp_dir().join(format!("fln-dbg-stream-rs-{}", std::process::id()));

    shadow::enable();
    // SAFETY: objects settled except the two if_shared s-args, which the
    // pin's own body leaks (object.cpp:2788-2793) — mirrored and accounted.
    // UNSAFE-LEDGER: FLN-UL-0440
    #[allow(unsafe_code)]
    unsafe {
        let mk = |s: &str| crate::object::mk_string_unchecked(s.as_bytes(), s.chars().count());
        let fname = mk(base.to_str().expect("utf8 temp path"));
        let mres = crate::stdio::prim_handle_mk(fname, 1);
        assert_eq!((&raw const (*mres).m_tag).read(), 0);
        let h = crate::object::ctor_get(mres, 0);
        crate::rc::inc_ref_n(h, 1);
        crate::rc::dec_ref(mres);
        crate::rc::dec_ref(fname);
        let old = crate::stdio::get_set_stderr(crate::stdio::stream_of_handle(h));

        let forty = crate::object::alloc_closure(
            task_state_targets::forty_two as *mut core::ffi::c_void,
            1,
            0,
        );
        let tr = export_lean_dbg_trace(mk("dbg line one"), forty);
        assert_eq!(
            crate::tagged::unbox(tr),
            42,
            "trace answers the applied thunk"
        );
        let excl = mk("exclusive-arg");
        assert_eq!(
            export_lean_dbg_trace_if_shared(mk("silent"), excl),
            excl,
            "exclusive arg passes through silently"
        );
        crate::rc::dec_ref(excl);
        let shared = mk("shared-arg");
        crate::rc::inc_ref_n(shared, 1);
        assert_eq!(export_lean_dbg_trace_if_shared(mk("loud"), shared), shared);
        crate::rc::dec_ref(shared);
        crate::rc::dec_ref(shared);
        let forty2 = crate::object::alloc_closure(
            task_state_targets::forty_two as *mut core::ffi::c_void,
            1,
            0,
        );
        assert_eq!(crate::tagged::unbox(export_lean_dbg_sleep(0, forty2)), 42);

        let mine = crate::stdio::get_set_stderr(old);
        crate::rc::dec_ref(mine);
        assert_eq!(
            std::fs::read(&base).expect("stream file"),
            b"dbg line one\nshared RC loud\n",
            "trace + the shared arm only, one putStr each, newlines appended"
        );

        // mk family: one per shape class, exact bytes through the printer.
        let take = |e: *mut crate::layout::LeanObject| -> String {
            let s = export_lean_io_error_to_string(e);
            let (sz, _, _, b) = crate::object::string_fields(s);
            let out = String::from_utf8(b[..sz - 1].to_vec()).expect("utf8");
            crate::rc::dec_ref(s);
            out
        };
        assert_eq!(
            take(export_lean_mk_io_error_already_exists(
                17,
                mk("File Exists")
            )),
            "already exists (error code: 17, file Exists)"
        );
        assert_eq!(
            take(export_lean_mk_io_error_no_file_or_directory(
                mk("gone.txt"),
                2,
                mk("Ignored")
            )),
            "no such file or directory (error code: 2)\n  file: gone.txt"
        );
        assert_eq!(
            export_lean_mk_io_error_eof(crate::tagged::boxi(0)),
            crate::tagged::boxi(17),
            "eof is box(17)"
        );
    }
    let (_events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 2,
        "exactly the two if_shared s-args survive — the pin's own leak, mirrored"
    );
    std::fs::remove_file(&base).ok();
    crate::membrane::drain_small_bins_for_test();
}

#[test]
fn inc_ref_huge_n_and_sticky_rc_protocol_match_v4_36_0() {
    use crate::export::export_lean_inc_ref_huge_n;
    use crate::rc::{RC_INC_MAX, RC_STICKY, RC_STUCK_ST};
    let _g = lock();
    // SAFETY: exclusive test allocations under the global suite lock; every
    // object is frozen then unfrozen and released cleanly before return.
    // UNSAFE-LEDGER: FLN-UL-0695
    #[allow(unsafe_code)]
    unsafe {
        let mk = |s: &str| crate::object::mk_string_unchecked(s.as_bytes(), s.chars().count());
        // 1. ST huge increment below overflow advances m_rc exactly.
        let s = mk("huge-st");
        export_lean_inc_ref_huge_n(s, RC_INC_MAX + 5);
        assert_eq!(crate::rc::read_header(s).rc, 1 + (RC_INC_MAX as i32) + 5);

        // 2. ST overflow freezes at RC_STUCK_ST; subsequent inc_ref_n and dec_ref are no-ops.
        export_lean_inc_ref_huge_n(s, i32::MAX as usize);
        assert_eq!(crate::rc::read_header(s).rc, RC_STUCK_ST);
        crate::rc::inc_ref_n(s, 1);
        assert_eq!(crate::rc::read_header(s).rc, RC_STUCK_ST);
        crate::rc::dec_ref(s);
        assert_eq!(crate::rc::read_header(s).rc, RC_STUCK_ST);

        // 3. mark_mt on a stuck-ST parent flips parent -> RC_STICKY AND still walks its ST child!
        let child = mk("child-under-stuck-st");
        let parent = crate::object::alloc_ctor(0, 1, 0);
        crate::object::ctor_set(parent, 0, child);
        export_lean_inc_ref_huge_n(parent, i32::MAX as usize);
        assert_eq!(crate::rc::read_header(parent).rc, RC_STUCK_ST);
        assert_eq!(crate::rc::read_header(child).rc, 1);
        crate::rc::mark_mt(parent);
        assert_eq!(crate::rc::read_header(parent).rc, RC_STICKY);
        assert_eq!(
            crate::rc::read_header(child).rc,
            -1,
            "mark_mt must still traverse ST children of a stuck-ST object"
        );

        // 4. dec_child leaves a sticky child frozen and untouched when its holder dies.
        let holder = crate::object::alloc_ctor(0, 1, 0);
        crate::object::ctor_set(holder, 0, parent);
        crate::rc::dec_ref(holder);
        assert_eq!(
            crate::rc::read_header(parent).rc,
            RC_STICKY,
            "dec_child must not fetch_add a sticky child"
        );

        // 5. Large ST count whose negation falls in the sticky-drop band freezes at RC_STICKY on mark_mt.
        let big_st = mk("big-st");
        export_lean_inc_ref_huge_n(big_st, 0x6000_0000);
        assert_eq!(crate::rc::read_header(big_st).rc, 0x6000_0001);
        crate::rc::mark_mt(big_st);
        assert_eq!(crate::rc::read_header(big_st).rc, RC_STICKY);

        // 6. MT chunked huge increment advances cleanly and freezes at <= RC_STICKY without panicking.
        let mt = mk("huge-mt");
        crate::rc::mark_mt(mt);
        assert_eq!(crate::rc::read_header(mt).rc, -1);
        export_lean_inc_ref_huge_n(mt, RC_INC_MAX * 2 + 7);
        assert_eq!(
            crate::rc::read_header(mt).rc,
            -1 - (RC_INC_MAX as i32 * 2) - 7
        );
        export_lean_inc_ref_huge_n(mt, usize::MAX);
        let frozen_mt = crate::rc::read_header(mt).rc;
        assert!(
            frozen_mt <= RC_STICKY,
            "MT huge increment must stop in sticky band: {frozen_mt}"
        );
        crate::rc::inc_ref_n(mt, 1);
        assert_eq!(crate::rc::read_header(mt).rc, frozen_mt);
        crate::rc::dec_ref(mt);
        assert_eq!(crate::rc::read_header(mt).rc, frozen_mt);

        // 7. Persistent rc == 0 is a no-op under huge increments.
        let pers = mk("persistent");
        crate::rc::mark_persistent(pers);
        assert_eq!(crate::rc::read_header(pers).rc, 0);
        export_lean_inc_ref_huge_n(pers, usize::MAX);
        assert_eq!(crate::rc::read_header(pers).rc, 0);

        // Test teardown: unfreeze the intentionally-frozen test allocations so bins stay clean.
        for obj in [s, parent, big_st, mt, pers] {
            (&raw mut (*obj).m_rc).write(1);
            crate::rc::dec_ref(obj);
        }
    }
    crate::membrane::drain_small_bins_for_test();
}

#[test]
fn mark_mt_external_foreach_traverses_child_and_balances_rc() {
    use core::ffi::c_void;
    let _g = lock();

    // UNSAFE-LEDGER: FLN-UL-0696
    #[allow(unsafe_code)]
    unsafe extern "C" fn finalize_child(data: *mut c_void) {
        let child = data.cast::<LeanObject>();
        if !child.is_null() && !crate::tagged::is_scalar(child) {
            // SAFETY: data holds the single owned child pointer stored when the
            // external object was allocated and released once on finalization.
            unsafe { crate::rc::dec_ref(child) };
        }
    }

    // UNSAFE-LEDGER: FLN-UL-0697
    #[allow(unsafe_code)]
    unsafe extern "C" fn foreach_child(data: *mut c_void, f: *mut LeanObject) {
        let child = data.cast::<LeanObject>();
        if !child.is_null() && !crate::tagged::is_scalar(child) {
            // Exact Lean C ABI m_foreach protocol (`uv/signal.cpp:45-47`):
            // retain f and child, then call lean_apply_1(f, child).
            // SAFETY: f is a live 1-arg closure and child is the live owned
            // object stored in data; both are retained before apply_1 consumes them.
            unsafe {
                crate::rc::inc_ref_n(f, 1);
                crate::rc::inc_ref_n(child, 1);
                crate::export::export_lean_apply_1(f, child);
            }
        }
    }

    shadow::enable();
    // SAFETY: exclusive test allocations under the global suite lock; the
    // external object owns child and releases it cleanly via finalize_child.
    // UNSAFE-LEDGER: FLN-UL-0698
    #[allow(unsafe_code)]
    unsafe {
        let class = crate::object::register_external_class(finalize_child, foreach_child);
        let child = crate::object::mk_string_unchecked(b"external-child", 14);
        let ext = crate::object::alloc_external(class, child.cast::<c_void>());
        assert_eq!(crate::rc::read_header(child).rc, 1);
        crate::rc::mark_mt(ext);
        assert_eq!(crate::rc::read_header(ext).rc, -1);
        assert_eq!(
            crate::rc::read_header(child).rc,
            -1,
            "mark_mt_fn must consume the owned arg handed by m_foreach (no +1 leak)"
        );
        crate::rc::dec_ref(ext);
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "external object and its MT child release cleanly");
    assert!(
        events
            .iter()
            .all(|e| e.kind != EventKind::DoubleRelease && e.kind != EventKind::ForeignPointer)
    );
    crate::membrane::drain_small_bins_for_test();
}

#[test]
fn typed_handles_store_take_and_look_without_disturbing_references() {
    let _guard = lock();
    shadow::enable();
    {
        let text = Obj::mk_string("kept");
        let mut array = Obj::mk_array(vec![Obj::mk_nat(7), text.clone_ref()]);
        assert_eq!(array.array_word(0), Some(7));
        assert_eq!(array.array_word(1), None, "a string is not a word");
        assert_eq!(array.array_word(2), None);
        assert_eq!(text.header().rc, 2, "looking takes no reference");
        assert_eq!(array.try_array_child(0).unwrap().unbox(), 7);
        assert_eq!(array.try_array_child(1).unwrap().string_view().3, b"kept\0");
        assert!(array.try_array_child(2).is_none());
        assert_eq!(text.header().rc, 2);

        // An exclusive array is written in place, and the old element is released.
        let identity = array.identity_token();
        assert!(array.store_array_child(1, Obj::mk_nat(8)).is_ok());
        assert_eq!(array.identity_token(), identity);
        assert_eq!(text.header().rc, 1);
        assert_eq!(array.array_word(1), Some(8));

        // A shared one is copied; the other holder sees nothing.
        let other = array.clone_ref();
        assert!(array.store_array_child(0, text.clone_ref()).is_ok());
        assert_ne!(array.identity_token(), identity);
        assert_eq!(other.identity_token(), identity);
        assert_eq!((other.header().rc, array.header().rc), (1, 1));
        assert_eq!(
            (other.array_word(0), other.array_word(1)),
            (Some(7), Some(8))
        );
        assert_eq!((array.array_word(0), array.array_word(1)), (None, Some(8)));
        assert_eq!(text.header().rc, 2);

        // A refusal hands the value back and leaves the carrier alone.
        for index in [2, usize::MAX] {
            let back = array
                .store_array_child(index, text.clone_ref())
                .unwrap_err();
            assert_eq!(back.identity_token(), text.identity_token());
        }
        for mut carrier in [
            Obj::mk_nat(3),
            Obj::mk_string("no"),
            Obj::mk_ctor(0, vec![], &[]),
        ] {
            assert!(carrier.array_word(0).is_none() && carrier.try_array_child(0).is_none());
            assert!(carrier.store_array_child(0, text.clone_ref()).is_err());
            assert!(carrier.push_array_child(text.clone_ref()).is_err());
            assert!(carrier.try_array_view().is_none());
        }
        assert_eq!(text.header().rc, 2);

        assert!(array.push_array_child(text.clone_ref()).is_ok());
        assert_eq!(array.array_view().0, 3);
        assert_eq!(text.header().rc, 3);
        let shared = array.clone_ref();
        assert!(array.push_array_child(Obj::mk_nat(1)).is_ok());
        assert_eq!((shared.array_view().0, array.array_view().0), (3, 4));
        assert_eq!(text.header().rc, 5, "the copy holds its own two references");

        let mut cell = Obj::mk_ctor(1, vec![text.clone_ref(), Obj::mk_nat(9)], &[0; 8]);
        assert!(cell.is_exclusive_ctor(1, 2));
        assert!(!cell.is_exclusive_ctor(0, 2) && !cell.is_exclusive_ctor(1, 1));
        assert!(!Obj::mk_nat(1).is_exclusive_ctor(1, 0));
        assert!(!array.is_exclusive_ctor(crate::contract::TAG_ARRAY, 0));
        assert_eq!(cell.ctor_word(1, 2, 1), Some(9));
        assert_eq!(cell.ctor_word(1, 2, 0), None, "a string is not a word");
        for (tag, fields, field) in [(0, 2, 1), (1, 1, 0), (1, 3, 1), (1, 2, 2)] {
            assert_eq!(cell.ctor_word(tag, fields, field), None);
        }
        assert_eq!(Obj::mk_nat(1).ctor_word(1, 2, 1), None);
        let alias = cell.clone_ref();
        assert!(!cell.is_exclusive_ctor(1, 2));
        assert!(
            cell.take_ctor_child(0).is_none(),
            "a shared cell keeps its fields"
        );
        assert_eq!(alias.ctor_child(0).identity_token(), text.identity_token());
        drop(alias);
        assert_eq!(text.header().rc, 6);
        let child = cell.take_ctor_child(0).unwrap();
        assert_eq!(child.identity_token(), text.identity_token());
        assert_eq!(text.header().rc, 6, "the reference moved");
        assert_eq!(cell.ctor_child(0).unbox(), 0);
        assert_eq!(cell.take_ctor_child(1).unwrap().unbox(), 9);
        assert!(
            cell.take_ctor_child(2).is_none(),
            "scalar bytes are not a field"
        );
        assert!(Obj::mk_nat(4).take_ctor_child(0).is_none());
        assert!(Obj::mk_string("no").take_ctor_child(0).is_none());
        drop((cell, child, array, shared, other));
        assert_eq!(text.header().rc, 1);
    }
    let (events, live) = shadow::disable_and_drain();
    assert_eq!(live, 0, "{events:?}");
}

#[test]
fn fbip_ctor_inline_reset_and_reuse_preserve_ownership_shadows_and_heartbeats() {
    let _guard = lock();
    crate::membrane::drain_small_bins_for_test();
    shadow::enable();
    crate::membrane::set_heartbeats(0);

    // 1. Exclusive reset + reuse keeps exact allocation address, releases prior
    //    children immediately on reset, updates tag/fields, and charges G0-6
    //    heartbeat parity.
    let head = Obj::mk_string("head-alpha");
    let tail = Obj::mk_string("tail-beta");
    let mut init_children = [Some(head.clone_ref()), Some(tail.clone_ref())];
    let cell = Obj::mk_ctor_inline(1, &mut init_children, &[]);
    assert!(init_children.iter().all(Option::is_none));
    assert_eq!(head.header().rc, 2);
    assert_eq!(tail.header().rc, 2);
    assert_eq!(
        cell.ctor_checked_field(1, 2, 0).unwrap().string_view().3,
        b"head-alpha\0"
    );
    assert_eq!(
        cell.ctor_checked_field(1, 2, 1).unwrap().string_view().3,
        b"tail-beta\0"
    );
    assert!(cell.ctor_checked_field(0, 2, 0).is_none());
    assert!(cell.ctor_checked_field(1, 3, 0).is_none());
    assert!(cell.ctor_checked_field(1, 2, 2).is_none());

    let orig_token = cell.identity_token();
    let shell = cell
        .try_reset_ctor(2, 0)
        .expect("exclusive matching cell resets");
    assert_eq!(shell.identity_token(), orig_token);
    assert_eq!(
        head.header().rc,
        1,
        "reset must drop prior child 0 immediately"
    );
    assert_eq!(
        tail.header().rc,
        1,
        "reset must drop prior child 1 immediately"
    );

    let new_head = Obj::mk_nat(42);
    let new_tail = Obj::mk_string("tail-gamma");
    let mut reuse_children = [Some(new_head), Some(new_tail.clone_ref())];
    let hb_before_reuse = crate::membrane::get_num_heartbeats();
    let (reused, did_reuse) =
        Obj::reuse_or_mk_ctor_inline(Some(shell), 2, &mut reuse_children, &[]);
    assert!(did_reuse, "exclusive reset shell must be reused in place");
    assert_eq!(
        reused.identity_token(),
        orig_token,
        "in-place reuse preserves address"
    );
    assert_eq!(reused.header().tag, 2);
    assert_eq!(reused.ctor_checked_field(2, 2, 0).unwrap().unbox(), 42);
    assert_eq!(
        reused.ctor_checked_field(2, 2, 1).unwrap().string_view().3,
        b"tail-gamma\0"
    );
    assert_eq!(new_tail.header().rc, 2);
    assert_eq!(
        crate::membrane::get_num_heartbeats(),
        hb_before_reuse + 1,
        "reuse must preserve G0-6 heartbeat accounting"
    );
    drop(reused);
    assert_eq!(new_tail.header().rc, 1);

    // 2. Shared cell (rc == 2) MUST NOT reset; alias remains untouched and
    //    reuse falls back to fresh allocation.
    let shared_a = Obj::mk_ctor(1, vec![Obj::mk_nat(7), Obj::mk_nat(8)], &[]);
    let shared_b = shared_a.clone_ref();
    assert_eq!(shared_a.header().rc, 2);
    let none_shell = shared_a.try_reset_ctor(2, 0);
    assert!(none_shell.is_none(), "shared rc==2 cell must refuse reset");
    assert_eq!(shared_b.header().rc, 1);
    assert_eq!(shared_b.ctor_checked_field(1, 2, 0).unwrap().unbox(), 7);
    assert_eq!(shared_b.ctor_checked_field(1, 2, 1).unwrap().unbox(), 8);
    let mut fresh_children = [Some(Obj::mk_nat(9)), Some(Obj::mk_nat(10))];
    let (fresh, did_reuse_shared) =
        Obj::reuse_or_mk_ctor_inline(none_shell, 1, &mut fresh_children, &[]);
    assert!(!did_reuse_shared);
    assert_ne!(fresh.identity_token(), shared_b.identity_token());
    drop(fresh);
    drop(shared_b);

    // 3. Unused reset shell dropped without reuse must free cleanly (zero leaks).
    let abandoned = Obj::mk_ctor(1, vec![head.clone_ref(), tail.clone_ref()], &[]);
    let abandoned_shell = abandoned
        .try_reset_ctor(2, 0)
        .expect("exclusive cell resets");
    assert_eq!(head.header().rc, 1);
    assert_eq!(tail.header().rc, 1);
    drop(abandoned_shell);

    // 4. Geometry mismatch refuses reset and falls back cleanly.
    let wrong_shape = Obj::mk_ctor(1, vec![Obj::mk_nat(1)], &[]);
    assert!(wrong_shape.try_reset_ctor(2, 0).is_none());

    // 5. Scalar payload with trailing alignment padding zeroes the pad word on reuse.
    let padded = Obj::mk_ctor(0, vec![Obj::mk_nat(1)], &[0xAA, 0xBB, 0xCC]);
    let pad_shell = padded.try_reset_ctor(1, 3).expect("padded ctor resets");
    let mut pad_children = [Some(Obj::mk_nat(2))];
    let (pad_reused, did_pad_reuse) =
        Obj::reuse_or_mk_ctor_inline(Some(pad_shell), 3, &mut pad_children, &[0x11, 0x22, 0x33]);
    assert!(did_pad_reuse);
    assert_eq!(pad_reused.ctor_scalar_u64(8), 0x0000_0000_0033_2211);
    drop(pad_reused);

    drop(new_tail);
    drop(head);
    drop(tail);

    let (events, live) = shadow::disable_and_drain();
    assert_eq!(
        live, 0,
        "all FBIP reset/reuse allocations must balance to zero live"
    );
    assert!(
        events
            .iter()
            .all(|e| e.kind != EventKind::DoubleRelease && e.kind != EventKind::ForeignPointer),
        "no ownership shadow faults may occur during FBIP reset/reuse"
    );
    crate::membrane::drain_small_bins_for_test();
}
