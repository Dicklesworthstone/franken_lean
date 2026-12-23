//! Tri-state reference counting (plan §6.2, bead fln-lld) — the exact
//! Reference discipline (`lean.h:535-583`, `object.cpp:335-457`):
//!
//! * `m_rc > 0`: single-threaded plain count (fast path).
//! * `m_rc < 0`: multi-threaded negative count; increment is atomic
//!   `fetch_sub`, decrement is atomic `fetch_add`, and the object dies when
//!   a decrement observes `-1` (`object.cpp:443-457`).
//! * `m_rc == 0`: persistent — never counted (compact-region residents and
//!   `lean_mark_persistent` graphs).
//!
//! Deletion is an explicit iterative worklist exactly like upstream's todo
//! list (`object.cpp:431-441`) — never recursion, so teardown depth is
//! bounded on any stack (the dev-box "unlimited stack" trap is covered by a
//! bounded-stack test). Upstream threads the todo list through dead object
//! headers; we use a `Vec`, which is observationally identical (the header
//! repurposing is only ever visible to the allocator's own dead objects) and
//! keeps headers intact for the shadow quarantine.

use crate::contract::{
    TAG_ARRAY, TAG_CLOSURE, TAG_EXTERNAL, TAG_MAX_CTOR_TAG, TAG_MPZ, TAG_PROMISE, TAG_REF,
    TAG_RESERVED, TAG_SCALAR_ARRAY, TAG_STRING, TAG_TASK, TAG_THUNK,
};
use crate::layout::{
    LeanArrayObject, LeanClosureObject, LeanObject, LeanPromiseObject, LeanSarrayObject,
    LeanStringObject,
};
use crate::membrane;
use crate::object;
use crate::shadow;
use crate::tagged::is_scalar;
use core::sync::atomic::{AtomicI32, Ordering};

/// A loaded object header (plain reads, mirroring the C fast paths' direct
/// field access).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Header {
    pub rc: i32,
    pub cs_sz: u16,
    pub other: u8,
    pub tag: u8,
}

/// Load the header of a live object.
///
/// # Safety
/// `o` must point at a live (or quarantined) membrane object; must not be a
/// boxed scalar.
// UNSAFE-LEDGER: FLN-UL-0035
#[allow(unsafe_code)]
#[inline]
pub(crate) unsafe fn read_header(o: *mut LeanObject) -> Header {
    debug_assert!(!is_scalar(o));
    // SAFETY: live object per caller contract. `m_rc` goes through the atomic
    // probe because it is concurrently modified on MT objects; the other three
    // fields are plain reads, which is sound because nothing ever writes them
    // after `init_st_header` — they are immutable for the object's lifetime.
    unsafe {
        Header {
            rc: atomic_rc(o).load(Ordering::Relaxed),
            cs_sz: (&raw const (*o).m_cs_sz).read(),
            other: (&raw const (*o).m_other).read(),
            tag: (&raw const (*o).m_tag).read(),
        }
    }
}

/// `lean_set_st_header` under `LEAN_MIMALLOC` (`lean.h:635-643`): `m_rc = 1`,
/// tag and `m_other` set, `m_cs_sz` left exactly as allocation wrote it.
///
/// # Safety
/// `o` freshly minted by the membrane and not yet shared.
// UNSAFE-LEDGER: FLN-UL-0036
#[allow(unsafe_code)]
pub(crate) unsafe fn init_st_header(o: *mut LeanObject, tag: u8, other: u8) {
    // SAFETY: exclusive access to a fresh allocation.
    unsafe {
        (&raw mut (*o).m_rc).write(1);
        (&raw mut (*o).m_other).write(other);
        (&raw mut (*o).m_tag).write(tag);
    }
}

/// The multi-threaded header (`lean_set_task_header`, `object.cpp:1125-1130`):
/// born with one MT token (`m_rc = -1`). `m_cs_sz` keeps the membrane's size
/// prefix — the disclosed deviation from the pin's zeroing (task_manager.rs
/// module doc).
///
/// # Safety
/// Exclusive access to a fresh allocation.
// UNSAFE-LEDGER: FLN-UL-0243
#[allow(unsafe_code)]
pub(crate) unsafe fn init_mt_header(o: *mut LeanObject, tag: u8, other: u8) {
    // SAFETY: exclusive access to a fresh allocation.
    unsafe {
        (&raw mut (*o).m_rc).write(-1);
        (&raw mut (*o).m_other).write(other);
        (&raw mut (*o).m_tag).write(tag);
    }
}

/// `lean_get_rc_mt_addr` (`lean.h:552-554`): the atomic view of `m_rc`.
///
/// EVERY read of `m_rc` goes through here as a `Relaxed` load, including the
/// mode probes that only want to know which arm of the tri-state protocol
/// applies. That is a deliberate DIVERGENCE from the Reference, which reads
/// plainly on the ST/persistent branches.
///
/// The reason: on an MT object other threads are performing atomic
/// read-modify-writes on this exact address, so a plain `ptr::read` races with
/// them. Miri reports "Data race detected between (1) non-atomic read and (2)
/// atomic read-modify-write" on precisely this shape, and `mt_stress` drives it
/// thousands of times per run. Aligned 32-bit loads do not tear on any
/// certified platform, so the value was never wrong in practice — but a data
/// race is UB by the memory model whatever the hardware does, and the crate
/// whose job is to promise memory safety across a threading boundary cannot
/// rest on "the compiler probably will not exploit this". Upstream's C++ has
/// the same shape and gets away with it because no sanitizer is pointed at it.
///
/// `Relaxed` is the right strength and costs nothing (the same `mov` on x86-64
/// and aarch64): a probe deliberately accepts a possibly-stale value, and
/// whichever arm it selects re-establishes its own guarantee — the MT arm
/// through its `AcqRel` RMW, the ST arm through the single-owner invariant that
/// makes a stale read impossible there.
///
/// The WRITE side still matches the Reference exactly: ST writes stay plain,
/// because the single-owner invariant means nothing else can be touching them,
/// and the ST-to-MT transition happens before the object is published.
///
/// # Safety
/// `o` live object; `m_rc` is 4-aligned by the header layout.
// UNSAFE-LEDGER: FLN-UL-0037
#[allow(unsafe_code)]
unsafe fn atomic_rc<'a>(o: *mut LeanObject) -> &'a AtomicI32 {
    // SAFETY: m_rc is a valid, 4-aligned i32 within a live object; AtomicI32
    // has the same layout as i32.
    unsafe { AtomicI32::from_ptr(&raw mut (*o).m_rc) }
}

/// Lean v4.36.0 sticky RC thresholds (`lean.h:664-701`).
pub(crate) const RC_STICKY: i32 = i32::MIN + 0x1000_0000;
pub(crate) const RC_STICKY_DROP: i32 = i32::MIN + 0x2000_0000;
pub(crate) const RC_INC_MAX: usize = 0x1_0000;
pub(crate) const RC_STUCK_ST: i32 = i32::MIN + (RC_INC_MAX as i32);

/// `lean_is_unstuck_mt` (`lean.h:671-673`): true iff `rc` is a live MT count
/// above the sticky freeze threshold (rejects persistent `0`, ST `> 0`, and
/// stuck/sticky counts `<= RC_STICKY`).
#[inline]
const fn is_unstuck_mt(rc: i32) -> bool {
    (rc as u32) > (RC_STICKY as u32)
}

/// `lean_is_never_freed` (`lean.h:679-682`): for a non-ST count (`rc <= 0`),
/// true iff persistent (`0`) or at/below `RC_STICKY_DROP` (never decremented
/// or freed).
#[inline]
const fn is_never_freed(rc: i32) -> bool {
    debug_assert!(rc <= 0);
    (rc as u32) <= (RC_STICKY_DROP as u32)
}

/// `is_unshared` (`object.cpp:649-652`): true iff one thread owns the object
/// (plain ST `rc > 0`, or an ST count that overflowed into `<= RC_STUCK_ST`).
#[inline]
const fn is_unshared(rc: i32) -> bool {
    rc > 0 || rc <= RC_STUCK_ST
}

/// `lean_inc_ref_n` (`lean.h:707-725`). ST: plain add. Unstuck MT: atomic
/// `fetch_sub` (the count is negative). Persistent or sticky: no-op.
///
/// # Safety
/// `o` live non-scalar object.
// UNSAFE-LEDGER: FLN-UL-0038
#[allow(unsafe_code)]
#[inline]
pub(crate) unsafe fn inc_ref_n(o: *mut LeanObject, n: usize) {
    if !shadow::check_rc_target(o as usize, "inc_ref_n") {
        return;
    }
    if n == 0 {
        return;
    }
    // SAFETY: live object; ST branch has single-thread exclusivity by the
    // tri-state invariant, MT branch is atomic and checked against i32::MIN
    // underflow so it can never wrap a negative MT count into a positive ST
    // or zero persistent encoding; stuck/sticky counts are frozen no-ops.
    unsafe {
        let rc = atomic_rc(o).load(Ordering::Relaxed);
        if rc > 0 {
            let n = i32::try_from(n).expect("rc increment overflows i32");
            // Faults in every profile, deliberately. A wrapped ST count is not
            // a large count — it is a negative one, and `m_rc < 0` *is* the MT
            // encoding here, so wrapping would silently hand the object to the
            // atomic path with nothing synchronizing it. This guard was a
            // `debug_assert!` beside a `wrapping_add`, i.e. absent from release
            // builds; `st_refcount_overflow_faults_rather_than_wrapping_into_the_mt_encoding`
            // fails in `--release` without the `checked_add`.
            let next = rc.checked_add(n).expect("single-threaded RC overflow");
            (&raw mut (*o).m_rc).write(next);
        } else if is_unstuck_mt(rc) {
            let n = i32::try_from(n).expect("rc increment overflows i32");
            let _ = atomic_rc(o).try_update(Ordering::Relaxed, Ordering::Relaxed, |cur| {
                if !is_unstuck_mt(cur) {
                    return None;
                }
                assert!(cur < 0, "multi-threaded RC observed positive count");
                Some(cur.checked_sub(n).expect("multi-threaded RC overflow"))
            });
        }
    }
}

/// `lean_inc_ref_huge_n` (`object.cpp:433-452`): cold path of `lean_inc_ref_n`
/// for increments above `LEAN_RC_INC_MAX`. Freezes overflowing ST counts at
/// `LEAN_RC_STUCK_ST` and chunks unstuck MT counts by `LEAN_RC_INC_MAX` until
/// `n == 0` or the count enters the sticky range; persistent (`rc == 0`) and
/// already-sticky counts are no-ops.
///
/// # Safety
/// `o` live non-scalar object.
// UNSAFE-LEDGER: FLN-UL-0692
#[allow(unsafe_code)]
pub(crate) unsafe fn inc_ref_huge_n(o: *mut LeanObject, mut n: usize) {
    if !shadow::check_rc_target(o as usize, "inc_ref_huge_n") {
        return;
    }
    if n == 0 {
        return;
    }
    // SAFETY: live object; ST branch holds single-thread exclusivity, MT branch
    // uses relaxed atomic RMWs bounded by `RC_INC_MAX` and stops once sticky.
    unsafe {
        let rc = atomic_rc(o).load(Ordering::Relaxed);
        if rc > 0 {
            if n > (i32::MAX - rc) as usize {
                (&raw mut (*o).m_rc).write(RC_STUCK_ST);
            } else {
                (&raw mut (*o).m_rc).write(rc + (n as i32));
            }
        } else {
            while n > 0 && is_unstuck_mt(atomic_rc(o).load(Ordering::Relaxed)) {
                let chunk = n.min(RC_INC_MAX);
                atomic_rc(o).fetch_sub(chunk as i32, Ordering::Relaxed);
                n -= chunk;
            }
        }
    }
}

/// `lean_dec_ref` (`lean.h:574-580`): fast decrement, cold path at 1/MT.
///
/// # Safety
/// `o` live non-scalar object; the caller gives up one owned reference.
// UNSAFE-LEDGER: FLN-UL-0039
#[allow(unsafe_code)]
#[inline]
pub(crate) unsafe fn dec_ref(o: *mut LeanObject) {
    if !shadow::check_rc_target(o as usize, "dec_ref") {
        return;
    }
    // SAFETY: live object; branches mirror the upstream inline exactly.
    unsafe {
        let rc = atomic_rc(o).load(Ordering::Relaxed);
        if rc > 1 {
            (&raw mut (*o).m_rc).write(rc - 1);
        } else if rc != 0 {
            dec_ref_cold(o);
        }
    }
}

/// The worklist child-decrement — `dec(o, todo)` in `object.cpp:335-347`.
///
/// # Safety
/// `o` valid object pointer or boxed scalar; one owned reference given up.
// UNSAFE-LEDGER: FLN-UL-0040
#[allow(unsafe_code)]
unsafe fn dec_child(o: *mut LeanObject, todo: &mut Vec<*mut LeanObject>) {
    if is_scalar(o) {
        return;
    }
    if !shadow::check_rc_target(o as usize, "dec_child") {
        return;
    }
    // SAFETY: live object; mirrors object.cpp's dec() including the MT
    // acquire-release handshake on the last release.
    unsafe {
        let rc = atomic_rc(o).load(Ordering::Relaxed);
        if rc > 1 {
            (&raw mut (*o).m_rc).write(rc - 1);
        } else if rc == 1 {
            todo.push(o);
        } else if is_never_freed(rc) {
        } else if atomic_rc(o).fetch_add(1, Ordering::AcqRel) == -1 {
            todo.push(o);
        }
    }
}

/// `lean_object_byte_size` (`object.cpp:242-259` under `LEAN_MIMALLOC`):
/// big-path categories compute from salient fields; small-path categories
/// report the header's `m_cs_sz`.
///
/// # Safety
/// `o` live non-scalar object.
// UNSAFE-LEDGER: FLN-UL-0041
#[allow(unsafe_code)]
pub(crate) unsafe fn object_byte_size(o: *mut LeanObject) -> usize {
    // SAFETY: live object; each arm reads only that category's salient
    // fields, per the size formulas in lean.h (array:857, sarray:1048,
    // string:1209, closure:818).
    unsafe {
        let h = read_header(o);
        match h.tag {
            t if t == TAG_ARRAY => {
                size_of::<LeanArrayObject>()
                    + size_of::<*mut LeanObject>() * object::array_fields(o).1
            }
            t if t == TAG_SCALAR_ARRAY => {
                let (elem, _, cap, _) = object::sarray_fields(o);
                size_of::<LeanSarrayObject>() + usize::from(elem) * cap
            }
            t if t == TAG_STRING => {
                let s = o.cast::<LeanStringObject>();
                size_of::<LeanStringObject>() + (&raw const (*s).m_capacity).read()
            }
            t if t == TAG_CLOSURE => {
                let c = o.cast::<LeanClosureObject>();
                size_of::<LeanClosureObject>()
                    + size_of::<*mut LeanObject>()
                        * usize::from((&raw const (*c).m_num_fixed).read())
            }
            _ => usize::from(h.cs_sz),
        }
    }
}

/// `lean_del_core` + `lean_del_core_other` (`object.cpp:381-441`): release
/// one dead object, pushing its owned children on the worklist.
///
/// Slice-1 restrictions (typed, not silent): tasks must be Finished
/// (`m_imp == NULL`; scheduled tasks arrive with bead fln-3gv) and external
/// finalizers run but `m_foreach` is never needed on the death path.
///
/// # Safety
/// `o` dead (this call owns the last reference) non-scalar membrane object.
// UNSAFE-LEDGER: FLN-UL-0042
#[allow(unsafe_code)]
unsafe fn del_core(o: *mut LeanObject, todo: &mut Vec<*mut LeanObject>) {
    // SAFETY: last-reference ownership; every read precedes the release of
    // the block it reads from; children ownership transfers to the worklist.
    unsafe {
        let h = read_header(o);
        let sz = object_byte_size(o);
        if h.tag <= TAG_MAX_CTOR_TAG {
            for i in 0..usize::from(h.other) {
                dec_child(object::ctor_get(o, i), todo);
            }
            membrane::release_with_size(o, sz, "del.ctor");
            return;
        }
        match h.tag {
            t if t == TAG_CLOSURE => {
                let (_, _, num_fixed, args) = object::closure_fields(o);
                for i in 0..usize::from(num_fixed) {
                    dec_child(args.add(i).read(), todo);
                }
                membrane::release_with_size(o, sz, "del.closure");
            }
            t if t == TAG_ARRAY => {
                let (size, _) = object::array_fields(o);
                for i in 0..size {
                    dec_child(object::array_get(o, i), todo);
                }
                membrane::release_with_size(o, sz, "del.array");
            }
            t if t == TAG_SCALAR_ARRAY => membrane::release_with_size(o, sz, "del.sarray"),
            t if t == TAG_STRING => membrane::release_with_size(o, sz, "del.string"),
            t if t == TAG_MPZ => {
                object::mpz_drop_limbs(o);
                membrane::release_with_size(o, sz, "del.mpz");
            }
            t if t == TAG_THUNK => {
                let (v, c) = object::thunk_fields(o);
                if !c.is_null() {
                    dec_child(c, todo);
                }
                if !v.is_null() {
                    dec_child(v, todo);
                }
                membrane::release_with_size(o, sz, "del.thunk");
            }
            t if t == TAG_REF => {
                let v = object::ref_value(o);
                if !v.is_null() {
                    dec_child(v, todo);
                }
                membrane::release_with_size(o, sz, "del.ref");
            }
            t if t == TAG_TASK => {
                if let Some(mgr) = crate::task_manager::manager() {
                    // `deactivate_task` (object.cpp:1025-1037,1115-1121):
                    // finished tasks release value + block; unfinished ones
                    // are stripped and left Deactivated for the manager's
                    // own transitions to free. The manager pushes exactly
                    // the references this teardown owes to the todo stack.
                    mgr.deactivate_for_teardown(
                        crate::task_manager::TaskPtr(o.cast()),
                        &mut |child| dec_child(child, todo),
                    );
                } else {
                    let (v, imp) = object::task_fields(o);
                    debug_assert!(
                        imp.is_null(),
                        "scheduled tasks cannot exist without the task manager"
                    );
                    if !imp.is_null() {
                        shadow::on_traversal_skip(TAG_TASK, "del.task.imp");
                    }
                    if !v.is_null() {
                        dec_child(v, todo);
                    }
                    membrane::release_with_size(o, sz, "del.task");
                }
            }
            t if t == TAG_PROMISE => {
                let r = (&raw const (*o.cast::<LeanPromiseObject>()).m_result).read();
                if let Some(mgr) = crate::task_manager::manager() {
                    // `deactivate_promise` (object.cpp:1314-1318): dropping
                    // an unresolved promise resolves its task to `none`
                    // (box 0) and wakes every waiter, then releases the
                    // promise's task token.
                    if !r.is_null() {
                        mgr.resolve(crate::task_manager::TaskPtr(r), crate::tagged::boxi(0));
                    }
                }
                if !r.is_null() {
                    dec_child(r.cast::<LeanObject>(), todo);
                }
                membrane::release_with_size(o, sz, "del.promise");
            }
            t if t == TAG_EXTERNAL => {
                let (class, data) = object::external_fields(o);
                ((*class).m_finalize)(data);
                membrane::release_with_size(o, sz, "del.external");
            }
            t if t == TAG_RESERVED => {
                debug_assert!(false, "del on reserved/poisoned tag");
                shadow::on_traversal_skip(TAG_RESERVED, "del.reserved");
            }
            _ => unreachable!("del_core: unknown tag {}", h.tag),
        }
    }
}

/// `lean_dec_ref_cold` (`object.cpp:443-457`): the death test plus the
/// iterative deletion loop.
///
/// # Safety
/// `o` live non-scalar object whose caller gives up one owned reference and
/// has already observed `m_rc == 1 || m_rc < 0`.
// UNSAFE-LEDGER: FLN-UL-0043
#[allow(unsafe_code)]
pub(crate) unsafe fn dec_ref_cold(o: *mut LeanObject) {
    // The cold path is also a public entry point, and it was the only RC
    // entry that skipped the shadow: a double-release or a foreign pointer
    // through it recorded nothing and proceeded to free (review finding).
    // Same law as every sibling: check first, and on a failed check release
    // nothing.
    if !shadow::check_rc_target(o as usize, "dec_ref_cold") {
        return;
    }
    // SAFETY: live object; mirrors the upstream cold path (`object.cpp:455-471`)
    // including the sticky/never-freed guard; the AcqRel fetch_add pairs MT
    // decrements so exactly one thread observes -1 and frees.
    unsafe {
        let rc = atomic_rc(o).load(Ordering::Relaxed);
        if rc != 1 {
            if is_never_freed(rc) {
                return;
            }
            if atomic_rc(o).fetch_add(1, Ordering::AcqRel) != -1 {
                return;
            }
        }
        let mut todo: Vec<*mut LeanObject> = Vec::new();
        del_core(o, &mut todo);
        while let Some(next) = todo.pop() {
            del_core(next, &mut todo);
        }
    }
}

/// `lean_mark_persistent` (`object.cpp:553-620`): iteratively zero `m_rc`
/// over the reachable graph. Slice-1 restriction: external objects cannot be
/// traversed (their `m_foreach` takes a Lean closure — bead franken_lean-7xe);
/// encountering one is a typed skip, asserted in debug.
///
/// # Safety
/// `o` valid object pointer or boxed scalar; the graph must not be mutated
/// concurrently (upstream requires the same).
// UNSAFE-LEDGER: FLN-UL-0044
#[allow(unsafe_code)]
pub(crate) unsafe fn mark_persistent(o: *mut LeanObject) {
    let mut todo = vec![o];
    // SAFETY: every pointer pushed is a child slot read from a live object;
    // traversal matches object.cpp's category switch.
    unsafe {
        while let Some(o) = todo.pop() {
            if is_scalar(o) {
                continue;
            }
            let h = read_header(o);
            if h.rc == 0 {
                continue;
            }
            (&raw mut (*o).m_rc).write(0);
            push_children(o, h, &mut todo, "mark_persistent");
        }
    }
}

/// `lean_mark_mt` (`object.cpp:649-695`): negate ST counts over the graph,
/// freezing stuck-ST (`<= RC_STUCK_ST`) or drop-band (`-rc <= RC_STICKY_DROP`)
/// counts at `RC_STICKY` so their children are still traversed and no later
/// `mark_mt` treats them as unshared.
///
/// # Safety
/// As [`mark_persistent`].
// UNSAFE-LEDGER: FLN-UL-0045
#[allow(unsafe_code)]
pub(crate) unsafe fn mark_mt(o: *mut LeanObject) {
    if is_scalar(o) {
        return;
    }
    // SAFETY: as mark_persistent; unshared objects (plain ST or stuck-ST) are
    // transitioned to MT/sticky and walked, matching `object.cpp:649-670`.
    unsafe {
        if !is_unshared(atomic_rc(o).load(Ordering::Relaxed)) {
            return;
        }
        let mut todo = vec![o];
        while let Some(o) = todo.pop() {
            if is_scalar(o) {
                continue;
            }
            let h = read_header(o);
            if !is_unshared(h.rc) {
                continue;
            }
            let next_rc = if h.rc < 0 || -h.rc <= RC_STICKY_DROP {
                RC_STICKY
            } else {
                -h.rc
            };
            (&raw mut (*o).m_rc).write(next_rc);
            push_children(o, h, &mut todo, "mark_mt");
        }
    }
}

/// `mark_persistent_fn` (`object.cpp:542-545`): the closure target the
/// external arm hands to a class's `m_foreach`.
// UNSAFE-LEDGER: FLN-UL-0312
#[allow(unsafe_code)]
extern "C" fn mark_persistent_fn(o: *mut LeanObject) -> *mut LeanObject {
    // SAFETY: o is a live child the foreach yields; marking never frees.
    unsafe {
        mark_persistent(o);
    }
    crate::tagged::boxi(0)
}

/// `mark_mt_fn` (`object.cpp:641-645`): the mt-walk sibling. Consumes its
/// owned `obj_arg` reference after marking the child MT, matching Lean's
/// `m_foreach` calling convention (`lean_inc(child); lean_apply_1(f, child)`).
// UNSAFE-LEDGER: FLN-UL-0313
#[allow(unsafe_code)]
extern "C" fn mark_mt_fn(o: *mut LeanObject) -> *mut LeanObject {
    // SAFETY: o is a live child yielded as an owned `obj_arg` by `m_foreach`;
    // mark_mt flips it to MT and dec_ref consumes the owned argument reference.
    unsafe {
        mark_mt(o);
        if !is_scalar(o) {
            dec_ref(o);
        }
    }
    crate::tagged::boxi(0)
}

/// Shared child-traversal for the mark walks (the category switches of
/// `object.cpp:571-617` / `646-681`; the external arm applies the class's
/// `m_foreach` with the op's marking closure, the pin's own mechanism).
///
/// # Safety
/// `o` live object with header `h`; `todo` receives borrowed child pointers.
// UNSAFE-LEDGER: FLN-UL-0046
#[allow(unsafe_code)]
unsafe fn push_children(
    o: *mut LeanObject,
    h: Header,
    todo: &mut Vec<*mut LeanObject>,
    op: &'static str,
) {
    // SAFETY: bounds come from the same header the caller loaded; each read
    // is within the category's salient area.
    unsafe {
        if h.tag <= TAG_MAX_CTOR_TAG {
            for i in 0..usize::from(h.other) {
                todo.push(object::ctor_get(o, i));
            }
            return;
        }
        match h.tag {
            t if t == TAG_SCALAR_ARRAY || t == TAG_STRING || t == TAG_MPZ => {}
            t if t == TAG_EXTERNAL => {
                // The pin's arm exactly (object.cpp:582-587 persistent,
                // 663-668 mt): the class's m_foreach applies a marking
                // closure per boxed child. Implementable since 83r slice
                // 4's apply machinery landed — this closes the slice-1
                // restriction (franken_lean-7xe) that used to refuse here;
                // an unknown op still refuses rather than guessing a walk.
                let target: *mut core::ffi::c_void = match op {
                    "mark_persistent" => mark_persistent_fn as *mut core::ffi::c_void,
                    "mark_mt" => mark_mt_fn as *mut core::ffi::c_void,
                    _ => {
                        debug_assert!(false, "external traversal under unknown op {op}");
                        shadow::on_traversal_skip(TAG_EXTERNAL, op);
                        return;
                    }
                };
                let (class, data) = object::external_fields(o);
                let f = object::alloc_closure(target, 1, 0);
                ((*class).m_foreach)(data, f);
                dec_ref(f);
            }
            t if t == TAG_TASK => {
                // The pin's traversal FORCES a task (`lean_task_get`,
                // object.cpp:589/664): marking blocks until the task is
                // finished, then walks its value.
                let (mut v, imp) = object::task_fields(o);
                if v.is_null() {
                    if let Some(mgr) = crate::task_manager::manager() {
                        mgr.wait_for(crate::task_manager::TaskPtr(o.cast()));
                        v = object::task_fields(o).0;
                    } else {
                        debug_assert!(
                            imp.is_null(),
                            "scheduled tasks cannot exist without the task manager"
                        );
                    }
                }
                if !v.is_null() {
                    todo.push(v);
                }
            }
            t if t == TAG_PROMISE => {
                let r = (&raw const (*o.cast::<LeanPromiseObject>()).m_result).read();
                if !r.is_null() {
                    todo.push(r.cast::<LeanObject>());
                }
            }
            t if t == TAG_CLOSURE => {
                let (_, _, num_fixed, args) = object::closure_fields(o);
                for i in 0..usize::from(num_fixed) {
                    todo.push(args.add(i).read());
                }
            }
            t if t == TAG_ARRAY => {
                let (size, _) = object::array_fields(o);
                for i in 0..size {
                    todo.push(object::array_get(o, i));
                }
            }
            t if t == TAG_THUNK => {
                let (v, c) = object::thunk_fields(o);
                if !c.is_null() {
                    todo.push(c);
                }
                if !v.is_null() {
                    todo.push(v);
                }
            }
            t if t == TAG_REF => {
                let v = object::ref_value(o);
                if !v.is_null() {
                    todo.push(v);
                }
            }
            _ => unreachable!("push_children: unknown tag {}", h.tag),
        }
    }
}

/// Deterministic MT stress harness for the atomic RC lanes: after
/// `mark_mt`, `threads` scoped threads each perform `iters` balanced
/// inc/dec pairs; count conservation is exact regardless of interleaving.
/// Lives here so tests stay safe code.
///
/// # Safety
/// `o` live MT (or persistent) object that outlives the call.
// UNSAFE-LEDGER: FLN-UL-0047
#[allow(unsafe_code)]
pub(crate) unsafe fn mt_stress(o: *mut LeanObject, threads: usize, iters: usize) {
    struct SendPtr(*mut LeanObject);
    // SAFETY: MT objects are exactly the ones whose RC traffic is atomic;
    // the pointer outlives the scope per caller contract.
    // UNSAFE-LEDGER: FLN-UL-0048
    #[allow(unsafe_code)]
    unsafe impl Send for SendPtr {}
    std::thread::scope(|s| {
        for _ in 0..threads {
            let p = SendPtr(o);
            s.spawn(move || {
                let p = p;
                for _ in 0..iters {
                    // SAFETY: caller keeps `o` alive across the scope; all
                    // traffic on an MT object is atomic.
                    unsafe {
                        inc_ref_n(p.0, 1);
                        dec_ref(p.0);
                    }
                }
            });
        }
    });
}
