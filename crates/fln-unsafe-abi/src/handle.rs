//! Safe RAII object handles over the CompatHeap (bead fln-lld).
//!
//! `Obj` is the exported safe surface (re-exported by `fln-rt::obj` behind
//! `forbid(unsafe_code)`): a linear owned reference. Every public item here
//! carries a reviewed `ci/BOUNDARY_API.txt` row (D3 law b). Invariant (the
//! safety argument for every method below):
//!
//! > An `Obj` holds either a boxed scalar or a pointer to a live membrane
//! > object on which this `Obj` owns exactly one RC reference. Constructors
//! > establish the invariant; `clone_ref` adds a reference before copying
//! > the pointer; `Drop` surrenders the reference. Borrowed reads never
//! > expose raw pointers. Immutable variable-size payloads may escape only as
//! > slices whose lifetime is tied to the owning `&Obj`.
//!
//! Handles are deliberately `!Send`/`!Sync` (raw-pointer field): the ST fast
//! path's exclusivity is structural. Cross-thread traffic goes through
//! `mark_mt` + the atomic lanes (`stress_mt`), mirroring upstream's
//! discipline exactly.

use crate::contract::{MAX_CTOR_NUM_OBJS, MAX_CTOR_SCALARS_SIZE, TAG_MAX_CTOR_TAG};
use crate::export;
use crate::layout::{LeanCtorObject, LeanObject};
use crate::membrane;
use crate::object;
use crate::rc::{self, Header};
use crate::shadow;
use crate::tagged;

pub mod fs;
pub mod stdout_capture;

/// Flush native writes to the process stdout before a host publishes through
/// its own stdout buffer. Thread-local stream overrides and other files are
/// untouched. An error retains any bytes the OS already accepted; no action is
/// repeated and no logical IO result or declaration authority is produced.
pub fn flush_native_stdout() -> std::io::Result<()> {
    crate::stdio::flush_native_stdout()
}

/// Boxed-convention function types for the callable-closure constructors: every
/// parameter and the result are `lean_object*`, per the pin's `m_fun` contract
/// (`lean.h:211-217`; apply arms `apply.cpp:101-460`).
///
/// Reachable today from the apply cells only (hence the scoped dead_code
/// allowance, contract.rs precedent): the production consumer is Golem's
/// dispatch (bead franken_lean-7xe increments 5+), which widens these to the
/// reviewed public surface through fln-rt when it lands — a deliberate act
/// with BOUNDARY_API rows, never a default.
#[allow(dead_code)]
pub(crate) type BoxedFn1 = extern "C" fn(*mut LeanObject) -> *mut LeanObject;
/// Binary boxed-convention target ([`BoxedFn1`]).
#[allow(dead_code)]
pub(crate) type BoxedFn2 = extern "C" fn(*mut LeanObject, *mut LeanObject) -> *mut LeanObject;
/// Ternary boxed-convention target ([`BoxedFn1`]).
#[allow(dead_code)]
pub(crate) type BoxedFn3 =
    extern "C" fn(*mut LeanObject, *mut LeanObject, *mut LeanObject) -> *mut LeanObject;
use core::ffi::c_void;
use std::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};

/// Count of canned-class external finalizer runs (test observability).
pub static EXTERNAL_FINALIZED: AtomicUsize = AtomicUsize::new(0);

// UNSAFE-LEDGER: FLN-UL-0051
#[allow(unsafe_code)]
unsafe extern "C" fn counting_finalize(_data: *mut c_void) {
    EXTERNAL_FINALIZED.fetch_add(1, Ordering::SeqCst);
}

// UNSAFE-LEDGER: FLN-UL-0052
#[allow(unsafe_code)]
unsafe extern "C" fn counting_foreach(_data: *mut c_void, _fn: *mut LeanObject) {}

/// An owned CompatHeap reference (or boxed scalar). See the module invariant.
pub struct Obj(*mut LeanObject);

/// Bounded stdout callback failures. Invalid inputs are rejected before the
/// write. A malformed result follows a completed write attempt: its byte count
/// is exactly what fwrite reported, not an OS-flush or rollback promise.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StdioPutStrError {
    InvalidCallback,
    InvalidString,
    InvalidWorld,
    Capture(stdout_capture::StdoutCaptureError),
    MalformedResult { bytes_written: usize },
}

/// Typed refusal returned by [`Obj::try_apply_native`] (FL-INV-07).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeApplyError {
    /// Application requires at least one argument.
    EmptyArgs,
    /// Callee is not a closure object.
    NotCallable,
    /// Callee is a non-callable layout shell (`m_fun == dangling`).
    UnboundShellClosure,
    /// Callee is one of the four unreviewed `IO.FS.Stream` methods still
    /// quarantined from general VM application.
    QuarantinedStdioClosure,
    /// A re-entrant native->VM closure callback latched a typed fault.
    CallbackFault(crate::vm_trampoline::VmTrampolineFault),
}

/// Binary `Nat` operations bound directly to Marrow's exported `lean_nat_*` ABI.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AbiNatBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Land,
    Lor,
    Xor,
    Gcd,
    ShiftLeft,
    ShiftRight,
    Pow,
}

/// `Nat` order/equality comparisons bound to Marrow's exported `lean_nat_big_*` ABI.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AbiNatCmp {
    Eq,
    Le,
    Lt,
}

/// Binary signed `Int` operations bound directly to Marrow's exported `lean_int_big_*` ABI.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AbiIntBinOp {
    Add,
    Sub,
    Mul,
    TDiv,
    TMod,
    EDiv,
    EMod,
}

/// Signed `Int` comparisons bound to Marrow's exported `lean_int_big_*` ABI.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AbiIntCmp {
    Eq,
    Le,
    Lt,
}

// The single allowance for this module: every method body below manipulates
// raw membrane objects under the documented linear-ownership invariant.

/// The one law the raw layer's lower-bound `debug_assert` cannot state alone:
/// a scalar access at `byte_off` of `size` bytes must land inside the ctor's
/// scalar area, which spans `[other * 8, cs_sz - 8)` measured from `obj_cptr`.
/// A safe method may never permit an out-of-bounds read or write for any input
/// (review finding: the tag-only assert left the upper bound open entirely).
fn assert_scalar_bounds(h: &crate::rc::Header, byte_off: usize, size: usize) {
    assert!(
        h.tag <= TAG_MAX_CTOR_TAG,
        "scalar access on non-ctor tag {}",
        h.tag
    );
    let floor = usize::from(h.other) * 8;
    let extent = usize::from(h.cs_sz).saturating_sub(8);
    assert!(
        byte_off >= floor && byte_off + size <= extent,
        "scalar access at byte offset {byte_off} with size {size} escapes the \
         ctor scalar area [{floor}, {extent})"
    );
}

fn sarray_allocation_fits(element_size: u8, capacity: usize) -> bool {
    element_size != 0
        && capacity
            .checked_mul(usize::from(element_size))
            .and_then(|bytes| bytes.checked_add(size_of::<crate::layout::LeanSarrayObject>()))
            .is_some_and(|bytes| bytes <= isize::MAX as usize)
}

// UNSAFE-LEDGER: FLN-UL-0049
#[allow(unsafe_code)]
impl Obj {
    /// Box a small `Nat` as an odd tagged pointer (`(n << 1) | 1`).
    #[inline]
    pub fn mk_nat(n: usize) -> Obj {
        assert!(n <= tagged::MAX_SMALL_NAT);
        Obj(tagged::boxi(n))
    }

    /// Construct a Lean `Int`, using the pin's sign-extended small scalar
    /// representation when possible and a normalized mpz otherwise.
    pub fn mk_int(value: i64) -> Obj {
        let small_min = if cfg!(target_pointer_width = "64") {
            i64::from(i32::MIN)
        } else {
            i64::from(i32::MIN / 2)
        };
        let small_max = if cfg!(target_pointer_width = "64") {
            i64::from(i32::MAX)
        } else {
            i64::from(i32::MAX / 2)
        };
        if (small_min..=small_max).contains(&value) {
            let payload = value as i32 as u32 as usize;
            return Obj(core::ptr::without_provenance_mut(
                payload.wrapping_shl(1) | 1,
            ));
        }
        Obj::mk_mpz(&[value.unsigned_abs()], value.is_negative())
    }

    /// Constructor object; consumes the children, copies the scalar bytes.
    pub fn mk_ctor(tag: u8, children: Vec<Obj>, scalar_bytes: &[u8]) -> Obj {
        assert!(tag <= TAG_MAX_CTOR_TAG);
        // SAFETY: fresh allocation; every slot is initialized with an owned
        // reference surrendered by its `Obj`; scalar bytes stay within the
        // declared scalar area.
        unsafe {
            let o = object::alloc_ctor(tag, children.len(), scalar_bytes.len());
            for (i, c) in children.into_iter().enumerate() {
                object::ctor_set(o, i, c.into_raw());
            }
            core::ptr::copy_nonoverlapping(
                scalar_bytes.as_ptr(),
                object::ctor_scalar_cptr(o),
                scalar_bytes.len(),
            );
            Obj(o)
        }
    }

    /// Constructor object from a stack-buffered slice of owned children,
    /// avoiding a temporary `Vec<Obj>` allocation on hot VM paths. Every slot
    /// in `children` must be `Some(_)` and is taken before return.
    pub fn mk_ctor_inline(tag: u8, children: &mut [Option<Obj>], scalar_bytes: &[u8]) -> Obj {
        assert!(tag <= TAG_MAX_CTOR_TAG);
        assert!(
            children.iter().all(Option::is_some),
            "mk_ctor_inline requires every child slot to be populated"
        );
        // SAFETY: fresh allocation; every slot is validated populated before
        // allocation and initialized with an owned reference; scalar bytes
        // stay within the declared scalar area.
        unsafe {
            let o = object::alloc_ctor(tag, children.len(), scalar_bytes.len());
            for (i, slot) in children.iter_mut().enumerate() {
                let c = slot.take().expect("validated populated slot");
                object::ctor_set(o, i, c.into_raw());
            }
            if !scalar_bytes.is_empty() {
                core::ptr::copy_nonoverlapping(
                    scalar_bytes.as_ptr(),
                    object::ctor_scalar_cptr(o),
                    scalar_bytes.len(),
                );
            }
            Obj(o)
        }
    }

    /// Perceus FBIP `reset`: consume an owned handle and, when it is an
    /// exclusively owned (`rc == 1`) single-threaded constructor with exact
    /// `(expected_objs, expected_scalar_bytes)` layout, release its old
    /// children, reset its object slots to boxed scalar `0` (and clear any
    /// scalar payload), and return the live reusable shell.
    ///
    /// Shared (`rc > 1`), persistent (`rc == 0`), MT (`rc < 0`), scalar, or
    /// mismatched-layout values are dropped cleanly and return `None`. Because
    /// the returned `Obj` holds boxed scalar `0` children, dropping it without
    /// a subsequent reuse releases the block cleanly with zero leaks or double
    /// decrements.
    pub fn try_reset_ctor(self, expected_objs: u8, expected_scalar_bytes: u16) -> Option<Obj> {
        if self.is_scalar()
            || (expected_objs == 0 && expected_scalar_bytes == 0)
            || usize::from(expected_objs) > MAX_CTOR_NUM_OBJS
            || usize::from(expected_scalar_bytes) > MAX_CTOR_SCALARS_SIZE
        {
            return None;
        }
        let h = self.header();
        if h.rc != 1 || h.tag > TAG_MAX_CTOR_TAG || h.other != expected_objs {
            return None;
        }
        let req = size_of::<LeanCtorObject>()
            .checked_add(size_of::<*mut LeanObject>().checked_mul(usize::from(expected_objs))?)?
            .checked_add(usize::from(expected_scalar_bytes))?;
        let expected_aligned = membrane::align_obj_size(req);
        if usize::from(h.cs_sz) != expected_aligned || self.byte_size() != expected_aligned {
            return None;
        }
        // SAFETY: `self` is exclusively owned (`rc == 1`) with verified ctor
        // tag, slot count, and exact aligned allocation size. Replacing each
        // slot with boxed scalar `0` before decrementing its prior occupant
        // keeps the object structurally valid at every intermediate point.
        unsafe {
            for i in 0..usize::from(expected_objs) {
                let old = object::ctor_get(self.0, i);
                object::ctor_set(self.0, i, tagged::boxi(0));
                if !tagged::is_scalar(old) {
                    rc::dec_ref(old);
                }
            }
            if expected_scalar_bytes > 0 {
                core::ptr::write_bytes(
                    object::ctor_scalar_cptr(self.0),
                    0,
                    usize::from(expected_scalar_bytes),
                );
            }
        }
        Some(self)
    }

    /// Perceus FBIP `reuse`: populate `shell` in place when it is an exclusive
    /// single-threaded constructor matching `(children.len(), scalar_bytes.len())`,
    /// otherwise allocate freshly via [`Self::mk_ctor_inline`]. Returns the
    /// resulting constructor together with `true` iff in-place reuse fired.
    ///
    /// The in-place arm charges the same small-allocation heartbeat tick as
    /// fresh allocation to preserve G0-6 fuel parity and zeroes any trailing
    /// alignment padding word to preserve the sharing-maximizer law.
    pub fn reuse_or_mk_ctor_inline(
        shell: Option<Obj>,
        tag: u8,
        children: &mut [Option<Obj>],
        scalar_bytes: &[u8],
    ) -> (Obj, bool) {
        assert!(tag <= TAG_MAX_CTOR_TAG);
        assert!(
            children.iter().all(Option::is_some),
            "reuse_or_mk_ctor_inline requires every child slot to be populated"
        );
        if let Some(cell) = shell
            && !cell.is_scalar()
            && (!children.is_empty() || !scalar_bytes.is_empty())
            && children.len() <= MAX_CTOR_NUM_OBJS
            && scalar_bytes.len() <= MAX_CTOR_SCALARS_SIZE
        {
            let h = cell.header();
            let req = size_of::<LeanCtorObject>()
                + size_of::<*mut LeanObject>() * children.len()
                + scalar_bytes.len();
            let expected_aligned = membrane::align_obj_size(req);
            if h.rc == 1
                && h.tag <= TAG_MAX_CTOR_TAG
                && usize::from(h.other) == children.len()
                && usize::from(h.cs_sz) == expected_aligned
                && cell.byte_size() == expected_aligned
            {
                // SAFETY: `cell` is an exclusively owned (`rc == 1`) ctor with
                // identical slot count and aligned byte extent. Each slot's
                // new owned child is installed before releasing any prior
                // non-scalar occupant; padding word zeroing precedes copying
                // the salient scalar bytes (never overlapping object slots).
                unsafe {
                    object::ctor_set_tag(cell.0, tag);
                    for (i, slot) in children.iter_mut().enumerate() {
                        let old = object::ctor_get(cell.0, i);
                        let next = slot.take().expect("validated populated slot");
                        object::ctor_set(cell.0, i, next.into_raw());
                        if !tagged::is_scalar(old) {
                            rc::dec_ref(old);
                        }
                    }
                    if expected_aligned > req {
                        cell.0
                            .cast::<u8>()
                            .add(expected_aligned - size_of::<usize>())
                            .cast::<usize>()
                            .write(0);
                    }
                    if !scalar_bytes.is_empty() {
                        core::ptr::copy_nonoverlapping(
                            scalar_bytes.as_ptr(),
                            object::ctor_scalar_cptr(cell.0),
                            scalar_bytes.len(),
                        );
                    }
                    membrane::charge_small_allocation();
                }
                return (cell, true);
            }
        }
        (Obj::mk_ctor_inline(tag, children, scalar_bytes), false)
    }

    /// String object (`m_size = bytes + 1` incl. NUL; `m_length` = chars).
    pub fn mk_string(s: &str) -> Obj {
        // SAFETY: fresh, fully initialized by mk_string_unchecked.
        unsafe { Obj(object::mk_string_unchecked(s.as_bytes(), s.chars().count())) }
    }

    /// Array of objects; consumes the elements; capacity == size.
    pub fn mk_array(items: Vec<Obj>) -> Obj {
        // SAFETY: fresh allocation; slots 0..len initialized with owned refs.
        unsafe {
            let o = object::alloc_array(items.len(), items.len());
            for (i, it) in items.into_iter().enumerate() {
                object::array_set_core(o, i, it.into_raw());
            }
            Obj(o)
        }
    }

    /// Append an owned element, reusing an exclusive array's spare capacity.
    ///
    /// Shared arrays use the membrane's copy-on-write path, so retained aliases
    /// keep their original contents. Invalid categories or inconsistent headers
    /// return both owned inputs without transferring either reference.
    pub fn try_array_push(self, value: Obj) -> Result<Obj, (Obj, Obj)> {
        if self.try_array_view().is_none() {
            return Err((self, value));
        }
        // The existing export consumes both references and returns one owned
        // array. Transferring them without a retain preserves exclusivity; the
        // export alone decides whether to grow, copy, or reuse its allocation.
        Ok(Obj(export::export_lean_array_push(
            self.into_raw(),
            value.into_raw(),
        )))
    }

    /// Scalar array over raw bytes (`elem_size` recorded in `m_other`).
    pub fn mk_sarray(elem_size: u8, data: &[u8]) -> Obj {
        assert!(elem_size > 0 && data.len().is_multiple_of(usize::from(elem_size)));
        let n = data.len() / usize::from(elem_size);
        // SAFETY: fresh allocation; all n*elem_size salient bytes written.
        unsafe {
            let o = object::alloc_sarray(elem_size, n, n);
            let (_, _, _, dst) = object::sarray_fields(o);
            core::ptr::copy_nonoverlapping(data.as_ptr(), dst, data.len());
            Obj(o)
        }
    }

    /// Append a byte, preserving an exclusive byte array's spare capacity.
    ///
    /// The borrowed header check performs no payload copy. Wrong categories,
    /// element widths, or inconsistent headers return the original owned
    /// handle. Shared arrays follow the existing export's copy-on-write path.
    pub fn try_byte_array_push(self, value: u8) -> Result<Obj, Obj> {
        if !matches!(self.try_borrow_sarray_view(), Some((1, _, _, _))) {
            return Err(self);
        }
        Ok(Obj(export::export_lean_byte_array_push(
            self.into_raw(),
            value,
        )))
    }

    /// Replace one scalar-array element, reusing exclusive storage.
    ///
    /// The supplied bytes must match the array's element width exactly. Shared,
    /// persistent and MT arrays copy their initialized payload and retain spare
    /// capacity. Invalid layouts, indices or widths return the original handle
    /// before any mutation or reference transfer.
    pub fn try_sarray_set(self, index: usize, value: &[u8]) -> Result<Obj, Obj> {
        let Some((width, size, capacity, _)) = self.try_borrow_sarray_view() else {
            return Err(self);
        };
        if index >= size
            || value.len() != usize::from(width)
            || !sarray_allocation_fits(width, capacity)
        {
            return Err(self);
        }
        let array = if self.header().rc == 1 {
            self
        } else {
            // SAFETY: the checked header has size <= capacity and allocation
            // arithmetic fits isize. Copy only initialized bytes into distinct
            // fresh storage; self releases its own reference afterwards.
            unsafe {
                let copy = object::alloc_sarray(width, size, capacity);
                let (_, _, _, source) = object::sarray_fields(self.0);
                let (_, _, _, destination) = object::sarray_fields(copy);
                core::ptr::copy_nonoverlapping(source, destination, size * usize::from(width));
                Obj(copy)
            }
        };
        // SAFETY: index < size and value is exactly one element wide. The
        // destination is exclusively owned. A slice borrowing an alias of the
        // input keeps it shared, so that case took the distinct-copy branch.
        unsafe {
            let (_, _, _, destination) = object::sarray_fields(array.0);
            core::ptr::copy_nonoverlapping(
                value.as_ptr(),
                destination.add(index * usize::from(width)),
                value.len(),
            );
        }
        Ok(array)
    }

    /// Copy a bounded source slice into an owned byte-array destination.
    ///
    /// Source offsets beyond the end leave the destination unchanged; lengths
    /// clamp to the source remainder and destination offsets clamp to its end.
    /// The native export preserves exclusive capacity and copies shared inputs,
    /// including when source and destination are aliases of the same array.
    pub fn try_byte_array_copy_slice(
        self,
        source: &Obj,
        source_offset: usize,
        destination_offset: usize,
        length: usize,
        exact: bool,
    ) -> Result<Obj, Obj> {
        let Some((1, source_size, source_capacity, _)) = source.try_borrow_sarray_view() else {
            return Err(self);
        };
        let Some((1, size, capacity, _)) = self.try_borrow_sarray_view() else {
            return Err(self);
        };
        if !sarray_allocation_fits(1, source_capacity) || !sarray_allocation_fits(1, capacity) {
            return Err(self);
        }
        if source_offset > source_size {
            return Ok(self);
        }
        let length = length.min(source_size - source_offset);
        let destination_offset = destination_offset.min(size);
        let Some(end) = destination_offset.checked_add(length) else {
            return Err(self);
        };
        let new_size = size.max(end);
        let new_capacity = if new_size <= capacity {
            capacity
        } else if exact {
            new_size
        } else {
            let Some(doubled) = new_size.checked_mul(2) else {
                return Err(self);
            };
            doubled
        };
        if !sarray_allocation_fits(1, new_capacity) {
            return Err(self);
        }
        // The validated sizes and clamped offsets fit the small-Nat payload.
        // Source stays borrowed until the export returns; an aliased destination
        // therefore has at least two references and must copy before writing.
        Ok(Obj(export::export_lean_byte_array_copy_slice(
            source.0,
            tagged::boxi(source_offset),
            self.into_raw(),
            tagged::boxi(destination_offset),
            tagged::boxi(length),
            exact,
        )))
    }

    /// Append a Float, preserving exclusive capacity and shared snapshots.
    ///
    /// The checked eight-byte element width authenticates the native FloatArray
    /// representation before the existing COW export consumes this handle.
    /// Invalid categories and headers return the original owned handle.
    pub fn try_float_array_push(self, value: f64) -> Result<Obj, Obj> {
        if !matches!(self.try_borrow_sarray_view(), Some((8, _, _, _))) {
            return Err(self);
        }
        Ok(Obj(export::export_lean_float_array_push(
            self.into_raw(),
            value,
        )))
    }

    /// Closure shell (function pointer dangling; layout/RC suites only). A
    /// shell must never reach [`Obj::apply`] — callable closures are built via
    /// [`Obj::mk_vm_closure`], [`crate::plugin::NativePlugin::bind_boxed_closure`],
    /// or the `mk_closure_fn*` family.
    pub fn mk_closure(arity: u16, fixed: Vec<Obj>) -> Obj {
        // SAFETY: fresh allocation; fixed slots initialized with owned refs;
        // the dangling fun pointer is inert layout data — the apply machinery
        // (export.rs `apply_core`, 83r slice 4) refuses dangling shells.
        unsafe {
            let o = object::alloc_closure(
                core::ptr::dangling_mut::<c_void>(),
                arity,
                u16::try_from(fixed.len()).expect("num_fixed"),
            );
            for (i, f) in fixed.into_iter().enumerate() {
                object::closure_set(o, i, f.into_raw());
            }
            Obj(o)
        }
    }

    /// Callable Golem VM closure backed by a real `extern "C"` trampoline
    /// matching `arity` (bead `franken_lean-z8j.1.24`). `fixed[0]` holds the
    /// tagged VM function-table word; native C code calling `lean_apply_*`
    /// re-enters the active thread-local VM handler seamlessly.
    pub fn mk_vm_closure(arity: u16, fixed: Vec<Obj>) -> Obj {
        assert!(arity >= 1, "VM closure arity must be at least 1");
        assert!(
            !fixed.is_empty() && fixed[0].is_scalar(),
            "VM closure fixed[0] must carry the scalar function target word"
        );
        assert!(
            fixed.len() < usize::from(arity),
            "VM closure must leave at least one open argument slot"
        );
        let trampoline = crate::vm_trampoline::trampoline_for_arity(arity);
        // SAFETY: fresh closure allocation; `trampoline` is a real static
        // `extern "C"` function matching Lean's boxed calling convention for
        // `arity`; every fixed slot is initialized with an owned reference.
        unsafe {
            let o = object::alloc_closure(
                trampoline,
                arity,
                u16::try_from(fixed.len()).expect("num_fixed"),
            );
            for (i, f) in fixed.into_iter().enumerate() {
                object::closure_set(o, i, f.into_raw());
            }
            Obj(o)
        }
    }

    /// Wrap an owned raw `lean_object*` pointer transferred across the crate-internal
    /// ABI boundary into a linear RAII [`Obj`].
    ///
    /// # Safety
    /// `raw` must be either a valid tagged scalar or a live membrane object
    /// carrying one owned RC reference transferred to this handle.
    pub(crate) unsafe fn from_raw(raw: *mut LeanObject) -> Obj {
        Obj(raw)
    }

    /// Callable unary closure. The arity is derived from the function TYPE, so
    /// the closure/target contract cannot lie — the soundness condition the
    /// boxed convention needs is carried by the signature itself.
    #[allow(dead_code)]
    pub(crate) fn mk_closure_fn1(fun: BoxedFn1, fixed: Vec<Obj>) -> Obj {
        Self::mk_closure_native(fun as *mut c_void, 1, fixed)
    }

    /// Callable binary closure (arity from the type, as [`Obj::mk_closure_fn1`]).
    #[allow(dead_code)]
    pub(crate) fn mk_closure_fn2(fun: BoxedFn2, fixed: Vec<Obj>) -> Obj {
        Self::mk_closure_native(fun as *mut c_void, 2, fixed)
    }

    /// Callable ternary closure (arity from the type, as [`Obj::mk_closure_fn1`]).
    #[allow(dead_code)]
    pub(crate) fn mk_closure_fn3(fun: BoxedFn3, fixed: Vec<Obj>) -> Obj {
        Self::mk_closure_native(fun as *mut c_void, 3, fixed)
    }

    fn mk_closure_native(fun: *mut c_void, arity: u16, fixed: Vec<Obj>) -> Obj {
        assert!(
            usize::from(arity) > fixed.len(),
            "fixed args must leave at least one open slot"
        );
        // SAFETY: fresh allocation; fixed slots initialized with owned refs;
        // `fun` is a real extern "C" function pointer whose boxed-convention
        // arity equals `arity` BY TYPE at every public call site (the
        // `mk_closure_fn{1,2,3}` wrappers), which is exactly the precondition
        // `apply_core`'s saturated call relies on.
        // UNSAFE-LEDGER: FLN-UL-0181
        #[allow(unsafe_code)]
        unsafe {
            let o =
                object::alloc_closure(fun, arity, u16::try_from(fixed.len()).expect("num_fixed"));
            for (i, f) in fixed.into_iter().enumerate() {
                object::closure_set(o, i, f.into_raw());
            }
            Obj(o)
        }
    }

    /// Apply this value to `args` under the pin's boxed convention
    /// (`apply.cpp` semantics via export.rs `apply_core`): saturation calls
    /// the target, under-application curries a new closure, over-application
    /// re-enters with the remainder, and a scalar callee absorbs its
    /// arguments (the erased-proof arm). Consumes `self` and every argument;
    /// panics on an empty argument list (an application of nothing is a
    /// caller bug, not a runtime state).
    pub(crate) fn apply(self, args: Vec<Obj>) -> Obj {
        assert!(!args.is_empty(), "apply needs at least one argument");
        let mut f = self.into_raw();
        let mut raw: Vec<*mut LeanObject> = args.into_iter().map(Obj::into_raw).collect();
        let mut i = 0usize;
        while i < raw.len() {
            let left = raw.len() - i;
            // The exported arms are safe fns over owned raw pointers; chunking
            // through arity 4 reproduces over-application re-entry exactly
            // (apply_core's own third arm does the same).
            f = match left {
                1 => export::export_lean_apply_1(f, raw[i]),
                2 => export::export_lean_apply_2(f, raw[i], raw[i + 1]),
                3 => export::export_lean_apply_3(f, raw[i], raw[i + 1], raw[i + 2]),
                _ => export::export_lean_apply_4(f, raw[i], raw[i + 1], raw[i + 2], raw[i + 3]),
            };
            i += left.min(4);
        }
        raw.clear();
        Obj(f)
    }

    /// True when `self` is a Golem VM closure backed by one of Marrow's real
    /// `extern "C"` VM trampolines (never a dangling layout shell).
    pub fn is_vm_trampoline_closure(&self) -> bool {
        if self.is_scalar() || self.obj_tag() != usize::from(crate::contract::TAG_CLOSURE) {
            return false;
        }
        // SAFETY: live closure object per tag check above; `fun` is inspected
        // only by pointer equality and never dereferenced.
        let (fun, _, _, _) = unsafe { object::closure_fields(self.0) };
        crate::vm_trampoline::is_vm_trampoline(fun)
    }

    /// True when `self` is a callable native closure (excluding layout shells,
    /// VM trampolines, and `IO.FS.Stream` method closures whose stream/capture
    /// contracts are enforced on dedicated stdio paths).
    pub fn is_callable_native_closure(&self) -> bool {
        if self.is_scalar() || self.obj_tag() != usize::from(crate::contract::TAG_CLOSURE) {
            return false;
        }
        // SAFETY: live closure object per tag check above; `fun` is inspected
        // only by pointer equality and never dereferenced.
        let (fun, _, _, _) = unsafe { object::closure_fields(self.0) };
        fun != core::ptr::dangling_mut::<c_void>()
            && !crate::vm_trampoline::is_vm_trampoline(fun)
            && !crate::stdio::is_stdio_stream_closure(fun)
    }

    /// Apply any callable closure (native plugin closure, `mk_closure_fn*`, or
    /// VM-trampoline closure) to `args` through Lean's exported `lean_apply_*`
    /// ABI. Refuses empty args, non-closures, dangling shells, and `IO.FS.Stream`
    /// method closures without invoking any function pointer, and surfaces any
    /// [`crate::vm_trampoline::VmTrampolineFault`] latched during nested
    /// native->VM callbacks inside this invocation's isolated fault scope.
    pub fn try_apply_native(self, args: Vec<Obj>) -> Result<Obj, NativeApplyError> {
        if args.is_empty() {
            return Err(NativeApplyError::EmptyArgs);
        }
        if self.is_scalar() || self.obj_tag() != usize::from(crate::contract::TAG_CLOSURE) {
            return Err(NativeApplyError::NotCallable);
        }
        // SAFETY: live closure object per tag check above.
        let (fun, _, _, _) = unsafe { object::closure_fields(self.0) };
        if fun == core::ptr::dangling_mut::<c_void>() {
            return Err(NativeApplyError::UnboundShellClosure);
        }
        if crate::stdio::is_stdio_stream_closure(fun) {
            return Err(NativeApplyError::QuarantinedStdioClosure);
        }
        let fault_scope = crate::vm_trampoline::ScopedFaultIsolation::enter();
        let result = self.apply(args);
        if let Some(fault) = fault_scope.finish() {
            drop(result);
            return Err(NativeApplyError::CallbackFault(fault));
        }
        Ok(result)
    }

    /// The structural mpz constructor preserves heap representation even for
    /// zero. Nat primitives assume that every heap operand exceeds the tagged
    /// range, including in their mixed equality and addition fast paths.
    /// Borrow large operands unchanged and pass small magnitudes by value.
    fn nat_operand(&self) -> *mut LeanObject {
        if self.is_scalar() {
            return self.0;
        }
        let (_, size, limbs) = self
            .try_mpz_view()
            .expect("ABI Nat operation requires a scalar or valid mpz");
        assert!(size >= 0, "ABI Nat operation requires non-negative mpz");
        match limbs {
            [] => tagged::boxi(0),
            &[value] if value <= tagged::MAX_SMALL_NAT as u64 => tagged::boxi(value as usize),
            _ => self.0,
        }
    }

    fn assert_int_operand(&self) {
        if self.is_scalar() {
            return;
        }
        assert!(
            self.obj_tag() == usize::from(crate::contract::TAG_MPZ),
            "ABI Int operation requires scalar or mpz object, got tag {}",
            self.obj_tag()
        );
    }

    /// Execute a binary `Nat` operation through Marrow's single-source-of-truth
    /// exported `lean_nat_*` ABI (bead `franken_lean-z8j.1.24`). Both operands
    /// are borrowed; the result is a fresh normalized owned [`Obj`].
    pub fn abi_nat_binop(&self, op: AbiNatBinOp, other: &Obj) -> Obj {
        let (a, b) = (self.nat_operand(), other.nat_operand());
        let raw = match op {
            AbiNatBinOp::Add => export::nat_add_abi(a, b),
            AbiNatBinOp::Sub => export::nat_sub_abi(a, b),
            AbiNatBinOp::Mul => export::nat_mul_abi(a, b),
            AbiNatBinOp::Div => export::nat_div_abi(a, b),
            AbiNatBinOp::Mod => export::nat_mod_abi(a, b),
            AbiNatBinOp::Land => export::nat_land_abi(a, b),
            AbiNatBinOp::Lor => export::nat_lor_abi(a, b),
            AbiNatBinOp::Xor => export::nat_xor_abi(a, b),
            AbiNatBinOp::Gcd => export::export_lean_nat_gcd(a, b),
            AbiNatBinOp::ShiftLeft => export::export_lean_nat_shiftl(a, b),
            AbiNatBinOp::ShiftRight => export::nat_shiftr_abi(a, b),
            AbiNatBinOp::Pow => export::export_lean_nat_pow(a, b),
        };
        Obj(raw)
    }

    /// Compare two `Nat` objects through Marrow's exported `lean_nat_big_*` ABI.
    pub fn abi_nat_cmp(&self, op: AbiNatCmp, other: &Obj) -> bool {
        let (a, b) = (self.nat_operand(), other.nat_operand());
        match op {
            AbiNatCmp::Eq => export::nat_eq_abi(a, b),
            AbiNatCmp::Le => export::nat_le_abi(a, b),
            AbiNatCmp::Lt => export::nat_lt_abi(a, b),
        }
    }

    /// Compute `Nat.log2` through Marrow's exported `lean_nat_log2` ABI.
    pub fn abi_nat_log2(&self) -> Obj {
        Obj(export::export_lean_nat_log2(self.nat_operand()))
    }

    /// Execute a binary signed `Int` operation through Marrow's exported
    /// `lean_int_big_*` ABI. Both operands are borrowed; returns owned [`Obj`].
    pub fn abi_int_binop(&self, op: AbiIntBinOp, other: &Obj) -> Obj {
        self.assert_int_operand();
        other.assert_int_operand();
        let raw = match op {
            AbiIntBinOp::Add => export::int_add_abi(self.0, other.0),
            AbiIntBinOp::Sub => export::int_sub_abi(self.0, other.0),
            AbiIntBinOp::Mul => export::int_mul_abi(self.0, other.0),
            AbiIntBinOp::TDiv => export::int_div_abi(self.0, other.0),
            AbiIntBinOp::TMod => export::int_mod_abi(self.0, other.0),
            AbiIntBinOp::EDiv => export::int_ediv_abi(self.0, other.0),
            AbiIntBinOp::EMod => export::int_emod_abi(self.0, other.0),
        };
        Obj(raw)
    }

    /// Negate a signed `Int` through Marrow's exported `lean_int_big_neg` ABI.
    pub fn abi_int_neg(&self) -> Obj {
        self.assert_int_operand();
        Obj(export::int_neg_abi(self.0))
    }

    /// Compare two signed `Int` objects through Marrow's exported `lean_int_big_*` ABI.
    pub fn abi_int_cmp(&self, op: AbiIntCmp, other: &Obj) -> bool {
        self.assert_int_operand();
        other.assert_int_operand();
        match op {
            AbiIntCmp::Eq => export::int_eq_abi(self.0, other.0),
            AbiIntCmp::Le => export::int_le_abi(self.0, other.0),
            AbiIntCmp::Lt => export::int_lt_abi(self.0, other.0),
        }
    }

    /// Non-negativity predicate through Marrow's exported `lean_int_big_nonneg` ABI.
    pub fn abi_int_nonneg(&self) -> bool {
        self.assert_int_operand();
        export::int_nonneg_abi(self.0)
    }

    /// Append `other` (borrowed) onto `self` (owned) through Marrow's exported
    /// `lean_string_append` ABI, reusing exclusive capacity in-place. Returns
    /// `None` without mutating if either operand is not a canonical `String`.
    pub fn try_string_append(self, other: &Obj) -> Option<Obj> {
        // Category, header and terminator, read in place: a growing string is
        // appended to many times, so nothing here may cost its length.
        self.try_borrow_string_view()?;
        other.try_borrow_string_view()?;
        Some(Obj(export::export_lean_string_append(
            self.into_raw(),
            other.0,
        )))
    }

    /// Compute Lean's MurmurHash64A string hash through Marrow's exported
    /// `lean_string_hash` ABI. Returns `None` if `self` is not a canonical `String`.
    pub fn try_string_hash(&self) -> Option<u64> {
        self.try_borrow_string_view()?;
        Some(export::export_lean_string_hash(self.0))
    }

    /// `IO.Ref` cell; consumes the value.
    pub fn mk_ref(value: Obj) -> Obj {
        // SAFETY: fresh allocation initialized with the owned value.
        unsafe { Obj(object::alloc_ref(value.into_raw())) }
    }

    /// Evaluated thunk; consumes the value.
    pub fn mk_thunk_value(value: Obj) -> Obj {
        // SAFETY: fresh allocation initialized with the owned value.
        unsafe { Obj(object::alloc_thunk_value(value.into_raw())) }
    }

    /// Unevaluated thunk carrying one owned closure.
    pub fn mk_thunk_closure(closure: Obj) -> Obj {
        assert!(closure.obj_tag() == usize::from(crate::contract::TAG_CLOSURE));
        // SAFETY: fresh allocation initialized with the consumed closure.
        unsafe { Obj(object::alloc_thunk_closure(closure.into_raw())) }
    }

    /// Finished task (`Task.pure`); consumes the value.
    pub fn mk_task_pure(value: Obj) -> Obj {
        // SAFETY: fresh allocation initialized with the owned value.
        unsafe { Obj(object::alloc_task_pure(value.into_raw())) }
    }

    /// `IO.Promise` cell owning one task; consumes the task.
    pub fn mk_promise(task: Obj) -> Obj {
        assert!(task.obj_tag() == usize::from(crate::contract::TAG_TASK));
        // SAFETY: fresh allocation; the promise takes the task's one token.
        unsafe { Obj(object::alloc_promise(task.into_raw())) }
    }

    /// Fallible promise result.
    ///
    /// Returns `None` when the handle is not a promise or `m_result` is
    /// null. Product paths that accept untrusted objects must use this.
    pub fn try_promise_result(&self) -> Option<Obj> {
        if self.is_scalar() || self.obj_tag() != usize::from(crate::contract::TAG_PROMISE) {
            return None;
        }
        // SAFETY: tag is TAG_PROMISE. A null result is a typed miss.
        unsafe {
            let result =
                (&raw const (*self.0.cast::<crate::layout::LeanPromiseObject>()).m_result).read();
            if result.is_null() {
                return None;
            }
            let result = result.cast::<crate::layout::LeanObject>();
            if !tagged::is_scalar(result) {
                rc::inc_ref_n(result, 1);
            }
            Some(Obj(result))
        }
    }

    /// Structural bignum from sign + little-endian limbs.
    pub fn mk_mpz(limbs: &[u64], negative: bool) -> Obj {
        // SAFETY: fresh allocation; limb buffer copied and owned.
        unsafe { Obj(object::alloc_mpz(limbs, negative)) }
    }

    /// External object of the canned counting class (finalizer increments
    /// [`EXTERNAL_FINALIZED`]). Real foreign classes arrive with the plugin
    /// door (bead franken_lean-sno).
    pub fn mk_external_counting() -> Obj {
        use std::sync::OnceLock;
        static CLASS: OnceLock<usize> = OnceLock::new();
        let class = *CLASS.get_or_init(|| {
            object::register_external_class(counting_finalize, counting_foreach) as usize
        });
        // SAFETY: the class registration is immortal; data is null and the
        // canned finalizer ignores it.
        unsafe {
            Obj(object::alloc_external(
                class as *mut _,
                core::ptr::null_mut(),
            ))
        }
    }

    // ---- observers -----------------------------------------------------

    #[inline]
    pub fn is_scalar(&self) -> bool {
        tagged::is_scalar(self.0)
    }

    #[inline]
    pub fn unbox(&self) -> usize {
        assert!(self.is_scalar());
        tagged::unbox(self.0)
    }

    /// Loaded header of a heap object.
    #[inline]
    pub fn header(&self) -> Header {
        assert!(!self.is_scalar());
        // SAFETY: invariant — live membrane object.
        unsafe { rc::read_header(self.0) }
    }

    /// `lean_obj_tag` (`lean.h:597-599`).
    #[inline]
    pub fn obj_tag(&self) -> usize {
        if self.is_scalar() {
            self.unbox()
        } else {
            usize::from(self.header().tag)
        }
    }

    pub fn byte_size(&self) -> usize {
        assert!(!self.is_scalar());
        // SAFETY: invariant — live membrane object.
        unsafe { rc::object_byte_size(self.0) }
    }

    /// Fallible ctor child.
    ///
    /// Returns `None` when the handle is not a ctor, `i` is past `m_other`,
    /// or slot `i` sits past the allocated object (`m_cs_sz`). Product
    /// paths that accept untrusted objects must use this; [`ctor_child`]
    /// still asserts the header count. Inflating `m_cs_sz` with `m_other`
    /// remains outside this check (same residual as [`try_array_view`]).
    pub fn try_ctor_child(&self, i: usize) -> Option<Obj> {
        if self.is_scalar() {
            return None;
        }
        let h = self.header();
        if h.tag > TAG_MAX_CTOR_TAG || i >= usize::from(h.other) {
            return None;
        }
        let slot_end = 8usize.checked_add(8usize.checked_mul(i.checked_add(1)?)?)?;
        if slot_end > self.byte_size() {
            return None;
        }
        Some(self.ctor_child(i))
    }

    /// Fallible ctor child verifying exact tag, object-slot count, and
    /// allocation bounds in a single header load before retaining the child.
    #[inline]
    pub fn ctor_checked_field(
        &self,
        expected_tag: u8,
        expected_fields: u16,
        field: u16,
    ) -> Option<Obj> {
        if self.is_scalar() || expected_tag > TAG_MAX_CTOR_TAG || field >= expected_fields {
            return None;
        }
        let h = self.header();
        if h.tag != expected_tag || u16::from(h.other) != expected_fields {
            return None;
        }
        let slot_end = 8usize.checked_add(8usize.checked_mul(usize::from(field) + 1)?)?;
        if slot_end > self.byte_size() {
            return None;
        }
        // SAFETY: `self` is a verified live ctor whose `m_other == expected_fields`
        // and whose allocation covers `slot_end`; the returned child is inc'd
        // before escaping.
        unsafe {
            let c = object::ctor_get(self.0, usize::from(field));
            if !tagged::is_scalar(c) {
                rc::inc_ref_n(c, 1);
            }
            Some(Obj(c))
        }
    }

    /// Whether this is an exclusively owned constructor of exactly this tag and slot count.
    #[inline]
    pub fn is_exclusive_ctor(&self, expected_tag: u8, expected_fields: u8) -> bool {
        if self.is_scalar() || expected_tag > TAG_MAX_CTOR_TAG {
            return false;
        }
        let h = self.header();
        h.rc == 1 && h.tag == expected_tag && h.other == expected_fields
    }

    /// The child at `field` of a constructor of exactly this tag and slot count, when it is a
    /// boxed scalar, which owns nothing.
    #[inline]
    pub fn ctor_word(&self, expected_tag: u8, expected_fields: u8, field: u8) -> Option<usize> {
        if self.is_scalar() || expected_tag > TAG_MAX_CTOR_TAG || field >= expected_fields {
            return None;
        }
        let h = self.header();
        if h.tag != expected_tag
            || h.other != expected_fields
            || 8 * (usize::from(field) + 2) > self.byte_size()
        {
            return None;
        }
        // SAFETY: a live ctor whose allocation covers the slot; only its tagged bits are looked at.
        let c = unsafe { object::ctor_get(self.0, usize::from(field)) };
        tagged::is_scalar(c).then(|| tagged::unbox(c))
    }

    /// Move a child out of an exclusively owned constructor, leaving a boxed `0` in its slot.
    /// `None`, with nothing changed, when the constructor is shared or has no such child.
    #[inline]
    pub fn take_ctor_child(&mut self, i: usize) -> Option<Obj> {
        if self.is_scalar() {
            return None;
        }
        let h = self.header();
        if h.rc != 1 || h.tag > TAG_MAX_CTOR_TAG || i >= usize::from(h.other) {
            return None;
        }
        if 8usize.checked_add(8usize.checked_mul(i.checked_add(1)?)?)? > self.byte_size() {
            return None;
        }
        // SAFETY: a live exclusive ctor whose allocation covers slot i. The slot's reference
        // moves into the result, and the slot is a valid boxed scalar before anything can see it.
        unsafe {
            let child = Obj(object::ctor_get(self.0, i));
            object::ctor_set(self.0, i, tagged::boxi(0));
            Some(child)
        }
    }

    /// Borrow a ctor child as a fresh owned reference.
    pub fn ctor_child(&self, i: usize) -> Obj {
        let h = self.header();
        assert!(h.tag <= TAG_MAX_CTOR_TAG && i < usize::from(h.other));
        // SAFETY: bounds asserted; the borrowed child is inc'd before it
        // escapes, so the result owns its own reference.
        unsafe {
            let c = object::ctor_get(self.0, i);
            if !tagged::is_scalar(c) {
                rc::inc_ref_n(c, 1);
            }
            Obj(c)
        }
    }

    #[cfg(test)]
    pub(crate) fn plant_ctor_other(&self, other: u8) {
        assert!(!self.is_scalar() && self.header().tag <= TAG_MAX_CTOR_TAG);
        // SAFETY: tag is a ctor; test-only header vandalism.
        unsafe {
            (*self.0).m_other = other;
        }
    }

    #[cfg(test)]
    pub(crate) fn restore_ctor_other(&self, other: u8) {
        assert!(!self.is_scalar() && self.header().tag <= TAG_MAX_CTOR_TAG);
        // SAFETY: tag is a ctor; restores the planted header so Drop frees.
        unsafe {
            (*self.0).m_other = other;
        }
    }

    /// `lean_ctor_set_tag` (compiler reuse discipline): retag in place.
    pub fn ctor_retag(&self, new_tag: u8) {
        assert!(self.header().tag <= TAG_MAX_CTOR_TAG);
        // SAFETY: invariant + ctor assertion; tag range asserted in the raw
        // layer.
        unsafe { object::ctor_set_tag(self.0, new_tag) };
    }

    /// Write a scalar into the ctor scalar area at `byte_off`, measured from
    /// `obj_cptr` (so the area spans `[other * 8, cs_sz - 8)` — the same
    /// convention the raw layer asserts from below).
    pub fn ctor_scalar_set_u64(&self, byte_off: usize, v: u64) {
        let h = self.header();
        assert_scalar_bounds(&h, byte_off, size_of::<u64>());
        // SAFETY: bounds asserted above; the write lands inside the object's
        // own scalar area.
        unsafe { object::ctor_set_scalar::<u64>(self.0, byte_off, v) };
    }

    /// Read a scalar from the ctor scalar area at `byte_off`, measured from
    /// `obj_cptr` (same convention as [`Self::ctor_scalar_set_u64`]).
    pub fn ctor_scalar_u64(&self, byte_off: usize) -> u64 {
        let h = self.header();
        assert_scalar_bounds(&h, byte_off, size_of::<u64>());
        // SAFETY: bounds asserted above; the read lands inside the object's
        // own scalar area.
        unsafe { object::ctor_get_scalar::<u64>(self.0, byte_off) }
    }

    /// Copy a 32-bit constructor scalar, refusing non-constructors and offsets
    /// outside their scalar storage. The width matters for boxed `Float32`:
    /// its four payload bytes must not depend on the allocation's padding.
    pub fn try_ctor_scalar_u32(&self, byte_off: usize) -> Option<u32> {
        if !self.has_scalar_storage(byte_off, size_of::<u32>()) {
            return None;
        }
        // SAFETY: has_scalar_storage checked the tag, object-field boundary,
        // and complete scalar extent before the existing membrane read.
        Some(unsafe { object::ctor_get_scalar::<u32>(self.0, byte_off) })
    }

    /// Copy a 64-bit constructor scalar with the same fallible bounds contract
    /// as [`Self::try_ctor_scalar_u32`]. No pointer or borrowed storage escapes.
    pub fn try_ctor_scalar_u64(&self, byte_off: usize) -> Option<u64> {
        if !self.has_scalar_storage(byte_off, size_of::<u64>()) {
            return None;
        }
        // SAFETY: the complete scalar read is inside a live constructor's
        // scalar storage; the returned integer is a plain value copy.
        Some(unsafe { object::ctor_get_scalar::<u64>(self.0, byte_off) })
    }

    fn has_scalar_storage(&self, byte_off: usize, width: usize) -> bool {
        if self.is_scalar() {
            return false;
        }
        let header = self.header();
        let floor = usize::from(header.other) * size_of::<*mut LeanObject>();
        // The constructor allocator initializes its final padded word, so the
        // aligned header extent contains initialized bytes after mk_ctor's
        // explicit payload too. Foreign-memory validation is a separate door.
        let extent = usize::from(header.cs_sz).saturating_sub(size_of::<LeanObject>());
        header.tag <= TAG_MAX_CTOR_TAG
            && byte_off >= floor
            && byte_off.checked_add(width).is_some_and(|end| end <= extent)
    }

    /// Borrow a string view `(size, capacity, length, bytes-with-NUL)`.
    ///
    /// Returns `None` when the handle is not a string or the header is
    /// inconsistent (`m_size == 0`, `m_size` past `m_capacity`, missing
    /// NUL). The returned bytes alias the immutable ABI buffer and remain
    /// valid only while this handle is borrowed. There is no allocation,
    /// copy, UTF-8 scan, or ownership transfer: callers can check their byte
    /// allowance before validating the text or creating an owned copy.
    /// `length` is the recorded character count, not a verified count.
    ///
    /// Inflating both `m_size` and `m_capacity` past the minted allocation
    /// remains outside this check (same residual as [`Self::try_mpz_view`]):
    /// the test plants `m_size` only, so Drop still frees with the real
    /// `m_capacity`.
    ///
    /// The byte slice cannot outlive its owning handle:
    ///
    /// ```compile_fail
    /// use fln_unsafe_abi::handle::Obj;
    /// let bytes = {
    ///     let value = Obj::mk_string("borrowed");
    ///     value.try_borrow_string_view().unwrap().3
    /// };
    /// assert_eq!(bytes, b"borrowed\0");
    /// ```
    pub fn try_borrow_string_view(&self) -> Option<(usize, usize, usize, &[u8])> {
        if self.is_scalar() || self.obj_tag() != usize::from(crate::contract::TAG_STRING) {
            return None;
        }
        // SAFETY: tag is TAG_STRING, so the object is a LeanStringObject.
        // `m_size <= m_capacity` is the inline-buffer law: the minted
        // data area is `m_capacity` bytes. Reading `m_size` after that
        // check cannot run past the header's own capacity claim. The live
        // owning &self keeps the immutable allocation alive for the slice's
        // complete lifetime; no raw pointer or unconstrained borrow escapes.
        unsafe {
            let s = self.0.cast::<crate::layout::LeanStringObject>();
            let size = (&raw const (*s).m_size).read();
            let cap = (&raw const (*s).m_capacity).read();
            let len = (&raw const (*s).m_length).read();
            if size == 0 || size > cap {
                return None;
            }
            let data = (&raw const (*s).m_data).cast::<u8>();
            let bytes = core::slice::from_raw_parts(data, size);
            if bytes[size - 1] != 0 {
                return None;
            }
            Some((size, cap, len, bytes))
        }
    }

    /// Copy a fallible string view `(size, capacity, length, bytes-with-NUL)`.
    ///
    /// Uses [`Self::try_borrow_string_view`]'s category, header, and terminator
    /// checks before allocating the copy. Resource-bounded callers should use
    /// that borrowed view to check their allowance before copying; this
    /// convenience observer retains its original owned-byte behavior.
    pub fn try_string_view(&self) -> Option<(usize, usize, usize, Vec<u8>)> {
        self.try_borrow_string_view()
            .map(|(size, cap, len, bytes)| (size, cap, len, bytes.to_vec()))
    }

    /// String salient facts `(size, capacity, length, bytes-with-NUL)`.
    pub fn string_view(&self) -> (usize, usize, usize, Vec<u8>) {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_STRING));
        self.try_string_view().expect("string header is consistent")
    }

    #[cfg(test)]
    pub(crate) fn plant_string_size(&self, size: usize) {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_STRING));
        // SAFETY: tag is TAG_STRING; test-only header vandalism.
        unsafe {
            let s = self.0.cast::<crate::layout::LeanStringObject>();
            (*s).m_size = size;
        }
    }

    #[cfg(test)]
    pub(crate) fn restore_string_size(&self, size: usize) {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_STRING));
        // SAFETY: tag is TAG_STRING; restores the planted header so Drop frees.
        unsafe {
            let s = self.0.cast::<crate::layout::LeanStringObject>();
            (*s).m_size = size;
        }
    }

    #[cfg(test)]
    pub(crate) fn plant_string_terminator(&self, byte: u8) {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_STRING));
        // SAFETY: tag is TAG_STRING; writes the last claimed data byte.
        unsafe {
            let s = self.0.cast::<crate::layout::LeanStringObject>();
            let size = (*s).m_size;
            assert!(size > 0);
            let data = (&raw mut (*s).m_data).cast::<u8>();
            data.add(size - 1).write(byte);
        }
    }

    /// Fallible array view `(size, capacity)`.
    ///
    /// Returns `None` when the handle is not an array or `m_size` is past
    /// `m_capacity`. Product paths that accept untrusted objects must use
    /// this; [`array_view`] still asserts. Empty arrays (`m_size == 0`)
    /// are well-formed. Inflating both fields past the minted allocation
    /// remains outside this check (same residual as [`try_string_view`]).
    #[inline]
    pub fn try_array_view(&self) -> Option<(usize, usize)> {
        if self.is_scalar() || self.obj_tag() != usize::from(crate::contract::TAG_ARRAY) {
            return None;
        }
        // SAFETY: tag is TAG_ARRAY, so the object is a LeanArrayObject.
        unsafe {
            let (size, cap) = object::array_fields(self.0);
            if size > cap {
                return None;
            }
            Some((size, cap))
        }
    }

    /// Array `(size, capacity)`.
    pub fn array_view(&self) -> (usize, usize) {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_ARRAY));
        self.try_array_view().expect("array header is consistent")
    }

    /// Consume an array and replace one element, copying only when shared.
    /// A bad carrier or index is refused before touching any slot.
    pub fn try_array_set(self, index: usize, value: Obj) -> Option<Obj> {
        let (size, capacity) = self.try_array_view()?;
        if index >= size {
            return None;
        }
        let array = self.exclusive_array(size, capacity)?;
        // SAFETY: the array is exclusively owned and index < size. Transfer
        // the old slot into an Obj before initializing it with the new owned
        // reference; dropping the old Obj releases exactly that slot's ref.
        unsafe {
            let old = Obj(object::array_get(array.0, index));
            object::array_set_core(array.0, index, value.into_raw());
            drop(old);
        }
        Some(array)
    }

    /// Replace one element of the array this handle holds, which is copied first when it is
    /// shared. The value comes back, with nothing changed, when there is no such element.
    #[inline]
    pub fn store_array_child(&mut self, index: usize, value: Obj) -> Result<(), Obj> {
        let Some((size, _)) = self.try_array_view().filter(|(size, _)| index < *size) else {
            return Err(value);
        };
        if self.header().rc != 1 {
            let (_, capacity) = self.array_view();
            let array = std::mem::replace(self, Obj::mk_nat(0));
            *self = array
                .exclusive_array(size, capacity)
                .expect("a copy of a live array is no larger than the array");
        }
        // SAFETY: the array is exclusively owned and index < size. The old slot becomes an Obj
        // before the new owned reference is written, so dropping it releases exactly that slot's
        // reference.
        let old = unsafe {
            let old = Obj(object::array_get(self.0, index));
            object::array_set_core(self.0, index, value.into_raw());
            old
        };
        drop(old);
        Ok(())
    }

    /// Append to the array this handle holds; see [`Self::try_array_push`].
    pub fn push_array_child(&mut self, value: Obj) -> Result<(), Obj> {
        let array = std::mem::replace(self, Obj::mk_nat(0));
        match array.try_array_push(value) {
            Ok(array) => {
                *self = array;
                Ok(())
            }
            Err((array, value)) => {
                *self = array;
                Err(value)
            }
        }
    }

    /// Consume an array and remove its last element, reusing exclusive storage.
    /// Empty arrays retain their identity and capacity.
    pub fn try_array_pop(self) -> Option<Obj> {
        let (size, capacity) = self.try_array_view()?;
        if size == 0 {
            return Some(self);
        }
        let array = self.exclusive_array(size, capacity)?;
        // SAFETY: the last slot is initialized and exclusively owned. Remove
        // it from the live range before releasing its reference, so the array
        // destructor can never release the removed child a second time.
        unsafe {
            let old = Obj(object::array_get(array.0, size - 1));
            (*array.0.cast::<crate::layout::LeanArrayObject>()).m_size = size - 1;
            drop(old);
        }
        Some(array)
    }

    /// Consume an array and exchange two in-bounds slots. Shared arrays copy;
    /// an equal-index exchange returns the original handle without allocation.
    pub fn try_array_swap(self, first: usize, second: usize) -> Option<Obj> {
        let (size, capacity) = self.try_array_view()?;
        if first >= size || second >= size {
            return None;
        }
        if first == second {
            return Some(self);
        }
        let array = self.exclusive_array(size, capacity)?;
        // SAFETY: distinct initialized slots of one exclusive array exchange
        // their owned references. Neither reference is cloned or released.
        unsafe {
            let left = object::array_get(array.0, first);
            let right = object::array_get(array.0, second);
            object::array_set_core(array.0, first, right);
            object::array_set_core(array.0, second, left);
        }
        Some(array)
    }

    /// Called only after the array header has been validated. MT and persistent
    /// references are never exclusive, even when this is their only Obj handle.
    /// Like `lean_copy_expand_array(a, false)`, a copy keeps spare capacity.
    fn exclusive_array(self, size: usize, capacity: usize) -> Option<Obj> {
        if self.header().rc == 1 {
            return Some(self);
        }
        let bytes = size_of::<crate::layout::LeanArrayObject>()
            .checked_add(size_of::<*mut LeanObject>().checked_mul(capacity)?)?;
        if bytes > isize::MAX as usize {
            return None;
        }
        let items: Vec<_> = (0..size).map(|index| self.array_child(index)).collect();
        // SAFETY: the validated header has size <= capacity, and allocation
        // arithmetic is checked above. Every initialized source slot supplies
        // one retained reference; spare slots stay outside the live range.
        unsafe {
            let array = object::alloc_array(size, capacity);
            for (index, item) in items.into_iter().enumerate() {
                object::array_set_core(array, index, item.into_raw());
            }
            Some(Obj(array))
        }
    }

    #[cfg(test)]
    pub(crate) fn plant_array_size(&self, size: usize) {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_ARRAY));
        // SAFETY: tag is TAG_ARRAY; test-only header vandalism.
        unsafe {
            let a = self.0.cast::<crate::layout::LeanArrayObject>();
            (*a).m_size = size;
        }
    }

    #[cfg(test)]
    pub(crate) fn restore_array_size(&self, size: usize) {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_ARRAY));
        // SAFETY: tag is TAG_ARRAY; restores the planted header so Drop frees.
        unsafe {
            let a = self.0.cast::<crate::layout::LeanArrayObject>();
            (*a).m_size = size;
        }
    }

    /// Borrow an sarray view `(elem_size, size, capacity, live-bytes)`.
    ///
    /// Returns `None` when the handle is not a scalar array, `m_other`
    /// (element size) is 0, `m_size` is past `m_capacity`, or
    /// `m_size * elem_size` overflows. Product paths that accept
    /// untrusted objects must use this. Empty sarrays (`m_size == 0`
    /// with a positive element size) are well-formed. Inflating both
    /// `m_size` and `m_capacity` past the minted allocation remains
    /// outside this check (same residual as [`try_array_view`]): the
    /// test plants `m_size` only, so Drop still frees with the real
    /// `m_capacity`. The immutable slice borrows this owning handle; there is
    /// no allocation or reference transfer, and no spare capacity is exposed.
    /// Callers can check a byte allowance before scanning or copying data.
    ///
    /// ```compile_fail
    /// use fln_unsafe_abi::handle::Obj;
    /// let bytes = {
    ///     let value = Obj::mk_sarray(1, b"borrowed");
    ///     value.try_borrow_sarray_view().unwrap().3
    /// };
    /// assert_eq!(bytes, b"borrowed");
    /// ```
    pub fn try_borrow_sarray_view(&self) -> Option<(u8, usize, usize, &[u8])> {
        if self.is_scalar() || self.obj_tag() != usize::from(crate::contract::TAG_SCALAR_ARRAY) {
            return None;
        }
        // SAFETY: tag is TAG_SCALAR_ARRAY, so the object is a
        // LeanSarrayObject. `m_size <= m_capacity` is the inline-buffer
        // law: the minted data area is `m_capacity * elem_size` bytes.
        // Reading `m_size * elem_size` after that check and the overflow
        // check cannot run past the header's own capacity claim. The owning
        // &self keeps that immutable allocation live for the returned borrow.
        unsafe {
            let (elem, size, cap, data) = object::sarray_fields(self.0);
            if elem == 0 || size > cap {
                return None;
            }
            let nbytes = size.checked_mul(usize::from(elem))?;
            let bytes = core::slice::from_raw_parts(data, nbytes);
            Some((elem, size, cap, bytes))
        }
    }

    /// Copy a fallible sarray view `(elem_size, size, capacity, live-bytes)`.
    ///
    /// Uses [`Self::try_borrow_sarray_view`]'s category and layout checks.
    /// Bounded consumers should use that borrowed view before allocating;
    /// this convenience observer retains its original owned-copy behavior.
    pub fn try_sarray_view(&self) -> Option<(u8, usize, usize, Vec<u8>)> {
        self.try_borrow_sarray_view()
            .map(|(elem, size, cap, bytes)| (elem, size, cap, bytes.to_vec()))
    }

    #[cfg(test)]
    pub(crate) fn plant_sarray_size(&self, size: usize) {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_SCALAR_ARRAY));
        // SAFETY: tag is TAG_SCALAR_ARRAY; test-only header vandalism.
        unsafe {
            let a = self.0.cast::<crate::layout::LeanSarrayObject>();
            (*a).m_size = size;
        }
    }

    #[cfg(test)]
    pub(crate) fn restore_sarray_size(&self, size: usize) {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_SCALAR_ARRAY));
        // SAFETY: tag is TAG_SCALAR_ARRAY; restores the planted header so Drop frees.
        unsafe {
            let a = self.0.cast::<crate::layout::LeanSarrayObject>();
            (*a).m_size = size;
        }
    }

    #[cfg(test)]
    pub(crate) fn plant_sarray_elem(&self, elem: u8) {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_SCALAR_ARRAY));
        // SAFETY: tag is TAG_SCALAR_ARRAY; test-only header vandalism.
        unsafe {
            (*self.0).m_other = elem;
        }
    }

    /// The array element at `i` when it is a boxed scalar, which owns nothing.
    #[inline]
    pub fn array_word(&self, i: usize) -> Option<usize> {
        self.try_array_view().filter(|(size, _)| i < *size)?;
        // SAFETY: tag is TAG_ARRAY and i < size, so the slot is initialized; only its tagged
        // bits are looked at.
        let c = unsafe { object::array_get(self.0, i) };
        tagged::is_scalar(c).then(|| tagged::unbox(c))
    }

    /// The array element at `i` as a fresh owned reference, if there is one.
    #[inline]
    pub fn try_array_child(&self, i: usize) -> Option<Obj> {
        self.try_array_view().filter(|(size, _)| i < *size)?;
        Some(self.array_child(i))
    }

    /// Array element as a fresh owned reference.
    #[inline]
    pub fn array_child(&self, i: usize) -> Obj {
        let (size, _) = self.array_view();
        assert!(i < size);
        // SAFETY: bounds asserted; inc before escape as in ctor_child.
        unsafe {
            let c = object::array_get(self.0, i);
            if !tagged::is_scalar(c) {
                rc::inc_ref_n(c, 1);
            }
            Obj(c)
        }
    }

    /// Fallible mpz view `(alloc, size, limbs)`.
    ///
    /// Returns `None` when the handle is not an mpz or the header is
    /// inconsistent (negative alloc, live limb count past alloc, null
    /// buffer with a positive live count). Product paths that accept
    /// untrusted objects must use this; [`mpz_view`] still asserts.
    pub fn try_mpz_view(&self) -> Option<(i32, i32, &[u64])> {
        if self.is_scalar() || self.obj_tag() != usize::from(crate::contract::TAG_MPZ) {
            return None;
        }
        // SAFETY: tag is TAG_MPZ, so the object is a LeanMpzObject.
        unsafe {
            let (alloc, size, pointer, live) = object::mpz_fields(self.0);
            if alloc < 0 || live > alloc as usize {
                return None;
            }
            let limbs = if live == 0 {
                &[]
            } else if pointer.is_null() {
                return None;
            } else {
                core::slice::from_raw_parts(pointer, live)
            };
            Some((alloc, size, limbs))
        }
    }

    /// Mpz salient borrowed view `(alloc, size, limbs)`.
    ///
    /// The returned slice aliases the object's immutable ABI limb buffer and
    /// is valid only while this handle remains borrowed. No limb allocation,
    /// copy, radix conversion, or ownership transfer occurs.
    pub fn mpz_view(&self) -> (i32, i32, &[u64]) {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_MPZ));
        self.try_mpz_view().expect("mpz header is consistent")
    }

    #[cfg(test)]
    pub(crate) fn plant_negative_mpz_alloc(&self) {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_MPZ));
        // SAFETY: tag is TAG_MPZ; test-only header vandalism.
        unsafe {
            let mpz = self.0.cast::<crate::layout::LeanMpzObject>();
            (*mpz).m_alloc = -1;
        }
    }

    #[cfg(test)]
    pub(crate) fn restore_mpz_alloc(&self, alloc: i32) {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_MPZ));
        // SAFETY: tag is TAG_MPZ; restores the planted header so Drop frees.
        unsafe {
            let mpz = self.0.cast::<crate::layout::LeanMpzObject>();
            (*mpz).m_alloc = alloc;
        }
    }

    /// Closure `(arity, num_fixed)`.
    pub fn closure_view(&self) -> (u16, u16) {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_CLOSURE));
        // SAFETY: invariant + tag assertion.
        unsafe {
            let (_, arity, num_fixed, _) = object::closure_fields(self.0);
            (arity, num_fixed)
        }
    }

    /// Inspect a Golem VM closure (trampoline-backed or legacy layout shell)
    /// and retain each fixed argument.
    ///
    /// `None` distinguishes native/plugin/stdio closures from Golem VM closures
    /// ([`Obj::mk_vm_closure`]) and layout shells ([`Obj::mk_closure`]). The
    /// returned children are fresh owned references; no raw function or object
    /// pointer escapes.
    pub fn closure_shell_parts(&self) -> Option<(u16, Vec<Obj>)> {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_CLOSURE));
        // SAFETY: invariant + tag assertion. The function pointer is compared
        // only with the shell sentinel and our static VM trampolines and never
        // dereferenced. Every child is retained before an owned handle escapes.
        unsafe {
            let (fun, arity, num_fixed, args) = object::closure_fields(self.0);
            if fun != core::ptr::dangling_mut::<c_void>()
                && !crate::vm_trampoline::is_vm_trampoline(fun)
            {
                return None;
            }
            let mut fixed = Vec::with_capacity(usize::from(num_fixed));
            for i in 0..usize::from(num_fixed) {
                let child = args.add(i).read();
                if !tagged::is_scalar(child) {
                    rc::inc_ref_n(child, 1);
                }
                fixed.push(Obj(child));
            }
            Some((arity, fixed))
        }
    }

    /// Retain this thread's stdout only when it is the exact six-method
    /// native stream_of_handle carrier over one live Handle. A malformed,
    /// foreign, or Golem-shell TLS override returns None before core can
    /// assign private callable types to its fields.
    pub fn stdio_stdout() -> Option<Obj> {
        crate::stdio::checked_get_stdout().map(Obj)
    }

    /// Retain this thread's stdin only after the complete native six-method
    /// stream and its single shared Handle have been validated under TLS borrow.
    pub fn stdio_stdin() -> Option<Obj> {
        crate::stdio::checked_get_stdin().map(Obj)
    }

    /// Retain this thread's stderr only after the complete native six-method
    /// stream and its single shared Handle have been validated under TLS borrow.
    pub fn stdio_stderr() -> Option<Obj> {
        crate::stdio::checked_get_stderr().map(Obj)
    }

    /// Recognize exactly the native getLine callback over one live Handle.
    pub fn is_stdio_get_line_closure(&self) -> bool {
        // SAFETY: Obj is live; the observer checks category, pointer, arity
        // and capture before borrowing its exact Handle, and invokes nothing.
        unsafe { crate::stdio::stream_get_line_handle(self.0).is_some() }
    }

    /// Read through the exact native getLine callback without general native
    /// apply. None means an unrelated callback and precedes all input effects.
    /// Success returns the same private seven-field packet as try_file_get_line;
    /// resource/post-read failures retain its consumed-byte observations.
    pub fn try_stdio_get_line(
        &self,
        world: &Obj,
        max_input_bytes: usize,
        max_output_bytes: usize,
    ) -> Result<Option<Obj>, fs::FileReadError> {
        if !world.is_scalar() || world.unbox() != 0 {
            return Err(fs::FileReadError::InvalidWorld);
        }
        // SAFETY: the observer lends a live Handle from the borrowed closure.
        // Retain before wrapping as Obj, then let ordinary RAII settle exactly
        // that reference after the bounded call; the native pointer is not run.
        let handle = unsafe {
            let Some(handle) = crate::stdio::stream_get_line_handle(self.0) else {
                return Ok(None);
            };
            rc::inc_ref_n(handle, 1);
            Obj(handle)
        };
        handle
            .try_file_get_line(world, max_input_bytes, max_output_bytes)
            .map(Some)
    }

    /// Whether this is precisely Marrow's putStr callback over a live Handle.
    /// Arbitrary native closures, shells, and other stream methods are false.
    pub fn is_stdio_put_str_closure(&self) -> bool {
        // SAFETY: the Obj invariant supplies a live object or scalar; the
        // checked observer does not invoke the stored function pointer.
        unsafe { crate::stdio::stream_put_str_handle(self.0).is_some() }
    }

    /// Apply the one reviewed native stdout callback to canonical String and
    /// world scalar 0, borrowing all three inputs. No general closure apply
    /// machinery is reached. Invalid input errors precede effects; an
    /// unrepresentable write error or malformed result preserves fwrite's count.
    ///
    /// Ok is an owned neutral tag-0 record with exactly six object fields:
    /// [success Bool, errorTag Nat, osCode Nat, hasFilename Bool, filename
    /// String, details String]. Success uses [1, 0, 0, 0, "", ""]. This is
    /// transport data, never the logical Unit, IO.Error, or EST.Out layout.
    pub fn try_stdio_put_str(&self, text: &Obj, world: &Obj) -> Result<Obj, StdioPutStrError> {
        if !world.is_scalar() || world.unbox() != 0 {
            return Err(StdioPutStrError::InvalidWorld);
        }
        if !canonical_stdio_string(text) {
            return Err(StdioPutStrError::InvalidString);
        }
        if !self.is_stdio_put_str_closure() {
            return Err(StdioPutStrError::InvalidCallback);
        }
        if stdout_capture::write_if_captured(self, text).map_err(StdioPutStrError::Capture)? {
            return Ok(Obj::mk_ctor(
                0,
                vec![
                    Obj::mk_nat(1),
                    Obj::mk_nat(0),
                    Obj::mk_nat(0),
                    Obj::mk_nat(0),
                    Obj::mk_string(""),
                    Obj::mk_string(""),
                ],
                &[],
            ));
        }
        // SAFETY: the observer checks the native callback and Handle before
        // the primitive; canonical_stdio_string established the String law.
        // The returned native result carries exactly one owned reference.
        let native = unsafe { crate::stdio::checked_stream_put_str(self.0, text.0) };
        let (result, bytes_written) = native.ok_or(StdioPutStrError::InvalidCallback)?;
        let result = Obj(result);
        stdio_result_transport(&result).ok_or(StdioPutStrError::MalformedResult { bytes_written })
    }

    /// Apply a native putStr callback only to an installed memory capture.
    ///
    /// The returned object uses the pin's compiled `IO.Result.ok Unit` ABI,
    /// through the same builder used by native stream writes. This differs
    /// from [`Self::try_stdio_put_str`]'s source-adapter transport. A missing
    /// matching capture refuses before any host write, including when the
    /// callback contains a different stream Handle.
    pub fn try_captured_stdio_put_str(
        &self,
        text: &Obj,
        world: &Obj,
    ) -> Result<Obj, StdioPutStrError> {
        if !world.is_scalar() || world.unbox() != 0 {
            return Err(StdioPutStrError::InvalidWorld);
        }
        if !canonical_stdio_string(text) {
            return Err(StdioPutStrError::InvalidString);
        }
        if !self.is_stdio_put_str_closure() {
            return Err(StdioPutStrError::InvalidCallback);
        }
        if !stdout_capture::write_if_captured(self, text).map_err(StdioPutStrError::Capture)? {
            return Err(StdioPutStrError::Capture(
                stdout_capture::StdoutCaptureError::ScopeUnavailable,
            ));
        }
        // SAFETY: the existing native result builder consumes the immortal
        // scalar Unit and returns exactly one owned reference. No callback or
        // host I/O is invoked; the complete write was accepted by the sink.
        Ok(Obj(unsafe {
            crate::stdio::io_result_mk_ok(tagged::boxi(0))
        }))
    }

    /// Fallible `ST.Ref` read.
    ///
    /// Returns `None` when the handle is not a ref or the cell is empty.
    /// Product paths that accept untrusted objects must use this;
    /// [`ref_get`] still asserts a live occupant. A taken cell used to
    /// abort in `ref_get_owned` (`null reference read`).
    pub fn try_ref_get(&self) -> Option<Obj> {
        if self.is_scalar() || self.obj_tag() != usize::from(crate::contract::TAG_REF) {
            return None;
        }
        // SAFETY: tag is TAG_REF. A null cell is a typed miss, not an
        // abort: compact of a taken ref must refuse rather than die.
        unsafe {
            let value = object::ref_value(self.0);
            if value.is_null() {
                return None;
            }
            if !tagged::is_scalar(value) {
                rc::inc_ref_n(value, 1);
            }
            Some(Obj(value))
        }
    }

    /// Read an `ST.Ref` cell as a fresh owned reference.
    pub fn ref_get(&self) -> Obj {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_REF));
        // SAFETY: invariant + tag assertion; the raw operation retains the
        // borrowed cell value before it escapes, including the MT atomic
        // protocol that `try_ref_get`'s snapshot read does not perform.
        unsafe { Obj(object::ref_get_owned(self.0)) }
    }

    /// Fallible `ST.Ref` take.
    ///
    /// Returns `None` when the handle is not a ref or the cell is empty,
    /// without spinning on a vacant MT cell. Product paths that accept
    /// untrusted objects must use this; [`ref_take`] still asserts a live
    /// occupant (`null reference take`).
    pub fn try_ref_take(&self) -> Option<Obj> {
        if self.is_scalar() || self.obj_tag() != usize::from(crate::contract::TAG_REF) {
            return None;
        }
        // SAFETY: tag is TAG_REF. An empty cell is a typed miss. The MT
        // arm does a single exchange rather than the pin's retry loop, so
        // a vacant cell cannot hang the caller.
        unsafe {
            if rc::read_header(self.0).rc <= 0 {
                let slot = AtomicPtr::from_ptr(
                    &raw mut (*self.0.cast::<crate::layout::LeanRefObject>()).m_value,
                );
                let value = slot.swap(core::ptr::null_mut(), Ordering::SeqCst);
                if value.is_null() {
                    return None;
                }
                return Some(Obj(value));
            }
            let slot = &raw mut (*self.0.cast::<crate::layout::LeanRefObject>()).m_value;
            let value = slot.read();
            if value.is_null() {
                return None;
            }
            slot.write(core::ptr::null_mut());
            Some(Obj(value))
        }
    }

    /// Transfer the current `ST.Ref` value and leave the cell empty.
    ///
    /// The caller must refill the cell with [`Obj::ref_set`] before any
    /// operation that requires a live occupant.
    pub fn ref_take(&self) -> Obj {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_REF));
        // SAFETY: invariant + tag assertion; the raw operation transfers the
        // cell's owned token without retaining or releasing it, including
        // the MT retry loop that `try_ref_take` does not perform.
        unsafe { Obj(object::ref_take(self.0)) }
    }

    /// Replace an `ST.Ref` cell, consuming the new value.
    pub fn ref_set(&self, value: Obj) {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_REF));
        // SAFETY: invariant + tag assertion; into_raw transfers exactly the
        // owned reference consumed by the cell.
        unsafe { object::ref_set(self.0, value.into_raw()) };
    }

    /// Replace an `ST.Ref` cell and return its previous owned value.
    pub fn ref_swap(&self, value: Obj) -> Obj {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_REF));
        // SAFETY: invariant + tag assertion; into_raw transfers the new cell
        // token and the raw operation transfers the old token back.
        unsafe { Obj(object::ref_swap(self.0, value.into_raw())) }
    }

    /// Reference identity equality without exposing either address.
    pub fn ref_ptr_eq(&self, other: &Obj) -> bool {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_REF));
        assert!(other.obj_tag() == usize::from(crate::contract::TAG_REF));
        self.0 == other.0
    }

    /// Retain the value of an already evaluated thunk.
    ///
    /// `None` denotes an unevaluated or in-flight thunk; forcing it requires
    /// the closure-application state machine rather than this observer.
    pub fn evaluated_thunk_value(&self) -> Option<Obj> {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_THUNK));
        // SAFETY: invariant + tag assertion. Evaluated thunks have a non-null
        // value and null closure; the value is retained before escape.
        unsafe {
            let (value, closure) = object::thunk_fields(self.0);
            if value.is_null() || !closure.is_null() {
                return None;
            }
            if !tagged::is_scalar(value) {
                rc::inc_ref_n(value, 1);
            }
            Some(Obj(value))
        }
    }

    /// Atomically claim an unevaluated thunk's closure.
    ///
    /// At most one caller receives `Some`; a later `None` means the thunk is
    /// already evaluated or another force is in flight.
    pub fn claim_thunk_closure(&self) -> Option<Obj> {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_THUNK));
        // SAFETY: invariant + tag assertion; the atomic exchange transfers the
        // stored ownership token to this handle.
        unsafe {
            let closure = object::thunk_take_closure(self.0);
            if closure.is_null() {
                None
            } else {
                Some(Obj(closure))
            }
        }
    }

    /// Install the value produced by a claimed thunk computation.
    ///
    /// The value is consumed on success. On a lost or invalid completion race
    /// it is released here and `false` is returned.
    pub fn complete_claimed_thunk(&self, value: Obj) -> bool {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_THUNK));
        let value = value.into_raw();
        // SAFETY: invariant + tag assertion; value is one owned reference and
        // the raw operation consumes it only when the compare-exchange wins.
        let installed = unsafe { object::thunk_try_set_value(self.0, value) };
        if !installed {
            drop(Obj(value));
        }
        installed
    }

    /// Retain the value of a finished task.
    ///
    /// `None` denotes a scheduled, waiting, or malformed task state; the
    /// scheduler owns those transitions.
    pub fn finished_task_value(&self) -> Option<Obj> {
        assert!(self.obj_tag() == usize::from(crate::contract::TAG_TASK));
        // SAFETY: invariant + tag assertion. A finished task has a non-null
        // value and no task implementation; retain before escape.
        unsafe {
            let (value, implementation) = object::task_fields(self.0);
            if value.is_null() || !implementation.is_null() {
                return None;
            }
            if !tagged::is_scalar(value) {
                rc::inc_ref_n(value, 1);
            }
            Some(Obj(value))
        }
    }

    // ---- reference discipline ------------------------------------------

    /// Opaque object identity for sharing tables (the compactor's dedup key,
    /// mirroring upstream's pointer-keyed `m_obj_table`). Distinct live
    /// objects yield distinct tokens; scalars yield their tagged word.
    /// NON-DETERMINISTIC across runs (address-derived) — a token must never
    /// enter an artifact, digest, or ordering decision (CGSE law).
    pub fn identity_token(&self) -> usize {
        self.0 as usize
    }

    /// Add one reference and return a second owned handle.
    #[inline]
    pub fn clone_ref(&self) -> Obj {
        if !self.is_scalar() {
            // SAFETY: invariant — live object; adds the reference the new
            // handle will own.
            unsafe { rc::inc_ref_n(self.0, 1) };
        }
        Obj(self.0)
    }

    /// `lean_mark_persistent` over this handle's graph.
    pub fn make_persistent(&self) {
        if !self.is_scalar() {
            // SAFETY: invariant; single-threaded call, graph unshared.
            unsafe { rc::mark_persistent(self.0) };
        }
    }

    /// `lean_mark_mt` over this handle's graph.
    pub fn make_mt(&self) {
        if !self.is_scalar() {
            // SAFETY: invariant; single-threaded call point.
            unsafe { rc::mark_mt(self.0) };
        }
    }

    /// Balanced multi-threaded inc/dec storm on an MT or persistent object;
    /// conservation is asserted by the caller via `header()`. Racing the RC of
    /// a single-threaded (`rc > 0`) object is upstream's UB, mirrored or not,
    /// so the precondition is asserted rather than assumed (review finding).
    pub fn stress_mt(&self, threads: usize, iters: usize) {
        assert!(!self.is_scalar());
        let header_rc = self.header().rc;
        assert!(
            header_rc <= 0,
            "stress_mt requires an MT or persistent object (rc <= 0), got rc = {header_rc}"
        );
        // SAFETY: the handle keeps the object alive across the scoped storm,
        // and the precondition above is exactly the one the atomic RC traffic
        // requires.
        unsafe { rc::mt_stress(self.0, threads, iters) };
    }

    pub(crate) fn into_raw(self) -> *mut LeanObject {
        let p = self.0;
        core::mem::forget(self);
        p
    }

    // ---- scripted misuse probes (shadow mutation tests) ----------------

    /// Deliberately release the same object twice. With shadows enabled the
    /// second release must be detected and skipped (quarantine law).
    pub fn probe_double_release() {
        assert!(shadow::enabled(), "misuse probes require shadows");
        // SAFETY: shadows are enabled, so the faulty second dec is
        // intercepted by the registry before any dereference of freed state
        // (quarantined memory is retained and poisoned, never reused).
        unsafe {
            let o = object::alloc_ref(tagged::boxi(7));
            rc::dec_ref(o); // legitimate release -> quarantine
            rc::dec_ref(o); // fault: double release, must be skipped
        }
    }

    /// Deliberately release the same object twice through the COLD path
    /// directly — the one RC entry that used to skip the shadow entirely.
    pub fn probe_cold_double_release() {
        assert!(shadow::enabled(), "misuse probes require shadows");
        // SAFETY: as probe_double_release; the cold path now checks first, so
        // the faulty second cold release is intercepted before `del_core`.
        unsafe {
            let o = object::alloc_ref(tagged::boxi(7));
            rc::dec_ref_cold(o); // legitimate release -> quarantine
            rc::dec_ref_cold(o); // fault: cold double release, must be skipped
        }
    }

    /// Deliberately run RC traffic on a pointer the membrane never minted.
    /// With shadows enabled the operation must be detected and skipped
    /// before any dereference.
    pub fn probe_foreign_pointer() {
        assert!(shadow::enabled(), "misuse probes require shadows");
        let foreign = Box::into_raw(Box::new(0u64)).cast::<LeanObject>();
        // SAFETY: shadows are enabled and check the registry BEFORE any
        // header access, so the foreign block is never read or written.
        unsafe { rc::dec_ref(foreign) };
        // SAFETY: reclaim the probe allocation we just leaked into a raw
        // pointer; it was never touched by the membrane.
        unsafe { drop(Box::from_raw(foreign.cast::<u64>())) };
    }

    /// Header facts of a quarantined (released-under-shadows) object: the
    /// poison law says its tag reads `TAG_RESERVED`.
    pub fn probe_quarantine_poison() -> u8 {
        assert!(shadow::enabled(), "misuse probes require shadows");
        // SAFETY: under shadows, released memory is retained (quarantined),
        // so reading its header is defined; that is exactly what this probe
        // verifies.
        unsafe {
            let o = object::alloc_ref(tagged::boxi(9));
            rc::dec_ref(o);
            rc::read_header(o).tag
        }
    }
}

fn canonical_stdio_string(value: &Obj) -> bool {
    let Some((size, _, length, bytes)) = value.try_borrow_string_view() else {
        return false;
    };
    std::str::from_utf8(&bytes[..size - 1]).is_ok_and(|text| text.chars().count() == length)
}

fn native_stdio_ctor_shape(value: &Obj, tag: u8, fields: u8, scalar_bytes: usize) -> bool {
    if value.is_scalar() {
        return false;
    }
    let header = value.header();
    let word = size_of::<usize>();
    let expected_size =
        (size_of::<LeanObject>() + usize::from(fields) * word + scalar_bytes).div_ceil(word) * word;
    header.tag == tag && header.other == fields && value.byte_size() == expected_size
}

/// Decode the pinned native IO.Result and packed IO.Error layouts into a
/// neutral transport. No native packed constructor escapes as a logical
/// constructor: core must supply independently admitted reconstruction.
pub(crate) fn stdio_result_transport(result: &Obj) -> Option<Obj> {
    if result.is_scalar() || result.header().tag > 1 {
        return None;
    }
    let success = result.header().tag == 0;
    if !native_stdio_ctor_shape(result, u8::from(!success), 1, 0) {
        return None;
    }
    let payload = result.try_ctor_child(0)?;
    let (tag, code, filename, details) = if success {
        if !payload.is_scalar() || payload.unbox() != 0 {
            return None;
        }
        (0, 0, None, Obj::mk_string(""))
    } else if payload.is_scalar() {
        if payload.unbox() != 17 {
            return None;
        }
        (17, 0, None, Obj::mk_string(""))
    } else {
        let tag = payload.header().tag;
        match tag {
            // The pin's optional-filename constructors contain two object
            // fields followed by the unboxed UInt32 operating-system code.
            0 | 12..=16 => {
                if !native_stdio_ctor_shape(&payload, tag, 2, 4) {
                    return None;
                }
                let option = payload.try_ctor_child(0)?;
                let filename = if option.is_scalar() {
                    if option.unbox() != 0 {
                        return None;
                    }
                    None
                } else {
                    if !native_stdio_ctor_shape(&option, 1, 1, 0) {
                        return None;
                    }
                    Some(option.try_ctor_child(0)?)
                };
                (
                    tag,
                    payload.try_ctor_scalar_u32(2 * size_of::<usize>())?,
                    filename,
                    payload.try_ctor_child(1)?,
                )
            }
            // interrupted and noFileOrDirectory require a filename.
            10 | 11 => {
                if !native_stdio_ctor_shape(&payload, tag, 2, 4) {
                    return None;
                }
                (
                    tag,
                    payload.try_ctor_scalar_u32(2 * size_of::<usize>())?,
                    Some(payload.try_ctor_child(0)?),
                    payload.try_ctor_child(1)?,
                )
            }
            1..=9 => {
                if !native_stdio_ctor_shape(&payload, tag, 1, 4) {
                    return None;
                }
                (
                    tag,
                    payload.try_ctor_scalar_u32(size_of::<usize>())?,
                    None,
                    payload.try_ctor_child(0)?,
                )
            }
            18 => {
                if !native_stdio_ctor_shape(&payload, tag, 1, 0) {
                    return None;
                }
                (tag, 0, None, payload.try_ctor_child(0)?)
            }
            _ => return None,
        }
    };
    if !canonical_stdio_string(&details)
        || filename
            .as_ref()
            .is_some_and(|value| !canonical_stdio_string(value))
    {
        return None;
    }
    Some(Obj::mk_ctor(
        0,
        vec![
            Obj::mk_nat(usize::from(success)),
            Obj::mk_nat(usize::from(tag)),
            Obj::mk_nat(code as usize),
            Obj::mk_nat(usize::from(filename.is_some())),
            filename.unwrap_or_else(|| Obj::mk_string("")),
            details,
        ],
        &[],
    ))
}

// UNSAFE-LEDGER: FLN-UL-0050
#[allow(unsafe_code)]
impl Drop for Obj {
    #[inline]
    fn drop(&mut self) {
        if !tagged::is_scalar(self.0) {
            // SAFETY: invariant — this handle owns exactly one reference and
            // surrenders it here.
            unsafe { rc::dec_ref(self.0) };
        }
    }
}

#[cfg(test)]
mod stdio_tests;

#[cfg(test)]
mod stdio_input_tests;

#[cfg(test)]
mod stderr_tests;

#[cfg(test)]
mod sarray_view_tests;
