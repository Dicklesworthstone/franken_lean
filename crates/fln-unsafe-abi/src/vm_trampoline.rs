//! Single-calling-convention VM closure trampolines (bead `franken_lean-z8j.1.24`,
//! plan §11.1).
//!
//! Every Golem VM closure carries a real `extern "C"` function pointer in
//! `lean_closure_object.m_fun`: one of the 16 fixed-arity trampolines
//! (`vm_trampoline_1`..`vm_trampoline_16`) for encoded arity `1..=16`, or
//! `vm_trampoline_n` (`FnN`) for encoded arity `> 16`.
//!
//! When native C code (including Reference-built plugins) calls `lean_apply_*`
//! on a VM closure:
//! - under-application uses `export::fix_args`, preserving `m_fun` and appending
//!   captured arguments;
//! - exact application invokes `vm_trampoline_k(target_word, fixed_1, ..., arg_m)`
//!   with owned `lean_object*` references;
//! - the trampoline wraps every incoming argument in an RAII [`Obj`] so no path
//!   can leak references, then calls the active thread-local VM dispatch handler
//!   inside `catch_unwind`;
//! - on success it transfers the resulting owned `Obj` back to C;
//! - on VM refusal, budget exhaustion, missing handler, or panic, it latches a
//!   typed [`VmTrampolineFault`] in thread-local storage (preserving the first
//!   fault in nested callbacks) and returns `lean_box(0)` so unwinds never cross
//!   `extern "C"`.

use crate::handle::Obj;
use crate::layout::LeanObject;
use crate::tagged;
use core::ffi::c_void;
use std::cell::{Cell, RefCell};
use std::fmt;

/// Typed failure latched when a native->VM trampoline call cannot produce a
/// value (FL-INV-07: never silently turned into a result, never unwound across
/// `extern "C"`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum VmTrampolineFault {
    /// A VM closure was invoked natively on a thread with no installed VM
    /// trampoline handler.
    NoActiveHandler,
    /// `fixed[0]` (the VM function-table target word) was not a tagged scalar.
    InvalidTargetWord,
    /// An arity > 16 (`FnN`) trampoline could not determine its argument count.
    UnknownWideArity { target_word: usize },
    /// The re-entered VM returned a typed refusal.
    CallbackRefused(String),
    /// The re-entered VM stopped with a typed non-authoritative `Inconclusive`.
    CallbackInconclusive(String),
    /// The re-entered VM reported an internal fault.
    CallbackInternalFault(String),
    /// The re-entered VM panicked (caught before crossing `extern "C"`).
    CallbackPanicked,
}

impl fmt::Display for VmTrampolineFault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoActiveHandler => {
                f.write_str("VM closure invoked natively without an active VM trampoline handler")
            }
            Self::InvalidTargetWord => f.write_str("VM closure target word is not a tagged scalar"),
            Self::UnknownWideArity { target_word } => {
                write!(
                    f,
                    "wide VM closure target {target_word} has no resolvable arity"
                )
            }
            Self::CallbackRefused(detail) => write!(f, "VM callback refused: {detail}"),
            Self::CallbackInconclusive(detail) => {
                write!(f, "VM callback inconclusive: {detail}")
            }
            Self::CallbackInternalFault(detail) => {
                write!(f, "VM callback internal fault: {detail}")
            }
            Self::CallbackPanicked => f.write_str("VM callback panicked across ABI boundary"),
        }
    }
}

impl std::error::Error for VmTrampolineFault {}

/// Safe Rust callback registered by `fln-vm` to service native invocations of
/// VM closures (`target_word`, owned `captures ++ call_args`).
pub type VmTrampolineHandler = fn(usize, Vec<Obj>) -> Result<Obj, VmTrampolineFault>;

/// Safe Rust callback returning a VM function's user arity (number of arguments
/// after `target_word`) for wide (`encoded_arity > 16`) `FnN` trampolines.
pub type VmArityResolver = fn(usize) -> Option<usize>;

thread_local! {
    static ACTIVE_HANDLER: Cell<Option<VmTrampolineHandler>> = const { Cell::new(None) };
    static ACTIVE_ARITY: Cell<Option<VmArityResolver>> = const { Cell::new(None) };
    static CURRENT_FNN_ARITY: Cell<usize> = const { Cell::new(0) };
    static LATCHED_FAULT: RefCell<Option<VmTrampolineFault>> = const { RefCell::new(None) };
}

/// RAII guard restoring the thread's previous VM trampoline handler on drop.
pub struct VmTrampolineGuard {
    prev_handler: Option<VmTrampolineHandler>,
    prev_arity: Option<VmArityResolver>,
}

impl Drop for VmTrampolineGuard {
    fn drop(&mut self) {
        ACTIVE_HANDLER.with(|slot| slot.set(self.prev_handler));
        ACTIVE_ARITY.with(|slot| slot.set(self.prev_arity));
    }
}

/// Install a thread-local VM trampoline dispatch handler for native->VM
/// closure calls, returning a guard that restores any prior handler on drop.
pub fn install_vm_trampoline(
    handler: VmTrampolineHandler,
    arity_resolver: VmArityResolver,
) -> VmTrampolineGuard {
    let prev_handler = ACTIVE_HANDLER.with(|slot| slot.replace(Some(handler)));
    let prev_arity = ACTIVE_ARITY.with(|slot| slot.replace(Some(arity_resolver)));
    VmTrampolineGuard {
        prev_handler,
        prev_arity,
    }
}

/// Take and clear the first [`VmTrampolineFault`] latched on this thread, if any.
pub fn take_vm_trampoline_fault() -> Option<VmTrampolineFault> {
    LATCHED_FAULT.with(|slot| slot.borrow_mut().take())
}

/// Crate-internal RAII guard isolating `LATCHED_FAULT` around one
/// [`crate::handle::Obj::try_apply_native`] call so stale faults from unrelated
/// direct C invocations cannot poison it and nested calls cannot erase an outer
/// fault.
pub(crate) struct ScopedFaultIsolation {
    prev: Option<VmTrampolineFault>,
}

impl ScopedFaultIsolation {
    pub(crate) fn enter() -> Self {
        let prev = LATCHED_FAULT.with(|slot| slot.borrow_mut().take());
        Self { prev }
    }

    pub(crate) fn finish(mut self) -> Option<VmTrampolineFault> {
        let inner = LATCHED_FAULT.with(|slot| slot.borrow_mut().take());
        if let Some(prev) = self.prev.take() {
            LATCHED_FAULT.with(|slot| *slot.borrow_mut() = Some(prev));
        }
        inner
    }
}

impl Drop for ScopedFaultIsolation {
    fn drop(&mut self) {
        if let Some(prev) = self.prev.take() {
            LATCHED_FAULT.with(|slot| {
                let mut slot = slot.borrow_mut();
                if slot.is_none() {
                    *slot = Some(prev);
                }
            });
        }
    }
}

fn latch_fault(fault: VmTrampolineFault) {
    LATCHED_FAULT.with(|slot| {
        let mut guard = slot.borrow_mut();
        if guard.is_none() {
            *guard = Some(fault);
        }
    });
}

/// Crate-internal RAII scope recording the exact `FnN` argument count while
/// `export::closure_call` dispatches an arity > 16 closure.
pub(crate) struct ScopedFnnArity {
    prev: usize,
}

impl ScopedFnnArity {
    pub(crate) fn enter(arity: usize) -> Self {
        let prev = CURRENT_FNN_ARITY.with(|slot| slot.replace(arity));
        Self { prev }
    }
}

impl Drop for ScopedFnnArity {
    fn drop(&mut self) {
        CURRENT_FNN_ARITY.with(|slot| slot.set(self.prev));
    }
}

/// Common trampoline body: takes ownership of every raw argument pointer so
/// `Obj::drop` settles RC on every exit path, then invokes the active handler.
///
/// # Safety
/// Every pointer in `raw_args` must be a valid owned `lean_object*` (or tagged
/// scalar) transferred to this callee under Lean's boxed calling convention.
// UNSAFE-LEDGER: FLN-UL-0682
#[allow(unsafe_code)]
unsafe fn invoke_vm_trampoline(raw_args: &[*mut LeanObject]) -> *mut LeanObject {
    // Wrap EVERY incoming raw pointer into RAII `Obj` first so early exits and
    // caught panics never leak a single RC token.
    let mut owned: Vec<Obj> = Vec::with_capacity(raw_args.len());
    for &ptr in raw_args {
        // SAFETY: caller transferred one owned reference per slot per
        // `export::closure_call`'s boxed calling convention.
        owned.push(unsafe { Obj::from_raw(ptr) });
    }
    let Some(target_obj) = owned.first() else {
        latch_fault(VmTrampolineFault::InvalidTargetWord);
        return tagged::boxi(0);
    };
    if !target_obj.is_scalar() {
        latch_fault(VmTrampolineFault::InvalidTargetWord);
        return tagged::boxi(0);
    }
    let target_word = target_obj.unbox();
    let call_args: Vec<Obj> = owned.into_iter().skip(1).collect();

    let Some(handler) = ACTIVE_HANDLER.with(Cell::get) else {
        latch_fault(VmTrampolineFault::NoActiveHandler);
        return tagged::boxi(0);
    };

    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        handler(target_word, call_args)
    })) {
        Ok(Ok(result)) => result.into_raw(),
        Ok(Err(fault)) => {
            latch_fault(fault);
            tagged::boxi(0)
        }
        Err(_) => {
            latch_fault(VmTrampolineFault::CallbackPanicked);
            tagged::boxi(0)
        }
    }
}

// UNSAFE-LEDGER: FLN-UL-0683
#[allow(unsafe_code)]
mod fixed_arity_trampolines {
    use super::invoke_vm_trampoline;
    use crate::layout::LeanObject;

    type O = *mut LeanObject;

    pub(super) unsafe extern "C" fn vm_trampoline_1(a0: O) -> O {
        // SAFETY: Lean's `apply_core` passes exact arity-1 owned `lean_object*`.
        unsafe { invoke_vm_trampoline(&[a0]) }
    }
    pub(super) unsafe extern "C" fn vm_trampoline_2(a0: O, a1: O) -> O {
        // SAFETY: Lean's `apply_core` passes exact arity-2 owned `lean_object*`.
        unsafe { invoke_vm_trampoline(&[a0, a1]) }
    }
    pub(super) unsafe extern "C" fn vm_trampoline_3(a0: O, a1: O, a2: O) -> O {
        // SAFETY: Lean's `apply_core` passes exact arity-3 owned `lean_object*`.
        unsafe { invoke_vm_trampoline(&[a0, a1, a2]) }
    }
    pub(super) unsafe extern "C" fn vm_trampoline_4(a0: O, a1: O, a2: O, a3: O) -> O {
        // SAFETY: Lean's `apply_core` passes exact arity-4 owned `lean_object*`.
        unsafe { invoke_vm_trampoline(&[a0, a1, a2, a3]) }
    }
    pub(super) unsafe extern "C" fn vm_trampoline_5(a0: O, a1: O, a2: O, a3: O, a4: O) -> O {
        // SAFETY: Lean's `apply_core` passes exact arity-5 owned `lean_object*`.
        unsafe { invoke_vm_trampoline(&[a0, a1, a2, a3, a4]) }
    }
    pub(super) unsafe extern "C" fn vm_trampoline_6(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O) -> O {
        // SAFETY: Lean's `apply_core` passes exact arity-6 owned `lean_object*`.
        unsafe { invoke_vm_trampoline(&[a0, a1, a2, a3, a4, a5]) }
    }
    pub(super) unsafe extern "C" fn vm_trampoline_7(
        a0: O,
        a1: O,
        a2: O,
        a3: O,
        a4: O,
        a5: O,
        a6: O,
    ) -> O {
        // SAFETY: Lean's `apply_core` passes exact arity-7 owned `lean_object*`.
        unsafe { invoke_vm_trampoline(&[a0, a1, a2, a3, a4, a5, a6]) }
    }
    #[allow(clippy::too_many_arguments)]
    pub(super) unsafe extern "C" fn vm_trampoline_8(
        a0: O,
        a1: O,
        a2: O,
        a3: O,
        a4: O,
        a5: O,
        a6: O,
        a7: O,
    ) -> O {
        // SAFETY: Lean's `apply_core` passes exact arity-8 owned `lean_object*`.
        unsafe { invoke_vm_trampoline(&[a0, a1, a2, a3, a4, a5, a6, a7]) }
    }
    #[allow(clippy::too_many_arguments)]
    pub(super) unsafe extern "C" fn vm_trampoline_9(
        a0: O,
        a1: O,
        a2: O,
        a3: O,
        a4: O,
        a5: O,
        a6: O,
        a7: O,
        a8: O,
    ) -> O {
        // SAFETY: Lean's `apply_core` passes exact arity-9 owned `lean_object*`.
        unsafe { invoke_vm_trampoline(&[a0, a1, a2, a3, a4, a5, a6, a7, a8]) }
    }
    #[allow(clippy::too_many_arguments)]
    pub(super) unsafe extern "C" fn vm_trampoline_10(
        a0: O,
        a1: O,
        a2: O,
        a3: O,
        a4: O,
        a5: O,
        a6: O,
        a7: O,
        a8: O,
        a9: O,
    ) -> O {
        // SAFETY: Lean's `apply_core` passes exact arity-10 owned `lean_object*`.
        unsafe { invoke_vm_trampoline(&[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]) }
    }
    #[allow(clippy::too_many_arguments)]
    pub(super) unsafe extern "C" fn vm_trampoline_11(
        a0: O,
        a1: O,
        a2: O,
        a3: O,
        a4: O,
        a5: O,
        a6: O,
        a7: O,
        a8: O,
        a9: O,
        a10: O,
    ) -> O {
        // SAFETY: Lean's `apply_core` passes exact arity-11 owned `lean_object*`.
        unsafe { invoke_vm_trampoline(&[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]) }
    }
    #[allow(clippy::too_many_arguments)]
    pub(super) unsafe extern "C" fn vm_trampoline_12(
        a0: O,
        a1: O,
        a2: O,
        a3: O,
        a4: O,
        a5: O,
        a6: O,
        a7: O,
        a8: O,
        a9: O,
        a10: O,
        a11: O,
    ) -> O {
        // SAFETY: Lean's `apply_core` passes exact arity-12 owned `lean_object*`.
        unsafe { invoke_vm_trampoline(&[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]) }
    }
    #[allow(clippy::too_many_arguments)]
    pub(super) unsafe extern "C" fn vm_trampoline_13(
        a0: O,
        a1: O,
        a2: O,
        a3: O,
        a4: O,
        a5: O,
        a6: O,
        a7: O,
        a8: O,
        a9: O,
        a10: O,
        a11: O,
        a12: O,
    ) -> O {
        // SAFETY: Lean's `apply_core` passes exact arity-13 owned `lean_object*`.
        unsafe { invoke_vm_trampoline(&[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]) }
    }
    #[allow(clippy::too_many_arguments)]
    pub(super) unsafe extern "C" fn vm_trampoline_14(
        a0: O,
        a1: O,
        a2: O,
        a3: O,
        a4: O,
        a5: O,
        a6: O,
        a7: O,
        a8: O,
        a9: O,
        a10: O,
        a11: O,
        a12: O,
        a13: O,
    ) -> O {
        // SAFETY: Lean's `apply_core` passes exact arity-14 owned `lean_object*`.
        unsafe {
            invoke_vm_trampoline(&[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])
        }
    }
    #[allow(clippy::too_many_arguments)]
    pub(super) unsafe extern "C" fn vm_trampoline_15(
        a0: O,
        a1: O,
        a2: O,
        a3: O,
        a4: O,
        a5: O,
        a6: O,
        a7: O,
        a8: O,
        a9: O,
        a10: O,
        a11: O,
        a12: O,
        a13: O,
        a14: O,
    ) -> O {
        // SAFETY: Lean's `apply_core` passes exact arity-15 owned `lean_object*`.
        unsafe {
            invoke_vm_trampoline(&[
                a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
            ])
        }
    }
    #[allow(clippy::too_many_arguments)]
    pub(super) unsafe extern "C" fn vm_trampoline_16(
        a0: O,
        a1: O,
        a2: O,
        a3: O,
        a4: O,
        a5: O,
        a6: O,
        a7: O,
        a8: O,
        a9: O,
        a10: O,
        a11: O,
        a12: O,
        a13: O,
        a14: O,
        a15: O,
    ) -> O {
        // SAFETY: Lean's `apply_core` passes exact arity-16 owned `lean_object*`.
        unsafe {
            invoke_vm_trampoline(&[
                a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
            ])
        }
    }
}

use fixed_arity_trampolines::{
    vm_trampoline_1, vm_trampoline_2, vm_trampoline_3, vm_trampoline_4, vm_trampoline_5,
    vm_trampoline_6, vm_trampoline_7, vm_trampoline_8, vm_trampoline_9, vm_trampoline_10,
    vm_trampoline_11, vm_trampoline_12, vm_trampoline_13, vm_trampoline_14, vm_trampoline_15,
    vm_trampoline_16,
};

/// Wide (`encoded_arity > 16`) `FnN` trampoline matching Lean's
/// `lean_object* (*)(lean_object**)` convention (`apply.cpp:76`).
// UNSAFE-LEDGER: FLN-UL-0684
#[allow(unsafe_code)]
unsafe extern "C" fn vm_trampoline_n(args: *mut *mut LeanObject) -> *mut LeanObject {
    if args.is_null() {
        latch_fault(VmTrampolineFault::InvalidTargetWord);
        return tagged::boxi(0);
    }
    let scoped_arity = CURRENT_FNN_ARITY.with(Cell::get);
    let encoded_arity = if scoped_arity > 0 {
        scoped_arity
    } else {
        // SAFETY: `args` is nonnull and carries at least `args[0]` (target_word).
        let first = unsafe { *args };
        if !tagged::is_scalar(first) {
            latch_fault(VmTrampolineFault::InvalidTargetWord);
            return tagged::boxi(0);
        }
        let target_word = tagged::unbox(first);
        let Some(user_arity) = ACTIVE_ARITY.with(Cell::get).and_then(|f| f(target_word)) else {
            latch_fault(VmTrampolineFault::UnknownWideArity { target_word });
            return tagged::boxi(0);
        };
        match user_arity.checked_add(1) {
            Some(total) => total,
            None => {
                latch_fault(VmTrampolineFault::UnknownWideArity { target_word });
                return tagged::boxi(0);
            }
        }
    };
    // SAFETY: Lean's `FnN` ABI passes an array of `encoded_arity` owned
    // `lean_object*` pointers; `invoke_vm_trampoline` takes ownership of each.
    let slice = unsafe { core::slice::from_raw_parts(args, encoded_arity) };
    // SAFETY: every element in `slice` is an owned argument transferred to us.
    unsafe { invoke_vm_trampoline(slice) }
}

/// Select the exact `extern "C"` trampoline function pointer for a VM closure
/// of encoded arity `arity` (`1..=u16::MAX`).
pub(crate) fn trampoline_for_arity(arity: u16) -> *mut c_void {
    assert!(arity >= 1, "VM closure arity must be at least 1");
    match arity {
        1 => vm_trampoline_1 as *const () as *mut c_void,
        2 => vm_trampoline_2 as *const () as *mut c_void,
        3 => vm_trampoline_3 as *const () as *mut c_void,
        4 => vm_trampoline_4 as *const () as *mut c_void,
        5 => vm_trampoline_5 as *const () as *mut c_void,
        6 => vm_trampoline_6 as *const () as *mut c_void,
        7 => vm_trampoline_7 as *const () as *mut c_void,
        8 => vm_trampoline_8 as *const () as *mut c_void,
        9 => vm_trampoline_9 as *const () as *mut c_void,
        10 => vm_trampoline_10 as *const () as *mut c_void,
        11 => vm_trampoline_11 as *const () as *mut c_void,
        12 => vm_trampoline_12 as *const () as *mut c_void,
        13 => vm_trampoline_13 as *const () as *mut c_void,
        14 => vm_trampoline_14 as *const () as *mut c_void,
        15 => vm_trampoline_15 as *const () as *mut c_void,
        16 => vm_trampoline_16 as *const () as *mut c_void,
        _ => vm_trampoline_n as *const () as *mut c_void,
    }
}

/// True iff `fun` is one of Golem's 17 static VM closure trampolines.
pub(crate) fn is_vm_trampoline(fun: *mut c_void) -> bool {
    let addr = fun as usize;
    addr == vm_trampoline_1 as *const () as usize
        || addr == vm_trampoline_2 as *const () as usize
        || addr == vm_trampoline_3 as *const () as usize
        || addr == vm_trampoline_4 as *const () as usize
        || addr == vm_trampoline_5 as *const () as usize
        || addr == vm_trampoline_6 as *const () as usize
        || addr == vm_trampoline_7 as *const () as usize
        || addr == vm_trampoline_8 as *const () as usize
        || addr == vm_trampoline_9 as *const () as usize
        || addr == vm_trampoline_10 as *const () as usize
        || addr == vm_trampoline_11 as *const () as usize
        || addr == vm_trampoline_12 as *const () as usize
        || addr == vm_trampoline_13 as *const () as usize
        || addr == vm_trampoline_14 as *const () as usize
        || addr == vm_trampoline_15 as *const () as usize
        || addr == vm_trampoline_16 as *const () as usize
        || addr == vm_trampoline_n as *const () as usize
}
