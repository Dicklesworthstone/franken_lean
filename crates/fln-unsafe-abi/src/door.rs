//! The inbound plugin door: revocation-first, receipted `dlopen`/`dlsym`/`dlclose`
//! over the platform loader (beads `franken_lean-7xe`, `franken_lean-sno`,
//! `fln-rc1218-bridge-program-gtxv.17`).
//!
//! D1 note: the closed universe has no `libloading` and `std` has no dlopen;
//! the loader symbols are declared here directly — they come from the platform
//! loader already present in every process image, so this adds NO dependency.
//!
//! Revocation-first contract:
//! * Every loaded handle carries a monotonic `plugin_id`, an atomic `revoked`
//!   latch, an atomic `active_calls` counter, and a deterministic sequence of
//!   plain-data [`DoorReceipt`] records.
//! * Calling [`LoadedPlugin::revoke`] latches revocation BEFORE any teardown;
//!   all subsequent symbol lookups or call entries fail closed with a
//!   [`DoorEventKind::RefusedRevoked`] receipt before touching any code pointer.
//! * Calling [`LoadedPlugin::close_receipted`] revokes first and refuses to
//!   invoke `dlclose` while `active_calls > 0` (emitting
//!   [`DoorEventKind::CloseDeferredActiveCalls`] rather than risking a UAF),
//!   recording the exact platform `dlclose` return status when unmapped.

use core::ffi::{CStr, c_char, c_int, c_void};
use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;

/// `RTLD_NOW` (`dlfcn.h`, glibc): resolve every undefined symbol at load time —
/// the whole-membrane bind where one missing export fails loudly with its name
/// instead of lazily at first call.
pub(crate) const RTLD_NOW: c_int = 0x2;
/// `RTLD_GLOBAL` (`dlfcn.h`): the object's symbols join the global scope, so
/// a later load (the plugin) can resolve against an earlier one (the
/// initializer shim). Value is `0x100` on Linux glibc and `0x8` on Darwin.
#[cfg(target_os = "linux")]
pub(crate) const RTLD_GLOBAL: c_int = 0x100;
#[cfg(target_os = "macos")]
pub(crate) const RTLD_GLOBAL: c_int = 0x8;

static NEXT_PLUGIN_ID: AtomicU64 = AtomicU64::new(1);

// UNSAFE-LEDGER: FLN-UL-0187
#[allow(unsafe_code)]
unsafe extern "C" {
    fn dlopen(filename: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    fn dlclose(handle: *mut c_void) -> c_int;
    fn dlerror() -> *mut c_char;
}

/// Internal classification matching [`crate::plugin::PluginDoorEventKind`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum DoorEventKind {
    Opened,
    SymbolResolved,
    InitInvoked,
    ClosureBound,
    Revoked,
    RefusedRevoked,
    Closed,
    CloseDeferredActiveCalls,
}

/// Plain-data lifecycle receipt recorded by the plugin door.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct DoorReceipt {
    pub(crate) seq: u64,
    pub(crate) plugin_id: u64,
    pub(crate) kind: DoorEventKind,
    pub(crate) symbol: Option<String>,
    pub(crate) dlclose_status: Option<i32>,
    pub(crate) detail: &'static str,
}

/// Scoped active-call guard ensuring `dlclose` cannot race with an in-flight call.
pub(crate) struct ActiveCallGuard<'a> {
    plugin: &'a LoadedPlugin,
}

impl Drop for ActiveCallGuard<'_> {
    fn drop(&mut self) {
        self.plugin.active_calls.fetch_sub(1, Ordering::AcqRel);
    }
}

/// A revocation-first, receipted loaded shared object handle.
pub(crate) struct LoadedPlugin {
    handle: *mut c_void,
    plugin_id: u64,
    revoked: AtomicBool,
    closed: AtomicBool,
    active_calls: AtomicUsize,
    next_seq: AtomicU64,
    receipts: Mutex<Vec<DoorReceipt>>,
}

/// The loader's own error text, drained (dlerror clears on read).
fn take_dlerror() -> String {
    // SAFETY: dlerror returns either null or a NUL-terminated static/thread
    // buffer owned by the loader; read-only access before the next dl* call.
    // UNSAFE-LEDGER: FLN-UL-0188
    #[allow(unsafe_code)]
    unsafe {
        let p = dlerror();
        if p.is_null() {
            "<no loader diagnostic>".to_string()
        } else {
            CStr::from_ptr(p).to_string_lossy().into_owned()
        }
    }
}

impl LoadedPlugin {
    fn record(
        &self,
        kind: DoorEventKind,
        symbol: Option<String>,
        dlclose_status: Option<i32>,
        detail: &'static str,
    ) -> DoorReceipt {
        let receipt = DoorReceipt {
            seq: self.next_seq.fetch_add(1, Ordering::Relaxed),
            plugin_id: self.plugin_id,
            kind,
            symbol,
            dlclose_status,
            detail,
        };
        if let Ok(mut log) = self.receipts.lock() {
            log.push(receipt.clone());
        }
        receipt
    }

    /// dlopen under the given flags; a failed load returns the loader's own
    /// diagnostic (which names the first unresolved symbol under RTLD_NOW —
    /// the demand-list measurement continuing itself).
    pub(crate) fn open(path: &CStr, flags: c_int) -> Result<LoadedPlugin, String> {
        // SAFETY: `path` is a valid NUL-terminated string; dlopen's contract.
        // UNSAFE-LEDGER: FLN-UL-0190
        #[allow(unsafe_code)]
        let h = unsafe { dlopen(path.as_ptr(), flags) };
        if h.is_null() {
            Err(take_dlerror())
        } else {
            let plugin = LoadedPlugin {
                handle: h,
                plugin_id: NEXT_PLUGIN_ID.fetch_add(1, Ordering::Relaxed),
                revoked: AtomicBool::new(false),
                closed: AtomicBool::new(false),
                active_calls: AtomicUsize::new(0),
                next_seq: AtomicU64::new(1),
                receipts: Mutex::new(Vec::new()),
            };
            let _ = plugin.record(DoorEventKind::Opened, None, None, "dlopen succeeded");
            Ok(plugin)
        }
    }

    pub(crate) fn plugin_id(&self) -> u64 {
        self.plugin_id
    }

    pub(crate) fn is_revoked(&self) -> bool {
        self.revoked.load(Ordering::Acquire)
    }

    /// Latch revocation immediately before any teardown. Idempotent.
    pub(crate) fn revoke(&self) {
        if !self.revoked.swap(true, Ordering::AcqRel) {
            let _ = self.record(DoorEventKind::Revoked, None, None, "plugin handle revoked");
        }
    }

    /// Record a refusal caused by an already-revoked plugin handle.
    pub(crate) fn record_revoked_refusal(&self, symbol: &str, detail: &'static str) {
        let _ = self.record(
            DoorEventKind::RefusedRevoked,
            Some(symbol.to_owned()),
            None,
            detail,
        );
    }

    /// Record a successful post-load milestone (`InitInvoked` or `ClosureBound`).
    pub(crate) fn record_milestone(&self, kind: DoorEventKind, symbol: &str, detail: &'static str) {
        let _ = self.record(kind, Some(symbol.to_owned()), None, detail);
    }

    /// Snapshot every receipt recorded for this plugin handle in sequence order.
    pub(crate) fn receipts(&self) -> Vec<DoorReceipt> {
        self.receipts
            .lock()
            .map(|log| log.clone())
            .unwrap_or_default()
    }

    /// Enter a scoped native call, enforcing revocation-first with a TOCTOU recheck.
    pub(crate) fn enter_call(&self, symbol: &str) -> Result<ActiveCallGuard<'_>, String> {
        if self.is_revoked() {
            self.record_revoked_refusal(symbol, "call refused: plugin revoked");
            return Err(format!(
                "plugin {} is revoked; refusing call to {symbol:?}",
                self.plugin_id
            ));
        }
        self.active_calls.fetch_add(1, Ordering::AcqRel);
        if self.is_revoked() {
            self.active_calls.fetch_sub(1, Ordering::AcqRel);
            self.record_revoked_refusal(symbol, "call refused: plugin revoked concurrently");
            return Err(format!(
                "plugin {} was revoked concurrently; refusing call to {symbol:?}",
                self.plugin_id
            ));
        }
        Ok(ActiveCallGuard { plugin: self })
    }

    /// Resolve a symbol to a raw address; refuses immediately if revoked.
    /// The CALLER owns the transmute to a function type, which is where the
    /// arity-by-type law applies.
    pub(crate) fn symbol(&self, name: &CStr) -> Result<*mut c_void, String> {
        let sym_str = name.to_string_lossy().into_owned();
        if self.is_revoked() {
            self.record_revoked_refusal(&sym_str, "dlsym refused: plugin revoked");
            return Err(format!(
                "plugin {} is revoked; refusing symbol lookup for {sym_str:?}",
                self.plugin_id
            ));
        }
        // SAFETY: live, non-closed handle; dlsym's contract. A null result with
        // no error is a genuinely-null symbol, reported as absent.
        // UNSAFE-LEDGER: FLN-UL-0191
        #[allow(unsafe_code)]
        let p = unsafe { dlsym(self.handle, name.as_ptr()) };
        if p.is_null() {
            Err(take_dlerror())
        } else {
            let _ = self.record(
                DoorEventKind::SymbolResolved,
                Some(sym_str),
                None,
                "dlsym succeeded",
            );
            Ok(p)
        }
    }

    /// Revoke first, then `dlclose` exactly once if no calls are active, returning
    /// the closing receipt carrying the exact `dlclose` status.
    pub(crate) fn close_receipted(&self) -> DoorReceipt {
        self.revoke();
        if self.closed.load(Ordering::Acquire) {
            return self.record(
                DoorEventKind::Closed,
                None,
                Some(0),
                "plugin handle already closed",
            );
        }
        if self.active_calls.load(Ordering::Acquire) > 0 {
            return self.record(
                DoorEventKind::CloseDeferredActiveCalls,
                None,
                None,
                "dlclose deferred: active native calls remain in flight",
            );
        }
        if self.closed.swap(true, Ordering::AcqRel) {
            return self.record(
                DoorEventKind::Closed,
                None,
                Some(0),
                "plugin handle already closed",
            );
        }
        // SAFETY: live handle, revoked with zero active calls, closed exactly once.
        // UNSAFE-LEDGER: FLN-UL-0192
        #[allow(unsafe_code)]
        let rc = unsafe { dlclose(self.handle) };
        let detail = if rc == 0 {
            "dlclose succeeded"
        } else {
            "dlclose returned nonzero status"
        };
        self.record(DoorEventKind::Closed, None, Some(rc), detail)
    }
}

impl Drop for LoadedPlugin {
    fn drop(&mut self) {
        let _ = self.close_receipted();
    }
}
