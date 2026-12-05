//! Safe RAII boundary over [`crate::door`] for binding Reference-ABI native
//! plugins into callable [`Obj`] closures (bead `franken_lean-z8j.1.24`).
//!
//! No raw `dlopen` handle or function pointer escapes this module. The full
//! revocation-first, receipted product plugin door remains with bead
//! `franken_lean-sno`; this narrow surface opens the single-calling-convention
//! bridge so `fln-vm` (under `#![forbid(unsafe_code)]`) can call native plugin
//! closures and pass VM closures back into Reference-built plugins.

use crate::handle::Obj;
#[cfg(any(target_os = "linux", target_os = "macos"))]
use crate::layout::LeanObject;
#[cfg(any(target_os = "linux", target_os = "macos"))]
use crate::object;
#[cfg(any(target_os = "linux", target_os = "macos"))]
use std::ffi::CString;
use std::path::Path;

/// An owned loaded native shared object carrying Lean-ABI exports.
///
/// Any closure bound through [`Self::bind_boxed_closure`] references code pages
/// owned by this handle and must not be applied after the handle is dropped.
pub struct NativePlugin {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    inner: crate::door::LoadedPlugin,
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    _unsupported: (),
}

impl NativePlugin {
    /// Load a shared library with `RTLD_NOW` (and optional `RTLD_GLOBAL`).
    pub fn open(path: &Path, global: bool) -> Result<Self, String> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let cpath = CString::new(path.as_os_str().as_encoded_bytes())
                .map_err(|_| format!("plugin path {} contains an interior NUL", path.display()))?;
            let flags = if global {
                crate::door::RTLD_NOW | crate::door::RTLD_GLOBAL
            } else {
                crate::door::RTLD_NOW
            };
            let inner = crate::door::LoadedPlugin::open(&cpath, flags)?;
            Ok(Self { inner })
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = (path, global);
            Err("native plugin loading is only implemented on Linux and macOS".to_owned())
        }
    }

    /// Invoke a Lean module initializer `extern "C" fn(u8) -> *mut LeanObject`
    /// and return its owned `IO.Result` object.
    // UNSAFE-LEDGER: FLN-UL-0685
    #[allow(unsafe_code)]
    pub fn init_module(&self, symbol: &str, builtin: bool) -> Result<Obj, String> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let cname = CString::new(symbol)
                .map_err(|_| format!("symbol {symbol:?} contains an interior NUL"))?;
            let ptr = self.inner.symbol(&cname)?;
            // SAFETY: caller names a Lean module initializer conforming to
            // Lean's `LEAN_EXPORT lean_object* initialize_<Mod>(uint8_t builtin)`
            // ABI contract; the returned `lean_object*` is owned by the caller.
            let raw = unsafe {
                let init_fn: extern "C" fn(u8) -> *mut LeanObject = core::mem::transmute(ptr);
                init_fn(u8::from(builtin))
            };
            if raw.is_null() {
                return Err(format!("module initializer {symbol:?} returned null"));
            }
            // SAFETY: nonnull owned `lean_object*` returned by the initializer.
            Ok(unsafe { Obj::from_raw(raw) })
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = (symbol, builtin);
            Err("native plugin loading is only implemented on Linux and macOS".to_owned())
        }
    }

    /// Bind an exported boxed-convention Lean function (`1 <= arity <= 16`) as
    /// a callable native [`Obj`] closure with zero fixed arguments.
    // UNSAFE-LEDGER: FLN-UL-0686
    #[allow(unsafe_code)]
    pub fn bind_boxed_closure(&self, symbol: &str, arity: u16) -> Result<Obj, String> {
        if arity == 0 || arity > 16 {
            return Err(format!(
                "boxed plugin closure arity for {symbol:?} must be in 1..=16, got {arity}"
            ));
        }
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let cname = CString::new(symbol)
                .map_err(|_| format!("symbol {symbol:?} contains an interior NUL"))?;
            let ptr = self.inner.symbol(&cname)?;
            // SAFETY: `ptr` is a nonnull resolved symbol for a Lean boxed
            // export of exact `arity`; `alloc_closure` initializes the closure
            // header with 0 fixed arguments and transfers ownership to `Obj`.
            let raw = unsafe { object::alloc_closure(ptr, arity, 0) };
            // SAFETY: fresh uniquely owned closure object.
            Ok(unsafe { Obj::from_raw(raw) })
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = symbol;
            Err("native plugin loading is only implemented on Linux and macOS".to_owned())
        }
    }
}
