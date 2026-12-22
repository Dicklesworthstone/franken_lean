//! Safe RAII revocation-first, receipted boundary over [`crate::door`] for
//! binding Reference-ABI native plugins into callable [`Obj`] closures
//! (beads `franken_lean-z8j.1.24`, `franken_lean-sno`,
//! `fln-rc1218-bridge-program-gtxv.17`).
//!
//! No raw `dlopen` handle or function pointer escapes this module. Calling
//! [`NativePlugin::revoke`] immediately latches revocation before any teardown:
//! subsequent [`NativePlugin::init_module`] and [`NativePlugin::bind_boxed_closure`]
//! calls refuse cleanly and append a [`PluginDoorEventKind::RefusedRevoked`]
//! receipt without touching any native code address.

use crate::handle::Obj;
#[cfg(any(target_os = "linux", target_os = "macos"))]
use crate::layout::LeanObject;
#[cfg(any(target_os = "linux", target_os = "macos"))]
use crate::object;
use std::collections::{BTreeMap, BTreeSet};
#[cfg(any(target_os = "linux", target_os = "macos"))]
use std::ffi::CString;
use std::path::Path;
use std::sync::{Mutex, OnceLock};

/// Pure-std FIPS 180-4 SHA-256 hex digest used to enforce pre-`dlopen`
/// revocation-by-content-hash without external dependencies (D1).
fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = data.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        for (dst, add) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *dst = dst.wrapping_add(add);
        }
    }
    let mut out = String::with_capacity(64);
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for word in h {
        for byte in word.to_be_bytes() {
            out.push(HEX[(byte >> 4) as usize] as char);
            out.push(HEX[(byte & 0xf) as usize] as char);
        }
    }
    out
}

fn revoked_digest_registry() -> &'static Mutex<BTreeSet<String>> {
    static REGISTRY: OnceLock<Mutex<BTreeSet<String>>> = OnceLock::new();
    REGISTRY.get_or_init(|| Mutex::new(BTreeSet::new()))
}

/// Compute the canonical lowercase SHA-256 hex digest of a plugin shared object file.
pub fn plugin_file_sha256(path: &Path) -> Result<String, String> {
    let bytes = std::fs::read(path)
        .map_err(|err| format!("failed to read plugin file {}: {err}", path.display()))?;
    Ok(sha256_hex(&bytes))
}

/// Register a 64-character lowercase hex SHA-256 plugin digest as permanently
/// revoked for this process: any future [`NativePlugin::open`] matching this
/// digest is refused BEFORE `dlopen` executes any shared-object constructors.
pub fn revoke_plugin_digest(digest: &str) -> Result<(), String> {
    if digest.len() != 64
        || !digest
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    {
        return Err(format!(
            "plugin digest must be 64 lowercase hex characters, got {digest:?}"
        ));
    }
    let mut guard = revoked_digest_registry()
        .lock()
        .map_err(|_| "plugin digest revocation registry lock poisoned".to_owned())?;
    guard.insert(digest.to_owned());
    Ok(())
}

/// Query whether a 64-character lowercase hex SHA-256 digest is revoked.
pub fn is_plugin_digest_revoked(digest: &str) -> bool {
    revoked_digest_registry()
        .lock()
        .map(|guard| guard.contains(digest))
        .unwrap_or(true)
}

/// Typed cycle-detection failure for plugin module initializer DAGs.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PluginInitDagError {
    pub cycle: Vec<String>,
    pub message: String,
}

/// Deterministically order plugin module initializers in dependency-first order
/// (each `(module, deps)` runs strictly after every `dep` in `deps`), refusing
/// any cyclic initializer dependency graph with a typed [`PluginInitDagError`].
pub fn order_plugin_initializers(
    nodes: &[(&str, &[&str])],
) -> Result<Vec<String>, PluginInitDagError> {
    let mut indegree: BTreeMap<String, usize> = BTreeMap::new();
    let mut dependents: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for &(module, deps) in nodes {
        indegree.entry(module.to_owned()).or_insert(0);
        for &dep in deps {
            indegree.entry(dep.to_owned()).or_insert(0);
            if dependents
                .entry(dep.to_owned())
                .or_default()
                .insert(module.to_owned())
            {
                *indegree.entry(module.to_owned()).or_insert(0) += 1;
            }
        }
    }

    let mut ready: BTreeSet<String> = indegree
        .iter()
        .filter(|&(_, &deg)| deg == 0)
        .map(|(k, _)| k.clone())
        .collect();
    let mut order = Vec::with_capacity(indegree.len());

    while let Some(next) = ready.pop_first() {
        order.push(next.clone());
        if let Some(children) = dependents.get(&next) {
            for child in children {
                if let Some(deg) = indegree.get_mut(child) {
                    *deg = deg.saturating_sub(1);
                    if *deg == 0 {
                        ready.insert(child.clone());
                    }
                }
            }
        }
    }

    if order.len() != indegree.len() {
        let cycle: Vec<String> = indegree
            .into_iter()
            .filter_map(|(k, deg)| (deg > 0).then_some(k))
            .collect();
        let message = format!(
            "cyclic plugin initializer DAG involving: {}",
            cycle.join(", ")
        );
        return Err(PluginInitDagError { cycle, message });
    }
    Ok(order)
}

/// Lifecycle event recorded by the revocation-first plugin door.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PluginDoorEventKind {
    Opened,
    SymbolResolved,
    InitInvoked,
    ClosureBound,
    Revoked,
    RefusedRevoked,
    Closed,
    CloseDeferredActiveCalls,
}

/// Plain-data audit receipt emitted by the plugin door for load, symbol lookup,
/// invocation, revocation, and close transitions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PluginDoorReceipt {
    pub seq: u64,
    pub plugin_id: u64,
    pub kind: PluginDoorEventKind,
    pub symbol: Option<String>,
    pub dlclose_status: Option<i32>,
    pub detail: &'static str,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn map_receipt(raw: crate::door::DoorReceipt) -> PluginDoorReceipt {
    let kind = match raw.kind {
        crate::door::DoorEventKind::Opened => PluginDoorEventKind::Opened,
        crate::door::DoorEventKind::SymbolResolved => PluginDoorEventKind::SymbolResolved,
        crate::door::DoorEventKind::InitInvoked => PluginDoorEventKind::InitInvoked,
        crate::door::DoorEventKind::ClosureBound => PluginDoorEventKind::ClosureBound,
        crate::door::DoorEventKind::Revoked => PluginDoorEventKind::Revoked,
        crate::door::DoorEventKind::RefusedRevoked => PluginDoorEventKind::RefusedRevoked,
        crate::door::DoorEventKind::Closed => PluginDoorEventKind::Closed,
        crate::door::DoorEventKind::CloseDeferredActiveCalls => {
            PluginDoorEventKind::CloseDeferredActiveCalls
        }
    };
    PluginDoorReceipt {
        seq: raw.seq,
        plugin_id: raw.plugin_id,
        kind,
        symbol: raw.symbol,
        dlclose_status: raw.dlclose_status,
        detail: raw.detail,
    }
}

/// An owned loaded native shared object carrying Lean-ABI exports under a
/// revocation-first, receipted lifecycle.
///
/// Any closure bound through [`Self::bind_boxed_closure`] references code pages
/// owned by this handle and must not be applied after the handle is revoked or dropped.
pub struct NativePlugin {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    inner: crate::door::LoadedPlugin,
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    _unsupported: (),
}

impl NativePlugin {
    /// Load a shared library with `RTLD_NOW` (and optional `RTLD_GLOBAL`).
    ///
    /// Revocation-first pre-check: when `path` names an existing regular file,
    /// its SHA-256 digest is checked against the revocation registry BEFORE
    /// `dlopen` is invoked, preventing revoked binaries from executing
    /// shared-object constructors.
    pub fn open(path: &Path, global: bool) -> Result<Self, String> {
        if path.is_file() {
            let digest = plugin_file_sha256(path)?;
            if is_plugin_digest_revoked(&digest) {
                return Err(format!(
                    "refusing dlopen for {}: plugin digest {digest} is revoked",
                    path.display()
                ));
            }
        }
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

    /// Monotonic identifier assigned to this loaded plugin instance.
    pub fn plugin_id(&self) -> u64 {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            self.inner.plugin_id()
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            0
        }
    }

    /// Returns true once [`Self::revoke`] or [`Self::close`] has latched revocation.
    pub fn is_revoked(&self) -> bool {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            self.inner.is_revoked()
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            true
        }
    }

    /// Latch revocation immediately so no future symbol resolution or native
    /// initializer call can touch this plugin's code pages.
    pub fn revoke(&self) {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            self.inner.revoke();
        }
    }

    /// Return a deterministic snapshot of all door receipts recorded so far.
    pub fn receipts(&self) -> Vec<PluginDoorReceipt> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            self.inner.receipts().into_iter().map(map_receipt).collect()
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            Vec::new()
        }
    }

    /// Revoke and close this plugin handle explicitly, returning the closing receipt
    /// (carrying the platform `dlclose` status when unmapped).
    pub fn close(self) -> PluginDoorReceipt {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            map_receipt(self.inner.close_receipted())
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            PluginDoorReceipt {
                seq: 0,
                plugin_id: 0,
                kind: PluginDoorEventKind::Closed,
                symbol: None,
                dlclose_status: None,
                detail: "unsupported platform",
            }
        }
    }

    /// Invoke a Lean module initializer `extern "C" fn(u8) -> *mut LeanObject`
    /// and return its owned `IO.Result` object. Refuses immediately if revoked.
    // UNSAFE-LEDGER: FLN-UL-0685
    #[allow(unsafe_code)]
    pub fn init_module(&self, symbol: &str, builtin: bool) -> Result<Obj, String> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let _call_guard = self.inner.enter_call(symbol)?;
            let cname = CString::new(symbol)
                .map_err(|_| format!("symbol {symbol:?} contains an interior NUL"))?;
            let ptr = self.inner.symbol(&cname)?;
            // SAFETY: caller names a Lean module initializer conforming to
            // Lean's `LEAN_EXPORT lean_object* initialize_<Mod>(uint8_t builtin)`
            // ABI contract; `_call_guard` pins the loaded handle live across the
            // call and the returned `lean_object*` is owned by the caller.
            let raw = unsafe {
                let init_fn: extern "C" fn(u8) -> *mut LeanObject = core::mem::transmute(ptr);
                init_fn(u8::from(builtin))
            };
            self.inner.record_milestone(
                crate::door::DoorEventKind::InitInvoked,
                symbol,
                "module initializer returned",
            );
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
    /// a callable native [`Obj`] closure with zero fixed arguments. Refuses
    /// immediately if revoked.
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
            if self.inner.is_revoked() {
                self.inner
                    .record_revoked_refusal(symbol, "bind_boxed_closure refused: plugin revoked");
                return Err(format!(
                    "plugin {} is revoked; refusing to bind closure {symbol:?}",
                    self.inner.plugin_id()
                ));
            }
            let cname = CString::new(symbol)
                .map_err(|_| format!("symbol {symbol:?} contains an interior NUL"))?;
            let ptr = self.inner.symbol(&cname)?;
            // SAFETY: `ptr` is a nonnull resolved symbol for a Lean boxed
            // export of exact `arity`; `alloc_closure` initializes the closure
            // header with 0 fixed arguments and transfers ownership to `Obj`.
            let raw = unsafe { object::alloc_closure(ptr, arity, 0) };
            self.inner.record_milestone(
                crate::door::DoorEventKind::ClosureBound,
                symbol,
                "boxed closure bound",
            );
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
