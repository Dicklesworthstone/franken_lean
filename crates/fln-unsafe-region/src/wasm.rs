//! WebAssembly (`wasm32`) allocator-backed region fallback (bead fln-wgp, plan §6.4).
//!
//! WebAssembly linear memory has no `mmap` or hardware page protection. This
//! backend reads the regular file into a 64 KiB-aligned (`PAGE_SIZE`, matching
//! both the WebAssembly linear memory page size and Lean's `REGION_ALIGN`)
//! owned heap buffer, returns `Ok(None)` for fixed-base mapping requests so
//! callers use the relocation path, and enforces sealing at the safe Rust API
//! boundary (`as_mut_slice` and double `seal` return `MapError::Sealed`).

#![cfg(target_arch = "wasm32")]

use crate::mapping::MapError;
use std::alloc::{Layout, alloc_zeroed, dealloc};
use std::fs::File;
use std::io::Read;

/// WebAssembly linear memory page size (64 KiB), matching `REGION_ALIGN`.
pub(crate) const PAGE_SIZE: usize = 65536;

fn region_layout(len: usize) -> Result<Layout, MapError> {
    Layout::from_size_align(len, PAGE_SIZE).map_err(|_| {
        MapError::Io(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "region file exceeds aligned wasm32 allocator layout",
        ))
    })
}

/// Allocate a `PAGE_SIZE`-aligned private buffer and read exactly `len` bytes
/// from `file`.
///
/// # Safety
/// `len` must be nonzero and no larger than `isize::MAX`. On success, the
/// returned address is nonnull, `PAGE_SIZE`-aligned, initialized for `len`
/// bytes, and uniquely owned until released via [`dealloc_private`].
// UNSAFE-LEDGER: FLN-UL-0680
#[allow(unsafe_code)]
pub(crate) unsafe fn alloc_private(file: &mut File, len: usize) -> Result<usize, MapError> {
    let layout = region_layout(len)?;
    // SAFETY: `len > 0` and `region_layout` validated alignment and size bounds.
    // `alloc_zeroed` initializes every byte before we form `&mut [u8]` for I/O.
    let ptr = unsafe { alloc_zeroed(layout) };
    if ptr.is_null() {
        return Err(MapError::Io(std::io::Error::new(
            std::io::ErrorKind::OutOfMemory,
            "wasm32 region allocator exhausted",
        )));
    }
    // SAFETY: `ptr` is nonnull, `PAGE_SIZE`-aligned, exclusively owned, and
    // zero-initialized for `len` bytes.
    let slice = unsafe { std::slice::from_raw_parts_mut(ptr, len) };
    if let Err(err) = file.read_exact(slice) {
        // SAFETY: `slice` is no longer live; `ptr` was allocated with `layout`.
        unsafe { dealloc(ptr, layout) };
        return Err(MapError::Io(err));
    }
    Ok(ptr as usize)
}

/// Release a buffer allocated by [`alloc_private`].
///
/// # Safety
/// `addr` must be the exact address returned by [`alloc_private`] for `len`,
/// with no live borrows remaining.
// UNSAFE-LEDGER: FLN-UL-0681
#[allow(unsafe_code)]
pub(crate) unsafe fn dealloc_private(addr: usize, len: usize) {
    if addr == 0 {
        return;
    }
    if let Ok(layout) = region_layout(len) {
        // SAFETY: `addr` was allocated via `alloc_zeroed(layout)` and all
        // borrowed slices ended before `Drop`.
        unsafe { dealloc(addr as *mut u8, layout) };
    }
}
