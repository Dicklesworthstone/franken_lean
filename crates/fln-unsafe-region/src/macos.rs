//! Native macOS memory-mapping primitives for compacted regions (bead fln-wgp, plan §6.4).
//!
//! Uses Darwin's `libSystem` (`mmap`/`mprotect`/`munmap`/`sysconf`/`__error`),
//! already linked by Rust `std` on macOS, requiring zero external crates (D1).
//! macOS does not provide `MAP_FIXED_NOREPLACE`; passing `fixed` as a hint
//! without `MAP_FIXED` preserves non-replacing semantics, and `RegionMapping`
//! drops any mapping that landed at another address and returns `Ok(None)`.

#![cfg(target_os = "macos")]

use crate::mapping::MapError;
use std::ffi::c_void;
use std::fs::File;
use std::os::fd::AsRawFd;
use std::sync::OnceLock;

/// Darwin `_SC_PAGESIZE` from `<unistd.h>`.
const SC_PAGESIZE: i32 = 29;
/// Darwin `<sys/mman.h>` protection and mapping flags.
const PROT_READ: i32 = 0x01;
const PROT_WRITE: i32 = 0x02;
const MAP_PRIVATE: i32 = 0x0002;
const MAP_FAILED: usize = usize::MAX;

// UNSAFE-LEDGER: FLN-UL-0674
#[allow(unsafe_code)]
unsafe extern "C" {
    fn sysconf(name: i32) -> isize;
    fn mmap(
        addr: *mut c_void,
        len: usize,
        prot: i32,
        flags: i32,
        fd: i32,
        offset: i64,
    ) -> *mut c_void;
    fn mprotect(addr: *mut c_void, len: usize, prot: i32) -> i32;
    fn munmap(addr: *mut c_void, len: usize) -> i32;
    #[link_name = "__error"]
    fn errno_location() -> *mut i32;
}

// UNSAFE-LEDGER: FLN-UL-0675
#[allow(unsafe_code)]
fn last_errno() -> i32 {
    // SAFETY: Darwin's `__error()` always returns a valid pointer to the
    // calling thread's `errno` slot for the duration of the thread.
    unsafe { *errno_location() }
}

/// Operating-system page size via `sysconf(_SC_PAGESIZE)` (16 KiB on Apple
/// Silicon, 4 KiB on x86_64 macOS), falling back to 4096 if unavailable.
// UNSAFE-LEDGER: FLN-UL-0676
#[allow(unsafe_code)]
pub(crate) fn page_size() -> usize {
    static PAGE: OnceLock<usize> = OnceLock::new();
    *PAGE.get_or_init(|| {
        // SAFETY: `sysconf(_SC_PAGESIZE)` reads a process-constant OS scalar
        // and touches no Rust memory.
        let value = unsafe { sysconf(SC_PAGESIZE) };
        usize::try_from(value)
            .ok()
            .filter(|size| size.is_power_of_two() && *size >= 4096)
            .unwrap_or(4096)
    })
}

/// Map `len` bytes of a readable regular file privately (copy-on-write).
///
/// # Safety
/// `len` is nonzero and slice-bounded; `file` is open and readable for the
/// duration of the call; `fixed`, when present, is page-aligned and nonnull.
/// The returned range is uniquely owned by the caller and released with
/// [`unmap`].
// UNSAFE-LEDGER: FLN-UL-0677
#[allow(unsafe_code)]
pub(crate) unsafe fn map_private(
    file: &File,
    len: usize,
    fixed: Option<usize>,
) -> Result<usize, MapError> {
    let hint = fixed.unwrap_or(0) as *mut c_void;
    // SAFETY: `len > 0`, `file` is an open readable descriptor, offset 0 is
    // page-aligned, and `MAP_PRIVATE` without `MAP_FIXED` never replaces an
    // existing mapping.
    let ptr = unsafe {
        mmap(
            hint,
            len,
            PROT_READ | PROT_WRITE,
            MAP_PRIVATE,
            file.as_raw_fd(),
            0,
        )
    };
    let addr = ptr as usize;
    if addr == MAP_FAILED {
        return Err(MapError::Sys {
            call: "mmap",
            errno: last_errno(),
        });
    }
    Ok(addr)
}

/// Narrow an owned mapping's rounded page range to read-only.
///
/// # Safety
/// `[addr, addr + len)` must lie wholly within a live mapping exclusively
/// owned by the caller, with no live mutable borrows.
// UNSAFE-LEDGER: FLN-UL-0678
#[allow(unsafe_code)]
pub(crate) unsafe fn protect_readonly(addr: usize, len: usize) -> Result<(), MapError> {
    // SAFETY: caller guarantees exclusive ownership and no live borrows over
    // the rounded page range while protections narrow to `PROT_READ`.
    if unsafe { mprotect(addr as *mut c_void, len, PROT_READ) } != 0 {
        return Err(MapError::Sys {
            call: "mprotect",
            errno: last_errno(),
        });
    }
    Ok(())
}

/// Release an owned mapping's rounded page range.
///
/// # Safety
/// `[addr, addr + len)` must be the exact rounded page range of an owned
/// mapping with no live borrows.
// UNSAFE-LEDGER: FLN-UL-0679
#[allow(unsafe_code)]
pub(crate) unsafe fn unmap(addr: usize, len: usize) -> Result<(), MapError> {
    // SAFETY: caller guarantees exclusive ownership and that all borrowed
    // slices ended before `munmap`.
    if unsafe { munmap(addr as *mut c_void, len) } != 0 {
        return Err(MapError::Sys {
            call: "munmap",
            errno: last_errno(),
        });
    }
    Ok(())
}
