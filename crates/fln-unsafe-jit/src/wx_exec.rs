//! Strict W^X executable-page lifecycle for Iron-JIT on Linux x86-64
//! (plan §11.3, §17.3, D3; bead `fln-rc1218-bridge-program-gtxv.33`).
//!
//! ## W^X & Ownership Invariant
//! - Pages are NEVER simultaneously writable and executable (`PROT_WRITE | PROT_EXEC`
//!   is forbidden).
//! - Lifecycle: `mmap(PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS)` →
//!   copy compiled stencil bytes → `mprotect(PROT_READ | PROT_EXEC)` →
//!   invoke entry `extern "C" fn() -> usize` → `munmap` on `Drop`.
//! - Closed dependency universe (D1): invokes raw Linux syscalls via
//!   `core::arch::asm!` without `libc`, matching `fln-unsafe-region/src/sys.rs`.
//! - Every `#[allow(unsafe_code)]` site is ledgered (`FLN-UL-0731..0734`) and
//!   carries an explicit `// SAFETY:` note (`FLN-STRUCT-013/014/040`).

use crate::stencil::IRON_DEOPT_SENTINEL;
use crate::{CompiledStencilImage, IronError, IronTarget};

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod linux_x86_64 {
    use super::*;

    const PROT_READ: usize = 0x1;
    const PROT_WRITE: usize = 0x2;
    const PROT_EXEC: usize = 0x4;
    const MAP_PRIVATE: usize = 0x02;
    const MAP_ANONYMOUS: usize = 0x20;
    const NR_MMAP: usize = 9;
    const NR_MPROTECT: usize = 10;
    const NR_MUNMAP: usize = 11;
    const PAGE_SIZE: usize = 4096;

    /// One six-argument Linux x86-64 syscall (`mmap`, `mprotect`, `munmap`).
    // UNSAFE-LEDGER: FLN-UL-0731
    #[allow(unsafe_code)]
    unsafe fn syscall6(
        nr: usize,
        a0: usize,
        a1: usize,
        a2: usize,
        a3: usize,
        a4: usize,
        a5: usize,
    ) -> isize {
        let ret: isize;
        // SAFETY: Linux x86-64 userspace syscall ABI — number in rax, args in
        // rdi/rsi/rdx/r10/r8/r9, kernel clobbers rcx/r11, result in rax.
        unsafe {
            core::arch::asm!(
                "syscall",
                inlateout("rax") nr as isize => ret,
                in("rdi") a0,
                in("rsi") a1,
                in("rdx") a2,
                in("r10") a3,
                in("r8") a4,
                in("r9") a5,
                lateout("rcx") _,
                lateout("r11") _,
                options(nostack),
            );
        }
        ret
    }

    fn decode(call: &'static str, ret: isize) -> Result<usize, IronError> {
        if (-4095..0).contains(&ret) {
            Err(IronError::WxPageSys {
                call,
                errno: -(ret as i32),
            })
        } else {
            Ok(ret as usize)
        }
    }

    struct WxCodePage {
        ptr: *mut u8,
        len: usize,
    }

    impl WxCodePage {
        /// Allocate an anonymous RW page, copy `code`, and seal to RX (`mprotect`).
        // UNSAFE-LEDGER: FLN-UL-0732
        #[allow(unsafe_code)]
        fn alloc_and_seal_rx(code: &[u8]) -> Result<Self, IronError> {
            if code.is_empty() {
                return Err(IronError::InvalidProgram(
                    "cannot map empty stencil code buffer".to_owned(),
                ));
            }
            let len = code
                .len()
                .checked_add(PAGE_SIZE - 1)
                .map(|n| (n / PAGE_SIZE) * PAGE_SIZE)
                .ok_or_else(|| {
                    IronError::InvalidProgram("code buffer length overflow".to_owned())
                })?;
            // SAFETY: Anonymous private RW mapping (no file descriptor, no EXEC).
            // Return address is checked for kernel -errno and non-null before use.
            let addr = decode("mmap", unsafe {
                syscall6(
                    NR_MMAP,
                    0,
                    len,
                    PROT_READ | PROT_WRITE,
                    MAP_PRIVATE | MAP_ANONYMOUS,
                    usize::MAX, // fd = -1
                    0,
                )
            })?;
            if addr == 0 {
                return Err(IronError::WxPageSys {
                    call: "mmap",
                    errno: 12, // ENOMEM
                });
            }
            let page = Self {
                ptr: addr as *mut u8,
                len,
            };
            // SAFETY: `page.ptr` is uniquely owned, RW-mapped, and `len >= code.len()`.
            // Source `code` does not overlap the freshly mapped anonymous region.
            unsafe {
                core::ptr::copy_nonoverlapping(code.as_ptr(), page.ptr, code.len());
            }
            // SAFETY: Transition strictly from RW to RX before any execution so
            // pages are never simultaneously writable and executable (W^X).
            decode("mprotect", unsafe {
                syscall6(NR_MPROTECT, addr, len, PROT_READ | PROT_EXEC, 0, 0, 0)
            })?;
            Ok(page)
        }

        /// Invoke the RX-sealed compiled entry function returning a tagged scalar
        /// (`(val << 1) | 1`) or `IRON_DEOPT_SENTINEL` (`0`).
        // UNSAFE-LEDGER: FLN-UL-0733
        #[allow(unsafe_code)]
        fn call_entry_usize(&self, entry_offset: usize) -> Result<usize, IronError> {
            if entry_offset >= self.len {
                return Err(IronError::InvalidProgram(
                    "entry offset outside sealed W^X page".to_owned(),
                ));
            }
            // SAFETY: `self.ptr` was populated by validated Copy-and-Patch x86-64
            // stencils following System V AMD64 calling convention (`extern "C" fn() -> usize`),
            // `entry_offset < self.len`, and the mapping is sealed `PROT_READ | PROT_EXEC`.
            let func: extern "C" fn() -> usize = unsafe {
                let target = self.ptr.add(entry_offset);
                core::mem::transmute::<*const u8, extern "C" fn() -> usize>(target)
            };
            Ok(func())
        }
    }

    impl Drop for WxCodePage {
        // UNSAFE-LEDGER: FLN-UL-0734
        #[allow(unsafe_code)]
        fn drop(&mut self) {
            // SAFETY: `self.ptr` and `self.len` came from our own `mmap` call and
            // are uniquely owned by `self`; no code reference survives past `drop`.
            let _ = unsafe { syscall6(NR_MUNMAP, self.ptr as usize, self.len, 0, 0, 0, 0) };
        }
    }

    pub(super) fn execute_entry_nat(image: &CompiledStencilImage) -> Result<u64, IronError> {
        if image.target != IronTarget::X86_64Linux {
            return Err(IronError::UnsupportedTarget(image.target));
        }
        let page = WxCodePage::alloc_and_seal_rx(&image.code)?;
        let raw = page.call_entry_usize(image.entry_offset)?;
        if raw == IRON_DEOPT_SENTINEL {
            return Err(IronError::DeoptRequired);
        }
        if (raw & 1) == 0 {
            return Err(IronError::InvalidProgram(
                "compiled stencil returned untagged non-sentinel word".to_owned(),
            ));
        }
        Ok((raw >> 1) as u64)
    }
}

pub(crate) fn execute_entry_nat(image: &CompiledStencilImage) -> Result<u64, IronError> {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        linux_x86_64::execute_entry_nat(image)
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        Err(IronError::UnsupportedTarget(image.target))
    }
}
