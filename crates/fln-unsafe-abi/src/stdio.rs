//! The stdio plane: `IO.FS.Handle`, the native `FS.Stream` constructor, and
//! the thread-current standard-stream trio — bead `fln-3gv` slice 5a (design
//! comment 1856), porting `io.cpp:95-160` (handle class, stream globals,
//! get/get_set), `io.cpp:385-418` (`handle_mk`), `io.cpp:516-531` (`is_tty`),
//! `io.cpp:550-556` (`flush`), `io.cpp:661-670` (`put_str`), and
//! `io.cpp:163-260` (the errno decoder) at the pin.
//!
//! Disclosed mechanism deviations, all observable-preserving and each held by
//! the extern rows + the gauntlet's corpus facts:
//!
//! - **The stream constructor is native.** The pin's `lean_stream_of_handle`
//!   is `@[export]`ed LEAN code (`Init/System/IO.lean`, `Stream.ofHandle`)
//!   that `initialize_io` calls into; Marrow's staticlib carries no compiled
//!   Lean, so the six-field `FS.Stream` ctor is built here over native
//!   closures driving the same prims — the Native-Mirror arm (B2) at spike
//!   depth. Compiled code consumes the structure shape, which is identical.
//! - **The process-initial trio seeds lazily.** The pin builds the three
//!   streams eagerly in `initialize_io`; ours materialize on first use,
//!   before any conforming code can observe a stream, so no compiled-code
//!   observable distinguishes the two. SIGPIPE is ignored at that seed —
//!   the pin's disposition (`io.cpp:1654-1656`), installed before any stdio
//!   write our streams can produce.
//! - **Every stream field is live.** `read` and `write` went live in slice
//!   5b over their ported prims; `getLine` in slice 5c over
//!   `prim_handle_get_line` (`io.cpp:635-659`), retiring the last typed
//!   stream-field refusal.
//! - **Thread-current semantics are the pin's exactly**: each thread's
//!   current streams seed from the PROCESS-initial trio, never from the
//!   spawning thread's current set (`MK_THREAD_LOCAL_GET`, io.cpp:115-117),
//!   so a `get_set` on one thread is invisible to every other.
//!
//! Platform posture: Linux (glibc) and macOS (Darwin `libSystem`), matching
//! the loader door (`door.rs`) and the 64-bit little-endian target gate in
//! `lib.rs`. Every platform constant below is MEASURED from each platform's own
//! headers by `tribunal/fixtures/c4/errno_extract.c` rather than transcribed —
//! rerun it to re-derive the table.

use core::ffi::{c_char, c_int, c_void};
use std::sync::OnceLock;

use crate::layout::{LeanExternalClass, LeanObject, LeanSarrayObject};
use crate::{object, rc, tagged};

// ---------------------------------------------------------------- platform

// UNSAFE-LEDGER: FLN-UL-0267
#[allow(unsafe_code)]
unsafe extern "C" {
    /// Process `FILE *` standard stream globals: glibc `stdin`/`stdout`/`stderr`
    /// on Linux, Darwin `libSystem` `__stdinp`/`__stdoutp`/`__stderrp` on macOS.
    #[cfg(target_os = "linux")]
    static stdin: *mut c_void;
    #[cfg(target_os = "linux")]
    static stdout: *mut c_void;
    #[cfg(target_os = "linux")]
    static stderr: *mut c_void;
    #[cfg(target_os = "macos")]
    #[link_name = "__stdinp"]
    static stdin: *mut c_void;
    #[cfg(target_os = "macos")]
    #[link_name = "__stdoutp"]
    static stdout: *mut c_void;
    #[cfg(target_os = "macos")]
    #[link_name = "__stderrp"]
    static stderr: *mut c_void;
    // C's `open` is variadic (the mode is present only with O_CREAT); the
    // pinned nightly's `invalid_runtime_symbol_definitions` denies a fixed
    // three-argument redeclaration of a symbol std itself imports.
    fn open(path: *const c_char, flags: c_int, ...) -> c_int;
    fn fdopen(fd: c_int, mode: *const c_char) -> *mut c_void;
    fn close(fd: c_int) -> c_int;
    fn fwrite(ptr: *const c_void, size: usize, n: usize, f: *mut c_void) -> usize;
    fn fread(ptr: *mut c_void, size: usize, n: usize, f: *mut c_void) -> usize;
    fn feof(f: *mut c_void) -> c_int;
    fn ferror(f: *mut c_void) -> c_int;
    fn clearerr(f: *mut c_void);
    fn flockfile(f: *mut c_void);
    fn funlockfile(f: *mut c_void);
    fn getc_unlocked(f: *mut c_void) -> c_int;
    fn fflush(f: *mut c_void) -> c_int;
    fn fclose(f: *mut c_void) -> c_int;
    fn fileno(f: *mut c_void) -> c_int;
    fn isatty(fd: c_int) -> c_int;
    fn fseek(f: *mut c_void, offset: i64, whence: c_int) -> c_int;
    fn ftello(f: *mut c_void) -> i64;
    fn ftruncate(fd: c_int, length: i64) -> c_int;
    fn flock(fd: c_int, operation: c_int) -> c_int;
    fn strerror(errnum: c_int) -> *const c_char;
    fn signal(signum: c_int, handler: usize) -> usize;
    fn exit(code: c_int) -> !;
    fn backtrace(buf: *mut *mut c_void, size: c_int) -> c_int;
    fn backtrace_symbols(buf: *const *mut c_void, size: c_int) -> *mut *mut c_char;
    fn free(p: *mut c_void);
    /// C11 `_Exit` — what `std::_Exit` is specified as (immediate
    /// termination, no atexit handlers, no stdio flush).
    fn _Exit(code: c_int) -> !;
    /// Thread-local `errno` accessor: glibc `__errno_location` on Linux,
    /// Darwin `libSystem` `__error` on macOS.
    #[cfg(target_os = "linux")]
    fn __errno_location() -> *mut c_int;
    #[cfg(target_os = "macos")]
    #[link_name = "__error"]
    fn __errno_location() -> *mut c_int;
}

// Measured constants (tribunal/fixtures/c4/errno_extract.c on each target's
// native headers: Linux asm-generic x86-64/aarch64 vs Darwin x86-64/arm64).
#[cfg(target_os = "linux")]
mod platform_consts {
    use core::ffi::c_int;

    pub(crate) const EINTR: c_int = 4;
    pub(crate) const ELOOP: c_int = 40;
    pub(crate) const ENAMETOOLONG: c_int = 36;
    pub(crate) const EDESTADDRREQ: c_int = 89;
    pub(crate) const EBADF: c_int = 9;
    pub(crate) const EDOM: c_int = 33;
    pub(crate) const EINVAL: c_int = 22;
    pub(crate) const EILSEQ: c_int = 84;
    pub(crate) const ENOEXEC: c_int = 8;
    pub(crate) const ENOSTR: c_int = 60;
    pub(crate) const ENOTCONN: c_int = 107;
    pub(crate) const ENOTSOCK: c_int = 88;
    pub(crate) const ENOENT: c_int = 2;
    pub(crate) const EACCES: c_int = 13;
    pub(crate) const EROFS: c_int = 30;
    pub(crate) const ECONNABORTED: c_int = 103;
    pub(crate) const EFBIG: c_int = 27;
    pub(crate) const EPERM: c_int = 1;
    pub(crate) const EMFILE: c_int = 24;
    pub(crate) const ENFILE: c_int = 23;
    pub(crate) const ENOSPC: c_int = 28;
    pub(crate) const E2BIG: c_int = 7;
    pub(crate) const EAGAIN: c_int = 11;
    pub(crate) const EMLINK: c_int = 31;
    pub(crate) const EMSGSIZE: c_int = 90;
    pub(crate) const ENOBUFS: c_int = 105;
    pub(crate) const ENOLCK: c_int = 37;
    pub(crate) const ENOMEM: c_int = 12;
    pub(crate) const ENOSR: c_int = 63;
    pub(crate) const EISDIR: c_int = 21;
    pub(crate) const EBADMSG: c_int = 74;
    pub(crate) const ENOTDIR: c_int = 20;
    pub(crate) const ENXIO: c_int = 6;
    pub(crate) const EHOSTUNREACH: c_int = 113;
    pub(crate) const ENETUNREACH: c_int = 101;
    pub(crate) const ECHILD: c_int = 10;
    pub(crate) const ECONNREFUSED: c_int = 111;
    pub(crate) const ENODATA: c_int = 61;
    pub(crate) const ENOMSG: c_int = 42;
    pub(crate) const ESRCH: c_int = 3;
    pub(crate) const EEXIST: c_int = 17;
    pub(crate) const EINPROGRESS: c_int = 115;
    pub(crate) const EISCONN: c_int = 106;
    pub(crate) const EIO: c_int = 5;
    pub(crate) const ENOTEMPTY: c_int = 39;
    pub(crate) const ENOTTY: c_int = 25;
    pub(crate) const ECONNRESET: c_int = 104;
    pub(crate) const EIDRM: c_int = 43;
    pub(crate) const ENETDOWN: c_int = 100;
    pub(crate) const ENETRESET: c_int = 102;
    pub(crate) const ENOLINK: c_int = 67;
    pub(crate) const EPIPE: c_int = 32;
    pub(crate) const EPROTO: c_int = 71;
    pub(crate) const EPROTONOSUPPORT: c_int = 93;
    pub(crate) const EPROTOTYPE: c_int = 91;
    pub(crate) const ETIME: c_int = 62;
    pub(crate) const ETIMEDOUT: c_int = 110;
    pub(crate) const EADDRINUSE: c_int = 98;
    pub(crate) const EBUSY: c_int = 16;
    pub(crate) const EDEADLK: c_int = 35;
    pub(crate) const ETXTBSY: c_int = 26;
    pub(crate) const EADDRNOTAVAIL: c_int = 99;
    pub(crate) const EAFNOSUPPORT: c_int = 97;
    pub(crate) const ENODEV: c_int = 19;
    pub(crate) const ENOPROTOOPT: c_int = 92;
    pub(crate) const ENOSYS: c_int = 38;
    pub(crate) const EOPNOTSUPP: c_int = 95;
    pub(crate) const ERANGE: c_int = 34;
    pub(crate) const ESPIPE: c_int = 29;
    pub(crate) const EXDEV: c_int = 18;
    pub(crate) const EFAULT: c_int = 14;
    pub(super) const O_CREAT: c_int = 0x0040;
    pub(super) const O_TRUNC: c_int = 0x0200;
    pub(super) const O_EXCL: c_int = 0x0080;
    pub(super) const O_APPEND: c_int = 0x0400;
    pub(crate) const O_CLOEXEC: c_int = 0x0008_0000;
}

#[cfg(target_os = "macos")]
mod platform_consts {
    use core::ffi::c_int;

    pub(crate) const EINTR: c_int = 4;
    pub(crate) const ELOOP: c_int = 62;
    pub(crate) const ENAMETOOLONG: c_int = 63;
    pub(crate) const EDESTADDRREQ: c_int = 39;
    pub(crate) const EBADF: c_int = 9;
    pub(crate) const EDOM: c_int = 33;
    pub(crate) const EINVAL: c_int = 22;
    pub(crate) const EILSEQ: c_int = 92;
    pub(crate) const ENOEXEC: c_int = 8;
    pub(crate) const ENOSTR: c_int = 99;
    pub(crate) const ENOTCONN: c_int = 57;
    pub(crate) const ENOTSOCK: c_int = 38;
    pub(crate) const ENOENT: c_int = 2;
    pub(crate) const EACCES: c_int = 13;
    pub(crate) const EROFS: c_int = 30;
    pub(crate) const ECONNABORTED: c_int = 53;
    pub(crate) const EFBIG: c_int = 27;
    pub(crate) const EPERM: c_int = 1;
    pub(crate) const EMFILE: c_int = 24;
    pub(crate) const ENFILE: c_int = 23;
    pub(crate) const ENOSPC: c_int = 28;
    pub(crate) const E2BIG: c_int = 7;
    pub(crate) const EAGAIN: c_int = 35;
    pub(crate) const EMLINK: c_int = 31;
    pub(crate) const EMSGSIZE: c_int = 40;
    pub(crate) const ENOBUFS: c_int = 55;
    pub(crate) const ENOLCK: c_int = 77;
    pub(crate) const ENOMEM: c_int = 12;
    pub(crate) const ENOSR: c_int = 98;
    pub(crate) const EISDIR: c_int = 21;
    pub(crate) const EBADMSG: c_int = 94;
    pub(crate) const ENOTDIR: c_int = 20;
    pub(crate) const ENXIO: c_int = 6;
    pub(crate) const EHOSTUNREACH: c_int = 65;
    pub(crate) const ENETUNREACH: c_int = 51;
    pub(crate) const ECHILD: c_int = 10;
    pub(crate) const ECONNREFUSED: c_int = 61;
    pub(crate) const ENODATA: c_int = 96;
    pub(crate) const ENOMSG: c_int = 91;
    pub(crate) const ESRCH: c_int = 3;
    pub(crate) const EEXIST: c_int = 17;
    pub(crate) const EINPROGRESS: c_int = 36;
    pub(crate) const EISCONN: c_int = 56;
    pub(crate) const EIO: c_int = 5;
    pub(crate) const ENOTEMPTY: c_int = 66;
    pub(crate) const ENOTTY: c_int = 25;
    pub(crate) const ECONNRESET: c_int = 54;
    pub(crate) const EIDRM: c_int = 90;
    pub(crate) const ENETDOWN: c_int = 50;
    pub(crate) const ENETRESET: c_int = 52;
    pub(crate) const ENOLINK: c_int = 97;
    pub(crate) const EPIPE: c_int = 32;
    pub(crate) const EPROTO: c_int = 100;
    pub(crate) const EPROTONOSUPPORT: c_int = 43;
    pub(crate) const EPROTOTYPE: c_int = 41;
    pub(crate) const ETIME: c_int = 101;
    pub(crate) const ETIMEDOUT: c_int = 60;
    pub(crate) const EADDRINUSE: c_int = 48;
    pub(crate) const EBUSY: c_int = 16;
    pub(crate) const EDEADLK: c_int = 11;
    pub(crate) const ETXTBSY: c_int = 26;
    pub(crate) const EADDRNOTAVAIL: c_int = 49;
    pub(crate) const EAFNOSUPPORT: c_int = 47;
    pub(crate) const ENODEV: c_int = 19;
    pub(crate) const ENOPROTOOPT: c_int = 42;
    pub(crate) const ENOSYS: c_int = 78;
    pub(crate) const EOPNOTSUPP: c_int = 102;
    pub(crate) const ERANGE: c_int = 34;
    pub(crate) const ESPIPE: c_int = 29;
    pub(crate) const EXDEV: c_int = 18;
    pub(crate) const EFAULT: c_int = 14;
    pub(super) const O_CREAT: c_int = 0x0200;
    pub(super) const O_TRUNC: c_int = 0x0400;
    pub(super) const O_EXCL: c_int = 0x0800;
    pub(super) const O_APPEND: c_int = 0x0008;
    pub(crate) const O_CLOEXEC: c_int = 0x0100_0000;
}

pub(crate) use self::platform_consts::*;

const O_RDONLY: c_int = 0;
const O_WRONLY: c_int = 1;
const O_RDWR: c_int = 2;
const SIGPIPE: c_int = 13;
const SIG_IGN: usize = 1;
const SEEK_SET: c_int = 0;
const LOCK_SH: c_int = 1;
const LOCK_EX: c_int = 2;
const LOCK_NB: c_int = 4;
const LOCK_UN: c_int = 8;
// EWOULDBLOCK == EAGAIN on both Linux (asm-generic) and Darwin; try_lock keys on it.
const EWOULDBLOCK: c_int = EAGAIN;

pub(crate) fn errno() -> c_int {
    // SAFETY: Linux glibc (`__errno_location`) and macOS libSystem (`__error`)
    // each guarantee a valid, non-null thread-local `c_int` pointer.
    // UNSAFE-LEDGER: FLN-UL-0268
    #[allow(unsafe_code)]
    unsafe {
        *__errno_location()
    }
}

/// Synchronize the process stdout used by native `fwrite` with a host writer
/// which will subsequently publish through the same file descriptor.
///
/// This does not create a native stream, select a thread-local override, or
/// flush unrelated files. Individual Lean writes retain their pinned buffering
/// semantics. A failed flush reports the operating system error without
/// constructing a logical `IO.Result` or retrying an already completed action.
pub(crate) fn flush_native_stdout() -> std::io::Result<()> {
    initialize_io_signals();
    // SAFETY: process stdout (`stdout` on Linux glibc, `__stdoutp` on macOS
    // libSystem) is live for the process lifetime. fflush acquires its FILE
    // lock internally; no borrowed object or raw pointer escapes, and errno is
    // read before another native operation can change it.
    // UNSAFE-LEDGER: FLN-UL-0659
    #[allow(unsafe_code)]
    unsafe {
        if fflush(stdout) == 0 {
            Ok(())
        } else {
            Err(std::io::Error::from_raw_os_error(errno()))
        }
    }
}

// ---------------------------------------------------------------- handle

/// `io_handle_finalizer` (`io.cpp:93-100`): fclose with errors deliberately
/// swallowed — finalizing a handle in an invalid state (broken pipe) must
/// work and not terminate the process; the pin cites Rust's own `File` for
/// the same decision.
// UNSAFE-LEDGER: FLN-UL-0269
#[allow(unsafe_code)]
unsafe extern "C" fn handle_finalize(h: *mut c_void) {
    // SAFETY: `h` is the FILE* this external object owns, closed exactly
    // once here because the object dies exactly once.
    unsafe {
        fclose(h);
    }
}

/// `io_handle_foreach` (`io.cpp:102-103`): no boxed children.
// UNSAFE-LEDGER: FLN-UL-0270
#[allow(unsafe_code)]
unsafe extern "C" fn handle_foreach(_h: *mut c_void, _fn: *mut LeanObject) {}

/// `g_io_handle_external_class` (`io.cpp:1641`), registered once per
/// process, immortal exactly as the pin's.
fn handle_class() -> *mut LeanExternalClass {
    static CLASS: OnceLock<usize> = OnceLock::new();
    *CLASS.get_or_init(|| object::register_external_class(handle_finalize, handle_foreach) as usize)
        as *mut LeanExternalClass
}

/// `io_wrap_handle` (`io.cpp:105-107`): a Handle external object owning the
/// FILE*.
///
/// # Safety
/// `fp` is a live FILE* whose ownership transfers to the object.
// UNSAFE-LEDGER: FLN-UL-0271
#[allow(unsafe_code)]
pub(crate) unsafe fn io_wrap_handle(fp: *mut c_void) -> *mut LeanObject {
    // SAFETY: the registered class outlives every object; fp per contract.
    unsafe { object::alloc_external(handle_class(), fp) }
}

/// `io_get_handle` (`io.cpp:159-161`): the FILE* out of a live Handle.
///
/// # Safety
/// `h` is a live external Handle object.
// UNSAFE-LEDGER: FLN-UL-0272
#[allow(unsafe_code)]
unsafe fn io_get_handle(h: *mut LeanObject) -> *mut c_void {
    // SAFETY: live external per contract.
    unsafe { object::external_fields(h).1 }
}

// ---------------------------------------------------------------- builders

/// An owned Lean string from a Rust str (the pin's `mk_string`).
///
/// # Safety
/// Caller owns the result.
// UNSAFE-LEDGER: FLN-UL-0273
#[allow(unsafe_code)]
pub(crate) unsafe fn mk_string(s: &str) -> *mut LeanObject {
    // SAFETY: byte/char counts are computed from the same str.
    unsafe { object::mk_string_unchecked(s.as_bytes(), s.chars().count()) }
}

/// `lean_io_result_mk_ok` / `_mk_error` (`lean.h:2952-2961`): the EIO
/// result ctors.
///
/// # Safety
/// `a` is consumed; caller owns the result.
// UNSAFE-LEDGER: FLN-UL-0274
#[allow(unsafe_code)]
pub(crate) unsafe fn io_result_mk_ok(a: *mut LeanObject) -> *mut LeanObject {
    // SAFETY: fresh 1-field ctor, slot initialized before escape.
    unsafe {
        let r = object::alloc_ctor(0, 1, 0);
        object::ctor_set(r, 0, a);
        r
    }
}

/// See [`io_result_mk_ok`].
// UNSAFE-LEDGER: FLN-UL-0275
#[allow(unsafe_code)]
pub(crate) unsafe fn io_result_mk_error(e: *mut LeanObject) -> *mut LeanObject {
    // SAFETY: fresh 1-field ctor, slot initialized before escape.
    unsafe {
        let r = object::alloc_ctor(1, 1, 0);
        object::ctor_set(r, 0, e);
        r
    }
}

/// An `IO.Error` ctor of the `(osCode : UInt32) (details : String)` family
/// (generated layout: `lean_alloc_ctor(tag, 1, 4)`, u32 at
/// `sizeof(void*)*1` — IOError.c:998-1009's shape minus the Option slot).
///
/// # Safety
/// `details` is consumed; caller owns the result.
// UNSAFE-LEDGER: FLN-UL-0276
#[allow(unsafe_code)]
pub(crate) unsafe fn err_code_details(
    tag: u8,
    code: u32,
    details: *mut LeanObject,
) -> *mut LeanObject {
    // SAFETY: fresh ctor, every slot initialized before escape.
    unsafe {
        let r = object::alloc_ctor(tag, 1, 4);
        object::ctor_set(r, 0, details);
        object::ctor_set_scalar::<u32>(r, size_of::<usize>(), code);
        r
    }
}

/// The `(filename : Option String) (osCode) (details)` family
/// (IOError.c:768-780 / 998-1009: `lean_alloc_ctor(tag, 2, 4)`, field 0 the
/// Option — `box(0)` none, `ctor(1,1,0)` some — u32 at `sizeof(void*)*2`).
///
/// # Safety
/// `fname_opt` and `details` are consumed; caller owns the result.
// UNSAFE-LEDGER: FLN-UL-0277
#[allow(unsafe_code)]
pub(crate) unsafe fn err_optfile_code_details(
    tag: u8,
    fname_opt: *mut LeanObject,
    code: u32,
    details: *mut LeanObject,
) -> *mut LeanObject {
    // SAFETY: fresh ctor, every slot initialized before escape.
    unsafe {
        let r = object::alloc_ctor(tag, 2, 4);
        object::ctor_set(r, 0, fname_opt);
        object::ctor_set(r, 1, details);
        object::ctor_set_scalar::<u32>(r, 2 * size_of::<usize>(), code);
        r
    }
}

/// The `(filename : String) (osCode) (details)` family (IOError.c:822-833:
/// `lean_alloc_ctor(tag, 2, 4)` with a bare String in field 0).
///
/// # Safety
/// `fname` and `details` are consumed; caller owns the result.
// UNSAFE-LEDGER: FLN-UL-0278
#[allow(unsafe_code)]
pub(crate) unsafe fn err_file_code_details(
    tag: u8,
    fname: *mut LeanObject,
    code: u32,
    details: *mut LeanObject,
) -> *mut LeanObject {
    // SAFETY: fresh ctor, every slot initialized before escape.
    unsafe {
        let r = object::alloc_ctor(tag, 2, 4);
        object::ctor_set(r, 0, fname);
        object::ctor_set(r, 1, details);
        object::ctor_set_scalar::<u32>(r, 2 * size_of::<usize>(), code);
        r
    }
}

/// `Option.some fname` with `fname` duplicated in (the decoder's
/// `inc_ref(fname)` arms), or `Option.none` for a null fname.
///
/// # Safety
/// `fname` is borrowed (may be null); caller owns the result.
// UNSAFE-LEDGER: FLN-UL-0279
#[allow(unsafe_code)]
pub(crate) unsafe fn opt_of_borrowed(fname: *mut LeanObject) -> *mut LeanObject {
    if fname.is_null() {
        return tagged::boxi(0);
    }
    // SAFETY: fname live per contract; the some-cell owns the new token.
    unsafe {
        rc::inc_ref_n(fname, 1);
        let some = object::alloc_ctor(1, 1, 0);
        object::ctor_set(some, 0, fname);
        some
    }
}

// IO.Error ctor tags, in the inductive's declaration order
// (Init/System/IOError.lean:30-140; `interrupted`'s generated tag 10 and
// `eof`'s `box(17)` at IOError.c:822/791 anchor the numbering).
const ERR_ALREADY_EXISTS: u8 = 0;
const ERR_OTHER: u8 = 1;
const ERR_RESOURCE_BUSY: u8 = 2;
const ERR_RESOURCE_VANISHED: u8 = 3;
const ERR_UNSUPPORTED_OPERATION: u8 = 4;
const ERR_HARDWARE_FAULT: u8 = 5;
const ERR_UNSATISFIED_CONSTRAINTS: u8 = 6;
const ERR_ILLEGAL_OPERATION: u8 = 7;
const ERR_PROTOCOL: u8 = 8;
const ERR_TIME_EXPIRED: u8 = 9;
const ERR_INTERRUPTED: u8 = 10;
pub(crate) const ERR_NO_FILE_OR_DIRECTORY: u8 = 11;
const ERR_INVALID_ARGUMENT: u8 = 12;
const ERR_PERMISSION_DENIED: u8 = 13;
const ERR_RESOURCE_EXHAUSTED: u8 = 14;
const ERR_INAPPROPRIATE_TYPE: u8 = 15;
const ERR_NO_SUCH_THING: u8 = 16;
// (unexpectedEof is box(17) and userError tag 18; neither is built here —
// eof belongs to the read prims and userError to mk_io_user_error's slice.)

/// `lean_decode_io_error` (`io.cpp:161-260`), arm-for-arm: errno plus an
/// optional filename to the pin's exact `IO.Error` variant, with the ctors
/// built natively (the pin's `lean_mk_io_error_*` helpers are Lean-compiled
/// and absent from a staticlib link; their generated bodies are the layout
/// authority cited on each builder above).
///
/// # Safety
/// `fname` is borrowed and may be null exactly where the pin's
/// `lean_assert`s permit; caller owns the result.
// UNSAFE-LEDGER: FLN-UL-0280
#[allow(unsafe_code)]
pub(crate) unsafe fn decode_io_error(errnum: c_int, fname: *mut LeanObject) -> *mut LeanObject {
    // SAFETY: strerror returns a static/thread buffer; read before any
    // other libc call on this thread can clobber it.
    let details = unsafe {
        let p = strerror(errnum);
        let mut n = 0usize;
        while *p.add(n) != 0 {
            n += 1;
        }
        let bytes = core::slice::from_raw_parts(p.cast::<u8>(), n);
        mk_string(&String::from_utf8_lossy(bytes))
    };
    let code = errnum as u32;
    // SAFETY: every builder consumes its freshly built arguments.
    unsafe {
        match errnum {
            EINTR => {
                debug_assert!(!fname.is_null());
                rc::inc_ref_n(fname, 1);
                err_file_code_details(ERR_INTERRUPTED, fname, code, details)
            }
            ELOOP | ENAMETOOLONG | EDESTADDRREQ | EBADF | EDOM | EINVAL | EILSEQ | ENOEXEC
            | ENOSTR | ENOTCONN | ENOTSOCK => err_optfile_code_details(
                ERR_INVALID_ARGUMENT,
                opt_of_borrowed(fname),
                code,
                details,
            ),
            ENOENT => {
                debug_assert!(!fname.is_null());
                rc::inc_ref_n(fname, 1);
                err_file_code_details(ERR_NO_FILE_OR_DIRECTORY, fname, code, details)
            }
            EACCES | EROFS | ECONNABORTED | EFBIG | EPERM => err_optfile_code_details(
                ERR_PERMISSION_DENIED,
                opt_of_borrowed(fname),
                code,
                details,
            ),
            EMFILE | ENFILE | ENOSPC | E2BIG | EAGAIN | EMLINK | EMSGSIZE | ENOBUFS | ENOLCK
            | ENOMEM | ENOSR => err_optfile_code_details(
                ERR_RESOURCE_EXHAUSTED,
                opt_of_borrowed(fname),
                code,
                details,
            ),
            EISDIR | EBADMSG | ENOTDIR => err_optfile_code_details(
                ERR_INAPPROPRIATE_TYPE,
                opt_of_borrowed(fname),
                code,
                details,
            ),
            ENXIO | EHOSTUNREACH | ENETUNREACH | ECHILD | ECONNREFUSED | ENODATA | ENOMSG
            | ESRCH => {
                err_optfile_code_details(ERR_NO_SUCH_THING, opt_of_borrowed(fname), code, details)
            }
            EEXIST | EINPROGRESS | EISCONN => {
                err_optfile_code_details(ERR_ALREADY_EXISTS, opt_of_borrowed(fname), code, details)
            }
            EIO => err_code_details(ERR_HARDWARE_FAULT, code, details),
            ENOTEMPTY => err_code_details(ERR_UNSATISFIED_CONSTRAINTS, code, details),
            ENOTTY => err_code_details(ERR_ILLEGAL_OPERATION, code, details),
            ECONNRESET | EIDRM | ENETDOWN | ENETRESET | ENOLINK | EPIPE => {
                err_code_details(ERR_RESOURCE_VANISHED, code, details)
            }
            EPROTO | EPROTONOSUPPORT | EPROTOTYPE => err_code_details(ERR_PROTOCOL, code, details),
            ETIME | ETIMEDOUT => err_code_details(ERR_TIME_EXPIRED, code, details),
            EADDRINUSE | EBUSY | EDEADLK | ETXTBSY => {
                err_code_details(ERR_RESOURCE_BUSY, code, details)
            }
            EADDRNOTAVAIL | EAFNOSUPPORT | ENODEV | ENOPROTOOPT | ENOSYS | EOPNOTSUPP | ERANGE
            | ESPIPE | EXDEV => err_code_details(ERR_UNSUPPORTED_OPERATION, code, details),
            // The pin writes `case EFAULT: default:` — one arm, named then
            // open (io.cpp:258-260).
            EFAULT => err_code_details(ERR_OTHER, code, details),
            _ => err_code_details(ERR_OTHER, code, details),
        }
    }
}

/// `mk_embedded_nul_error` (`io.cpp:366-369`, the global helper `handle_mk`
/// and the fs family share): a string whose byte size disagrees with its
/// C-string length carries an embedded NUL; the pin refuses it as
/// `invalidArgument` before touching the filesystem. Slice 6a corrected the
/// details text to the pin's exact "string contains NUL bytes" (the first
/// version paraphrased it, a divergence in the observable details string).
///
/// # Safety
/// `fname` is borrowed and live; caller owns the result.
// UNSAFE-LEDGER: FLN-UL-0281
#[allow(unsafe_code)]
pub(crate) unsafe fn mk_embedded_nul_error(fname: *mut LeanObject) -> *mut LeanObject {
    // SAFETY: fresh objects; the option cell duplicates fname.
    unsafe {
        let details = mk_string("string contains NUL bytes");
        io_result_mk_error(err_optfile_code_details(
            ERR_INVALID_ARGUMENT,
            opt_of_borrowed(fname),
            EINVAL as u32,
            details,
        ))
    }
}

// ------------------------------------------------------- the pretty-printer

/// `String.decapitalize`'s observable (`Init/Data/String/Modify.lean:264-265`
/// over `Char.toLower`, `Init/Data/Char/Basic.lean:156-160`): `toLower` moves
/// only `'A'..'Z'`, so the first BYTE decides — an ASCII upper first byte
/// gains 32, and any other first char (including every multi-byte one) is
/// untouched. Byte length, char count and UTF-8 validity are all preserved.
fn down_case_first(s: String) -> String {
    let mut bytes = s.into_bytes();
    if let Some(b) = bytes.first_mut()
        && b.is_ascii_uppercase()
    {
        *b += b'a' - b'A';
    }
    String::from_utf8(bytes).expect("an ASCII case flip preserves UTF-8")
}

/// `IO.Error.fopenErrorToString` (`Init/System/IOError.lean:264-266`).
fn fopen_error_to_string(gist: &str, fname: &str, code: u32, details: Option<&str>) -> String {
    match details {
        Some(d) => format!(
            "{} (error code: {code}, {})\n  file: {fname}",
            down_case_first(gist.to_owned()),
            down_case_first(d.to_owned())
        ),
        None => format!(
            "{} (error code: {code})\n  file: {fname}",
            down_case_first(gist.to_owned())
        ),
    }
}

/// `IO.Error.otherErrorToString` (`Init/System/IOError.lean:268-270`).
fn other_error_to_string(gist: &str, code: u32, details: Option<&str>) -> String {
    match details {
        Some(d) => format!(
            "{} (error code: {code}, {})",
            down_case_first(gist.to_owned()),
            down_case_first(d.to_owned())
        ),
        None => format!("{} (error code: {code})", down_case_first(gist.to_owned())),
    }
}

/// A live string's content bytes as UTF-8 (the salient `m_size - 1` bytes,
/// the terminator dropped). Lossy decode so a hostile object cannot panic
/// this path (FL-INV-07); a well-formed string is valid UTF-8 by the string
/// law, for which lossy is the identity.
///
/// # Safety
/// `s` is a borrowed live string.
// UNSAFE-LEDGER: FLN-UL-0411
#[allow(unsafe_code)]
unsafe fn string_content(s: *mut LeanObject) -> String {
    // SAFETY: string fields read within the live object.
    unsafe {
        let (m_size, _, _, bytes) = object::string_fields(s);
        String::from_utf8_lossy(&bytes[..m_size - 1]).into_owned()
    }
}

/// `lean_io_error_to_string` — the pin's Lean-compiled `IO.Error.toString`
/// (`Init/System/IOError.lean:271-298`; generated dispatch at
/// IOError.c:1409-1695), arm-for-arm over the ctor tags this module's
/// builders write. The gist table, the details-dropping arms (hardwareFault,
/// unsatisfiedConstraints, noFileOrDirectory), permissionDenied's
/// details-as-gist shape, and `userError` answering its OWN msg object
/// (inc field, dec ctor — the generated default arm exactly) are each the
/// pin's. One disclosed mechanism deviation: the pin's `unexpectedEof` arm
/// answers a persistent constant string ("end of file", IOError.c closed__15)
/// where ours allocates a fresh exclusive one — identical bytes, and no
/// value-semantics observable distinguishes them (a mutation of the pin's
/// copies it; a mutation of ours reuses it; both yield the same string).
///
/// # Safety
/// `err` is a consumed live `IO.Error` (or `box(17)`); caller owns the
/// resulting string.
// UNSAFE-LEDGER: FLN-UL-0412
#[allow(unsafe_code)]
pub(crate) unsafe fn error_to_string(err: *mut LeanObject) -> *mut LeanObject {
    // SAFETY: tag-directed field reads within the live object; the argument
    // is settled exactly once on every arm.
    unsafe {
        let tag = if tagged::is_scalar(err) {
            tagged::unbox(err) as u8
        } else {
            (&raw const (*err).m_tag).read()
        };
        // unexpectedEof carries no fields and arrives boxed; nothing to settle.
        if tag == 17 {
            debug_assert!(tagged::is_scalar(err), "unexpectedEof is box(17)");
            return mk_string("end of file");
        }
        // userError: answer the msg object itself, the generated default arm.
        if tag == 18 {
            let msg = object::ctor_get(err, 0);
            rc::inc_ref_n(msg, 1);
            rc::dec_ref(err);
            return msg;
        }
        // The gist for each remaining arm, with which fields it carries and
        // whether details print (Init/System/IOError.lean:271-298).
        let (gist, has_fname_slot, fname_is_bare, details_print) = match tag {
            ERR_ALREADY_EXISTS => ("already exists", true, false, true),
            ERR_OTHER => ("", false, false, false), // gist = details (1 obj field)
            ERR_RESOURCE_BUSY => ("resource busy", false, false, true),
            ERR_RESOURCE_VANISHED => ("resource vanished", false, false, true),
            ERR_UNSUPPORTED_OPERATION => ("unsupported operation", false, false, true),
            ERR_HARDWARE_FAULT => ("hardware fault", false, false, false),
            ERR_UNSATISFIED_CONSTRAINTS => ("directory not empty", false, false, false),
            ERR_ILLEGAL_OPERATION => ("illegal operation", false, false, true),
            ERR_PROTOCOL => ("protocol error", false, false, true),
            ERR_TIME_EXPIRED => ("time expired", false, false, true),
            ERR_INTERRUPTED => ("interrupted system call", true, true, true),
            ERR_NO_FILE_OR_DIRECTORY => ("no such file or directory", true, true, false),
            ERR_INVALID_ARGUMENT => ("invalid argument", true, false, true),
            ERR_PERMISSION_DENIED => ("", true, false, false), // gist = details
            ERR_RESOURCE_EXHAUSTED => ("resource exhausted", true, false, true),
            ERR_INAPPROPRIATE_TYPE => ("inappropriate type", true, false, true),
            ERR_NO_SUCH_THING => ("no such thing", true, false, true),
            _ => unreachable!("IO.Error carries tags 0-18 only"),
        };
        let out = if tag == ERR_OTHER {
            // otherError (osCode, details): 1 obj field, details AS the gist.
            let details = string_content(object::ctor_get(err, 0));
            let code = object::ctor_get_scalar::<u32>(err, size_of::<usize>());
            other_error_to_string(&details, code, None)
        } else if !has_fname_slot {
            // The (osCode, details) family: 1 obj field.
            let details = string_content(object::ctor_get(err, 0));
            let code = object::ctor_get_scalar::<u32>(err, size_of::<usize>());
            other_error_to_string(gist, code, details_print.then_some(details.as_str()))
        } else {
            // The 2-obj-field families: fname (bare or Option) then details.
            let code = object::ctor_get_scalar::<u32>(err, 2 * size_of::<usize>());
            let details = string_content(object::ctor_get(err, 1));
            let gist_s: &str = if tag == ERR_PERMISSION_DENIED {
                &details
            } else {
                gist
            };
            let details_opt = details_print.then_some(details.as_str());
            let f0 = object::ctor_get(err, 0);
            if fname_is_bare {
                let fname = string_content(f0);
                fopen_error_to_string(gist_s, &fname, code, details_opt)
            } else if tagged::is_scalar(f0) {
                other_error_to_string(gist_s, code, details_opt)
            } else {
                let fname = string_content(object::ctor_get(f0, 0));
                fopen_error_to_string(gist_s, &fname, code, details_opt)
            }
        };
        rc::dec_ref(err);
        mk_string(&out)
    }
}

/// `lean_io_result_show_error`'s core (`io.cpp:61-67`): the error read from
/// the borrowed result (tag 1, field 0), duplicated into the owned
/// `error_to_string` call, and `"uncaught exception: " + msg + '\n'` written
/// to `sink` in one call. The pin writes `std::cerr << … << std::endl` —
/// newline plus flush on fd 2 — so the export below hands this the process
/// stderr and flushes; the seam exists so the native cell can bind the exact
/// bytes without stealing the test harness's stderr.
///
/// # Safety
/// `r` is a borrowed live error-arm IO result.
// UNSAFE-LEDGER: FLN-UL-0413
#[allow(unsafe_code)]
pub(crate) unsafe fn io_result_show_error_core(r: *mut LeanObject, sink: &mut dyn std::io::Write) {
    // SAFETY: result field read within the live object; the duplicated
    // error token is consumed by error_to_string; the string is settled.
    unsafe {
        debug_assert_eq!((&raw const (*r).m_tag).read(), 1, "error-arm result");
        let err = object::ctor_get(r, 0);
        rc::inc_ref_n(err, 1);
        let s = error_to_string(err);
        let (m_size, _, _, bytes) = object::string_fields(s);
        let mut out = Vec::with_capacity(m_size + 21);
        out.extend_from_slice(b"uncaught exception: ");
        out.extend_from_slice(&bytes[..m_size - 1]);
        out.push(b'\n');
        let _ = sink.write_all(&out);
        let _ = sink.flush();
        rc::dec_ref(s);
    }
}

/// `panic_eprintln`'s NON-FATAL arm (`object.cpp:130-137`): the message
/// routes through the THREAD-CURRENT stderr stream as ONE putStr of
/// `msg ++ "\n"` — `IO.eprintln`'s exact shape (`eprintln = eprint
/// (s.push '\n')`, Init/System/IO.lean:1291-1292, a single application).
/// Any closure putStr field is carried: this module's own native closure
/// takes the direct-prim fast path, and a FOREIGN closure is APPLIED
/// exactly as the pin's io_eprintln does — the apply tail's landing retired
/// the 8d fallback (fln-3gv slice 8g). The residual false arm is only a
/// MALFORMED stream whose putStr is not a closure at all (FL-INV-07). The pin
/// asserts the putStr result ok and drops it (`lean_assert` is a release
/// no-op); the result is settled unchecked here identically. Non-UTF8
/// message bytes recover lossily exactly as the pin's
/// `lean_mk_string_from_bytes`.
// UNSAFE-LEDGER: FLN-UL-0423
#[allow(unsafe_code)]
pub(crate) fn panic_message_via_stream(msg: &[u8]) -> bool {
    if crate::handle::stdout_capture::diagnostic_if_captured(msg) {
        return true;
    }
    // SAFETY: the duplicated stream is settled; field reads stay within
    // live objects; the handle is borrowed from the closure's fixed slot
    // for the duration of one prim call.
    unsafe {
        let stream = get_stderr();
        let f = object::ctor_get(stream, 4);
        let mut carried = false;
        if !tagged::is_scalar(f) && (&raw const (*f).m_tag).read() == crate::contract::TAG_CLOSURE {
            let mut line = String::from_utf8_lossy(msg).into_owned();
            line.push('\n');
            let (fun, _, nfixed, args) = object::closure_fields(f);
            if fun == stream_put_str_fn as *mut c_void && nfixed == 1 {
                // The native fast path: this module's own closure over a
                // handle, driven without the apply hop it would take anyway.
                let h = *args;
                let s = mk_string(&line);
                let r = prim_handle_put_str(h, s);
                rc::dec_ref(s);
                rc::dec_ref(r);
            } else {
                // A FOREIGN closure: apply it exactly as the pin's
                // io_eprintln does — putStr(msg ++ "\n") then the world.
                // This retires the 8d fallback the moment the apply tail
                // landed; the result is settled unchecked as the pin's
                // lean_assert(ok) release no-op is.
                rc::inc_ref_n(f, 1);
                let s = mk_string(&line);
                let r = crate::export::export_lean_apply_2(f, s, tagged::boxi(0));
                if !tagged::is_scalar(r) {
                    rc::dec_ref(r);
                }
            }
            carried = true;
        }
        rc::dec_ref(stream);
        carried
    }
}

/// `print_backtrace`'s capture half (`object.cpp:143-165`): glibc
/// backtrace(3) over a 100-frame buffer, symbolized, each line answered to
/// the caller for routing through the panic arm chooser; the 100-frame
/// truncation sentinel "..." is the pin's own. The pin additionally filters
/// lines through the Lean-compiled `lean_demangle_bt_line_cstr` unless
/// LEAN_BACKTRACE_RAW — ours emits the raw symbolized lines always, a
/// DISCLOSED format divergence subsumed by the larger one: backtrace line
/// CONTENT is address-dependent and differs even between the pin's own
/// runs, so only the block's STRUCTURE (header, env gates, per-line stream
/// routing) is cross-runtime bindable, and the corpus binds exactly that.
// UNSAFE-LEDGER: FLN-UL-0531
#[allow(unsafe_code)]
pub(crate) fn backtrace_lines() -> Vec<Vec<u8>> {
    // SAFETY: fixed-size frame buffer; symbols is a malloc'd array of
    // NUL-terminated lines freed once after copying, per man backtrace.
    unsafe {
        let mut buf = [core::ptr::null_mut::<c_void>(); 100];
        let n = backtrace(buf.as_mut_ptr(), 100);
        let symbols = backtrace_symbols(buf.as_ptr(), n);
        let mut out = Vec::new();
        if symbols.is_null() {
            return out;
        }
        for i in 0..n as usize {
            let p = *symbols.add(i);
            let mut len = 0usize;
            while *p.add(len) != 0 {
                len += 1;
            }
            out.push(core::slice::from_raw_parts(p.cast::<u8>(), len).to_vec());
        }
        free(symbols.cast::<c_void>());
        if n as usize == 100 {
            out.push(b"...".to_vec());
        }
        out
    }
}

/// `lean_io_exit` (`io.cpp:1594-1596`): `exit(code)` — atexit handlers run
/// and C stdio flushes, which is the entire observable split from
/// `force_exit` and is bound cross-runtime by the gauntlet's exit-parity
/// modes.
// UNSAFE-LEDGER: FLN-UL-0417
#[allow(unsafe_code)]
pub(crate) fn io_exit(code: u8) -> ! {
    // SAFETY: process termination; nothing to settle.
    unsafe { exit(c_int::from(code)) }
}

/// `lean_io_force_exit` (`io.cpp:1598-1600`): `std::_Exit(code)` —
/// immediate, no handlers, no flush.
// UNSAFE-LEDGER: FLN-UL-0418
#[allow(unsafe_code)]
pub(crate) fn io_force_exit(code: u8) -> ! {
    // SAFETY: process termination; nothing to settle.
    unsafe { _Exit(c_int::from(code)) }
}

// ---------------------------------------------------------------- prims

/// `lean_io_prim_handle_mk` (`io.cpp:385-418`), arm-for-arm: mode 0-4 to
/// open(2) flags with `O_CLOEXEC`, the embedded-NUL refusal, `open` then
/// `fdopen` under the matching stdio mode string.
///
/// # Safety
/// `filename` is a borrowed live string; caller owns the io_result.
// UNSAFE-LEDGER: FLN-UL-0282
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_handle_mk(filename: *mut LeanObject, mode: u8) -> *mut LeanObject {
    let flags = O_CLOEXEC
        | match mode {
            0 => O_RDONLY,
            1 => O_WRONLY | O_CREAT | O_TRUNC,
            2 => O_WRONLY | O_CREAT | O_TRUNC | O_EXCL,
            3 => O_RDWR,
            _ => O_WRONLY | O_CREAT | O_APPEND,
        };
    // SAFETY: string fields read within the live object; the copied bytes
    // are NUL-terminated by the string law.
    unsafe {
        let (m_size, _, _, bytes) = object::string_fields(filename);
        let nul_at = bytes.iter().position(|&b| b == 0).unwrap_or(m_size);
        if nul_at != m_size - 1 {
            return mk_embedded_nul_error(filename);
        }
        let fd = open(bytes.as_ptr().cast::<c_char>(), flags, 0o666);
        if fd == -1 {
            return io_result_mk_error(decode_io_error(errno(), filename));
        }
        let fp_mode: &[u8] = match mode {
            0 => b"r\0",
            1 | 2 => b"w\0",
            3 => b"r+\0",
            _ => b"a\0",
        };
        let fp = fdopen(fd, fp_mode.as_ptr().cast::<c_char>());
        let code = if fp.is_null() { errno() } else { 0 };
        finish_handle_open(fd, fp, code, filename)
    }
}

/// Settle the descriptor returned by open after fdopen. A failed fdopen has
/// not taken ownership of fd; close it before allocating the captured error.
/// File creation/truncation may already have happened and is not rolled back.
///
/// # Safety
/// `fd` is owned after successful open; `file` is either null or the FILE
/// that has taken ownership of that exact descriptor. `filename` is borrowed
/// canonical String and `code` is errno captured immediately after failure.
// UNSAFE-LEDGER: FLN-UL-0628
#[allow(unsafe_code)]
pub(crate) unsafe fn finish_handle_open(
    fd: c_int,
    file: *mut c_void,
    code: c_int,
    filename: *mut LeanObject,
) -> *mut LeanObject {
    // SAFETY: successful fdopen transfers fd to FILE and its Handle finalizer;
    // otherwise this is the unique descriptor owner. On Linux close settles
    // the descriptor even on EINTR; retrying could close a reused descriptor.
    unsafe {
        if file.is_null() {
            close(fd);
            io_result_mk_error(decode_io_error(code, filename))
        } else {
            io_result_mk_ok(io_wrap_handle(file))
        }
    }
}

/// Recognize exactly the native FILE-owning Handle class, never an arbitrary
/// external object or a logical Unit constructor.
///
/// # Safety
/// `handle` is a scalar or a live membrane object, borrowed for this call.
// UNSAFE-LEDGER: FLN-UL-0629
#[allow(unsafe_code)]
pub(crate) unsafe fn is_native_file_handle(handle: *mut LeanObject) -> bool {
    // SAFETY: category check precedes external fields; the class is immutable
    // and the owning live Obj keeps its nonnull FILE alive throughout.
    unsafe {
        if handle.is_null()
            || tagged::is_scalar(handle)
            || rc::read_header(handle).tag != crate::contract::TAG_EXTERNAL
        {
            return false;
        }
        let (class, file) = object::external_fields(handle);
        class == handle_class() && !file.is_null()
    }
}

/// Direct checked Handle.putStr, sharing the exact byte effect and error
/// transport policy with the reviewed stdout callback.
///
/// # Safety
/// `handle` is scalar or a live object, `text` a canonical live String. Both
/// are borrowed. A returned native IO.Result owns one reference.
// UNSAFE-LEDGER: FLN-UL-0630
#[allow(unsafe_code)]
pub(crate) unsafe fn checked_handle_put_str(
    handle: *mut LeanObject,
    text: *mut LeanObject,
) -> Result<Option<(*mut LeanObject, usize)>, (c_int, usize)> {
    // SAFETY: the class check precedes the primitive. Shared completion rejects
    // filename-dependent decoder arms while preserving the completed count.
    unsafe {
        if !is_native_file_handle(handle) {
            return Ok(None);
        }
        checked_put_str_result(handle_put_str_status(handle, text)).map(Some)
    }
}

/// `lean_io_prim_handle_put_str` (`io.cpp:661-670`): fwrite of the string's
/// bytes sans NUL; a short write decodes errno.
///
/// # Safety
/// `h` and `s` are borrowed and live; caller owns the io_result.
// UNSAFE-LEDGER: FLN-UL-0283
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_handle_put_str(
    h: *mut LeanObject,
    s: *mut LeanObject,
) -> *mut LeanObject {
    // SAFETY: live objects per contract. This exported ABI entry retains
    // the pin's filename precondition on its error decoder; safe Golem
    // callers use checked_stream_put_str below instead.
    unsafe {
        match handle_put_str_status(h, s) {
            Ok(_) => io_result_mk_ok(tagged::boxi(0)),
            Err((code, _)) => io_result_mk_error(decode_io_error(code, core::ptr::null_mut())),
        }
    }
}

/// Recognize the complete native stream_of_handle carrier before core may
/// assign private callable types to its fields. In particular a Golem-shell
/// TLS override must never reach ordinary Apply under those private types.
///
/// # Safety
/// `stream` is a scalar or live membrane object; all observations are borrowed.
// UNSAFE-LEDGER: FLN-UL-0625
#[allow(unsafe_code)]
pub(crate) unsafe fn is_native_handle_stream(stream: *mut LeanObject) -> bool {
    if stream.is_null() || tagged::is_scalar(stream) {
        return false;
    }
    // SAFETY: the exact constructor tag/slot count/extent precedes all field
    // reads. Each live closure is checked for exact pointer/arity/fixed count
    // before capture access, then for the owned Handle class and live FILE.
    unsafe {
        let header = rc::read_header(stream);
        if header.tag != 0
            || header.other != 6
            || usize::from(header.cs_sz) != size_of::<LeanObject>() + 6 * size_of::<usize>()
        {
            return false;
        }
        let methods = [
            (stream_flush_fn as *const (), 2),
            (stream_read_fn as *const (), 3),
            (stream_write_fn as *const (), 3),
            (stream_get_line_fn as *const (), 2),
            (stream_put_str_fn as *const (), 3),
            (stream_is_tty_fn as *const (), 2),
        ];
        let mut shared_handle = None;
        for (index, (expected_target, expected_arity)) in methods.into_iter().enumerate() {
            let callback = object::ctor_get(stream, index);
            if callback.is_null()
                || tagged::is_scalar(callback)
                || rc::read_header(callback).tag != crate::contract::TAG_CLOSURE
            {
                return false;
            }
            let (target, arity, fixed, captures) = object::closure_fields(callback);
            if target != expected_target.cast_mut().cast::<c_void>()
                || arity != expected_arity
                || fixed != 1
            {
                return false;
            }
            let handle = captures.read();
            if handle.is_null()
                || tagged::is_scalar(handle)
                || rc::read_header(handle).tag != crate::contract::TAG_EXTERNAL
            {
                return false;
            }
            let (class, file) = object::external_fields(handle);
            if class != handle_class() || file.is_null() {
                return false;
            }
            if shared_handle.is_some_and(|expected| expected != handle) {
                return false;
            }
            shared_handle = Some(handle);
        }
        true
    }
}

/// Inspect only the native callback installed in field 4 by stream_of_handle.
/// No function pointer is invoked or exposed outside the membrane.
///
/// # Safety
/// `closure` is either a scalar or a live membrane object. The returned
/// Handle is borrowed from that live closure and must not outlive it.
// UNSAFE-LEDGER: FLN-UL-0619
#[allow(unsafe_code)]
pub(crate) unsafe fn stream_put_str_handle(closure: *mut LeanObject) -> Option<*mut LeanObject> {
    if closure.is_null() || tagged::is_scalar(closure) {
        return None;
    }
    // SAFETY: each category is checked before reading its fields. A live
    // closure owns every capture; the exact fixed count bounds the read.
    unsafe {
        if rc::read_header(closure).tag != crate::contract::TAG_CLOSURE {
            return None;
        }
        let (target, arity, fixed, captures) = object::closure_fields(closure);
        if target != stream_put_str_fn as *const () as *mut c_void || arity != 3 || fixed != 1 {
            return None;
        }
        let handle = captures.read();
        if handle.is_null()
            || tagged::is_scalar(handle)
            || rc::read_header(handle).tag != crate::contract::TAG_EXTERNAL
        {
            return None;
        }
        let (class, file) = object::external_fields(handle);
        if class != handle_class() || file.is_null() {
            return None;
        }
        Some(handle)
    }
}

/// Borrow the Handle captured by exactly stream_of_handle's getLine method.
/// No caller-supplied function pointer is executed.
///
/// # Safety
/// `closure` is a scalar or live object. The returned Handle cannot outlive it.
// UNSAFE-LEDGER: FLN-UL-0647
#[allow(unsafe_code)]
pub(crate) unsafe fn stream_get_line_handle(closure: *mut LeanObject) -> Option<*mut LeanObject> {
    if closure.is_null() || tagged::is_scalar(closure) {
        return None;
    }
    // SAFETY: tag precedes closure fields; exact arity/fixed count precedes
    // the sole capture read; the external class is checked before its FILE.
    unsafe {
        if rc::read_header(closure).tag != crate::contract::TAG_CLOSURE {
            return None;
        }
        let (target, arity, fixed, captures) = object::closure_fields(closure);
        if target != stream_get_line_fn as *const () as *mut c_void || arity != 2 || fixed != 1 {
            return None;
        }
        let handle = captures.read();
        is_native_file_handle(handle).then_some(handle)
    }
}

/// Shared putStr write, with errno captured immediately after fwrite.
///
/// # Safety
/// `handle` is a borrowed live Handle and `text` a borrowed canonical String.
// UNSAFE-LEDGER: FLN-UL-0620
#[allow(unsafe_code)]
unsafe fn handle_put_str_status(
    handle: *mut LeanObject,
    text: *mut LeanObject,
) -> Result<usize, (c_int, usize)> {
    // SAFETY: the Handle owns the live FILE; canonical String has a trailing
    // NUL and at least one byte, and fwrite reads only the content bytes.
    unsafe {
        let file = io_get_handle(handle);
        let (size, _, _, bytes) = object::string_fields(text);
        let size = size - 1;
        let written = fwrite(bytes.as_ptr().cast::<c_void>(), 1, size, file);
        if written == size {
            Ok(written)
        } else {
            Err((errno(), written))
        }
    }
}

/// Bounded native stream callback. Ok(None) rejects an unsupported callback
/// before effects. Err preserves errno and fwrite-reported bytes after a
/// short write whose error requires an unavailable filename.
///
/// # Safety
/// `closure` is a scalar or live object; `text` is a canonical live String.
/// Both are borrowed. Ok(Some((result, written))) carries one owned native
/// IO.Result reference and the byte count reported by fwrite.
// UNSAFE-LEDGER: FLN-UL-0621
#[allow(unsafe_code)]
pub(crate) unsafe fn checked_stream_put_str(
    closure: *mut LeanObject,
    text: *mut LeanObject,
) -> Result<Option<(*mut LeanObject, usize)>, (c_int, usize)> {
    // SAFETY: stream_put_str_handle checks the exact target, arity, capture
    // count, Handle class and nonnull FILE before the shared primitive.
    unsafe {
        let Some(handle) = stream_put_str_handle(closure) else {
            return Ok(None);
        };
        checked_put_str_result(handle_put_str_status(handle, text)).map(Some)
    }
}

/// Complete the bounded write without entering an error-decoder arm that
/// requires an unavailable filename. Success carries one owned native result.
/// Failure preserves errno and the byte count reported by the completed write;
/// it does not assert that no output was emitted or can be rolled back.
pub(crate) fn checked_put_str_result(
    status: Result<usize, (c_int, usize)>,
) -> Result<(*mut LeanObject, usize), (c_int, usize)> {
    // SAFETY: both constructors create fresh owned results. EINTR and ENOENT
    // are rejected before decode_io_error; every remaining errno permits a
    // null filename by the pinned decoder's arm preconditions.
    // UNSAFE-LEDGER: FLN-UL-0624
    #[allow(unsafe_code)]
    unsafe {
        match status {
            Ok(written) => Ok((io_result_mk_ok(tagged::boxi(0)), written)),
            Err(failure @ (EINTR | ENOENT, _)) => Err(failure),
            Err((code, written)) => Ok((
                io_result_mk_error(decode_io_error(code, core::ptr::null_mut())),
                written,
            )),
        }
    }
}

/// `lean_io_prim_handle_read` (`io.cpp:584-607`), arm-for-arm: the
/// overflow pre-check decodes ENOMEM; a zero-byte read answers ok before
/// touching fread (the pin cites lean4#12138); any positive read answers its
/// partial buffer without clearing flags; zero at EOF clears the flag and
/// answers an empty buffer; otherwise errno is decoded after buffer release.
///
/// # Safety
/// `h` is borrowed and live; caller owns the io_result.
// UNSAFE-LEDGER: FLN-UL-0314
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_handle_read(h: *mut LeanObject, nbytes: usize) -> *mut LeanObject {
    if nbytes
        .checked_add(size_of::<crate::layout::LeanSarrayObject>())
        .is_none()
    {
        // SAFETY: fresh error objects only.
        unsafe {
            return io_result_mk_error(decode_io_error(ENOMEM, core::ptr::null_mut()));
        }
    }
    // SAFETY: the sarray is freshly allocated with capacity nbytes; fread
    // writes at most that many bytes into its data base; m_size is set to
    // exactly the bytes written before the object escapes.
    unsafe {
        let fp = io_get_handle(h);
        let res = object::alloc_sarray(1, 0, nbytes);
        if nbytes == 0 {
            return io_result_mk_ok(res);
        }
        let (_, _, _, data) = object::sarray_fields(res);
        let n = fread(data.cast::<c_void>(), 1, nbytes, fp);
        if n > 0 {
            (&raw mut (*res.cast::<crate::layout::LeanSarrayObject>()).m_size).write(n);
            io_result_mk_ok(res)
        } else if feof(fp) != 0 {
            clearerr(fp);
            io_result_mk_ok(res)
        } else {
            rc::dec_ref(res);
            io_result_mk_error(decode_io_error(errno(), core::ptr::null_mut()))
        }
    }
}

/// `lean_io_prim_handle_write` (`io.cpp:609-618`): fwrite of the byte
/// array's salient bytes; a short write decodes errno.
///
/// # Safety
/// `h` and `buf` are borrowed and live; caller owns the io_result.
// UNSAFE-LEDGER: FLN-UL-0315
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_handle_write(
    h: *mut LeanObject,
    buf: *mut LeanObject,
) -> *mut LeanObject {
    // SAFETY: the shared effect reads only the live array's initialized
    // prefix; this raw ABI door retains the pin's full errno decoder.
    unsafe {
        match handle_write_status(h, buf) {
            Ok(_) => io_result_mk_ok(tagged::boxi(0)),
            Err((code, _)) => io_result_mk_error(decode_io_error(code, core::ptr::null_mut())),
        }
    }
}

/// Shared Handle.write effect, capturing errno immediately after fwrite.
///
/// # Safety
/// Handle and canonical element-width-one scalar array are live and borrowed.
/// The array's salient prefix is initialized and does not exceed its capacity.
// UNSAFE-LEDGER: FLN-UL-0654
#[allow(unsafe_code)]
unsafe fn handle_write_status(
    handle: *mut LeanObject,
    buffer: *mut LeanObject,
) -> Result<usize, (c_int, usize)> {
    // SAFETY: the Handle owns FILE and fwrite reads exactly the initialized
    // size, not capacity. Neither borrowed object is modified or released.
    unsafe {
        let file = io_get_handle(handle);
        let (_, size, _, data) = object::sarray_fields(buffer);
        let written = fwrite(data.cast::<c_void>(), 1, size, file);
        if written == size {
            Ok(written)
        } else {
            Err((errno(), written))
        }
    }
}

/// Checked Handle.write with the same byte effect as the raw primitive and
/// the checked putStr error policy. No filename is invented after a write.
///
/// # Safety
/// Handle is scalar or a live object; buffer is a canonical live ByteArray.
/// Both are borrowed. A returned native IO.Result transfers one reference.
// UNSAFE-LEDGER: FLN-UL-0655
#[allow(unsafe_code)]
pub(crate) unsafe fn checked_handle_write(
    handle: *mut LeanObject,
    buffer: *mut LeanObject,
) -> Result<Option<(*mut LeanObject, usize)>, (c_int, usize)> {
    // SAFETY: the exact native Handle check precedes FILE access; completion
    // refuses filename-dependent errno arms and retains fwrite's byte count.
    unsafe {
        if !is_native_file_handle(handle) {
            return Ok(None);
        }
        checked_put_str_result(handle_write_status(handle, buffer)).map(Some)
    }
}

/// `lean_io_prim_handle_get_line` (`io.cpp:635-659`), arm-for-arm: bytes
/// accumulated under the file lock via `getc_unlocked` until EOF or a
/// retained `'\n'`; ferror decodes errno (the buffer simply drops); EOF
/// clears the flag and answers the partial line ok; otherwise ok — both ok
/// arms through the pin's own `mk_string(std::string)`, which is
/// `lean_mk_string_from_bytes` (`object.cpp:2049-2051`): UTF-8 validated,
/// invalid bytes recovered lossily as U+FFFD.
///
/// # Safety
/// `h` is borrowed and live; caller owns the io_result.
// UNSAFE-LEDGER: FLN-UL-0329
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_handle_get_line(h: *mut LeanObject) -> *mut LeanObject {
    // SAFETY: live handle per contract; the byte loop holds the FILE lock
    // exactly across the reads as the pin's flockfile pair does, and the
    // string constructor copies out of the local buffer before it drops.
    unsafe {
        let fp = io_get_handle(h);
        let mut result: Vec<u8> = Vec::new();
        flockfile(fp);
        loop {
            let c = getc_unlocked(fp);
            if c == -1 {
                break;
            }
            result.push(c as u8);
            if c == c_int::from(b'\n') {
                break;
            }
        }
        funlockfile(fp);
        if ferror(fp) != 0 {
            io_result_mk_error(decode_io_error(errno(), core::ptr::null_mut()))
        } else {
            if feof(fp) != 0 {
                clearerr(fp);
            }
            io_result_mk_ok(crate::export::mk_string_from_bytes_impl(
                result.as_ptr().cast::<c_char>(),
                result.len(),
            ))
        }
    }
}

/// A borrowed FILE lock, never sent or retained beyond a live Handle call.
struct FileReadLock(*mut c_void);

impl FileReadLock {
    // SAFETY: caller keeps a live Handle owner throughout this guard's scope.
    // UNSAFE-LEDGER: FLN-UL-0639
    #[allow(unsafe_code)]
    unsafe fn acquire(file: *mut c_void) -> Self {
        // SAFETY: the caller supplies a live FILE; the guard owns one lock.
        unsafe { flockfile(file) };
        Self(file)
    }
}

impl Drop for FileReadLock {
    // UNSAFE-LEDGER: FLN-UL-0640
    #[allow(unsafe_code)]
    fn drop(&mut self) {
        // SAFETY: acquire took this one lock; the live borrowed Handle still
        // owns FILE, and every return/unwind drops the guard exactly once.
        unsafe { funlockfile(self.0) };
    }
}

pub(crate) enum FileReadFailure {
    InputLimit {
        limit: usize,
        observed: usize,
        bytes_consumed: usize,
    },
    OutputLimit {
        limit: usize,
        observed: usize,
        bytes_consumed: usize,
    },
    Allocation {
        requested: usize,
        bytes_consumed: usize,
    },
    Unrepresentable {
        errno: c_int,
        bytes_consumed: usize,
    },
}

/// Bounded pinned counted read: one fread, no lookahead or UTF-8 conversion.
/// The complete requested buffer is obtained fallibly before touching FILE.
/// A positive short read succeeds without clearing flags; zero at EOF clears
/// the flag, while a zero request performs no FILE operation at all.
///
/// # Safety
/// `handle` is scalar or a live object, borrowed until return. A successful
/// Some result transfers one owned native IO.Result, and its count records
/// the bytes fread actually initialized and consumed.
// UNSAFE-LEDGER: FLN-UL-0651
#[allow(unsafe_code)]
pub(crate) unsafe fn checked_handle_read(
    handle: *mut LeanObject,
    count: usize,
    limit: usize,
) -> Result<Option<(*mut LeanObject, usize)>, FileReadFailure> {
    // SAFETY: class precedes FILE access; fresh byte array has capacity=count
    // and size=0. fread writes at most count bytes, and only its initialized
    // prefix becomes salient. Every error releases that buffer exactly once.
    unsafe {
        if !is_native_file_handle(handle) {
            return Ok(None);
        }
        if count > limit {
            return Err(FileReadFailure::InputLimit {
                limit,
                observed: count,
                bytes_consumed: 0,
            });
        }
        let buffer = object::try_alloc_byte_array(count);
        if buffer.is_null() {
            return Err(FileReadFailure::Allocation {
                requested: count.saturating_add(size_of::<LeanSarrayObject>()),
                bytes_consumed: 0,
            });
        }
        if count == 0 {
            return Ok(Some((io_result_mk_ok(buffer), 0)));
        }
        let file = io_get_handle(handle);
        let guard = FileReadLock::acquire(file);
        let (_, _, _, data) = object::sarray_fields(buffer);
        let read = fread(data.cast::<c_void>(), 1, count, file);
        let code = errno();
        if read > 0 {
            (*buffer.cast::<LeanSarrayObject>()).m_size = read;
            drop(guard);
            return Ok(Some((io_result_mk_ok(buffer), read)));
        }
        if feof(file) != 0 {
            clearerr(file);
            drop(guard);
            return Ok(Some((io_result_mk_ok(buffer), 0)));
        }
        drop(guard);
        rc::dec_ref(buffer);
        checked_get_line_error(code, 0).map(|result| Some((result, 0)))
    }
}

/// Bounded exact getLine over a borrowed native Handle. The input ceiling
/// permits one lookahead: EOF at the exact ceiling succeeds; an additional
/// byte produces a resource stop with consumed=ceiling+1. No cursor rollback
/// is attempted. The output ceiling is measured after exact UTF-8 recovery.
///
/// # Safety
/// `handle` is scalar or a live object and remains borrowed until return.
/// A successful Some result owns one native IO.Result reference and reports
/// bytes consumed even if the result is a logical IO error.
// UNSAFE-LEDGER: FLN-UL-0641
#[allow(unsafe_code)]
pub(crate) unsafe fn checked_handle_get_line(
    handle: *mut LeanObject,
    input_limit: usize,
    output_limit: usize,
) -> Result<Option<(*mut LeanObject, usize)>, FileReadFailure> {
    // SAFETY: exact class checked before FILE access; all getc calls happen
    // under the RAII lock while the caller retains the Handle. Error decoder
    // filename preconditions are checked before native error construction.
    unsafe {
        if !is_native_file_handle(handle) {
            return Ok(None);
        }
        let file = io_get_handle(handle);
        let guard = FileReadLock::acquire(file);
        let mut bytes = Vec::new();
        let last_errno;
        loop {
            if bytes.len() < input_limit && bytes.len() == bytes.capacity() {
                let additional = (input_limit - bytes.len()).min(4096);
                bytes
                    .try_reserve_exact(additional)
                    .map_err(|_| FileReadFailure::Allocation {
                        requested: bytes.len().saturating_add(additional),
                        bytes_consumed: bytes.len(),
                    })?;
            }
            let c = getc_unlocked(file);
            let code = errno();
            if c == -1 {
                last_errno = code;
                break;
            }
            if bytes.len() == input_limit {
                let consumed = bytes.len().saturating_add(1);
                return Err(FileReadFailure::InputLimit {
                    limit: input_limit,
                    observed: consumed,
                    bytes_consumed: consumed,
                });
            }
            bytes.push(c as u8);
            if c == c_int::from(b'\n') {
                last_errno = code;
                break;
            }
        }
        let consumed = bytes.len();
        let failed = ferror(file) != 0;
        if !failed && feof(file) != 0 {
            clearerr(file);
        }
        drop(guard);
        if failed {
            return checked_get_line_error(last_errno, consumed)
                .map(|result| Some((result, consumed)));
        }
        let string =
            crate::export::bounded_string_from_bytes(&bytes, output_limit).map_err(|error| {
                match error {
                    crate::export::BoundedStringError::Limit { limit, observed } => {
                        FileReadFailure::OutputLimit {
                            limit,
                            observed,
                            bytes_consumed: consumed,
                        }
                    }
                    crate::export::BoundedStringError::Allocation { requested } => {
                        FileReadFailure::Allocation {
                            requested,
                            bytes_consumed: consumed,
                        }
                    }
                }
            })?;
        Ok(Some((io_result_mk_ok(string), consumed)))
    }
}

/// Decode only error arms whose filename precondition is available. Every
/// failure here follows a read attempt and retains its consumed-byte count.
pub(crate) fn checked_get_line_error(
    code: c_int,
    consumed: usize,
) -> Result<*mut LeanObject, FileReadFailure> {
    if matches!(code, EINTR | ENOENT) {
        return Err(FileReadFailure::Unrepresentable {
            errno: code,
            bytes_consumed: consumed,
        });
    }
    // SAFETY: every remaining errno permits a null filename in the exact
    // decoder; the returned IO.Result owns the newly built error reference.
    // UNSAFE-LEDGER: FLN-UL-0644
    #[allow(unsafe_code)]
    unsafe {
        Ok(io_result_mk_error(decode_io_error(
            code,
            core::ptr::null_mut(),
        )))
    }
}

/// Checked Handle.flush over the pinned single fflush effect. Invalid
/// carriers refuse before the FILE is read or any buffered output is touched.
///
/// # Safety
/// `handle` is a scalar or live membrane object, borrowed throughout. A
/// successful Some carries one owned native IO.Result reference.
// UNSAFE-LEDGER: FLN-UL-0661
#[allow(unsafe_code)]
pub(crate) unsafe fn checked_handle_flush(
    handle: *mut LeanObject,
) -> Result<Option<*mut LeanObject>, c_int> {
    // SAFETY: exact class and nonnull FILE validation precede fflush. The
    // caller retains the owner, and errno is captured immediately on failure.
    unsafe {
        if !is_native_file_handle(handle) {
            return Ok(None);
        }
        let status = if fflush(io_get_handle(handle)) == 0 {
            Ok(())
        } else {
            Err(errno())
        };
        checked_flush_result(status).map(Some)
    }
}

/// Complete an attempted flush without a filename-dependent decoder arm.
/// fflush reports no byte count, and failure may follow a visible prefix.
pub(crate) fn checked_flush_result(status: Result<(), c_int>) -> Result<*mut LeanObject, c_int> {
    // SAFETY: fresh results own their payloads. EINTR and ENOENT are refused
    // before the only decoder arms requiring a nonnull filename.
    // UNSAFE-LEDGER: FLN-UL-0662
    #[allow(unsafe_code)]
    unsafe {
        match status {
            Ok(()) => Ok(io_result_mk_ok(tagged::boxi(0))),
            Err(code @ (EINTR | ENOENT)) => Err(code),
            Err(code) => Ok(io_result_mk_error(decode_io_error(
                code,
                core::ptr::null_mut(),
            ))),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum HandleControl {
    Rewind,
    Truncate,
    Lock(bool),
    TryLock(bool),
    Unlock,
}

/// Run one cursor, truncation, or advisory-lock effect with the epoch's exact
/// native calls. Contention is a successful false result only for tryLock.
///
/// # Safety
/// `handle` is a scalar or live membrane object, borrowed throughout. A
/// successful Some transfers one owned native IO.Result reference.
// UNSAFE-LEDGER: FLN-UL-0672
#[allow(unsafe_code)]
pub(crate) unsafe fn checked_handle_control(
    handle: *mut LeanObject,
    operation: HandleControl,
) -> Result<Option<*mut LeanObject>, c_int> {
    // SAFETY: the external class and nonnull FILE are checked before any
    // descriptor access; the caller retains its owner throughout the call.
    unsafe {
        if !is_native_file_handle(handle) {
            return Ok(None);
        }
        let file = io_get_handle(handle);
        let status = match operation {
            HandleControl::Rewind => fseek(file, 0, SEEK_SET),
            HandleControl::Truncate => ftruncate(fileno(file), ftello(file)),
            HandleControl::Lock(exclusive) => {
                flock(fileno(file), if exclusive { LOCK_EX } else { LOCK_SH })
            }
            HandleControl::TryLock(exclusive) => flock(
                fileno(file),
                (if exclusive { LOCK_EX } else { LOCK_SH }) | LOCK_NB,
            ),
            HandleControl::Unlock => flock(fileno(file), LOCK_UN),
        };
        if status == 0 {
            let payload = usize::from(matches!(operation, HandleControl::TryLock(_)));
            return Ok(Some(io_result_mk_ok(tagged::boxi(payload))));
        }
        let code = errno();
        if matches!(operation, HandleControl::TryLock(_)) && code == EWOULDBLOCK {
            return Ok(Some(io_result_mk_ok(tagged::boxi(0))));
        }
        // The descriptor operations have no filename. Reuse the checked
        // decoder which refuses EINTR/ENOENT before their filename arms.
        checked_flush_result(Err(code)).map(Some)
    }
}

/// `lean_io_prim_handle_flush` (`io.cpp:550-556`).
///
/// # Safety
/// `h` is borrowed and live; caller owns the io_result.
// UNSAFE-LEDGER: FLN-UL-0284
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_handle_flush(h: *mut LeanObject) -> *mut LeanObject {
    // SAFETY: live handle per contract.
    unsafe {
        if fflush(io_get_handle(h)) == 0 {
            io_result_mk_ok(tagged::boxi(0))
        } else {
            io_result_mk_error(decode_io_error(errno(), core::ptr::null_mut()))
        }
    }
}

/// `lean_io_prim_handle_rewind` (`io.cpp:560-568`): fseek to the start;
/// failure decodes errno.
///
/// # Safety
/// `h` is borrowed and live; caller owns the io_result.
// UNSAFE-LEDGER: FLN-UL-0333
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_handle_rewind(h: *mut LeanObject) -> *mut LeanObject {
    // SAFETY: live handle per contract.
    unsafe {
        if fseek(io_get_handle(h), 0, SEEK_SET) == 0 {
            io_result_mk_ok(tagged::boxi(0))
        } else {
            io_result_mk_error(decode_io_error(errno(), core::ptr::null_mut()))
        }
    }
}

/// `lean_io_prim_handle_truncate` (`io.cpp:570-582`, the non-Windows arm):
/// ftruncate at the handle's current offset; failure decodes errno.
///
/// # Safety
/// `h` is borrowed and live; caller owns the io_result.
// UNSAFE-LEDGER: FLN-UL-0334
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_handle_truncate(h: *mut LeanObject) -> *mut LeanObject {
    // SAFETY: live handle per contract.
    unsafe {
        let fp = io_get_handle(h);
        if ftruncate(fileno(fp), ftello(fp)) == 0 {
            io_result_mk_ok(tagged::boxi(0))
        } else {
            io_result_mk_error(decode_io_error(errno(), core::ptr::null_mut()))
        }
    }
}

/// `lean_io_prim_handle_lock` (`io.cpp:480-488`, the non-Windows arm):
/// blocking flock, exclusive or shared; failure decodes errno.
///
/// # Safety
/// `h` is borrowed and live; caller owns the io_result.
// UNSAFE-LEDGER: FLN-UL-0335
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_handle_lock(h: *mut LeanObject, exclusive: u8) -> *mut LeanObject {
    // SAFETY: live handle per contract.
    unsafe {
        let fp = io_get_handle(h);
        let op = if exclusive != 0 { LOCK_EX } else { LOCK_SH };
        if flock(fileno(fp), op) == 0 {
            io_result_mk_ok(tagged::boxi(0))
        } else {
            io_result_mk_error(decode_io_error(errno(), core::ptr::null_mut()))
        }
    }
}

/// `lean_io_prim_handle_try_lock` (`io.cpp:490-502`, the non-Windows arm):
/// non-blocking flock — held elsewhere (EWOULDBLOCK) is `ok false`, never
/// an error; acquisition is `ok true`; anything else decodes errno.
///
/// # Safety
/// `h` is borrowed and live; caller owns the io_result.
// UNSAFE-LEDGER: FLN-UL-0336
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_handle_try_lock(h: *mut LeanObject, exclusive: u8) -> *mut LeanObject {
    // SAFETY: live handle per contract.
    unsafe {
        let fp = io_get_handle(h);
        let op = (if exclusive != 0 { LOCK_EX } else { LOCK_SH }) | LOCK_NB;
        if flock(fileno(fp), op) == 0 {
            io_result_mk_ok(tagged::boxi(1))
        } else if errno() == EWOULDBLOCK {
            io_result_mk_ok(tagged::boxi(0))
        } else {
            io_result_mk_error(decode_io_error(errno(), core::ptr::null_mut()))
        }
    }
}

/// `lean_io_prim_handle_unlock` (`io.cpp:504-512`, the non-Windows arm):
/// flock LOCK_UN; failure decodes errno.
///
/// # Safety
/// `h` is borrowed and live; caller owns the io_result.
// UNSAFE-LEDGER: FLN-UL-0337
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_handle_unlock(h: *mut LeanObject) -> *mut LeanObject {
    // SAFETY: live handle per contract.
    unsafe {
        let fp = io_get_handle(h);
        if flock(fileno(fp), LOCK_UN) == 0 {
            io_result_mk_ok(tagged::boxi(0))
        } else {
            io_result_mk_error(decode_io_error(errno(), core::ptr::null_mut()))
        }
    }
}

/// `lean_io_prim_handle_is_tty` (`io.cpp:516-531`): isatty on the fd,
/// errors ignored for cross-platform consistency (the pin's own comment).
///
/// # Safety
/// `h` is borrowed and live.
// UNSAFE-LEDGER: FLN-UL-0285
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_handle_is_tty(h: *mut LeanObject) -> u8 {
    // SAFETY: live handle per contract.
    unsafe { u8::from(isatty(fileno(io_get_handle(h))) != 0) }
}

// ------------------------------------------------------- stream (native)

/// `flush` field body: `Handle.flush h` applied to the world token.
// UNSAFE-LEDGER: FLN-UL-0286
#[allow(unsafe_code)]
extern "C" fn stream_flush_fn(h: *mut LeanObject, _w: *mut LeanObject) -> *mut LeanObject {
    // SAFETY: h arrives owned (closure-arg transfer); the prim borrows it.
    unsafe {
        let r = prim_handle_flush(h);
        rc::dec_ref(h);
        r
    }
}

/// `putStr` field body: `Handle.putStr h s` applied to the world token.
// UNSAFE-LEDGER: FLN-UL-0287
#[allow(unsafe_code)]
extern "C" fn stream_put_str_fn(
    h: *mut LeanObject,
    s: *mut LeanObject,
    _w: *mut LeanObject,
) -> *mut LeanObject {
    // SAFETY: h and s arrive owned; the prim borrows both.
    unsafe {
        let r = prim_handle_put_str(h, s);
        rc::dec_ref(h);
        if !tagged::is_scalar(s) {
            rc::dec_ref(s);
        }
        r
    }
}

/// `isTty` field body (BaseIO: the compiled result is the bare bool).
// UNSAFE-LEDGER: FLN-UL-0288
#[allow(unsafe_code)]
extern "C" fn stream_is_tty_fn(h: *mut LeanObject, _w: *mut LeanObject) -> *mut LeanObject {
    // SAFETY: h arrives owned; the prim borrows it.
    unsafe {
        let b = prim_handle_is_tty(h);
        rc::dec_ref(h);
        tagged::boxi(b as usize)
    }
}

/// `read` field body: `Handle.read h` applied to (a boxed USize, world).
/// At this pin `lean_box_usize` is ALWAYS a 0-field ctor carrying the
/// usize scalar (`lean.h:2889-2897`) — never a tagged scalar.
// UNSAFE-LEDGER: FLN-UL-0316
#[allow(unsafe_code)]
extern "C" fn stream_read_fn(
    h: *mut LeanObject,
    sz: *mut LeanObject,
    _w: *mut LeanObject,
) -> *mut LeanObject {
    // SAFETY: h and sz arrive owned; the prim borrows h; the USize box is
    // read then released.
    unsafe {
        let n = object::ctor_get_scalar::<usize>(sz, 0);
        rc::dec_ref(sz);
        let r = prim_handle_read(h, n);
        rc::dec_ref(h);
        r
    }
}

/// `write` field body: `Handle.write h` applied to (a ByteArray, world).
// UNSAFE-LEDGER: FLN-UL-0317
#[allow(unsafe_code)]
extern "C" fn stream_write_fn(
    h: *mut LeanObject,
    ba: *mut LeanObject,
    _w: *mut LeanObject,
) -> *mut LeanObject {
    // SAFETY: h and ba arrive owned; the prim borrows both.
    unsafe {
        let r = prim_handle_write(h, ba);
        rc::dec_ref(h);
        rc::dec_ref(ba);
        r
    }
}

/// `getLine` field body: `Handle.getLine h` applied to the world token.
// UNSAFE-LEDGER: FLN-UL-0330
#[allow(unsafe_code)]
extern "C" fn stream_get_line_fn(h: *mut LeanObject, _w: *mut LeanObject) -> *mut LeanObject {
    // SAFETY: h arrives owned (closure-arg transfer); the prim borrows it.
    unsafe {
        let r = prim_handle_get_line(h);
        rc::dec_ref(h);
        r
    }
}

/// The native `Stream.ofHandle` (`Init/System/IO.lean:1683-1690`,
/// `@[export lean_stream_of_handle]`): the six-field structure — flush,
/// read, write, getLine, putStr, isTty in declaration order — each field a
/// closure over the handle, exactly the shape the Lean definition compiles
/// to.
///
/// # Safety
/// `h` is consumed (distributed across the six closures); caller owns the
/// stream.
// UNSAFE-LEDGER: FLN-UL-0292
#[allow(unsafe_code)]
pub(crate) unsafe fn stream_of_handle(h: *mut LeanObject) -> *mut LeanObject {
    // SAFETY: h arrives holding one token; five more are minted so each of
    // the six closures owns one. Every fresh object's slots are initialized
    // before escape.
    unsafe {
        rc::inc_ref_n(h, 5);
        let close1 = |target: *mut c_void, arity: u16| {
            let c = object::alloc_closure(target, arity, 1);
            object::closure_set(c, 0, h);
            c
        };
        let stream = object::alloc_ctor(0, 6, 0);
        object::ctor_set(stream, 0, close1(stream_flush_fn as *mut c_void, 2));
        object::ctor_set(stream, 1, close1(stream_read_fn as *mut c_void, 3));
        object::ctor_set(stream, 2, close1(stream_write_fn as *mut c_void, 3));
        object::ctor_set(stream, 3, close1(stream_get_line_fn as *mut c_void, 2));
        object::ctor_set(stream, 4, close1(stream_put_str_fn as *mut c_void, 3));
        object::ctor_set(stream, 5, close1(stream_is_tty_fn as *mut c_void, 2));
        stream
    }
}

/// True when `fun` is any of the six `IO.FS.Stream` method closures (`flush`,
/// `read`, `write`, `getLine`, `putStr`, `isTty`).
///
/// `getLine` and `putStr` have audited VM dispatch paths (`execute_stdio_apply`
/// with `StdoutCapture` and world0 checks) in `Instruction::Apply` /
/// `ReturnTo::Apply`; excluding all six from general `try_apply_native` and
/// `is_callable_native_closure` guarantees neither `Thunk.mk`/`Thunk.get` nor
/// direct `try_apply_native` can bypass those stream contracts, while the four
/// unreviewed methods remain refused with `UnsupportedNativeClosure`.
pub(crate) fn is_stdio_stream_closure(fun: *mut c_void) -> bool {
    let addr = fun as usize;
    addr == stream_flush_fn as *const () as usize
        || addr == stream_read_fn as *const () as usize
        || addr == stream_write_fn as *const () as usize
        || addr == stream_get_line_fn as *const () as usize
        || addr == stream_put_str_fn as *const () as usize
        || addr == stream_is_tty_fn as *const () as usize
}

// --------------------------------------------- the thread-current trio

const IX_STDIN: usize = 0;
const IX_STDOUT: usize = 1;
const IX_STDERR: usize = 2;

/// A process-initial stream pointer: persistent, immortal, immutable —
/// which is what justifies the Send+Sync claim.
struct InitialStream(*mut LeanObject);
// SAFETY: the pointee is mark_persistent'd before publication and never
// mutated; sharing an immortal immutable object across threads is the pin's
// own g_stream_* discipline.
// UNSAFE-LEDGER: FLN-UL-0293
#[allow(unsafe_code)]
unsafe impl Send for InitialStream {}
// SAFETY: as the Send impl directly above — the pointee is persistent,
// immortal and immutable before publication.
// UNSAFE-LEDGER: FLN-UL-0294
#[allow(unsafe_code)]
unsafe impl Sync for InitialStream {}

/// The pin's `initialize_io` stream half (`io.cpp:1647-1656`), run lazily
/// once per process: SIGPIPE ignored, the three streams built over the
/// process's own stdio FILE*s and marked persistent.
fn initial_streams() -> &'static [InitialStream; 3] {
    initialize_io_signals();
    static INITIAL: OnceLock<[InitialStream; 3]> = OnceLock::new();
    INITIAL.get_or_init(|| {
        // SAFETY: the glibc FILE* globals are live for the process's life
        // and are NOT owned by these handles' finalizers, because the
        // persistent mark makes the wrapping objects immortal — fclose can
        // never run on them, exactly as the pin's eternal g_stream trio.
        // UNSAFE-LEDGER: FLN-UL-0295
        #[allow(unsafe_code)]
        unsafe {
            let mk = |fp: *mut c_void| {
                let s = stream_of_handle(io_wrap_handle(fp));
                rc::mark_persistent(s);
                InitialStream(s)
            };
            [mk(stdin), mk(stdout), mk(stderr)]
        }
    })
}

/// The shared pin runtime signal policy. Filesystem-only execution needs it
/// before a possible pipe write, without creating or selecting any streams.
pub(crate) fn initialize_io_signals() {
    static INITIAL: OnceLock<()> = OnceLock::new();
    INITIAL.get_or_init(|| {
        // SAFETY: the pin establishes SIG_IGN for SIGPIPE once at runtime
        // initialization; the existing stdio path and file path share it.
        // UNSAFE-LEDGER: FLN-UL-0634
        #[allow(unsafe_code)]
        unsafe {
            signal(SIGPIPE, SIG_IGN);
        }
    });
}

thread_local! {
    /// The pin's `MK_THREAD_LOCAL_GET` trio: each thread's current streams,
    /// seeded from the PROCESS-initial set on first use, dec'd at thread
    /// exit (a no-op for the persistent initials).
    static CURRENT: std::cell::RefCell<CurrentStreams> =
        const { std::cell::RefCell::new(CurrentStreams([core::ptr::null_mut(); 3])) };
}

struct CurrentStreams([*mut LeanObject; 3]);

/// Release this thread's current streams now, rather than at thread exit.
///
/// Tests only. libtest runs each test on its own thread, so the thread-exit `dec_ref` of
/// these slots otherwise runs after the test's lock guard is gone, while another test may
/// have the allocation shadow enabled; there it records a `ForeignPointer` on the persistent
/// initial streams, which is not that test's traffic. The test lock calls this while it is
/// still held. No new unsafe: the swapped-out value drops through the ledgered `Drop` below.
#[cfg(test)]
pub(crate) fn settle_current_streams() {
    let released = CURRENT.with(|current| {
        std::mem::replace(
            &mut *current.borrow_mut(),
            CurrentStreams([core::ptr::null_mut(); 3]),
        )
    });
    drop(released);
}

impl Drop for CurrentStreams {
    fn drop(&mut self) {
        for &p in &self.0 {
            if !p.is_null() {
                // SAFETY: the slot holds one owned token per seed/install.
                // UNSAFE-LEDGER: FLN-UL-0296
                #[allow(unsafe_code)]
                unsafe {
                    rc::dec_ref(p);
                }
            }
        }
    }
}

fn seeded(slot: &mut CurrentStreams, ix: usize) -> *mut LeanObject {
    if slot.0[ix].is_null() {
        let init = initial_streams()[ix].0;
        // SAFETY: persistent target — the inc is the pin's object_ref copy
        // discipline and is a no-op on the immortal initial.
        // UNSAFE-LEDGER: FLN-UL-0297
        #[allow(unsafe_code)]
        unsafe {
            rc::inc_ref_n(init, 1);
        }
        slot.0[ix] = init;
    }
    slot.0[ix]
}

/// `lean_get_stdout`-family core (`io.cpp:119-131`): a fresh reference to
/// this thread's current stream.
pub(crate) fn get_current(ix: usize) -> *mut LeanObject {
    CURRENT.with(|c| {
        let mut slot = c.borrow_mut();
        let s = seeded(&mut slot, ix);
        // SAFETY: live stream; the caller's token is minted here.
        // UNSAFE-LEDGER: FLN-UL-0298
        #[allow(unsafe_code)]
        unsafe {
            rc::inc_ref_n(s, 1);
        }
        s
    })
}

/// `lean_get_set_stdout`-family core (`io.cpp:133-158`): steal the old
/// current, install the new (ownership transfers in), return the old
/// (ownership transfers out).
pub(crate) fn get_set_current(ix: usize, new: *mut LeanObject) -> *mut LeanObject {
    CURRENT.with(|c| {
        let mut slot = c.borrow_mut();
        let old = seeded(&mut slot, ix);
        slot.0[ix] = new;
        old
    })
}

/// The eager half of `lean_initialize_runtime_module`'s twin: force the
/// process-initial trio (and with it the SIGPIPE disposition) exactly as
/// the pin's `initialize_io` does eagerly.
pub(crate) fn initialize_streams() {
    let _ = initial_streams();
}

pub(crate) fn get_stdin() -> *mut LeanObject {
    get_current(IX_STDIN)
}
pub(crate) fn get_stdout() -> *mut LeanObject {
    get_current(IX_STDOUT)
}

/// Safe-door getter: inspect before retaining so even a scalar TLS override
/// never reaches get_current's native non-scalar reference-count precondition.
pub(crate) fn checked_get_stdout() -> Option<*mut LeanObject> {
    checked_get_current(IX_STDOUT)
}

pub(crate) fn checked_get_stdin() -> Option<*mut LeanObject> {
    checked_get_current(IX_STDIN)
}

pub(crate) fn checked_get_stderr() -> Option<*mut LeanObject> {
    checked_get_current(IX_STDERR)
}

fn checked_get_current(index: usize) -> Option<*mut LeanObject> {
    CURRENT.with(|current| {
        let mut slots = current.borrow_mut();
        let stream = seeded(&mut slots, index);
        // SAFETY: the TLS slot owns a live object/scalar. The complete native
        // stream observer proves non-scalar before inc_ref_n. Retention occurs
        // while the same TLS borrow protects the inspected slot from changes.
        // UNSAFE-LEDGER: FLN-UL-0626
        #[allow(unsafe_code)]
        unsafe {
            if !is_native_handle_stream(stream) {
                return None;
            }
            rc::inc_ref_n(stream, 1);
            Some(stream)
        }
    })
}

pub(crate) fn get_stderr() -> *mut LeanObject {
    get_current(IX_STDERR)
}
pub(crate) fn get_set_stdin(h: *mut LeanObject) -> *mut LeanObject {
    get_set_current(IX_STDIN, h)
}
pub(crate) fn get_set_stdout(h: *mut LeanObject) -> *mut LeanObject {
    get_set_current(IX_STDOUT, h)
}
pub(crate) fn get_set_stderr(h: *mut LeanObject) -> *mut LeanObject {
    get_set_current(IX_STDERR, h)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::ErrorKind;

    #[test]
    fn stdio_platform_constants_and_bindings() {
        assert_eq!(EWOULDBLOCK, EAGAIN);
        assert_eq!(O_RDONLY, 0);
        assert_eq!(O_WRONLY, 1);
        assert_eq!(O_RDWR, 2);
        assert_eq!(SIGPIPE, 13);
        assert_eq!(SIG_IGN, 1);

        #[cfg(target_os = "linux")]
        {
            assert_eq!(EAGAIN, 11);
            assert_eq!(EDEADLK, 35);
            assert_eq!(ELOOP, 40);
            assert_eq!(ENAMETOOLONG, 36);
            assert_eq!(ENOTEMPTY, 39);
            assert_eq!(ETIMEDOUT, 110);
            assert_eq!(ENOSYS, 38);
            assert_eq!(EOPNOTSUPP, 95);
            assert_eq!(O_CREAT, 0x0040);
            assert_eq!(O_TRUNC, 0x0200);
            assert_eq!(O_EXCL, 0x0080);
            assert_eq!(O_APPEND, 0x0400);
            assert_eq!(O_CLOEXEC, 0x0008_0000);
        }

        #[cfg(target_os = "macos")]
        {
            assert_eq!(EAGAIN, 35);
            assert_eq!(EDEADLK, 11);
            assert_eq!(ELOOP, 62);
            assert_eq!(ENAMETOOLONG, 63);
            assert_eq!(ENOTEMPTY, 66);
            assert_eq!(ETIMEDOUT, 60);
            assert_eq!(ENOSYS, 78);
            assert_eq!(EOPNOTSUPP, 102);
            assert_eq!(O_CREAT, 0x0200);
            assert_eq!(O_TRUNC, 0x0400);
            assert_eq!(O_EXCL, 0x0800);
            assert_eq!(O_APPEND, 0x0008);
            assert_eq!(O_CLOEXEC, 0x0100_0000);
        }

        // Cross-check extracted OS errno constants against Rust std's own
        // platform errno-to-ErrorKind mapping on the live target OS.
        let expected_kinds = [
            (ENOENT, ErrorKind::NotFound),
            (EACCES, ErrorKind::PermissionDenied),
            (EPERM, ErrorKind::PermissionDenied),
            (EEXIST, ErrorKind::AlreadyExists),
            (EAGAIN, ErrorKind::WouldBlock),
            (EINTR, ErrorKind::Interrupted),
            (EINVAL, ErrorKind::InvalidInput),
            (EPIPE, ErrorKind::BrokenPipe),
            (ETIMEDOUT, ErrorKind::TimedOut),
            (ECONNREFUSED, ErrorKind::ConnectionRefused),
            (ECONNRESET, ErrorKind::ConnectionReset),
            (ECONNABORTED, ErrorKind::ConnectionAborted),
            (ENOTCONN, ErrorKind::NotConnected),
            (EADDRINUSE, ErrorKind::AddrInUse),
            (EADDRNOTAVAIL, ErrorKind::AddrNotAvailable),
            (ENOTEMPTY, ErrorKind::DirectoryNotEmpty),
            (EISDIR, ErrorKind::IsADirectory),
            (ENOTDIR, ErrorKind::NotADirectory),
            (ENOSYS, ErrorKind::Unsupported),
            (EOPNOTSUPP, ErrorKind::Unsupported),
        ];
        for (code, kind) in expected_kinds {
            assert_eq!(
                std::io::Error::from_raw_os_error(code).kind(),
                kind,
                "errno constant {code} did not match host ErrorKind::{kind:?}"
            );
        }

        // Exercise live platform bindings (`__errno_location`/`__error` and
        // `stdout`/`__stdoutp`).
        let _ = errno();
        flush_native_stdout().expect("native stdout flush should succeed");
    }
}
