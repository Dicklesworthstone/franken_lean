//! Owned process groups for optional external-tool jobs (plan D2).
//!
//! A group is established by the OS before the executable starts. Completion
//! is observed without reaping its leader, remaining group members are killed,
//! and only then is the leader reaped. Retaining that leader prevents its PID
//! from being recycled between observation and cancellation.
//!
//! This owner requires the process's normal SIGCHLD disposition and exclusive
//! responsibility for reaping its child. An embedder must not install automatic
//! child reaping or concurrently wait for this child outside the owner. An
//! observed loss of ownership permanently refuses further numeric-PID signals.
//!
//! The caller owns argument, environment, input/output and deadline policy.
//! This boundary does not trust the external tool or sandbox descendants that
//! deliberately leave their process group. Only Linux and macOS are supported;
//! other platforms refuse before starting the command.

use std::io;
use std::process::{Child, Command, ExitStatus};

/// Exclusive ownership of a child and its cancellation process group.
///
/// The inner `Child` is never exposed. Every completion path cancels remaining
/// group members before reaping the leader; Drop also cancels unfinished jobs.
pub struct ProcessGroupChild {
    child: Child,
    status: Option<ExitStatus>,
    // A terminal failure also revokes permission to signal a numeric PID.
    // In particular, ECHILD must never turn into a later Drop-time kill.
    failure: Option<io::Error>,
}

impl ProcessGroupChild {
    /// Start a command in its own process group, without a shell.
    pub fn spawn(command: &mut Command) -> io::Result<Self> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            use std::os::unix::process::CommandExt;
            command.process_group(0);
            let child = command.spawn()?;
            Ok(Self {
                child,
                status: None,
                failure: None,
            })
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = command;
            Err(unsupported())
        }
    }

    /// The group leader's process identifier, for provenance only.
    pub fn id(&self) -> u32 {
        self.child.id()
    }

    /// Poll without reaping, then cancel descendants before collecting status.
    pub fn try_wait(&mut self) -> io::Result<Option<ExitStatus>> {
        if let Some(error) = &self.failure {
            return Err(copy_error(error));
        }
        if let Some(status) = self.status {
            return Ok(Some(status));
        }
        if !self.observe_exit(true)? {
            return Ok(None);
        }
        self.finish(true).map(Some)
    }

    /// Wait for completion, cancel descendants, and retain the leader's status.
    ///
    /// Deadline-governed callers should poll `try_wait` and call `terminate`
    /// on expiry rather than use this blocking operation.
    pub fn wait(&mut self) -> io::Result<ExitStatus> {
        if let Some(error) = &self.failure {
            return Err(copy_error(error));
        }
        if let Some(status) = self.status {
            return Ok(status);
        }
        // Match Child::wait: close an owned stdin pipe before waiting for EOF.
        drop(self.child.stdin.take());
        self.observe_exit(false)?;
        self.finish(true)
    }

    /// Kill a still-owned process group and reap its leader.
    ///
    /// This is idempotent after successful completion. A failed group signal
    /// remains an error even if killing only the leader succeeds. Ownership
    /// failures are retained and never followed by a numeric-PID signal.
    pub fn terminate(&mut self) -> io::Result<ExitStatus> {
        if let Some(error) = &self.failure {
            return Err(copy_error(error));
        }
        if let Some(status) = self.status {
            return Ok(status);
        }
        let exited = self.observe_exit(true)?;
        self.finish(exited)
    }

    fn observe_exit(&mut self, nonblocking: bool) -> io::Result<bool> {
        match observe_exit(self.child.id(), nonblocking) {
            Ok(exited) => Ok(exited),
            Err(error) => {
                self.failure = Some(copy_error(&error));
                Err(error)
            }
        }
    }

    // Called only after waitid confirmed ownership without reaping. The caller
    // must keep exclusive reaper ownership through the final Child::wait.
    fn finish(&mut self, already_exited: bool) -> io::Result<ExitStatus> {
        let group_error = signal_group(self.child.id()).err();
        if !already_exited {
            // Also settle the owned leader if it left its original group.
            // Its PID remains reserved until the wait below.
            if let Err(kill_error) = self.child.kill() {
                match self.observe_exit(true) {
                    Ok(true) => {}
                    Ok(false) => return Err(group_error.unwrap_or(kill_error)),
                    Err(_) => {
                        let error = group_error.unwrap_or(kill_error);
                        self.failure = Some(copy_error(&error));
                        return Err(error);
                    }
                }
            }
        }
        let status = match self.child.wait() {
            Ok(status) => status,
            Err(wait_error) => {
                let error = group_error.unwrap_or(wait_error);
                self.failure = Some(copy_error(&error));
                return Err(error);
            }
        };
        self.status = Some(status);
        if let Some(error) = group_error {
            self.failure = Some(copy_error(&error));
            Err(error)
        } else {
            Ok(status)
        }
    }
}

impl Drop for ProcessGroupChild {
    fn drop(&mut self) {
        if self.status.is_none() && self.failure.is_none() {
            let _ = self.terminate();
        }
    }
}

fn copy_error(error: &io::Error) -> io::Error {
    match error.raw_os_error() {
        Some(code) => io::Error::from_raw_os_error(code),
        None => io::Error::new(error.kind(), error.to_string()),
    }
}

// Only the first C int (si_signo) is inspected. This initialized, overallocated
// storage has sufficient size/alignment for the supported siginfo_t layouts:
// Linux: 128 bytes, at most 8-byte alignment; Darwin: 104 bytes/8-byte alignment
// on 64-bit targets (smaller on 32-bit targets). No pointer or union member is
// interpreted. Primary ABI definitions:
// https://github.com/torvalds/linux/blob/v6.18/include/uapi/asm-generic/siginfo.h
// https://github.com/apple-oss-distributions/xnu/blob/main/bsd/sys/signal.h
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[repr(C, align(8))]
struct SiginfoStorage {
    signo: i32,
    rest: [u8; 124],
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
const _: [(); 128] = [(); std::mem::size_of::<SiginfoStorage>()];
#[cfg(any(target_os = "linux", target_os = "macos"))]
const _: [(); 8] = [(); std::mem::align_of::<SiginfoStorage>()];

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn observe_exit(id: u32, nonblocking: bool) -> io::Result<bool> {
    checked_pid(id)?;
    // Constants from Linux include/uapi/linux/wait.h and XNU bsd/sys/wait.h.
    // WNOWAIT keeps the exited leader waitable: do not substitute Child::try_wait.
    const P_PID: i32 = 1;
    const WEXITED: i32 = 4;
    const WNOHANG: i32 = 1;
    #[cfg(target_os = "linux")]
    const WNOWAIT: i32 = 0x0100_0000;
    #[cfg(target_os = "macos")]
    const WNOWAIT: i32 = 0x20;
    let options = WEXITED | WNOWAIT | if nonblocking { WNOHANG } else { 0 };
    loop {
        let mut info = SiginfoStorage {
            signo: 0,
            rest: [0; 124],
        };
        // UNSAFE-LEDGER: FLN-UL-0671
        #[allow(unsafe_code)]
        let result = {
            unsafe extern "C" {
                fn waitid(kind: i32, id: u32, info: *mut SiginfoStorage, options: i32) -> i32;
            }
            // SAFETY: the supported ABI writes at most 128 bytes aligned to at
            // most 8. The entire live buffer is initialized and writable. P_PID
            // selects only our positive child PID; WNOWAIT never reaps it.
            unsafe { waitid(P_PID, id, &mut info, options) }
        };
        if result == 0 {
            if info.signo != 0 {
                return Ok(true);
            }
            if nonblocking {
                return Ok(false);
            }
            return Err(io::Error::other(
                "blocking child observation returned no completion",
            ));
        }
        let error = io::Error::last_os_error();
        if error.kind() != io::ErrorKind::Interrupted {
            return Err(error);
        }
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn checked_pid(id: u32) -> io::Result<i32> {
    i32::try_from(id)
        .ok()
        .filter(|id| *id > 0)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "invalid child process id"))
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn signal_group(id: u32) -> io::Result<()> {
    let id = checked_pid(id)?;
    // Both supported platforms define SIGKILL=9 and ESRCH=3. A group with no
    // remaining members needs no signal, but its leader is still reaped below.
    // UNSAFE-LEDGER: FLN-UL-0670
    #[allow(unsafe_code)]
    let result = {
        unsafe extern "C" {
            fn kill(pid: i32, signal: i32) -> i32;
        }
        // SAFETY: kill accepts integers and no pointers. Its caller just
        // confirmed exclusive ownership with waitid(WNOWAIT); absent an
        // external reaper, the unreaped leader prevents numeric PID reuse.
        unsafe { kill(-id, 9) }
    };
    if result == 0 {
        Ok(())
    } else {
        let error = io::Error::last_os_error();
        if error.raw_os_error() == Some(3) {
            Ok(())
        } else {
            Err(error)
        }
    }
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn unsupported() -> io::Error {
    io::Error::new(
        io::ErrorKind::Unsupported,
        "external-tool process-group cancellation is unavailable on this platform",
    )
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn observe_exit(_id: u32, _nonblocking: bool) -> io::Result<bool> {
    Err(unsupported())
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn signal_group(_id: u32) -> io::Result<()> {
    Err(unsupported())
}

// ---------------------------------------------------------------------------
// Lean C-ABI `IO.Process.*` primitives (`vendor/lean4-src/src/runtime/process.cpp`,
// bead `fln-rc1218-bridge-program-gtxv.17`). Kept inside this FLN-STRUCT-043
// allowlisted module so every production subprocess spawn remains confined.
// ---------------------------------------------------------------------------

#[cfg(any(target_os = "linux", target_os = "macos"))]
const PROCESS_PATH_MAX: usize = 4096;

#[cfg(any(target_os = "linux", target_os = "macos"))]
// UNSAFE-LEDGER: FLN-UL-0710
#[allow(unsafe_code)]
unsafe extern "C" {
    fn getcwd(buf: *mut core::ffi::c_char, size: usize) -> *mut core::ffi::c_char;
    fn chdir(path: *const core::ffi::c_char) -> core::ffi::c_int;
    fn waitpid(pid: i32, status: *mut core::ffi::c_int, options: core::ffi::c_int) -> i32;
    fn setsid() -> i32;
    fn fdopen(fd: core::ffi::c_int, mode: *const core::ffi::c_char) -> *mut core::ffi::c_void;
    fn close(fd: core::ffi::c_int) -> core::ffi::c_int;
    #[link_name = "kill"]
    fn posix_kill(pid: i32, sig: core::ffi::c_int) -> core::ffi::c_int;
}

/// Extract NUL-free bytes (without trailing NUL) from a borrowed Lean `String`,
/// or `None` if an embedded NUL byte is present.
#[cfg(any(target_os = "linux", target_os = "macos"))]
// UNSAFE-LEDGER: FLN-UL-0729
#[allow(unsafe_code)]
unsafe fn lean_string_bytes_no_nul(s: *mut crate::layout::LeanObject) -> Option<Vec<u8>> {
    // SAFETY: `object::string_fields` reads within the live Lean String header/payload.
    let (m_size, _, _, bytes) = unsafe { crate::object::string_fields(s) };
    let nul_at = bytes.iter().position(|&b| b == 0).unwrap_or(m_size);
    if m_size > 0 && nul_at == m_size - 1 {
        Some(bytes[..m_size - 1].to_vec())
    } else {
        None
    }
}

/// Decode a POSIX `waitpid` status into upstream Lean's exit-code convention
/// (`process.cpp:360-367`): exit status for `WIFEXITED`, `128 + WTERMSIG` for
/// `WIFSIGNALED`.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn decode_wait_status(status: core::ffi::c_int) -> u32 {
    let term_sig = status & 0x7f;
    if term_sig == 0 {
        ((status >> 8) & 0xff) as u32
    } else {
        128 + (term_sig as u32)
    }
}

fn stdio_from_tag(tag: u8) -> std::process::Stdio {
    // `enum stdio { PIPED = 0, INHERIT = 1, NUL = 2 }` (`process.cpp:41-45`).
    match tag {
        0 => std::process::Stdio::piped(),
        2 => std::process::Stdio::null(),
        _ => std::process::Stdio::inherit(),
    }
}

/// Decode a POSIX errno into a Lean `IO.Error` without ever passing a null
/// `fname` to `EINTR`/`ENOENT` (which upstream and `stdio::decode_io_error`
/// require to carry a borrowed `String`).
#[cfg(any(target_os = "linux", target_os = "macos"))]
// UNSAFE-LEDGER: FLN-UL-0730
#[allow(unsafe_code)]
unsafe fn decode_process_io_error(
    code: core::ffi::c_int,
    context: &[u8],
) -> *mut crate::layout::LeanObject {
    // SAFETY: `mk_string_from_bytes_impl` reads `context` bytes; `decode_io_error`
    // borrows `fname` (retaining a ref if needed) and we release our temporary ref.
    unsafe {
        if !context.is_empty() || code == crate::stdio::ENOENT || code == crate::stdio::EINTR {
            let fname = crate::export::mk_string_from_bytes_impl(
                context.as_ptr().cast::<core::ffi::c_char>(),
                context.len(),
            );
            let err = crate::stdio::decode_io_error(code, fname);
            crate::rc::dec_ref(fname);
            err
        } else {
            crate::stdio::decode_io_error(code, core::ptr::null_mut())
        }
    }
}

/// `lean_io_process_get_current_dir` (`process.cpp:318-325`).
///
/// # Safety
/// Caller owns the returned `EIO` result object.
// UNSAFE-LEDGER: FLN-UL-0711
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_process_get_current_dir() -> *mut crate::layout::LeanObject {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        // SAFETY: `getcwd` writes at most `PROCESS_PATH_MAX` bytes into our local
        // stack buffer; returned Lean objects are freshly allocated and owned.
        unsafe {
            let mut buf = [0u8; PROCESS_PATH_MAX];
            if getcwd(
                buf.as_mut_ptr().cast::<core::ffi::c_char>(),
                PROCESS_PATH_MAX,
            )
            .is_null()
            {
                crate::stdio::io_result_mk_error(decode_process_io_error(
                    crate::stdio::errno(),
                    b"",
                ))
            } else {
                let n = buf.iter().position(|&b| b == 0).unwrap_or(PROCESS_PATH_MAX);
                crate::stdio::io_result_mk_ok(crate::export::mk_string_from_bytes_impl(
                    buf.as_ptr().cast::<core::ffi::c_char>(),
                    n,
                ))
            }
        }
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    // SAFETY: returns a fresh EIO error object.
    unsafe {
        crate::stdio::io_result_mk_error(crate::stdio::decode_io_error(
            crate::stdio::ENOSYS,
            core::ptr::null_mut(),
        ))
    }
}

/// `lean_io_process_set_current_dir` (`process.cpp:327-333`).
///
/// # Safety
/// `path` is a borrowed live Lean `String`; caller owns the returned `EIO` result.
// UNSAFE-LEDGER: FLN-UL-0712
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_process_set_current_dir(
    path: *mut crate::layout::LeanObject,
) -> *mut crate::layout::LeanObject {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        // SAFETY: `path` is a live borrowed Lean String per contract; `c_bytes`
        // is NUL-terminated before passing to `chdir`.
        unsafe {
            let Some(mut bytes) = lean_string_bytes_no_nul(path) else {
                return crate::stdio::mk_embedded_nul_error(path);
            };
            bytes.push(0);
            if chdir(bytes.as_ptr().cast::<core::ffi::c_char>()) == 0 {
                crate::stdio::io_result_mk_ok(crate::tagged::boxi(0))
            } else {
                crate::stdio::io_result_mk_error(crate::stdio::decode_io_error(
                    crate::stdio::errno(),
                    path,
                ))
            }
        }
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    // SAFETY: returns a fresh EIO error object without dereferencing `path`.
    unsafe {
        let _ = path;
        crate::stdio::io_result_mk_error(crate::stdio::decode_io_error(
            crate::stdio::ENOSYS,
            core::ptr::null_mut(),
        ))
    }
}

/// `lean_io_process_child_pid` (`process.cpp:401-405`).
///
/// # Safety
/// `_cfg` and `child` are borrowed live Lean objects; `child` has the `IO.Process.Child`
/// constructor layout (3 object fields followed by `u32` PID).
// UNSAFE-LEDGER: FLN-UL-0713
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_process_child_pid(
    _cfg: *mut crate::layout::LeanObject,
    child: *mut crate::layout::LeanObject,
) -> u32 {
    let offset = 3 * core::mem::size_of::<*mut crate::layout::LeanObject>();
    // SAFETY: `child` is a live `IO.Process.Child` ctor with `u32` PID at `3 * sizeof(void*)`.
    unsafe { crate::object::ctor_get_scalar::<u32>(child, offset) }
}

/// `lean_io_process_child_wait` (`process.cpp:354-368`).
///
/// # Safety
/// `_cfg` and `child` are borrowed live `IO.Process.Child` objects; caller owns the result.
// UNSAFE-LEDGER: FLN-UL-0714
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_process_child_wait(
    _cfg: *mut crate::layout::LeanObject,
    child: *mut crate::layout::LeanObject,
) -> *mut crate::layout::LeanObject {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        // SAFETY: reads `u32` PID scalar from live `child`, invokes POSIX `waitpid`,
        // and constructs an owned `EIO` result object.
        unsafe {
            let pid = prim_process_child_pid(_cfg, child) as i32;
            let mut status: core::ffi::c_int = 0;
            if waitpid(pid, &mut status, 0) == -1 {
                crate::stdio::io_result_mk_error(decode_process_io_error(
                    crate::stdio::errno(),
                    b"",
                ))
            } else {
                let code = decode_wait_status(status);
                crate::stdio::io_result_mk_ok(crate::tagged::boxi(code as usize))
            }
        }
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    // SAFETY: returns a fresh EIO error object.
    unsafe {
        let _ = (_cfg, child);
        crate::stdio::io_result_mk_error(crate::stdio::decode_io_error(
            crate::stdio::ENOSYS,
            core::ptr::null_mut(),
        ))
    }
}

/// `lean_io_process_child_try_wait` (`process.cpp:370-390`).
///
/// # Safety
/// `_cfg` and `child` are borrowed live `IO.Process.Child` objects; caller owns the result.
// UNSAFE-LEDGER: FLN-UL-0715
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_process_child_try_wait(
    _cfg: *mut crate::layout::LeanObject,
    child: *mut crate::layout::LeanObject,
) -> *mut crate::layout::LeanObject {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        const WNOHANG: core::ffi::c_int = 1;
        // SAFETY: reads `u32` PID scalar from live `child`, invokes nonblocking
        // `waitpid`, and returns an owned `EIO (Option UInt32)` result object.
        unsafe {
            let pid = prim_process_child_pid(_cfg, child) as i32;
            let mut status: core::ffi::c_int = 0;
            let ret = waitpid(pid, &mut status, WNOHANG);
            if ret == -1 {
                crate::stdio::io_result_mk_error(decode_process_io_error(
                    crate::stdio::errno(),
                    b"",
                ))
            } else if ret == 0 {
                // `Option.none` is scalar `box(0)`.
                crate::stdio::io_result_mk_ok(crate::tagged::boxi(0))
            } else {
                let code = decode_wait_status(status);
                let opt_some = crate::object::alloc_ctor(1, 1, 0);
                crate::object::ctor_set(opt_some, 0, crate::tagged::boxi(code as usize));
                crate::stdio::io_result_mk_ok(opt_some)
            }
        }
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    // SAFETY: returns a fresh EIO error object.
    unsafe {
        let _ = (_cfg, child);
        crate::stdio::io_result_mk_error(crate::stdio::decode_io_error(
            crate::stdio::ENOSYS,
            core::ptr::null_mut(),
        ))
    }
}

/// `lean_io_process_child_kill` (`process.cpp:392-399`).
///
/// # Safety
/// `_cfg` and `child` are borrowed live `IO.Process.Child` objects; caller owns the result.
// UNSAFE-LEDGER: FLN-UL-0716
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_process_child_kill(
    _cfg: *mut crate::layout::LeanObject,
    child: *mut crate::layout::LeanObject,
) -> *mut crate::layout::LeanObject {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        const SIGKILL: core::ffi::c_int = 9;
        // SAFETY: reads `pid` and `setsid` scalars from live `child`; rejects
        // non-positive PIDs before signaling so neither process group 0 nor -1 is targeted.
        unsafe {
            let ptr_sz = core::mem::size_of::<*mut crate::layout::LeanObject>();
            let pid = crate::object::ctor_get_scalar::<u32>(child, 3 * ptr_sz) as i32;
            if pid <= 0 {
                return crate::stdio::io_result_mk_error(crate::stdio::decode_io_error(
                    crate::stdio::EINVAL,
                    core::ptr::null_mut(),
                ));
            }
            let min_setsid_sz = core::mem::size_of::<crate::layout::LeanObject>() + 3 * ptr_sz + 5;
            let setsid_flag = if ((*child).m_cs_sz as usize) >= min_setsid_sz {
                crate::object::ctor_get_scalar::<u8>(child, 3 * ptr_sz + 4) != 0
            } else {
                false
            };
            let target = if setsid_flag { -pid } else { pid };
            if posix_kill(target, SIGKILL) == -1 {
                crate::stdio::io_result_mk_error(decode_process_io_error(
                    crate::stdio::errno(),
                    b"",
                ))
            } else {
                crate::stdio::io_result_mk_ok(crate::tagged::boxi(0))
            }
        }
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    // SAFETY: returns a fresh EIO error object.
    unsafe {
        let _ = (_cfg, child);
        crate::stdio::io_result_mk_error(crate::stdio::decode_io_error(
            crate::stdio::ENOSYS,
            core::ptr::null_mut(),
        ))
    }
}

/// `lean_io_process_child_take_stdin` (`process.cpp:549-555`).
///
/// # Safety
/// `_cfg` is borrowed; `lchild` is OWNED (`obj_arg`) and consumed; caller owns the result.
// UNSAFE-LEDGER: FLN-UL-0717
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_process_child_take_stdin(
    _cfg: *mut crate::layout::LeanObject,
    lchild: *mut crate::layout::LeanObject,
) -> *mut crate::layout::LeanObject {
    // SAFETY: `lchild` is an owned live `IO.Process.Child` ctor; its three
    // handle slots are retained before `lchild` is released, and both `pid`
    // and `setsid` scalars are preserved into `child2`.
    unsafe {
        let ptr_sz = core::mem::size_of::<*mut crate::layout::LeanObject>();
        let stdin_h = crate::object::ctor_get(lchild, 0);
        let stdout_h = crate::object::ctor_get(lchild, 1);
        let stderr_h = crate::object::ctor_get(lchild, 2);
        if !crate::tagged::is_scalar(stdin_h) {
            crate::rc::inc_ref_n(stdin_h, 1);
        }
        if !crate::tagged::is_scalar(stdout_h) {
            crate::rc::inc_ref_n(stdout_h, 1);
        }
        if !crate::tagged::is_scalar(stderr_h) {
            crate::rc::inc_ref_n(stderr_h, 1);
        }
        let pid = crate::object::ctor_get_scalar::<u32>(lchild, 3 * ptr_sz);
        let min_setsid_sz = core::mem::size_of::<crate::layout::LeanObject>() + 3 * ptr_sz + 5;
        let setsid_flag = if ((*lchild).m_cs_sz as usize) >= min_setsid_sz {
            crate::object::ctor_get_scalar::<u8>(lchild, 3 * ptr_sz + 4)
        } else {
            0
        };
        crate::rc::dec_ref(lchild);

        let child2 = crate::object::alloc_ctor(0, 3, 5);
        crate::object::ctor_set(child2, 0, crate::tagged::boxi(0));
        crate::object::ctor_set(child2, 1, stdout_h);
        crate::object::ctor_set(child2, 2, stderr_h);
        crate::object::ctor_set_scalar::<u32>(child2, 3 * ptr_sz, pid);
        crate::object::ctor_set_scalar::<u8>(child2, 3 * ptr_sz + 4, setsid_flag);

        let pair = crate::object::alloc_ctor(0, 2, 0);
        crate::object::ctor_set(pair, 0, stdin_h);
        crate::object::ctor_set(pair, 1, child2);
        crate::stdio::io_result_mk_ok(pair)
    }
}

/// `lean_io_process_spawn` (`process.cpp:563-591`).
///
/// # Safety
/// `args` is OWNED (`obj_arg`, layout `IO.Process.SpawnArgs`) and consumed on every path;
/// caller owns the returned `EIO (IO.Process.Child ...)` result.
// UNSAFE-LEDGER: FLN-UL-0718
#[allow(unsafe_code)]
pub(crate) unsafe fn prim_process_spawn(
    args: *mut crate::layout::LeanObject,
) -> *mut crate::layout::LeanObject {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        use std::ffi::OsStr;
        use std::os::fd::IntoRawFd;
        use std::os::unix::ffi::OsStrExt;
        use std::os::unix::process::CommandExt;

        // SAFETY: `args` is an owned live `IO.Process.SpawnArgs` ctor matching
        // `process.cpp:563-586`; all fields are extracted and `args` is settled
        // via `rc::dec_ref` on every path. `pre_exec` invokes only async-signal-safe `setsid(2)`.
        unsafe {
            let ptr_sz = core::mem::size_of::<*mut crate::layout::LeanObject>();
            let stdio_cfg = crate::object::ctor_get(args, 0);
            let stdin_mode = crate::object::ctor_get_scalar::<u8>(stdio_cfg, 0);
            let stdout_mode = crate::object::ctor_get_scalar::<u8>(stdio_cfg, 1);
            let stderr_mode = crate::object::ctor_get_scalar::<u8>(stdio_cfg, 2);

            let cmd_obj = crate::object::ctor_get(args, 1);
            let argv_obj = crate::object::ctor_get(args, 2);
            let cwd_obj = crate::object::ctor_get(args, 3);
            let env_obj = crate::object::ctor_get(args, 4);
            let inherit_env = crate::object::ctor_get_scalar::<u8>(args, 5 * ptr_sz) != 0;
            let do_setsid = crate::object::ctor_get_scalar::<u8>(args, 5 * ptr_sz + 1) != 0;

            let Some(cmd_bytes) = lean_string_bytes_no_nul(cmd_obj) else {
                let err = crate::stdio::mk_embedded_nul_error(cmd_obj);
                crate::rc::dec_ref(args);
                return err;
            };

            let (argv_len, _) = crate::object::array_fields(argv_obj);
            let mut argv_bytes: Vec<Vec<u8>> = Vec::with_capacity(argv_len);
            for idx in 0..argv_len {
                let elem = crate::object::array_get(argv_obj, idx);
                let Some(b) = lean_string_bytes_no_nul(elem) else {
                    let err = crate::stdio::mk_embedded_nul_error(elem);
                    crate::rc::dec_ref(args);
                    return err;
                };
                argv_bytes.push(b);
            }

            let cwd_bytes = if crate::tagged::is_scalar(cwd_obj) {
                None
            } else {
                let inner = crate::object::ctor_get(cwd_obj, 0);
                let Some(b) = lean_string_bytes_no_nul(inner) else {
                    let err = crate::stdio::mk_embedded_nul_error(inner);
                    crate::rc::dec_ref(args);
                    return err;
                };
                Some(b)
            };

            let (env_len, _) = crate::object::array_fields(env_obj);
            let mut env_pairs: Vec<(Vec<u8>, Option<Vec<u8>>)> = Vec::with_capacity(env_len);
            for idx in 0..env_len {
                let pair = crate::object::array_get(env_obj, idx);
                let key_obj = crate::object::ctor_get(pair, 0);
                let val_opt = crate::object::ctor_get(pair, 1);
                let Some(key_b) = lean_string_bytes_no_nul(key_obj) else {
                    let err = crate::stdio::mk_embedded_nul_error(key_obj);
                    crate::rc::dec_ref(args);
                    return err;
                };
                let val_b = if crate::tagged::is_scalar(val_opt) {
                    None
                } else {
                    let inner = crate::object::ctor_get(val_opt, 0);
                    let Some(vb) = lean_string_bytes_no_nul(inner) else {
                        let err = crate::stdio::mk_embedded_nul_error(inner);
                        crate::rc::dec_ref(args);
                        return err;
                    };
                    Some(vb)
                };
                env_pairs.push((key_b, val_b));
            }

            // Ownership of `args` is fully extracted; settle it before spawning.
            crate::rc::dec_ref(args);

            if stdin_mode == 1 {
                let _ = crate::stdio::flush_native_stdout();
            }

            let mut command = Command::new(OsStr::from_bytes(&cmd_bytes));
            for arg in &argv_bytes {
                command.arg(OsStr::from_bytes(arg));
            }
            command
                .stdin(stdio_from_tag(stdin_mode))
                .stdout(stdio_from_tag(stdout_mode))
                .stderr(stdio_from_tag(stderr_mode));
            if let Some(ref cwd) = cwd_bytes {
                command.current_dir(OsStr::from_bytes(cwd));
            }
            if !inherit_env {
                command.env_clear();
            }
            for (k, v) in &env_pairs {
                match v {
                    Some(val) => {
                        command.env(OsStr::from_bytes(k), OsStr::from_bytes(val));
                    }
                    None => {
                        command.env_remove(OsStr::from_bytes(k));
                    }
                }
            }
            if do_setsid {
                // SAFETY: `setsid(2)` is async-signal-safe per POSIX.1-2008 and
                // touches no heap or lock state between fork and exec.
                command.pre_exec(|| {
                    if setsid() < 0 {
                        Err(io::Error::last_os_error())
                    } else {
                        Ok(())
                    }
                });
            }

            let mut child = match command.spawn() {
                Ok(child) => child,
                Err(err) => {
                    let code = err.raw_os_error().unwrap_or(crate::stdio::EIO);
                    return crate::stdio::io_result_mk_error(decode_process_io_error(
                        code, &cmd_bytes,
                    ));
                }
            };

            let pid = child.id();
            let wrap_pipe = |fd: core::ffi::c_int, mode: &'static core::ffi::CStr| {
                let fp = fdopen(fd, mode.as_ptr());
                if fp.is_null() {
                    let code = crate::stdio::errno();
                    let _ = close(fd);
                    Err(code)
                } else {
                    Ok(crate::stdio::io_wrap_handle(fp))
                }
            };

            let parent_stdin = match child.stdin.take() {
                Some(pipe) => match wrap_pipe(pipe.into_raw_fd(), c"w") {
                    Ok(h) => h,
                    Err(code) => {
                        return crate::stdio::io_result_mk_error(decode_process_io_error(
                            code, &cmd_bytes,
                        ));
                    }
                },
                None => crate::tagged::boxi(0),
            };
            let parent_stdout = match child.stdout.take() {
                Some(pipe) => match wrap_pipe(pipe.into_raw_fd(), c"r") {
                    Ok(h) => h,
                    Err(code) => {
                        if !crate::tagged::is_scalar(parent_stdin) {
                            crate::rc::dec_ref(parent_stdin);
                        }
                        return crate::stdio::io_result_mk_error(decode_process_io_error(
                            code, &cmd_bytes,
                        ));
                    }
                },
                None => crate::tagged::boxi(0),
            };
            let parent_stderr = match child.stderr.take() {
                Some(pipe) => match wrap_pipe(pipe.into_raw_fd(), c"r") {
                    Ok(h) => h,
                    Err(code) => {
                        if !crate::tagged::is_scalar(parent_stdin) {
                            crate::rc::dec_ref(parent_stdin);
                        }
                        if !crate::tagged::is_scalar(parent_stdout) {
                            crate::rc::dec_ref(parent_stdout);
                        }
                        return crate::stdio::io_result_mk_error(decode_process_io_error(
                            code, &cmd_bytes,
                        ));
                    }
                },
                None => crate::tagged::boxi(0),
            };

            let r = crate::object::alloc_ctor(0, 3, 5);
            crate::object::ctor_set(r, 0, parent_stdin);
            crate::object::ctor_set(r, 1, parent_stdout);
            crate::object::ctor_set(r, 2, parent_stderr);
            crate::object::ctor_set_scalar::<u32>(r, 3 * ptr_sz, pid);
            crate::object::ctor_set_scalar::<u8>(r, 3 * ptr_sz + 4, u8::from(do_setsid));
            crate::stdio::io_result_mk_ok(r)
        }
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    // SAFETY: settles owned `args` and returns a fresh EIO error object.
    unsafe {
        crate::rc::dec_ref(args);
        crate::stdio::io_result_mk_error(crate::stdio::decode_io_error(
            crate::stdio::ENOSYS,
            core::ptr::null_mut(),
        ))
    }
}

// ---- Safe D2-confined subprocess registry for Golem VM (`IO.Process.*`) ----

struct VmSpawnedChild {
    pid: u32,
    child: Child,
}

static VM_NEXT_CHILD_ID: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);

fn vm_child_registry() -> &'static std::sync::Mutex<
    std::collections::HashMap<u64, std::sync::Arc<std::sync::Mutex<VmSpawnedChild>>>,
> {
    static REG: std::sync::OnceLock<
        std::sync::Mutex<
            std::collections::HashMap<u64, std::sync::Arc<std::sync::Mutex<VmSpawnedChild>>>,
        >,
    > = std::sync::OnceLock::new();
    REG.get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()))
}

fn vm_exit_status_code(status: ExitStatus) -> u32 {
    if let Some(code) = status.code() {
        return code as u32;
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(sig) = status.signal() {
            return (128 + sig) as u32;
        }
    }
    1
}

/// Spawn a child process inside the D2-allowlisted `process.rs` boundary on
/// behalf of Golem's `IO.Process.spawn` intrinsic. Returns an opaque registry
/// handle identifier; no raw OS handles or kernel authority cross the boundary.
#[allow(clippy::too_many_arguments)]
pub fn vm_spawn_process(
    cmd: &str,
    argv: &[String],
    cwd: Option<&str>,
    inherit_env: bool,
    env_updates: &[(String, Option<String>)],
    stdin_tag: u8,
    stdout_tag: u8,
    stderr_tag: u8,
) -> Result<u64, String> {
    let mut command = Command::new(cmd);
    command.args(argv);
    command
        .stdin(stdio_from_tag(stdin_tag))
        .stdout(stdio_from_tag(stdout_tag))
        .stderr(stdio_from_tag(stderr_tag));
    if let Some(dir) = cwd {
        command.current_dir(dir);
    }
    if !inherit_env {
        command.env_clear();
    }
    for (key, val) in env_updates {
        match val {
            Some(v) => {
                command.env(key, v);
            }
            None => {
                command.env_remove(key);
            }
        }
    }
    let child = command
        .spawn()
        .map_err(|err| format!("IO.Process.spawn({cmd}) failed: {err}"))?;
    let pid = child.id();
    let id = VM_NEXT_CHILD_ID.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    vm_child_registry()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(
            id,
            std::sync::Arc::new(std::sync::Mutex::new(VmSpawnedChild { pid, child })),
        );
    Ok(id)
}

/// Read the OS PID of a Golem-spawned child handle.
pub fn vm_child_pid(id: u64) -> Option<u32> {
    let entry = vm_child_registry()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&id)
        .cloned()?;
    let pid = entry.lock().unwrap_or_else(|e| e.into_inner()).pid;
    Some(pid)
}

/// Wait for a Golem-spawned child process, closing stdin first per Lean semantics.
pub fn vm_child_wait(id: u64) -> Result<u32, String> {
    let entry = vm_child_registry()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&id)
        .cloned()
        .ok_or_else(|| "unknown IO.Process.Child handle".to_owned())?;
    let mut guard = entry.lock().unwrap_or_else(|e| e.into_inner());
    drop(guard.child.stdin.take());
    guard
        .child
        .wait()
        .map(vm_exit_status_code)
        .map_err(|err| format!("IO.Process.Child.wait failed: {err}"))
}

/// Non-blocking poll for a Golem-spawned child process.
pub fn vm_child_try_wait(id: u64) -> Result<Option<u32>, String> {
    let entry = vm_child_registry()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&id)
        .cloned()
        .ok_or_else(|| "unknown IO.Process.Child handle".to_owned())?;
    let mut guard = entry.lock().unwrap_or_else(|e| e.into_inner());
    guard
        .child
        .try_wait()
        .map(|opt| opt.map(vm_exit_status_code))
        .map_err(|err| format!("IO.Process.Child.tryWait failed: {err}"))
}

/// Terminate a Golem-spawned child process.
pub fn vm_child_kill(id: u64) -> Result<(), String> {
    let entry = vm_child_registry()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&id)
        .cloned()
        .ok_or_else(|| "unknown IO.Process.Child handle".to_owned())?;
    let mut guard = entry.lock().unwrap_or_else(|e| e.into_inner());
    guard
        .child
        .kill()
        .map_err(|err| format!("IO.Process.Child.kill failed: {err}"))
}

/// Drop the owned stdin pipe of a Golem-spawned child process; returns whether
/// the handle existed.
pub fn vm_child_take_stdin(id: u64) -> bool {
    let Some(entry) = vm_child_registry()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&id)
        .cloned()
    else {
        return false;
    };
    let mut guard = entry.lock().unwrap_or_else(|e| e.into_inner());
    drop(guard.child.stdin.take());
    true
}

#[cfg(test)]
mod tests {
    #![forbid(unsafe_code)]

    use super::*;
    use std::path::{Path, PathBuf};
    use std::process::Stdio;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::time::{Duration, Instant};

    static NEXT: AtomicU64 = AtomicU64::new(0);

    fn directory() -> PathBuf {
        let path = std::env::temp_dir().join(format!(
            "fln-process-group-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed),
        ));
        std::fs::create_dir(&path).expect("private process test directory");
        path
    }

    fn fixture_command(root: &Path, mode: &str) -> Command {
        let mut command = Command::new(std::env::current_exe().expect("test executable"));
        command
            .args(["--exact", "process::tests::child_fixture", "--nocapture"])
            .env("FLN_PROCESS_GROUP_FIXTURE", mode)
            .env("FLN_PROCESS_GROUP_FIXTURE_ROOT", root)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        command
    }

    fn await_file(path: &Path) {
        let deadline = Instant::now() + Duration::from_secs(10);
        while !path.is_file() {
            assert!(
                Instant::now() < deadline,
                "child did not create {}",
                path.display()
            );
            std::thread::sleep(Duration::from_millis(10));
        }
    }

    #[test]
    fn child_fixture() {
        let Ok(mode) = std::env::var("FLN_PROCESS_GROUP_FIXTURE") else {
            return;
        };
        let root = PathBuf::from(std::env::var_os("FLN_PROCESS_GROUP_FIXTURE_ROOT").unwrap());
        if mode == "exit" {
            std::process::exit(17);
        }
        if mode == "parent" || mode == "exited-parent" {
            // The normal tool child inherits the group. The exited-parent
            // fixture intentionally leaves a live descendant behind.
            let mut descendant = fixture_command(&root, "descendant").spawn().unwrap();
            std::fs::write(root.join("parent.pid"), std::process::id().to_string()).unwrap();
            if mode == "exited-parent" {
                await_file(&root.join("descendant.pid"));
                std::process::exit(23);
            }
            let _ = descendant.wait();
        } else {
            std::fs::write(
                root.join(format!("{mode}.pid")),
                std::process::id().to_string(),
            )
            .unwrap();
            std::thread::sleep(Duration::from_secs(30));
        }
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn completion_is_retained_and_repeated_termination_does_not_signal() {
        let root = directory();
        let mut child = ProcessGroupChild::spawn(&mut fixture_command(&root, "exit")).unwrap();
        let status = child.wait().unwrap();
        assert_eq!(status.code(), Some(17));
        assert_eq!(child.try_wait().unwrap(), Some(status));
        assert_eq!(child.terminate().unwrap(), status);
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn cancellation_reaps_the_owned_leader() {
        use std::os::unix::process::ExitStatusExt;
        let root = directory();
        let mut child = ProcessGroupChild::spawn(&mut fixture_command(&root, "parent")).unwrap();
        await_file(&root.join("parent.pid"));
        await_file(&root.join("descendant.pid"));
        assert!(child.try_wait().unwrap().is_none());
        let status = child.terminate().unwrap();
        assert_eq!(status.signal(), Some(9));
        assert_eq!(child.try_wait().unwrap(), Some(status));
        #[cfg(target_os = "linux")]
        assert_descendant_stopped(&root);
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn lost_reaper_ownership_permanently_refuses_signals() {
        let root = directory();
        let mut child = ProcessGroupChild::spawn(&mut fixture_command(&root, "exit")).unwrap();
        // Simulate an embedder violating the exclusive-reaper contract. The
        // public API exposes no Child, but a process-wide waitpid can do this.
        assert_eq!(child.child.wait().unwrap().code(), Some(17));
        assert!(child.try_wait().is_err());
        assert!(child.terminate().is_err());
        assert!(child.wait().is_err());
        drop(child);
    }

    #[cfg(target_os = "linux")]
    fn assert_descendant_stopped(root: &Path) {
        let pid = std::fs::read_to_string(root.join("descendant.pid")).unwrap();
        let path = PathBuf::from(format!("/proc/{}/stat", pid.trim()));
        let deadline = Instant::now() + Duration::from_secs(5);
        loop {
            match std::fs::read_to_string(&path) {
                Err(error) if error.kind() == io::ErrorKind::NotFound => return,
                // ESRCH: the process was reaped between opening and reading
                // its status file.
                Err(error) if error.raw_os_error() == Some(3) => return,
                Ok(stat)
                    if stat
                        .rsplit_once(") ")
                        .is_some_and(|(_, tail)| tail.starts_with('Z')) =>
                {
                    return;
                }
                Ok(_) => {}
                Err(error) => panic!("cannot inspect descendant: {error}"),
            }
            assert!(
                Instant::now() < deadline,
                "tool descendant survived group cancellation"
            );
            std::thread::sleep(Duration::from_millis(10));
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn completed_leader_cannot_leave_a_live_descendant() {
        let root = directory();
        let mut child =
            ProcessGroupChild::spawn(&mut fixture_command(&root, "exited-parent")).unwrap();
        await_file(&root.join("descendant.pid"));
        let deadline = Instant::now() + Duration::from_secs(10);
        let status = loop {
            if let Some(status) = child.try_wait().unwrap() {
                break status;
            }
            assert!(Instant::now() < deadline, "group leader did not exit");
            std::thread::sleep(Duration::from_millis(10));
        };
        assert_eq!(status.code(), Some(23));
        assert_descendant_stopped(&root);
        assert_eq!(child.terminate().unwrap(), status);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn blocking_wait_cleans_an_exited_leaders_descendants() {
        let root = directory();
        let mut child =
            ProcessGroupChild::spawn(&mut fixture_command(&root, "exited-parent")).unwrap();
        assert_eq!(child.wait().unwrap().code(), Some(23));
        assert_descendant_stopped(&root);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn dropping_an_unfinished_job_cancels_its_descendants() {
        let root = directory();
        let child = ProcessGroupChild::spawn(&mut fixture_command(&root, "parent")).unwrap();
        await_file(&root.join("parent.pid"));
        await_file(&root.join("descendant.pid"));
        drop(child);
        assert_descendant_stopped(&root);
    }

    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    #[test]
    fn unsupported_platform_refuses_before_executing() {
        let root = directory();
        let error = ProcessGroupChild::spawn(&mut fixture_command(&root, "parent"))
            .err()
            .expect("no unsupported process-group launch");
        assert_eq!(error.kind(), io::ErrorKind::Unsupported);
        assert!(!root.join("parent.pid").exists());
    }
}
