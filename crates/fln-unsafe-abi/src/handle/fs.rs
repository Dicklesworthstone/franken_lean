//! Concrete safe doors for the pinned Handle filesystem rows.
//! Native packed IO.Result never escapes as the checked logical IO result.

use super::{Obj, canonical_stdio_string, native_stdio_ctor_shape, stdio_result_transport};

mod bytes;
mod control;
mod directory;
mod metadata;
mod read;

/// A bounded file-read failure. Consumed counts refer to original file bytes.
/// getLine includes its input-cap lookahead and counts recovered UTF-8 output;
/// counted read checks its entire requested size before any cursor effect.
/// Resource stops do not rewind an already advanced cursor.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FileReadError {
    InvalidHandle,
    InvalidWorld,
    InvalidCount,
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
        errno: i32,
        bytes_consumed: usize,
    },
    MalformedResult {
        bytes_consumed: usize,
    },
}

/// Invalid inputs are rejected before filesystem effects. The remaining
/// failures describe an attempted filesystem operation and promise no rollback.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FileIoError {
    InvalidFilename,
    InvalidMode,
    InvalidHandle,
    InvalidString,
    InvalidByteArray,
    InvalidWorld,
    MalformedOpenResult,
    UnrepresentableWrite { errno: i32, bytes_written: usize },
    MalformedWriteResult { bytes_written: usize },
    UnrepresentableFlush { errno: i32 },
    MalformedFlushResult,
    UnrepresentableControl { errno: i32 },
    MalformedControlResult,
    MalformedDirectoryResult,
    MalformedMetadataResult,
    MalformedPathResult,
    MalformedEnvironmentResult,
    MalformedPathMutationResult,
}

impl Obj {
    /// Create one directory through the epoch's native primitive. Both the
    /// filename and world are validated before effects; an existing path is
    /// an ordinary IO error, not an idempotent success.
    pub fn try_create_dir(filename: &Obj, world: &Obj) -> Result<Obj, FileIoError> {
        path_mutation(&[filename], world, || {
            Obj(crate::export::export_lean_io_create_dir(filename.0))
        })
    }

    /// Remove one empty directory. This preserves the native nonempty/missing
    /// path errors and does not recursively remove its contents.
    pub fn try_remove_dir(filename: &Obj, world: &Obj) -> Result<Obj, FileIoError> {
        path_mutation(&[filename], world, || {
            Obj(crate::export::export_lean_io_remove_dir(filename.0))
        })
    }

    /// Unlink one file through the epoch primitive, preserving its libuv-style
    /// error code and filename rather than substituting a host Rust error.
    pub fn try_remove_file(filename: &Obj, world: &Obj) -> Result<Obj, FileIoError> {
        path_mutation(&[filename], world, || {
            Obj(crate::export::export_lean_io_remove_file(filename.0))
        })
    }

    /// Rename a borrowed source path to a borrowed destination path. Both are
    /// checked before the native call, whose replacement and error semantics
    /// are retained, including the synthesized two-path error filename.
    pub fn try_rename(from: &Obj, to: &Obj, world: &Obj) -> Result<Obj, FileIoError> {
        path_mutation(&[from, to], world, || {
            Obj(crate::export::export_lean_io_rename(from.0, to.0))
        })
    }

    /// Create a hard link through the epoch primitive. The source path owns
    /// error attribution; a successful result does not copy file contents.
    pub fn try_hard_link(from: &Obj, to: &Obj, world: &Obj) -> Result<Obj, FileIoError> {
        path_mutation(&[from, to], world, || {
            Obj(crate::export::export_lean_io_hard_link(from.0, to.0))
        })
    }

    /// Observe the process working directory at the point the world action is
    /// executed. The native String or IO.Error is validated into the same
    /// neutral packet as file reads; it never supplies a logical FilePath.
    pub fn try_current_dir(world: &Obj) -> Result<Obj, FileIoError> {
        if !world.is_scalar() || world.unbox() != 0 {
            return Err(FileIoError::InvalidWorld);
        }
        let result = Obj(crate::export::export_lean_io_current_dir());
        string_result_transport(&result).ok_or(FileIoError::MalformedPathResult)
    }

    /// Read the epoch's monotonic clock in milliseconds. The result is an
    /// owned native Nat, sampled only after validating the world token.
    pub fn try_mono_ms_now(world: &Obj) -> Result<Obj, FileIoError> {
        if !world.is_scalar() || world.unbox() != 0 {
            return Err(FileIoError::InvalidWorld);
        }
        Ok(Obj(crate::export::export_lean_io_mono_ms_now()))
    }

    /// Read the same monotonic clock in nanoseconds, without changing its
    /// epoch or truncating a result that needs the native big-Nat layout.
    pub fn try_mono_nanos_now(world: &Obj) -> Result<Obj, FileIoError> {
        if !world.is_scalar() || world.unbox() != 0 {
            return Err(FileIoError::InvalidWorld);
        }
        Ok(Obj(crate::export::export_lean_io_mono_nanos_now()))
    }

    /// Resolve a canonical String path using the native epoch primitive.
    /// Its C ABI consumes its filename, whereas this safe source door borrows
    /// it: transfer a retained reference and preserve every caller alias.
    /// Missing paths and embedded NUL retain the primitive's exact IO errors.
    pub fn try_real_path(filename: &Obj, world: &Obj) -> Result<Obj, FileIoError> {
        if !world.is_scalar() || world.unbox() != 0 {
            return Err(FileIoError::InvalidWorld);
        }
        if !canonical_stdio_string(filename) {
            return Err(FileIoError::InvalidFilename);
        }
        let result = Obj(crate::export::export_lean_io_realpath(
            filename.clone_ref().into_raw(),
        ));
        string_result_transport(&result).ok_or(FileIoError::MalformedPathResult)
    }

    /// Read an environment variable without consuming its borrowed name.
    /// The owned neutral pair is [present Bool, value String]; absence and a
    /// present empty value remain distinct. The native Option layout is fully
    /// checked here and is never treated as a logical Option constructor.
    pub fn try_get_env(variable: &Obj, world: &Obj) -> Result<Obj, FileIoError> {
        if !world.is_scalar() || world.unbox() != 0 {
            return Err(FileIoError::InvalidWorld);
        }
        if !canonical_stdio_string(variable) {
            return Err(FileIoError::InvalidString);
        }
        let result = Obj(crate::export::export_lean_io_getenv(variable.0));
        let value = if result.is_scalar() && result.unbox() == 0 {
            None
        } else if native_stdio_ctor_shape(&result, 1, 1, 0) {
            let value = result
                .try_ctor_child(0)
                .filter(canonical_stdio_string)
                .ok_or(FileIoError::MalformedEnvironmentResult)?;
            Some(value)
        } else {
            return Err(FileIoError::MalformedEnvironmentResult);
        };
        Ok(Obj::mk_ctor(
            0,
            vec![
                Obj::mk_nat(usize::from(value.is_some())),
                value.unwrap_or_else(|| Obj::mk_string("")),
            ],
            &[],
        ))
    }

    /// Whether this object owns exactly a native FILE Handle. No raw pointer
    /// escapes and no external finalizer or callback is invoked.
    pub fn is_file_handle(&self) -> bool {
        // SAFETY: Obj guarantees a scalar or live object; the observer checks
        // its category and exact external class before reading its FILE.
        // UNSAFE-LEDGER: FLN-UL-0631
        #[allow(unsafe_code)]
        unsafe {
            crate::stdio::is_native_file_handle(self.0)
        }
    }

    /// Observe whether this exact native Handle refers to a terminal. The
    /// borrowed Handle and world scalar zero are checked before calling the
    /// existing epoch primitive; no stream callback or foreign object runs.
    pub fn try_file_is_tty(&self, world: &Obj) -> Result<bool, FileIoError> {
        if !world.is_scalar() || world.unbox() != 0 {
            return Err(FileIoError::InvalidWorld);
        }
        if !self.is_file_handle() {
            return Err(FileIoError::InvalidHandle);
        }
        Ok(crate::export::export_lean_io_prim_handle_is_tty(self.0) != 0)
    }

    /// Open the canonical String filename with exact Mode ordinal 0..=4 and
    /// world scalar zero. Filename NUL is the pin's logical invalidArgument
    /// error, not a truncated host path. Mode.write can truncate immediately.
    ///
    /// The owned neutral record has seven object fields:
    /// [payload, success, errorTag, osCode, hasFilename, filename, details].
    /// Success payload is the native Handle, all error fields zero/empty;
    /// failure payload is scalar zero and the validated native error data.
    /// This is neither a logical Handle constructor nor EST.Out.
    pub fn try_file_open(filename: &Obj, mode: &Obj, world: &Obj) -> Result<Obj, FileIoError> {
        if !world.is_scalar() || world.unbox() != 0 {
            return Err(FileIoError::InvalidWorld);
        }
        if !mode.is_scalar() || mode.unbox() > 4 {
            return Err(FileIoError::InvalidMode);
        }
        if !canonical_stdio_string(filename) {
            return Err(FileIoError::InvalidFilename);
        }
        // All input checks precede runtime initialization and filesystem work.
        // Reuse the pin's one-time SIGPIPE policy for file-only embeddings.
        crate::stdio::initialize_io_signals();
        // SAFETY: mode is bounded and filename satisfies String's full law;
        // primitive borrows it and transfers one owned native result here.
        // UNSAFE-LEDGER: FLN-UL-0632
        #[allow(unsafe_code)]
        let result = unsafe { Obj(crate::stdio::prim_handle_mk(filename.0, mode.unbox() as u8)) };
        file_result_transport(&result, true).ok_or(FileIoError::MalformedOpenResult)
    }

    /// Write exact String content bytes (including embedded NUL) to this
    /// borrowed native Handle. Success matches fwrite, not fflush/fsync;
    /// final close remains reference-count driven and ignores close errors.
    ///
    /// Returns the same seven-field neutral transport as try_file_open, with
    /// Unit scalar zero as success payload. A post-write failure retains the
    /// byte count reported by fwrite and may follow a visible prefix.
    pub fn try_file_put_str(&self, text: &Obj, world: &Obj) -> Result<Obj, FileIoError> {
        if !world.is_scalar() || world.unbox() != 0 {
            return Err(FileIoError::InvalidWorld);
        }
        if !canonical_stdio_string(text) {
            return Err(FileIoError::InvalidString);
        }
        if !self.is_file_handle() {
            return Err(FileIoError::InvalidHandle);
        }
        crate::stdio::initialize_io_signals();
        // SAFETY: exact Handle and canonical String established above, both
        // borrowed. No user-provided function pointer is called.
        // UNSAFE-LEDGER: FLN-UL-0633
        #[allow(unsafe_code)]
        let result = unsafe { crate::stdio::checked_handle_put_str(self.0, text.0) }.map_err(
            |(errno, bytes_written)| FileIoError::UnrepresentableWrite {
                errno,
                bytes_written,
            },
        )?;
        let (result, bytes_written) = result.ok_or(FileIoError::InvalidHandle)?;
        let result = Obj(result);
        file_result_transport(&result, false)
            .ok_or(FileIoError::MalformedWriteResult { bytes_written })
    }

    /// Flush this borrowed native Handle's buffered output through fflush.
    /// This does not close the Handle or promise fsync durability. Failure
    /// follows an attempted flush and carries no rollback or byte-count claim.
    ///
    /// Returns the same seven-field neutral transport as try_file_open, with
    /// Unit scalar zero as the success payload.
    pub fn try_file_flush(&self, world: &Obj) -> Result<Obj, FileIoError> {
        if !world.is_scalar() || world.unbox() != 0 {
            return Err(FileIoError::InvalidWorld);
        }
        if !self.is_file_handle() {
            return Err(FileIoError::InvalidHandle);
        }
        crate::stdio::initialize_io_signals();
        // SAFETY: the exact live Handle and world0 were checked before any
        // effect. The helper borrows its FILE and returns one owned result.
        // UNSAFE-LEDGER: FLN-UL-0660
        #[allow(unsafe_code)]
        let result = unsafe { crate::stdio::checked_handle_flush(self.0) }
            .map_err(|errno| FileIoError::UnrepresentableFlush { errno })?
            .ok_or(FileIoError::InvalidHandle)?;
        let result = Obj(result);
        file_result_transport(&result, false).ok_or(FileIoError::MalformedFlushResult)
    }
}

fn path_mutation(
    filenames: &[&Obj],
    world: &Obj,
    call: impl FnOnce() -> Obj,
) -> Result<Obj, FileIoError> {
    if !world.is_scalar() || world.unbox() != 0 {
        return Err(FileIoError::InvalidWorld);
    }
    if filenames
        .iter()
        .any(|filename| !canonical_stdio_string(filename))
    {
        return Err(FileIoError::InvalidFilename);
    }
    // Existing safe ABI exports borrow every filename. Embedded NUL is still
    // passed to their checked path parser, which returns the pin's IO error.
    let result = call();
    file_result_transport(&result, false).ok_or(FileIoError::MalformedPathMutationResult)
}

fn file_result_transport(result: &Obj, handle_success: bool) -> Option<Obj> {
    if result.is_scalar() || result.header().tag > 1 {
        return None;
    }
    let success = result.header().tag == 0;
    if !native_stdio_ctor_shape(result, u8::from(!success), 1, 0) {
        return None;
    }
    if success {
        let payload = result.try_ctor_child(0)?;
        if if handle_success {
            !payload.is_file_handle()
        } else {
            !payload.is_scalar() || payload.unbox() != 0
        } {
            return None;
        }
        return Some(file_success_transport(payload));
    }
    // Reuse the complete nineteen-constructor packed error validation. No
    // error value is interpreted as an owned native Handle.
    let error = stdio_result_transport(result)?;
    let mut fields = Vec::with_capacity(7);
    fields.push(Obj::mk_nat(0));
    for field in 0..6 {
        fields.push(error.try_ctor_child(field)?);
    }
    Some(Obj::mk_ctor(0, fields, &[]))
}

fn file_success_transport(payload: Obj) -> Obj {
    Obj::mk_ctor(
        0,
        vec![
            payload,
            Obj::mk_nat(1),
            Obj::mk_nat(0),
            Obj::mk_nat(0),
            Obj::mk_nat(0),
            Obj::mk_string(""),
            Obj::mk_string(""),
        ],
        &[],
    )
}

fn string_result_transport(result: &Obj) -> Option<Obj> {
    if result.is_scalar() {
        return None;
    }
    if result.header().tag == 1 {
        return file_result_transport(result, false);
    }
    if !native_stdio_ctor_shape(result, 0, 1, 0) {
        return None;
    }
    let payload = result.try_ctor_child(0)?;
    if !canonical_stdio_string(&payload) {
        return None;
    }
    Some(file_success_transport(payload))
}

#[cfg(test)]
mod tests;
