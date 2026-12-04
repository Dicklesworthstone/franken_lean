//! Publish the retained CLI response after native stdout effects. Lean's
//! runtime uses C stdio, while this host uses Rust's independent stdout buffer.

use crate::MultiplexerOutput;
use std::io::Write;
use std::ops::{Deref, DerefMut};
use std::process::ExitCode;
use std::sync::atomic::{AtomicBool, Ordering};

static CLI_PROCESS_SKIP_EXIT_DROP: AtomicBool = AtomicBool::new(false);

/// Opt into deferring teardown of large in-memory imported `.olean` worlds
/// until OS process exit (bead `fln-f0ux`, item 5).
///
/// Only one-shot CLI entry points (`fln`, `lean`) call this before flushing
/// stdout/stderr and exiting; library callers, tests, `lake`, and `serve-lsp` /
/// `--server` leave it disabled so every allocation drops normally.
pub fn enable_cli_process_exit_fast_drop() {
    CLI_PROCESS_SKIP_EXIT_DROP.store(true, Ordering::Relaxed);
}

pub(crate) fn cli_process_exit_fast_drop_enabled() -> bool {
    CLI_PROCESS_SKIP_EXIT_DROP.load(Ordering::Relaxed)
}

/// Pure-memory wrapper that skips `Drop` on one-shot CLI process exit when
/// [`enable_cli_process_exit_fast_drop`] is active, letting the OS reclaim the
/// address space after stdout and stderr have been flushed.
///
/// Must only wrap pure in-memory data structures holding no open file handles,
/// locks, or temporary-file cleanup guards.
pub(crate) struct CliFastExit<T> {
    value: Option<T>,
    skip_drop: bool,
}

impl<T> CliFastExit<T> {
    pub(crate) fn new(value: T) -> Self {
        Self::with_skip(value, cli_process_exit_fast_drop_enabled())
    }

    pub(crate) const fn with_skip(value: T, skip_drop: bool) -> Self {
        Self {
            value: Some(value),
            skip_drop,
        }
    }
}

impl<T> Deref for CliFastExit<T> {
    type Target = T;

    fn deref(&self) -> &Self::Target {
        self.value
            .as_ref()
            .expect("CliFastExit value is only taken during Drop")
    }
}

impl<T> DerefMut for CliFastExit<T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.value
            .as_mut()
            .expect("CliFastExit value is only taken during Drop")
    }
}

impl<T> Drop for CliFastExit<T> {
    fn drop(&mut self) {
        if self.skip_drop
            && let Some(value) = self.value.take()
        {
            std::mem::forget(value);
        }
    }
}

/// Write a completed response and return its process status.
///
/// Native stdout must be flushed first: otherwise a pipe can receive the
/// rendered result before the native writes which produced it. This is a host
/// publication boundary, not a change to individual Lean writes or capture
/// semantics. Any flush/write failure returns status 1; accepted native bytes
/// cannot be rolled back and the evaluated program is never executed again.
pub fn write_output(output: MultiplexerOutput) -> ExitCode {
    if fln::flush_native_stdout().is_err() {
        return ExitCode::from(1);
    }
    let mut stdout = std::io::stdout().lock();
    if stdout
        .write_all(output.stdout.as_bytes())
        .and_then(|()| stdout.flush())
        .is_err()
    {
        return ExitCode::from(1);
    }
    let mut stderr = std::io::stderr().lock();
    if stderr
        .write_all(output.stderr.as_bytes())
        .and_then(|()| stderr.flush())
        .is_err()
    {
        return ExitCode::from(1);
    }
    ExitCode::from(output.exit_code)
}

#[cfg(test)]
mod tests;
