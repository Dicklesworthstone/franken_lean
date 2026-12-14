//! Copies of this package's binaries that a test runs from its own directory.
#![forbid(unsafe_code)]

use std::path::Path;
use std::process::Command;
use std::time::Duration;

/// Copies the executable at `from` to `to` and returns once the copy runs.
pub fn copy_executable(from: &Path, to: &Path) {
    std::fs::copy(from, to)
        .unwrap_or_else(|error| panic!("copy {} to {}: {error}", from.display(), to.display()));
    settle_executable(to);
}

/// Returns once `path` runs, retrying while Linux refuses it as busy.
///
/// A copy is open for writing while `std::fs::copy` runs. A sibling test thread that forks in that
/// window hands the write descriptor to its child, and executing the copy fails with ETXTBSY until
/// that child calls `execve`. The descriptor is gone once every such child has, so after one run
/// of the copy succeeds no later run can meet it. `lake` and `lean` answer `--version` without
/// reading any input.
pub fn settle_executable(path: &Path) {
    for _ in 0..200 {
        match Command::new(path).arg("--version").output() {
            Ok(output) => {
                assert!(
                    output.status.success(),
                    "{} --version: {output:?}",
                    path.display()
                );
                return;
            }
            Err(error) if error.kind() == std::io::ErrorKind::ExecutableFileBusy => {
                std::thread::sleep(Duration::from_millis(50));
            }
            Err(error) => panic!("{} --version: {error}", path.display()),
        }
    }
    panic!("{} stayed busy for 10 s", path.display());
}
