//! No-mock README.md truth-surface & CLI smoke E2E driver (bead fln-rc1218-bridge-program-gtxv.6).
//!
//! Invokes `scripts/tribunal/verify_readme_examples.py` against the freshly built
//! `fln` binary from `CARGO_BIN_EXE_fln`, asserting every NDJSON check passes.

#![forbid(unsafe_code)]

use std::path::PathBuf;
use std::process::Command;

#[test]
fn verify_readme_examples_python_harness_emits_passing_ndjson() {
    let fln = PathBuf::from(env!("CARGO_BIN_EXE_fln"));
    let manifest_dir = fln_core::checked_manifest_dir!();
    let repo_root = manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root above crates/fln-cli");
    let script = repo_root.join("scripts/tribunal/verify_readme_examples.py");
    assert!(
        script.is_file(),
        "missing README verification script at {}",
        script.display()
    );

    let out = Command::new("python3")
        .arg("-I")
        .arg("-S")
        .arg(&script)
        .arg("--fln")
        .arg(&fln)
        .current_dir(repo_root)
        .output()
        .expect("spawn verify_readme_examples.py");

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "verify_readme_examples.py failed (status {:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        out.status.code()
    );
    let records: Vec<&str> = stdout.lines().filter(|l| !l.trim().is_empty()).collect();
    assert!(
        records.len() >= 14,
        "expected >= 14 NDJSON records from verify_readme_examples.py, got {}:\n{stdout}",
        records.len()
    );
    for rec in &records {
        assert!(
            rec.contains("\"schema\":\"fln.readme-smoke-e2e/1\"")
                && rec.contains("\"passed\":true"),
            "unexpected NDJSON record: {rec}"
        );
    }
}
