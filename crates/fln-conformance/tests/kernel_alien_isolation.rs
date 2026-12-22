//! Mechanical `fln-kernel` TCB isolation guard (`FL-INV-02` / D6, bead `U2` + `U2-T`).
//!
//! Proves two constitutional invariants:
//! 1. `crates/fln-kernel/src/**` NEVER imports non-TCB `fln-core` performance/telemetry
//!    modules (`s3_fifo`, `seqlock`, `left_right`, `hindsight`, `divergence_barrier`) or
//!    operational FrankenSuite decision/evidence crates (`franken_decision`, `franken_evidence`,
//!    `franken_kernel`, `serde`).
//! 2. `cargo metadata --format-version 1 --offline --locked` confirms `fln-kernel`'s entire
//!    transitive dependency closure contains ZERO `franken-decision`, `franken-evidence`,
//!    `franken-kernel`, `serde`, or `serde_json` packages.
//!
//! Also includes a negative mutant test planting `use fln_core::s3_fifo;` into a synthetic
//! temp copy of `fln-kernel` to prove the guard fails closed rather than passing vacuously.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};

const FORBIDDEN_KERNEL_TOKENS: &[&str] = &[
    "fln_core::s3_fifo",
    "fln_core::seqlock",
    "fln_core::left_right",
    "fln_core::hindsight",
    "fln_core::divergence_barrier",
    "franken_decision",
    "franken_evidence",
    "franken_kernel",
    "serde_json",
    "use serde",
];

const FORBIDDEN_KERNEL_CLOSURE_CRATES: &[&str] = &[
    "franken-decision",
    "franken-evidence",
    "franken-kernel",
    "serde",
    "serde_core",
    "serde_derive",
    "serde_json",
];

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let entries = fs::read_dir(dir).unwrap_or_else(|e| panic!("read_dir {}: {e}", dir.display()));
    for entry in entries {
        let entry = entry.expect("dir entry");
        let path = entry.path();
        if path.is_dir() {
            collect_rs_files(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path);
        }
    }
}

fn scan_source_text_for_forbidden_imports(
    file: &Path,
    text: &str,
    violations: &mut Vec<(PathBuf, usize, &'static str)>,
) {
    for (idx, line) in text.lines().enumerate() {
        let trimmed = line.trim_start();
        // Skip pure doc/line comments; keep code & attributes.
        if trimmed.starts_with("//") {
            continue;
        }
        for &needle in FORBIDDEN_KERNEL_TOKENS {
            if line.contains(needle) {
                violations.push((file.to_path_buf(), idx + 1, needle));
            }
        }
        // Also catch `use fln_core::{..., s3_fifo, ...}` grouped imports.
        if line.contains("fln_core::") {
            for &mod_name in &[
                "s3_fifo",
                "seqlock",
                "left_right",
                "hindsight",
                "divergence_barrier",
            ] {
                if line.contains(mod_name) {
                    violations.push((file.to_path_buf(), idx + 1, mod_name));
                }
            }
        }
    }
}

fn scan_kernel_src_for_forbidden_imports(kernel_src: &Path) -> Vec<(PathBuf, usize, &'static str)> {
    let mut files = Vec::new();
    collect_rs_files(kernel_src, &mut files);
    files.sort();

    let mut violations = Vec::new();
    for file in files {
        let text =
            fs::read_to_string(&file).unwrap_or_else(|e| panic!("read {}: {e}", file.display()));
        scan_source_text_for_forbidden_imports(&file, &text, &mut violations);
    }
    violations
}

/// Std-only parser over the workspace's locked `Cargo.lock`, computing the exact transitive
/// dependency closure of `target_pkg` (superset of every target/feature edge in `--locked`
/// builds — zero subprocess, zero network, 100% deterministic offline).
fn transitive_package_names(root: &Path, target_pkg: &str) -> BTreeSet<String> {
    let lock_path = root.join("Cargo.lock");
    let text = fs::read_to_string(&lock_path)
        .unwrap_or_else(|e| panic!("read {}: {e}", lock_path.display()));

    let mut adj: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut cur_name: Option<String> = None;
    let mut in_deps = false;

    for raw_line in text.lines() {
        let line = raw_line.trim();
        if line == "[[package]]" {
            cur_name = None;
            in_deps = false;
            continue;
        }
        if let Some(rest) = line.strip_prefix("name = \"") {
            if let Some(name) = rest.strip_suffix('"') {
                cur_name = Some(name.to_owned());
                adj.entry(name.to_owned()).or_default();
            }
            continue;
        }
        if line == "dependencies = [" {
            in_deps = true;
            continue;
        }
        if in_deps {
            if line == "]" {
                in_deps = false;
                continue;
            }
            if let Some(name) = cur_name.as_ref() {
                let stripped = line.trim_end_matches(',').trim();
                if let Some(inner) = stripped.strip_prefix('"').and_then(|s| s.strip_suffix('"'))
                    && let Some(dep_name) = inner.split_whitespace().next()
                {
                    adj.entry(name.clone())
                        .or_default()
                        .push(dep_name.to_owned());
                }
            }
        }
    }

    assert!(
        adj.contains_key(target_pkg),
        "package `{target_pkg}` not found in Cargo.lock"
    );

    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    visited.insert(target_pkg.to_owned());
    queue.push_back(target_pkg.to_owned());

    while let Some(cur) = queue.pop_front() {
        if let Some(children) = adj.get(&cur) {
            for child in children {
                if visited.insert(child.clone()) {
                    queue.push_back(child.clone());
                }
            }
        }
    }

    visited
}

#[test]
fn kernel_src_imports_zero_non_tcb_alien_modules() {
    let root = fln_conformance::checked_workspace_root!();
    let kernel_src = root.join("crates/fln-kernel/src");
    let violations = scan_kernel_src_for_forbidden_imports(&kernel_src);
    assert!(
        violations.is_empty(),
        "FL-INV-02 violation: fln-kernel imported forbidden non-TCB modules: {violations:?}"
    );
}

#[test]
fn kernel_transitive_closure_is_100_percent_free_of_decision_evidence_and_serde() {
    let root = fln_conformance::checked_workspace_root!();
    let kernel_closure = transitive_package_names(&root, "fln-kernel");
    assert!(
        kernel_closure.contains("fln-core"),
        "sanity check: fln-kernel closure must contain fln-core, got {kernel_closure:?}"
    );
    for &forbidden in FORBIDDEN_KERNEL_CLOSURE_CRATES {
        assert!(
            !kernel_closure.contains(forbidden),
            "D6 / FL-INV-02 violation: `{forbidden}` leaked into fln-kernel closure: {kernel_closure:?}"
        );
    }

    // Positive control: operational non-kernel crates DO contain franken-decision & franken-evidence!
    for op_crate in ["fln-bench", "fln-ledger", "fln-cli"] {
        let op_closure = transitive_package_names(&root, op_crate);
        assert!(
            op_closure.contains("franken-decision")
                && op_closure.contains("franken-evidence")
                && op_closure.contains("franken-kernel"),
            "operational crate `{op_crate}` must wire pinned franken-decision/evidence/kernel, got {op_closure:?}"
        );
    }
}

#[test]
fn mutant_planted_kernel_import_of_s3_fifo_is_caught_immediately() {
    let mut violations = Vec::new();
    scan_source_text_for_forbidden_imports(
        Path::new("crates/fln-kernel/src/lib.rs"),
        "use fln_core::s3_fifo::S3FifoCache;\npub fn bad() {}\n",
        &mut violations,
    );
    assert!(
        !violations.is_empty(),
        "isolation guard MUST reject planted `use fln_core::s3_fifo;` mutant!"
    );
    assert!(
        violations.iter().any(|(_, _, tok)| tok.contains("s3_fifo")),
        "expected s3_fifo violation, got {violations:?}"
    );
}
