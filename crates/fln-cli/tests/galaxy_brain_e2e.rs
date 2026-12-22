//! No-Mock CLI E2E verification for `GalaxyBrainCard` (`--galaxy-brain`)
//! across the real compiled `fln` binary (beads `fln-rc1218-bridge-program-gtxv.59`
//! and `fln-rc1218-bridge-program-gtxv.60`).

#![forbid(unsafe_code)]

use std::process::Command;

fn fln_bin() -> &'static str {
    env!("CARGO_BIN_EXE_fln")
}

#[test]
fn galaxy_brain_cli_observer_invariance_schema_and_truncation_e2e() {
    // 1. Default JSON output vs --galaxy-brain=off must be byte-identical and omit galaxy_brain.
    let out_default = Command::new(fln_bin())
        .args(["doctor", "--json"])
        .output()
        .expect("run fln doctor --json");
    assert!(
        out_default.status.success(),
        "fln doctor --json failed: {}",
        String::from_utf8_lossy(&out_default.stderr)
    );
    let out_off = Command::new(fln_bin())
        .args(["doctor", "--json", "--galaxy-brain=off"])
        .output()
        .expect("run fln doctor --json --galaxy-brain=off");
    assert!(out_off.status.success());
    assert_eq!(
        out_default.stdout, out_off.stdout,
        "default output must be byte-identical to --galaxy-brain=off"
    );
    let default_str = String::from_utf8(out_default.stdout).expect("utf-8 stdout");
    assert!(
        !default_str.contains("\"galaxy_brain\""),
        "default JSON must omit galaxy_brain key"
    );

    // 2. Enabled --galaxy-brain JSON emits valid schema + all 5 mandatory card fields.
    let out_on = Command::new(fln_bin())
        .args(["doctor", "--json", "--galaxy-brain"])
        .output()
        .expect("run fln doctor --json --galaxy-brain");
    assert!(
        out_on.status.success(),
        "fln doctor --json --galaxy-brain failed: {}",
        String::from_utf8_lossy(&out_on.stderr)
    );
    let on_str = String::from_utf8(out_on.stdout).expect("utf-8 stdout");
    let marker = "\"galaxy_brain\":";
    let start = on_str
        .find(marker)
        .expect("enabled output must contain galaxy_brain object")
        + marker.len();
    let tail = on_str[start..].trim_end();
    let gb_json = tail.strip_suffix('}').expect("outer JSON closing brace");
    let report = fln_core::galaxy_brain::GalaxyBrainReport::from_canonical_json(gb_json)
        .expect("galaxy_brain JSON must round-trip cleanly through fln-core schema validator");
    assert!(report.enabled);
    assert_eq!(report.cards_truncated, 0);
    assert_eq!(report.cards.len(), 1);
    let card = &report.cards[0];
    assert!(!card.equation().trim().is_empty());
    assert!(!card.substituted().trim().is_empty());
    assert!(!card.intuition().trim().is_empty());
    assert!(!card.assumptions().is_empty());
    assert!(!card.counterfactual().trim().is_empty());

    // 3. FL-INV-07 truncation budget (--galaxy-brain-max-cards=0).
    let out_trunc = Command::new(fln_bin())
        .args([
            "doctor",
            "--json",
            "--galaxy-brain",
            "--galaxy-brain-max-cards=0",
        ])
        .output()
        .expect("run fln doctor with max-cards=0");
    assert!(out_trunc.status.success());
    let trunc_str = String::from_utf8(out_trunc.stdout).expect("utf-8 stdout");
    let t_start = trunc_str.find(marker).expect("galaxy_brain key") + marker.len();
    let t_json = trunc_str[t_start..]
        .trim_end()
        .strip_suffix('}')
        .expect("outer closing brace");
    let trunc_report = fln_core::galaxy_brain::GalaxyBrainReport::from_canonical_json(t_json)
        .expect("truncated report round-trip");
    assert!(trunc_report.enabled);
    assert!(trunc_report.cards.is_empty());
    assert_eq!(trunc_report.cards_truncated, 1);

    // 4. Negative control: invalid --galaxy-brain=maybe returns exit 2 cleanly.
    let out_bad = Command::new(fln_bin())
        .args(["doctor", "--galaxy-brain=maybe"])
        .output()
        .expect("run fln doctor --galaxy-brain=maybe");
    assert_eq!(out_bad.status.code(), Some(2));
    let combined_bad = format!(
        "{}{}",
        String::from_utf8_lossy(&out_bad.stdout),
        String::from_utf8_lossy(&out_bad.stderr)
    );
    assert!(combined_bad.contains("invalid value"));

    // 5. Human-mode observer invariance + enabled rendering.
    let h_def = Command::new(fln_bin())
        .args(["doctor"])
        .output()
        .expect("run fln doctor");
    let h_off = Command::new(fln_bin())
        .args(["doctor", "--galaxy-brain=off"])
        .output()
        .expect("run fln doctor --galaxy-brain=off");
    let h_on = Command::new(fln_bin())
        .args(["doctor", "--galaxy-brain"])
        .output()
        .expect("run fln doctor --galaxy-brain");
    assert!(h_def.status.success() && h_off.status.success() && h_on.status.success());
    assert_eq!(h_def.stdout, h_off.stdout);
    let h_def_str = String::from_utf8(h_def.stdout).expect("utf-8");
    let h_on_str = String::from_utf8(h_on.stdout).expect("utf-8");
    assert!(!h_def_str.contains("galaxy-brain transparency"));
    assert!(h_on_str.contains("galaxy-brain transparency"));
    assert!(h_on_str.contains("counterfactual:"));
}

#[test]
fn verify_galaxy_brain_schema_e2e_python_harness_emits_passing_ndjson() {
    let manifest_dir = fln_core::checked_manifest_dir!();
    let repo_root = manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .expect("repo root above crates/fln-cli");
    let script = repo_root.join("scripts/tribunal/verify_galaxy_brain_schema_e2e.py");
    assert!(script.is_file(), "missing E2E script {}", script.display());

    let output = Command::new("python3")
        .args(["-I", "-S"])
        .arg(&script)
        .arg("--fln")
        .arg(fln_bin())
        .current_dir(repo_root)
        .output()
        .expect("run verify_galaxy_brain_schema_e2e.py");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "verify_galaxy_brain_schema_e2e.py failed (rc={:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        output.status.code()
    );
    let lines: Vec<&str> = stdout.lines().filter(|l| !l.trim().is_empty()).collect();
    assert_eq!(
        lines.len(),
        6,
        "expected 6 NDJSON verdict records, got:\n{stdout}"
    );
    for line in &lines {
        assert!(
            line.contains("\"verdict\": \"pass\""),
            "non-pass NDJSON line: {line}"
        );
        assert!(line.contains("\"timestamp_ms\":"));
        assert!(line.contains("\"elapsed_ms\":"));
        assert!(line.contains("\"default_unchanged\": true"));
        assert!(line.contains("\"missing_field_refused\": true"));
    }
    println!("{stdout}");
}
