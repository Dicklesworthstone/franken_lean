//! File-scale T2/T3 declaration-identity differential against the pinned Reference
//! (beads `fln-file-scale-t2-differential-5f1b`, `fln-t2-baseline-identity-z90j`,
//! `fln-t2-baseline-identity-test-q7nm`, plan §18.2).
//!
//! * `file_scale_t2_differential_matches_ratchet_and_controls` (`PinRig::FileScaleT2Differential`):
//!   executes the shared `fln_conformance::t2_differential::runner` in read-only `RunMode::Verify`
//!   (never honoring `FLN_T2_LEDGER_WRITE`) over all four declared populations (`source_ladder`,
//!   `ordinary_probe`, `local_imports`, `upstream_elab`), runs the path-spelling executable-identity
//!   control and all four live negative/trivia/artifact-corruption/crash-resume controls, and
//!   verifies the checked-in v2 ratchet ledger at
//!   `crates/fln-conformance/evidence/t2_differential/ledger.tsv`.
//! * `t2_differential_cli_process_boundary_identity_and_migration_controls`:
//!   invokes the real `t2-differential` CLI binary on isolated baseline/checkpoint copies with a
//!   sentinel-guarded `--pin-lean`, proving typed distinct pre-work refusals for tag, commit,
//!   normalizer, duplicate/missing header, legacy/unsupported schema, changed source, mixed-epoch
//!   resume, partial checkpoint record, forbidden silent overwrite, and migration-failure baseline
//!   preservation.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use fln_conformance::pin;
use fln_conformance::t2_differential::runner::{
    FLOOR_LOCAL_IMPORTS, FLOOR_ORDINARY_PROBE, FLOOR_SOURCE_LADDER, FLOOR_UPSTREAM_ELAB, RunMode,
    RunOptions, collect_canonical_population, run_file_scale_differential,
};
use fln_conformance::t2_differential::{
    CheckpointJournal, LEDGER_SCHEMA, LEGACY_LEDGER_SCHEMA_V1, ObservedFileRow, SideVerdict,
    T2ExecutableIdentity, T2LedgerRow, T2NormalizerId, T2RatchetLedger, TierStatus, scratch_root,
};

fn require_reference_env() -> bool {
    matches!(
        std::env::var("FLN_REQUIRE_REFERENCE").ok().as_deref(),
        Some(v) if !v.is_empty() && v != "0"
    )
}

#[test]
fn file_scale_t2_differential_matches_ratchet_and_controls() {
    let rig = pin::RigRun::new(pin::PinRig::FileScaleT2Differential);
    let Some(pin_lean) = pin::pinned_lean() else {
        if require_reference_env() {
            panic!("FLN_REQUIRE_REFERENCE is set, but pinned Reference lean was not found");
        }
        eprintln!(
            "{}",
            rig.typed_skip()
                .expect("record typed skip for FileScaleT2Differential")
        );
        return;
    };

    // Path-spelling control on the live pinned Reference executable:
    // canonical `bin/lean` vs equivalent `lib/lean/../../bin/lean` must agree on
    // resolved path and real executable content digest while recording supplied paths.
    let canonical_id =
        T2ExecutableIdentity::inspect(&pin_lean).expect("inspect canonical pin lean");
    if let Some(toolchain_root) = canonical_id.resolved_path.parent().and_then(|p| p.parent()) {
        let equivalent = toolchain_root.join("lib/lean/../../bin/lean");
        if equivalent.is_file() {
            let eq_id =
                T2ExecutableIdentity::inspect(&equivalent).expect("inspect equivalent pin path");
            assert_ne!(
                canonical_id.supplied_path, eq_id.supplied_path,
                "equivalent spelling must retain distinct supplied_path"
            );
            assert!(
                canonical_id.same_executable(&eq_id),
                "equivalent path spelling must resolve to identical executable digest"
            );
        }
    }

    let root = pin::workspace_root();
    let pin_tag = pin::pinned_tag().expect("SUITE.lock reference tag");
    let pin_commit = pin::pinned_commit().expect("SUITE.lock reference commit");
    let run_dir = scratch_root("file-scale-verify").expect("create distinct run dir");
    let default_log = run_dir.join("events.jsonl");
    let log_path = std::env::var("FLN_T2_LOG_PATH")
        .ok()
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or(default_log);

    // Ordinary verification is strictly read-only (`RunMode::Verify`); never honor
    // `FLN_T2_LEDGER_WRITE` in verification.
    let options = RunOptions {
        workers: 4,
        mode: RunMode::Verify { ledger_path: None },
        normalizer: T2NormalizerId::V1,
        log_path: Some(log_path.clone()),
        resume_path: None,
        allow_partial_resume: false,
    };

    let summary = run_file_scale_differential(&root, &pin_lean, &pin_tag, &pin_commit, &options)
        .unwrap_or_else(|error| panic!("file_scale_t2_differential failed: {error}"));

    assert!(log_path.is_file(), "machine-readable event log must exist");
    assert_eq!(summary.identity.pin_tag, pin_tag);
    assert_eq!(summary.identity.pin_commit, pin_commit);
    assert_eq!(summary.identity.normalizer, T2NormalizerId::V1);
    assert!(
        summary
            .per_family
            .get("source_ladder")
            .is_some_and(|s| s.total >= FLOOR_SOURCE_LADDER),
        "source_ladder floor unmet"
    );
    assert!(
        summary
            .per_family
            .get("ordinary_probe")
            .is_some_and(|s| s.total >= FLOOR_ORDINARY_PROBE),
        "ordinary_probe floor unmet"
    );
    assert!(
        summary
            .per_family
            .get("local_imports")
            .is_some_and(|s| s.total >= FLOOR_LOCAL_IMPORTS),
        "local_imports floor unmet"
    );
    assert!(
        summary
            .per_family
            .get("upstream_elab")
            .is_some_and(|s| s.total >= FLOOR_UPSTREAM_ELAB),
        "upstream_elab floor unmet"
    );

    eprintln!(
        "file_scale_t2_differential: pin={} commit={} normalizer={} population={} pin_exe={} (resolved={}, digest={}) native_digest={} total={}",
        summary.identity.pin_tag,
        summary.identity.pin_commit,
        summary.identity.normalizer.as_str(),
        &summary.identity.population_digest[..16],
        summary.pin_executable.supplied_path.display(),
        summary.pin_executable.resolved_path.display(),
        &summary.pin_executable.content_digest[..16],
        &summary.binary_digest[..16],
        summary.observed.len()
    );
    for (family, s) in &summary.per_family {
        eprintln!(
            "  family={family:<15} total={:<3} both_accept={:<3} both_reject={:<2} native_rejects={:<2} false_accept={} inconclusive={} primary_t2_id={:<3} full_t2_id={:<3} t3_id={:<3}",
            s.total,
            s.both_accept,
            s.both_reject,
            s.native_rejects,
            s.false_accept,
            s.inconclusive,
            s.primary_t2_identical,
            s.full_t2_identical,
            s.t3_identical
        );
    }

    rig.executed()
        .expect("record executed disposition for FileScaleT2Differential");
}

#[test]
fn t2_differential_cli_process_boundary_identity_and_migration_controls() {
    let root = pin::workspace_root();
    let pin_tag = pin::pinned_tag().expect("SUITE.lock reference tag");
    let pin_commit = pin::pinned_commit().expect("SUITE.lock reference commit");
    let population = collect_canonical_population(&root).expect("collect canonical population");
    assert!(
        population.len()
            >= FLOOR_SOURCE_LADDER
                + FLOOR_ORDINARY_PROBE
                + FLOOR_LOCAL_IMPORTS
                + FLOOR_UPSTREAM_ELAB
    );

    let dir = scratch_root("cli-identity-controls").expect("create scratch dir");
    let sentinel = dir.join("oracle_was_invoked.sentinel");
    let poison_lean = dir.join("poison_lean.sh");
    fs::write(
        &poison_lean,
        format!(
            "#!/bin/sh\necho invoked > '{}'\nexit 99\n",
            sentinel.display()
        ),
    )
    .expect("write poison lean stub");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&poison_lean, fs::Permissions::from_mode(0o755))
            .expect("chmod +x poison lean stub");
    }

    // Build a synthetic v2 ledger matching the live workspace's exact canonical population
    // and active SUITE.lock tag/commit, so EVERY refusal test below varies ONE variable only.
    let mut floors = BTreeMap::new();
    floors.insert("local_imports".to_owned(), FLOOR_LOCAL_IMPORTS);
    floors.insert("ordinary_probe".to_owned(), FLOOR_ORDINARY_PROBE);
    floors.insert("source_ladder".to_owned(), FLOOR_SOURCE_LADDER);
    floors.insert("upstream_elab".to_owned(), FLOOR_UPSTREAM_ELAB);

    let mut rows = BTreeMap::new();
    for (file, (family, source_digest)) in &population {
        rows.insert(
            file.clone(),
            T2LedgerRow {
                family: family.clone(),
                file: file.clone(),
                source_digest: source_digest.clone(),
                pin_verdict: SideVerdict::Accept,
                native_verdict: SideVerdict::Accept,
                primary_t2: TierStatus::Identical,
                full_t2: TierStatus::Identical,
                t3: TierStatus::Identical,
                diff_class: "identical".to_owned(),
                owner_or_note: "verified".to_owned(),
            },
        );
    }
    let base_ledger = T2RatchetLedger::new(
        pin_tag.clone(),
        pin_commit.clone(),
        T2NormalizerId::V1,
        floors.clone(),
        rows.clone(),
    );
    let base_text = base_ledger.render();
    let base_ledger_path = dir.join("matching_base.tsv");
    fs::write(&base_ledger_path, &base_text).unwrap();

    let run_cli = |extra_args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_t2-differential"))
            .arg("--workspace")
            .arg(&root)
            .arg("--pin-lean")
            .arg(&poison_lean)
            .args(extra_args)
            .output()
            .expect("spawn t2-differential CLI")
    };

    // 1. Legacy v1 schema refused by ordinary verification before work (exit 4).
    let legacy_path = dir.join("legacy_v1.tsv");
    let legacy_text = format!(
        "# schema={LEGACY_LEDGER_SCHEMA_V1}\n# pin_tag=v4.32.0\n# normalizer=fln.t2-decl-normalizer/1\n# floor source_ladder 1\nsource_ladder\texamples/id.lean\taccept\taccept\tidentical\tidentical\tidentical\tidentical\tverified\n"
    );
    fs::write(&legacy_path, &legacy_text).unwrap();
    let out = run_cli(&["--ledger", legacy_path.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(4), "legacy v1 must exit 4");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("LEDGER_UNSUPPORTED_SCHEMA"),
        "stderr: {stderr}"
    );

    // 2. Varying pin_tag in BOTH directions fails preflight (exit 5) with both expected & observed.
    for (label, bad_tag) in [("older", "v4.32.0"), ("newer", "v4.99.0")] {
        let path = dir.join(format!("wrong_tag_{label}.tsv"));
        let mutated = T2RatchetLedger::new(
            bad_tag,
            pin_commit.clone(),
            T2NormalizerId::V1,
            floors.clone(),
            rows.clone(),
        );
        fs::write(&path, mutated.render()).unwrap();
        let out = run_cli(&["--ledger", path.to_str().unwrap()]);
        assert_eq!(out.status.code(), Some(5), "wrong tag {label} must exit 5");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("RATCHET_LEDGER_PIN_TAG_MISMATCH")
                && stderr.contains(&pin_tag)
                && stderr.contains(bad_tag),
            "stderr: {stderr}"
        );
    }

    // 3. Varying pin_commit under the exact same reused pin_tag fails preflight (exit 5).
    let wrong_commit_path = dir.join("wrong_commit.tsv");
    let wrong_commit = T2RatchetLedger::new(
        pin_tag.clone(),
        "0000000000000000000000000000000000000000",
        T2NormalizerId::V1,
        floors.clone(),
        rows.clone(),
    );
    fs::write(&wrong_commit_path, wrong_commit.render()).unwrap();
    let out = run_cli(&["--ledger", wrong_commit_path.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(5));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("RATCHET_LEDGER_PIN_COMMIT_MISMATCH")
            && stderr.contains(&pin_commit)
            && stderr.contains("0000000000000000000000000000000000000000"),
        "stderr: {stderr}"
    );

    // 4. Varying normalizer (`fln.t2-decl-normalizer/999`) fails preflight (exit 5).
    let wrong_norm_path = dir.join("wrong_normalizer.tsv");
    let wrong_norm_text = base_text.replace(
        "# normalizer=fln.t2-decl-normalizer/1",
        "# normalizer=fln.t2-decl-normalizer/999",
    );
    fs::write(&wrong_norm_path, &wrong_norm_text).unwrap();
    let out = run_cli(&["--ledger", wrong_norm_path.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(5));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("RATCHET_LEDGER_NORMALIZER_MISMATCH")
            && stderr.contains("fln.t2-decl-normalizer/1")
            && stderr.contains("fln.t2-decl-normalizer/999"),
        "stderr: {stderr}"
    );

    // 5. Duplicate header fails parse (exit 4).
    let dup_header_path = dir.join("dup_header.tsv");
    fs::write(
        &dup_header_path,
        format!("# pin_tag={pin_tag}\n{base_text}"),
    )
    .unwrap();
    let out = run_cli(&["--ledger", dup_header_path.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(4));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("LEDGER_DUPLICATE_HEADER"),
        "stderr: {stderr}"
    );

    // 6. Missing header fails parse (exit 4).
    let missing_commit_path = dir.join("missing_commit.tsv");
    let missing_commit_text = base_text.replace(&format!("# pin_commit={pin_commit}\n"), "");
    fs::write(&missing_commit_path, missing_commit_text).unwrap();
    let out = run_cli(&["--ledger", missing_commit_path.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(4));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("LEDGER_MISSING_HEADER"), "stderr: {stderr}");

    // 7. Changed source digest on one file (with all semantic verdicts identical) fails preflight (exit 5).
    let mut changed_rows = rows.clone();
    let first_file = changed_rows.keys().next().unwrap().clone();
    changed_rows.get_mut(&first_file).unwrap().source_digest =
        "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff".to_owned();
    let changed_src_ledger = T2RatchetLedger::new(
        pin_tag.clone(),
        pin_commit.clone(),
        T2NormalizerId::V1,
        floors.clone(),
        changed_rows,
    );
    let changed_src_path = dir.join("changed_source.tsv");
    fs::write(&changed_src_path, changed_src_ledger.render()).unwrap();
    let out = run_cli(&["--ledger", changed_src_path.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(5));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("RATCHET_LEDGER_POPULATION_DIGEST_MISMATCH")
            && stderr.contains("RATCHET_ROW_SOURCE_DIGEST_MISMATCH")
            && stderr.contains(&first_file),
        "stderr: {stderr}"
    );

    // 8. Mixed-epoch resume checkpoint fails before work (exit 6).
    let first_family = population[&first_file].0.clone();
    let first_digest = population[&first_file].1.clone();
    let mixed_ckpt_path = dir.join("mixed_epoch_resume.jsonl");
    {
        let mut journal = CheckpointJournal::load(&mixed_ckpt_path).unwrap();
        journal
            .record(ObservedFileRow {
                family: first_family.clone(),
                file: first_file.clone(),
                source_digest: first_digest.clone(),
                pin_tag: "v4.32.0".to_owned(),
                pin_commit: pin_commit.clone(),
                binary_digest: "bin".to_owned(),
                normalizer: T2NormalizerId::V1.as_str().to_owned(),
                pin_verdict: SideVerdict::Accept,
                native_verdict: SideVerdict::Accept,
                primary_t2: TierStatus::Identical,
                full_t2: TierStatus::Identical,
                t3: TierStatus::Identical,
                diff_class: "identical".to_owned(),
                first_difference: String::new(),
                native_decls: 1,
                pin_decls: 1,
            })
            .unwrap();
    }
    let out = run_cli(&[
        "--ledger",
        base_ledger_path.to_str().unwrap(),
        "--resume",
        mixed_ckpt_path.to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(6));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("CHECKPOINT_MIXED_EPOCH_PIN_TAG"),
        "stderr: {stderr}"
    );

    // 9. Partial/truncated resume checkpoint record fails before work (exit 6).
    let partial_ckpt_path = dir.join("partial_resume.jsonl");
    {
        let mut journal = CheckpointJournal::load(&partial_ckpt_path).unwrap();
        journal
            .record(ObservedFileRow {
                family: first_family,
                file: first_file,
                source_digest: first_digest,
                pin_tag: pin_tag.clone(),
                pin_commit: pin_commit.clone(),
                binary_digest: "bin".to_owned(),
                normalizer: T2NormalizerId::V1.as_str().to_owned(),
                pin_verdict: SideVerdict::Accept,
                native_verdict: SideVerdict::Accept,
                primary_t2: TierStatus::Identical,
                full_t2: TierStatus::Identical,
                t3: TierStatus::Identical,
                diff_class: "identical".to_owned(),
                first_difference: String::new(),
                native_decls: 1,
                pin_decls: 1,
            })
            .unwrap();
        let mut raw = fs::read_to_string(&partial_ckpt_path).unwrap();
        raw.push_str("{\"schema\":\"fln.t2-differential-checkpoint/1\",\"file\":\"truncated");
        fs::write(&partial_ckpt_path, raw).unwrap();
    }
    let out = run_cli(&[
        "--ledger",
        base_ledger_path.to_str().unwrap(),
        "--resume",
        partial_ckpt_path.to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(6));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("CHECKPOINT_PARTIAL_RECORD"),
        "stderr: {stderr}"
    );

    // 10. Silent `--write-ledger` flag is refused (exit 2).
    let out = run_cli(&["--write-ledger"]);
    assert_eq!(out.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("CLI_FORBIDDEN_SILENT_OVERWRITE"),
        "stderr: {stderr}"
    );

    // 11. Migration failure on a corrupted/unsupported old baseline preserves the
    //     existing target ledger bytes verbatim.
    let bad_old_path = dir.join("bad_old.tsv");
    fs::write(
        &bad_old_path,
        format!("# schema={LEDGER_SCHEMA}\n# pin_tag=v4.32.0\n"),
    )
    .unwrap();
    let protected_out = dir.join("protected_baseline.tsv");
    let protected_bytes = b"sentinel-existing-baseline-bytes-must-survive\n";
    fs::write(&protected_out, protected_bytes).unwrap();
    let report_path = dir.join("failed_migration_report.md");
    let out = run_cli(&[
        "--migrate-from",
        bad_old_path.to_str().unwrap(),
        "--migrate-out",
        protected_out.to_str().unwrap(),
        "--migrate-report",
        report_path.to_str().unwrap(),
        "--publish-migration",
    ]);
    assert_eq!(out.status.code(), Some(4));
    assert_eq!(
        fs::read(&protected_out).unwrap(),
        protected_bytes,
        "failed migration must preserve existing target baseline bytes verbatim"
    );

    // Proof that ALL pre-work checks fired BEFORE invoking the pinned Reference executable.
    assert!(
        !sentinel.exists(),
        "poison --pin-lean must NEVER be invoked when preflight/parse/resume refuses"
    );
}
