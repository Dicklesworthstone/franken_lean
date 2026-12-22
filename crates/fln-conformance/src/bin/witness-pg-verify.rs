//! Live release binary verifying `fln_conformance::witness::scan` against the
//! real workspace AND `verify_pg_claim_promotions` (positive + all negative controls)
//! against the real `SUITE.lock` (beads `fln-rc1218-bridge-program-gtxv.47` & `.48`).
#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use fln_bench::gate_bundle::{
    ComparatorPosture, GATE_BUNDLE_SCHEMA, GateBundleRecord, GateRunOutput, GateVerdict,
    build_validated_candidate_from_measurements, write_gate_bundle,
};
use fln_bench::gates::{PerfGateId, SuiteLockEpoch};
use fln_bench::profile::{TrialProfileSample, capture_flame_artifact};
use fln_bench::stats::{
    EProcessDecision, GateCardContext, TailBudgetCertificate, TailBudgetPolicy,
    build_regime_transition_card, build_robust_risk_card,
};
use fln_bench::{AttemptStatus, HostProfile, LocalBuildIdentity, OracleToolIdentity};
use fln_conformance::witness::{
    CLAIM_MATRIX, CONCEPT_CENSUS, ClaimState, EVIDENCE_CITATIONS, PgClaimPromotionRecord,
    WitnessPgPromotionFault, scan, verify_pg_claim_promotions,
};
use fln_core::scratch::{ScratchRoot, WITNESS_PG_VERIFY_PREFIX};
use fln_hash::domain::{Domain, hash};

fn run() -> Result<(), String> {
    let root = std::env::current_dir().map_err(|e| format!("cwd: {e}"))?;
    let report = scan(&CLAIM_MATRIX, &CONCEPT_CENSUS, &EVIDENCE_CITATIONS, |doc| {
        fs::read_to_string(root.join(doc)).map_err(|e| e.to_string())
    })
    .map_err(|faults| {
        faults
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("\n")
    })?;

    let suite_lock_text =
        fs::read_to_string(root.join("SUITE.lock")).map_err(|e| format!("read SUITE.lock: {e}"))?;
    let current_epoch = SuiteLockEpoch::parse_suite_lock(&suite_lock_text)?;

    // 1. TARGETED without bundle -> Ok(0)
    if verify_pg_claim_promotions(
        &[PgClaimPromotionRecord {
            gate: PerfGateId::Pg1,
            claimed_state: ClaimState::Targeted,
            bundle_path: None,
        }],
        &suite_lock_text,
    ) != Ok(0)
    {
        return Err("TARGETED PG-1 claim should pass without bundle".to_owned());
    }

    // 2. OBSERVED without bundle -> MissingBundleForObserved
    match verify_pg_claim_promotions(
        &[PgClaimPromotionRecord {
            gate: PerfGateId::Pg1,
            claimed_state: ClaimState::Observed,
            bundle_path: None,
        }],
        &suite_lock_text,
    ) {
        Err(faults)
            if matches!(
                faults.as_slice(),
                [WitnessPgPromotionFault::MissingBundleForObserved { .. }]
            ) => {}
        other => return Err(format!("expected MissingBundleForObserved, got {other:?}")),
    }

    // 3. PROVEN benchmark -> ForbiddenProvenState
    match verify_pg_claim_promotions(
        &[PgClaimPromotionRecord {
            gate: PerfGateId::Pg1,
            claimed_state: ClaimState::Proven,
            bundle_path: None,
        }],
        &suite_lock_text,
    ) {
        Err(faults)
            if matches!(
                faults.as_slice(),
                [WitnessPgPromotionFault::ForbiddenProvenState { .. }]
            ) => {}
        other => return Err(format!("expected ForbiddenProvenState, got {other:?}")),
    }

    // Holds every bundle the controls below write; reclaimed when `run` returns.
    let scratch = ScratchRoot::create(WITNESS_PG_VERIFY_PREFIX, "witness-pg-verify", "bundles")
        .map_err(|e| format!("cannot create the bundle workspace: {e}"))?;
    let make_bundle =
        |tag: &str, gate: PerfGateId, epoch: &SuiteLockEpoch| -> Result<PathBuf, String> {
            let dir = scratch.join(tag);
            fs::create_dir(&dir).map_err(|e| e.to_string())?;
            let host = HostProfile::capture_local(LocalBuildIdentity {
                toolchain_manifest: b"witness-pg-verify",
                target_triple: std::env::consts::ARCH,
                build_profile: "release",
                enabled_features: &[],
            })
            .map_err(|e| format!("host capture: {e:?}"))?;
            let corpus = hash(Domain::OperationalMeta, b"witness-pg-corpus");
            let cand_h = hash(Domain::OperationalMeta, b"fln-bin");
            let ref_h = hash(Domain::OperationalMeta, b"ref-bin");
            let mut tools = vec![
                OracleToolIdentity {
                    name: "candidate_fln".to_owned(),
                    binary_hash: cand_h,
                },
                OracleToolIdentity {
                    name: "reference_leanchecker".to_owned(),
                    binary_hash: ref_h,
                },
            ];
            tools.sort();
            let cand_b = build_validated_candidate_from_measurements(
                &format!("{tag}-cand"),
                gate,
                "candidate",
                host.clone(),
                corpus,
                tools.clone(),
                vec![
                    AttemptStatus::Valid {
                        measurement: 50_000_000,
                    },
                    AttemptStatus::Valid {
                        measurement: 51_000_000,
                    },
                    AttemptStatus::Valid {
                        measurement: 49_000_000,
                    },
                ],
            )?;
            let ref_b = build_validated_candidate_from_measurements(
                &format!("{tag}-ref"),
                gate,
                "reference",
                host,
                corpus,
                tools,
                vec![
                    AttemptStatus::Valid {
                        measurement: 60_000_000,
                    },
                    AttemptStatus::Valid {
                        measurement: 61_000_000,
                    },
                    AttemptStatus::Valid {
                        measurement: 59_000_000,
                    },
                ],
            )?;
            let flame = capture_flame_artifact(
                gate,
                tag,
                None,
                &[TrialProfileSample {
                    role: "candidate",
                    ordinal: 0,
                    elapsed_us: 50_000,
                    peak_rss_kib: 32_000,
                    valid: true,
                }],
                None,
                false,
            );
            let tail_cert = TailBudgetCertificate::evaluate(
                &[50.0, 51.0, 49.0],
                Some(&[60.0, 61.0, 59.0]),
                TailBudgetPolicy::default(),
            )?;
            let ctx = GateCardContext {
                gate,
                run_id: tag.to_owned(),
                trials: 3,
                alpha: 0.01,
                fln_median_ms: 50.0,
                ref_median_ms: Some(60.0),
                ratio: Some(50.0 / 60.0),
                e_value: 0.4,
                e_decision: EProcessDecision::Continue,
                tail_cert: tail_cert.clone(),
                bocpd_changepoint_prob: 0.01,
                bocpd_tau: 0.5,
                map_run_length: 3,
                conformal_recalibrated: false,
                conformal_quantile: 1.0,
                regime_epoch: 0,
                verdict: GateVerdict::ObservedPass.as_str().to_owned(),
                evidence_links: vec![format!("flame:{}", flame.svg_digest)],
            };
            let c1 = build_robust_risk_card(&ctx).map_err(|e| e.to_string())?;
            let c2 = build_regime_transition_card(&ctx).map_err(|e| e.to_string())?;
            let mut record = GateBundleRecord {
                schema: GATE_BUNDLE_SCHEMA.to_owned(),
                run_id: tag.to_owned(),
                gate,
                suite_lock_epoch_tag: epoch.tag.clone(),
                suite_lock_reference_commit: epoch.commit.clone(),
                comparator_posture: ComparatorPosture::SameInvocationLiveReference,
                claim_state: "OBSERVED".to_owned(),
                verdict: GateVerdict::ObservedPass,
                host_qualified_strict: false,
                host_root: cand_b.roots().host.to_string(),
                corpus_root: corpus.to_string(),
                candidate_binary_sha256: cand_h.to_string(),
                reference_binary_sha256: Some(ref_h.to_string()),
                candidate_semantic_root: cand_b.roots().semantic.to_string(),
                reference_semantic_root: Some(ref_b.roots().semantic.to_string()),
                candidate_bundle_file: "candidate.bundle.bin".to_owned(),
                reference_bundle_file: Some("reference.bundle.bin".to_owned()),
                attempts_started_candidate: 3,
                attempts_retained_candidate: 3,
                valid_attempts_candidate: 3,
                attempts_started_reference: 3,
                attempts_retained_reference: 3,
                valid_attempts_reference: 3,
                trials: 3,
                stopped_early: false,
                alpha: 0.01,
                fln_median_ms: 50.0,
                fln_mad_ms: 1.0,
                fln_p95_ms: 51.0,
                fln_p99_ms: 51.0,
                ref_median_ms: Some(60.0),
                ref_mad_ms: Some(1.0),
                ref_p95_ms: Some(61.0),
                ref_p99_ms: Some(61.0),
                ratio: Some(50.0 / 60.0),
                e_value: 0.4,
                e_process_decision: "continue".to_owned(),
                ci_ratio_low: Some(0.75),
                ci_ratio_high: Some(0.95),
                cvar_095_ms: tail_cert.cvar_095_ms,
                evt_shape_xi: tail_cert.evt_shape_xi,
                tail_alarm_tripped: false,
                bocpd_changepoint_prob: 0.01,
                conformal_recalibrated: false,
                peak_rss_bytes: 32 * 1024 * 1024,
                profiler_backend: flame.backend,
                flame_file: "flamegraph.svg".to_owned(),
                flame_folded_file: "flamegraph.folded".to_owned(),
                flame_bytes: flame.svg_bytes,
                flame_sha256: flame.svg_digest.to_string(),
                galaxy_brain_cards: vec![c1, c2],
                bundle_digest: String::new(),
            };
            record.bundle_digest = record.compute_bundle_digest();
            write_gate_bundle(
                &dir,
                &GateRunOutput {
                    record,
                    candidate_bundle: cand_b,
                    reference_bundle: Some(ref_b),
                    flame,
                },
            )
        };

    // 4. Valid current-epoch bundle promotes PG-1 to OBSERVED cleanly
    let valid_bundle = make_bundle("valid-pg1", PerfGateId::Pg1, &current_epoch)?;
    if verify_pg_claim_promotions(
        &[PgClaimPromotionRecord {
            gate: PerfGateId::Pg1,
            claimed_state: ClaimState::Observed,
            bundle_path: Some(valid_bundle.clone()),
        }],
        &suite_lock_text,
    ) != Ok(1)
    {
        return Err("valid current-epoch PG-1 bundle must promote cleanly".to_owned());
    }

    // 5. Wrong-gate bundle refused
    match verify_pg_claim_promotions(
        &[PgClaimPromotionRecord {
            gate: PerfGateId::Pg2,
            claimed_state: ClaimState::Observed,
            bundle_path: Some(valid_bundle),
        }],
        &suite_lock_text,
    ) {
        Err(faults)
            if matches!(
                faults.as_slice(),
                [WitnessPgPromotionFault::GateIdMismatch { .. }]
            ) => {}
        other => return Err(format!("expected GateIdMismatch, got {other:?}")),
    }

    // 6. Stale epoch pin refused by Witness
    let stale_epoch = SuiteLockEpoch {
        tag: "v4.34.0-stale".to_owned(),
        commit: "1111111111111111111111111111111111111111".to_owned(),
        ..current_epoch
    };
    let stale_bundle = make_bundle("stale-pg1", PerfGateId::Pg1, &stale_epoch)?;
    match verify_pg_claim_promotions(
        &[PgClaimPromotionRecord {
            gate: PerfGateId::Pg1,
            claimed_state: ClaimState::Observed,
            bundle_path: Some(stale_bundle),
        }],
        &suite_lock_text,
    ) {
        Err(faults)
            if faults.iter().any(|f| {
                matches!(
                    f,
                    WitnessPgPromotionFault::InvalidBundle { detail, .. }
                        if detail.contains("FLN-GATE-STALE-EPOCH")
                )
            }) => {}
        other => {
            return Err(format!(
                "expected FLN-GATE-STALE-EPOCH refusal, got {other:?}"
            ));
        }
    }

    println!(
        "{{\"schema\":\"fln.witness.pg-verify/1\",\"claim_matrix_rows\":{},\"enforced\":{},\
         \"supported\":{},\"acknowledged\":{},\"censuses\":{},\"citations\":{},\
         \"pg_promotion_controls_passed\":6,\"status\":\"PASS\"}}",
        report.rows(),
        report.enforced,
        report.supported,
        report.acknowledged,
        report.censuses,
        report.citations,
    );
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("error: {err}");
            ExitCode::FAILURE
        }
    }
}
