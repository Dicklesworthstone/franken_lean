//! Comprehensive verification suite for unified 14-gate `fln-bench`, S5
//! Monitor-Detect-Bound statistical engine (e-processes + BOCPD + EVT/CVaR +
//! Conformal recalibration + Galaxy-Brain cards), and Rule 0.5 anti-gaming
//! enforcement (beads `fln-rc1218-bridge-program-gtxv.47` & `.48`).
#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fs;

use fln_bench::gate_bundle::{
    ComparatorPosture, GATE_BUNDLE_SCHEMA, GateBundleRecord, GateBundleRefusal, GateRunOutput,
    GateVerdict, build_validated_candidate_from_measurements, validate_gate_bundle,
    write_gate_bundle,
};
use fln_bench::gates::{PERF_GATE_REGISTRY, PerfGateId, SuiteLockEpoch};
use fln_bench::profile::{TrialProfileSample, capture_flame_artifact};
use fln_bench::stats::{
    BocpdConformalTracker, EProcessAlarmLedger, EProcessDecision, GateCardContext,
    TailBudgetCertificate, TailBudgetPolicy, build_regime_transition_card, build_robust_risk_card,
};
use fln_bench::{AttemptStatus, HostProfile, LocalBuildIdentity, OracleToolIdentity, ResourceKind};
use fln_core::galaxy_brain::{GalaxyBrainCard, GalaxyBrainCardKind};
use fln_core::scratch::ScratchRoot;
use fln_hash::canon::Canonical;
use fln_hash::domain::{Domain, hash};

/// Deterministic pure-`std` SplitMix64 PRNG for reproducible Monte Carlo calibration tests.
struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_unit(&mut self) -> f64 {
        // Uniform in (0, 1) strictly away from 0 for Box-Muller log safety.
        let v = (self.next_u64() >> 11) as f64 / ((1_u64 << 53) as f64);
        v.clamp(1e-12, 1.0 - 1e-12)
    }

    fn next_normal(&mut self) -> f64 {
        let u1 = self.next_unit();
        let u2 = self.next_unit();
        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    }
}

fn temp_test_dir(tag: &str) -> ScratchRoot {
    ScratchRoot::suite(tag).expect("create temp test dir")
}

fn current_suite_lock_epoch() -> SuiteLockEpoch {
    let lock_path = fln_core::checked_workspace_root!().join("SUITE.lock");
    let text = fs::read_to_string(&lock_path).expect("read SUITE.lock");
    SuiteLockEpoch::parse_suite_lock(&text).expect("parse SUITE.lock")
}

fn sample_host() -> HostProfile {
    HostProfile::capture_local(LocalBuildIdentity {
        toolchain_manifest: b"fln-bench-unit-test",
        target_triple: std::env::consts::ARCH,
        build_profile: "test",
        enabled_features: &[],
    })
    .expect("capture local host profile")
}

fn make_valid_observed_output(
    gate: PerfGateId,
    run_id: &str,
    epoch: &SuiteLockEpoch,
    include_failed_attempt: bool,
) -> GateRunOutput {
    let host = sample_host();
    let corpus = hash(Domain::OperationalMeta, b"test-corpus-v4.36.0");
    let cand_bin_hash = hash(Domain::OperationalMeta, b"fln-release-bin");
    let ref_bin_hash = hash(Domain::OperationalMeta, b"leanchecker-v4.36.0");
    let mut tools = vec![
        OracleToolIdentity {
            name: "candidate_fln".to_owned(),
            binary_hash: cand_bin_hash,
        },
        OracleToolIdentity {
            name: "reference_leanchecker".to_owned(),
            binary_hash: ref_bin_hash,
        },
    ];
    tools.sort();

    let mut cand_statuses = vec![
        AttemptStatus::Valid {
            measurement: 90_000_000,
        },
        AttemptStatus::Valid {
            measurement: 91_000_000,
        },
        AttemptStatus::Valid {
            measurement: 89_000_000,
        },
    ];
    if include_failed_attempt {
        cand_statuses.push(AttemptStatus::ResourceRefused {
            resource: ResourceKind::Time,
            allowed: 120_000,
            observed: 120_500,
        });
    }
    let ref_statuses = vec![
        AttemptStatus::Valid {
            measurement: 100_000_000,
        },
        AttemptStatus::Valid {
            measurement: 101_000_000,
        },
        AttemptStatus::Valid {
            measurement: 99_000_000,
        },
    ];

    let cand_bundle = build_validated_candidate_from_measurements(
        &format!("{run_id}-cand"),
        gate,
        "candidate",
        host.clone(),
        corpus,
        tools.clone(),
        cand_statuses,
    )
    .expect("valid candidate bundle");
    let ref_bundle = build_validated_candidate_from_measurements(
        &format!("{run_id}-ref"),
        gate,
        "reference",
        host,
        corpus,
        tools,
        ref_statuses,
    )
    .expect("valid reference bundle");

    let flame = capture_flame_artifact(
        gate,
        run_id,
        None,
        &[
            TrialProfileSample {
                role: "candidate",
                ordinal: 0,
                elapsed_us: 90_000,
                peak_rss_kib: 64_000,
                valid: true,
            },
            TrialProfileSample {
                role: "reference",
                ordinal: 0,
                elapsed_us: 100_000,
                peak_rss_kib: 72_000,
                valid: true,
            },
        ],
        None,
        false,
    );

    let tail_cert = TailBudgetCertificate::evaluate(
        &[90.0, 91.0, 89.0],
        Some(&[100.0, 101.0, 99.0]),
        TailBudgetPolicy::default(),
    )
    .expect("tail cert");

    let ctx = GateCardContext {
        gate,
        run_id: run_id.to_owned(),
        trials: cand_bundle.candidate().attempts.len(),
        alpha: 0.01,
        fln_median_ms: 90.0,
        ref_median_ms: Some(100.0),
        ratio: Some(0.90),
        e_value: 0.5,
        e_decision: EProcessDecision::Continue,
        tail_cert: tail_cert.clone(),
        bocpd_changepoint_prob: 0.02,
        bocpd_tau: 0.50,
        map_run_length: 3,
        conformal_recalibrated: false,
        conformal_quantile: 1.5,
        regime_epoch: 0,
        verdict: GateVerdict::ObservedPass.as_str().to_owned(),
        evidence_links: vec![
            format!("candidate-semantic-root:{}", cand_bundle.roots().semantic),
            format!("flame-svg-sha256:{}", flame.svg_digest),
        ],
    };
    let robust_card = build_robust_risk_card(&ctx).expect("robust_risk card");
    let regime_card = build_regime_transition_card(&ctx).expect("regime_transition card");

    let cand_len = cand_bundle.candidate().attempts.len() as u32;
    let ref_len = ref_bundle.candidate().attempts.len() as u32;

    let mut record = GateBundleRecord {
        schema: GATE_BUNDLE_SCHEMA.to_owned(),
        run_id: run_id.to_owned(),
        gate,
        suite_lock_epoch_tag: epoch.tag.clone(),
        suite_lock_reference_commit: epoch.commit.clone(),
        comparator_posture: ComparatorPosture::SameInvocationLiveReference,
        claim_state: "OBSERVED".to_owned(),
        verdict: GateVerdict::ObservedPass,
        host_qualified_strict: false,
        host_root: cand_bundle.roots().host.to_string(),
        corpus_root: corpus.to_string(),
        candidate_binary_sha256: cand_bin_hash.to_string(),
        reference_binary_sha256: Some(ref_bin_hash.to_string()),
        candidate_semantic_root: cand_bundle.roots().semantic.to_string(),
        reference_semantic_root: Some(ref_bundle.roots().semantic.to_string()),
        candidate_bundle_file: "candidate.bundle.bin".to_owned(),
        reference_bundle_file: Some("reference.bundle.bin".to_owned()),
        attempts_started_candidate: cand_len,
        attempts_retained_candidate: cand_len,
        valid_attempts_candidate: 3,
        attempts_started_reference: ref_len,
        attempts_retained_reference: ref_len,
        valid_attempts_reference: 3,
        trials: cand_len as usize,
        stopped_early: false,
        alpha: 0.01,
        fln_median_ms: 90.0,
        fln_mad_ms: 1.0,
        fln_p95_ms: 91.0,
        fln_p99_ms: 91.0,
        ref_median_ms: Some(100.0),
        ref_mad_ms: Some(1.0),
        ref_p95_ms: Some(101.0),
        ref_p99_ms: Some(101.0),
        ratio: Some(0.90),
        e_value: 0.5,
        e_process_decision: "continue".to_owned(),
        ci_ratio_low: Some(0.85),
        ci_ratio_high: Some(0.95),
        cvar_095_ms: tail_cert.cvar_095_ms,
        evt_shape_xi: tail_cert.evt_shape_xi,
        tail_alarm_tripped: false,
        bocpd_changepoint_prob: 0.02,
        conformal_recalibrated: false,
        peak_rss_bytes: 64 * 1024 * 1024,
        profiler_backend: flame.backend,
        flame_file: "flamegraph.svg".to_owned(),
        flame_folded_file: "flamegraph.folded".to_owned(),
        flame_bytes: flame.svg_bytes,
        flame_sha256: flame.svg_digest.to_string(),
        galaxy_brain_cards: vec![robust_card, regime_card],
        bundle_digest: String::new(),
    };
    record.bundle_digest = record.compute_bundle_digest();

    GateRunOutput {
        record,
        candidate_bundle: cand_bundle,
        reference_bundle: Some(ref_bundle),
        flame,
    }
}

// ============================================================================
// 1. All 14 Plan §19.2 Gates Parse & Validate Cleanly
// ============================================================================

#[test]
fn all_14_plan_19_2_gates_parse_and_validate_cleanly() {
    assert_eq!(PerfGateId::ALL.len(), 14);
    assert_eq!(PERF_GATE_REGISTRY.len(), 14);

    let expected_ids = [
        "PG-1", "PG-1b", "PG-2", "PG-3", "PG-4", "PG-5", "PG-6", "PG-7", "PG-8", "PG-9", "PG-10",
        "PG-K", "PG-L", "PG-M",
    ];
    let mut seen = BTreeSet::new();
    for (id, expected_str) in PerfGateId::ALL.iter().zip(expected_ids.iter()) {
        assert_eq!(id.as_str(), *expected_str);
        assert_eq!(PerfGateId::parse(expected_str).expect("parse exact"), *id);
        assert_eq!(
            PerfGateId::parse(&expected_str.to_ascii_lowercase()).expect("parse lower"),
            *id
        );
        let spec = id.spec();
        assert_eq!(spec.id, *id);
        assert!(!spec.name.is_empty());
        assert!(!spec.target_summary.is_empty());
        assert!(spec.regression_block_pct == 5.0 || spec.regression_block_pct == 7.0);
        assert!(spec.requires_live_reference);
        assert!(seen.insert(spec.id));
    }
    assert_eq!(seen.len(), 14);
    assert!(PerfGateId::parse("PG-99").is_err());

    // Spot-check key verbatim Plan §19.2 thresholds
    assert_eq!(PerfGateId::Pg1.spec().max_wall_secs_32c, Some(300.0));
    assert_eq!(PerfGateId::Pg1.spec().max_wall_secs_1c, Some(1500.0));
    assert_eq!(
        PerfGateId::Pg2.spec().max_ratio_candidate_over_ref,
        Some(0.50)
    );
    assert_eq!(PerfGateId::Pg3.spec().max_p50_ms, Some(15_000.0));
    assert_eq!(PerfGateId::Pg3.spec().max_p95_ms, Some(90_000.0));
    assert_eq!(PerfGateId::Pg4.spec().max_p50_ms, Some(2_000.0));
    assert_eq!(
        PerfGateId::Pg6.spec().max_ratio_candidate_over_ref,
        Some(1.30)
    );
    assert_eq!(
        PerfGateId::Pg9.spec().max_ratio_candidate_over_ref,
        Some(2.0)
    );
    assert_eq!(
        PerfGateId::PgK.spec().max_ratio_candidate_over_ref,
        Some(1.15)
    );
    assert_eq!(PerfGateId::PgL.spec().max_p50_ms, Some(100.0));
    assert_eq!(PerfGateId::PgL.spec().max_p95_ms, Some(150.0));
    assert_eq!(PerfGateId::PgL.spec().max_p99_ms, Some(400.0));
    assert_eq!(
        PerfGateId::PgM.spec().max_ratio_candidate_over_ref,
        Some(1.25)
    );

    // Real workspace SUITE.lock parses cleanly
    let epoch = current_suite_lock_epoch();
    assert!(!epoch.tag.is_empty());
    assert_eq!(epoch.commit.len(), 40);
}

// ============================================================================
// 2. E-Value Calibration Monte Carlo (1,000 Sequential Peeking Runs)
// ============================================================================

#[test]
fn e_value_calibration_1000_peeking_runs_respects_alpha_and_catches_10pct_regression() {
    let alpha = 0.05;
    let runs = 1_000_usize;
    let horizon = 60_usize;
    let mut rng = SplitMix64::new(0x0047_5458_5634_3801);

    // Part A: 1,000 sequential peeking runs on NULL distribution (cand == ref, ~3% noise).
    // Peek at EVERY single step t = 1..=60 and stop immediately if alarm fires.
    let mut null_false_alarms = 0_usize;
    for _ in 0..runs {
        let mut ledger = EProcessAlarmLedger::new(alpha, 0.0).expect("valid ledger");
        let mut alarmed = false;
        for _ in 0..horizon {
            let ref_ms = 100.0 * (0.03 * rng.next_normal()).exp();
            let cand_ms = 100.0 * (0.03 * rng.next_normal()).exp();
            if ledger.observe_pair(cand_ms, ref_ms) != EProcessDecision::Continue {
                alarmed = true;
                break;
            }
        }
        if alarmed {
            null_false_alarms += 1;
        }
    }
    let empirical_fpr = (null_false_alarms as f64) / (runs as f64);
    assert!(
        empirical_fpr <= alpha,
        "anytime-valid e-process violated Type-I bound under 1,000 sequential peeking runs: \
         empirical_fpr={empirical_fpr:.4} ({null_false_alarms}/{runs}) > alpha={alpha}"
    );

    // Part B: +10% regression on both median and p95 triggers alarm cleanly!
    let mut reg_detections = 0_usize;
    let reg_runs = 200_usize;
    for _ in 0..reg_runs {
        let mut ledger = EProcessAlarmLedger::new(0.01, 0.0).expect("valid ledger");
        let mut tripped = false;
        for _ in 0..40 {
            let ref_ms = 100.0 * (0.03 * rng.next_normal()).exp();
            // +10% candidate regression (same noise scale)
            let cand_ms = 110.0 * (0.03 * rng.next_normal()).exp();
            let d = ledger.observe_pair(cand_ms, ref_ms);
            // Also feed the p95 exceedance martingale (ref p95 ~ 105.05ms)
            let _ = ledger.observe_p95_exceedance(cand_ms > 105.05);
            if d == EProcessDecision::RegressionAlarm {
                tripped = true;
                break;
            }
        }
        if tripped {
            reg_detections += 1;
        }
    }
    assert!(
        reg_detections >= 195,
        "expected >= 97.5% detection power on +10% regression at alpha=0.01, got {reg_detections}/{reg_runs}"
    );

    // Part C: Pure +10% p95 tail-shift exceedance alarm on dedicated p95 martingale
    let mut p95_ledger = EProcessAlarmLedger::new(0.01, 0.0).expect("valid ledger");
    for i in 0..50 {
        // Under +10% upper-tail shift, ~25% of samples cross old ref p95 (vs 5% null)
        let exceeded = i % 4 == 0;
        let _ = p95_ledger.observe_p95_exceedance(exceeded);
    }
    assert!(
        p95_ledger.p95_exceedance_e_value() >= 2.0 / 0.01,
        "p95 exceedance e-process failed to trip on elevated upper-tail rate: e={}",
        p95_ledger.p95_exceedance_e_value()
    );
    assert_eq!(p95_ledger.decision(), EProcessDecision::RegressionAlarm);
}

// ============================================================================
// 3. Flat-Median +300% p99 / CVaR_0.95 Tail Spike Trips EVT/CVaR Gate
// ============================================================================

#[test]
fn flat_median_with_300pct_tail_spike_trips_evt_cvar_gate_while_median_stays_calm() {
    // 100 paired samples: 98 samples tightly around 10.0ms for BOTH ref and cand (identical median!),
    // but top 2 candidate samples suffer a +300% Mathlib defeq tail spike (40.0ms & 45.0ms vs 10.4ms).
    let mut ref_ms = Vec::with_capacity(100);
    let mut cand_ms = Vec::with_capacity(100);
    let mut e_ledger = EProcessAlarmLedger::new(0.01, 0.0).expect("valid ledger");

    for i in 0..100 {
        let jitter = ((i % 7) as f64 - 3.0) * 0.08;
        let r = 10.0 + jitter;
        // Alternate tiny +/-0.02ms on normal trials so median is completely flat
        let c = if i >= 98 {
            if i == 98 { 40.0 } else { 45.0 }
        } else {
            10.0 - jitter * 0.9
        };
        ref_ms.push(r);
        cand_ms.push(c);
        let _ = e_ledger.observe_pair(c, r);
    }

    // Median e-process MUST stay calm (does not falsely claim a median shift!)
    assert_eq!(
        e_ledger.decision(),
        EProcessDecision::Continue,
        "median e-process should stay calm on flat median (e_reg={})",
        e_ledger.regression_e_value()
    );

    // EVT / CVaR_0.95 tail-risk gate MUST trip loudly!
    let cert =
        TailBudgetCertificate::evaluate(&cand_ms, Some(&ref_ms), TailBudgetPolicy::default())
            .expect("tail cert");

    assert!(
        (cert.median_ms - 10.0).abs() < 0.25,
        "median should remain flat near 10.0ms, got {}",
        cert.median_ms
    );
    assert!(
        cert.cvar_095_ms > 20.0,
        "CVaR_0.95 must reflect the +300% tail spike, got {}ms",
        cert.cvar_095_ms
    );
    assert!(
        cert.p99_ms >= 40.0,
        "p99 must capture the +300% tail spike, got {}ms",
        cert.p99_ms
    );
    assert!(
        cert.evt_shape_xi > 0.25,
        "GPD PWM shape xi should indicate heavy tail (>0.25), got {}",
        cert.evt_shape_xi
    );
    assert!(
        cert.tail_alarm_tripped,
        "EVT/CVaR tail gate MUST trip on flat-median +300% tail spike! cert={cert:?}"
    );
    assert!(!cert.breach_reasons.is_empty());
}

// ============================================================================
// 4. BOCPD Step Changepoint at t = 50 Detected Within <= 5 Commits + Conformal
//    Recalibration + Reproducible Galaxy-Brain Cards
// ============================================================================

#[test]
fn bocpd_detects_step_changepoint_at_t50_within_5_commits_and_recalibrates_conformal() {
    let mut rng = SplitMix64::new(0x00B0_C9D0_0000_0050);
    let mut tracker = BocpdConformalTracker::with_baseline(100.0, 2.0);
    let tau = tracker.config().changepoint_tau;

    let mut first_detection_step: Option<usize> = None;
    let mut last_report = None;

    for t in 1..=100_usize {
        let true_mean = if t < 50 { 100.0 } else { 125.0 };
        let obs = true_mean + 2.0 * rng.next_normal();
        let rep = tracker.observe(obs);

        if t < 50 {
            assert!(
                !rep.recalibrated_this_step,
                "false BOCPD recalibration before changepoint at t={t}: p_cp={}",
                rep.bocpd_changepoint_prob
            );
        } else if rep.bocpd_changepoint_prob > tau && first_detection_step.is_none() {
            first_detection_step = Some(t);
        }
        last_report = Some(rep);
    }

    let detected_at = first_detection_step.expect("BOCPD MUST detect step changepoint at t=50");
    assert!(
        (50..=55).contains(&detected_at),
        "BOCPD must detect changepoint within <= 5 commits of t=50, detected at t={detected_at}"
    );
    assert!(
        tracker.conformal_recalibrated(),
        "BOCPD changepoint MUST trigger sliding-window Conformal recalibration"
    );
    assert!(
        tracker
            .recalibration_steps()
            .iter()
            .any(|&s| (50..=55).contains(&s)),
        "expected recalibration step in 50..=55, got {:?}",
        tracker.recalibration_steps()
    );
    let final_rep = last_report.expect("100 observations");
    assert!(
        (final_rep.predictive_mean - 125.0).abs() < 3.0,
        "recalibrated predictive mean should track new regime (~125.0), got {}",
        final_rep.predictive_mean
    );

    // Emit reproducible `robust_risk` + `regime_transition` Galaxy-Brain cards and verify round-trip
    let tail_cert = TailBudgetCertificate::evaluate(
        &[124.0, 125.0, 126.0, 124.5, 125.5],
        Some(&[100.0, 99.5, 100.5, 100.2, 99.8]),
        TailBudgetPolicy::default(),
    )
    .expect("tail cert");

    let ctx = GateCardContext {
        gate: PerfGateId::Pg1,
        run_id: "bocpd-t50-test".to_owned(),
        trials: 100,
        alpha: 0.01,
        fln_median_ms: 125.0,
        ref_median_ms: Some(100.0),
        ratio: Some(1.25),
        e_value: 250.0,
        e_decision: EProcessDecision::RegressionAlarm,
        tail_cert,
        bocpd_changepoint_prob: 0.99,
        bocpd_tau: tau,
        map_run_length: final_rep.map_run_length,
        conformal_recalibrated: tracker.conformal_recalibrated(),
        conformal_quantile: final_rep.conformal_quantile,
        regime_epoch: tracker.regime_epoch(),
        verdict: GateVerdict::ObservedRegression.as_str().to_owned(),
        evidence_links: vec!["bocpd-stream:t50".to_owned()],
    };

    let card_a1 = build_robust_risk_card(&ctx).expect("robust_risk card");
    let card_a2 = build_robust_risk_card(&ctx).expect("robust_risk card repeat");
    assert_eq!(card_a1.card_kind(), GalaxyBrainCardKind::RobustRisk);
    assert_eq!(card_a1.to_canonical_json(), card_a2.to_canonical_json());
    assert_eq!(
        GalaxyBrainCard::from_canonical_json(&card_a1.to_canonical_json()).expect("roundtrip"),
        card_a1
    );

    let card_b1 = build_regime_transition_card(&ctx).expect("regime_transition card");
    let card_b2 = build_regime_transition_card(&ctx).expect("regime_transition card repeat");
    assert_eq!(card_b1.card_kind(), GalaxyBrainCardKind::RegimeTransition);
    assert_eq!(card_b1.to_canonical_json(), card_b2.to_canonical_json());
    assert_eq!(
        GalaxyBrainCard::from_canonical_json(&card_b1.to_canonical_json()).expect("roundtrip"),
        card_b1
    );
}

// ============================================================================
// 5. All Four Anti-Gaming Negative Controls (Rule 0.5 & Plan §19.2)
// ============================================================================

#[test]
fn anti_gaming_negative_controls_refuse_missing_ref_dropped_attempt_stale_epoch_and_missing_flame()
{
    let epoch = current_suite_lock_epoch();

    // Baseline positive control: valid same-invocation bundle with 1 retained invalid attempt + flame + cards
    let good_dir = temp_test_dir("anti-gaming-good");
    let good_out = make_valid_observed_output(PerfGateId::Pg1, "pg1-good", &epoch, true);
    let good_json = write_gate_bundle(&good_dir, &good_out).expect("write good bundle");
    let verified = validate_gate_bundle(&good_json, Some(&epoch), true)
        .expect("valid observed bundle must pass");
    assert_eq!(verified.attempts_started_candidate, 4);
    assert_eq!(verified.attempts_retained_candidate, 4);
    assert_eq!(verified.valid_attempts_candidate, 3);
    assert!(verified.flame_bytes > 0);

    // Negative Control (a): Missing live Reference comparator in same invocation -> refused for OBSERVED!
    let noref_dir = temp_test_dir("anti-gaming-noref");
    let mut noref_out = make_valid_observed_output(PerfGateId::Pg1, "pg1-noref", &epoch, false);
    noref_out.reference_bundle = None;
    noref_out.record.comparator_posture = ComparatorPosture::SelfOnlyMaintenance;
    noref_out.record.claim_state = "TARGETED".to_owned();
    noref_out.record.verdict = GateVerdict::MaintenanceOnly;
    noref_out.record.reference_binary_sha256 = None;
    noref_out.record.reference_semantic_root = None;
    noref_out.record.reference_bundle_file = None;
    noref_out.record.ref_median_ms = None;
    noref_out.record.ratio = None;
    noref_out.record.attempts_started_reference = 0;
    noref_out.record.attempts_retained_reference = 0;
    noref_out.record.valid_attempts_reference = 0;
    noref_out.record.bundle_digest = noref_out.record.compute_bundle_digest();
    let noref_json = write_gate_bundle(&noref_dir, &noref_out).expect("write maintenance bundle");
    // Allowed as MAINTENANCE (require_observed=false), REFUSED for OBSERVED (require_observed=true)!
    assert!(validate_gate_bundle(&noref_json, Some(&epoch), false).is_ok());
    let err_a = validate_gate_bundle(&noref_json, Some(&epoch), true)
        .expect_err("self-only maintenance bundle MUST be refused when claiming OBSERVED");
    assert!(
        matches!(err_a, GateBundleRefusal::MissingLiveReferenceComparator(_)),
        "expected MissingLiveReferenceComparator, got {err_a:?}"
    );

    // Negative Control (b): Dropped invalid attempt -> hash / count mismatch refused!
    let drop_dir = temp_test_dir("anti-gaming-drop");
    let drop_out = make_valid_observed_output(PerfGateId::Pg1, "pg1-drop", &epoch, true);
    let drop_json = write_gate_bundle(&drop_dir, &drop_out).expect("write drop bundle");
    // Mutate candidate.bundle.bin on disk by dropping the 4th (ResourceExhausted) attempt!
    let mut tampered_cand = drop_out.candidate_bundle.candidate().clone();
    tampered_cand.attempts.pop();
    fs::write(
        drop_dir.join("candidate.bundle.bin"),
        tampered_cand.to_canonical_bytes(),
    )
    .expect("overwrite tampered candidate.bundle.bin");
    let err_b = validate_gate_bundle(&drop_json, Some(&epoch), true)
        .expect_err("dropping an invalid attempt MUST be refused");
    assert!(
        matches!(err_b, GateBundleRefusal::AttemptsDroppedOrHashMismatch(_)),
        "expected AttemptsDroppedOrHashMismatch, got {err_b:?}"
    );

    // Negative Control (c): Stale epoch pin -> refused!
    let stale_epoch = SuiteLockEpoch {
        reference_repo: epoch.reference_repo.clone(),
        tag: "v4.35.0-stale".to_owned(),
        commit: "0000000000000000000000000000000000000000".to_owned(),
        tree: epoch.tree.clone(),
        corpus_tag: epoch.corpus_tag.clone(),
        corpus_commit: epoch.corpus_commit.clone(),
    };
    let stale_dir = temp_test_dir("anti-gaming-stale");
    let stale_out = make_valid_observed_output(PerfGateId::Pg1, "pg1-stale", &stale_epoch, false);
    let stale_json = write_gate_bundle(&stale_dir, &stale_out).expect("write stale bundle");
    let err_c = validate_gate_bundle(&stale_json, Some(&epoch), true)
        .expect_err("stale epoch bundle MUST be refused against current SUITE.lock");
    assert!(
        matches!(err_c, GateBundleRefusal::StaleEpochPin { .. }),
        "expected StaleEpochPin, got {err_c:?}"
    );

    // Negative Control (d): Missing / emptied flame artifact -> refused!
    let noflame_dir = temp_test_dir("anti-gaming-noflame");
    let noflame_out = make_valid_observed_output(PerfGateId::Pg1, "pg1-noflame", &epoch, false);
    let noflame_json = write_gate_bundle(&noflame_dir, &noflame_out).expect("write noflame bundle");
    // Overwrite flamegraph.svg with 0 bytes (without deleting any files!).
    fs::write(noflame_dir.join("flamegraph.svg"), b"").expect("truncate flamegraph.svg");
    let err_d = validate_gate_bundle(&noflame_json, Some(&epoch), true)
        .expect_err("empty/missing flame artifact MUST be refused");
    assert!(
        matches!(err_d, GateBundleRefusal::MissingOrInvalidFlameArtifact(_)),
        "expected MissingOrInvalidFlameArtifact, got {err_d:?}"
    );
}
