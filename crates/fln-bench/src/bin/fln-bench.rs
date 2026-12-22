//! Unified 14-gate `fln-bench` CLI runner & bundle validator (`PG-1..PG-M`,
//! Plan §19.2, Rule 0.5, beads `fln-rc1218-bridge-program-gtxv.47` & `.48`).
//!
//! Subcommands / modes:
//! - `fln-bench list-gates` — print all 14 Plan §19.2 gates and target thresholds.
//! - `fln-bench --gate <PG-1..PG-M> [--dry-run] ...` — execute alternating A/B/A/B
//!   same-invocation trials against the pinned Reference incumbent, compute S5
//!   e-processes + EVT/CVaR + BOCPD/Conformal stats + flamegraph + Galaxy-Brain cards,
//!   and write a validated gate bundle.
//! - `fln-bench validate-bundle <dir-or-json> [--suite-lock <path>] [--require-observed]`
//!   — independently validate a persisted gate bundle against Rule 0.5, raw-attempt
//!   integrity, epoch freshness, flame artifact integrity, and Galaxy-Brain cards.
#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use fln_bench::gate_bundle::{
    ComparatorPosture, GATE_BUNDLE_SCHEMA, GateBundleRecord, GateBundleRefusal, GateRunConfig,
    GateRunOutput, GateVerdict, build_validated_candidate_from_measurements, run_gate_benchmark,
    validate_gate_bundle, write_gate_bundle,
};
use fln_bench::gates::{
    CachePosture, PERF_GATE_REGISTRY, PerfGateId, ProcessGateWorkload, ProcessInvocation,
    SuiteLockEpoch,
};
use fln_bench::profile::{TrialProfileSample, capture_flame_artifact};
use fln_bench::stats::{
    BocpdConformalTracker, EProcessAlarmLedger, EProcessDecision, GateCardContext,
    TailBudgetCertificate, TailBudgetPolicy, build_regime_transition_card, build_robust_risk_card,
};
use fln_bench::{AttemptStatus, HostProfile, LocalBuildIdentity, OracleToolIdentity, ResourceKind};
use fln_core::galaxy_brain::{GalaxyBrainCard, GalaxyBrainCardKind};
use fln_core::scratch::{BENCH_CONTROLS_PREFIX, ScratchRoot};
use fln_hash::canon::Canonical;
use fln_hash::domain::{Domain, hash};

fn usage() -> &'static str {
    "Usage:\n\
       fln-bench list-gates\n\
       fln-bench self-verify [--suite-lock <SUITE.lock>]\n\
       fln-bench validate-bundle <bundle-dir-or-json> [--suite-lock <SUITE.lock>] [--require-observed]\n\
       fln-bench --gate <PG-1..PG-M> [OPTIONS]\n\
     Options:\n\
       --gate <ID>               One of PG-1, PG-1b, PG-2, PG-3, PG-4, PG-5, PG-6, PG-7,\n\
                                 PG-8, PG-9, PG-10, PG-K, PG-L, PG-M\n\
       --dry-run                 Validate gate spec, SUITE.lock pin, and planned command without executing\n\
       --run-id <id>             Stable run identifier (default: <gate>-run)\n\
       --workload-id <id>        Stable workload identifier (default: <gate>-workload)\n\
       --candidate <path>        FrankenLean release executable\n\
       --candidate-arg <arg>     Repeatable argument passed to candidate\n\
       --candidate-env <K=V>     Repeatable environment variable for candidate\n\
       --reference <path>        Live pinned Reference executable (required for OBSERVED/WIN)\n\
       --reference-arg <arg>     Repeatable argument passed to reference\n\
       --reference-env <K=V>     Repeatable environment variable for reference\n\
       --env <K=V>               Repeatable shared environment variable for both processes\n\
       --source <path>           Repeatable corpus file/dir hashed into corpus_root\n\
       --pass-sources-to-both    Append --source paths to both candidate and reference args\n\
       --self-only-maintenance   Explicitly permit self-only MAINTENANCE run (never OBSERVED)\n\
       --cache-posture <cold|warm>  Declared cache posture (default: warm)\n\
       --warmup <N>              Interleaved warmup pairs (default: 1)\n\
       --min-trials <N>          Minimum sequential pairs before early stop (default: 3)\n\
       --max-trials <N>          Maximum sequential pairs (default: 15)\n\
       --alpha <F>               Anytime-valid sequential Type-I error budget (default: 0.01)\n\
       --timeout-ms <MS>         Per-attempt FL-INV-07 wall-clock budget (default: 120000)\n\
       --max-rss-bytes <BYTES>   Optional per-attempt FL-INV-07 RSS ceiling\n\
       --allow-shared-host       Permit non-PG1 shared-host execution\n\
       --try-linux-perf          Attempt dedicated post-timing Linux perf pass before fallback\n\
       --suite-lock <path>       Path to SUITE.lock (default: ./SUITE.lock)\n\
       --out-dir <dir>           Write full validated gate bundle directory\n"
}

fn load_suite_lock(path: &Path) -> Result<SuiteLockEpoch, String> {
    let text = fs::read_to_string(path)
        .map_err(|e| format!("failed to read SUITE.lock `{}`: {e}", path.display()))?;
    SuiteLockEpoch::parse_suite_lock(&text)
}

fn parse_env_pair(raw: &str) -> Result<(String, String), String> {
    let (k, v) = raw
        .split_once('=')
        .ok_or_else(|| format!("expected KEY=VAL, got `{raw}`"))?;
    if k.is_empty() {
        return Err(format!("empty env key in `{raw}`"));
    }
    Ok((k.to_owned(), v.to_owned()))
}

fn cmd_list_gates() -> ExitCode {
    for spec in &PERF_GATE_REGISTRY {
        println!(
            "{}\t{}\t{}\tkind={:?}\treg_block={:.1}%\t{}",
            spec.id.as_str(),
            spec.name,
            spec.plan_section,
            spec.workload_kind,
            spec.regression_block_pct,
            spec.target_summary
        );
    }
    ExitCode::SUCCESS
}

fn cmd_validate_bundle(args: &[String]) -> Result<ExitCode, String> {
    let mut target: Option<PathBuf> = None;
    let mut suite_lock_path: Option<PathBuf> = None;
    let mut require_observed = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print!("{}", usage());
                return Ok(ExitCode::SUCCESS);
            }
            "--suite-lock" => {
                i += 1;
                suite_lock_path = Some(PathBuf::from(
                    args.get(i).ok_or("--suite-lock requires a path")?,
                ));
            }
            "--require-observed" => require_observed = true,
            other if other.starts_with('-') => {
                return Err(format!("unknown validate-bundle flag `{other}`"));
            }
            other => {
                if target.is_some() {
                    return Err(format!("unexpected extra positional argument `{other}`"));
                }
                target = Some(PathBuf::from(other));
            }
        }
        i += 1;
    }

    let target = target.ok_or("validate-bundle requires <bundle-dir-or-json>")?;
    let expected_epoch = match suite_lock_path {
        Some(p) => Some(load_suite_lock(&p)?),
        None => {
            let default_lock = PathBuf::from("SUITE.lock");
            if default_lock.is_file() {
                Some(load_suite_lock(&default_lock)?)
            } else {
                None
            }
        }
    };

    match validate_gate_bundle(&target, expected_epoch.as_ref(), require_observed) {
        Ok(record) => {
            println!(
                "VALID_GATE_BUNDLE gate={} claim_state={} verdict={} epoch={} flame_bytes={} cards={} digest={}",
                record.gate,
                record.claim_state,
                record.verdict.as_str(),
                record.suite_lock_epoch_tag,
                record.flame_bytes,
                record.galaxy_brain_cards.len(),
                record.bundle_digest
            );
            Ok(ExitCode::SUCCESS)
        }
        Err(refusal) => {
            eprintln!("REFUSED_GATE_BUNDLE: {refusal}");
            Ok(ExitCode::from(2))
        }
    }
}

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
    fn next_normal(&mut self) -> f64 {
        let u1 =
            ((self.next_u64() >> 11) as f64 / ((1_u64 << 53) as f64)).clamp(1e-12, 1.0 - 1e-12);
        let u2 =
            ((self.next_u64() >> 11) as f64 / ((1_u64 << 53) as f64)).clamp(1e-12, 1.0 - 1e-12);
        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    }
}

fn cmd_self_verify(args: &[String]) -> Result<ExitCode, String> {
    let mut suite_lock_path = PathBuf::from("SUITE.lock");
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--suite-lock" {
            i += 1;
            suite_lock_path = PathBuf::from(args.get(i).ok_or("--suite-lock requires a path")?);
        }
        i += 1;
    }
    let epoch = load_suite_lock(&suite_lock_path)?;

    // 1. All 14 Plan §19.2 gates
    if PerfGateId::ALL.len() != 14 || PERF_GATE_REGISTRY.len() != 14 {
        return Err("expected exactly 14 Plan §19.2 gates".to_owned());
    }
    for id in PerfGateId::ALL {
        if PerfGateId::parse(id.as_str())? != id {
            return Err(format!("round-trip parse failed for {}", id.as_str()));
        }
    }

    // 2. E-value 1,000-run sequential peeking Monte Carlo + +10% regression + p95 exceedance
    let alpha = 0.05;
    let mut rng = SplitMix64::new(0x0047_5458_5634_3801);
    let mut null_false_alarms = 0_usize;
    for _ in 0..1_000 {
        let mut ledger = EProcessAlarmLedger::new(alpha, 0.0)?;
        for _ in 0..60 {
            let r = 100.0 * (0.03 * rng.next_normal()).exp();
            let c = 100.0 * (0.03 * rng.next_normal()).exp();
            if ledger.observe_pair(c, r) != EProcessDecision::Continue {
                null_false_alarms += 1;
                break;
            }
        }
    }
    let empirical_fpr = (null_false_alarms as f64) / 1000.0;
    if empirical_fpr > alpha {
        return Err(format!(
            "e-value FPR {empirical_fpr:.4} exceeded alpha={alpha}"
        ));
    }

    let mut reg_detections = 0_usize;
    for _ in 0..200 {
        let mut ledger = EProcessAlarmLedger::new(0.01, 0.0)?;
        for _ in 0..40 {
            let r = 100.0 * (0.03 * rng.next_normal()).exp();
            let c = 110.0 * (0.03 * rng.next_normal()).exp();
            let d = ledger.observe_pair(c, r);
            let _ = ledger.observe_p95_exceedance(c > 105.05);
            if d == EProcessDecision::RegressionAlarm {
                reg_detections += 1;
                break;
            }
        }
    }
    if reg_detections < 195 {
        return Err(format!(
            "e-value +10% regression power too low: {reg_detections}/200"
        ));
    }

    // 3. Flat-median +300% p99/CVaR_0.95 tail spike trips EVT/CVaR while median stays calm
    let mut ref_ms = Vec::with_capacity(100);
    let mut cand_ms = Vec::with_capacity(100);
    let mut flat_e = EProcessAlarmLedger::new(0.01, 0.0)?;
    for idx in 0..100 {
        let jitter = ((idx % 7) as f64 - 3.0) * 0.08;
        let r = 10.0 + jitter;
        let c = if idx == 98 {
            40.0
        } else if idx == 99 {
            45.0
        } else {
            10.0 - jitter * 0.9
        };
        ref_ms.push(r);
        cand_ms.push(c);
        let _ = flat_e.observe_pair(c, r);
    }
    if flat_e.decision() != EProcessDecision::Continue {
        return Err(format!(
            "flat-median e-process unexpectedly tripped: e={}",
            flat_e.regression_e_value()
        ));
    }
    let tail_cert =
        TailBudgetCertificate::evaluate(&cand_ms, Some(&ref_ms), TailBudgetPolicy::default())?;
    if !tail_cert.tail_alarm_tripped
        || tail_cert.cvar_095_ms <= 20.0
        || tail_cert.evt_shape_xi <= 0.25
    {
        return Err(format!(
            "EVT/CVaR tail gate failed to trip on +300% spike: {tail_cert:?}"
        ));
    }

    // 4. BOCPD 100-commit stream with step changepoint at t=50 detected within <= 5 commits
    let mut rng_cp = SplitMix64::new(0x00B0_C9D0_0000_0050);
    let mut tracker = BocpdConformalTracker::with_baseline(100.0, 2.0);
    let tau = tracker.config().changepoint_tau;
    let mut detected_at: Option<usize> = None;
    let mut final_rep = None;
    for t in 1..=100_usize {
        let mean = if t < 50 { 100.0 } else { 125.0 };
        let obs = mean + 2.0 * rng_cp.next_normal();
        let rep = tracker.observe(obs);
        if t < 50 && rep.recalibrated_this_step {
            return Err(format!(
                "false BOCPD recalibration before t=50 at t={t} (p_cp={})",
                rep.bocpd_changepoint_prob
            ));
        }
        if t >= 50 && rep.bocpd_changepoint_prob > tau && detected_at.is_none() {
            detected_at = Some(t);
        }
        final_rep = Some(rep);
    }
    let det = detected_at.ok_or("BOCPD failed to detect step changepoint at t=50")?;
    if !(50..=55).contains(&det) || !tracker.conformal_recalibrated() {
        return Err(format!(
            "BOCPD detection outside 50..=55 or conformal not recalibrated: det={det}, recal={}",
            tracker.conformal_recalibrated()
        ));
    }
    let final_rep = final_rep.ok_or("missing BOCPD report")?;

    // 5. All 4 anti-gaming negative controls (missing ref, dropped attempt, stale epoch, empty flame)
    let host = HostProfile::capture_local(LocalBuildIdentity {
        toolchain_manifest: b"fln-bench-self-verify",
        target_triple: std::env::consts::ARCH,
        build_profile: "release",
        enabled_features: &[],
    })
    .map_err(|e| format!("host capture failed: {e:?}"))?;
    let corpus = hash(Domain::OperationalMeta, b"self-verify-corpus");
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
        "sv-cand",
        PerfGateId::Pg1,
        "candidate",
        host.clone(),
        corpus,
        tools.clone(),
        vec![
            AttemptStatus::Valid {
                measurement: 90_000_000,
            },
            AttemptStatus::Valid {
                measurement: 91_000_000,
            },
            AttemptStatus::Valid {
                measurement: 89_000_000,
            },
            AttemptStatus::ResourceRefused {
                resource: ResourceKind::Time,
                allowed: 120_000,
                observed: 120_500,
            },
        ],
    )?;
    let ref_b = build_validated_candidate_from_measurements(
        "sv-ref",
        PerfGateId::Pg1,
        "reference",
        host,
        corpus,
        tools,
        vec![
            AttemptStatus::Valid {
                measurement: 100_000_000,
            },
            AttemptStatus::Valid {
                measurement: 101_000_000,
            },
            AttemptStatus::Valid {
                measurement: 99_000_000,
            },
        ],
    )?;
    let flame = capture_flame_artifact(
        PerfGateId::Pg1,
        "self-verify",
        None,
        &[TrialProfileSample {
            role: "candidate",
            ordinal: 0,
            elapsed_us: 90_000,
            peak_rss_kib: 64_000,
            valid: true,
        }],
        None,
        false,
    );
    let ctx = GateCardContext {
        gate: PerfGateId::Pg1,
        run_id: "self-verify".to_owned(),
        trials: 4,
        alpha: 0.01,
        fln_median_ms: 90.0,
        ref_median_ms: Some(100.0),
        ratio: Some(0.90),
        e_value: 0.5,
        e_decision: EProcessDecision::Continue,
        tail_cert: tail_cert.clone(),
        bocpd_changepoint_prob: final_rep.bocpd_changepoint_prob,
        bocpd_tau: tau,
        map_run_length: final_rep.map_run_length,
        conformal_recalibrated: tracker.conformal_recalibrated(),
        conformal_quantile: final_rep.conformal_quantile,
        regime_epoch: tracker.regime_epoch(),
        verdict: GateVerdict::ObservedPass.as_str().to_owned(),
        evidence_links: vec![format!("flame:{}", flame.svg_digest)],
    };
    let c1 = build_robust_risk_card(&ctx).map_err(|e| e.to_string())?;
    let c2 = build_regime_transition_card(&ctx).map_err(|e| e.to_string())?;
    if c1.card_kind() != GalaxyBrainCardKind::RobustRisk
        || c2.card_kind() != GalaxyBrainCardKind::RegimeTransition
        || GalaxyBrainCard::from_canonical_json(&c1.to_canonical_json())
            .map_err(|e| e.to_string())?
            != c1
        || GalaxyBrainCard::from_canonical_json(&c2.to_canonical_json())
            .map_err(|e| e.to_string())?
            != c2
    {
        return Err("Galaxy-Brain card round-trip validation failed".to_owned());
    }

    let mut base_rec = GateBundleRecord {
        schema: GATE_BUNDLE_SCHEMA.to_owned(),
        run_id: "self-verify".to_owned(),
        gate: PerfGateId::Pg1,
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
        attempts_started_candidate: 4,
        attempts_retained_candidate: 4,
        valid_attempts_candidate: 3,
        attempts_started_reference: 3,
        attempts_retained_reference: 3,
        valid_attempts_reference: 3,
        trials: 4,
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
        bocpd_changepoint_prob: 0.01,
        conformal_recalibrated: false,
        peak_rss_bytes: 64 * 1024 * 1024,
        profiler_backend: flame.backend,
        flame_file: "flamegraph.svg".to_owned(),
        flame_folded_file: "flamegraph.folded".to_owned(),
        flame_bytes: flame.svg_bytes,
        flame_sha256: flame.svg_digest.to_string(),
        galaxy_brain_cards: vec![c1, c2],
        bundle_digest: String::new(),
    };
    base_rec.bundle_digest = base_rec.compute_bundle_digest();

    // Reclaimed when this function returns, on every path out of it.
    let base_tmp = ScratchRoot::create(BENCH_CONTROLS_PREFIX, "bench self-verify", "controls")
        .map_err(|e| format!("cannot create the self-verify workspace: {e}"))?;
    let good_dir = base_tmp.join("good");
    let good_out = GateRunOutput {
        record: base_rec.clone(),
        candidate_bundle: cand_b.clone(),
        reference_bundle: Some(ref_b.clone()),
        flame: flame.clone(),
    };
    let good_json = write_gate_bundle(&good_dir, &good_out)?;
    validate_gate_bundle(&good_json, Some(&epoch), true)
        .map_err(|e| format!("positive control failed: {e}"))?;

    // (a) Missing live Reference -> MAINTENANCE-only, refused for OBSERVED
    let noref_dir = base_tmp.join("noref");
    let mut noref_rec = base_rec.clone();
    noref_rec.comparator_posture = ComparatorPosture::SelfOnlyMaintenance;
    noref_rec.claim_state = "TARGETED".to_owned();
    noref_rec.verdict = GateVerdict::MaintenanceOnly;
    noref_rec.reference_binary_sha256 = None;
    noref_rec.reference_semantic_root = None;
    noref_rec.reference_bundle_file = None;
    noref_rec.ref_median_ms = None;
    noref_rec.ratio = None;
    noref_rec.attempts_started_reference = 0;
    noref_rec.attempts_retained_reference = 0;
    noref_rec.valid_attempts_reference = 0;
    noref_rec.bundle_digest = noref_rec.compute_bundle_digest();
    let noref_json = write_gate_bundle(
        &noref_dir,
        &GateRunOutput {
            record: noref_rec,
            candidate_bundle: cand_b.clone(),
            reference_bundle: None,
            flame: flame.clone(),
        },
    )?;
    if !matches!(
        validate_gate_bundle(&noref_json, Some(&epoch), true),
        Err(GateBundleRefusal::MissingLiveReferenceComparator(_))
    ) {
        return Err("negative control (a) missing live ref failed to refuse".to_owned());
    }

    // (b) Dropped invalid attempt -> refused
    let drop_dir = base_tmp.join("drop");
    let drop_json = write_gate_bundle(&drop_dir, &good_out)?;
    let mut tampered = cand_b.candidate().clone();
    tampered.attempts.pop();
    fs::write(
        drop_dir.join("candidate.bundle.bin"),
        tampered.to_canonical_bytes(),
    )
    .map_err(|e| e.to_string())?;
    if !matches!(
        validate_gate_bundle(&drop_json, Some(&epoch), true),
        Err(GateBundleRefusal::AttemptsDroppedOrHashMismatch(_))
    ) {
        return Err("negative control (b) dropped invalid attempt failed to refuse".to_owned());
    }

    // (c) Stale epoch pin -> refused
    let stale_dir = base_tmp.join("stale");
    let mut stale_rec = base_rec.clone();
    stale_rec.suite_lock_epoch_tag = "v4.35.0-stale".to_owned();
    stale_rec.suite_lock_reference_commit = "0000000000000000000000000000000000000000".to_owned();
    stale_rec.bundle_digest = stale_rec.compute_bundle_digest();
    let stale_json = write_gate_bundle(
        &stale_dir,
        &GateRunOutput {
            record: stale_rec,
            candidate_bundle: cand_b,
            reference_bundle: Some(ref_b),
            flame,
        },
    )?;
    if !matches!(
        validate_gate_bundle(&stale_json, Some(&epoch), true),
        Err(GateBundleRefusal::StaleEpochPin { .. })
    ) {
        return Err("negative control (c) stale epoch failed to refuse".to_owned());
    }

    // (d) Empty flame artifact -> refused
    let noflame_dir = base_tmp.join("noflame");
    let noflame_json = write_gate_bundle(&noflame_dir, &good_out)?;
    fs::write(noflame_dir.join("flamegraph.svg"), b"").map_err(|e| e.to_string())?;
    if !matches!(
        validate_gate_bundle(&noflame_json, Some(&epoch), true),
        Err(GateBundleRefusal::MissingOrInvalidFlameArtifact(_))
    ) {
        return Err("negative control (d) empty flame artifact failed to refuse".to_owned());
    }

    println!(
        "{{\"schema\":\"fln.bench.self-verify/1\",\"gates\":14,\"mc_runs\":1000,\"mc_alpha\":{alpha},\
         \"mc_false_alarms\":{null_false_alarms},\"mc_empirical_fpr\":{empirical_fpr:.4},\
         \"reg_10pct_detections\":{reg_detections},\"reg_10pct_trials\":200,\
         \"tail_spike_cvar_095_ms\":{:.3},\"tail_spike_evt_shape_xi\":{:.4},\
         \"tail_spike_alarm\":{},\"bocpd_step_t50_detected_at\":{det},\
         \"bocpd_conformal_recalibrated\":{},\"bocpd_final_mean\":{:.3},\
         \"anti_gaming_controls_passed\":4,\"galaxy_brain_cards_ok\":true,\"status\":\"PASS\"}}",
        tail_cert.cvar_095_ms,
        tail_cert.evt_shape_xi,
        tail_cert.tail_alarm_tripped,
        tracker.conformal_recalibrated(),
        final_rep.predictive_mean,
    );
    Ok(ExitCode::SUCCESS)
}

fn run() -> Result<ExitCode, String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        eprint!("{}", usage());
        return Ok(ExitCode::from(2));
    }
    match args[0].as_str() {
        "-h" | "--help" => {
            print!("{}", usage());
            return Ok(ExitCode::SUCCESS);
        }
        "list-gates" => return Ok(cmd_list_gates()),
        "self-verify" => return cmd_self_verify(&args[1..]),
        "validate-bundle" => return cmd_validate_bundle(&args[1..]),
        _ => {}
    }

    let mut gate: Option<PerfGateId> = None;
    let mut dry_run = false;
    let mut run_id: Option<String> = None;
    let mut workload_id: Option<String> = None;
    let mut candidate: Option<PathBuf> = None;
    let mut candidate_args: Vec<String> = Vec::new();
    let mut candidate_env: Vec<(String, String)> = Vec::new();
    let mut reference: Option<PathBuf> = None;
    let mut reference_args: Vec<String> = Vec::new();
    let mut reference_env: Vec<(String, String)> = Vec::new();
    let mut shared_env: Vec<(String, String)> = Vec::new();
    let mut sources: Vec<PathBuf> = Vec::new();
    let mut pass_sources_to_both = false;
    let mut self_only_maintenance = false;
    let mut cache_posture = CachePosture::Warm;
    let mut warmup_pairs = 1_u32;
    let mut min_trials = 3_u32;
    let mut max_trials = 15_u32;
    let mut alpha = 0.01_f64;
    let mut timeout_ms = 120_000_u64;
    let mut max_rss_bytes: Option<u64> = None;
    let mut allow_shared_host = false;
    let mut try_linux_perf = false;
    let mut suite_lock_path = PathBuf::from("SUITE.lock");
    let mut out_dir: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print!("{}", usage());
                return Ok(ExitCode::SUCCESS);
            }
            "--gate" => {
                i += 1;
                gate = Some(PerfGateId::parse(
                    args.get(i).ok_or("--gate requires a gate id")?,
                )?);
            }
            "--dry-run" => dry_run = true,
            "--run-id" => {
                i += 1;
                run_id = Some(args.get(i).ok_or("--run-id requires a value")?.clone());
            }
            "--workload-id" => {
                i += 1;
                workload_id = Some(args.get(i).ok_or("--workload-id requires a value")?.clone());
            }
            "--candidate" => {
                i += 1;
                candidate = Some(PathBuf::from(
                    args.get(i).ok_or("--candidate requires a path")?,
                ));
            }
            "--candidate-arg" => {
                i += 1;
                candidate_args.push(
                    args.get(i)
                        .ok_or("--candidate-arg requires a value")?
                        .clone(),
                );
            }
            "--candidate-env" => {
                i += 1;
                candidate_env.push(parse_env_pair(
                    args.get(i).ok_or("--candidate-env requires KEY=VAL")?,
                )?);
            }
            "--reference" => {
                i += 1;
                reference = Some(PathBuf::from(
                    args.get(i).ok_or("--reference requires a path")?,
                ));
            }
            "--reference-arg" => {
                i += 1;
                reference_args.push(
                    args.get(i)
                        .ok_or("--reference-arg requires a value")?
                        .clone(),
                );
            }
            "--reference-env" => {
                i += 1;
                reference_env.push(parse_env_pair(
                    args.get(i).ok_or("--reference-env requires KEY=VAL")?,
                )?);
            }
            "--env" => {
                i += 1;
                shared_env.push(parse_env_pair(
                    args.get(i).ok_or("--env requires KEY=VAL")?,
                )?);
            }
            "--source" => {
                i += 1;
                sources.push(PathBuf::from(
                    args.get(i).ok_or("--source requires a path")?,
                ));
            }
            "--pass-sources-to-both" => pass_sources_to_both = true,
            "--self-only-maintenance" => self_only_maintenance = true,
            "--cache-posture" => {
                i += 1;
                cache_posture = match args
                    .get(i)
                    .ok_or("--cache-posture requires a value")?
                    .as_str()
                {
                    "cold" => CachePosture::Cold,
                    "warm" => CachePosture::Warm,
                    other => return Err(format!("invalid --cache-posture `{other}`")),
                };
            }
            "--warmup" => {
                i += 1;
                warmup_pairs = args
                    .get(i)
                    .ok_or("--warmup requires a value")?
                    .parse::<u32>()
                    .map_err(|e| format!("bad --warmup: {e}"))?;
            }
            "--min-trials" => {
                i += 1;
                min_trials = args
                    .get(i)
                    .ok_or("--min-trials requires a value")?
                    .parse::<u32>()
                    .map_err(|e| format!("bad --min-trials: {e}"))?;
            }
            "--max-trials" => {
                i += 1;
                max_trials = args
                    .get(i)
                    .ok_or("--max-trials requires a value")?
                    .parse::<u32>()
                    .map_err(|e| format!("bad --max-trials: {e}"))?;
            }
            "--alpha" => {
                i += 1;
                alpha = args
                    .get(i)
                    .ok_or("--alpha requires a value")?
                    .parse::<f64>()
                    .map_err(|e| format!("bad --alpha: {e}"))?;
            }
            "--timeout-ms" => {
                i += 1;
                timeout_ms = args
                    .get(i)
                    .ok_or("--timeout-ms requires a value")?
                    .parse::<u64>()
                    .map_err(|e| format!("bad --timeout-ms: {e}"))?;
            }
            "--max-rss-bytes" => {
                i += 1;
                max_rss_bytes = Some(
                    args.get(i)
                        .ok_or("--max-rss-bytes requires a value")?
                        .parse::<u64>()
                        .map_err(|e| format!("bad --max-rss-bytes: {e}"))?,
                );
            }
            "--allow-shared-host" => allow_shared_host = true,
            "--try-linux-perf" => try_linux_perf = true,
            "--suite-lock" => {
                i += 1;
                suite_lock_path = PathBuf::from(args.get(i).ok_or("--suite-lock requires a path")?);
            }
            "--out-dir" => {
                i += 1;
                out_dir = Some(PathBuf::from(
                    args.get(i).ok_or("--out-dir requires a path")?,
                ));
            }
            other => return Err(format!("unknown argument `{other}`\n{}", usage())),
        }
        i += 1;
    }

    let gate = gate.ok_or_else(|| format!("--gate is required\n{}", usage()))?;
    let spec = gate.spec();
    let epoch = load_suite_lock(&suite_lock_path)?;
    let resolved_run_id =
        run_id.unwrap_or_else(|| format!("{}-{}", gate.as_str().to_ascii_lowercase(), epoch.tag));
    let resolved_workload_id =
        workload_id.unwrap_or_else(|| format!("{}-workload", gate.as_str().to_ascii_lowercase()));

    if dry_run {
        println!(
            "{{\"schema\":\"fln.bench.dry-run/1\",\"gate\":\"{}\",\"name\":\"{}\",\
             \"plan_section\":\"{}\",\"epoch_tag\":\"{}\",\"reference_commit\":\"{}\",\
             \"min_trials\":{},\"max_trials\":{},\"alpha\":{},\"cache_posture\":\"{}\",\
             \"requires_live_reference\":{},\"regression_block_pct\":{},\
             \"candidate_configured\":{},\"reference_configured\":{},\"status\":\"ready\"}}",
            spec.id.as_str(),
            spec.name,
            spec.plan_section,
            epoch.tag,
            epoch.commit,
            min_trials,
            max_trials,
            alpha,
            cache_posture.as_str(),
            spec.requires_live_reference,
            spec.regression_block_pct,
            candidate.is_some(),
            reference.is_some(),
        );
        return Ok(ExitCode::SUCCESS);
    }

    let cand_bin = candidate.ok_or("--candidate is required unless --dry-run is set")?;
    if reference.is_none() && !self_only_maintenance {
        return Err(
            "--reference is required for OBSERVED/WIN measurement (Rule 0.5); pass --self-only-maintenance to record a MAINTENANCE-only run"
                .to_owned(),
        );
    }

    if pass_sources_to_both {
        for s in &sources {
            let s_str = s.to_string_lossy().into_owned();
            candidate_args.push(s_str.clone());
            reference_args.push(s_str);
        }
    }

    let mut cand_full_env = shared_env.clone();
    cand_full_env.extend(candidate_env);
    let mut ref_full_env = shared_env;
    ref_full_env.extend(reference_env);

    let workload = ProcessGateWorkload {
        gate,
        workload_id: resolved_workload_id,
        corpus_paths: sources,
        cache_posture,
        candidate: ProcessInvocation {
            binary: cand_bin,
            args: candidate_args,
            env: cand_full_env,
            cwd: None,
            timeout_ms,
            max_rss_bytes,
        },
        reference: reference.map(|bin| ProcessInvocation {
            binary: bin,
            args: reference_args,
            env: ref_full_env,
            cwd: None,
            timeout_ms,
            max_rss_bytes,
        }),
        oracle_tool_name: spec.default_reference_tool,
    };

    let config = GateRunConfig {
        run_id: resolved_run_id,
        warmup_pairs,
        min_trials,
        max_trials,
        alpha,
        allow_shared_host,
        try_linux_perf,
        epoch: epoch.clone(),
        tail_policy: TailBudgetPolicy::default(),
        prior_commit_series: Vec::new(),
    };

    let output = run_gate_benchmark(&workload, &config, out_dir.as_deref())?;
    if let Some(dir) = &out_dir {
        let json_path = write_gate_bundle(dir, &output)?;
        validate_gate_bundle(&json_path, Some(&epoch), false)
            .map_err(|e| format!("post-write self-validation refused: {e}"))?;
    }
    print!("{}", output.record.summary_ndjson());
    Ok(ExitCode::SUCCESS)
}

fn main() -> ExitCode {
    match run() {
        Ok(code) => code,
        Err(err) => {
            eprintln!("error: {err}");
            ExitCode::FAILURE
        }
    }
}
