//! Unified 14-gate benchmark runner, canonical `fln.bench.gate-bundle/1` codec,
//! and strict anti-gaming bundle validator (beads `fln-rc1218-bridge-program-gtxv.47` & `.48`).
//!
//! Enforces Rule 0.5 & Plan §19.1–§19.2 mechanically:
//! - Same-invocation alternating A/B/A/B Reference comparator required for `OBSERVED` / `WIN`
//!   (runs without a live Reference comparator are forced to `MAINTENANCE` + `TARGETED`).
//! - All started raw attempts (including failed, timed-out, and OOM attempts under FL-INV-07)
//!   are retained verbatim in canonical binary `BenchmarkBundleCandidate` files and
//!   cross-checked via `fln_bench::validate_bundle_bytes`.
//! - Current `SUITE.lock` epoch pin freshness enforced on validation and Witness promotion.
//! - Non-empty verified SVG flamegraph artifact required for ratification (`0 flame artifacts`
//!   is structurally impossible).
//! - Validated 5-field `robust_risk` and `regime_transition` Galaxy-Brain cards embedded in
//!   every gate bundle.

use std::collections::BTreeMap;
use std::fmt::{self, Write as _};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use fln_core::galaxy_brain::{GalaxyBrainCard, GalaxyBrainCardKind};
use fln_hash::canon::Canonical;
use fln_hash::domain::{Digest, Domain, hash};

use crate::gates::{CachePosture, GateWorkload, PerfGateId, ProcessInvocation, SuiteLockEpoch};
use crate::profile::{
    FlameArtifact, ProfilerBackend, TrialProfileSample, capture_flame_artifact,
    verify_flame_artifact_file,
};
use crate::stats::{
    BocpdConformalTracker, DistributionSummary, EProcessAlarmLedger, EProcessDecision,
    GateCardContext, TailBudgetCertificate, TailBudgetPolicy, build_regime_transition_card,
    build_robust_risk_card,
};
use crate::{
    AttemptRecord, AttemptStatus, AttemptTelemetry, BENCHMARK_EVIDENCE_VERSION,
    BenchmarkBundleCandidate, BenchmarkTelemetry, CacheCondition, CacheState, ConfidenceAlgorithm,
    CounterReading, HostProfile, HostQualificationPolicy, LocalBuildIdentity, MAX_VALID_SAMPLES,
    MeasurementUnit, OracleToolIdentity, OutlierPolicy, ProfilerState, QuantileAlgorithm,
    ResourceBounds, ResourceKind, SamplePlan, ValidatedBenchmarkBundle, WorkloadManifest,
    assemble_bundle, qualify_host, validate_bundle, validate_bundle_bytes,
};

/// Canonical schema tag for unified 14-gate `fln-bench` bundles.
pub const GATE_BUNDLE_SCHEMA: &str = "fln.bench.gate-bundle/1";

/// Comparator posture enforcing Rule 0.5 (live incumbent in same invocation).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ComparatorPosture {
    /// Both candidate and pinned Reference executed in alternating A/B/A/B trials inside
    /// the exact same invocation over identical host and corpus roots.
    SameInvocationLiveReference,
    /// Candidate executed without a live Reference incumbent in this invocation.
    /// Explicitly restricted to `MAINTENANCE` / `TARGETED` — never `OBSERVED` or `WIN`.
    SelfOnlyMaintenance,
}

impl ComparatorPosture {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SameInvocationLiveReference => "same-invocation-live-reference",
            Self::SelfOnlyMaintenance => "self-only-maintenance",
        }
    }

    #[must_use]
    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "same-invocation-live-reference" => Some(Self::SameInvocationLiveReference),
            "self-only-maintenance" => Some(Self::SelfOnlyMaintenance),
            _ => None,
        }
    }
}

/// Honest outcome classification of a gate benchmark run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GateVerdict {
    /// Live same-invocation Reference comparison passed gate target & statistical/tail gates.
    ObservedPass,
    /// Live same-invocation Reference comparison beat target with anytime-valid speedup confirmation.
    ObservedWin,
    /// Live same-invocation Reference comparison missed gate threshold or tripped e-process / tail alarm.
    ObservedRegression,
    /// Live same-invocation Reference comparison had insufficient valid samples or inconclusive evidence (FL-INV-07).
    ObservedInconclusive,
    /// Self-only run without live Reference incumbent — Rule 0.5 MAINTENANCE only, never OBSERVED/WIN.
    MaintenanceOnly,
}

impl GateVerdict {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ObservedPass => "OBSERVED_PASS",
            Self::ObservedWin => "OBSERVED_WIN",
            Self::ObservedRegression => "OBSERVED_REGRESSION",
            Self::ObservedInconclusive => "OBSERVED_INCONCLUSIVE",
            Self::MaintenanceOnly => "MAINTENANCE",
        }
    }

    #[must_use]
    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "OBSERVED_PASS" => Some(Self::ObservedPass),
            "OBSERVED_WIN" => Some(Self::ObservedWin),
            "OBSERVED_REGRESSION" => Some(Self::ObservedRegression),
            "OBSERVED_INCONCLUSIVE" => Some(Self::ObservedInconclusive),
            "MAINTENANCE" => Some(Self::MaintenanceOnly),
            _ => None,
        }
    }
}

/// Configuration for [`run_gate_benchmark`].
#[derive(Debug, Clone)]
pub struct GateRunConfig {
    pub run_id: String,
    pub warmup_pairs: u32,
    pub min_trials: u32,
    pub max_trials: u32,
    pub alpha: f64,
    pub allow_shared_host: bool,
    pub try_linux_perf: bool,
    pub epoch: SuiteLockEpoch,
    pub tail_policy: TailBudgetPolicy,
    /// Optional historical ratios / latencies from prior commits to feed BOCPD before
    /// the current run's observations.
    pub prior_commit_series: Vec<f64>,
}

/// Shared strict PG-1 bare-metal host qualification policy.
#[must_use]
pub const fn strict_pg1_host_policy() -> HostQualificationPolicy {
    HostQualificationPolicy {
        require_physical_topology: true,
        require_power_governor: true,
        require_thermal_sensors: true,
        require_exclusive_cores: true,
        require_stable_frequency: true,
        require_thermal_stability: true,
        allow_virtualization: false,
        allow_translation: false,
        allow_profiler: false,
    }
}

/// Shared non-PG1 development host policy (`--allow-shared-host`).
#[must_use]
pub const fn shared_dev_host_policy() -> HostQualificationPolicy {
    HostQualificationPolicy {
        require_physical_topology: false,
        require_power_governor: false,
        require_thermal_sensors: false,
        require_exclusive_cores: false,
        require_stable_frequency: false,
        require_thermal_stability: false,
        allow_virtualization: true,
        allow_translation: true,
        allow_profiler: false,
    }
}

/// Hash a file's exact bytes into the canonical `OperationalMeta` digest domain.
pub fn hash_file(path: &Path) -> Result<Digest, String> {
    let bytes = fs::read(path).map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    Ok(hash(Domain::OperationalMeta, &bytes))
}

/// Compute a deterministic corpus root across all input files (or directory listings).
pub fn corpus_root(paths: &[PathBuf]) -> Result<Digest, String> {
    let mut corpus_bytes = Vec::new();
    for path in paths {
        if path.is_dir() {
            let mut entries: Vec<PathBuf> = fs::read_dir(path)
                .map_err(|e| format!("failed to read_dir `{}`: {e}", path.display()))?
                .filter_map(|e| e.ok().map(|d| d.path()))
                .filter(|p| p.is_file())
                .collect();
            entries.sort();
            for entry in entries {
                let content = fs::read(&entry)
                    .map_err(|e| format!("failed to read `{}`: {e}", entry.display()))?;
                corpus_bytes.extend_from_slice(&(content.len() as u64).to_le_bytes());
                corpus_bytes.extend_from_slice(&content);
            }
        } else {
            let content =
                fs::read(path).map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
            corpus_bytes.extend_from_slice(&(content.len() as u64).to_le_bytes());
            corpus_bytes.extend_from_slice(&content);
        }
    }
    Ok(hash(Domain::OperationalMeta, &corpus_bytes))
}

/// Compute a deterministic input-order root binding both CLI arguments and corpus paths.
#[must_use]
pub fn input_order_root(paths: &[PathBuf], extra_args: &[String]) -> Digest {
    let mut order_bytes = Vec::new();
    order_bytes.extend_from_slice(&(extra_args.len() as u64).to_le_bytes());
    for arg in extra_args {
        order_bytes.extend_from_slice(&(arg.len() as u64).to_le_bytes());
        order_bytes.extend_from_slice(arg.as_bytes());
    }
    order_bytes.extend_from_slice(&(paths.len() as u64).to_le_bytes());
    for path in paths {
        let display = path.to_string_lossy();
        order_bytes.extend_from_slice(&(display.len() as u64).to_le_bytes());
        order_bytes.extend_from_slice(display.as_bytes());
    }
    hash(Domain::OperationalMeta, &order_bytes)
}

fn now_unix_ns() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX))
}

/// Safe Linux `/proc/<pid>/status` `VmHWM` reader (`#![forbid(unsafe_code)]`).
fn read_proc_vm_hwm_kib(pid: u32) -> u64 {
    let Ok(status) = fs::read_to_string(format!("/proc/{pid}/status")) else {
        return 0;
    };
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:")
            && let Some(num) = rest.split_whitespace().next()
            && let Ok(kib) = num.parse::<u64>()
        {
            return kib;
        }
    }
    0
}

/// Result of one isolated child-process attempt with FL-INV-07 bounds enforcement.
#[derive(Debug, Clone)]
pub struct ExecutedAttempt {
    pub record: AttemptRecord,
    pub telemetry: AttemptTelemetry,
    pub peak_rss_bytes: u64,
    pub elapsed_ns: u64,
}

/// Run one isolated child process, polling Linux `VmHWM` and enforcing wall-clock &
/// RSS ceilings under FL-INV-07 (timed-out / OOM / non-zero attempts are recorded verbatim).
pub fn run_process_with_bounds(
    inv: &ProcessInvocation,
    attempt_id: String,
    ordinal: u32,
    cwd: &str,
    host_root: Digest,
    workload_root: Digest,
    cache_state: CacheState,
) -> ExecutedAttempt {
    let wall_clock_start_ns = now_unix_ns();
    let started = Instant::now();
    let timeout = Duration::from_millis(inv.timeout_ms.max(1));

    let mut cmd = Command::new(&inv.binary);
    cmd.args(&inv.args)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    for (k, v) in &inv.env {
        cmd.env(k, v);
    }
    if let Some(dir) = &inv.cwd {
        cmd.current_dir(dir);
    }

    let (pid, elapsed_ns, peak_rss_kib, status) = match cmd.spawn() {
        Ok(mut child) => {
            let pid = child.id();
            let mut max_kib = read_proc_vm_hwm_kib(pid);
            let final_status = loop {
                let sampled_kib = read_proc_vm_hwm_kib(pid);
                if sampled_kib > max_kib {
                    max_kib = sampled_kib;
                }
                if let Some(max_rss_bytes) = inv.max_rss_bytes {
                    let rss_bytes = max_kib.saturating_mul(1024);
                    if rss_bytes > max_rss_bytes {
                        let _ = child.kill();
                        let _ = child.wait();
                        break AttemptStatus::ResourceRefused {
                            resource: ResourceKind::Memory,
                            allowed: max_rss_bytes,
                            observed: rss_bytes,
                        };
                    }
                }
                match child.try_wait() {
                    Ok(Some(exit)) => {
                        let elapsed_ns = u64::try_from(started.elapsed().as_nanos())
                            .unwrap_or(u64::MAX)
                            .max(1);
                        break if exit.success() {
                            AttemptStatus::Valid {
                                measurement: elapsed_ns,
                            }
                        } else {
                            AttemptStatus::TargetFailed {
                                exit_code: exit.code().unwrap_or(-1),
                            }
                        };
                    }
                    Ok(None) => {
                        if started.elapsed() >= timeout {
                            let elapsed_ms =
                                u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
                            let _ = child.kill();
                            let _ = child.wait();
                            break AttemptStatus::ResourceRefused {
                                resource: ResourceKind::Time,
                                allowed: inv.timeout_ms,
                                observed: elapsed_ms,
                            };
                        }
                        thread::sleep(Duration::from_millis(1));
                    }
                    Err(_) => {
                        break AttemptStatus::InfrastructureFault {
                            code: "try-wait-failed".to_owned(),
                        };
                    }
                }
            };
            let elapsed_ns = u64::try_from(started.elapsed().as_nanos())
                .unwrap_or(u64::MAX)
                .max(1);
            (pid, elapsed_ns, max_kib, final_status)
        }
        Err(_) => (
            0,
            u64::try_from(started.elapsed().as_nanos())
                .unwrap_or(u64::MAX)
                .max(1),
            0,
            AttemptStatus::InfrastructureFault {
                code: "spawn-failed".to_owned(),
            },
        ),
    };

    let peak_rss_bytes = peak_rss_kib.saturating_mul(1024);
    let record = AttemptRecord {
        attempt_id: attempt_id.clone(),
        ordinal,
        host_root,
        workload_root,
        cache_state,
        profiler: ProfilerState::Disabled,
        status,
    };
    let telemetry = AttemptTelemetry {
        attempt_id,
        wall_clock_start_ns,
        elapsed_ns,
        process_id: pid,
        absolute_working_directory: cwd.to_owned(),
        counters: vec![
            CounterReading {
                name: "peak_rss_bytes".to_owned(),
                value: peak_rss_bytes,
            },
            CounterReading {
                name: "wall_ns".to_owned(),
                value: elapsed_ns,
            },
        ],
    };
    ExecutedAttempt {
        record,
        telemetry,
        peak_rss_bytes,
        elapsed_ns,
    }
}

/// Complete, serializable, independently verifiable gate bundle record (`fln.bench.gate-bundle/1`).
#[derive(Debug, Clone, PartialEq)]
pub struct GateBundleRecord {
    pub schema: String,
    pub run_id: String,
    pub gate: PerfGateId,
    pub suite_lock_epoch_tag: String,
    pub suite_lock_reference_commit: String,
    pub comparator_posture: ComparatorPosture,
    pub claim_state: String,
    pub verdict: GateVerdict,
    pub host_qualified_strict: bool,
    pub host_root: String,
    pub corpus_root: String,
    pub candidate_binary_sha256: String,
    pub reference_binary_sha256: Option<String>,
    pub candidate_semantic_root: String,
    pub reference_semantic_root: Option<String>,
    pub candidate_bundle_file: String,
    pub reference_bundle_file: Option<String>,
    pub attempts_started_candidate: u32,
    pub attempts_retained_candidate: u32,
    pub valid_attempts_candidate: u32,
    pub attempts_started_reference: u32,
    pub attempts_retained_reference: u32,
    pub valid_attempts_reference: u32,
    pub trials: usize,
    pub stopped_early: bool,
    pub alpha: f64,
    pub fln_median_ms: f64,
    pub fln_mad_ms: f64,
    pub fln_p95_ms: f64,
    pub fln_p99_ms: f64,
    pub ref_median_ms: Option<f64>,
    pub ref_mad_ms: Option<f64>,
    pub ref_p95_ms: Option<f64>,
    pub ref_p99_ms: Option<f64>,
    pub ratio: Option<f64>,
    pub e_value: f64,
    pub e_process_decision: String,
    pub ci_ratio_low: Option<f64>,
    pub ci_ratio_high: Option<f64>,
    pub cvar_095_ms: f64,
    pub evt_shape_xi: f64,
    pub tail_alarm_tripped: bool,
    pub bocpd_changepoint_prob: f64,
    pub conformal_recalibrated: bool,
    pub peak_rss_bytes: u64,
    pub profiler_backend: ProfilerBackend,
    pub flame_file: String,
    pub flame_folded_file: String,
    pub flame_bytes: usize,
    pub flame_sha256: String,
    pub galaxy_brain_cards: Vec<GalaxyBrainCard>,
    pub bundle_digest: String,
}

impl GateBundleRecord {
    /// Compute canonical tamper-detection digest over all semantic bundle fields.
    #[must_use]
    pub fn compute_bundle_digest(&self) -> String {
        let mut preimage = String::with_capacity(1024);
        let _ = write!(
            preimage,
            "schema={}|run_id={}|gate={}|epoch={}|commit={}|posture={}|claim_state={}|verdict={}|\
             host_strict={}|host_root={}|corpus_root={}|cand_bin={}|ref_bin={}|cand_sem={}|\
             ref_sem={}|cand_start={}|cand_ret={}|cand_val={}|ref_start={}|ref_ret={}|ref_val={}|\
             trials={}|stopped={}|alpha={:.9}|fln_med={:.6}|ref_med={}|ratio={}|e_val={:.6}|\
             cvar={:.6}|xi={:.6}|tail_alarm={}|bocpd={:.6}|conf_recal={}|rss={}|flame_file={}|\
             flame_bytes={}|flame_sha={}|cards={}",
            self.schema,
            self.run_id,
            self.gate.as_str(),
            self.suite_lock_epoch_tag,
            self.suite_lock_reference_commit,
            self.comparator_posture.as_str(),
            self.claim_state,
            self.verdict.as_str(),
            self.host_qualified_strict,
            self.host_root,
            self.corpus_root,
            self.candidate_binary_sha256,
            self.reference_binary_sha256.as_deref().unwrap_or(""),
            self.candidate_semantic_root,
            self.reference_semantic_root.as_deref().unwrap_or(""),
            self.attempts_started_candidate,
            self.attempts_retained_candidate,
            self.valid_attempts_candidate,
            self.attempts_started_reference,
            self.attempts_retained_reference,
            self.valid_attempts_reference,
            self.trials,
            self.stopped_early,
            self.alpha,
            self.fln_median_ms,
            opt_f64_key(self.ref_median_ms),
            opt_f64_key(self.ratio),
            self.e_value,
            self.cvar_095_ms,
            self.evt_shape_xi,
            self.tail_alarm_tripped,
            self.bocpd_changepoint_prob,
            self.conformal_recalibrated,
            self.peak_rss_bytes,
            self.flame_file,
            self.flame_bytes,
            self.flame_sha256,
            self.galaxy_brain_cards.len(),
        );
        for card in &self.galaxy_brain_cards {
            preimage.push('|');
            preimage.push_str(&card.to_canonical_json());
        }
        hash(Domain::OperationalMeta, preimage.as_bytes()).to_string()
    }

    /// Render the single-line canonical summary NDJSON required by `gtxv.48`.
    #[must_use]
    pub fn summary_ndjson(&self) -> String {
        let mut out = String::with_capacity(512);
        out.push('{');
        push_kv_str(&mut out, "schema", &self.schema, false);
        push_kv_str(&mut out, "gate", self.gate.as_str(), true);
        push_kv_str(&mut out, "run_id", &self.run_id, true);
        push_kv_str(&mut out, "claim_state", &self.claim_state, true);
        push_kv_str(
            &mut out,
            "comparator_posture",
            self.comparator_posture.as_str(),
            true,
        );
        push_kv_str(
            &mut out,
            "suite_lock_epoch_tag",
            &self.suite_lock_epoch_tag,
            true,
        );
        push_kv_u64(&mut out, "trials", self.trials as u64, true);
        push_kv_f64(&mut out, "fln_median_ms", self.fln_median_ms, true);
        push_kv_opt_f64(&mut out, "ref_median_ms", self.ref_median_ms, true);
        push_kv_opt_f64(&mut out, "ratio", self.ratio, true);
        push_kv_f64(&mut out, "e_value", self.e_value, true);
        push_kv_u64(&mut out, "flame_bytes", self.flame_bytes as u64, true);
        push_kv_str(&mut out, "verdict", self.verdict.as_str(), true);
        push_kv_f64(&mut out, "cvar_095_ms", self.cvar_095_ms, true);
        push_kv_f64(&mut out, "evt_shape_xi", self.evt_shape_xi, true);
        push_kv_f64(
            &mut out,
            "bocpd_changepoint_prob",
            self.bocpd_changepoint_prob,
            true,
        );
        push_kv_bool(
            &mut out,
            "conformal_recalibrated",
            self.conformal_recalibrated,
            true,
        );
        push_kv_bool(
            &mut out,
            "tail_alarm_tripped",
            self.tail_alarm_tripped,
            true,
        );
        push_kv_u64(&mut out, "peak_rss_bytes", self.peak_rss_bytes, true);
        push_kv_str(&mut out, "bundle_digest", &self.bundle_digest, true);
        out.push_str("}\n");
        out
    }

    /// Serialize the full gate bundle into canonical JSON (`gate_bundle.json`).
    #[must_use]
    pub fn to_canonical_json(&self) -> String {
        let mut out = String::with_capacity(2048);
        out.push('{');
        push_kv_str(&mut out, "schema", &self.schema, false);
        push_kv_str(&mut out, "run_id", &self.run_id, true);
        push_kv_str(&mut out, "gate", self.gate.as_str(), true);
        push_kv_str(
            &mut out,
            "suite_lock_epoch_tag",
            &self.suite_lock_epoch_tag,
            true,
        );
        push_kv_str(
            &mut out,
            "suite_lock_reference_commit",
            &self.suite_lock_reference_commit,
            true,
        );
        push_kv_str(
            &mut out,
            "comparator_posture",
            self.comparator_posture.as_str(),
            true,
        );
        push_kv_str(&mut out, "claim_state", &self.claim_state, true);
        push_kv_str(&mut out, "verdict", self.verdict.as_str(), true);
        push_kv_bool(
            &mut out,
            "host_qualified_strict",
            self.host_qualified_strict,
            true,
        );
        push_kv_str(&mut out, "host_root", &self.host_root, true);
        push_kv_str(&mut out, "corpus_root", &self.corpus_root, true);
        push_kv_str(
            &mut out,
            "candidate_binary_sha256",
            &self.candidate_binary_sha256,
            true,
        );
        push_kv_opt_str(
            &mut out,
            "reference_binary_sha256",
            self.reference_binary_sha256.as_deref(),
            true,
        );
        push_kv_str(
            &mut out,
            "candidate_semantic_root",
            &self.candidate_semantic_root,
            true,
        );
        push_kv_opt_str(
            &mut out,
            "reference_semantic_root",
            self.reference_semantic_root.as_deref(),
            true,
        );
        push_kv_str(
            &mut out,
            "candidate_bundle_file",
            &self.candidate_bundle_file,
            true,
        );
        push_kv_opt_str(
            &mut out,
            "reference_bundle_file",
            self.reference_bundle_file.as_deref(),
            true,
        );
        push_kv_u64(
            &mut out,
            "attempts_started_candidate",
            u64::from(self.attempts_started_candidate),
            true,
        );
        push_kv_u64(
            &mut out,
            "attempts_retained_candidate",
            u64::from(self.attempts_retained_candidate),
            true,
        );
        push_kv_u64(
            &mut out,
            "valid_attempts_candidate",
            u64::from(self.valid_attempts_candidate),
            true,
        );
        push_kv_u64(
            &mut out,
            "attempts_started_reference",
            u64::from(self.attempts_started_reference),
            true,
        );
        push_kv_u64(
            &mut out,
            "attempts_retained_reference",
            u64::from(self.attempts_retained_reference),
            true,
        );
        push_kv_u64(
            &mut out,
            "valid_attempts_reference",
            u64::from(self.valid_attempts_reference),
            true,
        );
        push_kv_u64(&mut out, "trials", self.trials as u64, true);
        push_kv_bool(&mut out, "stopped_early", self.stopped_early, true);
        push_kv_f64(&mut out, "alpha", self.alpha, true);
        push_kv_f64(&mut out, "fln_median_ms", self.fln_median_ms, true);
        push_kv_f64(&mut out, "fln_mad_ms", self.fln_mad_ms, true);
        push_kv_f64(&mut out, "fln_p95_ms", self.fln_p95_ms, true);
        push_kv_f64(&mut out, "fln_p99_ms", self.fln_p99_ms, true);
        push_kv_opt_f64(&mut out, "ref_median_ms", self.ref_median_ms, true);
        push_kv_opt_f64(&mut out, "ref_mad_ms", self.ref_mad_ms, true);
        push_kv_opt_f64(&mut out, "ref_p95_ms", self.ref_p95_ms, true);
        push_kv_opt_f64(&mut out, "ref_p99_ms", self.ref_p99_ms, true);
        push_kv_opt_f64(&mut out, "ratio", self.ratio, true);
        push_kv_f64(&mut out, "e_value", self.e_value, true);
        push_kv_str(
            &mut out,
            "e_process_decision",
            &self.e_process_decision,
            true,
        );
        push_kv_opt_f64(&mut out, "ci_ratio_low", self.ci_ratio_low, true);
        push_kv_opt_f64(&mut out, "ci_ratio_high", self.ci_ratio_high, true);
        push_kv_f64(&mut out, "cvar_095_ms", self.cvar_095_ms, true);
        push_kv_f64(&mut out, "evt_shape_xi", self.evt_shape_xi, true);
        push_kv_bool(
            &mut out,
            "tail_alarm_tripped",
            self.tail_alarm_tripped,
            true,
        );
        push_kv_f64(
            &mut out,
            "bocpd_changepoint_prob",
            self.bocpd_changepoint_prob,
            true,
        );
        push_kv_bool(
            &mut out,
            "conformal_recalibrated",
            self.conformal_recalibrated,
            true,
        );
        push_kv_u64(&mut out, "peak_rss_bytes", self.peak_rss_bytes, true);
        push_kv_str(
            &mut out,
            "profiler_backend",
            self.profiler_backend.as_str(),
            true,
        );
        push_kv_str(&mut out, "flame_file", &self.flame_file, true);
        push_kv_str(&mut out, "flame_folded_file", &self.flame_folded_file, true);
        push_kv_u64(&mut out, "flame_bytes", self.flame_bytes as u64, true);
        push_kv_str(&mut out, "flame_sha256", &self.flame_sha256, true);
        out.push_str(",\"galaxy_brain_cards\":[");
        for (i, card) in self.galaxy_brain_cards.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(&card.to_canonical_json());
        }
        out.push(']');
        push_kv_str(&mut out, "bundle_digest", &self.bundle_digest, true);
        out.push_str("}\n");
        out
    }

    /// Parse a canonical `gate_bundle.json` string using pure `std` JSON parsing.
    pub fn from_canonical_json(input: &str) -> Result<Self, String> {
        let mut p = JsonParser::new(input);
        let top = p.parse_object()?;
        p.skip_ws();
        if !p.is_eof() {
            return Err(format!("trailing characters at byte {}", p.pos));
        }

        let schema = req_str(&top, "schema")?;
        if schema != GATE_BUNDLE_SCHEMA {
            return Err(format!(
                "unsupported gate bundle schema `{schema}` (expected `{GATE_BUNDLE_SCHEMA}`)"
            ));
        }
        let gate = PerfGateId::parse(&req_str(&top, "gate")?)?;
        let comparator_posture_raw = req_str(&top, "comparator_posture")?;
        let comparator_posture = ComparatorPosture::parse(&comparator_posture_raw)
            .ok_or_else(|| format!("invalid comparator_posture `{comparator_posture_raw}`"))?;
        let verdict_raw = req_str(&top, "verdict")?;
        let verdict = GateVerdict::parse(&verdict_raw)
            .ok_or_else(|| format!("invalid verdict `{verdict_raw}`"))?;
        let backend_raw = req_str(&top, "profiler_backend")?;
        let profiler_backend = ProfilerBackend::parse(&backend_raw)
            .ok_or_else(|| format!("invalid profiler_backend `{backend_raw}`"))?;

        let raw_cards = match top.get("galaxy_brain_cards") {
            Some(JsonVal::RawArray(items)) => items,
            _ => return Err("missing `galaxy_brain_cards` array".to_owned()),
        };
        let mut galaxy_brain_cards = Vec::with_capacity(raw_cards.len());
        for raw_card_json in raw_cards {
            let card = GalaxyBrainCard::from_canonical_json(raw_card_json)
                .map_err(|e| format!("invalid embedded GalaxyBrainCard: {e}"))?;
            galaxy_brain_cards.push(card);
        }

        Ok(Self {
            schema,
            run_id: req_str(&top, "run_id")?,
            gate,
            suite_lock_epoch_tag: req_str(&top, "suite_lock_epoch_tag")?,
            suite_lock_reference_commit: req_str(&top, "suite_lock_reference_commit")?,
            comparator_posture,
            claim_state: req_str(&top, "claim_state")?,
            verdict,
            host_qualified_strict: req_bool(&top, "host_qualified_strict")?,
            host_root: req_str(&top, "host_root")?,
            corpus_root: req_str(&top, "corpus_root")?,
            candidate_binary_sha256: req_str(&top, "candidate_binary_sha256")?,
            reference_binary_sha256: opt_str(&top, "reference_binary_sha256")?,
            candidate_semantic_root: req_str(&top, "candidate_semantic_root")?,
            reference_semantic_root: opt_str(&top, "reference_semantic_root")?,
            candidate_bundle_file: req_str(&top, "candidate_bundle_file")?,
            reference_bundle_file: opt_str(&top, "reference_bundle_file")?,
            attempts_started_candidate: req_u32(&top, "attempts_started_candidate")?,
            attempts_retained_candidate: req_u32(&top, "attempts_retained_candidate")?,
            valid_attempts_candidate: req_u32(&top, "valid_attempts_candidate")?,
            attempts_started_reference: req_u32(&top, "attempts_started_reference")?,
            attempts_retained_reference: req_u32(&top, "attempts_retained_reference")?,
            valid_attempts_reference: req_u32(&top, "valid_attempts_reference")?,
            trials: req_u64(&top, "trials")? as usize,
            stopped_early: req_bool(&top, "stopped_early")?,
            alpha: req_f64(&top, "alpha")?,
            fln_median_ms: req_f64(&top, "fln_median_ms")?,
            fln_mad_ms: req_f64(&top, "fln_mad_ms")?,
            fln_p95_ms: req_f64(&top, "fln_p95_ms")?,
            fln_p99_ms: req_f64(&top, "fln_p99_ms")?,
            ref_median_ms: opt_f64(&top, "ref_median_ms")?,
            ref_mad_ms: opt_f64(&top, "ref_mad_ms")?,
            ref_p95_ms: opt_f64(&top, "ref_p95_ms")?,
            ref_p99_ms: opt_f64(&top, "ref_p99_ms")?,
            ratio: opt_f64(&top, "ratio")?,
            e_value: req_f64(&top, "e_value")?,
            e_process_decision: req_str(&top, "e_process_decision")?,
            ci_ratio_low: opt_f64(&top, "ci_ratio_low")?,
            ci_ratio_high: opt_f64(&top, "ci_ratio_high")?,
            cvar_095_ms: req_f64(&top, "cvar_095_ms")?,
            evt_shape_xi: req_f64(&top, "evt_shape_xi")?,
            tail_alarm_tripped: req_bool(&top, "tail_alarm_tripped")?,
            bocpd_changepoint_prob: req_f64(&top, "bocpd_changepoint_prob")?,
            conformal_recalibrated: req_bool(&top, "conformal_recalibrated")?,
            peak_rss_bytes: req_u64(&top, "peak_rss_bytes")?,
            profiler_backend,
            flame_file: req_str(&top, "flame_file")?,
            flame_folded_file: req_str(&top, "flame_folded_file")?,
            flame_bytes: req_u64(&top, "flame_bytes")? as usize,
            flame_sha256: req_str(&top, "flame_sha256")?,
            galaxy_brain_cards,
            bundle_digest: req_str(&top, "bundle_digest")?,
        })
    }
}

/// Complete artifacts returned from a live [`run_gate_benchmark`] execution.
#[derive(Debug, Clone)]
pub struct GateRunOutput {
    pub record: GateBundleRecord,
    pub candidate_bundle: ValidatedBenchmarkBundle,
    pub reference_bundle: Option<ValidatedBenchmarkBundle>,
    pub flame: FlameArtifact,
}

/// Execute any of the 14 Plan §19.2 gates end-to-end with alternating A/B/A/B trials,
/// sequential e-process early stopping, EVT/CVaR tail risk checking, BOCPD + Conformal
/// tracking, flamegraph capture, and Galaxy-Brain card emission.
pub fn run_gate_benchmark(
    workload: &dyn GateWorkload,
    config: &GateRunConfig,
    scratch_dir: Option<&Path>,
) -> Result<GateRunOutput, String> {
    if config.min_trials == 0 || config.max_trials < config.min_trials {
        return Err(format!(
            "invalid trial bounds: min_trials={} max_trials={}",
            config.min_trials, config.max_trials
        ));
    }
    if config.max_trials > MAX_VALID_SAMPLES {
        return Err(format!(
            "max_trials={} exceeds MAX_VALID_SAMPLES={MAX_VALID_SAMPLES}",
            config.max_trials
        ));
    }
    if !config.alpha.is_finite() || config.alpha <= 0.0 || config.alpha >= 1.0 {
        return Err(format!("alpha must be in (0, 1), got {}", config.alpha));
    }

    let cwd = std::env::current_dir()
        .map_err(|e| format!("failed to read cwd: {e}"))?
        .to_string_lossy()
        .into_owned();

    let host = HostProfile::capture_local(LocalBuildIdentity {
        toolchain_manifest: b"franken_lean::fln-bench/1",
        target_triple: std::env::consts::ARCH,
        build_profile: if cfg!(debug_assertions) {
            "debug"
        } else {
            "release"
        },
        enabled_features: &[],
    })
    .map_err(|e| format!("host capture failed: {e:?}"))?;

    let host_qualified_strict = match qualify_host(&host, strict_pg1_host_policy()) {
        Ok(()) => true,
        Err(blocked) => {
            if !config.allow_shared_host {
                return Err(format!(
                    "host failed strict PG-1 qualification ({:?}); pass --allow-shared-host for non-PG1 development measurement",
                    blocked.failing_checks
                ));
            }
            false
        }
    };
    let host_policy = if host_qualified_strict {
        strict_pg1_host_policy()
    } else {
        shared_dev_host_policy()
    };

    let gate = workload.gate();
    let spec = gate.spec();
    let cand_inv = workload.candidate_invocation();
    let ref_inv_opt = workload.reference_invocation();
    let corpus_paths = workload.corpus_paths();

    let cand_hash = hash_file(&cand_inv.binary)?;
    let ref_hash_opt = match &ref_inv_opt {
        Some(inv) => Some(hash_file(&inv.binary)?),
        None => None,
    };
    let corpus_digest = corpus_root(&corpus_paths)?;
    let cand_order_root = input_order_root(&corpus_paths, &cand_inv.args);
    let ref_order_root = ref_inv_opt
        .as_ref()
        .map(|inv| input_order_root(&corpus_paths, &inv.args));

    let mut oracle_tools = vec![OracleToolIdentity {
        name: "candidate_fln".to_owned(),
        binary_hash: cand_hash,
    }];
    if let Some(rh) = ref_hash_opt {
        oracle_tools.push(OracleToolIdentity {
            name: format!("reference_{}", workload.oracle_tool_name()),
            binary_hash: rh,
        });
    }
    oracle_tools.sort();

    let warmed = match workload.cache_posture() {
        CachePosture::Warm => CacheCondition::Warm,
        CachePosture::Cold => CacheCondition::Cold,
    };
    let cand_cache = CacheState {
        filesystem: warmed,
        page_cache: warmed,
        reference_artifacts: CacheCondition::NotApplicable,
        candidate_artifacts: warmed,
        build_cache: warmed,
        imported_modules: warmed,
        daemon: warmed,
    };
    let ref_cache = CacheState {
        filesystem: warmed,
        page_cache: warmed,
        reference_artifacts: warmed,
        candidate_artifacts: CacheCondition::NotApplicable,
        build_cache: warmed,
        imported_modules: warmed,
        daemon: warmed,
    };

    // Interleaved warmup pairs (never included in timed attempts).
    for _ in 0..config.warmup_pairs {
        if let Some(ref_inv) = &ref_inv_opt {
            let _ = run_process_with_bounds(
                ref_inv,
                "warmup-ref".to_owned(),
                0,
                &cwd,
                host.root(),
                corpus_digest,
                ref_cache,
            );
        }
        let _ = run_process_with_bounds(
            &cand_inv,
            "warmup-cand".to_owned(),
            0,
            &cwd,
            host.root(),
            corpus_digest,
            cand_cache,
        );
    }

    // Sequential alternating A/B/A/B execution with anytime-valid e-process early stopping.
    let mut cand_execs: Vec<ExecutedAttempt> = Vec::with_capacity(config.max_trials as usize);
    let mut ref_execs: Vec<ExecutedAttempt> = Vec::with_capacity(config.max_trials as usize);
    let mut cand_valid_ms: Vec<f64> = Vec::new();
    let mut ref_valid_ms: Vec<f64> = Vec::new();
    let mut profile_samples: Vec<TrialProfileSample> = Vec::new();
    let mut peak_rss_bytes: u64 = 0;

    let mut e_ledger = EProcessAlarmLedger::new(config.alpha, 0.0)?;
    let mut stopped_early = false;
    let host_root = host.root();

    // Placeholder workload roots patched onto exact final manifests after sequential stop.
    let placeholder_root = hash(Domain::OperationalMeta, b"pending-workload-root");

    for ordinal in 0..config.max_trials {
        let cand_id = format!("cand-{ordinal}");
        let ref_id = format!("ref-{ordinal}");

        let (cand_ex, ref_ex_opt) = if let Some(ref_inv) = &ref_inv_opt {
            if ordinal % 2 == 0 {
                let r = run_process_with_bounds(
                    ref_inv,
                    ref_id,
                    ordinal,
                    &cwd,
                    host_root,
                    placeholder_root,
                    ref_cache,
                );
                let c = run_process_with_bounds(
                    &cand_inv,
                    cand_id,
                    ordinal,
                    &cwd,
                    host_root,
                    placeholder_root,
                    cand_cache,
                );
                (c, Some(r))
            } else {
                let c = run_process_with_bounds(
                    &cand_inv,
                    cand_id,
                    ordinal,
                    &cwd,
                    host_root,
                    placeholder_root,
                    cand_cache,
                );
                let r = run_process_with_bounds(
                    ref_inv,
                    ref_id,
                    ordinal,
                    &cwd,
                    host_root,
                    placeholder_root,
                    ref_cache,
                );
                (c, Some(r))
            }
        } else {
            let c = run_process_with_bounds(
                &cand_inv,
                cand_id,
                ordinal,
                &cwd,
                host_root,
                placeholder_root,
                cand_cache,
            );
            (c, None)
        };

        peak_rss_bytes = peak_rss_bytes.max(cand_ex.peak_rss_bytes);
        let cand_ms = match cand_ex.record.status {
            AttemptStatus::Valid { measurement } => Some((measurement as f64) / 1e6),
            _ => None,
        };
        profile_samples.push(TrialProfileSample {
            role: "candidate",
            ordinal,
            elapsed_us: (cand_ex.elapsed_ns / 1000).max(1),
            peak_rss_kib: cand_ex.peak_rss_bytes / 1024,
            valid: cand_ms.is_some(),
        });
        if let Some(ms) = cand_ms {
            cand_valid_ms.push(ms);
        }
        cand_execs.push(cand_ex);

        let ref_ms = if let Some(ref_ex) = ref_ex_opt {
            let rms = match ref_ex.record.status {
                AttemptStatus::Valid { measurement } => Some((measurement as f64) / 1e6),
                _ => None,
            };
            profile_samples.push(TrialProfileSample {
                role: "reference",
                ordinal,
                elapsed_us: (ref_ex.elapsed_ns / 1000).max(1),
                peak_rss_kib: ref_ex.peak_rss_bytes / 1024,
                valid: rms.is_some(),
            });
            if let Some(ms) = rms {
                ref_valid_ms.push(ms);
            }
            ref_execs.push(ref_ex);
            rms
        } else {
            None
        };

        if let (Some(c_ms), Some(r_ms)) = (cand_ms, ref_ms) {
            let decision = e_ledger.observe_pair(c_ms, r_ms);
            let executed = ordinal + 1;
            if executed >= config.min_trials && decision != EProcessDecision::Continue {
                stopped_early = true;
                break;
            }
        }
    }

    let valid_cand = u32::try_from(cand_valid_ms.len()).unwrap_or(0);
    if valid_cand == 0 {
        return Err(format!(
            "gate {}: 0 valid candidate attempts out of {} started (FL-INV-07 inconclusive)",
            gate,
            cand_execs.len()
        ));
    }

    let qual_tag = if host_qualified_strict {
        "strict"
    } else {
        "shared-host"
    };
    let cand_manifest = WorkloadManifest {
        schema_version: BENCHMARK_EVIDENCE_VERSION,
        workload_id: format!("{}:{}:candidate:{qual_tag}", gate, workload.workload_id()),
        workload_kind: spec.workload_kind,
        oracle_tools: oracle_tools.clone(),
        corpus_root: corpus_digest,
        input_order_root: cand_order_root,
        warmup_iterations: config.warmup_pairs,
        sample_plan: SamplePlan::FixedValidSamples {
            samples: valid_cand,
        },
        quantile_algorithm: QuantileAlgorithm::NearestRankV1,
        confidence_algorithm: ConfidenceAlgorithm::DistributionFreeMedian95V1,
        outlier_policy: OutlierPolicy::RetainAllV1,
        variance_threshold_basis_points: 10_000,
        cache_state: cand_cache,
        unit: MeasurementUnit::Nanoseconds,
        host_policy,
        resource_bounds: ResourceBounds {
            max_attempts: (cand_execs.len() as u32).saturating_add(4),
            max_measurement: 600_000_000_000,
            max_elapsed_ns_per_attempt: 600_000_000_000,
        },
    };
    let cand_wroot = cand_manifest.root();
    let cand_attempts: Vec<AttemptRecord> = cand_execs
        .iter()
        .map(|ex| {
            let mut rec = ex.record.clone();
            rec.workload_root = cand_wroot;
            rec
        })
        .collect();
    let cand_tel: Vec<AttemptTelemetry> =
        cand_execs.iter().map(|ex| ex.telemetry.clone()).collect();
    let cand_candidate = assemble_bundle(
        format!("{}-candidate", config.run_id),
        host.clone(),
        cand_manifest,
        cand_attempts,
        BenchmarkTelemetry {
            schema_version: BENCHMARK_EVIDENCE_VERSION,
            attempts: cand_tel,
        },
    )
    .map_err(|e| format!("candidate bundle assembly refused: {e:?}"))?;
    let cand_validated = validate_bundle(&cand_candidate)
        .map_err(|e| format!("candidate bundle validation refused: {e:?}"))?;

    let (ref_validated_opt, valid_ref) = if ref_inv_opt.is_some() {
        let vr = u32::try_from(ref_valid_ms.len()).unwrap_or(0);
        if vr == 0 {
            return Err(format!(
                "gate {}: 0 valid reference attempts out of {} started (FL-INV-07 inconclusive)",
                gate,
                ref_execs.len()
            ));
        }
        let ref_manifest = WorkloadManifest {
            schema_version: BENCHMARK_EVIDENCE_VERSION,
            workload_id: format!("{}:{}:reference:{qual_tag}", gate, workload.workload_id()),
            workload_kind: spec.workload_kind,
            oracle_tools,
            corpus_root: corpus_digest,
            input_order_root: ref_order_root.unwrap_or(cand_order_root),
            warmup_iterations: config.warmup_pairs,
            sample_plan: SamplePlan::FixedValidSamples { samples: vr },
            quantile_algorithm: QuantileAlgorithm::NearestRankV1,
            confidence_algorithm: ConfidenceAlgorithm::DistributionFreeMedian95V1,
            outlier_policy: OutlierPolicy::RetainAllV1,
            variance_threshold_basis_points: 10_000,
            cache_state: ref_cache,
            unit: MeasurementUnit::Nanoseconds,
            host_policy,
            resource_bounds: ResourceBounds {
                max_attempts: (ref_execs.len() as u32).saturating_add(4),
                max_measurement: 600_000_000_000,
                max_elapsed_ns_per_attempt: 600_000_000_000,
            },
        };
        let ref_wroot = ref_manifest.root();
        let ref_attempts: Vec<AttemptRecord> = ref_execs
            .iter()
            .map(|ex| {
                let mut rec = ex.record.clone();
                rec.workload_root = ref_wroot;
                rec
            })
            .collect();
        let ref_tel: Vec<AttemptTelemetry> =
            ref_execs.iter().map(|ex| ex.telemetry.clone()).collect();
        let ref_candidate = assemble_bundle(
            format!("{}-reference", config.run_id),
            host,
            ref_manifest,
            ref_attempts,
            BenchmarkTelemetry {
                schema_version: BENCHMARK_EVIDENCE_VERSION,
                attempts: ref_tel,
            },
        )
        .map_err(|e| format!("reference bundle assembly refused: {e:?}"))?;
        let ref_validated = validate_bundle(&ref_candidate)
            .map_err(|e| format!("reference bundle validation refused: {e:?}"))?;
        (Some(ref_validated), vr)
    } else {
        (None, 0)
    };

    let cand_dist = DistributionSummary::from_samples_ms(&cand_valid_ms)
        .ok_or_else(|| "empty valid candidate distribution".to_owned())?;
    let ref_dist = if !ref_valid_ms.is_empty() {
        DistributionSummary::from_samples_ms(&ref_valid_ms)
    } else {
        None
    };

    let ratio = ref_dist
        .as_ref()
        .filter(|r| r.median_ms > 1e-9)
        .map(|r| cand_dist.median_ms / r.median_ms);

    // EVT / CVaR tail-risk certificate
    let mut tail_policy = config.tail_policy;
    if tail_policy.absolute_cvar_budget_ms.is_none() {
        tail_policy.absolute_cvar_budget_ms = spec.max_p99_ms;
    }
    let tail_cert = TailBudgetCertificate::evaluate(
        &cand_valid_ms,
        if ref_valid_ms.is_empty() {
            None
        } else {
            Some(ref_valid_ms.as_slice())
        },
        tail_policy,
    )?;

    // BOCPD + Weighted Conformal tracking across prior commit series + current run samples
    let mut bocpd_stream = config.prior_commit_series.clone();
    if let Some(r) = ratio {
        bocpd_stream.push(r);
    } else {
        bocpd_stream.extend_from_slice(&cand_valid_ms);
    }
    let base_mean = bocpd_stream.first().copied().unwrap_or(1.0);
    let base_scale = (cand_dist.mad_ms / cand_dist.median_ms.max(1e-3)).max(0.05);
    let mut bocpd = BocpdConformalTracker::with_baseline(base_mean, base_scale);
    let mut last_bocpd = None;
    for &v in &bocpd_stream {
        last_bocpd = Some(bocpd.observe(v));
    }
    let (bocpd_cp_prob, map_run_length, conformal_q) = match last_bocpd {
        Some(rep) => (
            rep.bocpd_changepoint_prob,
            rep.map_run_length,
            rep.conformal_quantile,
        ),
        None => (0.0, 0, 0.0),
    };

    // Dedicated post-timing flamegraph capture (zero timed-trial contamination!)
    let flame = capture_flame_artifact(
        gate,
        &config.run_id,
        Some(&cand_inv),
        &profile_samples,
        scratch_dir,
        config.try_linux_perf,
    );

    // Honest Rule 0.5 classification
    let comparator_posture = if ref_validated_opt.is_some() {
        ComparatorPosture::SameInvocationLiveReference
    } else {
        ComparatorPosture::SelfOnlyMaintenance
    };
    let e_decision = e_ledger.decision();
    let e_value = e_ledger.regression_e_value();
    let (ci_low, ci_high) = if ref_validated_opt.is_some() && e_ledger.trials() > 0 {
        let (lo, hi) = e_ledger.ratio_confidence_sequence();
        (Some(lo), Some(hi))
    } else {
        (None, None)
    };

    let (claim_state, verdict) = match comparator_posture {
        ComparatorPosture::SelfOnlyMaintenance => {
            // RULE 0.5: self-speedup is MAINTENANCE, NEVER OBSERVED or WIN!
            ("TARGETED".to_owned(), GateVerdict::MaintenanceOnly)
        }
        ComparatorPosture::SameInvocationLiveReference => {
            let ratio_exceeds_target = match (ratio, spec.max_ratio_candidate_over_ref) {
                (Some(r), Some(max_r)) => r > max_r,
                _ => false,
            };
            let p50_exceeds = spec.max_p50_ms.is_some_and(|cap| cand_dist.median_ms > cap);
            let p95_exceeds = spec.max_p95_ms.is_some_and(|cap| cand_dist.p95_ms > cap);
            let p99_exceeds = spec.max_p99_ms.is_some_and(|cap| cand_dist.p99_ms > cap);
            let regressed = tail_cert.tail_alarm_tripped
                || e_decision == EProcessDecision::RegressionAlarm
                || ratio_exceeds_target
                || p50_exceeds
                || p95_exceeds
                || p99_exceeds;

            let v = if regressed {
                GateVerdict::ObservedRegression
            } else if e_decision == EProcessDecision::SpeedupConfirmed {
                GateVerdict::ObservedWin
            } else {
                GateVerdict::ObservedPass
            };
            ("OBSERVED".to_owned(), v)
        }
    };

    let cand_sem_root = cand_validated.roots().semantic.to_string();
    let ref_sem_root = ref_validated_opt
        .as_ref()
        .map(|b| b.roots().semantic.to_string());
    let flame_sha256 = flame.svg_digest.to_string();

    let mut evidence_links = vec![
        format!("candidate-semantic-root:{cand_sem_root}"),
        format!("flame-svg-sha256:{flame_sha256}"),
    ];
    if let Some(rsr) = &ref_sem_root {
        evidence_links.push(format!("reference-semantic-root:{rsr}"));
    }

    let card_ctx = GateCardContext {
        gate,
        run_id: config.run_id.clone(),
        trials: cand_execs.len(),
        alpha: config.alpha,
        fln_median_ms: cand_dist.median_ms,
        ref_median_ms: ref_dist.as_ref().map(|d| d.median_ms),
        ratio,
        e_value,
        e_decision,
        tail_cert: tail_cert.clone(),
        bocpd_changepoint_prob: bocpd_cp_prob,
        bocpd_tau: bocpd.config().changepoint_tau,
        map_run_length,
        conformal_recalibrated: bocpd.conformal_recalibrated(),
        conformal_quantile: conformal_q,
        regime_epoch: bocpd.regime_epoch(),
        verdict: verdict.as_str().to_owned(),
        evidence_links,
    };
    let robust_card = build_robust_risk_card(&card_ctx)
        .map_err(|e| format!("failed to build robust_risk Galaxy-Brain card: {e}"))?;
    let regime_card = build_regime_transition_card(&card_ctx)
        .map_err(|e| format!("failed to build regime_transition Galaxy-Brain card: {e}"))?;

    let mut record = GateBundleRecord {
        schema: GATE_BUNDLE_SCHEMA.to_owned(),
        run_id: config.run_id.clone(),
        gate,
        suite_lock_epoch_tag: config.epoch.tag.clone(),
        suite_lock_reference_commit: config.epoch.commit.clone(),
        comparator_posture,
        claim_state,
        verdict,
        host_qualified_strict,
        host_root: host_root.to_string(),
        corpus_root: corpus_digest.to_string(),
        candidate_binary_sha256: cand_hash.to_string(),
        reference_binary_sha256: ref_hash_opt.map(|d| d.to_string()),
        candidate_semantic_root: cand_sem_root,
        reference_semantic_root: ref_sem_root,
        candidate_bundle_file: "candidate.bundle.bin".to_owned(),
        reference_bundle_file: ref_validated_opt
            .as_ref()
            .map(|_| "reference.bundle.bin".to_owned()),
        attempts_started_candidate: cand_execs.len() as u32,
        attempts_retained_candidate: cand_validated.candidate().attempts.len() as u32,
        valid_attempts_candidate: valid_cand,
        attempts_started_reference: ref_execs.len() as u32,
        attempts_retained_reference: ref_validated_opt
            .as_ref()
            .map_or(0, |b| b.candidate().attempts.len() as u32),
        valid_attempts_reference: valid_ref,
        trials: cand_execs.len(),
        stopped_early,
        alpha: config.alpha,
        fln_median_ms: cand_dist.median_ms,
        fln_mad_ms: cand_dist.mad_ms,
        fln_p95_ms: cand_dist.p95_ms,
        fln_p99_ms: cand_dist.p99_ms,
        ref_median_ms: ref_dist.as_ref().map(|d| d.median_ms),
        ref_mad_ms: ref_dist.as_ref().map(|d| d.mad_ms),
        ref_p95_ms: ref_dist.as_ref().map(|d| d.p95_ms),
        ref_p99_ms: ref_dist.as_ref().map(|d| d.p99_ms),
        ratio,
        e_value,
        e_process_decision: e_decision.as_str().to_owned(),
        ci_ratio_low: ci_low,
        ci_ratio_high: ci_high,
        cvar_095_ms: tail_cert.cvar_095_ms,
        evt_shape_xi: tail_cert.evt_shape_xi,
        tail_alarm_tripped: tail_cert.tail_alarm_tripped,
        bocpd_changepoint_prob: bocpd_cp_prob,
        conformal_recalibrated: bocpd.conformal_recalibrated(),
        peak_rss_bytes,
        profiler_backend: flame.backend,
        flame_file: "flamegraph.svg".to_owned(),
        flame_folded_file: "flamegraph.folded".to_owned(),
        flame_bytes: flame.svg_bytes,
        flame_sha256,
        galaxy_brain_cards: vec![robust_card, regime_card],
        bundle_digest: String::new(),
    };
    record.bundle_digest = record.compute_bundle_digest();

    Ok(GateRunOutput {
        record,
        candidate_bundle: cand_validated,
        reference_bundle: ref_validated_opt,
        flame,
    })
}

/// Persist a complete, independently verifiable gate bundle directory on disk.
pub fn write_gate_bundle(out_dir: &Path, output: &GateRunOutput) -> Result<PathBuf, String> {
    fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed to create `{}`: {e}", out_dir.display()))?;

    fs::write(
        out_dir.join(&output.record.candidate_bundle_file),
        output.candidate_bundle.candidate().to_canonical_bytes(),
    )
    .map_err(|e| format!("write candidate.bundle.bin: {e}"))?;
    fs::write(
        out_dir.join("candidate.semantic.ndjson"),
        output.candidate_bundle.semantic_ndjson(),
    )
    .map_err(|e| format!("write candidate.semantic.ndjson: {e}"))?;
    fs::write(
        out_dir.join("candidate.telemetry.ndjson"),
        output.candidate_bundle.telemetry_ndjson(),
    )
    .map_err(|e| format!("write candidate.telemetry.ndjson: {e}"))?;

    if let (Some(ref_bundle), Some(ref_file)) = (
        &output.reference_bundle,
        &output.record.reference_bundle_file,
    ) {
        fs::write(
            out_dir.join(ref_file),
            ref_bundle.candidate().to_canonical_bytes(),
        )
        .map_err(|e| format!("write reference.bundle.bin: {e}"))?;
        fs::write(
            out_dir.join("reference.semantic.ndjson"),
            ref_bundle.semantic_ndjson(),
        )
        .map_err(|e| format!("write reference.semantic.ndjson: {e}"))?;
        fs::write(
            out_dir.join("reference.telemetry.ndjson"),
            ref_bundle.telemetry_ndjson(),
        )
        .map_err(|e| format!("write reference.telemetry.ndjson: {e}"))?;
    }

    fs::write(out_dir.join(&output.record.flame_file), &output.flame.svg)
        .map_err(|e| format!("write flamegraph.svg: {e}"))?;
    fs::write(
        out_dir.join(&output.record.flame_folded_file),
        &output.flame.folded_stacks,
    )
    .map_err(|e| format!("write flamegraph.folded: {e}"))?;
    fs::write(
        out_dir.join("summary.ndjson"),
        output.record.summary_ndjson(),
    )
    .map_err(|e| format!("write summary.ndjson: {e}"))?;

    let json_path = out_dir.join("gate_bundle.json");
    fs::write(&json_path, output.record.to_canonical_json())
        .map_err(|e| format!("write gate_bundle.json: {e}"))?;
    Ok(json_path)
}

/// Specific anti-gaming refusal emitted by [`validate_gate_bundle`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GateBundleRefusal {
    IoError(String),
    ParseError(String),
    BundleDigestMismatch {
        declared: String,
        recomputed: String,
    },
    MissingLiveReferenceComparator(String),
    AttemptsDroppedOrHashMismatch(String),
    StaleEpochPin {
        bundle_tag: String,
        bundle_commit: String,
        expected_tag: String,
        expected_commit: String,
    },
    MissingOrInvalidFlameArtifact(String),
    MissingGalaxyBrainCard {
        required_kind: &'static str,
    },
    HostOrCorpusMismatch(String),
}

impl fmt::Display for GateBundleRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::IoError(msg) => write!(f, "FLN-GATE-IO: {msg}"),
            Self::ParseError(msg) => write!(f, "FLN-GATE-PARSE: {msg}"),
            Self::BundleDigestMismatch {
                declared,
                recomputed,
            } => write!(
                f,
                "FLN-GATE-DIGEST: bundle_digest mismatch (declared={declared}, recomputed={recomputed})"
            ),
            Self::MissingLiveReferenceComparator(msg) => {
                write!(f, "FLN-GATE-RULE05-NO-REF: {msg}")
            }
            Self::AttemptsDroppedOrHashMismatch(msg) => {
                write!(f, "FLN-GATE-ATTEMPTS-TAMPERED: {msg}")
            }
            Self::StaleEpochPin {
                bundle_tag,
                bundle_commit,
                expected_tag,
                expected_commit,
            } => write!(
                f,
                "FLN-GATE-STALE-EPOCH: bundle epoch ({bundle_tag}@{bundle_commit}) != SUITE.lock ({expected_tag}@{expected_commit})"
            ),
            Self::MissingOrInvalidFlameArtifact(msg) => write!(f, "FLN-GATE-NO-FLAME: {msg}"),
            Self::MissingGalaxyBrainCard { required_kind } => {
                write!(
                    f,
                    "FLN-GATE-NO-GALAXY-BRAIN: missing required `{required_kind}` transparency card"
                )
            }
            Self::HostOrCorpusMismatch(msg) => write!(f, "FLN-GATE-HOST-CORPUS: {msg}"),
        }
    }
}

impl std::error::Error for GateBundleRefusal {}

/// Independently validate a persisted `fln-bench` gate bundle directory or `gate_bundle.json`.
///
/// Refuses every anti-gaming failure mode:
/// - missing live Reference comparator when claiming `OBSERVED` (`require_observed` or `claim_state == "OBSERVED"`),
/// - dropped invalid/failed attempts or tampered `candidate.bundle.bin` / `reference.bundle.bin`,
/// - stale `SUITE.lock` epoch pin,
/// - missing, empty, or digest-mismatched SVG flamegraph artifact,
/// - missing `robust_risk` or `regime_transition` Galaxy-Brain cards,
/// - tampered `bundle_digest`.
pub fn validate_gate_bundle(
    bundle_dir_or_json: &Path,
    expected_epoch: Option<&SuiteLockEpoch>,
    require_observed: bool,
) -> Result<GateBundleRecord, GateBundleRefusal> {
    let (dir, json_path) = if bundle_dir_or_json.is_dir() {
        (
            bundle_dir_or_json.to_path_buf(),
            bundle_dir_or_json.join("gate_bundle.json"),
        )
    } else {
        let parent = bundle_dir_or_json
            .parent()
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf();
        (parent, bundle_dir_or_json.to_path_buf())
    };

    let raw_json = fs::read_to_string(&json_path).map_err(|e| {
        GateBundleRefusal::IoError(format!("cannot read `{}`: {e}", json_path.display()))
    })?;
    let record =
        GateBundleRecord::from_canonical_json(&raw_json).map_err(GateBundleRefusal::ParseError)?;

    // 1. Tamper-evident outer digest check
    let recomputed = record.compute_bundle_digest();
    if record.bundle_digest != recomputed {
        return Err(GateBundleRefusal::BundleDigestMismatch {
            declared: record.bundle_digest,
            recomputed,
        });
    }

    // 2. Epoch freshness check against current SUITE.lock
    if let Some(epoch) = expected_epoch
        && (record.suite_lock_epoch_tag != epoch.tag
            || record.suite_lock_reference_commit != epoch.commit)
    {
        return Err(GateBundleRefusal::StaleEpochPin {
            bundle_tag: record.suite_lock_epoch_tag,
            bundle_commit: record.suite_lock_reference_commit,
            expected_tag: epoch.tag.clone(),
            expected_commit: epoch.commit.clone(),
        });
    }

    // 3. Rule 0.5 live same-invocation Reference comparator enforcement
    let claims_observed = record.claim_state == "OBSERVED"
        || matches!(
            record.verdict,
            GateVerdict::ObservedPass
                | GateVerdict::ObservedWin
                | GateVerdict::ObservedRegression
                | GateVerdict::ObservedInconclusive
        );
    if require_observed || claims_observed {
        if record.comparator_posture != ComparatorPosture::SameInvocationLiveReference {
            return Err(GateBundleRefusal::MissingLiveReferenceComparator(
                "OBSERVED/WIN claims strictly require `same-invocation-live-reference` posture (Rule 0.5: self-only runs are MAINTENANCE-only)".to_owned(),
            ));
        }
        if record
            .reference_binary_sha256
            .as_deref()
            .is_none_or(str::is_empty)
            || record
                .reference_semantic_root
                .as_deref()
                .is_none_or(str::is_empty)
            || record.reference_bundle_file.is_none()
            || record.ref_median_ms.is_none()
        {
            return Err(GateBundleRefusal::MissingLiveReferenceComparator(
                "OBSERVED bundle is missing live reference binary hash, semantic root, bundle file, or median".to_owned(),
            ));
        }
        if record.claim_state != "OBSERVED" {
            return Err(GateBundleRefusal::MissingLiveReferenceComparator(format!(
                "require_observed=true refused bundle with claim_state=`{}` (verdict=`{}`)",
                record.claim_state,
                record.verdict.as_str()
            )));
        }
    }

    // 4. Raw attempt retention & cryptographic W1 BenchmarkBundleCandidate validation
    if record.attempts_started_candidate != record.attempts_retained_candidate
        || record.attempts_started_candidate == 0
    {
        return Err(GateBundleRefusal::AttemptsDroppedOrHashMismatch(format!(
            "candidate started={} != retained={}",
            record.attempts_started_candidate, record.attempts_retained_candidate
        )));
    }
    let cand_bin_path = dir.join(&record.candidate_bundle_file);
    let cand_bytes = fs::read(&cand_bin_path).map_err(|e| {
        GateBundleRefusal::AttemptsDroppedOrHashMismatch(format!(
            "cannot read candidate bundle `{}`: {e}",
            cand_bin_path.display()
        ))
    })?;
    let cand_validated = validate_bundle_bytes(&cand_bytes).map_err(|e| {
        GateBundleRefusal::AttemptsDroppedOrHashMismatch(format!(
            "candidate bundle failed independent fln_bench::validate_bundle_bytes: {e:?}"
        ))
    })?;
    if cand_validated.roots().semantic.to_string() != record.candidate_semantic_root {
        return Err(GateBundleRefusal::AttemptsDroppedOrHashMismatch(format!(
            "candidate semantic_root mismatch: binary {} != json {}",
            cand_validated.roots().semantic,
            record.candidate_semantic_root
        )));
    }
    if cand_validated.candidate().attempts.len() as u32 != record.attempts_started_candidate {
        return Err(GateBundleRefusal::AttemptsDroppedOrHashMismatch(format!(
            "candidate binary retains {} attempt(s) != declared started {}",
            cand_validated.candidate().attempts.len(),
            record.attempts_started_candidate
        )));
    }
    if cand_validated.roots().host.to_string() != record.host_root {
        return Err(GateBundleRefusal::HostOrCorpusMismatch(format!(
            "candidate host_root {} != bundle host_root {}",
            cand_validated.roots().host,
            record.host_root
        )));
    }

    if let Some(ref_file) = &record.reference_bundle_file {
        if record.attempts_started_reference != record.attempts_retained_reference
            || record.attempts_started_reference == 0
        {
            return Err(GateBundleRefusal::AttemptsDroppedOrHashMismatch(format!(
                "reference started={} != retained={}",
                record.attempts_started_reference, record.attempts_retained_reference
            )));
        }
        let ref_bin_path = dir.join(ref_file);
        let ref_bytes = fs::read(&ref_bin_path).map_err(|e| {
            GateBundleRefusal::AttemptsDroppedOrHashMismatch(format!(
                "cannot read reference bundle `{}`: {e}",
                ref_bin_path.display()
            ))
        })?;
        let ref_validated = validate_bundle_bytes(&ref_bytes).map_err(|e| {
            GateBundleRefusal::AttemptsDroppedOrHashMismatch(format!(
                "reference bundle failed independent fln_bench::validate_bundle_bytes: {e:?}"
            ))
        })?;
        if Some(ref_validated.roots().semantic.to_string()) != record.reference_semantic_root {
            return Err(GateBundleRefusal::AttemptsDroppedOrHashMismatch(format!(
                "reference semantic_root mismatch: binary {} != json {:?}",
                ref_validated.roots().semantic,
                record.reference_semantic_root
            )));
        }
        if ref_validated.candidate().attempts.len() as u32 != record.attempts_started_reference {
            return Err(GateBundleRefusal::AttemptsDroppedOrHashMismatch(format!(
                "reference binary retains {} attempt(s) != declared started {}",
                ref_validated.candidate().attempts.len(),
                record.attempts_started_reference
            )));
        }
        // Same-invocation invariant: identical host_root and identical corpus_root!
        if ref_validated.roots().host != cand_validated.roots().host {
            return Err(GateBundleRefusal::HostOrCorpusMismatch(
                "candidate and reference host_root differ (cross-host comparison refused)"
                    .to_owned(),
            ));
        }
        let cand_corpus = cand_validated
            .candidate()
            .workload
            .as_ref()
            .map(|w| w.corpus_root);
        let ref_corpus = ref_validated
            .candidate()
            .workload
            .as_ref()
            .map(|w| w.corpus_root);
        if cand_corpus != ref_corpus {
            return Err(GateBundleRefusal::HostOrCorpusMismatch(
                "candidate and reference corpus_root differ (mismatched workload refused)"
                    .to_owned(),
            ));
        }
    }

    // 5. Mandatory verified SVG flamegraph artifact
    let flame_path = dir.join(&record.flame_file);
    verify_flame_artifact_file(&flame_path, record.flame_bytes, &record.flame_sha256)
        .map_err(GateBundleRefusal::MissingOrInvalidFlameArtifact)?;

    // 6. Mandatory Galaxy-Brain transparency cards (`robust_risk` + `regime_transition`)
    let has_robust = record
        .galaxy_brain_cards
        .iter()
        .any(|c| c.card_kind() == GalaxyBrainCardKind::RobustRisk);
    if !has_robust {
        return Err(GateBundleRefusal::MissingGalaxyBrainCard {
            required_kind: "robust_risk",
        });
    }
    let has_regime = record
        .galaxy_brain_cards
        .iter()
        .any(|c| c.card_kind() == GalaxyBrainCardKind::RegimeTransition);
    if !has_regime {
        return Err(GateBundleRefusal::MissingGalaxyBrainCard {
            required_kind: "regime_transition",
        });
    }

    Ok(record)
}

/// Build a synthetic but cryptographically valid `BenchmarkBundleCandidate` for deterministic
/// unit/negative-control testing (all attempts validated through `assemble_bundle`).
pub fn build_validated_candidate_from_measurements(
    run_id: &str,
    gate: PerfGateId,
    role: &str,
    host: HostProfile,
    corpus_digest: Digest,
    oracle_tools: Vec<OracleToolIdentity>,
    statuses: Vec<AttemptStatus>,
) -> Result<ValidatedBenchmarkBundle, String> {
    let valid_count = statuses
        .iter()
        .filter(|s| matches!(s, AttemptStatus::Valid { .. }))
        .count() as u32;
    if valid_count == 0 {
        return Err("at least one valid attempt is required".to_owned());
    }
    let cache_state = CacheState {
        filesystem: CacheCondition::Warm,
        page_cache: CacheCondition::Warm,
        reference_artifacts: CacheCondition::Warm,
        candidate_artifacts: CacheCondition::Warm,
        build_cache: CacheCondition::Warm,
        imported_modules: CacheCondition::Warm,
        daemon: CacheCondition::Warm,
    };
    let manifest = WorkloadManifest {
        schema_version: BENCHMARK_EVIDENCE_VERSION,
        workload_id: format!("{gate}:{role}:synthetic"),
        workload_kind: gate.spec().workload_kind,
        oracle_tools,
        corpus_root: corpus_digest,
        input_order_root: hash(Domain::OperationalMeta, role.as_bytes()),
        warmup_iterations: 0,
        sample_plan: SamplePlan::FixedValidSamples {
            samples: valid_count,
        },
        quantile_algorithm: QuantileAlgorithm::NearestRankV1,
        confidence_algorithm: ConfidenceAlgorithm::DistributionFreeMedian95V1,
        outlier_policy: OutlierPolicy::RetainAllV1,
        variance_threshold_basis_points: 10_000,
        cache_state,
        unit: MeasurementUnit::Nanoseconds,
        host_policy: shared_dev_host_policy(),
        resource_bounds: ResourceBounds {
            max_attempts: (statuses.len() as u32).saturating_add(4),
            max_measurement: 600_000_000_000,
            max_elapsed_ns_per_attempt: 600_000_000_000,
        },
    };
    let hroot = host.root();
    let wroot = manifest.root();
    let mut records = Vec::with_capacity(statuses.len());
    let mut telemetry = Vec::with_capacity(statuses.len());
    for (idx, st) in statuses.into_iter().enumerate() {
        let elapsed_ns = match st {
            AttemptStatus::Valid { measurement } => measurement.max(1),
            _ => 1_000_000,
        };
        let attempt_id = format!("{role}-{idx}");
        records.push(AttemptRecord {
            attempt_id: attempt_id.clone(),
            ordinal: idx as u32,
            host_root: hroot,
            workload_root: wroot,
            cache_state,
            profiler: ProfilerState::Disabled,
            status: st,
        });
        telemetry.push(AttemptTelemetry {
            attempt_id,
            wall_clock_start_ns: 1_700_000_000_000_000_000 + (idx as u64) * 10_000_000,
            elapsed_ns,
            process_id: 1000 + idx as u32,
            absolute_working_directory: "/data/projects/franken_lean".to_owned(),
            counters: vec![CounterReading {
                name: "wall_ns".to_owned(),
                value: elapsed_ns,
            }],
        });
    }
    let cand: BenchmarkBundleCandidate = assemble_bundle(
        run_id.to_owned(),
        host,
        manifest,
        records,
        BenchmarkTelemetry {
            schema_version: BENCHMARK_EVIDENCE_VERSION,
            attempts: telemetry,
        },
    )
    .map_err(|e| format!("assemble_bundle failed: {e:?}"))?;
    validate_bundle(&cand).map_err(|e| format!("validate_bundle failed: {e:?}"))
}

// ============================================================================
// Pure-`std` Canonical JSON Helpers (Zero External Dependencies)
// ============================================================================

fn opt_f64_key(v: Option<f64>) -> String {
    v.map_or_else(|| "null".to_owned(), |x| format!("{x:.6}"))
}

fn json_escape_into(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn push_kv_str(out: &mut String, k: &str, v: &str, comma: bool) {
    if comma {
        out.push(',');
    }
    json_escape_into(out, k);
    out.push(':');
    json_escape_into(out, v);
}

fn push_kv_opt_str(out: &mut String, k: &str, v: Option<&str>, comma: bool) {
    if comma {
        out.push(',');
    }
    json_escape_into(out, k);
    out.push(':');
    match v {
        Some(s) => json_escape_into(out, s),
        None => out.push_str("null"),
    }
}

fn push_kv_u64(out: &mut String, k: &str, v: u64, comma: bool) {
    if comma {
        out.push(',');
    }
    json_escape_into(out, k);
    let _ = write!(out, ":{v}");
}

fn push_kv_bool(out: &mut String, k: &str, v: bool, comma: bool) {
    if comma {
        out.push(',');
    }
    json_escape_into(out, k);
    out.push_str(if v { ":true" } else { ":false" });
}

fn push_kv_f64(out: &mut String, k: &str, v: f64, comma: bool) {
    if comma {
        out.push(',');
    }
    json_escape_into(out, k);
    out.push(':');
    let clean = if v.is_finite() {
        if v == 0.0 { 0.0 } else { v }
    } else {
        0.0
    };
    let s = format!("{clean}");
    out.push_str(&s);
    if !s.contains('.') && !s.contains('e') && !s.contains('E') {
        out.push_str(".0");
    }
}

fn push_kv_opt_f64(out: &mut String, k: &str, v: Option<f64>, comma: bool) {
    match v {
        Some(x) => push_kv_f64(out, k, x, comma),
        None => {
            if comma {
                out.push(',');
            }
            json_escape_into(out, k);
            out.push_str(":null");
        }
    }
}

enum JsonVal {
    Null,
    Bool(bool),
    Number(String),
    Str(String),
    RawArray(Vec<String>),
}

struct JsonParser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn is_eof(&self) -> bool {
        self.pos >= self.bytes.len()
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_object(&mut self) -> Result<BTreeMap<String, JsonVal>, String> {
        self.skip_ws();
        if self.peek() != Some(b'{') {
            return Err(format!("expected `{{` at byte {}", self.pos));
        }
        self.pos += 1;
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(map);
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(format!("expected `:` at byte {}", self.pos));
            }
            self.pos += 1;
            self.skip_ws();
            let val = self.parse_value()?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    break;
                }
                _ => return Err(format!("expected `,` or `}}` at byte {}", self.pos)),
            }
        }
        Ok(map)
    }

    fn parse_value(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'"') => Ok(JsonVal::Str(self.parse_string()?)),
            Some(b'[') => Ok(JsonVal::RawArray(self.parse_raw_array()?)),
            Some(b't') if self.src[self.pos..].starts_with("true") => {
                self.pos += 4;
                Ok(JsonVal::Bool(true))
            }
            Some(b'f') if self.src[self.pos..].starts_with("false") => {
                self.pos += 5;
                Ok(JsonVal::Bool(false))
            }
            Some(b'n') if self.src[self.pos..].starts_with("null") => {
                self.pos += 4;
                Ok(JsonVal::Null)
            }
            Some(b'-' | b'0'..=b'9') => {
                let start = self.pos;
                while let Some(b) = self.peek() {
                    if b.is_ascii_digit() || matches!(b, b'-' | b'+' | b'.' | b'e' | b'E') {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                Ok(JsonVal::Number(self.src[start..self.pos].to_owned()))
            }
            _ => Err(format!("unexpected JSON token at byte {}", self.pos)),
        }
    }

    fn parse_raw_array(&mut self) -> Result<Vec<String>, String> {
        if self.peek() != Some(b'[') {
            return Err(format!("expected `[` at byte {}", self.pos));
        }
        self.pos += 1;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(items);
        }
        loop {
            self.skip_ws();
            let start = self.pos;
            self.skip_balanced_value()?;
            items.push(self.src[start..self.pos].trim().to_owned());
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    break;
                }
                _ => return Err(format!("expected `,` or `]` at byte {}", self.pos)),
            }
        }
        Ok(items)
    }

    fn skip_balanced_value(&mut self) -> Result<(), String> {
        self.skip_ws();
        match self.peek() {
            Some(b'{') | Some(b'[') => {
                let mut depth = 0usize;
                let mut in_str = false;
                let mut escape = false;
                while self.pos < self.bytes.len() {
                    let b = self.bytes[self.pos];
                    self.pos += 1;
                    if in_str {
                        if escape {
                            escape = false;
                        } else if b == b'\\' {
                            escape = true;
                        } else if b == b'"' {
                            in_str = false;
                        }
                        continue;
                    }
                    match b {
                        b'"' => in_str = true,
                        b'{' | b'[' => depth += 1,
                        b'}' | b']' => {
                            depth = depth
                                .checked_sub(1)
                                .ok_or_else(|| "unbalanced JSON brackets".to_owned())?;
                            if depth == 0 {
                                return Ok(());
                            }
                        }
                        _ => {}
                    }
                }
                Err("unterminated JSON object/array".to_owned())
            }
            Some(b'"') => {
                let _ = self.parse_string()?;
                Ok(())
            }
            _ => {
                let _ = self.parse_value()?;
                Ok(())
            }
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err(format!("expected `\"` at byte {}", self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let ch = self.src[self.pos..]
                .chars()
                .next()
                .ok_or_else(|| "unterminated string".to_owned())?;
            self.pos += ch.len_utf8();
            match ch {
                '"' => return Ok(out),
                '\\' => {
                    let esc = self.src[self.pos..]
                        .chars()
                        .next()
                        .ok_or_else(|| "unterminated escape".to_owned())?;
                    self.pos += esc.len_utf8();
                    match esc {
                        '"' => out.push('"'),
                        '\\' => out.push('\\'),
                        '/' => out.push('/'),
                        'n' => out.push('\n'),
                        'r' => out.push('\r'),
                        't' => out.push('\t'),
                        'b' => out.push('\u{0008}'),
                        'f' => out.push('\u{000c}'),
                        'u' => {
                            let hex = self
                                .src
                                .get(self.pos..self.pos + 4)
                                .ok_or_else(|| "truncated \\u escape".to_owned())?;
                            self.pos += 4;
                            let code = u32::from_str_radix(hex, 16)
                                .map_err(|_| format!("invalid \\u hex `{hex}`"))?;
                            let c = char::from_u32(code)
                                .ok_or_else(|| format!("invalid unicode scalar {code:#x}"))?;
                            out.push(c);
                        }
                        other => return Err(format!("unsupported JSON escape `\\{other}`")),
                    }
                }
                c => out.push(c),
            }
        }
        Err("unterminated JSON string".to_owned())
    }
}

fn req_str(map: &BTreeMap<String, JsonVal>, key: &str) -> Result<String, String> {
    match map.get(key) {
        Some(JsonVal::Str(s)) => Ok(s.clone()),
        _ => Err(format!("missing or non-string field `{key}`")),
    }
}

fn opt_str(map: &BTreeMap<String, JsonVal>, key: &str) -> Result<Option<String>, String> {
    match map.get(key) {
        Some(JsonVal::Null) | None => Ok(None),
        Some(JsonVal::Str(s)) => Ok(Some(s.clone())),
        _ => Err(format!("field `{key}` must be string or null")),
    }
}

fn req_bool(map: &BTreeMap<String, JsonVal>, key: &str) -> Result<bool, String> {
    match map.get(key) {
        Some(JsonVal::Bool(b)) => Ok(*b),
        _ => Err(format!("missing or non-bool field `{key}`")),
    }
}

fn req_u64(map: &BTreeMap<String, JsonVal>, key: &str) -> Result<u64, String> {
    match map.get(key) {
        Some(JsonVal::Number(s)) => s
            .parse::<u64>()
            .map_err(|e| format!("field `{key}` invalid u64 `{s}`: {e}")),
        _ => Err(format!("missing or non-number field `{key}`")),
    }
}

fn req_u32(map: &BTreeMap<String, JsonVal>, key: &str) -> Result<u32, String> {
    let v = req_u64(map, key)?;
    u32::try_from(v).map_err(|_| format!("field `{key}` overflows u32: {v}"))
}

fn req_f64(map: &BTreeMap<String, JsonVal>, key: &str) -> Result<f64, String> {
    match map.get(key) {
        Some(JsonVal::Number(s)) => {
            let v = s
                .parse::<f64>()
                .map_err(|e| format!("field `{key}` invalid f64 `{s}`: {e}"))?;
            if !v.is_finite() {
                return Err(format!("field `{key}` must be finite"));
            }
            Ok(v)
        }
        _ => Err(format!("missing or non-number field `{key}`")),
    }
}

fn opt_f64(map: &BTreeMap<String, JsonVal>, key: &str) -> Result<Option<f64>, String> {
    match map.get(key) {
        Some(JsonVal::Null) | None => Ok(None),
        Some(JsonVal::Number(s)) => {
            let v = s
                .parse::<f64>()
                .map_err(|e| format!("field `{key}` invalid f64 `{s}`: {e}"))?;
            if !v.is_finite() {
                return Err(format!("field `{key}` must be finite"));
            }
            Ok(Some(v))
        }
        _ => Err(format!("field `{key}` must be number or null")),
    }
}
