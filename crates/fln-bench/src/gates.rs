//! Authoritative Plan §19.2 Performance Gate Registry (`PG-1..PG-M`), `SUITE.lock`
//! epoch pin parser, and rank-2 process-spawning [`GateWorkload`] abstraction
//! (bead `fln-rc1218-bridge-program-gtxv.47`).
//!
//! Structural invariant (`ci/WORKSPACE_GRAPH.txt`): `fln-bench` sits at rank 2
//! (`fln-bench -> fln-core`, `fln-bench -> fln-hash`) and NEVER links upward into
//! `fln-kernel`, `fln-elab`, `fln`, or `fln-cli`. Every [`GateWorkload`] drives
//! compiled release FrankenLean binaries and live pinned Reference binaries as
//! isolated child processes so heap, allocator, and page-cache boundaries stay true.

use std::fmt;
use std::path::PathBuf;

use crate::WorkloadKind;

/// Closed inventory of all 14 Plan §19.2 performance gates.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PerfGateId {
    /// PG-1 The Judge: kernel-recheck of the full mathlib olean set.
    Pg1,
    /// PG-1b Consensus tax: §8.3c checker sampling/release/receipt/log overhead.
    Pg1b,
    /// PG-2 Cold Corpus: full mathlib elaboration wall-clock vs Reference.
    Pg2,
    /// PG-3 The Cone: leaf-edit incremental rebuild from warm Ledger.
    Pg3,
    /// PG-4 Attach: daemon warm/cold attach latency vs Reference worker import.
    Pg4,
    /// PG-5 Determinism: bit-identical outputs across {1, 8, 32} (and weekly {96}+) threads.
    Pg5,
    /// PG-6 Memory: daemon steady RSS (>= 8 files), 4h soak leaks, per-decl peak.
    Pg6,
    /// PG-7 Golem: interpreter (>= 3x Ref interp) and Iron-JIT (>= 0.5x Ref precompiled).
    Pg7,
    /// PG-8 Codec: olean read throughput >= Ref and 100% bit-stable write round-trip.
    Pg8,
    /// PG-9 Verdict: `bv_decide` 100% agreement and wall <= 2x Ref-with-CaDiCaL.
    Pg9,
    /// PG-10 Cache: WAN lossy CAS hydration >= 2x `lake exe cache get`, clean >= 1x.
    Pg10,
    /// PG-K Bignum: kernel-reduction arithmetic mix <= 1.15x GMP-backed Reference.
    PgK,
    /// PG-L Latency: staged interactive latency ladder (ack/syntax/first-goal).
    PgL,
    /// PG-M Mirror: metaprogram-corpus rig (C2) wall <= 1.25x Ref at G4, <= 0.9x at G6.
    PgM,
}

impl PerfGateId {
    /// All 14 Plan §19.2 gates in canonical order.
    pub const ALL: [Self; 14] = [
        Self::Pg1,
        Self::Pg1b,
        Self::Pg2,
        Self::Pg3,
        Self::Pg4,
        Self::Pg5,
        Self::Pg6,
        Self::Pg7,
        Self::Pg8,
        Self::Pg9,
        Self::Pg10,
        Self::PgK,
        Self::PgL,
        Self::PgM,
    ];

    /// Canonical wire string matching Plan §19.2 verbatim.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Pg1 => "PG-1",
            Self::Pg1b => "PG-1b",
            Self::Pg2 => "PG-2",
            Self::Pg3 => "PG-3",
            Self::Pg4 => "PG-4",
            Self::Pg5 => "PG-5",
            Self::Pg6 => "PG-6",
            Self::Pg7 => "PG-7",
            Self::Pg8 => "PG-8",
            Self::Pg9 => "PG-9",
            Self::Pg10 => "PG-10",
            Self::PgK => "PG-K",
            Self::PgL => "PG-L",
            Self::PgM => "PG-M",
        }
    }

    /// Parse a gate identifier (case-insensitive on ASCII letters; strict set membership).
    pub fn parse(raw: &str) -> Result<Self, String> {
        let normalized = raw.trim().to_ascii_uppercase();
        match normalized.as_str() {
            "PG-1" => Ok(Self::Pg1),
            "PG-1B" => Ok(Self::Pg1b),
            "PG-2" => Ok(Self::Pg2),
            "PG-3" => Ok(Self::Pg3),
            "PG-4" => Ok(Self::Pg4),
            "PG-5" => Ok(Self::Pg5),
            "PG-6" => Ok(Self::Pg6),
            "PG-7" => Ok(Self::Pg7),
            "PG-8" => Ok(Self::Pg8),
            "PG-9" => Ok(Self::Pg9),
            "PG-10" => Ok(Self::Pg10),
            "PG-K" => Ok(Self::PgK),
            "PG-L" => Ok(Self::PgL),
            "PG-M" => Ok(Self::PgM),
            _ => Err(format!(
                "unknown performance gate `{raw}`; expected one of PG-1, PG-1b, PG-2, PG-3, \
                 PG-4, PG-5, PG-6, PG-7, PG-8, PG-9, PG-10, PG-K, PG-L, PG-M"
            )),
        }
    }

    /// Return the static Plan §19.2 specification for this gate.
    #[must_use]
    pub const fn spec(self) -> &'static PerfGateSpec {
        let idx = match self {
            Self::Pg1 => 0,
            Self::Pg1b => 1,
            Self::Pg2 => 2,
            Self::Pg3 => 3,
            Self::Pg4 => 4,
            Self::Pg5 => 5,
            Self::Pg6 => 6,
            Self::Pg7 => 7,
            Self::Pg8 => 8,
            Self::Pg9 => 9,
            Self::Pg10 => 10,
            Self::PgK => 11,
            Self::PgL => 12,
            Self::PgM => 13,
        };
        &PERF_GATE_REGISTRY[idx]
    }
}

impl fmt::Display for PerfGateId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Normative Plan §19.2 gate specification.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct PerfGateSpec {
    pub id: PerfGateId,
    pub name: &'static str,
    pub plan_section: &'static str,
    pub workload_kind: WorkloadKind,
    /// Verbatim target summary from Plan §19.2.
    pub target_summary: &'static str,
    /// Maximum allowed candidate/reference wall-clock (or RSS) ratio when the gate
    /// defines a multiplicative comparator ceiling (e.g., `<= 0.5x`, `<= 1.15x`, `<= 0.3333x`).
    pub max_ratio_candidate_over_ref: Option<f64>,
    /// Stretch / G6 ratio target where Plan §19.2 specifies a tighter release ratchet.
    pub stretch_ratio_candidate_over_ref: Option<f64>,
    /// Absolute median (`p50`) ceiling in milliseconds, if specified by Plan §19.2.
    pub max_p50_ms: Option<f64>,
    /// Absolute `p95` ceiling in milliseconds, if specified by Plan §19.2.
    pub max_p95_ms: Option<f64>,
    /// Absolute `p99` ceiling in milliseconds, if specified by Plan §19.2.
    pub max_p99_ms: Option<f64>,
    /// Absolute full-workload wall-clock ceiling in seconds (e.g. PG-1 300s 32-core / 1500s 1-core).
    pub max_wall_secs_32c: Option<f64>,
    pub max_wall_secs_1c: Option<f64>,
    /// Plan §19.2 regression-blocking percentage (5.0% interactive/kernel; 7.0% build/RSS).
    pub regression_block_pct: f64,
    /// Whether `OBSERVED` ratification strictly requires a live same-invocation Reference run.
    pub requires_live_reference: bool,
    /// Whether the gate also mandates bit-identical semantic/artifact verification.
    pub requires_bit_identity: bool,
    /// Default Reference tool binary name (`lean`, `leanchecker`, `lake`).
    pub default_reference_tool: &'static str,
    /// Default FrankenLean subcommand/binary description.
    pub default_candidate_tool: &'static str,
}

/// Complete registry of all 14 Plan §19.2 performance gates.
pub const PERF_GATE_REGISTRY: [PerfGateSpec; 14] = [
    PerfGateSpec {
        id: PerfGateId::Pg1,
        name: "The Judge",
        plan_section: "§19.2 PG-1",
        workload_kind: WorkloadKind::KernelRecheck,
        target_summary: "Kernel-recheck of the full mathlib olean set: <= 5 min on 32-core; <= 25 min single-thread",
        max_ratio_candidate_over_ref: Some(1.0),
        stretch_ratio_candidate_over_ref: None,
        max_p50_ms: None,
        max_p95_ms: None,
        max_p99_ms: None,
        max_wall_secs_32c: Some(300.0),
        max_wall_secs_1c: Some(1500.0),
        regression_block_pct: 5.0,
        requires_live_reference: true,
        requires_bit_identity: true,
        default_reference_tool: "leanchecker",
        default_candidate_tool: "fln check-olean",
    },
    PerfGateSpec {
        id: PerfGateId::Pg1b,
        name: "Consensus tax",
        plan_section: "§19.2 PG-1b",
        workload_kind: WorkloadKind::Elaboration,
        target_summary: "§8.3c policies: standard checker sampling <= 3% overhead; release full-closure <= 10%; receipt <= 1 ms/decl; transparency-log <= 5 ms/module",
        max_ratio_candidate_over_ref: Some(1.10),
        stretch_ratio_candidate_over_ref: Some(1.03),
        max_p50_ms: None,
        max_p95_ms: Some(5.0),
        max_p99_ms: None,
        max_wall_secs_32c: None,
        max_wall_secs_1c: None,
        regression_block_pct: 5.0,
        requires_live_reference: true,
        requires_bit_identity: true,
        default_reference_tool: "leanchecker",
        default_candidate_tool: "fln check-olean --policy standard|release",
    },
    PerfGateSpec {
        id: PerfGateId::Pg2,
        name: "Cold Corpus",
        plan_section: "§19.2 PG-2",
        workload_kind: WorkloadKind::CorpusBuild,
        target_summary: "Full mathlib elaboration wall-clock <= 0.5x Reference at G4, <= 0.35x at G6, same machine/threads",
        max_ratio_candidate_over_ref: Some(0.50),
        stretch_ratio_candidate_over_ref: Some(0.35),
        max_p50_ms: None,
        max_p95_ms: None,
        max_p99_ms: None,
        max_wall_secs_32c: None,
        max_wall_secs_1c: None,
        regression_block_pct: 7.0,
        requires_live_reference: true,
        requires_bit_identity: true,
        default_reference_tool: "lake",
        default_candidate_tool: "fln lake build",
    },
    PerfGateSpec {
        id: PerfGateId::Pg3,
        name: "The Cone",
        plan_section: "§19.2 PG-3",
        workload_kind: WorkloadKind::Elaboration,
        target_summary: "Leaf-edit incremental rebuild = true-cone only; mathlib representative leaf edits p50 <= 15 s, p95 <= 90 s from warm Ledger",
        max_ratio_candidate_over_ref: Some(1.0),
        stretch_ratio_candidate_over_ref: None,
        max_p50_ms: Some(15_000.0),
        max_p95_ms: Some(90_000.0),
        max_p99_ms: None,
        max_wall_secs_32c: None,
        max_wall_secs_1c: None,
        regression_block_pct: 7.0,
        requires_live_reference: true,
        requires_bit_identity: true,
        default_reference_tool: "lake",
        default_candidate_tool: "fln lake build",
    },
    PerfGateSpec {
        id: PerfGateId::Pg4,
        name: "Attach",
        plan_section: "§19.2 PG-4",
        workload_kind: WorkloadKind::ServerAttach,
        target_summary: "Daemon warm attach of a mathlib file <= 2 s p50; cold daemon first-attach <= 1.2x Reference worker import",
        max_ratio_candidate_over_ref: Some(1.20),
        stretch_ratio_candidate_over_ref: None,
        max_p50_ms: Some(2_000.0),
        max_p95_ms: None,
        max_p99_ms: None,
        max_wall_secs_32c: None,
        max_wall_secs_1c: None,
        regression_block_pct: 5.0,
        requires_live_reference: true,
        requires_bit_identity: false,
        default_reference_tool: "lean",
        default_candidate_tool: "fln serve-lsp",
    },
    PerfGateSpec {
        id: PerfGateId::Pg5,
        name: "Determinism",
        plan_section: "§19.2 PG-5",
        workload_kind: WorkloadKind::CorpusBuild,
        target_summary: "Bit-identical environments/diagnostics/artifacts across {1,8,32} threads per commit; {96}+ weekly; certified matrix under --reproducible",
        max_ratio_candidate_over_ref: None,
        stretch_ratio_candidate_over_ref: None,
        max_p50_ms: None,
        max_p95_ms: None,
        max_p99_ms: None,
        max_wall_secs_32c: None,
        max_wall_secs_1c: None,
        regression_block_pct: 7.0,
        requires_live_reference: true,
        requires_bit_identity: true,
        default_reference_tool: "lean",
        default_candidate_tool: "fln check-olean --jobs 1|8|32",
    },
    PerfGateSpec {
        id: PerfGateId::Pg6,
        name: "Memory",
        plan_section: "§19.2 PG-6",
        workload_kind: WorkloadKind::ServerAttach,
        target_summary: "Daemon steady RSS serving >= 8 open mathlib files <= 1.3x one Reference worker; zero leaks over 4 h soak; per-decl peak <= 1.0x Reference p95",
        max_ratio_candidate_over_ref: Some(1.30),
        stretch_ratio_candidate_over_ref: Some(1.00),
        max_p50_ms: None,
        max_p95_ms: None,
        max_p99_ms: None,
        max_wall_secs_32c: None,
        max_wall_secs_1c: None,
        regression_block_pct: 7.0,
        requires_live_reference: true,
        requires_bit_identity: false,
        default_reference_tool: "lean",
        default_candidate_tool: "fln serve-lsp",
    },
    PerfGateSpec {
        id: PerfGateId::Pg7,
        name: "Golem",
        plan_section: "§19.2 PG-7",
        workload_kind: WorkloadKind::InterpreterMicro,
        target_summary: "Interpreter >= 3x Reference interpreter (tactic micro-corpus); Iron-JIT >= 0.5x Reference-precompiled on the same corpus",
        max_ratio_candidate_over_ref: Some(1.0 / 3.0),
        stretch_ratio_candidate_over_ref: Some(2.0),
        max_p50_ms: None,
        max_p95_ms: None,
        max_p99_ms: None,
        max_wall_secs_32c: None,
        max_wall_secs_1c: None,
        regression_block_pct: 5.0,
        requires_live_reference: true,
        requires_bit_identity: true,
        default_reference_tool: "lean",
        default_candidate_tool: "fln",
    },
    PerfGateSpec {
        id: PerfGateId::Pg8,
        name: "Codec",
        plan_section: "§19.2 PG-8",
        workload_kind: WorkloadKind::ModuleImport,
        target_summary: "olean read >= Reference load throughput; write round-trip bit-stable (FL-INV-04) at 100% of the Corpus set",
        max_ratio_candidate_over_ref: Some(1.0),
        stretch_ratio_candidate_over_ref: None,
        max_p50_ms: None,
        max_p95_ms: None,
        max_p99_ms: None,
        max_wall_secs_32c: None,
        max_wall_secs_1c: None,
        regression_block_pct: 5.0,
        requires_live_reference: true,
        requires_bit_identity: true,
        default_reference_tool: "lean",
        default_candidate_tool: "fln olean",
    },
    PerfGateSpec {
        id: PerfGateId::Pg9,
        name: "Verdict",
        plan_section: "§19.2 PG-9",
        workload_kind: WorkloadKind::BvDecide,
        target_summary: "bv_decide corpus: 100% agreement; wall <= 2x Reference-with-CaDiCaL at G5, ratcheting",
        max_ratio_candidate_over_ref: Some(2.0),
        stretch_ratio_candidate_over_ref: Some(1.0),
        max_p50_ms: None,
        max_p95_ms: None,
        max_p99_ms: None,
        max_wall_secs_32c: None,
        max_wall_secs_1c: None,
        regression_block_pct: 5.0,
        requires_live_reference: true,
        requires_bit_identity: true,
        default_reference_tool: "lean",
        default_candidate_tool: "fln check-source",
    },
    PerfGateSpec {
        id: PerfGateId::Pg10,
        name: "Cache",
        plan_section: "§19.2 PG-10",
        workload_kind: WorkloadKind::CorpusBuild,
        target_summary: "Corpus CAS hydration over WAN profile >= 2x `lake exe cache get` wall on lossy-path fixture (atp), >= 1x on clean path",
        max_ratio_candidate_over_ref: Some(0.50),
        stretch_ratio_candidate_over_ref: Some(1.00),
        max_p50_ms: None,
        max_p95_ms: None,
        max_p99_ms: None,
        max_wall_secs_32c: None,
        max_wall_secs_1c: None,
        regression_block_pct: 7.0,
        requires_live_reference: true,
        requires_bit_identity: true,
        default_reference_tool: "lake",
        default_candidate_tool: "fln cache",
    },
    PerfGateSpec {
        id: PerfGateId::PgK,
        name: "Bignum",
        plan_section: "§19.2 PG-K",
        workload_kind: WorkloadKind::KernelRecheck,
        target_summary: "Kernel-reduction operation mix <= 1.15x GMP-backed Reference kernel on the arithmetic-heavy fixture set",
        max_ratio_candidate_over_ref: Some(1.15),
        stretch_ratio_candidate_over_ref: Some(1.00),
        max_p50_ms: None,
        max_p95_ms: None,
        max_p99_ms: None,
        max_wall_secs_32c: None,
        max_wall_secs_1c: None,
        regression_block_pct: 5.0,
        requires_live_reference: true,
        requires_bit_identity: true,
        default_reference_tool: "lean",
        default_candidate_tool: "fln check-source",
    },
    PerfGateSpec {
        id: PerfGateId::PgL,
        name: "Latency",
        plan_section: "§19.2 PG-L",
        workload_kind: WorkloadKind::FirstGoalLatency,
        target_summary: "Staged interactive ladder on warm corpus: edit-ack+stale-cancel <= 25 ms p95; exact syntax <= 60 ms p95; verified first-goal <= 100 ms p50 / 150 ms p95 / 400 ms p99",
        max_ratio_candidate_over_ref: Some(1.0),
        stretch_ratio_candidate_over_ref: None,
        max_p50_ms: Some(100.0),
        max_p95_ms: Some(150.0),
        max_p99_ms: Some(400.0),
        max_wall_secs_32c: None,
        max_wall_secs_1c: None,
        regression_block_pct: 5.0,
        requires_live_reference: true,
        requires_bit_identity: false,
        default_reference_tool: "lean",
        default_candidate_tool: "fln serve-lsp",
    },
    PerfGateSpec {
        id: PerfGateId::PgM,
        name: "Mirror",
        plan_section: "§19.2 PG-M",
        workload_kind: WorkloadKind::InterpreterMicro,
        target_summary: "Metaprogram-corpus rig (C2) wall <= 1.25x Reference running the same tactic code at G4, <= 0.9x at G6",
        max_ratio_candidate_over_ref: Some(1.25),
        stretch_ratio_candidate_over_ref: Some(0.90),
        max_p50_ms: None,
        max_p95_ms: None,
        max_p99_ms: None,
        max_wall_secs_32c: None,
        max_wall_secs_1c: None,
        regression_block_pct: 5.0,
        requires_live_reference: true,
        requires_bit_identity: true,
        default_reference_tool: "lean",
        default_candidate_tool: "fln",
    },
];

/// Parsed Reference epoch pin from `SUITE.lock`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SuiteLockEpoch {
    pub reference_repo: String,
    pub tag: String,
    pub commit: String,
    pub tree: String,
    pub corpus_tag: Option<String>,
    pub corpus_commit: Option<String>,
}

impl SuiteLockEpoch {
    /// Parse `reference ...` and optional `corpus ...` rows from `SUITE.lock` text.
    pub fn parse_suite_lock(text: &str) -> Result<Self, String> {
        let mut ref_repo: Option<String> = None;
        let mut ref_tag: Option<String> = None;
        let mut ref_commit: Option<String> = None;
        let mut ref_tree: Option<String> = None;
        let mut corpus_tag: Option<String> = None;
        let mut corpus_commit: Option<String> = None;

        for raw_line in text.lines() {
            let line = raw_line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let tokens: Vec<&str> = line.split_whitespace().collect();
            match tokens.first().copied() {
                Some("reference") => {
                    if tokens.len() < 2 {
                        return Err("malformed `reference` row in SUITE.lock".to_owned());
                    }
                    ref_repo = Some(tokens[1].to_owned());
                    for tok in &tokens[2..] {
                        if let Some(v) = tok.strip_prefix("tag=") {
                            ref_tag = Some(v.to_owned());
                        } else if let Some(v) = tok.strip_prefix("commit=") {
                            ref_commit = Some(v.to_owned());
                        } else if let Some(v) = tok.strip_prefix("tree=") {
                            ref_tree = Some(v.to_owned());
                        }
                    }
                }
                Some("corpus") => {
                    for tok in tokens.iter().skip(2) {
                        if let Some(v) = tok.strip_prefix("tag=") {
                            corpus_tag = Some(v.to_owned());
                        } else if let Some(v) = tok.strip_prefix("commit=") {
                            corpus_commit = Some(v.to_owned());
                        }
                    }
                }
                _ => {}
            }
        }

        Ok(Self {
            reference_repo: ref_repo
                .ok_or_else(|| "SUITE.lock missing `reference` row".to_owned())?,
            tag: ref_tag.ok_or_else(|| "SUITE.lock `reference` row missing `tag=`".to_owned())?,
            commit: ref_commit
                .ok_or_else(|| "SUITE.lock `reference` row missing `commit=`".to_owned())?,
            tree: ref_tree
                .ok_or_else(|| "SUITE.lock `reference` row missing `tree=`".to_owned())?,
            corpus_tag,
            corpus_commit,
        })
    }
}

/// Cache posture declared before timed trials begin.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CachePosture {
    Cold,
    Warm,
}

impl CachePosture {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Cold => "cold",
            Self::Warm => "warm",
        }
    }
}

/// Specification of one isolated child-process invocation with explicit FL-INV-07 bounds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProcessInvocation {
    pub binary: PathBuf,
    pub args: Vec<String>,
    pub env: Vec<(String, String)>,
    pub cwd: Option<PathBuf>,
    /// Hard wall-clock budget per attempt (milliseconds). Timed-out attempts are
    /// killed and recorded verbatim as `ResourceExhausted`, never silently dropped.
    pub timeout_ms: u64,
    /// Optional RSS ceiling (bytes) checked via `/proc/<pid>/status` `VmHWM`.
    pub max_rss_bytes: Option<u64>,
}

/// Pluggable rank-2 process-spawning workload contract implemented by every Track 1–5
/// performance gate harness (`PG-1..PG-M`).
pub trait GateWorkload {
    fn gate(&self) -> PerfGateId;
    fn workload_id(&self) -> String;
    fn corpus_paths(&self) -> Vec<PathBuf>;
    fn cache_posture(&self) -> CachePosture;
    fn candidate_invocation(&self) -> ProcessInvocation;
    /// `Some(...)` executes the pinned Reference incumbent in alternating A/B/A/B
    /// trials inside the same invocation (required for `OBSERVED` / `WIN`).
    /// `None` forces Rule 0.5 `MAINTENANCE`-only classification (never `OBSERVED`).
    fn reference_invocation(&self) -> Option<ProcessInvocation>;
    fn oracle_tool_name(&self) -> &'static str {
        self.gate().spec().default_reference_tool
    }
}

/// Standard CLI/harness process-spawning implementation of [`GateWorkload`].
#[derive(Debug, Clone)]
pub struct ProcessGateWorkload {
    pub gate: PerfGateId,
    pub workload_id: String,
    pub corpus_paths: Vec<PathBuf>,
    pub cache_posture: CachePosture,
    pub candidate: ProcessInvocation,
    pub reference: Option<ProcessInvocation>,
    pub oracle_tool_name: &'static str,
}

impl GateWorkload for ProcessGateWorkload {
    fn gate(&self) -> PerfGateId {
        self.gate
    }

    fn workload_id(&self) -> String {
        self.workload_id.clone()
    }

    fn corpus_paths(&self) -> Vec<PathBuf> {
        self.corpus_paths.clone()
    }

    fn cache_posture(&self) -> CachePosture {
        self.cache_posture
    }

    fn candidate_invocation(&self) -> ProcessInvocation {
        self.candidate.clone()
    }

    fn reference_invocation(&self) -> Option<ProcessInvocation> {
        self.reference.clone()
    }

    fn oracle_tool_name(&self) -> &'static str {
        self.oracle_tool_name
    }
}
