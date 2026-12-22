//! Rank-0 observer-only Palimpsest trace port (`TraceSink`, plan §15, bead
//! `fln-rc1218-bridge-program-gtxv.27`).
//!
//! **Observer discipline by construction:** [`TraceSink::emit`] takes `&self`
//! and owns no mutable handle to any environment, elaborator state, fresh-name
//! generator, or kernel authority. Enabling or disabling a sink can never alter
//! a logical root, `.olean` output, or diagnostic byte.
//!
//! **FL-INV-07 bounded telemetry:** [`BoundedRingTraceSink`] enforces hard
//! ceilings on both event count and total buffered bytes, evicting oldest
//! entries deterministically while counting every eviction in
//! `dropped_events()`.
//!
//! **IFC non-interference lattice (`Graveyard §5.11`):** Every record carries a
//! [`TaintLevel`] (`Public < Workspace < Secret`). Before any repro bundle or
//! external export is sealed, [`scrub_record_for_ifc`] strips all `Workspace`
//! and `Secret` content plus embedded credential/home-path patterns.

use std::collections::VecDeque;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

use crate::name::Name;

/// Static information-flow control (IFC) taint lattice for trace records.
///
/// Ordered strictly: `Public < Workspace < Secret`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum TaintLevel {
    /// Safe to include verbatim in exported repro bundles.
    #[default]
    Public,
    /// Contains local workspace paths or project-private identifiers; scrubbed
    /// on sanitized repro export.
    Workspace,
    /// Contains credentials, environment tokens, or secret-tainted capability
    /// material; strictly scrubbed before any export (zero leakage invariant).
    Secret,
}

impl TaintLevel {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Public => "public",
            Self::Workspace => "workspace",
            Self::Secret => "secret",
        }
    }

    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "public" => Some(Self::Public),
            "workspace" => Some(Self::Workspace),
            "secret" => Some(Self::Secret),
            _ => None,
        }
    }
}

/// Pipeline phase tag matching `fln_trace::TracePhase::tag`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TracePhaseTag {
    Lex = 0,
    Parse = 1,
    MacroExpand = 2,
    Elaborate = 3,
    Unify = 4,
    InstanceSearch = 5,
    Simp = 6,
    KernelCheck = 7,
    CrossCheck = 8,
    Compile = 9,
    Build = 10,
    Serve = 11,
}

impl TracePhaseTag {
    pub const fn as_u8(self) -> u8 {
        self as u8
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Lex => "lex",
            Self::Parse => "parse",
            Self::MacroExpand => "macro_expand",
            Self::Elaborate => "elaborate",
            Self::Unify => "unify",
            Self::InstanceSearch => "instance_search",
            Self::Simp => "simp",
            Self::KernelCheck => "kernel_check",
            Self::CrossCheck => "cross_check",
            Self::Compile => "compile",
            Self::Build => "build",
            Self::Serve => "serve",
        }
    }

    pub const fn from_u8(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::Lex),
            1 => Some(Self::Parse),
            2 => Some(Self::MacroExpand),
            3 => Some(Self::Elaborate),
            4 => Some(Self::Unify),
            5 => Some(Self::InstanceSearch),
            6 => Some(Self::Simp),
            7 => Some(Self::KernelCheck),
            8 => Some(Self::CrossCheck),
            9 => Some(Self::Compile),
            10 => Some(Self::Build),
            11 => Some(Self::Serve),
            _ => None,
        }
    }
}

/// Structured event category emitted by live pipeline producers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TraceEventKind {
    ParseCommand,
    MacroExpand,
    ElabConstraint,
    UnifyStep,
    InstanceSearch,
    TacticStep,
    SimpFiring,
    KernelVerdict,
    BuildFacet,
    CapabilityBoundary,
}

impl TraceEventKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ParseCommand => "parse_command",
            Self::MacroExpand => "macro_expand",
            Self::ElabConstraint => "elab_constraint",
            Self::UnifyStep => "unify_step",
            Self::InstanceSearch => "instance_search",
            Self::TacticStep => "tactic_step",
            Self::SimpFiring => "simp_firing",
            Self::KernelVerdict => "kernel_verdict",
            Self::BuildFacet => "build_facet",
            Self::CapabilityBoundary => "capability_boundary",
        }
    }

    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "parse_command" => Some(Self::ParseCommand),
            "macro_expand" => Some(Self::MacroExpand),
            "elab_constraint" => Some(Self::ElabConstraint),
            "unify_step" => Some(Self::UnifyStep),
            "instance_search" => Some(Self::InstanceSearch),
            "tactic_step" => Some(Self::TacticStep),
            "simp_firing" => Some(Self::SimpFiring),
            "kernel_verdict" => Some(Self::KernelVerdict),
            "build_facet" => Some(Self::BuildFacet),
            "capability_boundary" => Some(Self::CapabilityBoundary),
            _ => None,
        }
    }
}

/// Welding-Law completeness classification carried by each trace event.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TraceCompleteness {
    Complete,
    Conservative,
    Observed,
    Opaque,
    Inferred,
}

impl TraceCompleteness {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Complete => "Complete",
            Self::Conservative => "Conservative",
            Self::Observed => "Observed",
            Self::Opaque => "Opaque",
            Self::Inferred => "Inferred",
        }
    }

    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "Complete" => Some(Self::Complete),
            "Conservative" => Some(Self::Conservative),
            "Observed" => Some(Self::Observed),
            "Opaque" => Some(Self::Opaque),
            "Inferred" => Some(Self::Inferred),
            _ => None,
        }
    }
}

/// Immutable structured provenance record emitted into a [`TraceSink`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceRecord {
    /// Monotonic per-sink sequence number assigned on admission (0 before emit).
    pub seq: u64,
    pub phase: TracePhaseTag,
    pub kind: TraceEventKind,
    pub completeness: TraceCompleteness,
    /// Enclosing module name when known.
    pub module_name: Option<String>,
    /// Enclosing declaration name when known.
    pub decl: Option<Name>,
    /// Referenced target (lemma, tactic, class, instance, axiom, or facet).
    pub target: Option<Name>,
    /// Human/machine-readable detail string (subject to IFC taint scrubbing).
    pub detail: String,
    /// IFC taint classification governing sanitized export.
    pub taint: TaintLevel,
    /// Heartbeats charged to this step.
    pub heartbeats: u64,
    /// Wall-clock elapsed microseconds for this step (0 if not timed).
    pub elapsed_us: u64,
    /// 1-based source line when tied to a source position.
    pub line: Option<u32>,
    /// 0-based source UTF-8 column when tied to a source position.
    pub col: Option<u32>,
    /// Optional accept/select verdict for kernel verdicts or instance picks.
    pub accepted: Option<bool>,
}

impl TraceRecord {
    pub fn new(
        phase: TracePhaseTag,
        kind: TraceEventKind,
        completeness: TraceCompleteness,
        detail: impl Into<String>,
    ) -> Self {
        Self {
            seq: 0,
            phase,
            kind,
            completeness,
            module_name: None,
            decl: None,
            target: None,
            detail: detail.into(),
            taint: TaintLevel::Public,
            heartbeats: 0,
            elapsed_us: 0,
            line: None,
            col: None,
            accepted: None,
        }
    }

    pub fn with_module(mut self, module: impl Into<String>) -> Self {
        self.module_name = Some(module.into());
        self
    }

    pub fn with_decl(mut self, decl: Name) -> Self {
        self.decl = Some(decl);
        self
    }

    pub fn with_target(mut self, target: Name) -> Self {
        self.target = Some(target);
        self
    }

    pub const fn with_taint(mut self, taint: TaintLevel) -> Self {
        self.taint = taint;
        self
    }

    pub const fn with_cost(mut self, heartbeats: u64, elapsed_us: u64) -> Self {
        self.heartbeats = heartbeats;
        self.elapsed_us = elapsed_us;
        self
    }

    pub const fn with_pos(mut self, line: u32, col: u32) -> Self {
        self.line = Some(line);
        self.col = Some(col);
        self
    }

    pub const fn with_accepted(mut self, accepted: bool) -> Self {
        self.accepted = Some(accepted);
        self
    }

    /// Deterministic upper-bound memory footprint used for FL-INV-07 ring ceilings.
    pub fn approx_bytes(&self) -> usize {
        96 + self.detail.len()
            + self.module_name.as_ref().map_or(0, String::len)
            + self
                .decl
                .as_ref()
                .map_or(0, |n| n.to_display_string().len())
            + self
                .target
                .as_ref()
                .map_or(0, |n| n.to_display_string().len())
    }
}

/// Pure-observer trace sink trait injected into Rank 1..19 crates without
/// introducing any dependency on `fln-trace`.
pub trait TraceSink: Send + Sync {
    /// Record one provenance event without mutating any semantic compiler state.
    fn emit(&self, record: TraceRecord);

    /// Total events evicted due to FL-INV-07 ring-buffer ceilings.
    fn dropped_events(&self) -> u64 {
        0
    }
}

/// Cloneable, `Debug`-friendly shared handle to a [`TraceSink`].
#[derive(Clone)]
pub struct TraceSinkHandle(pub Arc<dyn TraceSink>);

impl TraceSinkHandle {
    pub fn new(sink: Arc<dyn TraceSink>) -> Self {
        Self(sink)
    }

    #[inline]
    pub fn emit(&self, record: TraceRecord) {
        self.0.emit(record);
    }

    #[inline]
    pub fn dropped_events(&self) -> u64 {
        self.0.dropped_events()
    }
}

impl std::fmt::Debug for TraceSinkHandle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TraceSinkHandle")
            .field("dropped_events", &self.0.dropped_events())
            .finish()
    }
}

/// Zero-overhead no-op trace sink (`--trace=off`).
#[derive(Debug, Default, Clone, Copy)]
pub struct NoopTraceSink;

impl TraceSink for NoopTraceSink {
    #[inline]
    fn emit(&self, _record: TraceRecord) {}
}

struct RingInner {
    events: VecDeque<(TraceRecord, usize)>,
    used_bytes: usize,
}

/// FL-INV-07 bounded ring-buffer [`TraceSink`] enforcing both an event-count
/// ceiling and a byte ceiling via deterministic drop-oldest eviction.
pub struct BoundedRingTraceSink {
    max_events: usize,
    max_bytes: usize,
    next_seq: AtomicU64,
    dropped: AtomicU64,
    inner: Mutex<RingInner>,
}

impl std::fmt::Debug for BoundedRingTraceSink {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("BoundedRingTraceSink")
            .field("max_events", &self.max_events)
            .field("max_bytes", &self.max_bytes)
            .field("emitted", &self.next_seq.load(Ordering::Relaxed))
            .field("dropped", &self.dropped.load(Ordering::Relaxed))
            .finish()
    }
}

impl BoundedRingTraceSink {
    /// Default always-on telemetry budget: 8,192 events or 4 MiB.
    pub const DEFAULT_MAX_EVENTS: usize = 8_192;
    pub const DEFAULT_MAX_BYTES: usize = 4 * 1024 * 1024;

    pub fn new(max_events: usize, max_bytes: usize) -> Self {
        Self {
            max_events,
            max_bytes,
            next_seq: AtomicU64::new(1),
            dropped: AtomicU64::new(0),
            inner: Mutex::new(RingInner {
                events: VecDeque::new(),
                used_bytes: 0,
            }),
        }
    }

    pub fn with_defaults() -> Self {
        Self::new(Self::DEFAULT_MAX_EVENTS, Self::DEFAULT_MAX_BYTES)
    }

    pub fn snapshot(&self) -> Vec<TraceRecord> {
        let Ok(guard) = self.inner.lock() else {
            return Vec::new();
        };
        guard.events.iter().map(|(r, _)| r.clone()).collect()
    }

    /// Return a strictly IFC-scrubbed snapshot guaranteed to contain zero
    /// `Secret` or `Workspace` raw payloads.
    pub fn scrubbed_snapshot(&self) -> Vec<TraceRecord> {
        self.snapshot()
            .into_iter()
            .map(|r| scrub_record_for_ifc(&r))
            .collect()
    }

    pub fn byte_usage(&self) -> usize {
        self.inner.lock().map_or(0, |g| g.used_bytes)
    }

    pub fn len(&self) -> usize {
        self.inner.lock().map_or(0, |g| g.events.len())
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn clear(&self) {
        if let Ok(mut g) = self.inner.lock() {
            g.events.clear();
            g.used_bytes = 0;
        }
    }
}

impl TraceSink for BoundedRingTraceSink {
    fn emit(&self, mut record: TraceRecord) {
        if self.max_events == 0 || self.max_bytes == 0 {
            self.dropped.fetch_add(1, Ordering::Relaxed);
            return;
        }
        record.seq = self.next_seq.fetch_add(1, Ordering::Relaxed);
        let bytes = record.approx_bytes();
        if bytes > self.max_bytes {
            // Truncate detail to fit hard ceiling or drop if even envelope exceeds cap.
            let overhead = bytes.saturating_sub(record.detail.len());
            if overhead >= self.max_bytes {
                self.dropped.fetch_add(1, Ordering::Relaxed);
                return;
            }
            let keep = self.max_bytes - overhead;
            let mut end = keep.min(record.detail.len());
            while end > 0 && !record.detail.is_char_boundary(end) {
                end -= 1;
            }
            record.detail.truncate(end);
        }
        let final_bytes = record.approx_bytes();
        let Ok(mut guard) = self.inner.lock() else {
            self.dropped.fetch_add(1, Ordering::Relaxed);
            return;
        };
        while guard.events.len() >= self.max_events
            || guard.used_bytes.saturating_add(final_bytes) > self.max_bytes
        {
            let Some((_, old_bytes)) = guard.events.pop_front() else {
                break;
            };
            guard.used_bytes = guard.used_bytes.saturating_sub(old_bytes);
            self.dropped.fetch_add(1, Ordering::Relaxed);
        }
        guard.used_bytes = guard.used_bytes.saturating_add(final_bytes);
        guard.events.push_back((record, final_bytes));
    }

    fn dropped_events(&self) -> u64 {
        self.dropped.load(Ordering::Relaxed)
    }
}

/// Scrubs any secret or host-workspace leakage from arbitrary string content.
///
/// Static IFC enforcement: any substring containing credential prefixes
/// (`Bearer `, `ghp_`, `sk-`, `FLN_SECRET`, `SECRET=`, `TOKEN=`, `PASSWORD=`,
/// `API_KEY=`) or absolute user home directories (`/home/`, `/Users/`, `C:\Users\`)
/// is deterministically replaced with a fixed redaction sentinel.
pub fn scrub_text_for_ifc(raw: &str, taint: TaintLevel) -> String {
    match taint {
        TaintLevel::Secret => return "[REDACTED:SECRET]".to_owned(),
        TaintLevel::Workspace => return "[REDACTED:WORKSPACE]".to_owned(),
        TaintLevel::Public => {}
    }
    let sensitive_markers = [
        "FLN_SECRET",
        "SECRET=",
        "TOKEN=",
        "PASSWORD=",
        "API_KEY=",
        "Bearer ",
        "ghp_",
        "gho_",
        "sk-",
        "/home/",
        "/Users/",
        "C:\\Users\\",
    ];
    let lower = raw.to_ascii_lowercase();
    for marker in sensitive_markers {
        if raw.contains(marker) || lower.contains(&marker.to_ascii_lowercase()) {
            return "[REDACTED:SECRET]".to_owned();
        }
    }
    raw.to_owned()
}

/// Apply static IFC non-interference redaction to a [`TraceRecord`].
///
/// Guarantees that NO `Secret` or `Workspace` tainted field survives into
/// exported repro bundles or telemetry artifacts.
pub fn scrub_record_for_ifc(record: &TraceRecord) -> TraceRecord {
    let mut out = record.clone();
    out.detail = scrub_text_for_ifc(&record.detail, record.taint);
    if record.taint >= TaintLevel::Secret {
        out.module_name = out.module_name.map(|_| "[REDACTED:SECRET]".to_owned());
        out.decl = None;
        out.target = None;
    } else if record.taint == TaintLevel::Workspace {
        out.module_name = out.module_name.map(|_| "[REDACTED:WORKSPACE]".to_owned());
    } else if let Some(mod_name) = &out.module_name {
        out.module_name = Some(scrub_text_for_ifc(mod_name, TaintLevel::Public));
    }
    out.taint = TaintLevel::Public;
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_ring_enforces_event_and_byte_ceilings() {
        let sink = BoundedRingTraceSink::new(3, 512);
        for i in 0..10 {
            sink.emit(TraceRecord::new(
                TracePhaseTag::Elaborate,
                TraceEventKind::TacticStep,
                TraceCompleteness::Observed,
                format!("step-{i}"),
            ));
        }
        assert_eq!(sink.len(), 3);
        assert_eq!(sink.dropped_events(), 7);
        assert!(sink.byte_usage() <= 512);
        let snap = sink.snapshot();
        assert_eq!(snap[0].detail, "step-7");
        assert_eq!(snap[2].detail, "step-9");
    }

    #[test]
    fn ifc_non_interference_redacts_secret_and_workspace_records() {
        let sink = BoundedRingTraceSink::with_defaults();
        sink.emit(
            TraceRecord::new(
                TracePhaseTag::Serve,
                TraceEventKind::CapabilityBoundary,
                TraceCompleteness::Observed,
                "env FLN_SECRET_TOKEN=s3cr3t_xyz987 path=/home/alice/.ssh/id_ed25519",
            )
            .with_taint(TaintLevel::Secret)
            .with_module("SecretProj"),
        );
        sink.emit(
            TraceRecord::new(
                TracePhaseTag::Parse,
                TraceEventKind::ParseCommand,
                TraceCompleteness::Observed,
                "public leak attempt TOKEN=abc12345",
            )
            .with_taint(TaintLevel::Public),
        );
        sink.emit(
            TraceRecord::new(
                TracePhaseTag::KernelCheck,
                TraceEventKind::KernelVerdict,
                TraceCompleteness::Complete,
                "checked Demo.thm",
            )
            .with_decl(Name::str(Name::anonymous(), "Demo"))
            .with_accepted(true),
        );

        let scrubbed = sink.scrubbed_snapshot();
        assert_eq!(scrubbed.len(), 3);
        for rec in &scrubbed {
            assert!(!rec.detail.contains("s3cr3t_xyz987"));
            assert!(!rec.detail.contains("alice"));
            assert!(!rec.detail.contains("abc12345"));
            assert_eq!(rec.taint, TaintLevel::Public);
        }
        assert_eq!(scrubbed[0].detail, "[REDACTED:SECRET]");
        assert_eq!(scrubbed[1].detail, "[REDACTED:SECRET]");
        assert_eq!(scrubbed[2].detail, "checked Demo.thm");
    }

    #[test]
    fn noop_sink_drops_nothing_and_is_zero_cost() {
        let sink = NoopTraceSink;
        sink.emit(TraceRecord::new(
            TracePhaseTag::KernelCheck,
            TraceEventKind::KernelVerdict,
            TraceCompleteness::Complete,
            "ok",
        ));
        assert_eq!(sink.dropped_events(), 0);
    }
}
