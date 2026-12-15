//! §15.1, §15.3c, §15.4 — Always-on bounded ring-buffer event journal,
//! privacy redaction, and canonical SHA-256 `ReplayBundle` codec.
//!
//! Observer discipline: recording into [`TraceRingBuffer`] holds no mutable
//! handle to any elaboration, environment, or kernel authority.

use std::collections::{BTreeSet, VecDeque};
use std::fmt;

use fln_core::name::{LeafView, Name};
use fln_core::pos::Position;

use crate::{
    CompletenessClass, EdgeFamily, ProofGraphEdge, ProofGraphNode, ProofGraphNodeKind,
    ReplayBundle, TraceId,
};

/// Magic header for canonical Palimpsest trace streams (`FLNTRCE1`).
pub const TRACE_WIRE_MAGIC: &[u8; 8] = b"FLNTRCE1";
/// Magic header for self-contained SHA-256 sealed replay bundles (`FLNRPLY1`).
pub const REPLAY_BUNDLE_MAGIC: &[u8; 8] = b"FLNRPLY1";
/// Current canonical Palimpsest wire version.
pub const TRACE_CODEC_VERSION: u32 = 1;

/// Resource limits governing trace decoding and graph traversal (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TraceLimits {
    /// Entire input, including the header and seal of a replay bundle.
    pub max_bytes: usize,
    pub max_events: usize,
    pub max_nodes: usize,
    /// Edges decoded, stored or inspected by one query, counting parallel edges separately.
    pub max_edges: usize,
    /// Bundle decoding charges one step per header declaration and per event.
    /// Graph traversal charges each node visit and each edge inspection.
    pub max_steps: u64,
}

impl Default for TraceLimits {
    fn default() -> Self {
        Self {
            max_bytes: 32 * 1024 * 1024,
            max_events: 524_288,
            max_nodes: 262_144,
            max_edges: 1_048_576,
            max_steps: 4_000_000,
        }
    }
}

/// Typed non-answer reason for Palimpsest operations (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TraceInconclusive {
    Cancelled,
    ByteLimit,
    EventLimit,
    NodeLimit,
    EdgeLimit,
    StepLimit,
}

impl fmt::Display for TraceInconclusive {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Cancelled => write!(f, "cancelled"),
            Self::ByteLimit => write!(f, "byte limit exceeded"),
            Self::EventLimit => write!(f, "event limit exceeded"),
            Self::NodeLimit => write!(f, "node limit exceeded"),
            Self::EdgeLimit => write!(f, "edge limit exceeded"),
            Self::StepLimit => write!(f, "step limit exceeded"),
        }
    }
}

/// Typed Palimpsest errors separating malformed/corrupted payloads from
/// resource/cancellation stops (FL-INV-07).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TraceError {
    UnsupportedVersion(u32),
    Encoding(&'static str),
    HashMismatch {
        expected: [u8; 32],
        actual: [u8; 32],
    },
    UnknownNode(TraceId),
    UnknownDeclaration(Name),
    Inconclusive(TraceInconclusive),
}

impl From<TraceInconclusive> for TraceError {
    fn from(value: TraceInconclusive) -> Self {
        Self::Inconclusive(value)
    }
}

impl fmt::Display for TraceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedVersion(v) => write!(f, "unsupported trace codec version {v}"),
            Self::Encoding(msg) => write!(f, "malformed trace encoding: {msg}"),
            Self::HashMismatch { .. } => write!(f, "replay bundle SHA-256 checksum mismatch"),
            Self::UnknownNode(id) => write!(f, "unknown proof-graph node {id}"),
            Self::UnknownDeclaration(name) => write!(
                f,
                "unknown proof-graph declaration {}",
                fln_core::name::identifier::to_identifier_string(name, usize::MAX)
                    .unwrap_or_else(|_| name.to_display_string())
            ),
            Self::Inconclusive(reason) => write!(f, "trace operation inconclusive: {reason}"),
        }
    }
}

/// Compiler/prover phase that emitted a provenance edge (§15.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TracePhase {
    Lex,
    Parse,
    MacroExpand,
    Elaborate,
    Unify,
    InstanceSearch,
    Simp,
    KernelCheck,
    CrossCheck,
    Compile,
    Build,
    Serve,
}

impl TracePhase {
    pub const fn tag(self) -> u8 {
        match self {
            Self::Lex => 0,
            Self::Parse => 1,
            Self::MacroExpand => 2,
            Self::Elaborate => 3,
            Self::Unify => 4,
            Self::InstanceSearch => 5,
            Self::Simp => 6,
            Self::KernelCheck => 7,
            Self::CrossCheck => 8,
            Self::Compile => 9,
            Self::Build => 10,
            Self::Serve => 11,
        }
    }

    pub const fn from_tag(tag: u8) -> Option<Self> {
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

/// Optional source span attached to a provenance edge.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EdgeSpan {
    pub file: String,
    pub start: Position,
    pub end: Position,
}

/// Full per-edge provenance metadata mandated by Plan §15.1 (span, phase,
/// policy/epoch, receipt id).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EdgeMetadata {
    pub span: Option<EdgeSpan>,
    pub phase: TracePhase,
    pub policy_id: u64,
    pub epoch: u64,
    pub receipt_id: Option<[u8; 32]>,
}

impl Default for EdgeMetadata {
    fn default() -> Self {
        Self {
            span: None,
            phase: TracePhase::Elaborate,
            policy_id: 0,
            epoch: 0,
            receipt_id: None,
        }
    }
}

/// One structured journal event recorded by Palimpsest (§15.1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JournalEventPayload {
    Node(ProofGraphNode),
    Edge {
        edge: ProofGraphEdge,
        meta: EdgeMetadata,
    },
}

/// Sequence-numbered journal entry with optional capability secret-taint mark (§15.3c).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JournalEvent {
    pub seq: u64,
    pub payload: JournalEventPayload,
    /// Set by the capability layer when the event carries secret-tainted data
    /// that must be dropped by sanitized exports (§15.3c).
    pub secret_tainted: bool,
}

/// Always-on bounded ring-buffer event journal (§15.1).
#[derive(Debug, Clone)]
pub struct TraceRingBuffer {
    capacity: usize,
    events: VecDeque<JournalEvent>,
    next_seq: u64,
    total_recorded: u64,
    dropped_count: u64,
}

impl TraceRingBuffer {
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            capacity,
            events: VecDeque::with_capacity(capacity.min(1024)),
            next_seq: 0,
            total_recorded: 0,
            dropped_count: 0,
        }
    }

    pub fn capacity(&self) -> usize {
        self.capacity
    }

    pub fn len(&self) -> usize {
        self.events.len()
    }

    pub fn is_empty(&self) -> bool {
        self.events.is_empty()
    }

    pub fn total_recorded(&self) -> u64 {
        self.total_recorded
    }

    pub fn dropped_count(&self) -> u64 {
        self.dropped_count
    }

    /// Record a node event into the bounded ring buffer (returns assigned `seq`).
    pub fn record_node(&mut self, node: ProofGraphNode, secret_tainted: bool) -> u64 {
        self.push_payload(JournalEventPayload::Node(node), secret_tainted)
    }

    /// Record a directed edge with full §15.1 metadata into the ring buffer.
    pub fn record_edge(
        &mut self,
        edge: ProofGraphEdge,
        meta: EdgeMetadata,
        secret_tainted: bool,
    ) -> u64 {
        self.push_payload(JournalEventPayload::Edge { edge, meta }, secret_tainted)
    }

    fn push_payload(&mut self, payload: JournalEventPayload, secret_tainted: bool) -> u64 {
        let seq = self.next_seq;
        self.next_seq = self.next_seq.saturating_add(1);
        self.total_recorded = self.total_recorded.saturating_add(1);
        if self.capacity == 0 {
            self.dropped_count = self.dropped_count.saturating_add(1);
            return seq;
        }
        if self.events.len() == self.capacity {
            let _ = self.events.pop_front();
            self.dropped_count = self.dropped_count.saturating_add(1);
        }
        self.events.push_back(JournalEvent {
            seq,
            payload,
            secret_tainted,
        });
        seq
    }

    /// Deterministically snapshot retained journal events in sequence order.
    pub fn snapshot(&self) -> Vec<JournalEvent> {
        self.events.iter().cloned().collect()
    }
}

// ---------------------------------------------------------------------------
// §15.3c — Privacy law: field-level redaction & secret-taint dropping
// ---------------------------------------------------------------------------

/// Policy governing sanitized local/bug-report exports (§15.3c).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RedactionPolicy {
    /// Replace declaration/macro/instance/tactic names with deterministic pseudonyms.
    pub pseudonymize_names: bool,
    /// Replace file paths with deterministic pseudonyms.
    pub strip_file_paths: bool,
    /// Zero wall-clock timestamps for deterministic bug-report sharing.
    pub strip_timestamps: bool,
    /// Drop any event marked `secret_tainted` (and edges referencing dropped nodes).
    pub drop_secret_tainted: bool,
    /// Optional allowlist of edge families permitted in the exported trace.
    pub allowed_edge_families: Option<BTreeSet<EdgeFamily>>,
}

impl Default for RedactionPolicy {
    fn default() -> Self {
        Self {
            pseudonymize_names: true,
            strip_file_paths: true,
            strip_timestamps: true,
            drop_secret_tainted: true,
            allowed_edge_families: None,
        }
    }
}

/// Apply [`RedactionPolicy`] deterministically to a journal slice (§15.3c).
pub fn redact_events(events: &[JournalEvent], policy: &RedactionPolicy) -> Vec<JournalEvent> {
    // Pass 1: collect every secret-tainted node ID across the full slice so
    // edges referencing tainted nodes are dropped regardless of event ordering.
    let mut dropped_nodes: BTreeSet<TraceId> = BTreeSet::new();
    if policy.drop_secret_tainted {
        for ev in events {
            if ev.secret_tainted
                && let JournalEventPayload::Node(ref node) = ev.payload
            {
                dropped_nodes.insert(node.id);
            }
        }
    }

    // Pass 2: redact surviving nodes and edges cleanly.
    let mut out = Vec::with_capacity(events.len());
    for ev in events {
        if policy.drop_secret_tainted && ev.secret_tainted {
            continue;
        }
        match &ev.payload {
            JournalEventPayload::Node(node) => {
                if dropped_nodes.contains(&node.id) {
                    continue;
                }
                let mut cloned = node.clone();
                if policy.strip_timestamps {
                    cloned.timestamp_ns = 0;
                }
                cloned.kind = redact_node_kind(&cloned.kind, policy);
                out.push(JournalEvent {
                    seq: ev.seq,
                    payload: JournalEventPayload::Node(cloned),
                    secret_tainted: ev.secret_tainted,
                });
            }
            JournalEventPayload::Edge { edge, meta } => {
                if dropped_nodes.contains(&edge.from) || dropped_nodes.contains(&edge.to) {
                    continue;
                }
                if let Some(ref allowed) = policy.allowed_edge_families
                    && !allowed.contains(&edge.family)
                {
                    continue;
                }
                let mut cloned_meta = meta.clone();
                if policy.strip_file_paths
                    && let Some(ref mut span) = cloned_meta.span
                {
                    span.file = pseudonym_str("file", &span.file);
                }
                out.push(JournalEvent {
                    seq: ev.seq,
                    payload: JournalEventPayload::Edge {
                        edge: edge.clone(),
                        meta: cloned_meta,
                    },
                    secret_tainted: ev.secret_tainted,
                });
            }
        }
    }

    out
}

fn redact_node_kind(kind: &ProofGraphNodeKind, policy: &RedactionPolicy) -> ProofGraphNodeKind {
    match kind {
        ProofGraphNodeKind::SourceRange { file, start, end } => ProofGraphNodeKind::SourceRange {
            file: if policy.strip_file_paths {
                pseudonym_str("file", file)
            } else {
                file.clone()
            },
            start: *start,
            end: *end,
        },
        ProofGraphNodeKind::Command { name } => ProofGraphNodeKind::Command {
            name: maybe_pseudo_name("cmd", name, policy.pseudonymize_names),
        },
        ProofGraphNodeKind::MacroExpansion { macro_name } => ProofGraphNodeKind::MacroExpansion {
            macro_name: maybe_pseudo_name("macro", macro_name, policy.pseudonymize_names),
        },
        ProofGraphNodeKind::Declaration { name } => ProofGraphNodeKind::Declaration {
            name: maybe_pseudo_name("decl", name, policy.pseudonymize_names),
        },
        ProofGraphNodeKind::InstanceSelection {
            class,
            instance,
            selected,
        } => ProofGraphNodeKind::InstanceSelection {
            class: maybe_pseudo_name("class", class, policy.pseudonymize_names),
            instance: maybe_pseudo_name("inst", instance, policy.pseudonymize_names),
            selected: *selected,
        },
        ProofGraphNodeKind::SearchStep { query } => ProofGraphNodeKind::SearchStep {
            query: if policy.pseudonymize_names {
                pseudonym_str("query", query)
            } else {
                query.clone()
            },
        },
        ProofGraphNodeKind::TacticStep { tactic } => ProofGraphNodeKind::TacticStep {
            tactic: maybe_pseudo_name("tactic", tactic, policy.pseudonymize_names),
        },
        ProofGraphNodeKind::KernelVerdict {
            declaration,
            accepted,
        } => ProofGraphNodeKind::KernelVerdict {
            declaration: maybe_pseudo_name("decl", declaration, policy.pseudonymize_names),
            accepted: *accepted,
        },
        ProofGraphNodeKind::SimpFiring { rule } => ProofGraphNodeKind::SimpFiring {
            rule: maybe_pseudo_name("simp", rule, policy.pseudonymize_names),
        },
        ProofGraphNodeKind::BuildFacet { target } => ProofGraphNodeKind::BuildFacet {
            target: maybe_pseudo_name("facet", target, policy.pseudonymize_names),
        },
        ProofGraphNodeKind::CapabilitySession { session_id } => {
            ProofGraphNodeKind::CapabilitySession {
                session_id: *session_id,
            }
        }
    }
}

fn maybe_pseudo_name(prefix: &str, name: &Name, pseudonymize: bool) -> Name {
    if !pseudonymize {
        return name.clone();
    }
    let mut encoded = Vec::new();
    write_name(&mut encoded, name);
    Name::from_components([pseudonym_bytes(prefix, &encoded).as_str()])
}

fn pseudonym_str(prefix: &str, raw: &str) -> String {
    pseudonym_bytes(prefix, raw.as_bytes())
}

fn pseudonym_bytes(prefix: &str, raw: &[u8]) -> String {
    let mut input = Vec::with_capacity(prefix.len() + 1 + raw.len());
    input.extend_from_slice(prefix.as_bytes());
    input.push(b':');
    input.extend_from_slice(raw);
    let digest = sha256(&input);
    let mut hex = String::with_capacity(prefix.len() + 1 + 16);
    hex.push_str(prefix);
    hex.push('_');
    for &b in &digest[..8] {
        hex.push(nibble_hex(b >> 4));
        hex.push(nibble_hex(b & 0x0f));
    }
    hex
}

fn nibble_hex(v: u8) -> char {
    match v {
        0..=9 => (b'0' + v) as char,
        10..=15 => (b'a' + (v - 10)) as char,
        _ => '0',
    }
}

// ---------------------------------------------------------------------------
// §15.4 — Canonical `FLNTRCE1` ReplayBundle codec + self-contained SHA-256
// ---------------------------------------------------------------------------

/// Compute the canonical SHA-256 seal covering BOTH `declarations` and
/// `trace_bytes` so neither header metadata nor trace payload can be tampered
/// with silently.
fn replay_bundle_digest(declarations: &[Name], trace_bytes: &[u8]) -> [u8; 32] {
    let mut buf = Vec::with_capacity(16 + trace_bytes.len());
    buf.extend_from_slice(REPLAY_BUNDLE_MAGIC);
    buf.extend_from_slice(&TRACE_CODEC_VERSION.to_le_bytes());
    buf.extend_from_slice(&(declarations.len() as u64).to_le_bytes());
    for decl in declarations {
        write_name(&mut buf, decl);
    }
    buf.extend_from_slice(&(trace_bytes.len() as u64).to_le_bytes());
    buf.extend_from_slice(trace_bytes);
    sha256(&buf)
}

/// Pack a deterministic, optionally redacted [`ReplayBundle`] sealed with a
/// canonical SHA-256 content hash covering both `declarations` and `trace_bytes`.
pub fn pack_replay_bundle(
    declarations: &[Name],
    events: &[JournalEvent],
    redaction: Option<&RedactionPolicy>,
) -> ReplayBundle {
    let (exported_decls, exported_events) = match redaction {
        Some(policy) => {
            let mut tainted_decls: BTreeSet<Name> = BTreeSet::new();
            if policy.drop_secret_tainted {
                let mut tainted_ids: BTreeSet<TraceId> = BTreeSet::new();
                for ev in events {
                    if ev.secret_tainted
                        && let JournalEventPayload::Node(ref node) = ev.payload
                    {
                        tainted_ids.insert(node.id);
                    }
                }
                for ev in events {
                    if let JournalEventPayload::Node(ref node) = ev.payload
                        && (ev.secret_tainted || tainted_ids.contains(&node.id))
                    {
                        match &node.kind {
                            ProofGraphNodeKind::Declaration { name } => {
                                tainted_decls.insert(name.clone());
                            }
                            ProofGraphNodeKind::KernelVerdict { declaration, .. } => {
                                tainted_decls.insert(declaration.clone());
                            }
                            _ => {}
                        }
                    }
                }
            }
            (
                declarations
                    .iter()
                    .filter(|d| !tainted_decls.contains(*d))
                    .map(|d| maybe_pseudo_name("decl", d, policy.pseudonymize_names))
                    .collect::<Vec<_>>(),
                redact_events(events, policy),
            )
        }
        None => (declarations.to_vec(), events.to_vec()),
    };

    let trace_bytes = encode_events(&exported_events);
    let hash = replay_bundle_digest(&exported_decls, &trace_bytes);
    ReplayBundle {
        hash,
        declarations: exported_decls,
        trace_bytes,
    }
}

/// Verify SHA-256 integrity (over both `declarations` and `trace_bytes`) and
/// decode canonical `FLNTRCE1` events from a [`ReplayBundle`] under explicit
/// [`TraceLimits`] (FL-INV-07).
pub fn unpack_replay_bundle(
    bundle: &ReplayBundle,
    limits: TraceLimits,
) -> Result<Vec<JournalEvent>, TraceError> {
    let payload_limits = bundle_payload_limits(limits, bundle.declarations.len())?;
    // Match the file decoder without serializing a potentially over-budget
    // header. The fixed fields are magic, version, seal and two u64 lengths.
    let mut remaining = limits
        .max_bytes
        .checked_sub(REPLAY_BUNDLE_MAGIC.len() + 4 + bundle.hash.len() + 8 + 8)
        .and_then(|n| n.checked_sub(bundle.trace_bytes.len()))
        .ok_or(TraceInconclusive::ByteLimit)?;
    for name in &bundle.declarations {
        remaining = remaining
            .checked_sub(4)
            .ok_or(TraceInconclusive::ByteLimit)?;
        let mut cursor = name.clone();
        loop {
            // Component tag, then a numeric value or a UTF-8 byte count.
            let extra = match cursor.leaf_view() {
                LeafView::Anonymous => break,
                LeafView::Num(_) => 0,
                LeafView::Str(text) => text.len(),
            };
            remaining = remaining
                .checked_sub(9)
                .and_then(|n| n.checked_sub(extra))
                .ok_or(TraceInconclusive::ByteLimit)?;
            cursor = cursor.parent();
        }
    }
    verify_and_decode(bundle, payload_limits)
}

fn bundle_payload_limits(
    mut limits: TraceLimits,
    declarations: usize,
) -> Result<TraceLimits, TraceError> {
    if declarations > limits.max_nodes {
        return Err(TraceInconclusive::NodeLimit.into());
    }
    limits.max_steps = limits
        .max_steps
        .checked_sub(declarations as u64)
        .ok_or(TraceInconclusive::StepLimit)?;
    Ok(limits)
}

fn verify_and_decode(
    bundle: &ReplayBundle,
    limits: TraceLimits,
) -> Result<Vec<JournalEvent>, TraceError> {
    let actual = replay_bundle_digest(&bundle.declarations, &bundle.trace_bytes);
    if actual != bundle.hash {
        return Err(TraceError::HashMismatch {
            expected: bundle.hash,
            actual,
        });
    }
    decode_events(&bundle.trace_bytes, limits)
}

/// Serialize a sealed [`ReplayBundle`] into a self-contained `FLNRPLY1` file
/// carrying its SHA-256 digest, declaration list, and canonical `FLNTRCE1` trace.
pub fn encode_replay_bundle(bundle: &ReplayBundle) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(REPLAY_BUNDLE_MAGIC);
    out.extend_from_slice(&TRACE_CODEC_VERSION.to_le_bytes());
    out.extend_from_slice(&bundle.hash);
    out.extend_from_slice(&(bundle.declarations.len() as u64).to_le_bytes());
    for decl in &bundle.declarations {
        write_name(&mut out, decl);
    }
    out.extend_from_slice(&(bundle.trace_bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(&bundle.trace_bytes);
    out
}

/// Decode and SHA-256 verify a self-contained `FLNRPLY1` file under `limits`,
/// returning both the [`ReplayBundle`] header and its decoded [`JournalEvent`]s.
pub fn decode_replay_bundle(
    bytes: &[u8],
    limits: TraceLimits,
) -> Result<(ReplayBundle, Vec<JournalEvent>), TraceError> {
    if bytes.len() > limits.max_bytes {
        return Err(TraceInconclusive::ByteLimit.into());
    }
    let mut r = ByteReader::new(bytes);
    let magic = r.take(8)?;
    if magic != REPLAY_BUNDLE_MAGIC {
        return Err(TraceError::Encoding("bad replay bundle magic"));
    }
    let version = r.u32()?;
    if version != TRACE_CODEC_VERSION {
        return Err(TraceError::UnsupportedVersion(version));
    }
    let hash_slice = r.take(32)?;
    let mut hash = [0u8; 32];
    hash.copy_from_slice(hash_slice);
    let decl_count = usize::try_from(r.u64()?).map_err(|_| TraceInconclusive::NodeLimit)?;
    let payload_limits = bundle_payload_limits(limits, decl_count)?;
    let mut declarations = Vec::with_capacity(decl_count.min(1024));
    for _ in 0..decl_count {
        declarations.push(read_name(&mut r)?);
    }
    let trace_len = usize::try_from(r.u64()?).map_err(|_| TraceInconclusive::ByteLimit)?;
    if trace_len > limits.max_bytes {
        return Err(TraceInconclusive::ByteLimit.into());
    }
    let trace_bytes = r.take(trace_len)?.to_vec();
    if !r.is_eof() {
        return Err(TraceError::Encoding("trailing bytes in replay bundle"));
    }
    let bundle = ReplayBundle {
        hash,
        declarations,
        trace_bytes,
    };
    let events = verify_and_decode(&bundle, payload_limits)?;
    Ok((bundle, events))
}

pub fn encode_events(events: &[JournalEvent]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(TRACE_WIRE_MAGIC);
    out.extend_from_slice(&TRACE_CODEC_VERSION.to_le_bytes());
    out.extend_from_slice(&(events.len() as u64).to_le_bytes());
    for ev in events {
        out.extend_from_slice(&ev.seq.to_le_bytes());
        out.push(u8::from(ev.secret_tainted));
        match &ev.payload {
            JournalEventPayload::Node(node) => {
                out.push(0);
                out.extend_from_slice(&node.id.0.to_le_bytes());
                out.push(completeness_tag(node.completeness));
                out.extend_from_slice(&node.timestamp_ns.to_le_bytes());
                write_node_kind(&mut out, &node.kind);
            }
            JournalEventPayload::Edge { edge, meta } => {
                out.push(1);
                out.extend_from_slice(&edge.from.0.to_le_bytes());
                out.extend_from_slice(&edge.to.0.to_le_bytes());
                out.push(edge_family_tag(edge.family));
                out.push(completeness_tag(edge.completeness));
                match &meta.span {
                    Some(span) => {
                        out.push(1);
                        write_str(&mut out, &span.file);
                        write_pos(&mut out, span.start);
                        write_pos(&mut out, span.end);
                    }
                    None => out.push(0),
                }
                out.push(meta.phase.tag());
                out.extend_from_slice(&meta.policy_id.to_le_bytes());
                out.extend_from_slice(&meta.epoch.to_le_bytes());
                match meta.receipt_id {
                    Some(id) => {
                        out.push(1);
                        out.extend_from_slice(&id);
                    }
                    None => out.push(0),
                }
            }
        }
    }
    out
}

pub fn decode_events(bytes: &[u8], limits: TraceLimits) -> Result<Vec<JournalEvent>, TraceError> {
    if bytes.len() > limits.max_bytes {
        return Err(TraceInconclusive::ByteLimit.into());
    }
    let mut r = ByteReader::new(bytes);
    let magic = r.take(8)?;
    if magic != TRACE_WIRE_MAGIC {
        return Err(TraceError::Encoding("bad trace magic"));
    }
    let version = r.u32()?;
    if version != TRACE_CODEC_VERSION {
        return Err(TraceError::UnsupportedVersion(version));
    }
    let count = usize::try_from(r.u64()?).map_err(|_| TraceInconclusive::EventLimit)?;
    if count > limits.max_events {
        return Err(TraceInconclusive::EventLimit.into());
    }
    let mut events = Vec::with_capacity(count.min(1024));
    let mut steps = 0u64;
    let mut decoded_nodes = 0usize;
    let mut decoded_edges = 0usize;
    for _ in 0..count {
        steps = steps.saturating_add(1);
        if steps > limits.max_steps {
            return Err(TraceInconclusive::StepLimit.into());
        }
        let seq = r.u64()?;
        let secret_tainted = r.bool()?;
        let payload = match r.u8()? {
            0 => {
                decoded_nodes = decoded_nodes.saturating_add(1);
                if decoded_nodes > limits.max_nodes {
                    return Err(TraceInconclusive::NodeLimit.into());
                }
                let id = TraceId(r.u64()?);
                let completeness = completeness_from_tag(r.u8()?)
                    .ok_or(TraceError::Encoding("invalid completeness tag"))?;
                let timestamp_ns = r.u64()?;
                let kind = read_node_kind(&mut r)?;
                JournalEventPayload::Node(ProofGraphNode {
                    id,
                    kind,
                    completeness,
                    timestamp_ns,
                })
            }
            1 => {
                decoded_edges = decoded_edges.saturating_add(1);
                if decoded_edges > limits.max_edges {
                    return Err(TraceInconclusive::EdgeLimit.into());
                }
                let from = TraceId(r.u64()?);
                let to = TraceId(r.u64()?);
                let family = edge_family_from_tag(r.u8()?)
                    .ok_or(TraceError::Encoding("invalid edge family tag"))?;
                let completeness = completeness_from_tag(r.u8()?)
                    .ok_or(TraceError::Encoding("invalid edge completeness tag"))?;
                let span = if r.bool()? {
                    let file = r.str()?.to_owned();
                    let start = read_pos(&mut r)?;
                    let end = read_pos(&mut r)?;
                    Some(EdgeSpan { file, start, end })
                } else {
                    None
                };
                let phase = TracePhase::from_tag(r.u8()?)
                    .ok_or(TraceError::Encoding("invalid trace phase tag"))?;
                let policy_id = r.u64()?;
                let epoch = r.u64()?;
                let receipt_id = if r.bool()? {
                    let raw = r.take(32)?;
                    let mut arr = [0u8; 32];
                    arr.copy_from_slice(raw);
                    Some(arr)
                } else {
                    None
                };
                JournalEventPayload::Edge {
                    edge: ProofGraphEdge {
                        from,
                        to,
                        family,
                        completeness,
                    },
                    meta: EdgeMetadata {
                        span,
                        phase,
                        policy_id,
                        epoch,
                        receipt_id,
                    },
                }
            }
            _ => return Err(TraceError::Encoding("invalid event payload tag")),
        };
        events.push(JournalEvent {
            seq,
            payload,
            secret_tainted,
        });
    }
    if !r.is_eof() {
        return Err(TraceError::Encoding("trailing bytes in trace stream"));
    }
    Ok(events)
}

fn write_str(out: &mut Vec<u8>, s: &str) {
    out.extend_from_slice(&(s.len() as u64).to_le_bytes());
    out.extend_from_slice(s.as_bytes());
}

fn write_name(out: &mut Vec<u8>, name: &Name) {
    let mut parts: Vec<NameComponent> = Vec::new();
    let mut cur = name.clone();
    while !cur.is_anonymous() {
        match cur.leaf_view() {
            LeafView::Anonymous => break,
            LeafView::Str(s) => parts.push(NameComponent::Str(s.to_owned())),
            LeafView::Num(n) => parts.push(NameComponent::Num {
                val: n,
                overflowed: cur.component_overflowed(),
            }),
        }
        cur = cur.parent();
    }
    parts.reverse();
    out.extend_from_slice(&(parts.len() as u32).to_le_bytes());
    for part in parts {
        match part {
            NameComponent::Str(s) => {
                out.push(0);
                write_str(out, &s);
            }
            NameComponent::Num { val, overflowed } => {
                out.push(if overflowed { 2 } else { 1 });
                out.extend_from_slice(&val.to_le_bytes());
            }
        }
    }
}

enum NameComponent {
    Str(String),
    Num { val: u64, overflowed: bool },
}

fn read_name(r: &mut ByteReader<'_>) -> Result<Name, TraceError> {
    let count = r.u32()? as usize;
    if count > 4096 {
        return Err(TraceError::Encoding("excessive Name component depth"));
    }
    let mut name = Name::anonymous();
    for _ in 0..count {
        match r.u8()? {
            0 => {
                let s = r.str()?;
                name = Name::str(name, s);
            }
            1 => {
                let n = r.u64()?;
                name = Name::num(name, n);
            }
            2 => {
                let n = r.u64()?;
                name = Name::num_overflowing(name, n);
            }
            _ => return Err(TraceError::Encoding("invalid Name component tag")),
        }
    }
    Ok(name)
}

fn write_pos(out: &mut Vec<u8>, pos: Position) {
    out.extend_from_slice(&(pos.line as u64).to_le_bytes());
    out.extend_from_slice(&(pos.column as u64).to_le_bytes());
}

fn read_pos(r: &mut ByteReader<'_>) -> Result<Position, TraceError> {
    let line = usize::try_from(r.u64()?).map_err(|_| TraceError::Encoding("line overflow"))?;
    let column = usize::try_from(r.u64()?).map_err(|_| TraceError::Encoding("column overflow"))?;
    Ok(Position { line, column })
}

fn write_node_kind(out: &mut Vec<u8>, kind: &ProofGraphNodeKind) {
    match kind {
        ProofGraphNodeKind::SourceRange { file, start, end } => {
            out.push(0);
            write_str(out, file);
            write_pos(out, *start);
            write_pos(out, *end);
        }
        ProofGraphNodeKind::Command { name } => {
            out.push(1);
            write_name(out, name);
        }
        ProofGraphNodeKind::MacroExpansion { macro_name } => {
            out.push(2);
            write_name(out, macro_name);
        }
        ProofGraphNodeKind::Declaration { name } => {
            out.push(3);
            write_name(out, name);
        }
        ProofGraphNodeKind::InstanceSelection {
            class,
            instance,
            selected,
        } => {
            out.push(4);
            write_name(out, class);
            write_name(out, instance);
            out.push(u8::from(*selected));
        }
        ProofGraphNodeKind::SearchStep { query } => {
            out.push(5);
            write_str(out, query);
        }
        ProofGraphNodeKind::TacticStep { tactic } => {
            out.push(6);
            write_name(out, tactic);
        }
        ProofGraphNodeKind::KernelVerdict {
            declaration,
            accepted,
        } => {
            out.push(7);
            write_name(out, declaration);
            out.push(u8::from(*accepted));
        }
        ProofGraphNodeKind::SimpFiring { rule } => {
            out.push(8);
            write_name(out, rule);
        }
        ProofGraphNodeKind::BuildFacet { target } => {
            out.push(9);
            write_name(out, target);
        }
        ProofGraphNodeKind::CapabilitySession { session_id } => {
            out.push(10);
            out.extend_from_slice(&session_id.to_le_bytes());
        }
    }
}

fn read_node_kind(r: &mut ByteReader<'_>) -> Result<ProofGraphNodeKind, TraceError> {
    match r.u8()? {
        0 => Ok(ProofGraphNodeKind::SourceRange {
            file: r.str()?.to_owned(),
            start: read_pos(r)?,
            end: read_pos(r)?,
        }),
        1 => Ok(ProofGraphNodeKind::Command {
            name: read_name(r)?,
        }),
        2 => Ok(ProofGraphNodeKind::MacroExpansion {
            macro_name: read_name(r)?,
        }),
        3 => Ok(ProofGraphNodeKind::Declaration {
            name: read_name(r)?,
        }),
        4 => Ok(ProofGraphNodeKind::InstanceSelection {
            class: read_name(r)?,
            instance: read_name(r)?,
            selected: r.bool()?,
        }),
        5 => Ok(ProofGraphNodeKind::SearchStep {
            query: r.str()?.to_owned(),
        }),
        6 => Ok(ProofGraphNodeKind::TacticStep {
            tactic: read_name(r)?,
        }),
        7 => Ok(ProofGraphNodeKind::KernelVerdict {
            declaration: read_name(r)?,
            accepted: r.bool()?,
        }),
        8 => Ok(ProofGraphNodeKind::SimpFiring {
            rule: read_name(r)?,
        }),
        9 => Ok(ProofGraphNodeKind::BuildFacet {
            target: read_name(r)?,
        }),
        10 => Ok(ProofGraphNodeKind::CapabilitySession {
            session_id: r.u64()?,
        }),
        _ => Err(TraceError::Encoding("invalid ProofGraphNodeKind tag")),
    }
}

pub(crate) const fn completeness_tag(c: CompletenessClass) -> u8 {
    match c {
        CompletenessClass::Complete => 0,
        CompletenessClass::Conservative => 1,
        CompletenessClass::Observed => 2,
        CompletenessClass::Opaque => 3,
        CompletenessClass::Inferred => 4,
    }
}

pub(crate) const fn completeness_from_tag(tag: u8) -> Option<CompletenessClass> {
    match tag {
        0 => Some(CompletenessClass::Complete),
        1 => Some(CompletenessClass::Conservative),
        2 => Some(CompletenessClass::Observed),
        3 => Some(CompletenessClass::Opaque),
        4 => Some(CompletenessClass::Inferred),
        _ => None,
    }
}

pub(crate) const fn edge_family_tag(f: EdgeFamily) -> u8 {
    match f {
        EdgeFamily::Imports => 0,
        EdgeFamily::ReadsType => 1,
        EdgeFamily::ReadsValue => 2,
        EdgeFamily::Unfolds => 3,
        EdgeFamily::SelectsInstance => 4,
        EdgeFamily::RejectsInstance => 5,
        EdgeFamily::UsesSimpRule => 6,
        EdgeFamily::UsesCoercion => 7,
        EdgeFamily::ExpandsFrom => 8,
        EdgeFamily::GeneratedBy => 9,
        EdgeFamily::ReadsGrammar => 10,
        EdgeFamily::WritesGrammar => 11,
        EdgeFamily::Proves => 12,
        EdgeFamily::CheckedBy => 13,
        EdgeFamily::CrossCheckedBy => 14,
        EdgeFamily::CompilesTo => 15,
        EdgeFamily::ExportsSymbol => 16,
        EdgeFamily::InitializesBefore => 17,
        EdgeFamily::ReadsFile => 18,
        EdgeFamily::SpawnsTool => 19,
        EdgeFamily::LoadsLibrary => 20,
        EdgeFamily::Invalidates => 21,
        EdgeFamily::Reuses => 22,
        EdgeFamily::SuggestedBy => 23,
        EdgeFamily::AcceptedFromSuggestion => 24,
        EdgeFamily::MigratesTo => 25,
        EdgeFamily::Repairs => 26,
    }
}

pub(crate) const fn edge_family_from_tag(tag: u8) -> Option<EdgeFamily> {
    match tag {
        0 => Some(EdgeFamily::Imports),
        1 => Some(EdgeFamily::ReadsType),
        2 => Some(EdgeFamily::ReadsValue),
        3 => Some(EdgeFamily::Unfolds),
        4 => Some(EdgeFamily::SelectsInstance),
        5 => Some(EdgeFamily::RejectsInstance),
        6 => Some(EdgeFamily::UsesSimpRule),
        7 => Some(EdgeFamily::UsesCoercion),
        8 => Some(EdgeFamily::ExpandsFrom),
        9 => Some(EdgeFamily::GeneratedBy),
        10 => Some(EdgeFamily::ReadsGrammar),
        11 => Some(EdgeFamily::WritesGrammar),
        12 => Some(EdgeFamily::Proves),
        13 => Some(EdgeFamily::CheckedBy),
        14 => Some(EdgeFamily::CrossCheckedBy),
        15 => Some(EdgeFamily::CompilesTo),
        16 => Some(EdgeFamily::ExportsSymbol),
        17 => Some(EdgeFamily::InitializesBefore),
        18 => Some(EdgeFamily::ReadsFile),
        19 => Some(EdgeFamily::SpawnsTool),
        20 => Some(EdgeFamily::LoadsLibrary),
        21 => Some(EdgeFamily::Invalidates),
        22 => Some(EdgeFamily::Reuses),
        23 => Some(EdgeFamily::SuggestedBy),
        24 => Some(EdgeFamily::AcceptedFromSuggestion),
        25 => Some(EdgeFamily::MigratesTo),
        26 => Some(EdgeFamily::Repairs),
        _ => None,
    }
}

struct ByteReader<'a> {
    bytes: &'a [u8],
    offset: usize,
}

impl<'a> ByteReader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, offset: 0 }
    }

    fn is_eof(&self) -> bool {
        self.offset == self.bytes.len()
    }

    fn take(&mut self, len: usize) -> Result<&'a [u8], TraceError> {
        let end = self
            .offset
            .checked_add(len)
            .filter(|&e| e <= self.bytes.len())
            .ok_or(TraceError::Encoding("truncated trace stream"))?;
        let slice = &self.bytes[self.offset..end];
        self.offset = end;
        Ok(slice)
    }

    fn u8(&mut self) -> Result<u8, TraceError> {
        Ok(self.take(1)?[0])
    }

    fn bool(&mut self) -> Result<bool, TraceError> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(TraceError::Encoding("non-canonical bool")),
        }
    }

    fn u32(&mut self) -> Result<u32, TraceError> {
        let raw = self.take(4)?;
        Ok(u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]))
    }

    fn u64(&mut self) -> Result<u64, TraceError> {
        let raw = self.take(8)?;
        Ok(u64::from_le_bytes([
            raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7],
        ]))
    }

    fn str(&mut self) -> Result<&'a str, TraceError> {
        let len = usize::try_from(self.u64()?)
            .map_err(|_| TraceError::Encoding("string length overflow"))?;
        let raw = self.take(len)?;
        std::str::from_utf8(raw).map_err(|_| TraceError::Encoding("invalid UTF-8 string"))
    }
}

/// Self-contained FIPS 180-4 SHA-256 (zero external crate dependencies).
pub(crate) fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a_2f98,
        0x7137_4491,
        0xb5c0_fbcf,
        0xe9b5_dba5,
        0x3956_c25b,
        0x59f1_11f1,
        0x923f_82a4,
        0xab1c_5ed5,
        0xd807_aa98,
        0x1283_5b01,
        0x2431_85be,
        0x550c_7dc3,
        0x72be_5d74,
        0x80de_b1fe,
        0x9bdc_06a7,
        0xc19b_f174,
        0xe49b_69c1,
        0xefbe_4786,
        0x0fc1_9dc6,
        0x240c_a1cc,
        0x2de9_2c6f,
        0x4a74_84aa,
        0x5cb0_a9dc,
        0x76f9_88da,
        0x983e_5152,
        0xa831_c66d,
        0xb003_27c8,
        0xbf59_7fc7,
        0xc6e0_0bf3,
        0xd5a7_9147,
        0x06ca_6351,
        0x1429_2967,
        0x27b7_0a85,
        0x2e1b_2138,
        0x4d2c_6dfc,
        0x5338_0d13,
        0x650a_7354,
        0x766a_0abb,
        0x81c2_c92e,
        0x9272_2c85,
        0xa2bf_e8a1,
        0xa81a_664b,
        0xc24b_8b70,
        0xc76c_51a3,
        0xd192_e819,
        0xd699_0624,
        0xf40e_3585,
        0x106a_a070,
        0x19a4_c116,
        0x1e37_6c08,
        0x2748_774c,
        0x34b0_bcb5,
        0x391c_0cb3,
        0x4ed8_aa4a,
        0x5b9c_ca4f,
        0x682e_6ff3,
        0x748f_82ee,
        0x78a5_636f,
        0x84c8_7814,
        0x8cc7_0208,
        0x90be_fffa,
        0xa450_6ceb,
        0xbef9_a3f7,
        0xc671_78f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity((data.len() + 9 + 63) & !63);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for block in padded.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[i * 4],
                block[i * 4 + 1],
                block[i * 4 + 2],
                block[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

/// Deterministic content digest helper for journal-replay comparison tests.
pub fn journal_digest(events: &[JournalEvent]) -> [u8; 32] {
    sha256(&encode_events(events))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(bytes: &[u8; 32]) -> String {
        let mut s = String::with_capacity(64);
        for &b in bytes {
            s.push(nibble_hex(b >> 4));
            s.push(nibble_hex(b & 0x0f));
        }
        s
    }

    #[test]
    fn sha256_matches_nist_fips_180_4_vectors() {
        assert_eq!(
            hex(&sha256(b"")),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            hex(&sha256(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            hex(&sha256(
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
            )),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
    }
}
