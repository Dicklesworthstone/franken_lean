//! §13.1 — Content-addressed Ledger declaration records, generalized demand
//! nodes, five-plane retention coordinates, rewrite-index CAS keys, and
//! canonical wire framing.
//!
//! Every digest flows through `fln-hash`'s registered domains (`Domain::DeclContent`,
//! `Domain::CacheKey`, `Domain::OptionsSet`, `Domain::ArtifactProduct`). Operational
//! metadata (wall-clock timestamps, host paths, thread schedules) has no parameter
//! through which to enter semantic record hashes (§7.1, §13.1, FL-INV-01).

use std::collections::BTreeSet;
use std::fmt;

use fln_core::mode::Mode;
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_hash::canon::{CanonError, CanonHasher, CanonReader, CanonWriter, Canonical, DecodeBudget};
use fln_hash::domain::{Digest, Domain, hash};
use fln_hash::root::LogicalRoot;

use crate::{BodyClass, DemandKind, DemandNode, DeterminismClass, Epoch, LedgerRecord};

/// Magic header for canonical Ledger wire frames (`FLNLDGR1`).
pub const LEDGER_WIRE_MAGIC: &[u8; 8] = b"FLNLDGR1";
/// Current canonical Ledger wire version.
pub const LEDGER_CODEC_VERSION: u32 = 1;

/// Resource limits governing canonical Ledger decoding, graph traversal, and
/// store operations (FL-INV-07: exhaustion yields typed `Inconclusive`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LedgerLimits {
    pub max_bytes: usize,
    pub max_nodes: usize,
    pub max_edges: usize,
    pub max_steps: u64,
}

impl Default for LedgerLimits {
    fn default() -> Self {
        Self {
            max_bytes: 32 * 1024 * 1024,
            max_nodes: 262_144,
            max_edges: 1_048_576,
            max_steps: 4_000_000,
        }
    }
}

/// Typed non-answer reason for Ledger operations (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LedgerInconclusive {
    Cancelled,
    ByteLimit,
    NodeLimit,
    EdgeLimit,
    StepLimit,
    /// A read-only view found the committed manifest changed under every read attempt.
    Contended,
}

impl fmt::Display for LedgerInconclusive {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Cancelled => write!(f, "cancelled"),
            Self::ByteLimit => write!(f, "byte limit exceeded"),
            Self::NodeLimit => write!(f, "node limit exceeded"),
            Self::EdgeLimit => write!(f, "edge limit exceeded"),
            Self::StepLimit => write!(f, "step limit exceeded"),
            Self::Contended => write!(
                f,
                "the ledger manifest changed during every read attempt; concurrent writers kept it moving"
            ),
        }
    }
}

/// Typed Ledger errors separating malformed/corrupted/stale states from
/// resource/cancellation stops (FL-INV-05, FL-INV-07).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LedgerError {
    UnsupportedVersion(u32),
    Encoding(&'static str),
    Canon(CanonError),
    HashMismatch { expected: Digest, actual: Digest },
    StaleGeneration { expected: u64, actual: u64 },
    MissingDependency(Digest),
    DuplicateRecord(Digest),
    ValidationRejected(String),
    Io(String),
    Inconclusive(LedgerInconclusive),
}

impl From<CanonError> for LedgerError {
    fn from(value: CanonError) -> Self {
        Self::Canon(value)
    }
}

impl From<LedgerInconclusive> for LedgerError {
    fn from(value: LedgerInconclusive) -> Self {
        Self::Inconclusive(value)
    }
}

impl fmt::Display for LedgerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedVersion(v) => write!(f, "unsupported ledger codec version {v}"),
            Self::Encoding(msg) => write!(f, "malformed ledger encoding: {msg}"),
            Self::Canon(err) => write!(f, "{err}"),
            Self::HashMismatch { expected, actual } => {
                write!(
                    f,
                    "content hash mismatch: expected {expected}, got {actual}"
                )
            }
            Self::StaleGeneration { expected, actual } => write!(
                f,
                "stale publication generation: expected {expected}, current is {actual}"
            ),
            Self::MissingDependency(d) => write!(f, "missing dependency record {d}"),
            Self::DuplicateRecord(d) => write!(f, "duplicate record digest {d}"),
            Self::ValidationRejected(reason) => write!(f, "candidate validation failed: {reason}"),
            Self::Io(msg) => write!(f, "ledger I/O failure: {msg}"),
            Self::Inconclusive(reason) => write!(f, "ledger inconclusive: {reason}"),
        }
    }
}

/// The five interlocking Ledger planes with separate retention (§13.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LedgerPlane {
    /// Trust plane: kernel/checker receipts and consensus proofs.
    Trust,
    /// Language plane: elaborated declarations and logical roots.
    Language,
    /// Source plane: source text digests and syntax spans.
    Source,
    /// Build plane: compiled facets, FLBC/object code, rewrite indexes.
    Build,
    /// Service plane: LSP hover/completion caches, search shards, diagnostics.
    Service,
}

impl LedgerPlane {
    pub const fn tag(self) -> u8 {
        match self {
            Self::Trust => 0,
            Self::Language => 1,
            Self::Source => 2,
            Self::Build => 3,
            Self::Service => 4,
        }
    }

    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::Trust),
            1 => Some(Self::Language),
            2 => Some(Self::Source),
            3 => Some(Self::Build),
            4 => Some(Self::Service),
            _ => None,
        }
    }

    /// Lower numeric priority is evicted first under pressure (Service -> Build -> Source -> Language -> Trust).
    pub const fn eviction_rank(self) -> u8 {
        match self {
            Self::Service => 0,
            Self::Build => 1,
            Self::Source => 2,
            Self::Language => 3,
            Self::Trust => 4,
        }
    }
}

impl fmt::Display for LedgerPlane {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Trust => write!(f, "trust"),
            Self::Language => write!(f, "language"),
            Self::Source => write!(f, "source"),
            Self::Build => write!(f, "build"),
            Self::Service => write!(f, "service"),
        }
    }
}

/// Retention tiers T0–T4 governing Ledger CAS eviction (§13.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RetentionTier {
    /// T0: trusted roots — durable, NEVER sole-copy evicted.
    T0TrustedRoot,
    /// T1: expensive reusable products (e.g. checked library facets, indexes).
    T1ExpensiveReusable,
    /// T2: interactive session products.
    T2Interactive,
    /// T3: speculative elaboration or racing artifacts.
    T3Speculative,
    /// T4: observational/sampled traces and telemetry.
    T4Observational,
}

impl RetentionTier {
    pub const fn tag(self) -> u8 {
        match self {
            Self::T0TrustedRoot => 0,
            Self::T1ExpensiveReusable => 1,
            Self::T2Interactive => 2,
            Self::T3Speculative => 3,
            Self::T4Observational => 4,
        }
    }

    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::T0TrustedRoot),
            1 => Some(Self::T1ExpensiveReusable),
            2 => Some(Self::T2Interactive),
            3 => Some(Self::T3Speculative),
            4 => Some(Self::T4Observational),
            _ => None,
        }
    }

    /// Higher numeric tier is evicted first; T0 is strictly protected.
    pub const fn is_evictable(self) -> bool {
        !matches!(self, Self::T0TrustedRoot)
    }
}

impl fmt::Display for RetentionTier {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::T0TrustedRoot => write!(f, "T0:trusted-root"),
            Self::T1ExpensiveReusable => write!(f, "T1:expensive-reusable"),
            Self::T2Interactive => write!(f, "T2:interactive"),
            Self::T3Speculative => write!(f, "T3:speculative"),
            Self::T4Observational => write!(f, "T4:observational"),
        }
    }
}

/// Semantic kind of a declaration-to-declaration dependency edge (§13.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DependencyEdgeKind {
    /// Reads only the dependency's elaborated statement (type).
    ReadsType,
    /// Reads the dependency's body value (e.g. codegen, executable closure).
    ReadsValue,
    /// Unfolds the dependency's reducible body during definitional equality.
    Unfolds,
    /// Structural import dependency.
    Imports,
    /// Depends on an instance resolution involving the dependency.
    UsesInstance,
    /// Depends on a `simp` rewrite rule from the dependency.
    UsesSimpRule,
    /// Depends on syntax/notation grammar from the dependency.
    ReadsGrammar,
    /// Conservative opaque dependency (propagates all changes safely).
    OpaqueBarrier,
}

impl DependencyEdgeKind {
    pub const fn tag(self) -> u8 {
        match self {
            Self::ReadsType => 0,
            Self::ReadsValue => 1,
            Self::Unfolds => 2,
            Self::Imports => 3,
            Self::UsesInstance => 4,
            Self::UsesSimpRule => 5,
            Self::ReadsGrammar => 6,
            Self::OpaqueBarrier => 7,
        }
    }

    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::ReadsType),
            1 => Some(Self::ReadsValue),
            2 => Some(Self::Unfolds),
            3 => Some(Self::Imports),
            4 => Some(Self::UsesInstance),
            5 => Some(Self::UsesSimpRule),
            6 => Some(Self::ReadsGrammar),
            7 => Some(Self::OpaqueBarrier),
            _ => None,
        }
    }
}

/// A first-class typed dependency edge from a dependent declaration to one
/// upstream declaration record (§13.1, §13.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DeclDepEdge {
    pub dependency: Digest,
    pub kind: DependencyEdgeKind,
}

/// Complete semantic input bundle for constructing a content-addressed
/// [`LedgerRecord`] (§13.1). Operational metadata (timestamps, host paths,
/// thread IDs) is structurally absent.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeclRecordInput {
    pub name: Name,
    /// Content digest of the elaborated statement (type).
    pub statement_hash: Digest,
    /// Optional content digest of the elaborated value/proof body (separated
    /// from `statement_hash` to enable early cutoff and proof-irrelevance).
    pub value_hash: Option<Digest>,
    pub body_class: BodyClass,
    /// Typed edges to direct upstream dependencies (canonicalized on hash).
    pub dep_edges: Vec<DeclDepEdge>,
    /// Canonical digest of elaboration-relevant options (`Domain::OptionsSet`).
    pub options_hash: Digest,
    /// Option names explicitly read during elaboration (for targeted `ChangeClass::Options`).
    pub read_options: Vec<Name>,
    pub epoch: Epoch,
    pub mode: Mode,
}

impl DeclRecordInput {
    /// Compute the deterministic `Domain::OptionsSet` digest for a `KVMap`.
    pub fn options_digest(options: &KVMap) -> Digest {
        hash(Domain::OptionsSet, &options.to_canonical_bytes())
    }

    /// Compute the canonical content digest `decl_hash` under [`Domain::DeclContent`]
    /// and construct the corresponding [`LedgerRecord`].
    ///
    /// Dependency edges and read-option names are canonicalized (sorted and
    /// deduplicated) so insertion order never perturbs the digest (FL-INV-01).
    pub fn into_record(self) -> (LedgerRecord, Vec<DeclDepEdge>, Option<Digest>, Vec<Name>) {
        let canonical_edges: Vec<DeclDepEdge> = self
            .dep_edges
            .into_iter()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let canonical_read_options: Vec<Name> = self
            .read_options
            .into_iter()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let dep_hashes: Vec<Digest> = canonical_edges
            .iter()
            .map(|e| e.dependency)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();

        let decl_hash = compute_decl_hash(
            &self.name,
            self.statement_hash,
            self.value_hash,
            self.body_class,
            &canonical_edges,
            self.options_hash,
            &canonical_read_options,
            self.epoch,
            self.mode,
        );

        let record = LedgerRecord {
            hash: decl_hash,
            name: self.name,
            statement_hash: self.statement_hash,
            body_class: self.body_class,
            dep_hashes,
            epoch: self.epoch,
            mode: self.mode,
        };
        (
            record,
            canonical_edges,
            self.value_hash,
            canonical_read_options,
        )
    }
}

/// Compute the canonical `decl_hash` under [`Domain::DeclContent`].
#[allow(clippy::too_many_arguments)]
pub fn compute_decl_hash(
    name: &Name,
    statement_hash: Digest,
    value_hash: Option<Digest>,
    body_class: BodyClass,
    canonical_edges: &[DeclDepEdge],
    options_hash: Digest,
    canonical_read_options: &[Name],
    epoch: Epoch,
    mode: Mode,
) -> Digest {
    let mut h = CanonHasher::new(Domain::DeclContent);
    h.str("fln.ledger.decl-record/1");
    name.write_body(&mut h);
    h.digest(&statement_hash);
    match value_hash {
        Some(vh) => {
            h.bool(true);
            h.digest(&vh);
        }
        None => h.bool(false),
    }
    h.u8(body_class_tag(body_class));
    h.u64(canonical_edges.len() as u64);
    for edge in canonical_edges {
        h.digest(&edge.dependency);
        h.u8(edge.kind.tag());
    }
    h.digest(&options_hash);
    h.u64(canonical_read_options.len() as u64);
    for opt in canonical_read_options {
        opt.write_body(&mut h);
    }
    h.u64(epoch.0);
    h.u8(mode_tag(mode));
    h.finish()
}

/// Complete semantic input bundle for constructing a generalized [`DemandNode`]
/// spanning one of the five Ledger planes (§13.1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DemandNodeInput {
    pub kind: DemandKind,
    pub impl_version: u32,
    pub plane: LedgerPlane,
    pub retention: RetentionTier,
    pub epoch: Epoch,
    pub mode: Mode,
    pub inputs: Vec<Digest>,
    pub declared_reads: Vec<String>,
    pub declared_effects: Vec<String>,
    pub capability_digest: Digest,
    pub output_schema_version: u32,
    pub determinism: DeterminismClass,
}

impl DemandNodeInput {
    /// Compute the deterministic [`Domain::CacheKey`] hash of this demand node
    /// and construct [`DemandNode`].
    pub fn build(&self) -> DemandNode {
        let mut h = CanonHasher::new(Domain::CacheKey);
        h.str("fln.ledger.demand-node/1");
        h.u8(demand_kind_tag(self.kind));
        h.u32(self.impl_version);
        h.u8(self.plane.tag());
        h.u8(self.retention.tag());
        h.u64(self.epoch.0);
        h.u8(mode_tag(self.mode));
        h.u64(self.inputs.len() as u64);
        for input in &self.inputs {
            h.digest(input);
        }
        let sorted_reads: Vec<&str> = self
            .declared_reads
            .iter()
            .map(String::as_str)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        h.u64(sorted_reads.len() as u64);
        for r in &sorted_reads {
            h.str(r);
        }
        let sorted_effects: Vec<&str> = self
            .declared_effects
            .iter()
            .map(String::as_str)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        h.u64(sorted_effects.len() as u64);
        for e in &sorted_effects {
            h.str(e);
        }
        h.digest(&self.capability_digest);
        h.u32(self.output_schema_version);
        h.u8(determinism_class_tag(self.determinism));
        let digest = h.finish();

        DemandNode {
            hash: digest,
            kind: self.kind,
            epoch: self.epoch,
            inputs: self.inputs.clone(),
            declared_reads: sorted_reads.into_iter().map(str::to_owned).collect(),
            declared_effects: sorted_effects.into_iter().map(str::to_owned).collect(),
            determinism: self.determinism,
        }
    }
}

/// Complete semantic CAS key for a published compiled discrimination-tree
/// rewrite index (`fln-anvil::dtree::DiscriminationTree`, bead
/// `fln-publish-rewrite-indexes-gca`).
///
/// Changing ANY coordinate produces a distinct [`Domain::CacheKey`] digest so
/// stale rewrite-index hydration is structurally impossible.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RewriteIndexKey {
    /// SHA-256 semantic hash of the compiled `SimpSet`.
    pub simp_set_hash: [u8; 32],
    /// Builder implementation version.
    pub builder_version: u32,
    /// `FLNDTREE` artifact schema version.
    pub schema_version: u32,
    /// Toolchain epoch.
    pub epoch: Epoch,
    /// Execution mode (`Faithful`/`Sound`/`Frontier`).
    pub mode: Mode,
    /// Registered CGSE tie-break policy identifier.
    pub cgse_policy_id: u64,
    /// Owning environment logical root.
    pub logical_root: LogicalRoot,
}

impl RewriteIndexKey {
    /// Deterministic CAS key under [`Domain::CacheKey`].
    pub fn digest(&self) -> Digest {
        let mut h = CanonHasher::new(Domain::CacheKey);
        h.str("fln.ledger.rewrite-index-key/1");
        h.digest(&Digest(self.simp_set_hash));
        h.u32(self.builder_version);
        h.u32(self.schema_version);
        h.u64(self.epoch.0);
        h.u8(mode_tag(self.mode));
        h.u64(self.cgse_policy_id);
        h.digest(&self.logical_root.0);
        h.finish()
    }
}

// ---------------------------------------------------------------------------
// Tag mappings & canonical wire helpers
// ---------------------------------------------------------------------------

pub(crate) const fn body_class_tag(c: BodyClass) -> u8 {
    match c {
        BodyClass::Definition => 0,
        BodyClass::Opaque => 1,
        BodyClass::Theorem => 2,
        BodyClass::Axiom => 3,
        BodyClass::Inductive => 4,
        BodyClass::Constructor => 5,
        BodyClass::Recursor => 6,
        BodyClass::Quotient => 7,
    }
}

pub(crate) const fn body_class_from_tag(tag: u8) -> Option<BodyClass> {
    match tag {
        0 => Some(BodyClass::Definition),
        1 => Some(BodyClass::Opaque),
        2 => Some(BodyClass::Theorem),
        3 => Some(BodyClass::Axiom),
        4 => Some(BodyClass::Inductive),
        5 => Some(BodyClass::Constructor),
        6 => Some(BodyClass::Recursor),
        7 => Some(BodyClass::Quotient),
        _ => None,
    }
}

pub(crate) const fn mode_tag(m: Mode) -> u8 {
    match m {
        Mode::Faithful => 0,
        Mode::Sound => 1,
        Mode::Frontier => 2,
    }
}

pub(crate) const fn mode_from_tag(tag: u8) -> Option<Mode> {
    match tag {
        0 => Some(Mode::Faithful),
        1 => Some(Mode::Sound),
        2 => Some(Mode::Frontier),
        _ => None,
    }
}

pub(crate) const fn demand_kind_tag(k: DemandKind) -> u8 {
    match k {
        DemandKind::Elaborate => 0,
        DemandKind::KernelCheck => 1,
        DemandKind::Compile => 2,
        DemandKind::Document => 3,
        DemandKind::Eval => 4,
        DemandKind::ExternalBuild => 5,
    }
}

pub(crate) const fn determinism_class_tag(d: DeterminismClass) -> u8 {
    match d {
        DeterminismClass::BitExact => 0,
        DeterminismClass::Semantic => 1,
        DeterminismClass::ScheduleFixed => 2,
        DeterminismClass::EnvironmentFixed => 3,
        DeterminismClass::BestEffort => 4,
    }
}

pub(crate) fn read_digest(r: &mut CanonReader<'_>) -> Result<Digest, LedgerError> {
    let mut out = [0u8; 32];
    for slot in &mut out {
        *slot = r.u8()?;
    }
    Ok(Digest(out))
}

/// Encode a [`LedgerRecord`] into canonical bounded `FLNLDGR1` wire bytes.
pub fn encode_ledger_record(record: &LedgerRecord) -> Vec<u8> {
    let mut w = CanonWriter::new();
    for &b in LEDGER_WIRE_MAGIC {
        w.u8(b);
    }
    w.u32(LEDGER_CODEC_VERSION);
    w.u8(1); // frame tag: LedgerRecord
    w.digest(&record.hash);
    record.name.write_body(&mut w);
    w.digest(&record.statement_hash);
    w.u8(body_class_tag(record.body_class));
    w.u64(record.dep_hashes.len() as u64);
    for dep in &record.dep_hashes {
        w.digest(dep);
    }
    w.u64(record.epoch.0);
    w.u8(mode_tag(record.mode));
    w.into_bytes()
}

/// Decode a canonical `FLNLDGR1` [`LedgerRecord`] under explicit limits.
pub fn decode_ledger_record(
    bytes: &[u8],
    limits: LedgerLimits,
) -> Result<LedgerRecord, LedgerError> {
    if bytes.len() > limits.max_bytes {
        return Err(LedgerInconclusive::ByteLimit.into());
    }
    let budget = DecodeBudget::new(limits.max_bytes as u64, limits.max_nodes as u64);
    let mut r = CanonReader::with_budget(bytes, budget);
    let mut magic = [0u8; 8];
    for slot in &mut magic {
        *slot = r
            .u8()
            .map_err(|_| LedgerError::Encoding("truncated magic"))?;
    }
    if &magic != LEDGER_WIRE_MAGIC {
        return Err(LedgerError::Encoding("bad ledger magic"));
    }
    let version = r.u32()?;
    if version != LEDGER_CODEC_VERSION {
        return Err(LedgerError::UnsupportedVersion(version));
    }
    if r.u8()? != 1 {
        return Err(LedgerError::Encoding("unexpected ledger frame tag"));
    }
    let digest = read_digest(&mut r)?;
    let name = Name::read_body(&mut r).map_err(|err| {
        if r.exhausted().is_some() {
            LedgerError::Inconclusive(LedgerInconclusive::NodeLimit)
        } else {
            LedgerError::Canon(err)
        }
    })?;
    let statement_hash = read_digest(&mut r)?;
    let body_class =
        body_class_from_tag(r.u8()?).ok_or(LedgerError::Encoding("invalid body_class tag"))?;
    let dep_count = r.u64()?;
    let dep_count = usize::try_from(dep_count).map_err(|_| LedgerInconclusive::EdgeLimit)?;
    if dep_count > limits.max_edges {
        return Err(LedgerInconclusive::EdgeLimit.into());
    }
    let mut dep_hashes = Vec::with_capacity(dep_count.min(1024));
    for _ in 0..dep_count {
        dep_hashes.push(read_digest(&mut r)?);
    }
    let epoch = Epoch(r.u64()?);
    let mode = mode_from_tag(r.u8()?).ok_or(LedgerError::Encoding("invalid mode tag"))?;
    r.finish()?;
    Ok(LedgerRecord {
        hash: digest,
        name,
        statement_hash,
        body_class,
        dep_hashes,
        epoch,
        mode,
    })
}
