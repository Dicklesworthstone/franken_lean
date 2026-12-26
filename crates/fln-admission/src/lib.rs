//! **fln-admission** — the `.olean` import-admission council, behind a crate
//! boundary (bead `fln-import-reuse-composes-4ngt`).
//!
//! This crate holds the code that decides whether an imported `.olean`
//! declaration enters an environment: the pinned `.olean` read path, the
//! independent checker's own reading of the same bytes, the declaration
//! planner, the per-module frontier scheduler, and the K1-plus-independent-checker
//! council that admits each declaration. It was moved out of `fln` verbatim; `fln`
//! re-exports every public name it had and wraps each council method on
//! `fln::Engine`.
//!
//! The boundary is the point. The crate depends only on `fln-kernel`,
//! `fln-checker`, `fln-olean`, `fln-env`, `fln-core` and `fln-hash`, so the
//! compiler keeps the council from naming the elaborator, the compiler, the VM,
//! the server or `fln` itself. `fln-rt` (the Marrow object model) is reachable
//! only through `fln-olean`'s reader. A later step keys import-reuse records by a
//! build-time digest of this crate's sources and its dependency closure, which is
//! sound only because of that boundary.
//!
//! [`Admitted`] is the state the council reads and writes: the part of
//! `fln::Engine` that admission touches. Every other `Engine` field is carried
//! through unchanged by `fln`.
//!
//! [`AUTHORITY`] is that digest: `build.rs` reads this crate's dependency closure from
//! the `Cargo.toml` files and hashes every file of every crate in it, with the
//! workspace manifest, lock and toolchain file and the compiler's own `-vV` report.
//! `reuse::CheckerIdentity::admission_authority` keys import-reuse records by it, so a
//! rebuild that changes no code an admission depends on keeps its records.

#![forbid(unsafe_code)]
// Allocation failure unwinds to the import frontier's per-module guard.
#![feature(alloc_error_hook)]

#[cfg(target_os = "linux")]
mod frontier_memory;
mod import_closure;
use import_closure::ImportClosure;

pub mod k2_nbe;
pub mod olean_imports;
pub mod provisional;
pub mod receipt_bridge;
pub mod reuse;
pub mod snapshot;

pub use provisional::{
    PerDeclarationModuleCheck, PerDeclarationModuleOutcome, ProvisionalCounts,
    ProvisionalDeclarationUnit, ProvisionalDeclarationVerdict, ProvisionalEnvironment,
    ProvisionalFrontier, ProvisionalFrontierRow, ProvisionalModuleVerdict, ProvisionalRootSummary,
    check_decoded_olean_per_declaration, classify_blocked_eligibility, compute_root_dominators,
};

/// The admission authority: a SHA-256 digest, made by `build.rs`, over every crate in this
/// crate's dependency closure and the toolchain that compiles them.
pub const AUTHORITY: &str = env!("FLN_ADMISSION_AUTHORITY");

/// The crates [`AUTHORITY`] digests, by directory name, comma separated.
pub const AUTHORITY_CLOSURE: &str = env!("FLN_ADMISSION_CLOSURE");

pub use fln_checker::admit::{
    AdmissionBudget as CheckerAdmissionBudget, AdmissionGround as CheckerAdmissionGround,
};
use fln_checker::admit::{
    BlockVerdict as CheckerBlockVerdict, InductiveVerdict as CheckerInductiveVerdict,
    QuotientVerdict as CheckerQuotientVerdict, Verdict as CheckerVerdict,
};
pub use fln_checker::environment::EnvironmentBudget as CheckerEnvironmentBudget;
use fln_checker::environment::{
    ConstantDeclaration as CheckerConstantDeclaration, ConstantEntry as CheckerConstantEntry,
    ConstantEnvironment as CheckerConstantEnvironment, ConstantKind as CheckerConstantKind,
    ConstantSafety as CheckerConstantSafety,
    ConstructorDeclaration as CheckerConstructorDeclaration,
    DefinitionBody as CheckerDefinitionBody, DefinitionSafety as CheckerDefinitionSafety,
    EnvironmentOutcome as CheckerEnvironmentOutcome,
    InductiveDeclaration as CheckerInductiveDeclaration, QuotientKind as CheckerQuotientKind,
    RecursorDeclaration as CheckerRecursorDeclaration, RecursorRule as CheckerRecursorRule,
    ReducibilityHint as CheckerReducibilityHint, ValidatedConstant as CheckerValidatedConstant,
};
pub use fln_checker::policy::{
    ContentDigest as CheckerContentDigest, HighRiskForm as CheckerHighRiskForm,
    POLICY_SCHEMA as CHECKER_POLICY_SCHEMA, PolicyV1 as CheckerPolicyV1,
    RiskProfile as CheckerRiskProfile, SelectionDecision as CheckerSelectionDecision,
    SelectionReason as CheckerSelectionReason, VerificationPolicy,
};
pub use fln_checker::wire::DecodeBudget as CheckerDecodeBudget;
use fln_checker::wire::{
    DecodeOutcome as CheckerDecodeOutcome, WireExpr as CheckerExpr, WireName as CheckerName,
    decode_expr_dag as checker_decode_expr_dag, decode_name as checker_decode_name,
};
use fln_core::expr::{Expr, ExprNode, Literal};
use fln_core::fast_map::{FastHasher, FastMap, FastSet};
use fln_core::name::{LeafView, Name};
use fln_core::options::KVMap;
use fln_core::outcome::{Inconclusive, InternalFault, Outcome};
use fln_env::constants::{
    ConstantInfo, DefinitionSafety, DefinitionVal, QuotKind, QuotVal, ReducibilityHints,
};
use fln_env::environment::DeferredRoot;
use fln_env::environment::{DeclarationBudget, Environment};
use fln_env::environment::{DeclarationCommitted, EnvironmentEntry};
use fln_env::modules::CancellationProbe;
use fln_env::pmap::CollisionBudget;
use fln_hash::canon::{CanonWriter, Canonical};
use fln_hash::domain::{Digest, Domain, DomainHasher};
use fln_hash::root::LogicalRoot;
use fln_kernel::Declaration;
use fln_kernel::capability::{Published, admit};
use fln_kernel::council::{
    Council, CouncilOutcome, Seat, SeatBounds, SeatOrigin, SeatVerdict, convene,
};
use fln_kernel::verdict::{Budget, RejectClass};
use fln_olean::decl::DeclError as OleanDeclarationError;
use fln_olean::decl::{DeclDecoder, verify_private_superset_for_views};
use fln_olean::region::OleanView;
use fln_olean::region::{
    ModuleDataView as OleanModuleData, OleanHeader, RegionError as OleanRegionError,
    WalkBudget as OleanWalkBudget, WalkReport as OleanWalkReport,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::hash::{BuildHasher, BuildHasherDefault};

/// The part of an engine snapshot the admission council reads and writes.
///
/// `fln::Engine` keeps its own fields; it hands the council these, by value, and
/// takes them back. The persistent environments and the `Arc`-shared sets make
/// that a reference-count copy, not a deep one. `options` is here because a
/// council successor records the options it was admitted under,
/// `executable_opaques` because admitting a handed opaque marks its value
/// executable, and `runtime_initializers` because a rebuilt import closure
/// ([`reuse`]) starts it empty while a council successor carries it on.
#[derive(Debug, Clone)]
pub struct Admitted {
    pub environment: Environment,
    pub checker_environment: Option<CheckerConstantEnvironment>,
    /// Modules whose `.olean` declarations this environment admitted through
    /// [`Admitted::check_olean_modules`].
    pub imported_modules: std::sync::Arc<BTreeSet<Name>>,
    /// Exact environment produced solely by independently checked, named imports.
    pub imported_environment: Option<Environment>,
    /// Direct import edges retained from each checked module's decoded header.
    pub imported_module_dependencies: std::sync::Arc<BTreeMap<Name, Vec<Name>>>,
    /// Admitted opaques whose stored values have executable meaning.
    pub executable_opaques: std::sync::Arc<BTreeSet<Name>>,
    /// Imported globals whose initializer supplies the runtime value.
    pub runtime_initializers: std::sync::Arc<BTreeSet<Name>>,
    pub options: KVMap,
}

impl Admitted {
    /// The deterministic identity of this snapshot under the caller's exact
    /// elaboration-relevant options, as `fln::Engine::logical_root` computes it.
    pub fn logical_root(&self, options: &KVMap) -> LogicalRoot {
        self.environment.logical_root(options)
    }
}

/// Independent resource ceilings for pinned-format `.olean` inspection.
///
/// The byte ceiling is checked before any parsing or whole-file auditing.
/// Each object budget applies to its named pass rather than being silently
/// shared across passes.
#[derive(Debug, Clone, Copy)]
pub struct OleanDecodeLimits {
    pub max_bytes: usize,
    pub graph: OleanWalkBudget,
    pub module: OleanWalkBudget,
    pub declarations: OleanWalkBudget,
    pub header_pin: fln_olean::pin::OleanHeaderPin,
}

impl OleanDecodeLimits {
    /// Construct limits with an explicit whole-artifact ceiling and the
    /// codec's conservative default object budgets, holding the default
    /// `SUITE.lock` `.olean` header pin (`v4.36.0`).
    pub fn new(max_bytes: usize) -> Self {
        let objects = OleanWalkBudget::default();
        Self {
            max_bytes,
            graph: objects,
            module: objects,
            declarations: objects,
            header_pin: fln_olean::pin::OleanHeaderPin::Pinned,
        }
    }

    /// Select an explicit mechanically-verified Lean 4 `.olean` header epoch
    /// (e.g. `"v4.32.0"`, `"v4.33.1"`, `"v4.34.0-rc2"`, `"v4.34.1"`, `"v4.35.0"`, `"v4.36.0"`).
    /// Returns `None` for any unrecognized tag.
    pub fn with_olean_epoch_tag(mut self, tag: &str) -> Option<Self> {
        self.header_pin = fln_olean::pin::OleanHeaderPin::from_tag(tag)?;
        Some(self)
    }

    pub const fn olean_epoch_tag(&self) -> &'static str {
        self.header_pin.identity().tag
    }

    pub const fn olean_epoch_commit(&self) -> &'static str {
        self.header_pin.identity().githash
    }

    pub const fn is_default_olean_pin(&self) -> bool {
        self.header_pin.is_default_pin()
    }

    pub const fn recognized_olean_epoch_tags() -> &'static [&'static str] {
        fln_olean::pin::RECOGNIZED_EPOCH_TAGS
    }
}

/// A fully decoded, by-value view of one pinned-format `.olean` artifact.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodedOlean {
    pub header: OleanHeader,
    pub walk: OleanWalkReport,
    pub module: OleanModuleData,
    pub constants: Vec<ConstantInfo>,
    /// The independent checker's own reading of the same bytes (bead
    /// `franken_lean-z8j.1.14`): what the checker seat compares every declaration
    /// it is asked to judge against.
    pub independent: IndependentReading,
    /// Whether the authoritative module-system server and private parts were
    /// loaded in addition to the exported public part.
    pub companion_parts_loaded: bool,
}

/// The independent checker's own reading of an artifact (bead
/// `franken_lean-z8j.1.14`), made by `fln_checker::olean` from the bytes, never from
/// `fln-olean`'s decoded values: each constant's name and reading digest in table
/// order, or why the checker could not read the artifact.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IndependentReading {
    Read(Vec<(CheckerName, fln_hash::domain::Digest)>),
    Unread(String),
}

/// The checker's reading of `parts` (`[X.olean]`, or the module-system chain
/// `[X.olean, X.olean.server, X.olean.private]`), from their bytes alone.
///
/// This is the whole of the checker's `.olean` input path, and it is public so the
/// linker can measure that: `fln-conformance`'s `checker-reader-probe` references
/// nothing else, and its test refuses any `fln-core`, `fln-olean`, `fln-env`,
/// `fln-rt` or `fln-kernel` function the linker keeps reachable from here.
pub fn independent_reading(parts: &[&[u8]], limits: OleanDecodeLimits) -> IndependentReading {
    match fln_checker::olean::read_constants(parts, limits.declarations.max_objects) {
        Ok(reading) => IndependentReading::Read(
            reading
                .constants
                .iter()
                .map(|constant| (constant.name().clone(), constant.reading_digest()))
                .collect(),
        ),
        Err(error) => IndependentReading::Unread(error.to_string()),
    }
}

fn independent_constant_digests(reading: fln_checker::olean::OleanReading) -> IndependentReading {
    IndependentReading::Read(
        reading
            .constants
            .iter()
            .map(|constant| (constant.name().clone(), constant.reading_digest()))
            .collect(),
    )
}

/// The checker's own reading of one artifact, by name, as its seat consults it.
pub struct ArtifactReadings(pub std::collections::HashMap<CheckerName, fln_hash::domain::Digest>);

/// An unread artifact and a refused allocation both leave the checker without
/// an answer, but only the allocation can recover when sibling workers stop.
#[derive(Debug)]
pub enum ArtifactReadingsError {
    Unavailable(String),
    AllocationFailure { requested: usize },
    InventoryMismatch { name: Name, detail: &'static str },
}

impl fmt::Display for ArtifactReadingsError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unavailable(reason) => formatter.write_str(reason),
            Self::AllocationFailure { requested } => {
                write!(formatter, "could not reserve {requested} checker readings")
            }
            Self::InventoryMismatch { name, detail } => {
                write!(formatter, "{}: {detail}", name.to_display_string())
            }
        }
    }
}

impl ArtifactReadingsError {
    pub fn into_nonanswer<T>(self) -> Result<Outcome<T>, OleanCheckError> {
        match self {
            Self::Unavailable(reason) => Ok(Outcome::Inconclusive(
                Inconclusive::dependency_unavailable(reason),
            )),
            Self::AllocationFailure { requested } => Err(OleanCheckError::AllocationFailure {
                resource: ".olean independent checker readings",
                requested,
            }),
            Self::InventoryMismatch { name, detail } => {
                Err(OleanCheckError::IndependentReadingDiffers {
                    name,
                    detail: detail.to_owned(),
                })
            }
        }
    }
}

/// Why the checker seat will not vouch for a declaration as the artifact's.
pub enum ReadingObjection {
    /// Its reading of the artifact says something else: one decoder is wrong, and
    /// a council must not agree on either reading.
    Differs(String),
    /// The declaration under review could not be projected for comparison.
    Unprojected(String),
}

impl ReadingObjection {
    fn review(&self) -> CheckerReview {
        match self {
            Self::Differs(detail) => CheckerReview::from_seat(
                SeatVerdict::Disagrees {
                    detail: detail.clone(),
                },
                None,
                None,
            ),
            Self::Unprojected(reason) => CheckerReview::no_answer(reason.clone()),
        }
    }
}

pub fn checker_name_text(name: &CheckerName) -> String {
    let parts: Vec<String> = name
        .parts()
        .iter()
        .map(|part| match part {
            fln_checker::wire::NamePart::Text(text) => text.clone(),
            fln_checker::wire::NamePart::Numeric { value, .. } => value.to_string(),
        })
        .collect();
    parts.join(".")
}

impl ArtifactReadings {
    /// Before checking any bodies, verify that the independent table covers exactly
    /// the primary plan's (already unique) names. Walking just the planned units
    /// cannot catch a declaration omitted by the primary, even under release policy.
    pub fn for_module(
        decoded: &DecodedOlean,
        budget: CheckerDecodeBudget,
    ) -> Result<Self, ArtifactReadingsError> {
        let mut readings = Self::new(&decoded.independent)?;
        let surplus = readings.0.len() > decoded.constants.len();
        for info in &decoded.constants {
            let name = decode_checker_name(info.name(), budget)
                .map_err(ArtifactReadingsError::Unavailable)?;
            // With a surplus the inventory already disagrees. Remove matches so
            // we can report an actual omitted name without allocating another index.
            let present = if surplus {
                readings.0.remove(&name).is_some()
            } else {
                readings.0.contains_key(&name)
            };
            if !present {
                return Err(ArtifactReadingsError::InventoryMismatch {
                    name: info.name().clone(),
                    detail: "declaration is absent from the independent reader's table",
                });
            }
        }
        if surplus && let Some(extra) = readings.0.keys().min() {
            use fln_checker::wire::NamePart;
            let name = extra
                .parts()
                .iter()
                .fold(Name::anonymous(), |parent, part| match part {
                    NamePart::Text(text) => Name::str(parent, text.as_str()),
                    NamePart::Numeric {
                        value,
                        overflowed: false,
                    } => Name::num(parent, *value),
                    NamePart::Numeric {
                        value,
                        overflowed: true,
                    } => Name::num_overflowing(parent, *value),
                });
            return Err(ArtifactReadingsError::InventoryMismatch {
                name,
                detail: "declaration is absent from the primary reader's table",
            });
        }
        Ok(readings)
    }

    /// Index a reading, or say why there is none to consult. An artifact the
    /// checker could not read, or that names one constant twice, gives it no
    /// independent answer about any of its declarations.
    pub fn new(reading: &IndependentReading) -> Result<Self, ArtifactReadingsError> {
        Self::new_with_reserve(reading, |index, count| index.try_reserve(count))
    }

    /// Fault tests refuse this allocation through the same typed constructor
    /// used by the council, without changing the global allocator.
    pub fn new_with_reserve(
        reading: &IndependentReading,
        reserve: impl FnOnce(
            &mut std::collections::HashMap<CheckerName, fln_hash::domain::Digest>,
            usize,
        ) -> Result<(), std::collections::TryReserveError>,
    ) -> Result<Self, ArtifactReadingsError> {
        let entries = match reading {
            IndependentReading::Read(entries) => entries,
            IndependentReading::Unread(reason) => {
                return Err(ArtifactReadingsError::Unavailable(format!(
                    "fln-checker could not read the .olean itself: {reason}"
                )));
            }
        };
        let mut readings = std::collections::HashMap::new();
        reserve(&mut readings, entries.len()).map_err(|_| {
            ArtifactReadingsError::AllocationFailure {
                requested: entries.len(),
            }
        })?;
        for (name, digest) in entries {
            if readings.insert(name.clone(), *digest).is_some() {
                return Err(ArtifactReadingsError::Unavailable(format!(
                    "fln-checker read `{}` twice in one .olean",
                    checker_name_text(name)
                )));
            }
        }
        Ok(Self(readings))
    }

    /// The objection to judging `candidate` as the artifact's declaration of its name.
    fn objection_to(&self, candidate: &CheckerConstantEntry) -> Option<ReadingObjection> {
        let name = checker_name_text(candidate.name());
        match self.0.get(candidate.name()) {
            Some(digest) if *digest == candidate.reading_digest() => None,
            Some(_) => Some(ReadingObjection::Differs(format!(
                "fln-checker's own reading of the .olean declares `{name}` differently from the \
                 declaration under review"
            ))),
            None => Some(ReadingObjection::Differs(format!(
                "fln-checker's own reading of the .olean declares no `{name}`"
            ))),
        }
    }

    /// [`Self::objection_to`] for a primary-decoded constant.
    pub fn objection(
        &self,
        info: &ConstantInfo,
        budget: CheckerDecodeBudget,
    ) -> Option<ReadingObjection> {
        match checker_entry(info, budget) {
            Ok(candidate) => self.objection_to(&candidate),
            Err(detail) => Some(ReadingObjection::Unprojected(format!(
                "projection of `{}` into fln-checker failed: {detail}",
                info.name().to_display_string()
            ))),
        }
    }
}

/// A reading objection to a declaration no council reviews: a difference refuses
/// the module as a seat's disagreement would, and a failed projection leaves it
/// without an independent answer.
fn unreviewed_reading_refusal<T>(
    name: &Name,
    objection: ReadingObjection,
) -> Result<Outcome<T>, OleanCheckError> {
    match objection {
        ReadingObjection::Differs(detail) => Err(OleanCheckError::IndependentReadingDiffers {
            name: name.clone(),
            detail,
        }),
        ReadingObjection::Unprojected(reason) => Ok(Outcome::Inconclusive(
            Inconclusive::dependency_unavailable(reason),
        )),
    }
}

/// What the checker seat compares the declaration under review against (bead
/// `franken_lean-z8j.1.14`).
#[derive(Clone, Copy)]
pub enum ReadingCheck<'a> {
    /// A source declaration: no artifact was read, so there is nothing to compare.
    Unread,
    /// An `.olean` declaration: every candidate must be the artifact's declaration
    /// of its name in the checker's own reading.
    Artifact(&'a ArtifactReadings),
    /// Already compared by the caller, as the artifact states the declaration: a
    /// subsumed repeat is renamed before its council sees it.
    Settled(Option<&'a ReadingObjection>),
}

/// The seat's review when a candidate is not what its own reading says, else
/// `None` and the seat goes on to judge.
fn reading_review(
    candidates: &[CheckerConstantEntry],
    reading: ReadingCheck<'_>,
) -> Option<CheckerReview> {
    match reading {
        ReadingCheck::Unread => None,
        ReadingCheck::Settled(objection) => objection.map(ReadingObjection::review),
        ReadingCheck::Artifact(readings) => candidates
            .iter()
            .find_map(|candidate| readings.objection_to(candidate))
            .map(|objection| objection.review()),
    }
}

/// One non-public compacted region in a module-system `.olean` chain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OleanCompanionPart {
    Server,
    Private,
}

impl fmt::Display for OleanCompanionPart {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::Server => ".olean.server",
            Self::Private => ".olean.private",
        })
    }
}

/// Typed refusal from the public `.olean` read path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OleanDecodeError {
    ArtifactTooLarge {
        bytes: usize,
        limit: usize,
    },
    UnexpectedCompanionParts,
    /// The exported module kind or ordered import rows disagree with a
    /// companion (Some), or with the independent reader (None).
    ModuleImportsMismatch {
        part: Option<OleanCompanionPart>,
    },
    CompanionHeaderMismatch {
        part: OleanCompanionPart,
    },
    CompanionRegion {
        part: OleanCompanionPart,
        error: OleanRegionError,
    },
    CompanionDeclaration {
        part: OleanCompanionPart,
        error: OleanDeclarationError,
    },
    Region(OleanRegionError),
    Declaration(OleanDeclarationError),
    /// A part's fixed header is not the pinned toolchain's: its `flags`, `githash`
    /// or `lean_version` differ (bead `fln-fur.1`). `part` is `None` for the
    /// exported `.olean`.
    HeaderNotPinned {
        part: Option<OleanCompanionPart>,
        mismatch: fln_olean::pin::HeaderPinMismatch,
    },
}

/// Refuse a part whose header is not the expected toolchain's, before any further
/// decoding: the pinned loader refuses such a file as an "incompatible header".
fn require_pinned_header(
    file: &[u8],
    part: Option<OleanCompanionPart>,
    header_pin: fln_olean::pin::OleanHeaderPin,
) -> Result<(), OleanDecodeError> {
    fln_olean::pin::check_header_for_pin(file, header_pin)
        .map_err(|mismatch| OleanDecodeError::HeaderNotPinned { part, mismatch })
}

impl fmt::Display for OleanDecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ArtifactTooLarge { bytes, limit } => {
                write!(f, ".olean artifact has {bytes} bytes; limit is {limit}")
            }
            Self::UnexpectedCompanionParts => write!(
                f,
                "standalone .olean artifact must not have module-system companion parts"
            ),
            Self::ModuleImportsMismatch { part: Some(part) } => write!(
                f,
                "{part} module kind or ordered imports differ from the exported .olean"
            ),
            Self::ModuleImportsMismatch { part: None } => write!(
                f,
                "independent .olean reader disagrees on the module kind or ordered imports"
            ),
            Self::CompanionHeaderMismatch { part } => write!(
                f,
                "{part} identity fields do not match the exported .olean part"
            ),
            Self::CompanionRegion { part, error } => {
                write!(f, "{part} region: {error}")
            }
            Self::CompanionDeclaration { part, error } => {
                write!(f, "{part} declaration: {error}")
            }
            Self::Region(error) => write!(f, ".olean region: {error}"),
            Self::Declaration(error) => write!(f, ".olean declaration: {error}"),
            Self::HeaderNotPinned {
                part: None,
                mismatch,
            } => write!(f, "incompatible .olean header: {mismatch}"),
            Self::HeaderNotPinned {
                part: Some(part),
                mismatch,
            } => write!(f, "incompatible {part} header: {mismatch}"),
        }
    }
}

impl std::error::Error for OleanDecodeError {}

impl OleanDecodeError {
    /// Product diagnostic class and exit code. A disagreement between decoders
    /// leaves the input inconclusive. Conflicting headers in two actual parts
    /// remain a malformed artifact.
    pub const fn disposition(&self) -> (&'static str, u8) {
        if matches!(self, Self::ModuleImportsMismatch { part: None }) {
            ("inconclusive", 3)
        } else if self.is_resource_exhaustion() {
            ("resource", 3)
        } else {
            ("decode", 1)
        }
    }

    /// Whether this refusal is solely an explicit byte/object budget, or the host
    /// refusing a decode reservation, rather than malformed input or a
    /// companion-chain identity failure.
    ///
    /// A host refusal was reported as a decode `Budget` until fln-s97y gave it its
    /// own variant; it stays in this class so the CLI's non-answer exit is unchanged.
    pub const fn is_resource_exhaustion(&self) -> bool {
        self.is_host_allocation_refusal()
            || matches!(
                self,
                Self::ArtifactTooLarge { .. }
                    | Self::Region(
                        OleanRegionError::BudgetExhausted { .. }
                            | OleanRegionError::PayloadBudgetExhausted { .. }
                    )
                    | Self::Declaration(OleanDeclarationError::Budget { .. })
                    | Self::Declaration(OleanDeclarationError::Region(
                        OleanRegionError::BudgetExhausted { .. }
                            | OleanRegionError::PayloadBudgetExhausted { .. }
                    ))
                    | Self::CompanionRegion {
                        error: OleanRegionError::BudgetExhausted { .. }
                            | OleanRegionError::PayloadBudgetExhausted { .. },
                        ..
                    }
                    | Self::Declaration(OleanDeclarationError::ChainTooLarge { .. })
                    | Self::CompanionDeclaration {
                        error: OleanDeclarationError::Budget { .. }
                            | OleanDeclarationError::ChainTooLarge { .. },
                        ..
                    }
                    | Self::CompanionDeclaration {
                        error: OleanDeclarationError::Region(
                            OleanRegionError::BudgetExhausted { .. }
                                | OleanRegionError::PayloadBudgetExhausted { .. }
                        ),
                        ..
                    }
            )
    }

    /// The construct the decoder stopped at because it does not interpret it yet,
    /// when that is the whole reason: a limit of this implementation, not a fault in
    /// the input (FL-INV-07). Today that is a `Name.num` whose component needs an
    /// `mpz`.
    pub fn unsupported_construct(&self) -> Option<&'static str> {
        match self {
            Self::Declaration(OleanDeclarationError::Unsupported { what, .. })
            | Self::CompanionDeclaration {
                error: OleanDeclarationError::Unsupported { what, .. },
                ..
            } => Some(what),
            _ => None,
        }
    }

    /// Whether the host refused a reservation the decoder needed: a non-answer
    /// about this host, never a property of the input.
    pub const fn is_host_allocation_refusal(&self) -> bool {
        matches!(
            self,
            Self::Declaration(OleanDeclarationError::AllocationRefused { .. })
                | Self::CompanionDeclaration {
                    error: OleanDeclarationError::AllocationRefused { .. },
                    ..
                }
        )
    }

    /// The allowance this decode stop exceeded and what had been spent, when it is an
    /// explicit byte or object budget whose own numbers show it was exceeded
    /// (bead fln-s97y). The frontier reports such a stop as a typed resource
    /// exhaustion instead of a failed module. `None` for every other refusal, and
    /// for a budget error whose numbers do not show an overrun: a stop that cannot
    /// show its allowance is not reported as one.
    pub fn resource_usage(&self) -> Option<fln_core::outcome::ResourceUsage> {
        use fln_core::diag::{ResourceReason, StructuralUnit};
        let to_u64 = |value: usize| u64::try_from(value).unwrap_or(u64::MAX);
        let usage = |unit, allowed: u64, observed: u64| fln_core::outcome::ResourceUsage {
            reason: ResourceReason::StructuralBudget { unit },
            allowed,
            observed,
        };
        let region = |error: &OleanRegionError| match error {
            OleanRegionError::BudgetExhausted { visited, budget } => {
                Some(usage(StructuralUnit::ProducedNodes, *budget, *visited))
            }
            OleanRegionError::PayloadBudgetExhausted { required, budget } => Some(usage(
                StructuralUnit::InputBytes,
                to_u64(*budget),
                to_u64(*required),
            )),
            _ => None,
        };
        let declaration = |error: &OleanDeclarationError| match error {
            OleanDeclarationError::Budget { visited, budget } => {
                Some(usage(StructuralUnit::ProducedNodes, *budget, *visited))
            }
            OleanDeclarationError::ChainTooLarge { bytes, limit } => Some(usage(
                StructuralUnit::InputBytes,
                to_u64(*limit),
                to_u64(*bytes),
            )),
            OleanDeclarationError::Region(error) => region(error),
            _ => None,
        };
        let usage = match self {
            Self::ArtifactTooLarge { bytes, limit } => Some(usage(
                StructuralUnit::InputBytes,
                to_u64(*limit),
                to_u64(*bytes),
            )),
            Self::Region(error) | Self::CompanionRegion { error, .. } => region(error),
            Self::Declaration(error) | Self::CompanionDeclaration { error, .. } => {
                declaration(error)
            }
            _ => None,
        };
        usage.filter(fln_core::outcome::ResourceUsage::is_genuine_exhaustion)
    }
}

impl From<OleanRegionError> for OleanDecodeError {
    fn from(error: OleanRegionError) -> Self {
        Self::Region(error)
    }
}

impl From<OleanDeclarationError> for OleanDecodeError {
    fn from(error: OleanDeclarationError) -> Self {
        Self::Declaration(error)
    }
}

/// One physical part of a module image, in the Reference's load order: the
/// exported `.olean`, then `.olean.server`, then `.olean.private`
/// (`saveModuleDataParts` writes them in that order, and each later part is
/// compacted against the earlier ones).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OleanModulePart {
    Exported,
    Server,
    Private,
}

impl OleanModulePart {
    /// Every part, in load order.
    pub const LOAD_ORDER: [Self; 3] = [Self::Exported, Self::Server, Self::Private];

    /// What the Reference appends to the exported file name to name this part
    /// (`OLeanLevel.adjustFileName`): nothing, `.server`, or `.private`.
    pub const fn file_suffix(self) -> &'static str {
        match self {
            Self::Exported => "",
            Self::Server => ".server",
            Self::Private => ".private",
        }
    }
}

impl fmt::Display for OleanModulePart {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::Exported => ".olean",
            Self::Server => ".olean.server",
            Self::Private => ".olean.private",
        })
    }
}

/// Audit and decode one `.olean` produced by the pinned Reference epoch.
///
/// This is the existing Grimoire reader behind the embeddable facade: it
/// validates the entire compacted region through the shared runtime audit,
/// walks the reachable object graph, decodes `ModuleData`, and cross-checks
/// every decoded declaration's stored computed fields. The returned values
/// own their data and do not borrow the artifact.
///
/// This function does not resolve imports, admit or kernel-check declarations,
/// advance an [`Engine`], or write/re-emit `.olean` bytes.
pub fn decode_olean_artifact(
    artifact: &[u8],
    limits: OleanDecodeLimits,
) -> Result<DecodedOlean, OleanDecodeError> {
    decode_olean_artifact_with(artifact, limits, CheckerReading::Read)
}

/// Whether a decode also produces the independent checker's own reading of the
/// bytes ([`independent_reading`]).
///
/// Only a council consults that reading. The `reuse-verified` rebuild admits no
/// declaration through the checker in its run, so making it would be a second
/// full decode of every module whose result is discarded; for the pinned `Init`
/// closure it was a quarter of a warm import. A decode that skips it records
/// [`IndependentReading::Unread`] with this reason, so a later attempt to consult
/// it is refused by [`ArtifactReadings::new`] rather than silently satisfied.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckerReading {
    Read,
    Skip,
}

const CHECKER_READING_SKIPPED: &str =
    "not read: this decode serves a reuse-verified rebuild, which consults no checker reading";

fn checker_reading(
    parts: &[&[u8]],
    module: &OleanModuleData,
    limits: OleanDecodeLimits,
    mode: CheckerReading,
) -> Result<IndependentReading, OleanDecodeError> {
    if mode == CheckerReading::Skip {
        return Ok(IndependentReading::Unread(
            CHECKER_READING_SKIPPED.to_owned(),
        ));
    }
    let independent =
        match fln_checker::olean::read_constants(parts, limits.declarations.max_objects) {
            Ok(reading) => reading,
            Err(error) => return Ok(IndependentReading::Unread(error.to_string())),
        };
    if independent.is_module != module.is_module
        || independent.imports.len() != module.imports.len()
        || !module
            .imports
            .iter()
            .zip(&independent.imports)
            .all(|(a, b)| {
                a.import_all == b.import_all
                    && a.is_exported == b.is_exported
                    && a.is_meta == b.is_meta
                    && same_import_name(&a.module, &b.module)
            })
    {
        return Err(OleanDecodeError::ModuleImportsMismatch { part: None });
    }
    Ok(independent_constant_digests(independent))
}

// Compare structural components: a numeric suffix and a text suffix
// can have exactly the same displayed name.
fn same_import_name(primary: &Name, independent: &CheckerName) -> bool {
    use fln_checker::wire::NamePart;
    use fln_core::name::LeafView;
    let mut primary = primary.clone();
    for part in independent.parts().iter().rev() {
        match (primary.leaf_view(), part) {
            (LeafView::Str(a), NamePart::Text(b)) if a == b => {}
            (LeafView::Num(a), NamePart::Numeric { value, overflowed })
                if a == *value && primary.component_overflowed() == *overflowed => {}
            _ => return false,
        }
        primary = primary.parent();
    }
    primary.is_anonymous()
}

fn require_companion_imports(
    exported: &OleanModuleData,
    companion: OleanModuleData,
    part: OleanCompanionPart,
) -> Result<(), OleanDecodeError> {
    // The pin's mkModuleData changes constants and extension entries at each
    // visibility level, but copies env.header at every level.
    if exported.is_module != companion.is_module || exported.imports != companion.imports {
        return Err(OleanDecodeError::ModuleImportsMismatch { part: Some(part) });
    }
    Ok(())
}

fn decode_olean_artifact_with(
    artifact: &[u8],
    limits: OleanDecodeLimits,
    reading: CheckerReading,
) -> Result<DecodedOlean, OleanDecodeError> {
    if artifact.len() > limits.max_bytes {
        return Err(OleanDecodeError::ArtifactTooLarge {
            bytes: artifact.len(),
            limit: limits.max_bytes,
        });
    }

    let view = OleanView::parse(artifact)?;
    require_pinned_header(artifact, None, limits.header_pin)?;
    view.shared_audit()?;
    let walk = view.walk(limits.graph)?;
    let module = view.module_data(limits.module)?;
    let constants = DeclDecoder::new(&view, limits.declarations).decode_module_constants()?;

    Ok(DecodedOlean {
        header: view.header.clone(),
        walk,
        independent: checker_reading(&[artifact], &module, limits, reading)?,
        module,
        constants,
        companion_parts_loaded: false,
    })
}

fn olean_module_header_info(
    artifact: &[u8],
    limits: OleanDecodeLimits,
) -> Result<(bool, Vec<Name>), OleanDecodeError> {
    if artifact.len() > limits.max_bytes {
        return Err(OleanDecodeError::ArtifactTooLarge {
            bytes: artifact.len(),
            limit: limits.max_bytes,
        });
    }
    let view = OleanView::parse(artifact)?;
    require_pinned_header(artifact, None, limits.header_pin)?;
    let (is_module, imports) = view.module_imports_only(limits.module)?;
    Ok((
        is_module,
        imports.into_iter().map(|import| import.module).collect(),
    ))
}

/// The direct imports of one `.olean`, read from its exported part without
/// decoding its declarations: enough to compute an import closure before
/// deciding which artifacts to read in full.
pub fn olean_module_imports(
    artifact: &[u8],
    limits: OleanDecodeLimits,
) -> Result<Vec<Name>, OleanDecodeError> {
    olean_module_header_info(artifact, limits).map(|(_, imports)| imports)
}

/// Audit and decode one complete module-system `.olean` artifact chain.
///
/// The exported part supplies the import graph and public module metadata.
/// The private part supplies the authoritative constant array used by Lean's
/// `import all` path, including definition bodies and private equation-compiler
/// auxiliaries. The server and private regions are parsed in their original
/// compacted address spaces, given the shared runtime's full-surface audit in
/// that same address space (every object, reachable or not, with pointers
/// allowed to land in the earlier parts), walked through their
/// dependency-aware object graphs, and their declarations validated before
/// any result is returned. A server whose declaration arrays reuse the exact
/// exported-region objects reuses their successful decode under the same
/// declaration budget; other server arrays are decoded in full. This function
/// does not resolve imports or admit any declaration into an [`Engine`].
pub fn decode_olean_module_artifacts(
    artifact: &[u8],
    server_artifact: &[u8],
    private_artifact: &[u8],
    limits: OleanDecodeLimits,
) -> Result<DecodedOlean, OleanDecodeError> {
    decode_olean_module_artifacts_with(
        artifact,
        server_artifact,
        private_artifact,
        limits,
        CheckerReading::Read,
    )
}

fn decode_olean_module_artifacts_with(
    artifact: &[u8],
    server_artifact: &[u8],
    private_artifact: &[u8],
    limits: OleanDecodeLimits,
    reading: CheckerReading,
) -> Result<DecodedOlean, OleanDecodeError> {
    let bytes = artifact
        .len()
        .checked_add(server_artifact.len())
        .and_then(|total| total.checked_add(private_artifact.len()))
        .ok_or(OleanDecodeError::ArtifactTooLarge {
            bytes: usize::MAX,
            limit: limits.max_bytes,
        })?;
    if bytes > limits.max_bytes {
        return Err(OleanDecodeError::ArtifactTooLarge {
            bytes,
            limit: limits.max_bytes,
        });
    }

    let public_view = OleanView::parse(artifact)?;
    require_pinned_header(artifact, None, limits.header_pin)?;
    public_view.shared_audit()?;
    public_view.walk(limits.graph)?;
    let module = public_view.module_data(limits.module)?;
    if !module.is_module {
        return Err(OleanDecodeError::UnexpectedCompanionParts);
    }
    let exported_constants =
        DeclDecoder::new(&public_view, limits.declarations).decode_module_constants()?;

    let same_identity = |header: &OleanHeader| {
        header.version == public_view.header.version
            && header.flags == public_view.header.flags
            && header.lean_version == public_view.header.lean_version
            && header.githash == public_view.header.githash
    };

    let server_part = OleanCompanionPart::Server;
    let server_view =
        OleanView::parse_with_dependencies(server_artifact, &[artifact]).map_err(|error| {
            OleanDecodeError::CompanionRegion {
                part: server_part,
                error,
            }
        })?;
    require_pinned_header(server_artifact, Some(server_part), limits.header_pin)?;
    if !same_identity(&server_view.header) {
        return Err(OleanDecodeError::CompanionHeaderMismatch { part: server_part });
    }
    server_view
        .shared_audit()
        .map_err(|error| OleanDecodeError::CompanionRegion {
            part: server_part,
            error,
        })?;
    server_view
        .walk(limits.graph)
        .map_err(|error| OleanDecodeError::CompanionRegion {
            part: server_part,
            error,
        })?;
    let server_module = server_view.module_data(limits.module).map_err(|error| {
        OleanDecodeError::CompanionRegion {
            part: server_part,
            error,
        }
    })?;
    require_companion_imports(&module, server_module, server_part)?;
    let private_part = OleanCompanionPart::Private;
    let private_view =
        OleanView::parse_with_dependencies(private_artifact, &[artifact, server_artifact])
            .map_err(|error| OleanDecodeError::CompanionRegion {
                part: private_part,
                error,
            })?;
    require_pinned_header(private_artifact, Some(private_part), limits.header_pin)?;
    if !same_identity(&private_view.header) {
        return Err(OleanDecodeError::CompanionHeaderMismatch { part: private_part });
    }
    private_view
        .shared_audit()
        .map_err(|error| OleanDecodeError::CompanionRegion {
            part: private_part,
            error,
        })?;
    let walk =
        private_view
            .walk(limits.graph)
            .map_err(|error| OleanDecodeError::CompanionRegion {
                part: private_part,
                error,
            })?;
    let private_module = private_view.module_data(limits.module).map_err(|error| {
        OleanDecodeError::CompanionRegion {
            part: private_part,
            error,
        }
    })?;
    require_companion_imports(&module, private_module, private_part)?;
    let constants = DeclDecoder::new(&private_view, limits.declarations)
        .decode_module_constants()
        .map_err(|error| OleanDecodeError::CompanionDeclaration {
            part: private_part,
            error,
        })?;

    // Returning the private array INSTEAD of the exported one is sound only
    // because it is a superset. That is a property of the Reference's emitter,
    // not something the format enforces, and an unguarded assumption here would
    // silently hand the kernel fewer declarations than the module declares —
    // franken_lean-timy's failure mode reached by a different cause. The
    // exported array was decoded above to validate it and was previously
    // discarded; this makes that work load-bearing instead of adding a pass.
    verify_private_superset_for_views(&exported_constants, &constants, &public_view, &private_view)
        .map_err(|error| OleanDecodeError::CompanionDeclaration {
            part: private_part,
            error,
        })?;

    drop(exported_constants);
    // The pinned server part points its declaration arrays back into the
    // exported region. Reuse that completed decode only when both arrays name
    // the same immutable objects under an unambiguous dependency map. Equal
    // names, counts or stored addresses alone are not a reuse proof.
    if !server_view
        .reuses_module_constant_arrays(&public_view)
        .map_err(|error| OleanDecodeError::CompanionRegion {
            part: server_part,
            error,
        })?
    {
        let server_constants = DeclDecoder::new(&server_view, limits.declarations)
            .decode_module_constants()
            .map_err(|error| OleanDecodeError::CompanionDeclaration {
                part: server_part,
                error,
            })?;
        verify_private_superset_for_views(
            &server_constants,
            &constants,
            &server_view,
            &private_view,
        )
        .map_err(|error| OleanDecodeError::CompanionDeclaration {
            part: server_part,
            error,
        })?;
    }

    Ok(DecodedOlean {
        header: public_view.header.clone(),
        walk,
        independent: checker_reading(
            &[artifact, server_artifact, private_artifact],
            &module,
            limits,
            reading,
        )?,
        module,
        constants,
        companion_parts_loaded: true,
    })
}

/// Independent ceilings for decoding and checking standalone `.olean` input.
///
/// `max_declarations` bounds the planning tables before they are allocated;
/// `max_dependency_presentations` bounds the iterative walk used to recover a
/// deterministic declaration order. The kernel and independent checker retain
/// their own, separate limits in [`EngineAdmissionLimits`].
#[derive(Debug, Clone, Copy)]
pub struct OleanCheckLimits {
    pub decode: OleanDecodeLimits,
    pub admission: EngineAdmissionLimits,
    pub max_modules: usize,
    pub max_total_bytes: usize,
    pub max_declarations: usize,
    pub max_dependency_presentations: usize,
    /// When `false`, scheduled module-set checking still performs full
    /// dual-kernel verification on every declaration and computes the exact
    /// final `result_logical_root`, but sheds each module's decoded constants,
    /// extensions, independent reading, and intermediate per-module roots
    /// immediately after admission to keep peak RSS bounded on 10k-module
    /// closures (e.g. `fln compare-challenge`).
    pub retain_per_module_payloads: bool,
}

/// Default K1 step threshold above which the `standard` and `compat-bench`
/// verification policies treat a declaration as high-risk and unconditionally
/// route it to the independent checker (plan §8.3c, bead `fln-9908`).
pub const DEFAULT_HIGH_RISK_K1_STEPS: u64 = 10_000;

impl OleanCheckLimits {
    /// Construct conservative product limits around explicit artifact and
    /// kernel-stack ceilings.
    pub fn new(max_bytes: usize, kernel: Budget) -> Self {
        Self {
            decode: OleanDecodeLimits::new(max_bytes),
            admission: EngineAdmissionLimits::new(kernel),
            max_modules: 100_000,
            max_total_bytes: max_bytes,
            max_declarations: 1_000_000,
            max_dependency_presentations: 100_000_000,
            retain_per_module_payloads: true,
        }
    }

    /// Drop per-module decoded constant tables, extensions, independent
    /// readings, checker projections, and intermediate per-module logical roots
    /// immediately after each module completes dual-kernel checking while
    /// preserving the exact final merged `Environment` and `result_logical_root`.
    pub fn without_per_module_payloads(mut self) -> Self {
        self.retain_per_module_payloads = false;
        self
    }

    /// Configure an explicit mechanically-verified Lean 4 `.olean` header epoch
    /// tag (default remains `v4.36.0`). Returns `None` for unrecognized tags.
    pub fn with_olean_epoch_tag(mut self, tag: &str) -> Option<Self> {
        self.decode = self.decode.with_olean_epoch_tag(tag)?;
        Some(self)
    }

    pub const fn olean_epoch_tag(&self) -> &'static str {
        self.decode.olean_epoch_tag()
    }

    pub const fn olean_epoch_commit(&self) -> &'static str {
        self.decode.olean_epoch_commit()
    }

    pub const fn is_default_olean_pin(&self) -> bool {
        self.decode.is_default_olean_pin()
    }

    pub const fn recognized_olean_epoch_tags() -> &'static [&'static str] {
        OleanDecodeLimits::recognized_olean_epoch_tags()
    }

    /// Select the plan §8.3c council verification policy for this check.
    pub fn with_policy(mut self, policy: VerificationPolicy) -> Self {
        self.admission = self.admission.with_policy(policy);
        self
    }

    /// Override the K1 step threshold for the high-risk checker floor.
    pub fn with_high_risk_k1_steps(mut self, steps: u64) -> Self {
        self.admission = self.admission.with_high_risk_k1_steps(steps);
        self
    }

    /// Override the per-declaration execution step budget for both K1 and the
    /// independent checker (`fln-checker`), keeping their ceilings aligned.
    pub fn with_max_steps(mut self, steps: u64) -> Self {
        self.admission = self.admission.with_max_steps(steps);
        self
    }
}

/// Deterministic summary of how a [`VerificationPolicy`] routed declarations to
/// K1 and `fln-checker` during a check run (plan §8.3c, bead `fln-9908`).
///
/// Every counter and `selection_digest` depend only on declaration content,
/// deterministic risk facts, and deterministic K1 step counts — never on clocks,
/// randomness, or thread count (FL-INV-01).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CheckerPolicySummary {
    pub schema: &'static str,
    pub policy: VerificationPolicy,
    pub attestable: bool,
    pub k1_checked: u64,
    pub checker_selected: u64,
    pub checker_full_policy: u64,
    pub checker_high_risk: u64,
    pub checker_high_risk_k1_steps: u64,
    pub checker_sampled: u64,
    pub checker_skipped: u64,
    pub selection_digest: Digest,
}

impl CheckerPolicySummary {
    /// Empty summary for a run or row that routed zero declarations through the council.
    pub fn empty(policy: VerificationPolicy) -> Self {
        let mut hasher = DomainHasher::new(Domain::ShadowSampling);
        hasher.update(b"fln.policy.summary/1\0");
        hasher.update(policy.as_str().as_bytes());
        hasher.update(&[u8::from(policy.is_attestable())]);
        Self {
            schema: CHECKER_POLICY_SCHEMA,
            policy,
            attestable: policy.is_attestable(),
            k1_checked: 0,
            checker_selected: 0,
            checker_full_policy: 0,
            checker_high_risk: 0,
            checker_high_risk_k1_steps: 0,
            checker_sampled: 0,
            checker_skipped: 0,
            selection_digest: hasher.finalize(),
        }
    }

    /// Aggregate a deterministic summary over one module's checked declarations.
    pub fn from_declarations(
        policy: VerificationPolicy,
        declarations: &[OleanCheckedDeclaration],
    ) -> Self {
        let mut hasher = DomainHasher::new(Domain::ShadowSampling);
        hasher.update(b"fln.policy.summary/1\0");
        hasher.update(policy.as_str().as_bytes());
        hasher.update(&[u8::from(policy.is_attestable())]);
        let mut k1_checked = 0_u64;
        let mut checker_selected = 0_u64;
        let mut checker_full_policy = 0_u64;
        let mut checker_high_risk = 0_u64;
        let mut checker_high_risk_k1_steps = 0_u64;
        let mut checker_sampled = 0_u64;
        let mut checker_skipped = 0_u64;
        for row in declarations {
            let Some(decision) = row.policy_decision else {
                continue;
            };
            k1_checked = k1_checked.saturating_add(1);
            let reason_tag = match decision.reason {
                CheckerSelectionReason::FullPolicy => {
                    checker_selected = checker_selected.saturating_add(1);
                    checker_full_policy = checker_full_policy.saturating_add(1);
                    1_u8
                }
                CheckerSelectionReason::HighRiskFloor => {
                    checker_selected = checker_selected.saturating_add(1);
                    checker_high_risk = checker_high_risk.saturating_add(1);
                    if row.k1_step_floor {
                        checker_high_risk_k1_steps = checker_high_risk_k1_steps.saturating_add(1);
                    }
                    2_u8
                }
                CheckerSelectionReason::ContentBucket => {
                    checker_selected = checker_selected.saturating_add(1);
                    checker_sampled = checker_sampled.saturating_add(1);
                    3_u8
                }
                CheckerSelectionReason::OutsideContentBucket => {
                    checker_skipped = checker_skipped.saturating_add(1);
                    4_u8
                }
            };
            hasher.update(&decision.content.bytes());
            hasher.update(&[
                u8::from(decision.selected),
                reason_tag,
                decision.risks.bits(),
                u8::from(row.k1_step_floor),
            ]);
        }
        Self {
            schema: CHECKER_POLICY_SCHEMA,
            policy,
            attestable: policy.is_attestable(),
            k1_checked,
            checker_selected,
            checker_full_policy,
            checker_high_risk,
            checker_high_risk_k1_steps,
            checker_sampled,
            checker_skipped,
            selection_digest: hasher.finalize(),
        }
    }

    /// Merge module summaries in deterministic topological order.
    pub fn merge<'a>(
        policy: VerificationPolicy,
        summaries: impl IntoIterator<Item = &'a CheckerPolicySummary>,
    ) -> Self {
        let mut hasher = DomainHasher::new(Domain::ShadowSampling);
        hasher.update(b"fln.policy.summary-merge/1\0");
        hasher.update(policy.as_str().as_bytes());
        hasher.update(&[u8::from(policy.is_attestable())]);
        let mut out = Self::empty(policy);
        for summary in summaries {
            out.k1_checked = out.k1_checked.saturating_add(summary.k1_checked);
            out.checker_selected = out
                .checker_selected
                .saturating_add(summary.checker_selected);
            out.checker_full_policy = out
                .checker_full_policy
                .saturating_add(summary.checker_full_policy);
            out.checker_high_risk = out
                .checker_high_risk
                .saturating_add(summary.checker_high_risk);
            out.checker_high_risk_k1_steps = out
                .checker_high_risk_k1_steps
                .saturating_add(summary.checker_high_risk_k1_steps);
            out.checker_sampled = out.checker_sampled.saturating_add(summary.checker_sampled);
            out.checker_skipped = out.checker_skipped.saturating_add(summary.checker_skipped);
            hasher.update(&summary.selection_digest.0);
        }
        out.selection_digest = hasher.finalize();
        out
    }
}

/// Per-declaration policy decision and optional independent-checker agreement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DeclarationPolicyOutcome {
    pub checker: Option<CheckerAgreement>,
    pub policy_decision: CheckerSelectionDecision,
    pub k1_step_floor: bool,
}

/// One declaration whose K1 verdict completed while checking an `.olean`,
/// together with its independent-checker agreement (when selected by policy)
/// and the deterministic [`CheckerSelectionDecision`] recorded for it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OleanCheckedDeclaration {
    pub name: Name,
    /// `Some` when the independent checker reviewed this declaration; `None`
    /// when `standard` or `compat-bench` policy skipped it (`OutsideContentBucket`).
    pub checker: Option<CheckerAgreement>,
    /// Deterministic policy decision for units routed through the council;
    /// `None` for constants already admitted by an imported module.
    pub policy_decision: Option<CheckerSelectionDecision>,
    /// Whether this declaration exceeded the K1 step threshold high-risk floor.
    pub k1_step_floor: bool,
}

impl OleanCheckedDeclaration {
    /// Whether the independent checker reviewed this declaration.
    pub const fn is_checker_reviewed(&self) -> bool {
        self.checker.is_some()
    }
}

/// Authoritative result of checking every decoded declaration in one
/// standalone `.olean`.
///
/// The returned engine is the only successor. Every error or non-answer
/// exposes no partially advanced snapshot, so checking is atomic from the
/// caller's point of view.
#[derive(Debug)]
pub struct CheckedOlean<E = Admitted> {
    pub engine: E,
    pub decoded: DecodedOlean,
    pub base_logical_root: LogicalRoot,
    pub result_logical_root: LogicalRoot,
    pub declarations: Vec<OleanCheckedDeclaration>,
}

impl<E> CheckedOlean<E> {
    /// The same result around another representation of its successor engine.
    pub fn map_engine<F>(self, map: impl FnOnce(E) -> F) -> CheckedOlean<F> {
        CheckedOlean {
            engine: map(self.engine),
            decoded: self.decoded,
            base_logical_root: self.base_logical_root,
            result_logical_root: self.result_logical_root,
            declarations: self.declarations,
        }
    }

    /// Deterministic verification-policy summary over this artifact's checked declarations.
    pub fn policy_summary(&self, policy: VerificationPolicy) -> CheckerPolicySummary {
        CheckerPolicySummary::from_declarations(policy, &self.declarations)
    }
}

/// [`CheckedOlean`] before its logical roots are computed.
struct UnrootedOlean {
    engine: Admitted,
    decoded: DecodedOlean,
    declarations: Vec<OleanCheckedDeclaration>,
    /// Nothing was admitted: `engine` is the checking engine's clone, so the
    /// result root is the base root.
    unchanged: bool,
}

/// Borrowed bytes and their authoritative module name in a closed import set.
#[derive(Debug, Clone, Copy)]
pub struct OleanModuleInput<'a> {
    pub name: &'a Name,
    pub artifact: &'a [u8],
    pub server_artifact: Option<&'a [u8]>,
    pub private_artifact: Option<&'a [u8]>,
}

/// One checked module inside a closed `.olean` import set.
#[derive(Debug)]
pub struct CheckedOleanModule {
    pub name: Name,
    pub decoded: DecodedOlean,
    pub base_logical_root: LogicalRoot,
    pub result_logical_root: LogicalRoot,
    pub declarations: Vec<OleanCheckedDeclaration>,
}

impl CheckedOleanModule {
    /// Deterministic verification-policy summary for this module.
    pub fn policy_summary(&self, policy: VerificationPolicy) -> CheckerPolicySummary {
        CheckerPolicySummary::from_declarations(policy, &self.declarations)
    }
}

/// Whether a module stopped because the host refused memory. An explicit
/// checking/decode allowance, a silent council and an unsupported construct do
/// not belong here: retrying those with the same budget cannot remove another
/// worker's memory pressure.
pub fn olean_host_memory_refusal(error: &OleanCheckError) -> bool {
    fn admission(error: &EngineAdmissionError) -> bool {
        match error {
            EngineAdmissionError::BatchDeclaration { error, .. } => admission(error),
            EngineAdmissionError::AllocationFailure { .. } => true,
            _ => false,
        }
    }
    match error {
        OleanCheckError::AllocationFailure { .. } | OleanCheckError::HostMemory { .. } => true,
        OleanCheckError::Admission(error) => admission(error),
        OleanCheckError::Decode(error) | OleanCheckError::ModuleDecode { error, .. } => {
            error.is_host_allocation_refusal()
        }
        _ => false,
    }
}

/// The frontier's verdict for a module whose check ended in an error.
///
/// FL-INV-07: a council whose objecting seats were all silent or ran out
/// ([`EngineAdmissionError::CouncilNoAnswer`]) and a planning budget that ran
/// out are non-answers, so the module is `Inconclusive`, never refused. Our own
/// accounting failing is an `InternalFault`. A kernel rejection, a council
/// disagreement and a malformed artifact stay `Failed`, and so, for now, does a
/// decode budget stop. A refused allocation is a non-answer too: it is not a
/// verdict about the module. It carries no declared allowance for a
/// [`ResourceUsage`](fln_core::outcome::ResourceUsage) to report, so, like a
/// silent council, it says what was unavailable (fln-frontier-oom-abort-w9dx).
pub fn frontier_error_verdict(error: OleanCheckError) -> OleanModuleVerdict {
    fn admission_leaf(error: &EngineAdmissionError) -> &EngineAdmissionError {
        match error {
            EngineAdmissionError::BatchDeclaration { error, .. } => admission_leaf(error),
            other => other,
        }
    }
    let fault = |detail: String| {
        OleanModuleVerdict::InternalFault(InternalFault::new("olean frontier", detail))
    };
    match &error {
        OleanCheckError::Admission(admission) => match admission_leaf(admission) {
            EngineAdmissionError::CouncilNoAnswer { summary } => OleanModuleVerdict::Inconclusive(
                Inconclusive::dependency_unavailable(format!("council had no answer: {summary}")),
            ),
            leaf @ EngineAdmissionError::AllocationFailure { .. } => {
                OleanModuleVerdict::Inconclusive(Inconclusive::dependency_unavailable(format!(
                    "host memory: {leaf}"
                )))
            }
            leaf @ (EngineAdmissionError::CheckerBridge { .. }
            | EngineAdmissionError::UnexpectedPublication { .. }) => fault(leaf.to_string()),
            _ => OleanModuleVerdict::Failed(error),
        },
        OleanCheckError::DependencyPresentationLimit { observed, limit }
        | OleanCheckError::DeclarationLimit { observed, limit } => {
            OleanModuleVerdict::Inconclusive(Inconclusive::resource(
                fln_core::outcome::ResourceUsage {
                    reason: fln_core::diag::ResourceReason::StructuralBudget {
                        unit: fln_core::diag::StructuralUnit::ProducedNodes,
                    },
                    allowed: u64::try_from(*limit).unwrap_or(u64::MAX),
                    observed: u64::try_from(*observed).unwrap_or(u64::MAX),
                },
            ))
        }
        OleanCheckError::AllocationFailure { .. } | OleanCheckError::HostMemory { .. } => {
            OleanModuleVerdict::Inconclusive(Inconclusive::dependency_unavailable(format!(
                "host memory: {error}"
            )))
        }
        OleanCheckError::IndependentReadingDiffers { .. }
        | OleanCheckError::Decode(OleanDecodeError::ModuleImportsMismatch { part: None })
        | OleanCheckError::ModuleDecode {
            error: OleanDecodeError::ModuleImportsMismatch { part: None },
            ..
        } => OleanModuleVerdict::Inconclusive(Inconclusive::dependency_unavailable(
            error.to_string(),
        )),
        // A decode stop is a non-answer when the decoder ran out of an explicit
        // allowance or the host refused it memory (fln-s97y). Malformed input and
        // identity failures stay `Failed`.
        OleanCheckError::Decode(decode) | OleanCheckError::ModuleDecode { error: decode, .. }
            if decode.is_host_allocation_refusal() =>
        {
            OleanModuleVerdict::Inconclusive(Inconclusive::dependency_unavailable(format!(
                "host memory: {error}"
            )))
        }
        // A construct this implementation cannot judge yet is a non-answer about the
        // tool, never evidence against the module (FL-INV-07): a payload the decoder
        // does not interpret, or an envelope the checker facade cannot rebuild.
        OleanCheckError::Decode(decode) | OleanCheckError::ModuleDecode { error: decode, .. }
            if decode.unsupported_construct().is_some() =>
        {
            OleanModuleVerdict::Inconclusive(Inconclusive::unsupported(error.to_string()))
        }
        OleanCheckError::UnsupportedDeclaration { .. }
        | OleanCheckError::MutualEnvelopeUnsupported { .. }
        | OleanCheckError::InductiveEnvelopeUnsupported { .. }
        | OleanCheckError::QuotientEnvelopeUnsupported { .. } => {
            OleanModuleVerdict::Inconclusive(Inconclusive::unsupported(error.to_string()))
        }
        OleanCheckError::Decode(decode) | OleanCheckError::ModuleDecode { error: decode, .. } => {
            match decode.resource_usage() {
                Some(usage) => OleanModuleVerdict::Inconclusive(Inconclusive::resource(usage)),
                None => OleanModuleVerdict::Failed(error),
            }
        }
        OleanCheckError::InternalInvariant { .. } => fault(error.to_string()),
        _ => OleanModuleVerdict::Failed(error),
    }
}

/// The panic payload [`install_host_allocation_failure_hook`] raises when the
/// host refuses an allocation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HostAllocationFailure {
    /// The size of the refused request, in bytes.
    pub requested: usize,
}

/// Make a refused host allocation unwind instead of aborting the process
/// (fln-frontier-oom-abort-w9dx). Rust's default handler aborts every thread at
/// once, so one module's exhaustion used to end a whole frontier run and lose
/// every verdict in it. With this hook, the unwind reaches the frontier's
/// per-module guard, and that module's row is a typed non-answer while the run
/// continues. A binary calls this once, before any work. The process-wide hook
/// belongs to whoever owns the process, so the library never installs it.
pub fn install_host_allocation_failure_hook() {
    std::alloc::set_alloc_error_hook(host_allocation_failure);
}

fn host_allocation_failure(layout: std::alloc::Layout) {
    // The default handler's message; stderr is unbuffered, so this allocates
    // nothing.
    eprintln!("memory allocation of {} bytes failed", layout.size());
    std::panic::panic_any(HostAllocationFailure {
        requested: layout.size(),
    });
}

/// Run one module's check. An unwind out of it ends only that module, as its
/// row; it never ends the run. Without this, a panicking worker thread died
/// before reporting, and its scheduler waited for the module forever.
pub fn frontier_guarded(
    index: usize,
    retain: bool,
    started: std::time::Instant,
    check: impl FnOnce() -> FrontierDone,
) -> FrontierDone {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(check)).unwrap_or_else(|payload| {
        let error = frontier_unwound(payload);
        FrontierDone {
            index,
            host_memory_refusal: olean_host_memory_refusal(&error),
            verdict: frontier_error_verdict(error.clone()),
            accepted: None,
            engine: None,
            elapsed: started.elapsed(),
            retained: retain.then_some(FrontierRetained::Failed(error)),
            memory: OleanFrontierMemoryAttribution::default(),
            policy_summary: CheckerPolicySummary::empty(VerificationPolicy::Release),
        }
    })
}

/// What an unwind out of a module check means: the host refused an allocation,
/// or one of our invariants broke. A panic is never a verdict.
pub fn frontier_unwound(payload: Box<dyn std::any::Any + Send>) -> OleanCheckError {
    olean_unwound(payload, "a frontier module check panicked")
}

fn olean_unwound(payload: Box<dyn std::any::Any + Send>, detail: &'static str) -> OleanCheckError {
    match payload.downcast::<HostAllocationFailure>() {
        Ok(failure) => OleanCheckError::HostMemory {
            requested: failure.requested,
        },
        Err(_) => OleanCheckError::InternalInvariant { detail },
    }
}

/// One module's outcome in an [`Engine::check_olean_frontier`] run.
#[derive(Debug)]
pub enum OleanModuleVerdict {
    /// Every declaration was admitted by K1 and the independent checker.
    Accepted { declarations: usize },
    /// The module was refused: its artifact, its import set, or one of its
    /// declarations.
    Failed(OleanCheckError),
    /// No verdict was reached (FL-INV-07). Counted neither as accepted nor rejected.
    Inconclusive(Inconclusive),
    /// An invariant failure while checking the module.
    InternalFault(InternalFault),
    /// Not checked, because the named import has no accepted verdict. A module is
    /// never checked against an import that was not itself admitted.
    Blocked { by: Name },
}

/// Direction of a frontier row's closure-decoded memory estimate relative to
/// the observed four-component peak (`fln-frontier-rows-depend-on-jobs-2g96`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum FrontierEstimateDirection {
    Over,
    Under,
    #[default]
    Exact,
}

impl FrontierEstimateDirection {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Over => "over",
            Self::Under => "under",
            Self::Exact => "exact",
        }
    }
}

/// Per-row memory estimate and peak component attribution for a frontier module
/// (bead `fln-frontier-rows-depend-on-jobs-2g96`).
///
/// The four component peaks and the closure-decoded estimate depend only on the
/// module and its import closure; `admission_deferrals` counts how many times
/// concurrent dispatch held the module back while host/committed RSS plus
/// `estimated_bytes` exceeded the memory ceiling.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct OleanFrontierMemoryAttribution {
    /// Closure's decoded `.olean` byte size used by admission control.
    pub estimated_bytes: u64,
    /// Sum of the four observed component peaks for this module's check.
    pub peak_bytes: u64,
    /// Non-negative magnitude `peak_bytes.abs_diff(estimated_bytes)`.
    pub estimate_error_bytes: u64,
    /// Whether `estimated_bytes` overestimated, underestimated, or matched `peak_bytes`.
    pub estimate_direction: FrontierEstimateDirection,
    /// Peak bytes held by K1's environment delta above the module's base import engine.
    pub k1_environment_delta_bytes: u64,
    /// Peak bytes held by the independent checker's environment delta and candidate arenas.
    pub checker_bytes: u64,
    /// Peak bytes held by this module's decoded `.olean` image and checker reading map.
    pub decoded_olean_bytes: u64,
    /// Bytes retained in [`FrontierAccepted::admitted`] for downstream importers.
    pub admitted_entries_bytes: u64,
    /// Dispatch turns deferred by admission control while other modules were in flight.
    pub admission_deferrals: u64,
}

impl OleanFrontierMemoryAttribution {
    pub fn from_components(
        estimated_bytes: u64,
        k1_environment_delta_bytes: u64,
        checker_bytes: u64,
        decoded_olean_bytes: u64,
        admitted_entries_bytes: u64,
        admission_deferrals: u64,
    ) -> Self {
        let peak_bytes = k1_environment_delta_bytes
            .saturating_add(checker_bytes)
            .saturating_add(decoded_olean_bytes)
            .saturating_add(admitted_entries_bytes);
        let estimate_direction = match estimated_bytes.cmp(&peak_bytes) {
            std::cmp::Ordering::Greater => FrontierEstimateDirection::Over,
            std::cmp::Ordering::Less => FrontierEstimateDirection::Under,
            std::cmp::Ordering::Equal => FrontierEstimateDirection::Exact,
        };
        Self {
            estimated_bytes,
            peak_bytes,
            estimate_error_bytes: peak_bytes.abs_diff(estimated_bytes),
            estimate_direction,
            k1_environment_delta_bytes,
            checker_bytes,
            decoded_olean_bytes,
            admitted_entries_bytes,
            admission_deferrals,
        }
    }

    fn with_schedule_context(self, estimated_bytes: u64, admission_deferrals: u64) -> Self {
        Self::from_components(
            estimated_bytes,
            self.k1_environment_delta_bytes,
            self.checker_bytes,
            self.decoded_olean_bytes,
            self.admitted_entries_bytes,
            admission_deferrals,
        )
    }
}

/// Host-memory snapshot consulted before dispatching concurrent frontier jobs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FrontierMemorySample {
    pub rss_bytes: u64,
    pub limit_bytes: Option<u64>,
}

/// Pluggable host-memory meter and per-module estimate source for frontier
/// scheduling (`fln-frontier-rows-depend-on-jobs-2g96`).
pub trait FrontierMemorySource: Sync {
    fn sample(&self) -> FrontierMemorySample;

    fn estimate_bytes(&self, index: usize, closure_decoded_bytes: u64) -> u64 {
        let _ = index;
        closure_decoded_bytes
    }
}

/// Production host-memory source reading process, host and cgroup limits on
/// Linux. `FLN_FRONTIER_MAX_MEMORY_BYTES` is an optional process-RSS ceiling;
/// it can lower admission headroom, but cannot override an operating-system
/// limit or memory already consumed by other processes in the same cgroup.
#[derive(Debug, Clone, Copy, Default)]
pub struct HostProcessMemorySource;

impl FrontierMemorySource for HostProcessMemorySource {
    fn sample(&self) -> FrontierMemorySample {
        let override_limit = std::env::var("FLN_FRONTIER_MAX_MEMORY_BYTES")
            .ok()
            .and_then(|raw| raw.trim().parse::<u64>().ok())
            .filter(|limit| *limit > 0);
        #[cfg(target_os = "linux")]
        {
            frontier_memory::sample(override_limit)
        }
        #[cfg(not(target_os = "linux"))]
        {
            FrontierMemorySample {
                rss_bytes: 0,
                limit_bytes: override_limit,
            }
        }
    }
}

/// One row of a frontier run. `elapsed` is operational wall time, never part of any
/// logical identity.
#[derive(Debug)]
pub struct OleanFrontierRow {
    pub name: Name,
    pub verdict: OleanModuleVerdict,
    /// Total time spent checking this module, including a refused first attempt.
    pub elapsed: std::time::Duration,
    /// A first attempt refused host memory while another module was in flight.
    /// When present, the final verdict above comes from one full retry with no
    /// other module check in flight, under the original limits. No more than one
    /// retry is made, and neither attempt is an additional module row.
    pub memory_retry: Option<OleanFrontierMemoryRetry>,
    /// An initial parallel decode refused host memory and was repeated once
    /// after every decoder worker exited. A successful decode is only input to
    /// the council: its result here does not imply this row was accepted.
    /// Decode times are separate from the checking time in `elapsed`.
    pub decode_memory_retry: Option<OleanDecodeMemoryRetry>,
    /// Closure-decoded estimate and four-component memory peak attribution.
    pub memory: OleanFrontierMemoryAttribution,
    /// Deterministic plan §8.3c checker-selection summary for this module.
    pub policy_summary: CheckerPolicySummary,
}

/// The first attempt of a module checked again in isolation. Its final attempt
/// is the enclosing row's verdict and `elapsed - first_elapsed`.
#[derive(Debug)]
pub struct OleanFrontierMemoryRetry {
    pub first_refusal: Inconclusive,
    pub first_elapsed: std::time::Duration,
}

/// Both attempts of an initial decode retried without another decoder running.
/// The same bytes and limits are used again; successfully decoded sibling
/// artifacts remain available for import planning.
#[derive(Debug)]
pub struct OleanDecodeMemoryRetry {
    pub first_error: OleanCheckError,
    pub first_elapsed: std::time::Duration,
    pub retry_elapsed: std::time::Duration,
    /// `Ok(())` means the artifact decoded. Declarations still need the ordinary
    /// K1 and independent-checker judgments before they can be admitted.
    pub retry_result: Result<(), OleanCheckError>,
}

/// What a frontier observer is told: `Started` just before a module's
/// declarations go to the council, `Settled` the moment its row exists, and
/// `Decided` once its row and every earlier one exist. A module that is blocked,
/// or that failed to decode, settles and is decided without ever starting.
///
/// `Decided` arrives in frontier order, so that stream is the same at any thread
/// count. `Settled` arrives in completion order, which is not: it exists so a row
/// survives a crash that would have held it back behind a slower module still in
/// flight (bead fln-frontier-oom-abort-w9dx). Every module settles exactly once,
/// before it is decided, and both carry its frontier `position`.
#[derive(Debug, Clone, Copy)]
pub enum OleanFrontierEvent<'a> {
    Started {
        position: usize,
        total: usize,
        module: &'a Name,
    },
    /// A host-memory refusal is retried only after all other module checks have
    /// finished. This is attempt two, not another module or a settled verdict.
    Retrying {
        position: usize,
        total: usize,
        module: &'a Name,
        previous: &'a OleanFrontierMemoryRetry,
    },
    Settled {
        position: usize,
        total: usize,
        row: &'a OleanFrontierRow,
    },
    Decided {
        position: usize,
        total: usize,
        row: &'a OleanFrontierRow,
    },
}

/// Per-module result of checking a closed `.olean` set without stopping at the first
/// failure.
#[derive(Debug)]
pub struct OleanFrontier<E = Admitted> {
    /// One engine holding exactly the accepted modules, if one can exist. Two
    /// accepted modules that never import each other may declare different
    /// constants under one name: Lean permits it (each of two executables has its
    /// own `main`), and no single environment holds both. Then this is the
    /// `DuplicateDeclaration` that stops the merge, and every row still stands.
    pub engine: Result<E, OleanCheckError>,
    pub rows: Vec<OleanFrontierRow>,
    /// Deterministic aggregate plan §8.3c checker-selection summary across all rows.
    pub policy_summary: CheckerPolicySummary,
}

impl<E> OleanFrontier<E> {
    /// The same frontier around another representation of its merged engine.
    pub fn map_engine<F>(self, map: impl FnOnce(E) -> F) -> OleanFrontier<F> {
        OleanFrontier {
            engine: self.engine.map(map),
            rows: self.rows,
            policy_summary: self.policy_summary,
        }
    }
}

/// How a frontier run spreads its modules over threads. Logical checking uses
/// only each module's own closure. A concurrent host-memory refusal is retried
/// once in isolation; timings and attempt records can differ with this count.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OleanFrontierJobs {
    /// Modules checked at once. One checks every module on the calling thread.
    pub threads: std::num::NonZeroUsize,
    /// Stack for each worker thread when `threads` is above one. The kernel budget
    /// in the run's limits must be calibrated for it, as for the calling thread.
    pub worker_stack_bytes: usize,
}

impl OleanFrontierJobs {
    /// One module at a time, on the calling thread.
    pub const SERIAL: OleanFrontierJobs = OleanFrontierJobs {
        threads: std::num::NonZeroUsize::MIN,
        worker_stack_bytes: 0,
    };
}

/// A module whose council check passed, as its importers need it.
pub struct FrontierAccepted {
    pub index: usize,
    pub position: usize,
    pub name: Name,
    /// Every constant the module added, with the digest its engine computed.
    pub admitted: Vec<EnvironmentEntry>,
}

/// The accepted import a module's closure engine starts from, and its closure.
#[derive(Clone)]
pub struct FrontierBase {
    engine: std::sync::Arc<Admitted>,
    pub closure: std::sync::Arc<BTreeSet<usize>>,
}

impl FrontierBase {
    /// Return a base pointing to the same authoritative K1 `Environment` and
    /// closure, with any cached `checker_environment` projection dropped.
    ///
    /// Used both under memory pressure and when saving `FrontierRetryImports`
    /// so a standby retry handle never pins an inherited multi-GiB projection
    /// alive after the active worker sheds its own copy.
    fn without_checker_environment(&self) -> Self {
        if self.engine.checker_environment.is_none() {
            return self.clone();
        }
        let mut trimmed = (*self.engine).clone();
        trimmed.checker_environment = None;
        Self {
            engine: std::sync::Arc::new(trimmed),
            closure: std::sync::Arc::clone(&self.closure),
        }
    }
}

/// One module handed to the council, with the accepted modules of its closure.
pub struct FrontierJob {
    pub index: usize,
    pub position: usize,
    pub name: Name,
    pub artifact: DecodedOlean,
    pub base: Option<FrontierBase>,
    pub closure: Vec<std::sync::Arc<FrontierAccepted>>,
    /// Keep what [`Engine::check_olean_modules_scheduled`] reassembles the serial
    /// result from; the frontier itself keeps only verdicts.
    pub retain: bool,
    /// When `retain` is true, also retain each admitted constant's independent
    /// checker projection entry for serial `checker_environment` reassembly.
    /// Cleared under host memory pressure so unshared `WireExpr` slices do not
    /// accumulate across large module closures.
    pub retain_checker_entries: bool,
}

/// Only the already accepted, shared imports survive a failed attempt. The
/// attempted module's decoded constants and checker state are dropped by the
/// worker; its unchanged input bytes are decoded again for the isolated retry.
#[derive(Clone)]
struct FrontierRetryImports {
    base: Option<FrontierBase>,
    closure: Vec<std::sync::Arc<FrontierAccepted>>,
}

struct FrontierWork {
    index: usize,
    position: usize,
    /// Absent only for a retry, whose original artifact was dropped.
    artifact: Option<DecodedOlean>,
    imports: FrontierRetryImports,
}

enum ScheduledArtifact<'a> {
    #[cfg(test)]
    Decoded(Box<DecodedOlean>),
    OnDemand(&'a OleanModuleInput<'a>),
}

struct ScheduledJob<'a> {
    index: usize,
    name: Name,
    artifact: ScheduledArtifact<'a>,
    base: Option<FrontierBase>,
    closure: Vec<std::sync::Arc<FrontierAccepted>>,
    retain_checker_entries: bool,
}

pub struct FrontierDone {
    pub index: usize,
    pub verdict: OleanModuleVerdict,
    /// Derived from the original typed error, before its public nonanswer is
    /// rendered. Never inferred by matching diagnostic text.
    pub host_memory_refusal: bool,
    pub accepted: Option<FrontierAccepted>,
    /// The engine after checking an accepted module: its closure's environment
    /// plus what it admitted. A scheduler keeps it only while a module not yet
    /// dispatched will start from it ([`FrontierEngines`]).
    pub engine: Option<Admitted>,
    pub elapsed: std::time::Duration,
    /// Present only for a [`FrontierJob::retain`] job that completed or failed.
    pub retained: Option<FrontierRetained>,
    /// Component memory peaks observed during this module's check.
    pub memory: OleanFrontierMemoryAttribution,
    /// Deterministic plan §8.3c checker-selection summary for this module.
    pub policy_summary: CheckerPolicySummary,
}

/// A retaining frontier job's own record: what the serial result is reassembled
/// from for a module whose check completed (its decoded artifact and checker
/// rows; for each decoded constant, the digest its own engine holds under that
/// name; each admitted constant's checker entry), or the exact error its check
/// returned, which the frontier's verdict reclassifies.
pub enum FrontierRetained {
    Checked {
        decoded: Box<DecodedOlean>,
        declarations: Vec<OleanCheckedDeclaration>,
        closure_digests: Vec<Option<fln_hash::domain::Digest>>,
        checker_entries: Option<BTreeMap<Name, Result<Option<CheckerConstantEntry>, &'static str>>>,
    },
    Failed(OleanCheckError),
}

/// The import a frontier module's closure engine starts from: the import with
/// the largest closure, the earlier on a tie. It depends only on the import
/// graph, so a scheduler can count each engine's future users before any check.
pub fn frontier_base_of(
    dependencies: &[BTreeSet<usize>],
    closures: &[std::sync::Arc<BTreeSet<usize>>],
    position: impl Fn(usize) -> usize,
    index: usize,
) -> Option<usize> {
    frontier_base_by_size(dependencies, |i| closures[i].len(), position, index)
}

fn frontier_base_by_size(
    dependencies: &[BTreeSet<usize>],
    closure_size: impl Fn(usize) -> usize,
    position: impl Fn(usize) -> usize,
    index: usize,
) -> Option<usize> {
    dependencies[index]
        .iter()
        .copied()
        .filter(|dependency| *dependency != index)
        .max_by_key(|&dep| (closure_size(dep), std::cmp::Reverse(position(dep))))
}

/// Each admitted constant's checker entry in `engine`'s retained projection,
/// which a scheduled module set reassembles its serial projection from. Under
/// `VerificationPolicy::Release`, a constant without one is recorded as the
/// invariant the reassembly reports; under sampled policies (`Standard`,
/// `CompatBench`), skipped declarations carry `Ok(None)`.
pub fn frontier_checker_entries(
    engine: &Admitted,
    admitted: &[EnvironmentEntry],
    limits: OleanCheckLimits,
) -> BTreeMap<Name, Result<Option<CheckerConstantEntry>, &'static str>> {
    let full_policy = limits.admission.policy == VerificationPolicy::Release;
    admitted
        .iter()
        .map(|entry| {
            let name = entry.declaration().name().clone();
            let checker = match engine.checker_environment.as_ref() {
                None if !full_policy => Ok(None),
                None => Err("a module that admitted constants retains no checker projection"),
                Some(projection) => {
                    match decode_checker_name(&name, limits.admission.checker.decode) {
                        Err(_) => Err("an admitted constant has no checker name"),
                        Ok(wire) => match projection.find(&wire) {
                            Some(declaration) => {
                                Ok(Some(CheckerConstantEntry::new(wire, declaration.clone())))
                            }
                            None if !full_policy => Ok(None),
                            None => {
                                Err("an admitted constant is missing from its checker projection")
                            }
                        },
                    }
                }
            };
            (name, checker)
        })
        .collect()
}

/// Accepted engines a frontier still needs. Each module's engine is kept only
/// while a module not yet dispatched (or decided without a check) will start
/// from it; every other module of a closure contributes only its admitted
/// entries. Without this, every accepted module's whole engine, with the
/// checker terms it decoded for itself, lived until the run ended.
pub struct FrontierEngines {
    base_of: Vec<Option<usize>>,
    users: Vec<usize>,
    pub engines: Vec<Option<std::sync::Arc<Admitted>>>,
}

impl FrontierEngines {
    pub fn new(base_of: Vec<Option<usize>>) -> Self {
        let mut users = vec![0_usize; base_of.len()];
        for base in base_of.iter().flatten() {
            users[*base] += 1;
        }
        let engines = (0..base_of.len()).map(|_| None).collect();
        Self {
            base_of,
            users,
            engines,
        }
    }

    /// The cached base engine index that `index` starts from, if any.
    pub fn base_of(&self, index: usize) -> Option<usize> {
        self.base_of[index]
    }

    /// Remaining future users of `index`'s base engine, if `index` starts from one.
    pub fn base_users(&self, index: usize) -> Option<usize> {
        self.base_of[index].map(|base| self.users[base])
    }

    /// Drop retained independent-checker projections (`checker_environment`) on
    /// idle cached base engines other than `keep_base`.
    ///
    /// `checker_environment` is purely a projection cache: dropping it releases
    /// unshared `WireExpr` slices while keeping the K1 `Environment` (`PMap`)
    /// structurally shared and leaving every logical verdict identical.
    pub fn shed_idle_checker_environments(&mut self, keep_base: Option<usize>) -> usize {
        let mut shed = 0_usize;
        for (index, slot) in self.engines.iter_mut().enumerate() {
            if Some(index) == keep_base {
                continue;
            }
            if let Some(engine) = slot.as_ref()
                && engine.checker_environment.is_some()
            {
                let mut trimmed = (**engine).clone();
                trimmed.checker_environment = None;
                *slot = Some(std::sync::Arc::new(trimmed));
                shed += 1;
            }
        }
        shed
    }

    /// Keep an accepted module's engine if some later module starts from it.
    pub fn keep(&mut self, index: usize, engine: Option<Admitted>) {
        if self.users[index] > 0 {
            self.engines[index] = engine.map(std::sync::Arc::new);
        }
    }

    /// `index` leaves the schedule: dispatched (`take` its base) or decided
    /// without a check. Its base loses a user and is dropped at the last one.
    pub fn release(
        &mut self,
        index: usize,
        closures: &[std::sync::Arc<BTreeSet<usize>>],
        take: bool,
    ) -> Result<Option<FrontierBase>, OleanCheckError> {
        self.release_with(index, take, |base| std::sync::Arc::clone(&closures[base]))
    }

    fn release_indexed(
        &mut self,
        index: usize,
        closures: &[ImportClosure],
        take: bool,
    ) -> Result<Option<FrontierBase>, OleanCheckError> {
        // FrontierJob exposes an ordered set to public check hooks. Only a
        // dispatched base needs this view; the planning index stays packed.
        self.release_with(index, take, |base| {
            std::sync::Arc::new(closures[base].iter().collect())
        })
    }

    fn release_with(
        &mut self,
        index: usize,
        take: bool,
        closure: impl FnOnce(usize) -> std::sync::Arc<BTreeSet<usize>>,
    ) -> Result<Option<FrontierBase>, OleanCheckError> {
        let Some(base) = self.base_of[index] else {
            return Ok(None);
        };
        self.users[base] =
            self.users[base]
                .checked_sub(1)
                .ok_or(OleanCheckError::InternalInvariant {
                    detail: "a frontier base engine lost more users than it had",
                })?;
        let engine = if take {
            Some(
                self.engines[base]
                    .clone()
                    .ok_or(OleanCheckError::InternalInvariant {
                        detail: "a dispatched module's base engine was not kept",
                    })?,
            )
        } else {
            None
        };
        if self.users[base] == 0 {
            self.engines[base] = None;
        }
        Ok(engine.map(|engine| FrontierBase {
            engine,
            closure: closure(base),
        }))
    }
}

/// One module of a scheduled set whose check completed, with what the serial result
/// keeps of it.
pub struct ScheduledOleanModule {
    pub module: std::sync::Arc<FrontierAccepted>,
    pub decoded: DecodedOlean,
    pub declarations: Vec<OleanCheckedDeclaration>,
    /// For each of `decoded.constants`, the digest the module's own engine held
    /// under that name after its check.
    pub closure_digests: Vec<Option<fln_hash::domain::Digest>>,
    /// Per-constant independent-checker projection entries, or `None` when the
    /// scheduler shed retained checker projections under host memory pressure.
    pub checker_entries: Option<BTreeMap<Name, Result<Option<CheckerConstantEntry>, &'static str>>>,
}

/// The rows the serial planner gives a module checked after `before`, the
/// environment of every module ahead of it in the serial order, built from the
/// agreements the module's own check against its closure issued. Names the serial
/// planner finds present carry the grounds it records for them; a repeat it would
/// recheck under a scratch name carries the agreement issued for this module's copy.
pub fn serial_olean_rows(
    before: &Environment,
    decoded: &DecodedOlean,
    own: Vec<OleanCheckedDeclaration>,
    limits: OleanCheckLimits,
) -> Result<Vec<OleanCheckedDeclaration>, OleanCheckError> {
    let plan = plan_olean_declarations(before, &decoded.constants, limits)?;
    let agreements: BTreeMap<
        Name,
        (
            Option<CheckerAgreement>,
            Option<CheckerSelectionDecision>,
            bool,
        ),
    > = own
        .into_iter()
        .map(|row| {
            (
                row.name,
                (row.checker, row.policy_decision, row.k1_step_floor),
            )
        })
        .collect();
    let agreement = |name: &Name| {
        agreements
            .get(name)
            .copied()
            .ok_or(OleanCheckError::InternalInvariant {
                detail: "a serial row has no agreement from its module's own check",
            })
    };
    let mut rows = Vec::new();
    rows.try_reserve_exact(decoded.constants.len())
        .map_err(|_| OleanCheckError::AllocationFailure {
            resource: ".olean reassembled declaration records",
            requested: decoded.constants.len(),
        })?;
    for unit_index in &plan.order {
        let Some(unit) = plan.units.get(*unit_index) else {
            return Err(OleanCheckError::InternalInvariant {
                detail: "planned declaration unit is outside the unit table",
            });
        };
        for name in &unit.names {
            let (checker, policy_decision, k1_step_floor) = agreement(name)?;
            rows.push(OleanCheckedDeclaration {
                name: name.clone(),
                checker,
                policy_decision,
                k1_step_floor,
            });
        }
    }
    for (name, checker) in plan.already_present {
        rows.push(OleanCheckedDeclaration {
            name,
            checker: Some(checker),
            policy_decision: None,
            k1_step_floor: false,
        });
    }
    for repeat in plan.subsumed {
        let name = repeat.name().clone();
        let (checker, policy_decision, k1_step_floor) = match repeat {
            ConstantInfo::Thm(_) => agreement(&name)?,
            ConstantInfo::Axiom(_) => (
                Some(CheckerAgreement {
                    schema: "fln-checker/v1",
                    ground: CheckerAdmissionGround::AxiomPreamble,
                }),
                None,
                false,
            ),
            _ => {
                return Err(OleanCheckError::InternalInvariant {
                    detail: "only theorems and axioms can subsume an admitted repeat",
                });
            }
        };
        rows.push(OleanCheckedDeclaration {
            name,
            checker,
            policy_decision,
            k1_step_floor,
        });
    }
    if rows.len() != decoded.constants.len() {
        return Err(OleanCheckError::InternalInvariant {
            detail: "reassembled declaration count differs from the decoded declaration table",
        });
    }
    Ok(rows)
}

/// Add one admitted constant to an import closure under the serial planner's
/// rule for a repeated name: an identical copy is already there, a copy that
/// subsumes or is subsumed by the present one keeps the present one, and any
/// other pair cannot be imported together.
pub fn merge_frontier_entry(
    environment: Environment,
    entry: &EnvironmentEntry,
) -> Result<Environment, OleanCheckError> {
    let name = entry.declaration().name();
    let Some(present) = environment.entry(name) else {
        return environment.with_entry(entry.clone()).map_err(|_| {
            OleanCheckError::InternalInvariant {
                detail: "an absent frontier constant could not be added",
            }
        });
    };
    if present.digest() == entry.digest() {
        return Ok(environment);
    }
    let lookup = |name: &Name| environment.find(name);
    if olean_imports::subsumes_info(&lookup, present.declaration(), entry.declaration())
        || olean_imports::subsumes_info(&lookup, entry.declaration(), present.declaration())
    {
        return Ok(environment);
    }
    Err(OleanCheckError::DuplicateDeclaration { name: name.clone() })
}

/// Atomic result of checking a closed set of named `.olean` modules.
#[derive(Debug)]
pub struct CheckedOleanSet<E = Admitted> {
    pub engine: E,
    pub base_logical_root: LogicalRoot,
    pub result_logical_root: LogicalRoot,
    pub modules: Vec<CheckedOleanModule>,
}

impl<E> CheckedOleanSet<E> {
    /// The same result around another representation of its successor engine.
    pub fn map_engine<F>(self, map: impl FnOnce(E) -> F) -> CheckedOleanSet<F> {
        CheckedOleanSet {
            engine: map(self.engine),
            base_logical_root: self.base_logical_root,
            result_logical_root: self.result_logical_root,
            modules: self.modules,
        }
    }

    /// Deterministic verification-policy summary across every module in this set.
    pub fn policy_summary(&self, policy: VerificationPolicy) -> CheckerPolicySummary {
        let summaries: Vec<CheckerPolicySummary> = self
            .modules
            .iter()
            .map(|module| module.policy_summary(policy))
            .collect();
        CheckerPolicySummary::merge(policy, &summaries)
    }
}

/// Typed non-success from the `.olean` declaration-checking doors.
///
/// This production slice handles closed import sets and reconstructs complete
/// non-safe mutual definition envelopes, the fixed quotient initializer, and
/// safe bounded nonrecursive `Type` inductive units as authority transitions. Other
/// inductive shapes remain explicit checker non-answers rather than silently
/// entering trusted context. Safe definitions, theorems, and opaques retain
/// their multi-name metadata and check individually inside the atomic artifact
/// batch when their actual dependency graph is acyclic. Environment extensions
/// are decoded and counted by [`DecodedOlean`] but are not interpreted by this
/// declaration-only operation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OleanCheckError {
    Decode(OleanDecodeError),
    EmptyModuleSet,
    ModuleLimit {
        observed: usize,
        limit: usize,
    },
    TotalBytesLimit {
        observed: usize,
        limit: usize,
    },
    MissingCompanionParts {
        module: Option<Name>,
        missing_server: bool,
        missing_private: bool,
    },
    ImportsRequireResolver {
        imports: Vec<Name>,
    },
    DuplicateModule {
        module: Name,
    },
    ModuleDecode {
        module: Name,
        error: OleanDecodeError,
    },
    MissingModuleImports {
        module: Name,
        imports: Vec<Name>,
    },
    ModuleImportCycle {
        modules: Vec<Name>,
    },
    InternalInvariant {
        detail: &'static str,
    },
    DeclarationLimit {
        observed: usize,
        limit: usize,
    },
    DependencyPresentationLimit {
        observed: usize,
        limit: usize,
    },
    AllocationFailure {
        resource: &'static str,
        requested: usize,
    },
    /// The host refused an allocation, and its handler unwound instead of
    /// aborting ([`install_host_allocation_failure_hook`]). `requested` is in
    /// bytes, where [`OleanCheckError::AllocationFailure`] counts entries.
    HostMemory {
        requested: usize,
    },
    DuplicateDeclaration {
        name: Name,
    },
    /// Two modules of one closed set decode to declarations sharing a name
    /// where neither subsumes the other.
    ///
    /// Re-generated equation and congruence lemmas legitimately repeat a name
    /// across modules, so a name collision alone is not a fault, and neither
    /// is a repeat the Reference's import accepts (`subsumesInfo`). A
    /// collision neither side subsumes is: the set has no single coherent
    /// meaning for that name, and admitting it in dependency order would let
    /// whichever module sorted first silently win while the other was rejected
    /// as already-declared — a kernel-shaped complaint about what is really a
    /// property of the input set.
    ConflictingModuleDeclaration {
        name: Name,
        first_module: Name,
        second_module: Name,
    },
    UnsupportedDeclaration {
        name: Name,
        kind: &'static str,
    },
    MutualEnvelopeUnsupported {
        name: Name,
        members: Vec<Name>,
    },
    InductiveEnvelopeUnsupported {
        name: Name,
        members: Vec<Name>,
    },
    QuotientEnvelopeUnsupported {
        names: Vec<Name>,
    },
    MissingConstants {
        declaration: Name,
        names: Vec<Name>,
    },
    DependencyCycle {
        declarations: Vec<Name>,
    },
    /// The independent checker's own reading of the artifact differs from the
    /// primary decode for a declaration no council reviews: one already present,
    /// or an axiom repeat, each reported checked because the primary decode
    /// equals one already admitted (bead `franken_lean-z8j.1.14`). One of the two
    /// decoders is wrong, so the module is not checked; it is the same objection
    /// a council seat raises for a declaration it does review.
    IndependentReadingDiffers {
        name: Name,
        detail: String,
    },
    Admission(EngineAdmissionError),
}

impl fmt::Display for OleanCheckError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Decode(error) => error.fmt(formatter),
            Self::EmptyModuleSet => write!(formatter, ".olean module set must not be empty"),
            Self::ModuleLimit { observed, limit } => write!(
                formatter,
                ".olean set contains {observed} modules; planning limit is {limit}"
            ),
            Self::TotalBytesLimit { observed, limit } => write!(
                formatter,
                ".olean set contains {observed} bytes; aggregate limit is {limit}"
            ),
            Self::MissingCompanionParts {
                module,
                missing_server,
                missing_private,
            } => {
                let subject = module.as_ref().map_or_else(
                    || "module-system .olean artifact".to_owned(),
                    |name| format!("module `{}`", name.to_display_string()),
                );
                let missing = match (*missing_server, *missing_private) {
                    (true, true) => ".olean.server and .olean.private",
                    (true, false) => ".olean.server",
                    (false, true) => ".olean.private",
                    (false, false) => "no companion parts",
                };
                write!(formatter, "{subject} is missing {missing}")
            }
            Self::ImportsRequireResolver { imports } => write!(
                formatter,
                "standalone declaration checking cannot resolve imports: {}",
                display_names(imports)
            ),
            Self::DuplicateModule { module } => write!(
                formatter,
                ".olean set repeats module `{}`",
                module.to_display_string()
            ),
            Self::ModuleDecode { module, error } => write!(
                formatter,
                "module `{}` failed to decode: {error}",
                module.to_display_string()
            ),
            Self::MissingModuleImports { module, imports } => write!(
                formatter,
                "module `{}` imports modules absent from the closed set: {}",
                module.to_display_string(),
                display_names(imports)
            ),
            Self::ModuleImportCycle { modules } => write!(
                formatter,
                "module import graph contains a cycle: {}",
                display_names(modules)
            ),
            Self::InternalInvariant { detail } => {
                write!(
                    formatter,
                    "internal .olean checking invariant failed: {detail}"
                )
            }
            Self::DeclarationLimit { observed, limit } => write!(
                formatter,
                ".olean contains {observed} declarations; planning limit is {limit}"
            ),
            Self::DependencyPresentationLimit { observed, limit } => write!(
                formatter,
                ".olean dependency walk reached {observed} expression presentations; limit is {limit}"
            ),
            Self::AllocationFailure {
                resource,
                requested,
            } => write!(
                formatter,
                "could not reserve {requested} entries for {resource}"
            ),
            Self::HostMemory { requested } => write!(
                formatter,
                "the host refused an allocation of {requested} bytes"
            ),
            Self::DuplicateDeclaration { name } => write!(
                formatter,
                ".olean repeats declaration `{}`",
                name.to_display_string()
            ),
            Self::ConflictingModuleDeclaration {
                name,
                first_module,
                second_module,
            } => write!(
                formatter,
                "modules `{}` and `{}` decode to different declarations both named `{}`",
                first_module.to_display_string(),
                second_module.to_display_string(),
                name.to_display_string()
            ),
            Self::UnsupportedDeclaration { name, kind } => write!(
                formatter,
                "cannot check {kind} `{}` through the independent-checker facade yet",
                name.to_display_string()
            ),
            Self::MutualEnvelopeUnsupported { name, members } => write!(
                formatter,
                "cannot reconstruct the mutual declaration envelope for `{}` with members {}",
                name.to_display_string(),
                display_names(members)
            ),
            Self::InductiveEnvelopeUnsupported { name, members } => write!(
                formatter,
                "cannot reconstruct the inductive declaration envelope for `{}` from {}",
                name.to_display_string(),
                display_names(members)
            ),
            Self::QuotientEnvelopeUnsupported { names } => write!(
                formatter,
                "cannot reconstruct the four-row quotient initialization envelope from {}",
                display_names(names)
            ),
            Self::MissingConstants { declaration, names } => write!(
                formatter,
                "declaration `{}` references constants absent from the base environment and artifact: {}",
                declaration.to_display_string(),
                display_names(names)
            ),
            Self::DependencyCycle { declarations } => write!(
                formatter,
                "cannot reconstruct declaration units for dependency cycle: {}",
                display_names(declarations)
            ),
            Self::IndependentReadingDiffers { name, detail } => write!(
                formatter,
                "the independent checker's reading of `{}` is not the primary decode's: {detail}",
                name.to_display_string()
            ),
            Self::Admission(error) => error.fmt(formatter),
        }
    }
}

impl std::error::Error for OleanCheckError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Decode(error) => Some(error),
            Self::ModuleDecode { error, .. } => Some(error),
            Self::Admission(error) => Some(error),
            _ => None,
        }
    }
}

impl From<OleanDecodeError> for OleanCheckError {
    fn from(error: OleanDecodeError) -> Self {
        Self::Decode(error)
    }
}

pub fn display_names(names: &[Name]) -> String {
    names
        .iter()
        .map(Name::to_display_string)
        .collect::<Vec<_>>()
        .join(", ")
}

pub fn checked_olean_declaration(info: &ConstantInfo) -> Result<Declaration, OleanCheckError> {
    let name = info.name().clone();
    match info {
        ConstantInfo::Axiom(value) => Ok(Declaration::Axiom(value.clone())),
        ConstantInfo::Defn(value) => Ok(Declaration::Defn(value.clone())),
        ConstantInfo::Thm(value) => Ok(Declaration::Thm(value.clone())),
        ConstantInfo::Opaque(value) => Ok(Declaration::Opaque(value.clone())),
        ConstantInfo::Quot(_)
        | ConstantInfo::Induct(_)
        | ConstantInfo::Ctor(_)
        | ConstantInfo::Rec(_) => Err(OleanCheckError::UnsupportedDeclaration {
            name,
            kind: info.kind_name(),
        }),
    }
}

#[derive(Debug, Clone)]
pub struct OleanDeclarationUnit {
    pub constant_indices: Vec<usize>,
    pub names: Vec<Name>,
    pub declaration: Declaration,
}

#[derive(Debug)]
pub struct OleanDeclarationPlan {
    pub units: Vec<OleanDeclarationUnit>,
    pub order: Vec<usize>,
    /// Exact topological dependency waves over positions in `order`: every
    /// unit in `waves[w]` depends only on units in earlier waves `< w`, and
    /// positions inside each wave are strictly increasing `order` indices.
    pub waves: Vec<Vec<usize>>,
    /// Per-`order_pos` intra-module dependency counts and dependent lists for
    /// zero-barrier dynamic DAG execution.
    pub order_in_degree: Vec<usize>,
    pub order_dependents: Vec<Vec<usize>>,
    pub already_present: Vec<(Name, CheckerAgreement)>,
    /// Non-identical repeats of an admitted name that the Reference's import
    /// accepts (`subsumesInfo`); their own bodies still need a check.
    pub subsumed: Vec<ConstantInfo>,
}

fn unsupported_mutual_envelope(value: &DefinitionVal) -> OleanCheckError {
    OleanCheckError::MutualEnvelopeUnsupported {
        name: value.base.name.clone(),
        members: value.all.clone(),
    }
}

fn unsupported_inductive_envelope(name: &Name, members: Vec<Name>) -> OleanCheckError {
    OleanCheckError::InductiveEnvelopeUnsupported {
        name: name.clone(),
        members,
    }
}

fn quotient_initialization_names() -> [Name; 4] {
    [
        Name::from_components(["Quot"]),
        Name::from_components(["Quot", "mk"]),
        Name::from_components(["Quot", "lift"]),
        Name::from_components(["Quot", "ind"]),
    ]
}

fn unsupported_quotient_envelope(constants: &[ConstantInfo]) -> OleanCheckError {
    OleanCheckError::QuotientEnvelopeUnsupported {
        names: constants
            .iter()
            .filter(|constant| matches!(constant, ConstantInfo::Quot(_)))
            .map(|constant| constant.name().clone())
            .collect(),
    }
}

fn build_olean_declaration_units(
    constants: &[ConstantInfo],
    owners: &BTreeMap<Name, usize>,
) -> Result<(Vec<OleanDeclarationUnit>, Vec<usize>), OleanCheckError> {
    let mut units = Vec::new();
    units
        .try_reserve_exact(constants.len())
        .map_err(|_| OleanCheckError::AllocationFailure {
            resource: ".olean declaration units",
            requested: constants.len(),
        })?;
    let mut constant_units = vec![usize::MAX; constants.len()];

    for (index, info) in constants.iter().enumerate() {
        if constant_units[index] != usize::MAX {
            continue;
        }
        if let ConstantInfo::Induct(inductive) = info {
            if inductive.all.first() != Some(&inductive.base.name) {
                continue;
            }
            let mut member_indices = Vec::new();
            let mut members = Vec::new();
            let mut unique = BTreeSet::new();
            for type_name in &inductive.all {
                if !unique.insert(type_name.clone()) {
                    return Err(unsupported_inductive_envelope(
                        &inductive.base.name,
                        inductive.all.clone(),
                    ));
                }
                let Some(&type_index) = owners.get(type_name) else {
                    return Err(unsupported_inductive_envelope(
                        &inductive.base.name,
                        inductive.all.clone(),
                    ));
                };
                let Some(ConstantInfo::Induct(member)) = constants.get(type_index) else {
                    return Err(unsupported_inductive_envelope(
                        &inductive.base.name,
                        inductive.all.clone(),
                    ));
                };
                if member.all != inductive.all || constant_units[type_index] != usize::MAX {
                    return Err(unsupported_inductive_envelope(
                        &inductive.base.name,
                        inductive.all.clone(),
                    ));
                }
                member_indices.push(type_index);
                members.push(member.base.name.clone());
                for (ctor_index, ctor_name) in member.ctors.iter().enumerate() {
                    let Some(&constant_index) = owners.get(ctor_name) else {
                        return Err(unsupported_inductive_envelope(
                            &inductive.base.name,
                            inductive.all.clone(),
                        ));
                    };
                    let Some(ConstantInfo::Ctor(constructor)) = constants.get(constant_index)
                    else {
                        return Err(unsupported_inductive_envelope(
                            &inductive.base.name,
                            inductive.all.clone(),
                        ));
                    };
                    if constructor.induct != member.base.name
                        || usize::try_from(constructor.cidx).ok() != Some(ctor_index)
                        || constant_units[constant_index] != usize::MAX
                    {
                        return Err(unsupported_inductive_envelope(
                            &inductive.base.name,
                            inductive.all.clone(),
                        ));
                    }
                    member_indices.push(constant_index);
                    members.push(constructor.base.name.clone());
                }
            }
            for (constant_index, candidate) in constants.iter().enumerate() {
                let ConstantInfo::Rec(recursor) = candidate else {
                    continue;
                };
                if recursor.all.first() == Some(&inductive.base.name) {
                    if constant_units[constant_index] != usize::MAX {
                        return Err(unsupported_inductive_envelope(
                            &inductive.base.name,
                            inductive.all.clone(),
                        ));
                    }
                    member_indices.push(constant_index);
                    members.push(recursor.base.name.clone());
                }
            }
            let mut types = Vec::new();
            let mut constructors = Vec::new();
            let mut recursors = Vec::new();
            for member_index in &member_indices {
                match &constants[*member_index] {
                    ConstantInfo::Induct(value) => types.push(value.clone()),
                    ConstantInfo::Ctor(value) => constructors.push(value.clone()),
                    ConstantInfo::Rec(value) => recursors.push(value.clone()),
                    _ => {
                        return Err(OleanCheckError::InternalInvariant {
                            detail: "inductive unit contains a non-inductive row",
                        });
                    }
                }
            }
            let unit = units.len();
            for member_index in &member_indices {
                constant_units[*member_index] = unit;
            }
            units.push(OleanDeclarationUnit {
                constant_indices: member_indices,
                names: members,
                declaration: Declaration::Inductive(fln_kernel::InductiveBlock {
                    types,
                    ctors: constructors,
                    recursors,
                }),
            });
            continue;
        }
        if matches!(info, ConstantInfo::Ctor(_) | ConstantInfo::Rec(_)) {
            continue;
        }
        if matches!(info, ConstantInfo::Quot(_)) {
            let names = quotient_initialization_names();
            let mut member_indices = Vec::new();
            member_indices.try_reserve_exact(names.len()).map_err(|_| {
                OleanCheckError::AllocationFailure {
                    resource: ".olean quotient member indices",
                    requested: names.len(),
                }
            })?;
            let mut members = Vec::new();
            members.try_reserve_exact(names.len()).map_err(|_| {
                OleanCheckError::AllocationFailure {
                    resource: ".olean quotient declarations",
                    requested: names.len(),
                }
            })?;
            for name in &names {
                let Some(&member_index) = owners.get(name) else {
                    return Err(unsupported_quotient_envelope(constants));
                };
                if constant_units[member_index] != usize::MAX {
                    return Err(unsupported_quotient_envelope(constants));
                }
                let Some(ConstantInfo::Quot(member)) = constants.get(member_index) else {
                    return Err(unsupported_quotient_envelope(constants));
                };
                member_indices.push(member_index);
                members.push(member.clone());
            }
            if !names.contains(info.name()) {
                return Err(unsupported_quotient_envelope(constants));
            }
            let unit = units.len();
            for member_index in &member_indices {
                constant_units[*member_index] = unit;
            }
            units.push(OleanDeclarationUnit {
                constant_indices: member_indices,
                names: names.to_vec(),
                declaration: Declaration::Quotient(members),
            });
            continue;
        }
        let ConstantInfo::Defn(definition) = info else {
            let declaration = checked_olean_declaration(info)?;
            let unit = units.len();
            constant_units[index] = unit;
            units.push(OleanDeclarationUnit {
                constant_indices: vec![index],
                names: vec![info.name().clone()],
                declaration,
            });
            continue;
        };
        // Lean adds every partial definition as a `mutualDefnDecl`, a singleton
        // included, and the pin's `add_definition` would refuse a partial one that
        // recurses (fln-tio5). So a partial definition is presented as the mutual
        // unit it was admitted as; a singleton unsafe one keeps `add_definition`'s
        // unsafe branch, which accepts the same recursion.
        let singleton_definition = definition.all.is_empty()
            || (definition.all.len() == 1 && definition.safety != DefinitionSafety::Partial);
        if singleton_definition || definition.safety == DefinitionSafety::Safe {
            let declaration = checked_olean_declaration(info)?;
            let unit = units.len();
            constant_units[index] = unit;
            units.push(OleanDeclarationUnit {
                constant_indices: vec![index],
                names: vec![info.name().clone()],
                declaration,
            });
            continue;
        }
        // Mathlib's `compile_inductive` (Mathlib/Util/CompileInductive.lean)
        // builds each compiled recursor as `{ rv with name, value, .. }`, so its
        // `all` is the recursor's inductive block (`[List]`), not the
        // definitions it was admitted with. The pin's `add_mutual` never reads
        // `all`. A definition whose `all` does not name it is grouped with every
        // non-safe definition of the same safety sharing that `all`: the one
        // `mutualDefnDecl` that built them.
        if !definition.all.contains(&definition.base.name) {
            let mut member_indices = Vec::new();
            let mut members = Vec::new();
            for (candidate_index, candidate) in constants.iter().enumerate() {
                let ConstantInfo::Defn(candidate) = candidate else {
                    continue;
                };
                if candidate.safety == definition.safety
                    && candidate.all == definition.all
                    && !candidate.all.contains(&candidate.base.name)
                    && constant_units[candidate_index] == usize::MAX
                {
                    member_indices.push(candidate_index);
                    members.push(candidate.clone());
                }
            }
            let unit = units.len();
            for member_index in &member_indices {
                constant_units[*member_index] = unit;
            }
            units.push(OleanDeclarationUnit {
                constant_indices: member_indices,
                names: members
                    .iter()
                    .map(|member| member.base.name.clone())
                    .collect(),
                declaration: Declaration::Mutual(members),
            });
            continue;
        }
        let mut member_indices = Vec::new();
        member_indices
            .try_reserve_exact(definition.all.len())
            .map_err(|_| OleanCheckError::AllocationFailure {
                resource: ".olean mutual member indices",
                requested: definition.all.len(),
            })?;
        let mut members = Vec::new();
        members
            .try_reserve_exact(definition.all.len())
            .map_err(|_| OleanCheckError::AllocationFailure {
                resource: ".olean mutual definitions",
                requested: definition.all.len(),
            })?;
        let mut unique = BTreeSet::new();
        for name in &definition.all {
            if !unique.insert(name.clone()) {
                return Err(unsupported_mutual_envelope(definition));
            }
            let Some(&member_index) = owners.get(name) else {
                return Err(unsupported_mutual_envelope(definition));
            };
            if constant_units[member_index] != usize::MAX {
                return Err(unsupported_mutual_envelope(definition));
            }
            let Some(ConstantInfo::Defn(member)) = constants.get(member_index) else {
                return Err(unsupported_mutual_envelope(definition));
            };
            if member.safety == DefinitionSafety::Safe || member.all != definition.all {
                return Err(unsupported_mutual_envelope(definition));
            }
            member_indices.push(member_index);
            members.push(member.clone());
        }
        if !unique.contains(&definition.base.name) {
            return Err(unsupported_mutual_envelope(definition));
        }

        let unit = units.len();
        for member_index in &member_indices {
            constant_units[*member_index] = unit;
        }
        units.push(OleanDeclarationUnit {
            constant_indices: member_indices,
            names: definition.all.clone(),
            declaration: Declaration::Mutual(members),
        });
    }

    if let Some((index, _)) = constant_units
        .iter()
        .enumerate()
        .find(|(_, unit)| **unit == usize::MAX)
    {
        let name = constants[index].name();
        let members = match &constants[index] {
            ConstantInfo::Induct(value) => value.all.clone(),
            ConstantInfo::Ctor(value) => vec![value.induct.clone(), value.base.name.clone()],
            ConstantInfo::Rec(value) => value.all.clone(),
            _ => Vec::new(),
        };
        return Err(unsupported_inductive_envelope(name, members));
    }
    Ok((units, constant_units))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstantReferenceCollectionError {
    PresentationLimit { observed: usize, limit: usize },
    AllocationFailure { requested: usize },
}

/// Collect the constants `expression` names. A decoded term is a DAG whose
/// subterms are shared, so each distinct node is presented once: walked as a
/// tree, `blastDivSubtractShift_decl_eq` alone presents 69,111,656 nodes over
/// 1,719 distinct ones (bead fln-32rr).
pub fn collect_constant_references(
    expression: &Expr,
    names: &mut BTreeSet<Name>,
    presentations: &mut usize,
    limit: usize,
) -> Result<(), ConstantReferenceCollectionError> {
    use fln_core::expr::ExprNode;

    let mut pending = Vec::new();
    pending
        .try_reserve(1)
        .map_err(|_| ConstantReferenceCollectionError::AllocationFailure { requested: 1 })?;
    pending.push(expression);
    let mut seen = FastSet::<*const ExprNode>::default();
    while let Some(expression) = pending.pop() {
        seen.try_reserve(1)
            .map_err(|_| ConstantReferenceCollectionError::AllocationFailure {
                requested: seen.len().saturating_add(1),
            })?;
        if !seen.insert(std::ptr::from_ref(expression.node())) {
            continue;
        }
        *presentations = presentations.saturating_add(1);
        if *presentations > limit {
            return Err(ConstantReferenceCollectionError::PresentationLimit {
                observed: *presentations,
                limit,
            });
        }
        match expression.node() {
            ExprNode::Const { name, .. } => {
                names.insert(name.clone());
            }
            ExprNode::App { f, a } => {
                pending.try_reserve(2).map_err(|_| {
                    ConstantReferenceCollectionError::AllocationFailure {
                        requested: pending.len().saturating_add(2),
                    }
                })?;
                pending.push(a);
                pending.push(f);
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                pending.try_reserve(2).map_err(|_| {
                    ConstantReferenceCollectionError::AllocationFailure {
                        requested: pending.len().saturating_add(2),
                    }
                })?;
                pending.push(body);
                pending.push(binder_type);
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                pending.try_reserve(3).map_err(|_| {
                    ConstantReferenceCollectionError::AllocationFailure {
                        requested: pending.len().saturating_add(3),
                    }
                })?;
                pending.push(body);
                pending.push(value);
                pending.push(type_);
            }
            ExprNode::MData { expr, .. } => pending.push(expr),
            ExprNode::Proj {
                struct_name, expr, ..
            } => {
                names.insert(struct_name.clone());
                pending.push(expr);
            }
            ExprNode::BVar { .. }
            | ExprNode::FVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Lit { .. } => {}
        }
    }
    Ok(())
}

fn collect_olean_dependencies(
    expression: &Expr,
    names: &mut BTreeSet<Name>,
    presentations: &mut usize,
    limit: usize,
) -> Result<(), OleanCheckError> {
    collect_constant_references(expression, names, presentations, limit).map_err(
        |error| match error {
            ConstantReferenceCollectionError::PresentationLimit { observed, limit } => {
                OleanCheckError::DependencyPresentationLimit { observed, limit }
            }
            ConstantReferenceCollectionError::AllocationFailure { requested } => {
                OleanCheckError::AllocationFailure {
                    resource: ".olean dependency worklist",
                    requested,
                }
            }
        },
    )
}

fn olean_dependencies(
    info: &ConstantInfo,
    presentations: &mut usize,
    limit: usize,
) -> Result<BTreeSet<Name>, OleanCheckError> {
    let mut names = BTreeSet::new();
    collect_olean_dependencies(&info.constant_val().type_, &mut names, presentations, limit)?;
    match info {
        ConstantInfo::Defn(value) => {
            collect_olean_dependencies(&value.value, &mut names, presentations, limit)?
        }
        ConstantInfo::Thm(value) => {
            collect_olean_dependencies(&value.value, &mut names, presentations, limit)?
        }
        ConstantInfo::Opaque(value) => {
            collect_olean_dependencies(&value.value, &mut names, presentations, limit)?
        }
        ConstantInfo::Axiom(_)
        | ConstantInfo::Quot(_)
        | ConstantInfo::Induct(_)
        | ConstantInfo::Ctor(_)
        | ConstantInfo::Rec(_) => {}
    }
    Ok(names)
}

/// Whole-set bounds for a closed `.olean` module set: non-empty, within the module and
/// byte limits, and no module named twice. Returns each module's input index by name.
fn olean_module_owners(
    modules: &[OleanModuleInput<'_>],
    limits: OleanCheckLimits,
) -> Result<BTreeMap<Name, usize>, OleanCheckError> {
    if modules.is_empty() {
        return Err(OleanCheckError::EmptyModuleSet);
    }
    if modules.len() > limits.max_modules {
        return Err(OleanCheckError::ModuleLimit {
            observed: modules.len(),
            limit: limits.max_modules,
        });
    }
    let mut total_bytes = 0_usize;
    let mut owners = BTreeMap::new();
    for (index, module) in modules.iter().enumerate() {
        for artifact in [
            Some(module.artifact),
            module.server_artifact,
            module.private_artifact,
        ]
        .into_iter()
        .flatten()
        {
            total_bytes = total_bytes.checked_add(artifact.len()).ok_or(
                OleanCheckError::TotalBytesLimit {
                    observed: usize::MAX,
                    limit: limits.max_total_bytes,
                },
            )?;
        }
        if total_bytes > limits.max_total_bytes {
            return Err(OleanCheckError::TotalBytesLimit {
                observed: total_bytes,
                limit: limits.max_total_bytes,
            });
        }
        if owners.insert(module.name.clone(), index).is_some() {
            return Err(OleanCheckError::DuplicateModule {
                module: module.name.clone(),
            });
        }
    }
    Ok(owners)
}

/// Decode one module of a closed set, requiring the server and private parts exactly
/// when the artifact is a module-system `.olean`.
pub fn decode_olean_module_input(
    module: &OleanModuleInput<'_>,
    limits: OleanCheckLimits,
) -> Result<DecodedOlean, OleanCheckError> {
    decode_olean_module_input_with(module, limits, CheckerReading::Read)
}

pub struct OleanModuleDecode {
    pub result: Result<DecodedOlean, OleanCheckError>,
    pub memory_retry: Option<OleanDecodeMemoryRetry>,
}

struct TimedOleanDecode {
    result: Result<DecodedOlean, OleanCheckError>,
    elapsed: std::time::Duration,
}

fn guarded_olean_decode(
    decode: impl FnOnce() -> Result<DecodedOlean, OleanCheckError>,
) -> TimedOleanDecode {
    let started = std::time::Instant::now();
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(decode))
        .unwrap_or_else(|payload| Err(olean_unwound(payload, "an .olean module decode panicked")));
    TimedOleanDecode {
        result,
        elapsed: started.elapsed(),
    }
}

/// Decode every module of a set, initially `jobs.threads` at once, each result
/// at its module's input index. The first host-memory refusal closes parallel
/// dispatch. After those workers exit, retry each memory-refused decode that
/// overlapped another once, then decode any unstarted modules one at a time.
///
/// This ends the parallel workers and releases transient decoding state.
/// Successful sibling artifacts remain, so it does not promise the memory
/// footprint of a fresh serial run. Explicit budgets and artifact errors are
/// never retried. The outer `Err` denotes orchestration failure; module errors
/// stay at their input index.
fn decode_olean_module_inputs(
    modules: &[OleanModuleInput<'_>],
    limits: OleanCheckLimits,
    reading: CheckerReading,
    jobs: OleanFrontierJobs,
) -> Result<Vec<OleanModuleDecode>, OleanCheckError> {
    decode_olean_module_inputs_using(modules.len(), jobs, &|index| {
        decode_olean_module_input_with(&modules[index], limits, reading)
    })
}

/// Keep fault injection at the decoder boundary, so tests exercise the same
/// dispatch, unwinding, retry and collection paths as real artifact reads.
pub fn decode_olean_module_inputs_using(
    count: usize,
    jobs: OleanFrontierJobs,
    decode: &(dyn Fn(usize) -> Result<DecodedOlean, OleanCheckError> + Sync),
) -> Result<Vec<OleanModuleDecode>, OleanCheckError> {
    let allocation = |_| OleanCheckError::AllocationFailure {
        resource: ".olean decoder work records",
        requested: count,
    };
    let mut results = Vec::new();
    results.try_reserve_exact(count).map_err(allocation)?;
    let threads = jobs.threads.get().min(count);
    if threads <= 1 {
        for index in 0..count {
            results.push(OleanModuleDecode {
                result: guarded_olean_decode(|| decode(index)).result,
                memory_retry: None,
            });
        }
        return Ok(results);
    }
    /// The decoder is iterative; this only has to hold its ordinary frames.
    const MIN_DECODE_STACK_BYTES: usize = 8 << 20;
    let stack_bytes = jobs.worker_stack_bytes.max(MIN_DECODE_STACK_BYTES);
    struct Dispatch {
        next: usize,
        running: Vec<usize>,
        overlapped: Vec<bool>,
        completed: Vec<Option<TimedOleanDecode>>,
        memory_refused: bool,
    }
    let mut running = Vec::new();
    running.try_reserve_exact(threads).map_err(allocation)?;
    let mut overlapped = Vec::new();
    overlapped.try_reserve_exact(count).map_err(allocation)?;
    overlapped.resize(count, false);
    let mut completed = Vec::new();
    completed.try_reserve_exact(count).map_err(allocation)?;
    completed.resize_with(count, || None);
    let dispatch = std::sync::Mutex::new(Dispatch {
        next: 0,
        running,
        overlapped,
        completed,
        memory_refused: false,
    });
    let lock_failure = |_| OleanCheckError::InternalInvariant {
        detail: "the .olean decode dispatcher was poisoned",
    };
    std::thread::scope(|scope| -> Result<(), OleanCheckError> {
        let mut workers = Vec::new();
        workers.try_reserve_exact(threads).map_err(allocation)?;
        for worker in 0..threads {
            let dispatch = &dispatch;
            workers.push(
                std::thread::Builder::new()
                    .name(format!("fln-olean-decode-{worker}"))
                    .stack_size(stack_bytes)
                    .spawn_scoped(scope, move || -> Result<(), OleanCheckError> {
                        loop {
                            let index = {
                                let mut state = dispatch.lock().map_err(lock_failure)?;
                                if state.memory_refused || state.next == count {
                                    return Ok(());
                                }
                                let index = state.next;
                                state.next += 1;
                                if !state.running.is_empty() {
                                    state.overlapped[index] = true;
                                    // The earlier worker overlaps too, even if it
                                    // was alone when it first claimed its module.
                                    for at in 0..state.running.len() {
                                        let other = state.running[at];
                                        state.overlapped[other] = true;
                                    }
                                }
                                state.running.push(index);
                                index
                            };
                            let attempt = guarded_olean_decode(|| decode(index));
                            let mut state = dispatch.lock().map_err(lock_failure)?;
                            if attempt
                                .result
                                .as_ref()
                                .is_err_and(olean_host_memory_refusal)
                            {
                                // Claim and stop share this lock: no fresh job can
                                // slip into the parallel pool after this refusal.
                                state.memory_refused = true;
                            }
                            let at = state
                                .running
                                .iter()
                                .position(|active| *active == index)
                                .ok_or(OleanCheckError::InternalInvariant {
                                    detail: "a finished .olean decode was not running",
                                })?;
                            state.running.swap_remove(at);
                            state.completed[index] = Some(attempt);
                        }
                    })
                    .map_err(|_| OleanCheckError::InternalInvariant {
                        detail: "could not start an .olean decode worker thread",
                    })?,
            );
        }
        for worker in workers {
            worker.join().map_err(|payload| {
                olean_unwound(payload, "an .olean decode dispatcher worker panicked")
            })??;
        }
        Ok(())
    })?;
    let mut state = dispatch
        .into_inner()
        .map_err(|_| OleanCheckError::InternalInvariant {
            detail: "the .olean decode dispatcher was poisoned",
        })?;
    let needs_isolation = state.next < count
        || state.completed.iter().enumerate().any(|(index, attempt)| {
            state.overlapped[index]
                && attempt.as_ref().is_some_and(|attempt| {
                    attempt
                        .result
                        .as_ref()
                        .is_err_and(olean_host_memory_refusal)
                })
        });
    let finish = move || -> Result<Vec<OleanModuleDecode>, OleanCheckError> {
        for index in 0..count {
            let first = match state.completed[index].take() {
                Some(first) => first,
                None if index >= state.next => guarded_olean_decode(|| decode(index)),
                None => {
                    return Err(OleanCheckError::InternalInvariant {
                        detail: "an .olean decode worker left a claimed module undecoded",
                    });
                }
            };
            let (result, memory_retry) = match first.result {
                Err(error) if state.overlapped[index] && olean_host_memory_refusal(&error) => {
                    let retry = guarded_olean_decode(|| decode(index));
                    let memory_retry = OleanDecodeMemoryRetry {
                        first_error: error,
                        first_elapsed: first.elapsed,
                        retry_elapsed: retry.elapsed,
                        retry_result: retry.result.as_ref().map(|_| ()).map_err(Clone::clone),
                    };
                    (retry.result, Some(memory_retry))
                }
                result => (result, None),
            };
            results.push(OleanModuleDecode {
                result,
                memory_retry,
            });
        }
        Ok(results)
    };
    if !needs_isolation {
        return finish();
    }
    // The whole first pool has joined. Retrying on one new worker preserves the
    // original decoder stack allowance; the host may cache exited thread stacks.
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name("fln-olean-decode-isolated".to_owned())
            .stack_size(stack_bytes)
            .spawn_scoped(scope, finish)
            .map_err(|_| OleanCheckError::InternalInvariant {
                detail: "could not start an isolated .olean decode worker thread",
            })?
            .join()
            .map_err(|payload| {
                olean_unwound(payload, "an isolated .olean decode worker panicked")
            })?
    })
}

pub fn decode_olean_module_input_with(
    module: &OleanModuleInput<'_>,
    limits: OleanCheckLimits,
    reading: CheckerReading,
) -> Result<DecodedOlean, OleanCheckError> {
    match (module.server_artifact, module.private_artifact) {
        (Some(server), Some(private)) => decode_olean_module_artifacts_with(
            module.artifact,
            server,
            private,
            limits.decode,
            reading,
        ),
        (server, private) => {
            let decoded = decode_olean_artifact_with(module.artifact, limits.decode, reading);
            match decoded {
                Ok(decoded) if decoded.module.is_module => {
                    return Err(OleanCheckError::MissingCompanionParts {
                        module: Some(module.name.clone()),
                        missing_server: server.is_none(),
                        missing_private: private.is_none(),
                    });
                }
                Ok(_) if server.is_some() || private.is_some() => {
                    return Err(OleanCheckError::Decode(
                        OleanDecodeError::UnexpectedCompanionParts,
                    ));
                }
                other => other,
            }
        }
    }
    .map_err(|error| OleanCheckError::ModuleDecode {
        module: module.name.clone(),
        error,
    })
}

/// Raw byte length of one `.olean` input chain (exported + optional server/private).
fn olean_module_input_bytes(module: &OleanModuleInput<'_>) -> u64 {
    (module.artifact.len() as u64)
        .saturating_add(module.server_artifact.map_or(0, |part| part.len() as u64))
        .saturating_add(module.private_artifact.map_or(0, |part| part.len() as u64))
}

/// Read only the header and `ModuleData.imports` of one `.olean` input so a
/// streaming frontier run can construct the dependency graph without holding
/// every module's decoded declarations and checker readings in RAM up front.
///
/// Full validation (region walk, companion parts, declaration decode, and
/// `IndependentReading`) still runs on the worker before any declaration can
/// be admitted.
fn olean_module_input_imports(
    module: &OleanModuleInput<'_>,
    limits: OleanCheckLimits,
) -> Result<Vec<Name>, OleanCheckError> {
    let total_bytes = match (module.server_artifact, module.private_artifact) {
        (Some(server), Some(private)) => module
            .artifact
            .len()
            .checked_add(server.len())
            .and_then(|n| n.checked_add(private.len()))
            .ok_or_else(|| OleanCheckError::ModuleDecode {
                module: module.name.clone(),
                error: OleanDecodeError::ArtifactTooLarge {
                    bytes: usize::MAX,
                    limit: limits.decode.max_bytes,
                },
            })?,
        _ => module.artifact.len(),
    };
    if total_bytes > limits.decode.max_bytes {
        return Err(OleanCheckError::ModuleDecode {
            module: module.name.clone(),
            error: OleanDecodeError::ArtifactTooLarge {
                bytes: total_bytes,
                limit: limits.decode.max_bytes,
            },
        });
    }
    let (is_module, imports) =
        olean_module_header_info(module.artifact, limits.decode).map_err(|error| {
            OleanCheckError::ModuleDecode {
                module: module.name.clone(),
                error,
            }
        })?;
    match (is_module, module.server_artifact, module.private_artifact) {
        (true, Some(_), Some(_)) | (false, None, None) => Ok(imports),
        (true, server, private) => Err(OleanCheckError::MissingCompanionParts {
            module: Some(module.name.clone()),
            missing_server: server.is_none(),
            missing_private: private.is_none(),
        }),
        (false, Some(_), Some(_)) => Err(OleanCheckError::ModuleDecode {
            module: module.name.clone(),
            error: OleanDecodeError::UnexpectedCompanionParts,
        }),
        (false, _, _) => Err(OleanCheckError::Decode(
            OleanDecodeError::UnexpectedCompanionParts,
        )),
    }
}

pub fn plan_olean_declarations(
    base: &Environment,
    constants: &[ConstantInfo],
    limits: OleanCheckLimits,
) -> Result<OleanDeclarationPlan, OleanCheckError> {
    if constants.len() > limits.max_declarations {
        return Err(OleanCheckError::DeclarationLimit {
            observed: constants.len(),
            limit: limits.max_declarations,
        });
    }

    let mut seen_names = BTreeSet::new();
    let mut owners = BTreeMap::new();
    let mut already_present = Vec::new();
    let mut subsumed = Vec::new();
    let mut new_constants = Vec::new();

    for info in constants {
        if !seen_names.insert(info.name().clone()) {
            return Err(OleanCheckError::DuplicateDeclaration {
                name: info.name().clone(),
            });
        }

        if let Some(existing) = base.find(info.name()) {
            if *existing != *info {
                let lookup = |name: &Name| base.find(name);
                if olean_imports::subsumes_info(&lookup, existing, info)
                    || olean_imports::subsumes_info(&lookup, info, existing)
                {
                    subsumed.push(info.clone());
                    continue;
                }
                return Err(OleanCheckError::DuplicateDeclaration {
                    name: info.name().clone(),
                });
            }
            let ground = match info {
                ConstantInfo::Thm(_) | ConstantInfo::Defn(_) | ConstantInfo::Opaque(_) => {
                    CheckerAdmissionGround::BodyCheckedAgainstDeclaredType
                }
                ConstantInfo::Axiom(_) => CheckerAdmissionGround::AxiomPreamble,
                ConstantInfo::Quot(_) => CheckerAdmissionGround::QuotientPrimitiveChecked,
                ConstantInfo::Induct(_) | ConstantInfo::Ctor(_) | ConstantInfo::Rec(_) => {
                    CheckerAdmissionGround::InductiveNonrecursiveChecked
                }
            };
            already_present.push((
                info.name().clone(),
                CheckerAgreement {
                    schema: "fln-checker/v1",
                    ground,
                },
            ));
            continue;
        }

        owners.insert(info.name().clone(), new_constants.len());
        new_constants.push(info.clone());
    }

    let (units, constant_units) = build_olean_declaration_units(&new_constants, &owners)?;

    let mut remaining = vec![0_usize; units.len()];
    let mut dependents = vec![Vec::new(); units.len()];
    let mut presentations = 0_usize;
    for (unit_index, unit) in units.iter().enumerate() {
        let mut missing = BTreeSet::new();
        let mut dependencies = BTreeSet::new();
        for constant_index in &unit.constant_indices {
            let Some(info) = new_constants.get(*constant_index) else {
                return Err(OleanCheckError::InternalInvariant {
                    detail: "authority unit names a declaration outside the decoded table",
                });
            };
            for dependency in olean_dependencies(
                info,
                &mut presentations,
                limits.max_dependency_presentations,
            )? {
                match owners.get(&dependency).copied() {
                    Some(owner) => {
                        let Some(&dependency_unit) = constant_units.get(owner) else {
                            return Err(OleanCheckError::InternalInvariant {
                                detail: "declaration owner has no authority unit",
                            });
                        };
                        if dependency_unit != unit_index {
                            dependencies.insert(dependency_unit);
                        }
                    }
                    None if base.find(&dependency).is_some() => {}
                    None => {
                        missing.insert(dependency);
                    }
                }
            }
        }
        if !missing.is_empty() {
            return Err(OleanCheckError::MissingConstants {
                declaration: unit.names[0].clone(),
                names: missing.into_iter().collect(),
            });
        }
        remaining[unit_index] = dependencies.len();
        for dependency in dependencies {
            dependents[dependency].push(unit_index);
        }
    }

    let mut ready: BTreeSet<(Name, usize)> = units
        .iter()
        .enumerate()
        .filter(|(index, _)| remaining[*index] == 0)
        .map(|(index, unit)| {
            let key = unit
                .names
                .iter()
                .min()
                .cloned()
                .unwrap_or_else(Name::anonymous);
            (key, index)
        })
        .collect();
    let mut order = Vec::new();
    order
        .try_reserve_exact(units.len())
        .map_err(|_| OleanCheckError::AllocationFailure {
            resource: ".olean declaration order",
            requested: units.len(),
        })?;
    while let Some((_, index)) = ready.pop_first() {
        order.push(index);
        let Some(next) = dependents.get(index) else {
            return Err(OleanCheckError::InternalInvariant {
                detail: "declaration owner is outside the dependent table",
            });
        };
        for dependent in next {
            let Some(count) = remaining.get_mut(*dependent) else {
                return Err(OleanCheckError::InternalInvariant {
                    detail: "dependent declaration is outside the remaining table",
                });
            };
            *count = count
                .checked_sub(1)
                .ok_or(OleanCheckError::InternalInvariant {
                    detail: "declaration dependency count underflowed",
                })?;
            if *count == 0 {
                let Some(unit) = units.get(*dependent) else {
                    return Err(OleanCheckError::InternalInvariant {
                        detail: "ready dependent is outside the constant table",
                    });
                };
                let key = unit
                    .names
                    .iter()
                    .min()
                    .cloned()
                    .unwrap_or_else(Name::anonymous);
                ready.insert((key, *dependent));
            }
        }
    }
    if order.len() != units.len() {
        let declarations = units
            .iter()
            .enumerate()
            .filter(|(index, _)| remaining[*index] != 0)
            .flat_map(|(_, unit)| unit.names.iter().cloned())
            .collect();
        return Err(OleanCheckError::DependencyCycle { declarations });
    }
    let mut unit_to_order_pos = vec![0_usize; units.len()];
    for (order_pos, &unit_index) in order.iter().enumerate() {
        unit_to_order_pos[unit_index] = order_pos;
    }
    let mut order_in_degree = vec![0_usize; order.len()];
    let mut order_dependents: Vec<Vec<usize>> = vec![Vec::new(); order.len()];
    for (order_pos, &unit_index) in order.iter().enumerate() {
        let deps_out = &mut order_dependents[order_pos];
        deps_out.reserve(dependents[unit_index].len());
        for &dep_unit in &dependents[unit_index] {
            let dep_pos = unit_to_order_pos[dep_unit];
            deps_out.push(dep_pos);
            order_in_degree[dep_pos] += 1;
        }
    }
    let mut unit_level = vec![0_usize; units.len()];
    let mut max_level = 0_usize;
    for &unit_index in &order {
        let next_level = unit_level[unit_index].saturating_add(1);
        for &dependent in &dependents[unit_index] {
            if unit_level[dependent] < next_level {
                unit_level[dependent] = next_level;
                if next_level > max_level {
                    max_level = next_level;
                }
            }
        }
    }
    let mut waves: Vec<Vec<usize>> = if order.is_empty() {
        Vec::new()
    } else {
        vec![Vec::new(); max_level.saturating_add(1)]
    };
    for (order_pos, &unit_index) in order.iter().enumerate() {
        waves[unit_level[unit_index]].push(order_pos);
    }
    Ok(OleanDeclarationPlan {
        units,
        order,
        waves,
        order_in_degree,
        order_dependents,
        already_present,
        subsumed,
    })
}

/// Pluggable worker callbacks and host-memory meter for frontier scheduling.
#[derive(Clone, Copy)]
pub struct FrontierRunHooks<'a> {
    pub check: &'a (dyn Fn(FrontierJob) -> FrontierDone + Sync),
    pub decode: &'a (dyn Fn(usize) -> Result<DecodedOlean, OleanCheckError> + Sync),
    pub memory: &'a (dyn FrontierMemorySource + Sync),
}

/// Read-only observation of an accepted module before its decoded constants
/// are evicted. Calls can overlap and arrive out of order. Only the returned
/// frontier establishes whether every import closure completed successfully.
pub type FrontierAdmissionObserver<'a> =
    dyn Fn(&Name, &Environment, &DecodedOlean, &[OleanCheckedDeclaration]) + Sync + 'a;

#[derive(Default)]
struct FrontierWorkerContext<'a> {
    intra_budget: Option<&'a IntraModuleBudget>,
    projection_cache: Option<&'a CheckerProjectionCache>,
    observer: Option<&'a FrontierAdmissionObserver<'a>>,
}

#[derive(Clone, Copy)]
pub(crate) struct FrontierExecutionOptions {
    /// When true, Phase 0 parses only `.olean` headers/`ModuleData.imports` and
    /// workers decode each module on demand right before checking, avoiding
    /// holding every module's decoded constants and checker readings in RAM.
    pub decode_on_demand: bool,
    /// When false, skip building the final union `Admitted` engine and evict
    /// `accepted[m]` entries as soon as their last consumer settles.
    pub retain_union_engine: bool,
    /// When true alongside `!retain_union_engine`, keep `accepted[m]` for any
    /// module `m` in the transitive closure of a non-accepted Phase-1 module so
    /// Phase-2 provisional exploration can still construct its environment.
    pub retain_accepted_for_phase2: bool,
}

impl FrontierExecutionOptions {
    pub(crate) const UPFRONT_FULL: Self = Self {
        decode_on_demand: false,
        retain_union_engine: true,
        retain_accepted_for_phase2: true,
    };

    pub(crate) const STREAMING_ROWS: Self = Self {
        decode_on_demand: true,
        retain_union_engine: false,
        retain_accepted_for_phase2: false,
    };

    pub(crate) const STREAMING_PROVISIONAL_ROWS: Self = Self {
        decode_on_demand: true,
        retain_union_engine: false,
        retain_accepted_for_phase2: true,
    };
}

pub(crate) struct Phase1FrontierOutput<E = Admitted> {
    pub frontier: OleanFrontier<E>,
    pub order: Vec<usize>,
    pub position: Vec<usize>,
    pub dependencies: Vec<BTreeSet<usize>>,
    pub closures: Vec<ImportClosure>,
    pub accepted: Vec<Option<std::sync::Arc<FrontierAccepted>>>,
}

impl Admitted {
    /// Decode and atomically check every declaration in one standalone
    /// pinned-format `.olean`.
    ///
    /// The declaration array is not trusted to be dependency-ordered. This
    /// method reconstructs validated non-safe mutual definition units, derives
    /// a stable Kahn order from exact inter-unit constant references, then sends
    /// every unit through the same K1-plus-independent-checker council as
    /// [`Self::admit_declaration`]. Acyclic safe definitions, theorems, and
    /// opaques preserve multi-name metadata while remaining individual units.
    /// The artifact must be import-free:
    /// resolving module names to exact predecessor environments belongs to the
    /// module loader, and treating unresolved imports as axioms would violate
    /// the Oracle-Only and single-authority laws.
    ///
    /// A completed result means all decoded declarations were checked and the
    /// returned engine contains all of them. It does not mean environment
    /// extension payloads were interpreted or that K2/receipt/release gates
    /// were satisfied. Module-system artifacts are refused here because this
    /// convenience door has no companion-part arguments; use
    /// [`Self::check_olean_artifact_parts`] for those.
    pub fn check_olean_artifact(
        &self,
        artifact: &[u8],
        options: &KVMap,
        limits: OleanCheckLimits,
    ) -> Result<Outcome<CheckedOlean>, OleanCheckError> {
        self.check_olean_artifact_parts(artifact, None, None, options, limits)
    }

    /// Decode and atomically check one standalone or complete module-system
    /// pinned-format `.olean` artifact.
    ///
    /// Module-system inputs must provide both companion parts. Refusing an
    /// incomplete chain is load-bearing: checking only the exported part would
    /// turn stripped definitions into axioms and omit private auxiliaries.
    pub fn check_olean_artifact_parts(
        &self,
        artifact: &[u8],
        server_artifact: Option<&[u8]>,
        private_artifact: Option<&[u8]>,
        options: &KVMap,
        limits: OleanCheckLimits,
    ) -> Result<Outcome<CheckedOlean>, OleanCheckError> {
        let decoded = match (server_artifact, private_artifact) {
            (Some(server), Some(private)) => {
                decode_olean_module_artifacts(artifact, server, private, limits.decode)?
            }
            (server, private) => {
                let decoded = decode_olean_artifact(artifact, limits.decode)?;
                if decoded.module.is_module {
                    return Err(OleanCheckError::MissingCompanionParts {
                        module: None,
                        missing_server: server.is_none(),
                        missing_private: private.is_none(),
                    });
                }
                if server.is_some() || private.is_some() {
                    return Err(OleanCheckError::Decode(
                        OleanDecodeError::UnexpectedCompanionParts,
                    ));
                }
                decoded
            }
        };
        if !decoded.module.imports.is_empty() {
            return Err(OleanCheckError::ImportsRequireResolver {
                imports: decoded
                    .module
                    .imports
                    .iter()
                    .map(|import| import.module.clone())
                    .collect(),
            });
        }
        self.check_decoded_olean(decoded, options, limits)
    }

    /// Decode and atomically check a closed set of named `.olean` modules.
    ///
    /// Every direct import must name another input row. Modules are checked in
    /// a deterministic import-topological order; declarations within each
    /// module are independently dependency-sorted. Nothing from a missing
    /// import is synthesized, and no prefix engine is returned on a later
    /// failure or non-answer.
    pub fn check_olean_modules(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: OleanCheckLimits,
    ) -> Result<Outcome<CheckedOleanSet>, OleanCheckError> {
        self.check_olean_modules_scheduled(
            modules,
            options,
            limits,
            OleanFrontierJobs::SERIAL,
            None,
        )
    }

    fn host_memory_sheds_checker_projections() -> bool {
        let sample = HostProcessMemorySource.sample();
        sample
            .limit_bytes
            .is_some_and(|limit| sample.rss_bytes >= (limit / 10).saturating_mul(5))
    }

    /// Check a closed set of named `.olean` modules module by module, reporting a
    /// verdict for every one instead of stopping at the first failure.
    ///
    /// Modules are visited in the same deterministic import-topological order as
    /// [`Engine::check_olean_modules`]. A module whose artifact does not decode, whose
    /// imports are not all in the set, or which sits on an import cycle is `Failed`;
    /// a module any of whose imports lacks an accepted verdict is `Blocked` and is
    /// never checked. Only whole-set problems (an empty set, the module or byte limit,
    /// a module named twice) are returned as an error.
    pub fn check_olean_frontier(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: OleanCheckLimits,
    ) -> Result<OleanFrontier, OleanCheckError> {
        self.check_olean_frontier_observed(modules, options, limits, &mut |_| {})
    }

    /// [`Engine::check_olean_frontier`], reporting each [`OleanFrontierEvent`] as it
    /// happens, so a long lane always names the module in flight and a run stopped
    /// part-way still leaves the rows it had decided. The observer sees the rows in
    /// the order of the returned frontier and cannot change them.
    pub fn check_olean_frontier_observed(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: OleanCheckLimits,
        on_event: &mut dyn FnMut(OleanFrontierEvent<'_>),
    ) -> Result<OleanFrontier, OleanCheckError> {
        self.check_olean_frontier_scheduled(
            modules,
            options,
            limits,
            OleanFrontierJobs::SERIAL,
            on_event,
        )
    }

    /// [`Engine::check_olean_frontier_observed`] over `jobs.threads` modules at once.
    ///
    /// Each module is checked against the environment of exactly its own import
    /// closure: this engine's environment plus what every module of the closure
    /// admitted, merged in frontier order under the rule the serial planner applies
    /// to a repeated name. An identical copy is one constant; a copy that subsumes
    /// or is subsumed by the first keeps the first; any other pair is a
    /// `DuplicateDeclaration` for the importing module. The logical context does
    /// not depend on another module's completion order.
    /// A module refused host memory while other checks were in flight is retried
    /// once after those workers finish, under the same limits. Only that retry's
    /// verdict is settled; both attempts remain in its row. The retry does not
    /// raise budgets or assume any declaration. Other resource stops are final.
    /// The initial decode pass follows the same once-only retry rule, stops
    /// parallel dispatch at the first host-memory refusal and completes unstarted
    /// decodes serially. Its attempts are recorded separately from the council's.
    /// Retained artifacts and unrelated host memory remain; this is not a claim
    /// of resource-independent verdicts.
    /// `Decided` events arrive in row order; `Started` and `Retrying` events arrive
    /// as modules are dispatched, which above one thread is not row order.
    pub fn check_olean_frontier_scheduled(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: OleanCheckLimits,
        jobs: OleanFrontierJobs,
        on_event: &mut dyn FnMut(OleanFrontierEvent<'_>),
    ) -> Result<OleanFrontier, OleanCheckError> {
        self.check_olean_frontier_using(
            modules,
            limits,
            jobs,
            on_event,
            &|job| self.frontier_check_module(job, options, limits),
            &|index| decode_olean_module_input_with(&modules[index], limits, CheckerReading::Read),
        )
    }

    /// Memory-bounded streaming variant of [`Self::check_olean_frontier_scheduled`]
    /// for callers that report per-module verdicts without needing a single merged
    /// union `Admitted` engine across all modules (such as `fln check-olean --continue`).
    ///
    /// Decodes each `.olean` on demand on its worker thread after a header-only
    /// import-graph scan, evicts accepted module payloads as soon as their last
    /// downstream delta consumer settles, prioritizes ready modules that drain
    /// cached base engines, and sheds idle checker projections under memory pressure.
    /// Every logical verdict, row order, and closure environment matches
    /// [`Self::check_olean_frontier_scheduled`] (FL-INV-01).
    pub fn check_olean_frontier_rows_scheduled(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: OleanCheckLimits,
        jobs: OleanFrontierJobs,
        on_event: &mut dyn FnMut(OleanFrontierEvent<'_>),
        observer: Option<&FrontierAdmissionObserver<'_>>,
    ) -> Result<OleanFrontier<()>, OleanCheckError> {
        let hooks = FrontierRunHooks {
            check: &|job| {
                self.frontier_check_module_with_budget(
                    job,
                    options,
                    limits,
                    FrontierWorkerContext {
                        observer,
                        ..Default::default()
                    },
                )
            },
            decode: &|index| {
                decode_olean_module_input_with(&modules[index], limits, CheckerReading::Read)
            },
            memory: &HostProcessMemorySource,
        };
        self.check_olean_frontier_phase1_core_with_options(
            modules,
            limits,
            jobs,
            on_event,
            hooks,
            FrontierExecutionOptions::STREAMING_ROWS,
        )
        .map(|output| output.frontier.map_engine(|_| ()))
    }

    /// The scheduler's decoding and checking operations are private so fault
    /// tests can refuse a real job at its worker boundary without installing a
    /// global allocator or changing any successful declaration-admission path.
    pub fn check_olean_frontier_using(
        &self,
        modules: &[OleanModuleInput<'_>],
        limits: OleanCheckLimits,
        jobs: OleanFrontierJobs,
        on_event: &mut dyn FnMut(OleanFrontierEvent<'_>),
        check: &(dyn Fn(FrontierJob) -> FrontierDone + Sync),
        decode: &(dyn Fn(usize) -> Result<DecodedOlean, OleanCheckError> + Sync),
    ) -> Result<OleanFrontier, OleanCheckError> {
        self.check_olean_frontier_using_with_memory(
            modules,
            limits,
            jobs,
            on_event,
            FrontierRunHooks {
                check,
                decode,
                memory: &HostProcessMemorySource,
            },
        )
    }

    /// [`Admitted::check_olean_frontier_using`] with an explicit
    /// [`FrontierMemorySource`], so unit tests can prove admission control never
    /// dispatches past a synthetic estimate ceiling while production consults
    /// live host RSS and address-space limits.
    pub fn check_olean_frontier_using_with_memory(
        &self,
        modules: &[OleanModuleInput<'_>],
        limits: OleanCheckLimits,
        jobs: OleanFrontierJobs,
        on_event: &mut dyn FnMut(OleanFrontierEvent<'_>),
        hooks: FrontierRunHooks<'_>,
    ) -> Result<OleanFrontier, OleanCheckError> {
        self.check_olean_frontier_phase1_core(modules, limits, jobs, on_event, hooks)
            .map(|output| output.frontier)
    }

    pub(crate) fn check_olean_frontier_phase1_core(
        &self,
        modules: &[OleanModuleInput<'_>],
        limits: OleanCheckLimits,
        jobs: OleanFrontierJobs,
        on_event: &mut dyn FnMut(OleanFrontierEvent<'_>),
        hooks: FrontierRunHooks<'_>,
    ) -> Result<Phase1FrontierOutput<Admitted>, OleanCheckError> {
        let output = self.check_olean_frontier_phase1_core_with_options(
            modules,
            limits,
            jobs,
            on_event,
            hooks,
            FrontierExecutionOptions::UPFRONT_FULL,
        )?;
        let engine = output.frontier.engine.and_then(|engine| {
            engine.ok_or(OleanCheckError::InternalInvariant {
                detail: "full frontier phase 1 did not retain its merged union engine",
            })
        });
        Ok(Phase1FrontierOutput {
            frontier: OleanFrontier {
                engine,
                rows: output.frontier.rows,
                policy_summary: output.frontier.policy_summary,
            },
            order: output.order,
            position: output.position,
            dependencies: output.dependencies,
            closures: output.closures,
            accepted: output.accepted,
        })
    }

    pub(crate) fn check_olean_frontier_phase1_core_with_options(
        &self,
        modules: &[OleanModuleInput<'_>],
        limits: OleanCheckLimits,
        jobs: OleanFrontierJobs,
        on_event: &mut dyn FnMut(OleanFrontierEvent<'_>),
        hooks: FrontierRunHooks<'_>,
        exec_options: FrontierExecutionOptions,
    ) -> Result<Phase1FrontierOutput<Option<Admitted>>, OleanCheckError> {
        enum FrontierDecodeSlot {
            Upfront(Box<DecodedOlean>),
            OnDemand,
            Error(OleanCheckError),
        }

        let FrontierRunHooks {
            check,
            decode,
            memory,
        } = hooks;
        let owners = olean_module_owners(modules, limits)?;
        let count = modules.len();
        let mut decode_memory_retries = Vec::new();
        decode_memory_retries
            .try_reserve_exact(count)
            .map_err(|_| OleanCheckError::AllocationFailure {
                resource: ".olean decode retry records",
                requested: count,
            })?;
        let mut dependencies: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); count];
        let mut module_decoded_bytes = vec![0_u64; count];
        let mut decoded: Vec<Option<FrontierDecodeSlot>> = Vec::with_capacity(count);

        if exec_options.decode_on_demand {
            for index in 0..count {
                decode_memory_retries.push(None);
                module_decoded_bytes[index] = olean_module_input_bytes(&modules[index]);
                match olean_module_input_imports(&modules[index], limits) {
                    Ok(imports) => {
                        let mut missing = BTreeSet::new();
                        for import in imports {
                            match owners.get(&import).copied() {
                                Some(owner) if owner != index => {
                                    dependencies[index].insert(owner);
                                }
                                Some(_) => {
                                    dependencies[index].insert(index);
                                }
                                None => {
                                    missing.insert(import);
                                }
                            }
                        }
                        if missing.is_empty() {
                            decoded.push(Some(FrontierDecodeSlot::OnDemand));
                        } else {
                            dependencies[index].clear();
                            decoded.push(Some(FrontierDecodeSlot::Error(
                                OleanCheckError::MissingModuleImports {
                                    module: modules[index].name.clone(),
                                    imports: missing.into_iter().collect(),
                                },
                            )));
                        }
                    }
                    Err(error) => {
                        decoded.push(Some(FrontierDecodeSlot::Error(error)));
                    }
                }
            }
        } else {
            for (index, entry) in decode_olean_module_inputs_using(count, jobs, decode)?
                .into_iter()
                .enumerate()
            {
                decode_memory_retries.push(entry.memory_retry);
                match entry.result {
                    Ok(artifact) => {
                        module_decoded_bytes[index] = decoded_olean_image_bytes(&artifact);
                        let mut missing = BTreeSet::new();
                        for import in &artifact.module.imports {
                            match owners.get(&import.module).copied() {
                                Some(owner) if owner != index => {
                                    dependencies[index].insert(owner);
                                }
                                Some(_) => {
                                    dependencies[index].insert(index);
                                }
                                None => {
                                    missing.insert(import.module.clone());
                                }
                            }
                        }
                        if missing.is_empty() {
                            decoded.push(Some(FrontierDecodeSlot::Upfront(Box::new(artifact))));
                        } else {
                            dependencies[index].clear();
                            decoded.push(Some(FrontierDecodeSlot::Error(
                                OleanCheckError::MissingModuleImports {
                                    module: modules[index].name.clone(),
                                    imports: missing.into_iter().collect(),
                                },
                            )));
                        }
                    }
                    Err(error) => {
                        decoded.push(Some(FrontierDecodeSlot::Error(error)));
                    }
                }
            }
        }

        let mut remaining: Vec<usize> = dependencies.iter().map(BTreeSet::len).collect();
        let mut dependents = vec![Vec::new(); count];
        for (index, deps) in dependencies.iter().enumerate() {
            for dependency in deps {
                dependents[*dependency].push(index);
            }
        }
        let mut ready: BTreeSet<Name> = modules
            .iter()
            .enumerate()
            .filter(|(index, _)| remaining[*index] == 0)
            .map(|(_, module)| module.name.clone())
            .collect();
        let mut order = Vec::with_capacity(count);
        while let Some(name) = ready.pop_first() {
            let index = owners[&name];
            order.push(index);
            for dependent in &dependents[index] {
                remaining[*dependent] -= 1;
                if remaining[*dependent] == 0 {
                    ready.insert(modules[*dependent].name.clone());
                }
            }
        }
        let cycle: Vec<Name> = modules
            .iter()
            .enumerate()
            .filter(|(index, _)| remaining[*index] != 0)
            .map(|(_, module)| module.name.clone())
            .collect();
        for (index, left) in remaining.iter().enumerate() {
            if *left != 0 {
                decoded[index] = Some(FrontierDecodeSlot::Error(
                    OleanCheckError::ModuleImportCycle {
                        modules: cycle.clone(),
                    },
                ));
                order.push(index);
            }
        }

        let mut position = vec![0_usize; count];
        for (at, index) in order.iter().enumerate() {
            position[*index] = at;
        }
        // Each module's transitive import closure, itself included. Frontier order
        // is topological, so every import's closure exists before its importer's.
        let mut closures: Vec<_> = (0..count).map(|_| ImportClosure::default()).collect();
        for &index in &order {
            closures[index] = ImportClosure::new(index, &dependencies[index], &closures);
        }
        let estimated_bytes: Vec<u64> = (0..count)
            .map(|index| {
                let closure_decoded = closures[index]
                    .iter()
                    .map(|member| module_decoded_bytes[member])
                    .fold(0_u64, u64::saturating_add);
                memory.estimate_bytes(index, closure_decoded)
            })
            .collect();

        let base_of: Vec<Option<usize>> = (0..count)
            .map(|index| {
                frontier_base_by_size(&dependencies, |i| closures[i].len(), |i| position[i], index)
            })
            .collect();
        // Track remaining consumers of each `accepted[member]` payload so streaming
        // runs can evict accepted module payloads as soon as no later module can
        // need them. In provisional mode we retain any member imported by a
        // non-accepted Phase-1 module so Phase 2 can still build its environment.
        let mut remaining_accepted_users = vec![0_usize; count];
        if !exec_options.retain_union_engine {
            for index in 0..count {
                let base_dep = base_of[index];
                for member in closures[index].iter() {
                    if member == index {
                        continue;
                    }
                    if !exec_options.retain_accepted_for_phase2
                        && base_dep.is_some_and(|base| closures[base].contains(member))
                    {
                        continue;
                    }
                    remaining_accepted_users[member] += 1;
                }
            }
        }
        let release_accepted_consumers =
            |settled_index: usize,
             settled_accepted: bool,
             base_dep: Option<usize>,
             accepted: &mut [Option<std::sync::Arc<FrontierAccepted>>],
             remaining_users: &mut [usize]| {
                if exec_options.retain_union_engine {
                    return;
                }
                if exec_options.retain_accepted_for_phase2 && !settled_accepted {
                    return;
                }
                for member in closures[settled_index].iter() {
                    if member == settled_index {
                        continue;
                    }
                    if !exec_options.retain_accepted_for_phase2
                        && base_dep.is_some_and(|base| closures[base].contains(member))
                    {
                        continue;
                    }
                    remaining_users[member] = remaining_users[member].saturating_sub(1);
                    if remaining_users[member] == 0 {
                        accepted[member] = None;
                    }
                }
            };

        // A row waits here from its decision until every earlier row has left.
        let mut pending_rows: Vec<Option<OleanFrontierRow>> = (0..count).map(|_| None).collect();
        let mut decided = vec![false; count];
        let mut is_accepted = vec![false; count];
        let mut accepted: Vec<Option<std::sync::Arc<FrontierAccepted>>> = vec![None; count];
        let mut engines = FrontierEngines::new(base_of);
        let mut rows = Vec::with_capacity(count);
        let threads = jobs.threads.get();

        let run = |work: FrontierWork| {
            let FrontierWork {
                index,
                position,
                artifact,
                imports,
            } = work;
            let started = std::time::Instant::now();
            frontier_guarded(index, false, started, || {
                let artifact = match artifact {
                    Some(artifact) => Ok(artifact),
                    None => decode(index),
                };
                match artifact {
                    Ok(artifact) => {
                        let mut done = check(FrontierJob {
                            index,
                            position,
                            name: modules[index].name.clone(),
                            artifact,
                            base: imports.base,
                            closure: imports.closure,
                            retain: false,
                            retain_checker_entries: false,
                        });
                        done.elapsed = started.elapsed();
                        done
                    }
                    Err(error) => FrontierDone {
                        index,
                        host_memory_refusal: olean_host_memory_refusal(&error),
                        verdict: frontier_error_verdict(error),
                        accepted: None,
                        engine: None,
                        elapsed: started.elapsed(),
                        retained: None,
                        memory: OleanFrontierMemoryAttribution::default(),
                        policy_summary: CheckerPolicySummary::empty(limits.admission.policy),
                    },
                }
            })
        };
        std::thread::scope(|scope| -> Result<(), OleanCheckError> {
            let (job_sender, job_receiver) = std::sync::mpsc::channel::<FrontierWork>();
            let (done_sender, done_receiver) = std::sync::mpsc::channel::<FrontierDone>();
            let job_receiver = std::sync::Arc::new(std::sync::Mutex::new(job_receiver));
            if threads > 1 {
                for worker in 0..threads {
                    let job_receiver = std::sync::Arc::clone(&job_receiver);
                    let done_sender = done_sender.clone();
                    let run = &run;
                    std::thread::Builder::new()
                        .name(format!("fln-frontier-{worker}"))
                        .stack_size(jobs.worker_stack_bytes)
                        .spawn_scoped(scope, move || {
                            loop {
                                let next = match job_receiver.lock() {
                                    Ok(receiver) => receiver.recv(),
                                    Err(_) => return,
                                };
                                let Ok(job) = next else { return };
                                if done_sender.send(run(job)).is_err() {
                                    return;
                                }
                            }
                        })
                        .map_err(|_| OleanCheckError::InternalInvariant {
                            detail: "could not start a frontier worker thread",
                        })?;
                }
            }
            drop(done_sender);

            let mut running = vec![false; count];
            let mut in_flight = 0_usize;
            let mut in_flight_estimated_bytes = 0_u64;
            let mut idle_rss_bytes = memory.sample().rss_bytes;
            let mut admission_deferrals = vec![0_u64; count];
            let mut overlapped = vec![false; count];
            let mut retry_imports: Vec<Option<FrontierRetryImports>> = vec![None; count];
            let mut memory_retries: Vec<Option<OleanFrontierMemoryRetry>> =
                (0..count).map(|_| None).collect();
            let mut retry_pending = BTreeSet::new();
            let mut isolated_running = None;
            // A council result's row, reported the moment it exists.
            let settle =
                |index: usize,
                 pending_rows: &[Option<OleanFrontierRow>],
                 on_event: &mut dyn FnMut(OleanFrontierEvent<'_>)| {
                    if let Some(row) = &pending_rows[index] {
                        on_event(OleanFrontierEvent::Settled {
                            position: position[index] + 1,
                            total: count,
                            row,
                        });
                    }
                };
            let record = |done: FrontierDone,
                          running: &mut Vec<bool>,
                          decided: &mut Vec<bool>,
                          is_accepted: &mut Vec<bool>,
                          accepted: &mut Vec<Option<std::sync::Arc<FrontierAccepted>>>,
                          remaining_accepted_users: &mut Vec<usize>,
                          engines: &mut FrontierEngines,
                          pending_rows: &mut Vec<Option<OleanFrontierRow>>,
                          memory_retry: Option<OleanFrontierMemoryRetry>,
                          decode_memory_retry: Option<OleanDecodeMemoryRetry>,
                          admission_deferrals: &[u64]| {
                let row_index = done.index;
                running[row_index] = false;
                decided[row_index] = true;
                let row_accepted = done.accepted.is_some();
                is_accepted[row_index] = row_accepted;
                if exec_options.retain_union_engine || remaining_accepted_users[row_index] > 0 {
                    accepted[row_index] = done.accepted.map(std::sync::Arc::new);
                }
                engines.keep(row_index, done.engine);
                release_accepted_consumers(
                    row_index,
                    row_accepted,
                    engines.base_of(row_index),
                    accepted,
                    remaining_accepted_users,
                );
                pending_rows[row_index] = Some(OleanFrontierRow {
                    name: modules[row_index].name.clone(),
                    verdict: done.verdict,
                    elapsed: done.elapsed.saturating_add(
                        memory_retry
                            .as_ref()
                            .map_or(std::time::Duration::ZERO, |retry| retry.first_elapsed),
                    ),
                    memory_retry,
                    decode_memory_retry,
                    memory: done.memory.with_schedule_context(
                        estimated_bytes[row_index],
                        admission_deferrals[row_index],
                    ),
                    policy_summary: done.policy_summary,
                });
            };
            loop {
                // Decide every module that needs no council, and collect the ready.
                let mut ready = Vec::new();
                for index in &order {
                    let index = *index;
                    if decided[index]
                        || running[index]
                        || retry_pending.contains(&(position[index], index))
                    {
                        continue;
                    }
                    let verdict = match &decoded[index] {
                        Some(FrontierDecodeSlot::Upfront(_) | FrontierDecodeSlot::OnDemand) => {
                            if !dependencies[index]
                                .iter()
                                .all(|dependency| decided[*dependency])
                            {
                                continue;
                            }
                            match dependencies[index]
                                .iter()
                                .find(|dependency| !is_accepted[**dependency])
                            {
                                Some(blocker) => OleanModuleVerdict::Blocked {
                                    by: modules[*blocker].name.clone(),
                                },
                                None => {
                                    ready.push(index);
                                    continue;
                                }
                            }
                        }
                        Some(FrontierDecodeSlot::Error(_)) => match decoded[index].take() {
                            Some(FrontierDecodeSlot::Error(error)) => frontier_error_verdict(error),
                            _ => continue,
                        },
                        None => frontier_error_verdict(OleanCheckError::InternalInvariant {
                            detail: "frontier module was visited twice",
                        }),
                    };
                    // A blocked module's decoded bodies are no longer needed.
                    // Release them before any isolated retry has to allocate.
                    decoded[index] = None;
                    decided[index] = true;
                    engines.release_indexed(index, &closures, false)?;
                    release_accepted_consumers(
                        index,
                        false,
                        engines.base_of(index),
                        &mut accepted,
                        &mut remaining_accepted_users,
                    );
                    let row = pending_rows[index].insert(OleanFrontierRow {
                        name: modules[index].name.clone(),
                        verdict,
                        elapsed: std::time::Duration::ZERO,
                        memory_retry: None,
                        decode_memory_retry: decode_memory_retries[index].take(),
                        memory: OleanFrontierMemoryAttribution::from_components(
                            estimated_bytes[index],
                            0,
                            0,
                            module_decoded_bytes[index],
                            0,
                            admission_deferrals[index],
                        ),
                        policy_summary: CheckerPolicySummary::empty(limits.admission.policy),
                    });
                    on_event(OleanFrontierEvent::Settled {
                        position: position[index] + 1,
                        total: count,
                        row,
                    });
                }

                // Rows leave in frontier order, as soon as every earlier row exists.
                while let Some(row) = order
                    .get(rows.len())
                    .and_then(|index| pending_rows[*index].take())
                {
                    on_event(OleanFrontierEvent::Decided {
                        position: rows.len() + 1,
                        total: count,
                        row: &row,
                    });
                    rows.push(row);
                }
                if rows.len() == count {
                    break;
                }

                let mut dispatched = 0_usize;
                if isolated_running.is_none()
                    && in_flight == 0
                    && let Some((_, index)) = retry_pending.pop_first()
                {
                    let mut imports =
                        retry_imports[index]
                            .take()
                            .ok_or(OleanCheckError::InternalInvariant {
                                detail: "an isolated retry lost its accepted import closure",
                            })?;
                    let previous = memory_retries[index].as_ref().ok_or(
                        OleanCheckError::InternalInvariant {
                            detail: "an isolated retry has no first memory refusal",
                        },
                    )?;
                    // Reclaim idle checker projections before running a memory-refused
                    // module alone; if RSS is already critically near the ceiling (>=85%),
                    // also trim the retrying module's own retained checker projection so
                    // it projects only what its declarations reference.
                    engines.shed_idle_checker_environments(engines.base_of(index));
                    let retry_sample = memory.sample();
                    if retry_sample.limit_bytes.is_some_and(|limit| {
                        retry_sample.rss_bytes >= (limit / 10).saturating_mul(7)
                    }) {
                        engines.shed_idle_checker_environments(None);
                    }
                    if retry_sample.limit_bytes.is_some_and(|limit| {
                        retry_sample.rss_bytes >= (limit / 4).saturating_mul(3)
                    }) && let Some(base) = &mut imports.base
                    {
                        *base = base.without_checker_environment();
                    }
                    on_event(OleanFrontierEvent::Retrying {
                        position: position[index] + 1,
                        total: count,
                        module: modules[index].name,
                        previous,
                    });
                    idle_rss_bytes = memory.sample().rss_bytes;
                    running[index] = true;
                    isolated_running = Some(index);
                    in_flight = 1;
                    in_flight_estimated_bytes = estimated_bytes[index];
                    job_sender
                        .send(FrontierWork {
                            index,
                            position: position[index],
                            artifact: None,
                            imports,
                        })
                        .map_err(|_| OleanCheckError::InternalInvariant {
                            detail: "every frontier worker thread has stopped",
                        })?;
                }
                // Release-aware dispatch: when multiple modules are ready in parallel,
                // prefer modules whose dispatch drains a cached base engine to 0 users
                // (freeing its PMap and checker projection immediately), then smallest
                // remaining base user count, then deepest closure, with frontier
                // position as deterministic tie-break. Logical verdicts and row order
                // depend only on each module's own import closure (FL-INV-01).
                if threads > 1 && ready.len() > 1 {
                    ready.sort_by_key(|&index| {
                        let base_users = engines.base_users(index).unwrap_or(usize::MAX);
                        (
                            base_users != 1,
                            base_users,
                            std::cmp::Reverse(closures[index].len()),
                            position[index],
                        )
                    });
                }
                // A queued refusal drains the current workers before retrying.
                // Once that retry starts, no new job may overlap it, including
                // when it was the last entry in the pending retry queue.
                for index in ready
                    .into_iter()
                    .filter(|_| retry_pending.is_empty() && isolated_running.is_none())
                {
                    if in_flight >= threads {
                        break;
                    }
                    let sample = memory.sample();
                    let high_pressure = sample.limit_bytes.is_some_and(|limit_bytes| {
                        sample.rss_bytes >= (limit_bytes / 10).saturating_mul(7)
                    });
                    let critical_pressure = sample.limit_bytes.is_some_and(|limit_bytes| {
                        sample.rss_bytes >= (limit_bytes / 4).saturating_mul(3)
                    });
                    if high_pressure {
                        engines.shed_idle_checker_environments(None);
                    } else if let Some(limit_bytes) = sample.limit_bytes
                        && sample.rss_bytes >= limit_bytes / 2
                    {
                        engines.shed_idle_checker_environments(engines.base_of(index));
                    }
                    if in_flight == 0 {
                        idle_rss_bytes = sample.rss_bytes;
                    } else if let Some(limit_bytes) = sample.limit_bytes {
                        let committed_bytes = sample
                            .rss_bytes
                            .max(idle_rss_bytes.saturating_add(in_flight_estimated_bytes));
                        if committed_bytes.saturating_add(estimated_bytes[index]) > limit_bytes {
                            admission_deferrals[index] =
                                admission_deferrals[index].saturating_add(1);
                            continue;
                        }
                    }
                    let artifact = match decoded[index].take() {
                        Some(FrontierDecodeSlot::Upfront(artifact)) => Some(*artifact),
                        Some(FrontierDecodeSlot::OnDemand) => None,
                        _ => {
                            return Err(OleanCheckError::InternalInvariant {
                                detail: "a ready frontier module has no decoded artifact",
                            });
                        }
                    };
                    let mut base = engines.release_indexed(index, &closures, true)?;
                    if critical_pressure && let Some(base) = &mut base {
                        *base = base.without_checker_environment();
                    }
                    let mut closure: Vec<_> = closures[index]
                        .iter()
                        .filter(|member| {
                            *member != index
                                && !base
                                    .as_ref()
                                    .is_some_and(|base| base.closure.contains(member))
                        })
                        .filter_map(|member| accepted[member].clone())
                        .collect();
                    closure.sort_by_key(|module| module.position);
                    on_event(OleanFrontierEvent::Started {
                        position: position[index] + 1,
                        total: count,
                        module: modules[index].name,
                    });
                    if in_flight > 0 {
                        overlapped[index] = true;
                        for (other, active) in running.iter().enumerate() {
                            if *active {
                                overlapped[other] = true;
                            }
                        }
                    }
                    running[index] = true;
                    in_flight += 1;
                    in_flight_estimated_bytes =
                        in_flight_estimated_bytes.saturating_add(estimated_bytes[index]);
                    dispatched += 1;
                    if threads == 1 {
                        // Serial: finish this module before deciding anything else,
                        // so the events keep the one-at-a-time order.
                        let done = run(FrontierWork {
                            index,
                            position: position[index],
                            artifact,
                            imports: FrontierRetryImports { base, closure },
                        });
                        in_flight -= 1;
                        in_flight_estimated_bytes =
                            in_flight_estimated_bytes.saturating_sub(estimated_bytes[done.index]);
                        let index = done.index;
                        record(
                            done,
                            &mut running,
                            &mut decided,
                            &mut is_accepted,
                            &mut accepted,
                            &mut remaining_accepted_users,
                            &mut engines,
                            &mut pending_rows,
                            None,
                            decode_memory_retries[index].take(),
                            &admission_deferrals,
                        );
                        settle(index, &pending_rows, on_event);
                        break;
                    }
                    // Drop the cached checker projection from the standby retry
                    // handle so the worker owns the last reference when its base
                    // has no remaining users and can free those bytes on shed.
                    retry_imports[index] = Some(FrontierRetryImports {
                        base: base.as_ref().map(FrontierBase::without_checker_environment),
                        closure: closure.clone(),
                    });
                    if job_sender
                        .send(FrontierWork {
                            index,
                            position: position[index],
                            artifact,
                            imports: FrontierRetryImports { base, closure },
                        })
                        .is_err()
                    {
                        return Err(OleanCheckError::InternalInvariant {
                            detail: "every frontier worker thread has stopped",
                        });
                    }
                }
                if threads == 1 {
                    if dispatched == 0 {
                        return Err(OleanCheckError::InternalInvariant {
                            detail: "the frontier stalled with modules undecided",
                        });
                    }
                    continue;
                }
                if in_flight == 0 {
                    return Err(OleanCheckError::InternalInvariant {
                        detail: "the frontier stalled with modules undecided",
                    });
                }
                let done =
                    done_receiver
                        .recv()
                        .map_err(|_| OleanCheckError::InternalInvariant {
                            detail: "every frontier worker thread has stopped",
                        })?;
                in_flight -= 1;
                let index = done.index;
                in_flight_estimated_bytes =
                    in_flight_estimated_bytes.saturating_sub(estimated_bytes[index]);
                if done.host_memory_refusal && overlapped[index] && memory_retries[index].is_none()
                {
                    let OleanModuleVerdict::Inconclusive(first_refusal) = done.verdict else {
                        return Err(OleanCheckError::InternalInvariant {
                            detail: "a host-memory refusal was not a typed nonanswer",
                        });
                    };
                    running[index] = false;
                    memory_retries[index] = Some(OleanFrontierMemoryRetry {
                        first_refusal,
                        first_elapsed: done.elapsed,
                    });
                    retry_pending.insert((position[index], index));
                    continue;
                }
                if isolated_running == Some(index) {
                    isolated_running = None;
                }
                // Drop completed jobs' extra closure references before a queued
                // retry is dispatched. Only imports the run still needs remain.
                retry_imports[index] = None;
                record(
                    done,
                    &mut running,
                    &mut decided,
                    &mut is_accepted,
                    &mut accepted,
                    &mut remaining_accepted_users,
                    &mut engines,
                    &mut pending_rows,
                    memory_retries[index].take(),
                    decode_memory_retries[index].take(),
                    &admission_deferrals,
                );
                settle(index, &pending_rows, on_event);
            }
            drop(job_sender);
            Ok(())
        })?;

        // A merge conflict between modules that never meet is not an error of the
        // run: every row above is already decided (fln-elp6's stdlib run lost its
        // whole --json to two executables' `main`).
        let engine = if exec_options.retain_union_engine {
            self.frontier_union_engine(order.iter().filter_map(|index| accepted[*index].as_deref()))
                .map(Some)
        } else {
            Ok(None)
        };
        let policy_summary = CheckerPolicySummary::merge(
            limits.admission.policy,
            rows.iter().map(|row| &row.policy_summary),
        );
        Ok(Phase1FrontierOutput {
            frontier: OleanFrontier {
                engine,
                rows,
                policy_summary,
            },
            order,
            position,
            dependencies,
            closures,
            accepted,
        })
    }

    /// One engine holding exactly these accepted modules, merged in this order by
    /// the same rule as every closure, or the duplicate that rules it out.
    pub fn frontier_union_engine<'a>(
        &self,
        accepted: impl IntoIterator<Item = &'a FrontierAccepted>,
    ) -> Result<Admitted, OleanCheckError> {
        let mut engine = self.clone();
        let mut environment = self.environment.clone();
        let mut imported = (*self.imported_modules).clone();
        for module in accepted {
            for entry in &module.admitted {
                environment = merge_frontier_entry(environment, entry)?;
            }
            imported.insert(module.name.clone());
        }
        engine.environment = environment;
        engine.checker_environment = None;
        engine.imported_modules = std::sync::Arc::new(imported);
        Ok(engine)
    }

    /// Check a closed module set against the caller's base and each module's
    /// declared transitive imports. Workers can finish out of order. The first
    /// failure in import-topological order determines the result; otherwise
    /// publish one merged environment with cumulative logical roots and rows.
    /// A sibling's repeated name is reconciled in those rows only after that
    /// sibling has established its own copy in its own import environment.
    ///
    /// One thread, or a nonempty base, checks synchronously on the calling thread.
    /// Every schedule uses the same per-module import closure. The cumulative
    /// environment is assembled only after every module has passed. Serial
    /// cancellation is sampled before decode, between modules and before publication.
    pub fn check_olean_modules_scheduled(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: OleanCheckLimits,
        jobs: OleanFrontierJobs,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<CheckedOleanSet>, OleanCheckError> {
        let jobs = if self.environment.is_empty() {
            jobs
        } else {
            OleanFrontierJobs::SERIAL
        };
        let serial = jobs.threads.get() == 1;
        if serial && cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "olean-modules/before-decode",
            )));
        }
        let (names, artifacts, dependencies, closures) =
            self.plan_olean_module_headers(modules, limits)?;
        let bound_base = (self.environment == Environment::new()
            || self
                .imported_environment
                .as_ref()
                .is_some_and(|snapshot| snapshot == &self.environment))
            && modules
                .iter()
                .all(|module| !self.imported_modules.contains(module.name));
        let mut publication_base = self.clone();
        let scheduled = match self.schedule_olean_module_set_planned(
            &names,
            artifacts,
            dependencies,
            closures,
            options,
            limits,
            jobs,
            cancellation,
            &mut publication_base.checker_environment,
        )? {
            Outcome::Complete(scheduled) => scheduled,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let checked = match publication_base.reassemble_olean_module_set_with_jobs(
            names, scheduled, bound_base, options, limits, jobs, None,
        )? {
            Outcome::Complete(checked) => checked,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        if serial && cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "olean-modules/before-publication",
            )));
        }
        Ok(Outcome::Complete(checked))
    }

    /// Plan a closed module set from headers and `ModuleData.imports` alone so
    /// scheduled checking decodes each module's constants on demand rather than
    /// pinning every decoded module in RAM before module 0 starts.
    #[allow(clippy::type_complexity)]
    fn plan_olean_module_headers<'a>(
        &self,
        modules: &'a [OleanModuleInput<'a>],
        limits: OleanCheckLimits,
    ) -> Result<
        (
            Vec<Name>,
            Vec<Option<ScheduledArtifact<'a>>>,
            Vec<BTreeSet<usize>>,
            Vec<ImportClosure>,
        ),
        OleanCheckError,
    > {
        let owners = olean_module_owners(modules, limits)?;
        let count = modules.len();
        let mut remaining = vec![0_usize; count];
        let mut dependents = vec![Vec::new(); count];
        let mut raw_imports: Vec<BTreeSet<usize>> = Vec::with_capacity(count);
        for (index, module) in modules.iter().enumerate() {
            let imports = olean_module_input_imports(module, limits)?;
            let mut missing = BTreeSet::new();
            let mut deps = BTreeSet::new();
            for import in imports {
                match owners.get(&import).copied() {
                    Some(owner) if owner != index => {
                        deps.insert(owner);
                    }
                    Some(_) => {
                        deps.insert(index);
                    }
                    None => {
                        missing.insert(import);
                    }
                }
            }
            if !missing.is_empty() {
                return Err(OleanCheckError::MissingModuleImports {
                    module: module.name.clone(),
                    imports: missing.into_iter().collect(),
                });
            }
            remaining[index] = deps.len();
            for dependency in &deps {
                dependents[*dependency].push(index);
            }
            raw_imports.push(deps);
        }

        let mut ready: BTreeSet<Name> = modules
            .iter()
            .enumerate()
            .filter(|(index, _)| remaining[*index] == 0)
            .map(|(_, module)| module.name.clone())
            .collect();
        let mut order = Vec::new();
        order
            .try_reserve_exact(count)
            .map_err(|_| OleanCheckError::AllocationFailure {
                resource: ".olean module order",
                requested: count,
            })?;
        while let Some(name) = ready.pop_first() {
            let Some(&index) = owners.get(&name) else {
                return Err(OleanCheckError::InternalInvariant {
                    detail: "ready module has no owner",
                });
            };
            order.push(index);
            for dependent in &dependents[index] {
                remaining[*dependent] = remaining[*dependent].checked_sub(1).ok_or(
                    OleanCheckError::InternalInvariant {
                        detail: "module dependency count underflowed",
                    },
                )?;
                if remaining[*dependent] == 0 {
                    ready.insert(modules[*dependent].name.clone());
                }
            }
        }
        if order.len() != count {
            return Err(OleanCheckError::ModuleImportCycle {
                modules: modules
                    .iter()
                    .enumerate()
                    .filter(|(index, _)| remaining[*index] != 0)
                    .map(|(_, module)| module.name.clone())
                    .collect(),
            });
        }

        let mut serial_position = vec![0_usize; count];
        for (position, &orig_index) in order.iter().enumerate() {
            serial_position[orig_index] = position;
        }
        let mut names = Vec::with_capacity(count);
        let mut artifacts = Vec::with_capacity(count);
        let mut dependencies: Vec<BTreeSet<usize>> = Vec::with_capacity(count);
        let mut closures = Vec::with_capacity(count);
        for (position, orig_index) in order.into_iter().enumerate() {
            let mut deps = BTreeSet::new();
            for &dep_orig in &raw_imports[orig_index] {
                let dep_pos = serial_position[dep_orig];
                if dep_pos >= position {
                    return Err(OleanCheckError::InternalInvariant {
                        detail: "a serially ordered module imports a module that is not before it",
                    });
                }
                deps.insert(dep_pos);
            }
            closures.push(ImportClosure::new(position, &deps, &closures));
            names.push(modules[orig_index].name.clone());
            artifacts.push(Some(ScheduledArtifact::OnDemand(&modules[orig_index])));
            dependencies.push(deps);
        }
        Ok((names, artifacts, dependencies, closures))
    }

    /// Check a decoded set, in the serial door's order, over `jobs.threads` workers,
    /// each module against its own import closure, keeping what the serial result
    /// is reassembled from. The answer is the serial one: the first module of the
    /// order whose check did not complete decides it.
    #[cfg(test)]
    fn schedule_olean_module_set(
        &self,
        ordered: Vec<(Name, DecodedOlean)>,
        options: &KVMap,
        limits: OleanCheckLimits,
        jobs: OleanFrontierJobs,
        cancellation: Option<&dyn CancellationProbe>,
        publication_projection: &mut Option<CheckerConstantEnvironment>,
    ) -> Result<Outcome<Vec<ScheduledOleanModule>>, OleanCheckError> {
        let count = ordered.len();
        let positions: BTreeMap<Name, usize> = ordered
            .iter()
            .enumerate()
            .map(|(position, (name, _))| (name.clone(), position))
            .collect();
        let mut names = Vec::with_capacity(count);
        let mut artifacts = Vec::with_capacity(count);
        let mut dependencies: Vec<BTreeSet<usize>> = Vec::with_capacity(count);
        // Each module's transitive import closure, itself included.
        let mut closures = Vec::with_capacity(count);
        for (position, (name, artifact)) in ordered.into_iter().enumerate() {
            let mut imports = BTreeSet::new();
            for import in &artifact.module.imports {
                let Some(&dependency) = positions
                    .get(&import.module)
                    .filter(|dependency| **dependency < position)
                else {
                    return Err(OleanCheckError::InternalInvariant {
                        detail: "a serially ordered module imports a module that is not before it",
                    });
                };
                imports.insert(dependency);
            }
            closures.push(ImportClosure::new(position, &imports, &closures));
            names.push(name);
            artifacts.push(Some(ScheduledArtifact::Decoded(Box::new(artifact))));
            dependencies.push(imports);
        }
        self.schedule_olean_module_set_planned(
            &names,
            artifacts,
            dependencies,
            closures,
            options,
            limits,
            jobs,
            cancellation,
            publication_projection,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn schedule_olean_module_set_planned<'a>(
        &self,
        names: &[Name],
        mut artifacts: Vec<Option<ScheduledArtifact<'a>>>,
        dependencies: Vec<BTreeSet<usize>>,
        closures: Vec<ImportClosure>,
        options: &KVMap,
        limits: OleanCheckLimits,
        jobs: OleanFrontierJobs,
        cancellation: Option<&dyn CancellationProbe>,
        publication_projection: &mut Option<CheckerConstantEnvironment>,
    ) -> Result<Outcome<Vec<ScheduledOleanModule>>, OleanCheckError> {
        let count = names.len();
        // A nonempty caller base can gain independent checker projections while
        // a module is reviewed. Keep those for the published successor, without
        // making any sibling's freshly admitted declarations visible to a check.
        let mut unprojected_base = Vec::new();
        if !self.environment.is_empty() {
            unprojected_base.extend(
                self.environment
                    .constants()
                    .filter_map(|(name, _)| {
                        decode_checker_name(name, limits.admission.checker.decode).ok()
                    })
                    .filter(|name| {
                        self.checker_environment
                            .as_ref()
                            .is_none_or(|env| env.find(name).is_none())
                    }),
            );
        }
        let threads = jobs.threads.get();
        let intra_budget =
            (threads > 1).then(|| IntraModuleBudget::new(threads, jobs.worker_stack_bytes));
        let mut accepted: Vec<Option<std::sync::Arc<FrontierAccepted>>> = vec![None; count];
        let mut engines = FrontierEngines::new(
            (0..count)
                .map(|index| {
                    frontier_base_by_size(&dependencies, |i| closures[i].len(), |i| i, index)
                })
                .collect(),
        );
        let mut retained: Vec<Option<FrontierRetained>> = (0..count).map(|_| None).collect();
        let mut decided = vec![false; count];
        let mut running = vec![false; count];
        // The first position whose check did not complete, and how it ended.
        let mut stop_at = count;
        let mut stopped: Option<(OleanModuleVerdict, Option<FrontierRetained>)> = None;
        let mut cancelled = false;
        let mut shed_retained_checker_entries =
            !limits.retain_per_module_payloads || Self::host_memory_sheds_checker_projections();
        let base = self;
        let intra_budget_ref = intra_budget.as_ref();
        let projection_cache = CheckerProjectionCache::new();
        let projection_cache_ref = Some(&projection_cache);
        let check = |job: ScheduledJob<'a>| {
            let _module_guard = intra_budget_ref.map(IntraModuleBudget::enter_module);
            let started = std::time::Instant::now();
            let artifact = match job.artifact {
                #[cfg(test)]
                ScheduledArtifact::Decoded(decoded) => *decoded,
                ScheduledArtifact::OnDemand(input) => {
                    match decode_olean_module_input(input, limits) {
                        Ok(decoded) => decoded,
                        Err(error) => {
                            return FrontierDone {
                                index: job.index,
                                verdict: frontier_error_verdict(error.clone()),
                                host_memory_refusal: olean_host_memory_refusal(&error),
                                accepted: None,
                                engine: None,
                                elapsed: started.elapsed(),
                                retained: Some(FrontierRetained::Failed(error)),
                                memory: OleanFrontierMemoryAttribution::default(),
                                policy_summary: CheckerPolicySummary::empty(
                                    limits.admission.policy,
                                ),
                            };
                        }
                    }
                }
            };
            base.frontier_check_module_with_budget(
                FrontierJob {
                    index: job.index,
                    position: job.index,
                    name: job.name,
                    artifact,
                    base: job.base,
                    closure: job.closure,
                    retain: true,
                    retain_checker_entries: job.retain_checker_entries,
                },
                options,
                limits,
                FrontierWorkerContext {
                    intra_budget: intra_budget_ref,
                    projection_cache: projection_cache_ref,
                    observer: None,
                },
            )
        };
        std::thread::scope(|scope| -> Result<(), OleanCheckError> {
            let (job_sender, job_receiver) = std::sync::mpsc::channel::<ScheduledJob<'a>>();
            let (done_sender, done_receiver) = std::sync::mpsc::channel::<FrontierDone>();
            let job_receiver = std::sync::Arc::new(std::sync::Mutex::new(job_receiver));
            let workers = if threads > 1 { threads } else { 0 };
            for worker in 0..workers {
                let job_receiver = std::sync::Arc::clone(&job_receiver);
                let done_sender = done_sender.clone();
                let check = &check;
                std::thread::Builder::new()
                    .name(format!("fln-olean-set-{worker}"))
                    .stack_size(jobs.worker_stack_bytes)
                    .spawn_scoped(scope, move || {
                        loop {
                            let next = match job_receiver.lock() {
                                Ok(receiver) => receiver.recv(),
                                Err(_) => return,
                            };
                            let Ok(job) = next else { return };
                            if done_sender.send(check(job)).is_err() {
                                return;
                            }
                        }
                    })
                    .map_err(|_| OleanCheckError::InternalInvariant {
                        detail: "could not start a module-set worker thread",
                    })?;
            }
            drop(done_sender);

            let mut in_flight = 0_usize;
            let mut next_serial = 0;
            // Incremental O(E) module readiness tracking + critical-path byte
            // weights so 10k-module closures avoid O(N^2 * deg) ready scans and
            // bottleneck import spines launch immediately at t=0.
            let mut remaining_deps: Vec<usize> = dependencies.iter().map(BTreeSet::len).collect();
            let mut mod_dependents: Vec<Vec<usize>> = vec![Vec::new(); count];
            for (index, deps) in dependencies.iter().enumerate() {
                for &dep in deps {
                    mod_dependents[dep].push(index);
                }
            }
            let artifact_weight: Vec<u64> = artifacts
                .iter()
                .map(|slot| match slot {
                    Some(ScheduledArtifact::OnDemand(input)) => {
                        (input.artifact.len()
                            + input.server_artifact.map_or(0, |s| s.len())
                            + input.private_artifact.map_or(0, |p| p.len()))
                            as u64
                    }
                    #[cfg(test)]
                    Some(ScheduledArtifact::Decoded(d)) => d.constants.len() as u64,
                    None => 0,
                })
                .collect();
            let mut critical_weight = vec![0_u64; count];
            for index in (0..count).rev() {
                let child_max = mod_dependents[index]
                    .iter()
                    .map(|&dep| critical_weight[dep])
                    .max()
                    .unwrap_or(0);
                critical_weight[index] = artifact_weight[index].saturating_add(child_max);
            }
            let mut ready_pool: Vec<usize> = (0..count)
                .filter(|&index| remaining_deps[index] == 0)
                .collect();
            let mut cached_sample = HostProcessMemorySource.sample();
            let mut cached_sample_at = std::time::Instant::now();
            let mut sample_memory = || {
                if cached_sample_at.elapsed() >= std::time::Duration::from_millis(50) {
                    cached_sample = HostProcessMemorySource.sample();
                    cached_sample_at = std::time::Instant::now();
                }
                cached_sample
            };
            loop {
                let mut synchronous = None;
                if threads == 1 {
                    if stop_at < count || next_serial == count {
                        break;
                    }
                    if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                        return Ok(());
                    }
                } else {
                    cancelled =
                        cancelled || cancellation.is_some_and(CancellationProbe::is_cancelled);
                }
                // Dispatch ready modules before `stop_at`. Under normal RSS (<50%),
                // prioritize critical-path weight so long dependency spines launch
                // immediately; above 50% RSS, switch to single-user base draining
                // so frontier memory stays bounded (FL-INV-01).
                if !cancelled && in_flight < threads {
                    if threads == 1 {
                        let index = next_serial;
                        if index < stop_at && !decided[index] && !running[index] {
                            let Some(artifact) = artifacts[index].take() else {
                                return Err(OleanCheckError::InternalInvariant {
                                    detail: "a ready module-set member has no artifact input",
                                });
                            };
                            let sample = sample_memory();
                            let high_pressure = sample.limit_bytes.is_some_and(|limit| {
                                sample.rss_bytes >= (limit / 10).saturating_mul(7)
                            });
                            let critical_pressure = sample.limit_bytes.is_some_and(|limit| {
                                sample.rss_bytes >= (limit / 4).saturating_mul(3)
                            });
                            if let Some(limit) = sample.limit_bytes
                                && sample.rss_bytes >= (limit / 10).saturating_mul(5)
                            {
                                if !shed_retained_checker_entries {
                                    shed_retained_checker_entries = true;
                                    for slot in retained.iter_mut().flatten() {
                                        if let FrontierRetained::Checked {
                                            checker_entries, ..
                                        } = slot
                                        {
                                            *checker_entries = None;
                                        }
                                    }
                                }
                                if high_pressure {
                                    engines.shed_idle_checker_environments(None);
                                } else {
                                    engines.shed_idle_checker_environments(engines.base_of(index));
                                }
                            }
                            let mut base = engines.release_indexed(index, &closures, true)?;
                            if critical_pressure && let Some(frontier_base) = &mut base {
                                *frontier_base = frontier_base.without_checker_environment();
                            }
                            let mut closure: Vec<_> = closures[index]
                                .iter()
                                .filter(|member| {
                                    *member != index
                                        && !base
                                            .as_ref()
                                            .is_some_and(|base| base.closure.contains(member))
                                })
                                .filter_map(|member| accepted[member].clone())
                                .collect();
                            closure.sort_by_key(|module| module.position);
                            running[index] = true;
                            in_flight += 1;
                            let job = ScheduledJob {
                                index,
                                name: names[index].clone(),
                                artifact,
                                base,
                                closure,
                                retain_checker_entries: !shed_retained_checker_entries,
                            };
                            synchronous = Some(check(job));
                        }
                    } else {
                        ready_pool
                            .retain(|&index| index < stop_at && !decided[index] && !running[index]);
                        let current_sample = sample_memory();
                        let mem_pressure_half = current_sample.limit_bytes.is_some_and(|limit| {
                            current_sample.rss_bytes >= (limit / 10).saturating_mul(5)
                        });
                        if ready_pool.len() > 1 {
                            if mem_pressure_half {
                                ready_pool.sort_by_key(|&index| {
                                    let base_users =
                                        engines.base_users(index).unwrap_or(usize::MAX);
                                    (
                                        base_users != 1,
                                        base_users,
                                        std::cmp::Reverse(closures[index].len()),
                                        index,
                                    )
                                });
                            } else {
                                ready_pool.sort_by_key(|&index| {
                                    let base_users =
                                        engines.base_users(index).unwrap_or(usize::MAX);
                                    (
                                        std::cmp::Reverse(critical_weight[index]),
                                        std::cmp::Reverse(artifact_weight[index]),
                                        base_users != 1,
                                        index,
                                    )
                                });
                            }
                        }
                        let mut dispatched = 0_usize;
                        while dispatched < ready_pool.len() && in_flight < threads {
                            let index = ready_pool[dispatched];
                            dispatched += 1;
                            let Some(artifact) = artifacts[index].take() else {
                                return Err(OleanCheckError::InternalInvariant {
                                    detail: "a ready module-set member has no artifact input",
                                });
                            };
                            let sample = sample_memory();
                            let high_pressure = sample.limit_bytes.is_some_and(|limit| {
                                sample.rss_bytes >= (limit / 10).saturating_mul(7)
                            });
                            let critical_pressure = sample.limit_bytes.is_some_and(|limit| {
                                sample.rss_bytes >= (limit / 4).saturating_mul(3)
                            });
                            if let Some(limit) = sample.limit_bytes
                                && sample.rss_bytes >= (limit / 10).saturating_mul(5)
                            {
                                if !shed_retained_checker_entries {
                                    shed_retained_checker_entries = true;
                                    for slot in retained.iter_mut().flatten() {
                                        if let FrontierRetained::Checked {
                                            checker_entries, ..
                                        } = slot
                                        {
                                            *checker_entries = None;
                                        }
                                    }
                                }
                                if high_pressure {
                                    engines.shed_idle_checker_environments(None);
                                } else {
                                    engines.shed_idle_checker_environments(engines.base_of(index));
                                }
                            }
                            let mut base = engines.release_indexed(index, &closures, true)?;
                            if critical_pressure && let Some(frontier_base) = &mut base {
                                *frontier_base = frontier_base.without_checker_environment();
                            }
                            let mut closure: Vec<_> = closures[index]
                                .iter()
                                .filter(|member| {
                                    *member != index
                                        && !base
                                            .as_ref()
                                            .is_some_and(|base| base.closure.contains(member))
                                })
                                .filter_map(|member| accepted[member].clone())
                                .collect();
                            closure.sort_by_key(|module| module.position);
                            running[index] = true;
                            in_flight += 1;
                            let job = ScheduledJob {
                                index,
                                name: names[index].clone(),
                                artifact,
                                base,
                                closure,
                                retain_checker_entries: !shed_retained_checker_entries,
                            };
                            if job_sender.send(job).is_err() {
                                return Err(OleanCheckError::InternalInvariant {
                                    detail: "every module-set worker thread has stopped",
                                });
                            }
                        }
                        if dispatched > 0 {
                            ready_pool.drain(..dispatched);
                        }
                    }
                }
                if in_flight == 0 {
                    if cancelled || decided[..stop_at].iter().all(|done| *done) {
                        break;
                    }
                    return Err(OleanCheckError::InternalInvariant {
                        detail: "the module-set schedule stalled with modules undecided",
                    });
                }
                let done =
                    match synchronous {
                        Some(done) => done,
                        None => done_receiver.recv().map_err(|_| {
                            OleanCheckError::InternalInvariant {
                                detail: "every module-set worker thread has stopped",
                            }
                        })?,
                    };
                in_flight -= 1;
                let FrontierDone {
                    index,
                    verdict,
                    accepted: module,
                    engine,
                    retained: kept,
                    ..
                } = done;
                if threads == 1 {
                    next_serial = index + 1;
                }
                running[index] = false;
                decided[index] = true;
                match (module, kept) {
                    (Some(module), Some(mut checked @ FrontierRetained::Checked { .. })) => {
                        let mut engine = engine;
                        if shed_retained_checker_entries
                            && let FrontierRetained::Checked {
                                checker_entries, ..
                            } = &mut checked
                        {
                            *checker_entries = None;
                        }
                        if !limits.retain_per_module_payloads
                            && let FrontierRetained::Checked {
                                decoded,
                                closure_digests,
                                checker_entries,
                                ..
                            } = &mut checked
                        {
                            *checker_entries = None;
                            decoded.constants = Vec::new();
                            decoded.independent = IndependentReading::Read(Vec::new());
                            decoded.module.const_names = Vec::new();
                            decoded.module.extensions = Vec::new();
                            closure_digests.clear();
                            closure_digests.shrink_to_fit();
                        }
                        let post_sample = sample_memory();
                        if post_sample.limit_bytes.is_some_and(|limit| {
                            post_sample.rss_bytes >= (limit / 20).saturating_mul(17)
                        }) && let Some(eng) = &mut engine
                        {
                            eng.checker_environment = None;
                        }
                        accepted[index] = Some(std::sync::Arc::new(module));
                        for &dep in &mod_dependents[index] {
                            remaining_deps[dep] = remaining_deps[dep].saturating_sub(1);
                            if remaining_deps[dep] == 0 && dep < stop_at {
                                ready_pool.push(dep);
                            }
                        }
                        if !unprojected_base.is_empty()
                            && let Some(projection) =
                                engine.as_ref().and_then(|e| e.checker_environment.as_ref())
                        {
                            let mut newly_covered = Vec::new();
                            unprojected_base.retain(|name| match projection.find(name) {
                                None => true,
                                Some(declaration) => {
                                    newly_covered.push(CheckerConstantEntry::new(
                                        name.clone(),
                                        declaration.clone(),
                                    ));
                                    false
                                }
                            });
                            for entry in newly_covered {
                                let prior = publication_projection
                                    .get_or_insert_with(CheckerConstantEnvironment::empty);
                                let CheckerEnvironmentOutcome::Complete { environment, .. } =
                                    prior.extend(entry, limits.admission.checker.environment)
                                else {
                                    return Err(OleanCheckError::InternalInvariant {
                                        detail: "a checked caller-base projection could not be reassembled",
                                    });
                                };
                                *prior = environment;
                            }
                        }
                        engines.keep(index, engine);
                        retained[index] = Some(checked);
                    }
                    (Some(_), _) => {
                        return Err(OleanCheckError::InternalInvariant {
                            detail: "an accepted module-set member kept no checked record",
                        });
                    }
                    (None, kept) => {
                        if index < stop_at {
                            stop_at = index;
                            stopped = Some((verdict, kept));
                        }
                    }
                }
            }
            drop(job_sender);
            Ok(())
        })?;

        if !decided[..stop_at].iter().all(|done| *done) {
            // Cancelled before the answer was fixed.
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                if threads == 1 {
                    "olean-modules/before-module"
                } else {
                    "olean-modules/scheduled"
                },
            )));
        }
        if let Some((verdict, kept)) = stopped {
            return match (kept, verdict) {
                (Some(FrontierRetained::Failed(error)), _) => Err(error),
                (_, OleanModuleVerdict::Inconclusive(reason)) => Ok(Outcome::Inconclusive(reason)),
                (_, OleanModuleVerdict::InternalFault(fault)) => Ok(Outcome::InternalFault(fault)),
                _ => Err(OleanCheckError::InternalInvariant {
                    detail: "a stopped module-set member kept neither its error nor its non-answer",
                }),
            };
        }
        let mut scheduled = Vec::with_capacity(count);
        for (module, kept) in accepted.into_iter().zip(retained) {
            let (
                Some(module),
                Some(FrontierRetained::Checked {
                    decoded,
                    declarations,
                    closure_digests,
                    checker_entries,
                }),
            ) = (module, kept)
            else {
                return Err(OleanCheckError::InternalInvariant {
                    detail: "a decided module-set member lost its checked record",
                });
            };
            scheduled.push(ScheduledOleanModule {
                module,
                decoded: *decoded,
                declarations,
                closure_digests,
                checker_entries,
            });
        }
        Ok(Outcome::Complete(scheduled))
    }

    /// The serial door's [`CheckedOleanSet`] from modules each checked against its
    /// own closure, visited in the serial order. The environment, roots, rows and
    /// retained checker projection are those of admitting the modules one after
    /// another into this (empty) engine.
    pub fn reassemble_olean_module_set(
        &self,
        names: Vec<Name>,
        scheduled: Vec<ScheduledOleanModule>,
        bound_base: bool,
        options: &KVMap,
        limits: OleanCheckLimits,
    ) -> Result<CheckedOleanSet, OleanCheckError> {
        match self.reassemble_olean_module_set_with_jobs(
            names,
            scheduled,
            bound_base,
            options,
            limits,
            OleanFrontierJobs::SERIAL,
            None,
        )? {
            Outcome::Complete(checked) => Ok(checked),
            Outcome::Inconclusive(_) | Outcome::InternalFault(_) => {
                Err(OleanCheckError::InternalInvariant {
                    detail: "uncancelled .olean reassembly returned non-complete outcome",
                })
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn reassemble_olean_module_set_with_jobs(
        &self,
        names: Vec<Name>,
        scheduled: Vec<ScheduledOleanModule>,
        bound_base: bool,
        options: &KVMap,
        limits: OleanCheckLimits,
        _jobs: OleanFrontierJobs,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<CheckedOleanSet>, OleanCheckError> {
        let invariant = |detail| OleanCheckError::InternalInvariant { detail };
        let base_logical_root = self.logical_root(options);
        let mut environment = self.environment.clone();
        let mut root = base_logical_root;
        let mut admitted_any = false;
        let mut checker_projections_complete = true;
        let mut candidates = Vec::new();
        let mut checked_modules = Vec::new();
        checked_modules
            .try_reserve_exact(scheduled.len())
            .map_err(|_| OleanCheckError::AllocationFailure {
                resource: ".olean checked module records",
                requested: scheduled.len(),
            })?;
        // With `pmap-merkle/2` incremental Merkle-HAMT roots, computing each module's
        // `Environment::logical_root` touches only the O(log_32 N) modified spine directly,
        // eliminating the legacy O(M * N) canonical-name sort and parallel slab re-hashing.
        let keep_per_module = limits.retain_per_module_payloads;

        for (name, scheduled) in names.into_iter().zip(scheduled) {
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                    "olean-modules/reassemble",
                )));
            }
            let ScheduledOleanModule {
                module,
                decoded,
                declarations,
                closure_digests,
                checker_entries,
            } = scheduled;
            let module_base_root = root;
            let declarations = if keep_per_module {
                if closure_digests.len() != decoded.constants.len() {
                    return Err(invariant(
                        "a module's closure digests do not cover its constants",
                    ));
                }
                // A constant the serial environment already holds, while this module's
                // closure did not (or held another copy), is planned differently there.
                let own: BTreeSet<&Name> = module
                    .admitted
                    .iter()
                    .map(|entry| entry.declaration().name())
                    .collect();
                let repeats = decoded
                    .constants
                    .iter()
                    .zip(&closure_digests)
                    .any(|(info, copy)| {
                        environment.entry(info.name()).is_some_and(|present| {
                            own.contains(info.name())
                                || copy.is_none_or(|copy| copy != present.digest())
                        })
                    });
                if repeats {
                    serial_olean_rows(&environment, &decoded, declarations, limits)?
                } else {
                    declarations
                }
            } else {
                declarations
            };
            let mut added = Vec::new();
            for entry in &module.admitted {
                let name = entry.declaration().name();
                if environment.contains(name) {
                    environment = merge_frontier_entry(environment, entry)?;
                } else {
                    environment = environment
                        .with_entry(entry.clone())
                        .map_err(|_| invariant("an absent admitted constant could not be added"))?;
                    added.push(name.clone());
                }
            }
            if !added.is_empty() {
                admitted_any = true;
                if keep_per_module {
                    root = environment.logical_root(options);
                }
                if let Some(checker_entries) = checker_entries {
                    if checker_projections_complete {
                        for name in added {
                            match checker_entries.get(&name) {
                                Some(Ok(Some(entry))) => candidates.push(entry.clone()),
                                Some(Ok(None)) => {}
                                Some(Err(detail)) => return Err(invariant(detail)),
                                None => {
                                    return Err(invariant(
                                        "an admitted constant is missing from its checker projection",
                                    ));
                                }
                            }
                        }
                    }
                } else {
                    checker_projections_complete = false;
                    candidates.clear();
                }
            } else if checker_entries.is_none() {
                checker_projections_complete = false;
                candidates.clear();
            }
            checked_modules.push(CheckedOleanModule {
                name,
                decoded,
                base_logical_root: module_base_root,
                result_logical_root: root,
                declarations,
            });
        }

        if !keep_per_module && admitted_any {
            root = environment.logical_root(options);
        }

        // Serially, every admission extends the retained projection with its own
        // candidate; over an empty base nothing else is ever covered. When host
        // memory pressure shed retained checker entries, or when the closure
        // exceeds the optional retained projection's EnvironmentBudget, omit the
        // optional projection cache so downstream checks re-project only their
        // own cone.
        let checker_environment = if !checker_projections_complete {
            None
        } else if admitted_any && !candidates.is_empty() {
            let mut projection = self.checker_environment.clone().unwrap_or_default();
            let total_constants = projection.len().saturating_add(candidates.len());
            let mut complete = u64::try_from(total_constants)
                .is_ok_and(|count| count <= limits.admission.checker.environment.max_constants);
            if complete {
                for entry in candidates {
                    match projection.extend(entry, limits.admission.checker.environment) {
                        CheckerEnvironmentOutcome::Complete { environment, .. } => {
                            projection = environment;
                        }
                        CheckerEnvironmentOutcome::Inconclusive(_) => {
                            complete = false;
                            break;
                        }
                        CheckerEnvironmentOutcome::Refused { .. }
                        | CheckerEnvironmentOutcome::InternalFault { .. } => {
                            return Err(invariant(
                                "the admitted checker entries could not be reassembled",
                            ));
                        }
                    }
                }
            }
            complete.then_some(projection)
        } else {
            self.checker_environment.clone()
        };
        let mut imported = (*self.imported_modules).clone();
        imported.extend(checked_modules.iter().map(|module| module.name.clone()));
        let mut dependencies = (*self.imported_module_dependencies).clone();
        for module in &checked_modules {
            dependencies.insert(
                module.name.clone(),
                module
                    .decoded
                    .module
                    .imports
                    .iter()
                    .map(|import| import.module.clone())
                    .collect(),
            );
        }
        let imported_environment = bound_base.then(|| environment.clone());
        let engine = Admitted {
            environment,
            checker_environment,
            imported_modules: std::sync::Arc::new(imported),
            imported_environment,
            imported_module_dependencies: std::sync::Arc::new(dependencies),
            executable_opaques: std::sync::Arc::clone(&self.executable_opaques),
            runtime_initializers: std::sync::Arc::clone(&self.runtime_initializers),
            options: if admitted_any {
                options.clone()
            } else {
                self.options.clone()
            },
        };
        Ok(Outcome::Complete(CheckedOleanSet {
            engine,
            base_logical_root,
            result_logical_root: root,
            modules: checked_modules,
        }))
    }

    /// Check one frontier module against its import closure's environment.
    pub fn frontier_check_module(
        &self,
        job: FrontierJob,
        options: &KVMap,
        limits: OleanCheckLimits,
    ) -> FrontierDone {
        self.frontier_check_module_with_budget(
            job,
            options,
            limits,
            FrontierWorkerContext::default(),
        )
    }

    fn frontier_check_module_with_budget(
        &self,
        job: FrontierJob,
        options: &KVMap,
        limits: OleanCheckLimits,
        context: FrontierWorkerContext<'_>,
    ) -> FrontierDone {
        let started = std::time::Instant::now();
        let (index, retain) = (job.index, job.retain);
        frontier_guarded(index, retain, started, || {
            self.frontier_check_module_unguarded(job, options, limits, started, context)
        })
    }

    fn frontier_check_module_unguarded(
        &self,
        job: FrontierJob,
        options: &KVMap,
        limits: OleanCheckLimits,
        started: std::time::Instant,
        context: FrontierWorkerContext<'_>,
    ) -> FrontierDone {
        let index = job.index;
        let retain = job.retain;
        let retain_checker_entries = job.retain_checker_entries;
        let (decoded_bytes, closure_delta_bytes) = if retain {
            (0, 0)
        } else {
            (
                decoded_olean_image_bytes(&job.artifact),
                frontier_closure_merge_delta_bytes(&job),
            )
        };
        let finish = |verdict: OleanModuleVerdict,
                      accepted: Option<(FrontierAccepted, Admitted)>,
                      retained: Option<FrontierRetained>,
                      memory: OleanFrontierMemoryAttribution,
                      policy_summary: CheckerPolicySummary| {
            let (accepted, engine) = accepted.unzip();
            FrontierDone {
                index,
                verdict,
                host_memory_refusal: false,
                accepted,
                engine,
                elapsed: started.elapsed(),
                retained,
                memory,
                policy_summary,
            }
        };
        let empty_policy_summary = CheckerPolicySummary::empty(limits.admission.policy);
        let failed = |error: OleanCheckError, k1_delta: u64, checker_bytes: u64| {
            let host_memory_refusal = olean_host_memory_refusal(&error);
            let retained = retain.then(|| FrontierRetained::Failed(error.clone()));
            let mut done = finish(
                frontier_error_verdict(error),
                None,
                retained,
                OleanFrontierMemoryAttribution::from_components(
                    0,
                    k1_delta,
                    checker_bytes,
                    decoded_bytes,
                    0,
                    0,
                ),
                empty_policy_summary,
            );
            done.host_memory_refusal = host_memory_refusal;
            done
        };
        let engine = match self.frontier_closure_engine(&job) {
            Ok(engine) => engine,
            Err(error) => return failed(error, closure_delta_bytes, 0),
        };
        let FrontierJob {
            position,
            name,
            artifact,
            base,
            closure,
            ..
        } = job;
        // Release the worker's extra Arc handle to the inherited base engine
        // before admission begins, so shedding `checker_environment` inside the
        // declaration loop can actually drop the inherited projection.
        drop(base);
        drop(closure);
        let start = engine.environment.clone();
        let mut checker_bytes = 0_u64;
        match engine.into_check_decoded_olean_unrooted_measured_with_budget(
            artifact,
            options,
            limits,
            &mut checker_bytes,
            context.intra_budget,
            context.projection_cache,
        ) {
            Ok(Outcome::Complete(checked)) => {
                if let Some(observe) = context.observer {
                    observe(&name, &start, &checked.decoded, &checked.declarations);
                }
                let declarations = checked.declarations.len();
                let policy_summary = CheckerPolicySummary::from_declarations(
                    limits.admission.policy,
                    &checked.declarations,
                );
                let admitted: Vec<EnvironmentEntry> = checked
                    .decoded
                    .constants
                    .iter()
                    .filter(|info| !start.contains(info.name()))
                    .filter_map(|info| checked.engine.environment.entry(info.name()))
                    .collect();
                let (admitted_bytes, k1_delta_bytes) = if retain {
                    (0, 0)
                } else {
                    let admitted_bytes = environment_entries_bytes(&admitted);
                    (
                        admitted_bytes,
                        closure_delta_bytes.saturating_add(
                            admitted_bytes
                                .saturating_add((admitted.len() as u64).saturating_mul(64)),
                        ),
                    )
                };
                let mut engine = checked.engine;
                let mut imported = (*engine.imported_modules).clone();
                imported.insert(name.clone());
                engine.imported_modules = std::sync::Arc::new(imported);
                let retained = retain.then(|| {
                    let mut decoded = checked.decoded;
                    let (closure_digests, checker_entries) = if limits.retain_per_module_payloads {
                        (
                            decoded
                                .constants
                                .iter()
                                .map(|info| {
                                    engine.environment.entry(info.name()).map(|e| e.digest())
                                })
                                .collect(),
                            retain_checker_entries
                                .then(|| frontier_checker_entries(&engine, &admitted, limits)),
                        )
                    } else {
                        // Shed per-module decoded payloads right on the worker
                        // thread so deallocation scales across workers instead
                        // of stalling the single coordinator thread.
                        decoded.constants = Vec::new();
                        decoded.independent = IndependentReading::Read(Vec::new());
                        decoded.module.const_names = Vec::new();
                        decoded.module.extensions = Vec::new();
                        (Vec::new(), None)
                    };
                    FrontierRetained::Checked {
                        closure_digests,
                        checker_entries,
                        decoded: Box::new(decoded),
                        declarations: checked.declarations,
                    }
                });
                finish(
                    OleanModuleVerdict::Accepted { declarations },
                    Some((
                        FrontierAccepted {
                            index,
                            position,
                            name,
                            admitted,
                        },
                        engine,
                    )),
                    retained,
                    OleanFrontierMemoryAttribution::from_components(
                        0,
                        k1_delta_bytes,
                        checker_bytes,
                        decoded_bytes,
                        admitted_bytes,
                        0,
                    ),
                    policy_summary,
                )
            }
            Ok(Outcome::Inconclusive(reason)) => finish(
                OleanModuleVerdict::Inconclusive(reason),
                None,
                None,
                OleanFrontierMemoryAttribution::from_components(
                    0,
                    closure_delta_bytes,
                    checker_bytes,
                    decoded_bytes,
                    0,
                    0,
                ),
                empty_policy_summary,
            ),
            Ok(Outcome::InternalFault(fault)) => finish(
                OleanModuleVerdict::InternalFault(fault),
                None,
                None,
                OleanFrontierMemoryAttribution::from_components(
                    0,
                    closure_delta_bytes,
                    checker_bytes,
                    decoded_bytes,
                    0,
                    0,
                ),
                empty_policy_summary,
            ),
            Err(error) => failed(error, closure_delta_bytes, checker_bytes),
        }
    }

    /// The engine a frontier module is checked with: its import with the largest
    /// closure (the earlier on a tie), plus what the rest of its closure admitted.
    pub fn frontier_closure_engine(&self, job: &FrontierJob) -> Result<Admitted, OleanCheckError> {
        let Some(base) = &job.base else {
            return Ok(self.clone());
        };
        let mut engine = (*base.engine).clone();
        let mut environment = engine.environment.clone();
        let mut imported = (*engine.imported_modules).clone();
        for module in &job.closure {
            if base.closure.contains(&module.index) {
                continue;
            }
            for entry in &module.admitted {
                environment = merge_frontier_entry(environment, entry)?;
            }
            imported.insert(module.name.clone());
        }
        engine.environment = environment;
        engine.imported_modules = std::sync::Arc::new(imported);
        Ok(engine)
    }

    /// Decode a closed set of named `.olean` modules and return them in the
    /// deterministic import-topological order both import trust levels use.
    ///
    /// Every direct import must name another input row, and a name declared by
    /// several modules must be a repeat the Reference's import accepts
    /// (`subsumesInfo`); nothing is admitted here.
    pub fn decode_olean_module_set(
        &self,
        modules: &[OleanModuleInput<'_>],
        limits: OleanCheckLimits,
        reading: CheckerReading,
        jobs: OleanFrontierJobs,
    ) -> Result<Vec<(Name, DecodedOlean)>, OleanCheckError> {
        let owners = olean_module_owners(modules, limits)?;

        let mut decoded = Vec::new();
        decoded.try_reserve_exact(modules.len()).map_err(|_| {
            OleanCheckError::AllocationFailure {
                resource: ".olean decoded module set",
                requested: modules.len(),
            }
        })?;
        for (module, artifact) in modules
            .iter()
            .zip(decode_olean_module_inputs(modules, limits, reading, jobs)?)
        {
            decoded.push(Some((module.name.clone(), artifact.result?)));
        }

        // The per-module companion guard (see `decode_olean_module_artifacts`)
        // proves no single module loses a declaration its exported part
        // declared. It says nothing about the SET: two modules can decode to
        // declarations sharing a name, and at corpus scale they do. Across the
        // 2,431 pinned modules that carry a complete chain, 215,111 per-module
        // constants collapse to 214,919 distinct names — 128 names are declared
        // by more than one module, all re-generated `eq_N` and `congr_simp`
        // lemmas.
        //
        // A repeat is therefore NOT a fault by itself, and refusing one would
        // reject the real corpus. Nor does a repeat need to be byte-identical:
        // the Reference's import accepts one copy that subsumes the other
        // (`subsumesInfo`: the same name, level parameters, and a statement
        // equal up to binder names and binder info, with the kind rules in
        // `olean_imports`), and the pinned `Init` closure carries 16 such pairs:
        // identical statements, different proof terms, so the per-module plan
        // rechecks each repeat's own proof. A repeat that
        // neither side subsumes is a fault: the set has no single meaning for
        // that name, and admission in dependency order would let whichever
        // module sorted first silently win while the loser surfaced as an
        // already-declared rejection from the kernel — attributing to the
        // kernel what is a property of the input. This names both modules
        // instead, at decode time.
        let mut declared: BTreeMap<&Name, (&Name, &ConstantInfo)> = BTreeMap::new();
        for entry in &decoded {
            let Some((module_name, artifact)) = entry.as_ref() else {
                return Err(OleanCheckError::InternalInvariant {
                    detail: "decoded module disappeared before the set-wide declaration scan",
                });
            };
            for info in &artifact.constants {
                match declared.get(info.name()) {
                    Some(&(owner, previous)) if previous != info => {
                        let lookup = |name: &Name| {
                            declared
                                .get(name)
                                .map(|entry| entry.1)
                                .or_else(|| self.environment.find(name))
                        };
                        if !olean_imports::subsumes_info(&lookup, previous, info)
                            && !olean_imports::subsumes_info(&lookup, info, previous)
                        {
                            return Err(OleanCheckError::ConflictingModuleDeclaration {
                                name: info.name().clone(),
                                first_module: owner.clone(),
                                second_module: module_name.clone(),
                            });
                        }
                    }
                    // An identical or subsuming repeat is coherent. Keep the
                    // first owner so a later conflict is reported against it;
                    // the per-module plan rechecks a subsuming copy's body.
                    Some(_) => {}
                    None => {
                        declared.insert(info.name(), (module_name, info));
                    }
                }
            }
        }

        let mut remaining = vec![0_usize; modules.len()];
        let mut dependents = vec![Vec::new(); modules.len()];
        for (index, module) in decoded.iter().enumerate() {
            let Some((_, artifact)) = module.as_ref() else {
                return Err(OleanCheckError::InternalInvariant {
                    detail: "decoded module disappeared before planning",
                });
            };
            let mut missing = BTreeSet::new();
            let mut dependencies = BTreeSet::new();
            for import in &artifact.module.imports {
                match owners.get(&import.module).copied() {
                    Some(owner) if owner != index => {
                        dependencies.insert(owner);
                    }
                    Some(_) => {
                        dependencies.insert(index);
                    }
                    None => {
                        missing.insert(import.module.clone());
                    }
                }
            }
            if !missing.is_empty() {
                let Some(input) = modules.get(index) else {
                    return Err(OleanCheckError::InternalInvariant {
                        detail: "decoded module has no corresponding input",
                    });
                };
                return Err(OleanCheckError::MissingModuleImports {
                    module: input.name.clone(),
                    imports: missing.into_iter().collect(),
                });
            }
            remaining[index] = dependencies.len();
            for dependency in dependencies {
                dependents[dependency].push(index);
            }
        }

        let mut ready: BTreeSet<Name> = modules
            .iter()
            .enumerate()
            .filter(|(index, _)| remaining[*index] == 0)
            .map(|(_, module)| module.name.clone())
            .collect();
        let mut order = Vec::new();
        order
            .try_reserve_exact(modules.len())
            .map_err(|_| OleanCheckError::AllocationFailure {
                resource: ".olean module order",
                requested: modules.len(),
            })?;
        while let Some(name) = ready.pop_first() {
            let Some(&index) = owners.get(&name) else {
                return Err(OleanCheckError::InternalInvariant {
                    detail: "ready module has no owner",
                });
            };
            order.push(index);
            let Some(next) = dependents.get(index) else {
                return Err(OleanCheckError::InternalInvariant {
                    detail: "module owner is outside the dependent table",
                });
            };
            for dependent in next {
                let Some(count) = remaining.get_mut(*dependent) else {
                    return Err(OleanCheckError::InternalInvariant {
                        detail: "dependent module is outside the remaining table",
                    });
                };
                *count = count
                    .checked_sub(1)
                    .ok_or(OleanCheckError::InternalInvariant {
                        detail: "module dependency count underflowed",
                    })?;
                if *count == 0 {
                    let Some(module) = modules.get(*dependent) else {
                        return Err(OleanCheckError::InternalInvariant {
                            detail: "ready dependent is outside the module table",
                        });
                    };
                    ready.insert(module.name.clone());
                }
            }
        }
        if order.len() != modules.len() {
            return Err(OleanCheckError::ModuleImportCycle {
                modules: modules
                    .iter()
                    .enumerate()
                    .filter(|(index, _)| remaining[*index] != 0)
                    .map(|(_, module)| module.name.clone())
                    .collect(),
            });
        }

        let mut ordered = Vec::new();
        ordered
            .try_reserve_exact(order.len())
            .map_err(|_| OleanCheckError::AllocationFailure {
                resource: ".olean ordered module set",
                requested: order.len(),
            })?;
        for index in order {
            let Some(slot) = decoded.get_mut(index) else {
                return Err(OleanCheckError::InternalInvariant {
                    detail: "topological module is outside the decoded table",
                });
            };
            let Some(module) = slot.take() else {
                return Err(OleanCheckError::InternalInvariant {
                    detail: "topological module was consumed more than once",
                });
            };
            ordered.push(module);
        }
        Ok(ordered)
    }

    pub fn check_decoded_olean(
        &self,
        decoded: DecodedOlean,
        options: &KVMap,
        limits: OleanCheckLimits,
    ) -> Result<Outcome<CheckedOlean>, OleanCheckError> {
        let checked = match self.check_decoded_olean_unrooted(decoded, options, limits)? {
            Outcome::Complete(checked) => checked,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let base_logical_root = self.logical_root(options);
        let result_logical_root = if checked.unchanged {
            base_logical_root
        } else {
            checked.engine.logical_root(options)
        };
        Ok(Outcome::Complete(CheckedOlean {
            engine: checked.engine,
            decoded: checked.decoded,
            base_logical_root,
            result_logical_root,
            declarations: checked.declarations,
        }))
    }

    /// [`Engine::check_decoded_olean`] without the two whole-environment logical
    /// roots, for the frontier, whose rows carry neither. Each root encodes and
    /// hashes every constant of the environment, which on a Mathlib-sized closure
    /// is a large share of a small module's check.
    fn check_decoded_olean_unrooted(
        &self,
        decoded: DecodedOlean,
        options: &KVMap,
        limits: OleanCheckLimits,
    ) -> Result<Outcome<UnrootedOlean>, OleanCheckError> {
        let mut checker_bytes = 0_u64;
        self.check_decoded_olean_unrooted_measured(decoded, options, limits, &mut checker_bytes)
    }

    fn check_decoded_olean_unrooted_measured(
        &self,
        decoded: DecodedOlean,
        options: &KVMap,
        limits: OleanCheckLimits,
        checker_bytes: &mut u64,
    ) -> Result<Outcome<UnrootedOlean>, OleanCheckError> {
        self.clone().into_check_decoded_olean_unrooted_measured(
            decoded,
            options,
            limits,
            checker_bytes,
        )
    }

    fn into_check_decoded_olean_unrooted_measured(
        self,
        decoded: DecodedOlean,
        options: &KVMap,
        limits: OleanCheckLimits,
        checker_bytes: &mut u64,
    ) -> Result<Outcome<UnrootedOlean>, OleanCheckError> {
        self.into_check_decoded_olean_unrooted_measured_with_budget(
            decoded,
            options,
            limits,
            checker_bytes,
            None,
            None,
        )
    }

    fn into_check_decoded_olean_unrooted_measured_with_budget(
        self,
        decoded: DecodedOlean,
        options: &KVMap,
        limits: OleanCheckLimits,
        checker_bytes: &mut u64,
        intra_budget: Option<&IntraModuleBudget>,
        projection_cache: Option<&CheckerProjectionCache>,
    ) -> Result<Outcome<UnrootedOlean>, OleanCheckError> {
        let plan = plan_olean_declarations(&self.environment, &decoded.constants, limits)?;
        // The checker seat judges each declaration against its own reading of the
        // artifact (bead `franken_lean-z8j.1.14`); without one it has no
        // independent answer about any of them.
        let readings = match ArtifactReadings::for_module(&decoded, limits.admission.checker.decode)
        {
            Ok(readings) => readings,
            Err(error) => return error.into_nonanswer(),
        };
        // A constant already present is reported checked because the primary
        // decode equals one admitted earlier, and no council reviews it.
        if !plan.already_present.is_empty() {
            let by_name: BTreeMap<&Name, &ConstantInfo> = decoded
                .constants
                .iter()
                .map(|info| (info.name(), info))
                .collect();
            for (name, _) in &plan.already_present {
                let Some(info) = by_name.get(name) else {
                    return Err(OleanCheckError::InternalInvariant {
                        detail: "an already-present declaration is not in the decoded table",
                    });
                };
                if let Some(objection) = readings.objection(info, limits.admission.checker.decode) {
                    return unreviewed_reading_refusal(name, objection);
                }
            }
        }
        let reading = ReadingCheck::Artifact(&readings);
        if plan.order.is_empty() {
            if limits.admission.policy == VerificationPolicy::Paranoid {
                return Ok(Outcome::Inconclusive(Inconclusive::dependency_unavailable(
                    PARANOID_WITNESS_UNAVAILABLE_REASON,
                )));
            }
            let mut checked: Vec<OleanCheckedDeclaration> = plan
                .already_present
                .into_iter()
                .map(|(name, checker)| OleanCheckedDeclaration {
                    name,
                    checker: Some(checker),
                    policy_decision: None,
                    k1_step_floor: false,
                })
                .collect();
            match self.recheck_subsumed_repeats_measured(
                plan.subsumed,
                options,
                limits.admission,
                reading,
                checker_bytes,
            )? {
                Outcome::Complete(rechecked) => checked.extend(rechecked),
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
            return Ok(Outcome::Complete(UnrootedOlean {
                engine: self,
                decoded,
                declarations: checked,
                unchanged: true,
            }));
        }

        let (engine, checkers) = if let Some(budget) = intra_budget {
            match self.into_admit_planned_waves_unrooted_measured(
                &plan,
                options,
                limits.admission,
                reading,
                checker_bytes,
                budget,
                projection_cache,
            )? {
                Outcome::Complete(admitted) => admitted,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        } else {
            let mut declarations = Vec::new();
            declarations
                .try_reserve_exact(plan.order.len())
                .map_err(|_| OleanCheckError::AllocationFailure {
                    resource: ".olean declaration batch",
                    requested: plan.order.len(),
                })?;
            for index in &plan.order {
                let Some(unit) = plan.units.get(*index) else {
                    return Err(OleanCheckError::InternalInvariant {
                        detail: "planned declaration unit is outside the unit table",
                    });
                };
                declarations.push(unit.declaration.clone());
            }
            match self
                .into_admit_declarations_unrooted_measured_cached(
                    declarations.into_iter(),
                    options,
                    limits.admission,
                    reading,
                    checker_bytes,
                    BatchAdmissionHooks {
                        memory: &HostProcessMemorySource,
                        on_start: None,
                    },
                    projection_cache,
                )
                .map_err(OleanCheckError::Admission)?
            {
                Outcome::Complete(admitted) => admitted,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        };
        if checkers.len() != plan.order.len() {
            return Err(OleanCheckError::InternalInvariant {
                detail: "admission result count differs from the authority-unit plan",
            });
        }
        let mut checked = Vec::new();
        checked
            .try_reserve_exact(decoded.constants.len())
            .map_err(|_| OleanCheckError::AllocationFailure {
                resource: ".olean completed declaration records",
                requested: decoded.constants.len(),
            })?;
        for (unit_index, outcome) in plan.order.iter().zip(&checkers) {
            let Some(unit) = plan.units.get(*unit_index) else {
                return Err(OleanCheckError::InternalInvariant {
                    detail: "completed declaration unit is outside the unit table",
                });
            };
            for name in &unit.names {
                checked.push(OleanCheckedDeclaration {
                    name: name.clone(),
                    checker: outcome.checker,
                    policy_decision: Some(outcome.policy_decision),
                    k1_step_floor: outcome.k1_step_floor,
                });
            }
        }
        for (name, checker) in plan.already_present {
            checked.push(OleanCheckedDeclaration {
                name,
                checker: Some(checker),
                policy_decision: None,
                k1_step_floor: false,
            });
        }
        match engine.recheck_subsumed_repeats_measured(
            plan.subsumed,
            options,
            limits.admission,
            reading,
            checker_bytes,
        )? {
            Outcome::Complete(rechecked) => checked.extend(rechecked),
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        }
        if checked.len() != decoded.constants.len() {
            return Err(OleanCheckError::InternalInvariant {
                detail: "checked declaration count differs from the decoded declaration table",
            });
        }
        Ok(Outcome::Complete(UnrootedOlean {
            engine,
            decoded,
            declarations: checked,
            unchanged: false,
        }))
    }

    /// Check the body of each repeat the Reference's import accepts over an
    /// already admitted copy (`subsumesInfo`), so that "checked" stays literal.
    ///
    /// A theorem is admitted under a fresh scratch name against this engine and
    /// the successor is discarded: the published environment keeps the first
    /// copy. An axiom repeat has no body, and its statement is equal up to
    /// binder names and binder info to one already checked.
    ///
    /// Each repeat is compared with the checker's own reading as the artifact
    /// states it, before any renaming: a theorem's council then carries that
    /// comparison, and an axiom repeat, which no council reviews, is refused on a
    /// difference here.
    pub fn recheck_subsumed_repeats(
        &self,
        repeats: Vec<ConstantInfo>,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        reading: ReadingCheck<'_>,
    ) -> Result<Outcome<Vec<OleanCheckedDeclaration>>, OleanCheckError> {
        let mut checker_bytes = 0_u64;
        self.recheck_subsumed_repeats_measured(
            repeats,
            options,
            limits,
            reading,
            &mut checker_bytes,
        )
    }

    fn recheck_subsumed_repeats_measured(
        &self,
        repeats: Vec<ConstantInfo>,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        reading: ReadingCheck<'_>,
        checker_bytes: &mut u64,
    ) -> Result<Outcome<Vec<OleanCheckedDeclaration>>, OleanCheckError> {
        let mut checked = Vec::new();
        for repeat in repeats {
            let name = repeat.name().clone();
            let objection = match reading {
                ReadingCheck::Artifact(readings) => {
                    readings.objection(&repeat, limits.checker.decode)
                }
                ReadingCheck::Unread | ReadingCheck::Settled(_) => None,
            };
            let (checker, policy_decision, k1_step_floor) = match repeat {
                ConstantInfo::Thm(mut theorem) => {
                    // Hash the original unrenamed theorem so policy selection and
                    // `CheckerSelectionDecision` stay invariant across serial vs.
                    // scheduled import orders (FL-INV-01).
                    let original_content =
                        declaration_content_digest(&Declaration::Thm(theorem.clone()));
                    let mut scratch = Name::str(name.clone(), "_fln_subsumed_repeat");
                    let mut suffix = 0_u64;
                    while self.environment.contains(&scratch) {
                        suffix += 1;
                        scratch =
                            Name::num(Name::str(name.clone(), "_fln_subsumed_repeat"), suffix);
                    }
                    theorem.base.name = scratch.clone();
                    for member in &mut theorem.all {
                        if *member == name {
                            *member = scratch.clone();
                        }
                    }
                    let reading = match reading {
                        ReadingCheck::Artifact(_) => ReadingCheck::Settled(objection.as_ref()),
                        other => other,
                    };
                    let mut repeat_bytes = (0_u64, 0_u64);
                    match self
                        .admit_declaration_unrooted_measured(
                            Declaration::Thm(theorem),
                            options,
                            limits,
                            reading,
                            Some(original_content),
                            &mut repeat_bytes,
                            None,
                        )
                        .map_err(OleanCheckError::Admission)?
                    {
                        Outcome::Complete(admission) => {
                            *checker_bytes =
                                (*checker_bytes).max(repeat_bytes.0.saturating_add(repeat_bytes.1));
                            (
                                admission.checker,
                                Some(admission.policy_decision),
                                admission.k1_step_floor,
                            )
                        }
                        Outcome::Inconclusive(reason) => {
                            *checker_bytes =
                                (*checker_bytes).max(repeat_bytes.0.saturating_add(repeat_bytes.1));
                            return Ok(Outcome::Inconclusive(reason));
                        }
                        Outcome::InternalFault(fault) => {
                            *checker_bytes =
                                (*checker_bytes).max(repeat_bytes.0.saturating_add(repeat_bytes.1));
                            return Ok(Outcome::InternalFault(fault));
                        }
                    }
                }
                ConstantInfo::Axiom(_) => {
                    if let Some(objection) = objection {
                        return unreviewed_reading_refusal(&name, objection);
                    }
                    if limits.policy == VerificationPolicy::Paranoid {
                        return Err(OleanCheckError::Admission(
                            EngineAdmissionError::CouncilNoAnswer {
                                summary: format!(
                                    "paranoid-second-witness: {PARANOID_WITNESS_UNAVAILABLE_REASON}"
                                ),
                            },
                        ));
                    }
                    (
                        Some(CheckerAgreement {
                            schema: "fln-checker/v1",
                            ground: CheckerAdmissionGround::AxiomPreamble,
                        }),
                        None,
                        false,
                    )
                }
                _ => {
                    return Err(OleanCheckError::InternalInvariant {
                        detail: "only theorems and axioms can subsume an admitted repeat",
                    });
                }
            };
            checked.push(OleanCheckedDeclaration {
                name,
                checker,
                policy_decision,
                k1_step_floor,
            });
        }
        Ok(Outcome::Complete(checked))
    }

    /// Admit and publish one declaration without compiling or executing it.
    ///
    /// This is the environment-building counterpart to
    /// [`Self::execute_definition`]. It currently accepts the declaration kinds
    /// on which both K1 and the independent checker can issue a completed
    /// verdict: axioms, definitions, theorems, opaques, non-safe mutual
    /// definition blocks, the fixed quotient initialization unit, and safe,
    /// nonrecursive, non-nested, parameter-free `Type` inductives with bounded
    /// constructor fields. Other inductive families remain checker
    /// non-answers until an independent complete-unit ground exists for them.
    ///
    /// Success returns a new immutable engine snapshot. A rejection,
    /// independent-checker non-answer, duplicate, resource stop, or internal
    /// fault exposes no successor and leaves `self` unchanged.
    pub fn admit_declaration(
        &self,
        declaration: Declaration,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<DeclarationAdmission>, EngineAdmissionError> {
        self.admit_declaration_checked_before(declaration, options, limits, &[])
    }

    /// [`Self::admit_declaration`], which first asks whether both seats have accepted the
    /// declaration `before`, in a snapshot of this environment or of a draft of it, and publishes
    /// that admission if so. Each part of `before` is about one line of environments.
    pub fn admit_declaration_checked_before(
        &self,
        declaration: Declaration,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        before: &[snapshot::CheckedBefore<'_>],
    ) -> Result<Outcome<DeclarationAdmission>, EngineAdmissionError> {
        let published = before
            .iter()
            .find_map(|before| before.publish(self, &declaration, options, limits));
        let admitted = match published {
            Some((mut engine, checker)) => {
                engine.options = options.clone();
                Outcome::Complete((engine, declaration, checker))
            }
            None => self.admit_source(declaration, options, limits)?,
        };
        Ok(
            admitted.map_complete(|(engine, declaration, checker)| DeclarationAdmission {
                base_logical_root: self.environment.deferred_root(options),
                result_logical_root: engine.environment.deferred_root(options),
                engine,
                declaration,
                checker,
            }),
        )
    }

    /// What stands for an admission in a draft of a file ([`fln_env::environment::draft`]): the
    /// constant is there, and no seat has looked at it. The successor is a draft from here on.
    /// `None` if the name is taken, or if the declaration is of several constants.
    pub fn assume(
        &self,
        declaration: &Declaration,
        options: &KVMap,
    ) -> Option<DeclarationAdmission> {
        let info = match declaration {
            Declaration::Axiom(axiom) => ConstantInfo::Axiom(axiom.clone()),
            Declaration::Defn(definition) => ConstantInfo::Defn(definition.clone()),
            Declaration::Thm(theorem) => ConstantInfo::Thm(theorem.clone()),
            Declaration::Opaque(opaque) => ConstantInfo::Opaque(opaque.clone()),
            _ => return None,
        };
        let mut engine = self.clone();
        engine.environment = self.environment.with_unchecked(info).ok()?;
        Some(DeclarationAdmission {
            base_logical_root: self.environment.deferred_root(options),
            result_logical_root: engine.environment.deferred_root(options),
            engine,
            declaration: declaration.clone(),
            checker: CheckerAgreement {
                schema: "fln.draft/unchecked",
                ground: CheckerAdmissionGround::AxiomPreamble,
            },
        })
    }

    /// Recheck a source declaration in a new import world. Source replay
    /// consumes only the successor, so leave the two whole-environment root
    /// computations to callers that need a transition receipt.
    pub fn replay_declaration(
        &self,
        declaration: Declaration,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<Self>, EngineAdmissionError> {
        let admitted = self.admit_source(declaration, options, limits)?;
        Ok(admitted.map_complete(|(engine, _, _)| engine))
    }

    /// Both source paths require an actual independent checker verdict and
    /// install the same executable opaque bodies. Artifact admission has
    /// separate reading and implementation-selection rules.
    fn admit_source(
        &self,
        declaration: Declaration,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<(Self, Declaration, CheckerAgreement)>, EngineAdmissionError> {
        if !matches!(
            limits.policy,
            VerificationPolicy::Release | VerificationPolicy::Paranoid
        ) {
            return Err(EngineAdmissionError::CheckerBridge {
                detail: format!(
                    "admit_declaration requires Release or Paranoid policy for unconditional independent-checker agreement (got {}); use check_olean_* or admit_declaration_unrooted for sampled policies",
                    limits.policy
                ),
            });
        }
        let outcome = if is_worth_two_threads(&declaration) {
            self.admit_declaration_unrooted_concurrent_release(
                declaration,
                options,
                limits,
                ReadingCheck::Unread,
                &mut (0, 0),
                limits.kernel.calibration().stack_bytes(),
                source_projections(limits.checker),
            )?
        } else {
            self.admit_declaration_unrooted_measured(
                declaration,
                options,
                limits,
                ReadingCheck::Unread,
                None,
                &mut (0, 0),
                source_projections(limits.checker),
            )?
        };
        let mut admitted = match outcome {
            Outcome::Complete(admitted) => admitted,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let checker = admitted.checker.ok_or_else(|| EngineAdmissionError::CheckerBridge {
            detail: "admit_declaration requires a full-policy independent-checker agreement; use check_olean_* or admit_declaration_unrooted for sampled policies".to_owned(),
        })?;
        // No artifact metadata exists for a handed declaration, so its value is
        // what the pin's compiler runs (`toDecl`, `value? (allowOpaque := true)`).
        if let Declaration::Opaque(value) = &admitted.declaration {
            let mut names = (*self.executable_opaques).clone();
            names.insert(value.base.name.clone());
            admitted.engine.executable_opaques = std::sync::Arc::new(names);
        }
        Ok(Outcome::Complete((
            admitted.engine,
            admitted.declaration,
            checker,
        )))
    }

    /// [`Self::admit_declaration`] without the two logical roots. Each root is a
    /// pass over the whole environment (every constant's name encoded and sorted),
    /// about 0.8 s at Mathlib's 133K constants; the `.olean` check admits a module
    /// one declaration at a time and reads neither, so it pays for them nowhere.
    ///
    /// `reading` is what the checker seat compares the declaration against: an
    /// `.olean` declaration must be the one the checker itself read from the
    /// artifact (bead `franken_lean-z8j.1.14`).
    pub fn admit_declaration_unrooted(
        &self,
        declaration: Declaration,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        reading: ReadingCheck<'_>,
    ) -> Result<Outcome<UnrootedAdmission>, EngineAdmissionError> {
        let mut checker_bytes = (0_u64, 0_u64);
        self.admit_declaration_unrooted_measured(
            declaration,
            options,
            limits,
            reading,
            None,
            &mut checker_bytes,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn admit_declaration_unrooted_measured(
        &self,
        declaration: Declaration,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        reading: ReadingCheck<'_>,
        content_override: Option<CheckerContentDigest>,
        checker_bytes: &mut (u64, u64),
        projection_cache: Option<&CheckerProjectionCache>,
    ) -> Result<Outcome<UnrootedAdmission>, EngineAdmissionError> {
        if !matches!(
            declaration,
            Declaration::Axiom(_)
                | Declaration::Defn(_)
                | Declaration::Thm(_)
                | Declaration::Opaque(_)
                | Declaration::Mutual(_)
                | Declaration::Inductive(_)
                | Declaration::Quotient(_)
        ) {
            return Err(EngineAdmissionError::UnsupportedDeclaration {
                kind: declaration_kind(&declaration),
            });
        }

        // Run K1 first so its deterministic step count feeds the §8.3c
        // high-risk floor (`k1_steps_used > limits.high_risk_k1_steps`) and
        // K1 rejections stop immediately without spending checker CPU.
        let admitted = match admit(&self.environment, declaration.clone(), limits.kernel) {
            Outcome::Complete(admitted) => admitted,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let k1_steps_used = match &admitted {
            fln_kernel::capability::Admitted::Accepted(reviewable) => {
                reviewable.consumption().steps_used
            }
            fln_kernel::capability::Admitted::Rejected { .. } => {
                return match convene(&Council::nobody_was_asked(), admitted) {
                    CouncilOutcome::KernelRejected { class, message, .. } => {
                        Err(EngineAdmissionError::KernelRejected { class, message })
                    }
                    _ => Err(EngineAdmissionError::CheckerBridge {
                        detail: "rejected kernel verdict did not produce KernelRejected".to_owned(),
                    }),
                };
            }
        };

        let (selected, sampled_decision, k1_step_floor) = match limits.policy {
            VerificationPolicy::Release | VerificationPolicy::Paranoid => (true, None, false),
            VerificationPolicy::Standard | VerificationPolicy::CompatBench => {
                let content =
                    content_override.unwrap_or_else(|| declaration_content_digest(&declaration));
                let risks = classify_declaration_risks(&declaration);
                let mut decision = CheckerPolicyV1.decide(limits.policy, content, risks);
                let k1_step_floor = k1_steps_used > limits.high_risk_k1_steps;
                if k1_step_floor && !decision.selected {
                    decision.selected = true;
                    decision.reason = CheckerSelectionReason::HighRiskFloor;
                }
                (decision.selected, Some(decision), k1_step_floor)
            }
        };

        let (checked, checker, checker_environment) = if selected {
            let checker_review = review_with_independent_checker(
                &self.environment,
                self.checker_environment.as_ref(),
                &declaration,
                limits.checker,
                reading,
                projection_cache,
            );
            checker_bytes.0 = checker_bytes
                .0
                .saturating_add(checker_review.retained_delta_bytes);
            checker_bytes.1 = checker_bytes.1.max(checker_review.candidate_bytes);
            let council = if limits.policy == VerificationPolicy::Paranoid {
                let mut seats = checker_review.council.seats().to_vec();
                seats.push(Seat::new(
                    "paranoid-second-witness",
                    SeatOrigin::FrankenLeanEngine,
                    SeatBounds::not_established(
                        "paranoid policy requires a second kernel lane (K2) or external witness",
                    ),
                    SeatVerdict::NoAnswer {
                        reason: PARANOID_WITNESS_UNAVAILABLE_REASON.to_owned(),
                    },
                ));
                Council::of(seats)
            } else {
                checker_review.council
            };
            let checked = match convene(&council, admitted) {
                CouncilOutcome::Agreed(checked) => checked,
                CouncilOutcome::KernelRejected { class, message, .. } => {
                    return Err(EngineAdmissionError::KernelRejected { class, message });
                }
                // A halt with no disagreement is a non-answer about the declaration
                // (FL-INV-07); only a disagreement is evidence against it.
                CouncilOutcome::Halted(halt) if halt.is_purely_resource() => {
                    if let Some((resource, requested)) = checker_review.allocation_failure {
                        return Err(EngineAdmissionError::AllocationFailure {
                            resource,
                            requested,
                        });
                    }
                    return Err(EngineAdmissionError::CouncilNoAnswer {
                        summary: halt.summary(),
                    });
                }
                CouncilOutcome::Halted(halt) => {
                    return Err(EngineAdmissionError::CouncilHalted {
                        summary: halt.summary(),
                    });
                }
            };
            let checker =
                checker_review
                    .agreement
                    .ok_or_else(|| EngineAdmissionError::CheckerBridge {
                        detail: "the checker council agreed without an admission record".to_owned(),
                    })?;
            let checker_environment = checker_review.successor_environment.ok_or_else(|| {
                EngineAdmissionError::CheckerBridge {
                    detail: "the checker council agreed without a retained successor environment"
                        .to_owned(),
                }
            })?;
            (checked, Some(checker), Some(checker_environment))
        } else {
            let checked = match convene(&Council::nobody_was_asked(), admitted) {
                CouncilOutcome::Agreed(checked) => checked,
                CouncilOutcome::KernelRejected { class, message, .. } => {
                    return Err(EngineAdmissionError::KernelRejected { class, message });
                }
                CouncilOutcome::Halted(halt) => {
                    return Err(EngineAdmissionError::CouncilNoAnswer {
                        summary: halt.summary(),
                    });
                }
            };
            (checked, None, self.checker_environment.clone())
        };

        let expects_block = matches!(
            declaration,
            Declaration::Mutual(_) | Declaration::Inductive(_) | Declaration::Quotient(_)
        );
        let environment = match checked.publish(limits.declaration, limits.collisions, None) {
            Outcome::Complete(Published::Committed(DeclarationCommitted::Published(
                publication,
            ))) => {
                if expects_block {
                    return Err(EngineAdmissionError::UnexpectedPublication {
                        detail: "a block declaration published as one constant",
                    });
                }
                publication.environment
            }
            Outcome::Complete(Published::Committed(DeclarationCommitted::DuplicateName {
                name,
            }))
            | Outcome::Complete(Published::DuplicateName { name }) => {
                return Err(EngineAdmissionError::DuplicateName { name });
            }
            Outcome::Complete(Published::BlockCommitted(publication)) => {
                if !expects_block {
                    return Err(EngineAdmissionError::UnexpectedPublication {
                        detail: "a non-block declaration published as a block",
                    });
                }
                publication.environment
            }
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };

        let policy_decision = match sampled_decision {
            Some(decision) => decision,
            None => CheckerPolicyV1.decide(
                limits.policy,
                content_override.unwrap_or_else(|| {
                    published_declaration_content_digest(&environment, &declaration)
                }),
                CheckerRiskProfile::none(),
            ),
        };

        Ok(Outcome::Complete(UnrootedAdmission {
            engine: Admitted {
                environment,
                checker_environment,
                imported_modules: std::sync::Arc::clone(&self.imported_modules),
                imported_environment: self.imported_environment.clone(),
                imported_module_dependencies: std::sync::Arc::clone(
                    &self.imported_module_dependencies,
                ),
                executable_opaques: std::sync::Arc::clone(&self.executable_opaques),
                runtime_initializers: std::sync::Arc::clone(&self.runtime_initializers),
                options: options.clone(),
            },
            declaration,
            checker,
            policy_decision,
            k1_step_floor,
        }))
    }

    /// The `.olean` check's batch: [`Self::admit_declarations`] without the root
    /// transitions it records for continuity checks, which the check never reads.
    /// A Mathlib module of a few hundred declarations spent most of its council
    /// time recomputing them, two whole-environment passes per declaration.
    pub fn admit_declarations_unrooted(
        &self,
        declarations: &[Declaration],
        options: &KVMap,
        limits: EngineAdmissionLimits,
        reading: ReadingCheck<'_>,
    ) -> Result<Outcome<(Admitted, Vec<DeclarationPolicyOutcome>)>, EngineAdmissionError> {
        let mut checker_bytes = 0_u64;
        self.admit_declarations_unrooted_measured(
            declarations.iter().cloned(),
            options,
            limits,
            reading,
            &mut checker_bytes,
            None,
        )
    }

    /// Consume owned declarations progressively while observing the zero-based
    /// batch index and total immediately before checking each unit.
    pub fn admit_declarations_unrooted_owned_with_progress(
        &self,
        declarations: Vec<Declaration>,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        reading: ReadingCheck<'_>,
        on_start: Option<&mut dyn FnMut(usize, usize)>,
    ) -> Result<Outcome<(Admitted, Vec<DeclarationPolicyOutcome>)>, EngineAdmissionError> {
        let mut checker_bytes = 0_u64;
        self.admit_declarations_unrooted_measured(
            declarations.into_iter(),
            options,
            limits,
            reading,
            &mut checker_bytes,
            on_start,
        )
    }

    fn admit_declarations_unrooted_measured(
        &self,
        declarations: impl ExactSizeIterator<Item = Declaration>,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        reading: ReadingCheck<'_>,
        checker_bytes: &mut u64,
        on_start: Option<&mut dyn FnMut(usize, usize)>,
    ) -> Result<Outcome<(Admitted, Vec<DeclarationPolicyOutcome>)>, EngineAdmissionError> {
        self.clone().into_admit_declarations_unrooted_measured(
            declarations,
            options,
            limits,
            reading,
            checker_bytes,
            on_start,
        )
    }

    fn into_admit_declarations_unrooted_measured(
        self,
        declarations: impl ExactSizeIterator<Item = Declaration>,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        reading: ReadingCheck<'_>,
        checker_bytes: &mut u64,
        on_start: Option<&mut dyn FnMut(usize, usize)>,
    ) -> Result<Outcome<(Admitted, Vec<DeclarationPolicyOutcome>)>, EngineAdmissionError> {
        self.into_admit_declarations_unrooted_measured_with_hooks(
            declarations,
            options,
            limits,
            reading,
            checker_bytes,
            BatchAdmissionHooks {
                memory: &HostProcessMemorySource,
                on_start,
            },
        )
    }

    #[cfg(test)]
    fn admit_declarations_unrooted_measured_with_hooks(
        &self,
        declarations: impl ExactSizeIterator<Item = Declaration>,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        reading: ReadingCheck<'_>,
        checker_bytes: &mut u64,
        hooks: BatchAdmissionHooks<'_>,
    ) -> Result<Outcome<(Admitted, Vec<DeclarationPolicyOutcome>)>, EngineAdmissionError> {
        self.clone()
            .into_admit_declarations_unrooted_measured_with_hooks(
                declarations,
                options,
                limits,
                reading,
                checker_bytes,
                hooks,
            )
    }

    fn into_admit_declarations_unrooted_measured_with_hooks(
        self,
        declarations: impl ExactSizeIterator<Item = Declaration>,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        reading: ReadingCheck<'_>,
        checker_bytes: &mut u64,
        hooks: BatchAdmissionHooks<'_>,
    ) -> Result<Outcome<(Admitted, Vec<DeclarationPolicyOutcome>)>, EngineAdmissionError> {
        self.into_admit_declarations_unrooted_measured_cached(
            declarations,
            options,
            limits,
            reading,
            checker_bytes,
            hooks,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn into_admit_declarations_unrooted_measured_cached(
        mut self,
        declarations: impl ExactSizeIterator<Item = Declaration>,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        reading: ReadingCheck<'_>,
        checker_bytes: &mut u64,
        mut hooks: BatchAdmissionHooks<'_>,
        projection_cache: Option<&CheckerProjectionCache>,
    ) -> Result<Outcome<(Admitted, Vec<DeclarationPolicyOutcome>)>, EngineAdmissionError> {
        const CHECKER_ENV_SHED_PROBE_BYTES: u64 = 16 * 1024 * 1024;
        let total = declarations.len();
        if total == 0 {
            return Err(EngineAdmissionError::EmptyBatch);
        }
        let mut checkers = Vec::new();
        checkers
            .try_reserve_exact(total)
            .map_err(|_| EngineAdmissionError::AllocationFailure {
                resource: "declaration batch results",
                requested: total,
            })?;
        let mut batch_bytes = (0_u64, 0_u64);
        let mut peak_checker_bytes = 0_u64;
        let mut retained_bytes_since_rebuild = 0_u64;
        let mut bytes_since_probe = 0_u64;
        for (index, declaration) in declarations.enumerate() {
            if let Some(on_start) = &mut hooks.on_start {
                on_start(index, total);
            }
            if index == 0 && self.checker_environment.is_some() {
                let sample = hooks.memory.sample();
                if sample
                    .limit_bytes
                    .is_some_and(|limit| sample.rss_bytes >= (limit / 4).saturating_mul(3))
                {
                    self.checker_environment = None;
                }
            } else if self.checker_environment.is_some()
                && (index == 1
                    || index.is_multiple_of(16)
                    || bytes_since_probe >= CHECKER_ENV_SHED_PROBE_BYTES)
            {
                bytes_since_probe = 0;
                let sample = hooks.memory.sample();
                if should_shed_batch_checker_environment(
                    sample,
                    retained_bytes_since_rebuild,
                    batch_bytes.0,
                ) {
                    peak_checker_bytes =
                        peak_checker_bytes.max(batch_bytes.0.saturating_add(batch_bytes.1));
                    self.checker_environment = None;
                    batch_bytes.0 = 0;
                    retained_bytes_since_rebuild = 0;
                }
            }
            let was_empty = self.checker_environment.is_none();
            let prev_retained = batch_bytes.0;
            let admitted = match self.admit_declaration_unrooted_measured(
                declaration,
                options,
                limits,
                reading,
                None,
                &mut batch_bytes,
                projection_cache,
            ) {
                Ok(Outcome::Complete(admitted)) => admitted,
                Ok(Outcome::Inconclusive(reason)) => {
                    *checker_bytes = (*checker_bytes)
                        .max(peak_checker_bytes)
                        .max(batch_bytes.0.saturating_add(batch_bytes.1));
                    return Ok(Outcome::Inconclusive(reason));
                }
                Ok(Outcome::InternalFault(fault)) => {
                    *checker_bytes = (*checker_bytes)
                        .max(peak_checker_bytes)
                        .max(batch_bytes.0.saturating_add(batch_bytes.1));
                    return Ok(Outcome::InternalFault(fault));
                }
                Err(error) => {
                    *checker_bytes = (*checker_bytes)
                        .max(peak_checker_bytes)
                        .max(batch_bytes.0.saturating_add(batch_bytes.1));
                    return Err(EngineAdmissionError::BatchDeclaration {
                        index,
                        error: Box::new(error),
                    });
                }
            };
            let delta = batch_bytes.0.saturating_sub(prev_retained);
            if !was_empty {
                retained_bytes_since_rebuild = retained_bytes_since_rebuild.saturating_add(delta);
                bytes_since_probe = bytes_since_probe.saturating_add(delta);
            }
            self = admitted.engine;
            checkers.push(DeclarationPolicyOutcome {
                checker: admitted.checker,
                policy_decision: admitted.policy_decision,
                k1_step_floor: admitted.k1_step_floor,
            });
        }
        *checker_bytes = (*checker_bytes)
            .max(peak_checker_bytes)
            .max(batch_bytes.0.saturating_add(batch_bytes.1));
        Ok(Outcome::Complete((self, checkers)))
    }

    /// Release-policy concurrent dual-seat admission for a single heavy
    /// declaration: runs K1 (`admit`) on a scoped helper thread while the
    /// current thread runs `review_with_independent_checker`, then joins and
    /// checks K1 rejection/inconclusive/fault priority identically to serial.
    #[allow(clippy::too_many_arguments)]
    fn admit_declaration_unrooted_concurrent_release(
        &self,
        declaration: Declaration,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        reading: ReadingCheck<'_>,
        checker_bytes: &mut (u64, u64),
        worker_stack_bytes: usize,
        projection_cache: Option<&CheckerProjectionCache>,
    ) -> Result<Outcome<UnrootedAdmission>, EngineAdmissionError> {
        if limits.policy != VerificationPolicy::Release
            || !matches!(
                declaration,
                Declaration::Defn(_)
                    | Declaration::Thm(_)
                    | Declaration::Opaque(_)
                    | Declaration::Mutual(_)
                    | Declaration::Inductive(_)
            )
        {
            return self.admit_declaration_unrooted_measured(
                declaration,
                options,
                limits,
                reading,
                None,
                checker_bytes,
                projection_cache,
            );
        }

        let k1_decl = declaration.clone();
        let env_ref = &self.environment;
        let checker_env_ref = self.checker_environment.as_ref();
        let (k1_result, checker_review) = std::thread::scope(|scope| {
            let k1_handle = std::thread::Builder::new()
                .name("fln-k1-seat".to_owned())
                .stack_size(worker_stack_bytes)
                .spawn_scoped(scope, move || admit(env_ref, k1_decl, limits.kernel));
            match k1_handle {
                Ok(handle) => {
                    let review = review_with_independent_checker(
                        env_ref,
                        checker_env_ref,
                        &declaration,
                        limits.checker,
                        reading,
                        projection_cache,
                    );
                    let k1 = match handle.join() {
                        Ok(outcome) => outcome,
                        Err(_) => Outcome::InternalFault(fln_core::outcome::InternalFault::new(
                            "FL-INV-07",
                            "concurrent K1 seat panicked",
                        )),
                    };
                    (k1, review)
                }
                Err(_) => {
                    let k1 = admit(env_ref, declaration.clone(), limits.kernel);
                    let review = review_with_independent_checker(
                        env_ref,
                        checker_env_ref,
                        &declaration,
                        limits.checker,
                        reading,
                        projection_cache,
                    );
                    (k1, review)
                }
            }
        });

        let admitted = match k1_result {
            Outcome::Complete(admitted) => admitted,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        if let fln_kernel::capability::Admitted::Rejected { .. } = &admitted {
            return match convene(&Council::nobody_was_asked(), admitted) {
                CouncilOutcome::KernelRejected { class, message, .. } => {
                    Err(EngineAdmissionError::KernelRejected { class, message })
                }
                _ => Err(EngineAdmissionError::CheckerBridge {
                    detail: "rejected kernel verdict did not produce KernelRejected".to_owned(),
                }),
            };
        }

        checker_bytes.0 = checker_bytes
            .0
            .saturating_add(checker_review.retained_delta_bytes);
        checker_bytes.1 = checker_bytes.1.max(checker_review.candidate_bytes);
        let checked = match convene(&checker_review.council, admitted) {
            CouncilOutcome::Agreed(checked) => checked,
            CouncilOutcome::KernelRejected { class, message, .. } => {
                return Err(EngineAdmissionError::KernelRejected { class, message });
            }
            CouncilOutcome::Halted(halt) if halt.is_purely_resource() => {
                if let Some((resource, requested)) = checker_review.allocation_failure {
                    return Err(EngineAdmissionError::AllocationFailure {
                        resource,
                        requested,
                    });
                }
                return Err(EngineAdmissionError::CouncilNoAnswer {
                    summary: halt.summary(),
                });
            }
            CouncilOutcome::Halted(halt) => {
                return Err(EngineAdmissionError::CouncilHalted {
                    summary: halt.summary(),
                });
            }
        };
        let checker =
            checker_review
                .agreement
                .ok_or_else(|| EngineAdmissionError::CheckerBridge {
                    detail: "the checker council agreed without an admission record".to_owned(),
                })?;
        let checker_environment = checker_review.successor_environment.ok_or_else(|| {
            EngineAdmissionError::CheckerBridge {
                detail: "the checker council agreed without a retained successor environment"
                    .to_owned(),
            }
        })?;

        let expects_block = matches!(
            declaration,
            Declaration::Mutual(_) | Declaration::Inductive(_) | Declaration::Quotient(_)
        );
        let environment = match checked.publish(limits.declaration, limits.collisions, None) {
            Outcome::Complete(Published::Committed(DeclarationCommitted::Published(
                publication,
            ))) => {
                if expects_block {
                    return Err(EngineAdmissionError::UnexpectedPublication {
                        detail: "a block declaration published as one constant",
                    });
                }
                publication.environment
            }
            Outcome::Complete(Published::Committed(DeclarationCommitted::DuplicateName {
                name,
            }))
            | Outcome::Complete(Published::DuplicateName { name }) => {
                return Err(EngineAdmissionError::DuplicateName { name });
            }
            Outcome::Complete(Published::BlockCommitted(publication)) => {
                if !expects_block {
                    return Err(EngineAdmissionError::UnexpectedPublication {
                        detail: "a non-block declaration published as a block",
                    });
                }
                publication.environment
            }
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };

        let policy_decision = CheckerPolicyV1.decide(
            limits.policy,
            published_declaration_content_digest(&environment, &declaration),
            CheckerRiskProfile::none(),
        );

        Ok(Outcome::Complete(UnrootedAdmission {
            engine: Admitted {
                environment,
                checker_environment: Some(checker_environment),
                imported_modules: std::sync::Arc::clone(&self.imported_modules),
                imported_environment: self.imported_environment.clone(),
                imported_module_dependencies: std::sync::Arc::clone(
                    &self.imported_module_dependencies,
                ),
                executable_opaques: std::sync::Arc::clone(&self.executable_opaques),
                runtime_initializers: std::sync::Arc::clone(&self.runtime_initializers),
                options: options.clone(),
            },
            declaration,
            checker: Some(checker),
            policy_decision,
            k1_step_floor: false,
        }))
    }

    /// Check one module's planned declaration DAG dynamically without wave
    /// barriers, opportunistically borrowing idle threads from the module-set
    /// pool for independent declarations and concurrent K1/checker execution
    /// while preserving exact FL-INV-01 canonical determinism and earliest-error
    /// reporting.
    #[allow(clippy::too_many_arguments)]
    fn into_admit_planned_waves_unrooted_measured(
        mut self,
        plan: &OleanDeclarationPlan,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        reading: ReadingCheck<'_>,
        checker_bytes: &mut u64,
        budget: &IntraModuleBudget,
        projection_cache: Option<&CheckerProjectionCache>,
    ) -> Result<Outcome<(Admitted, Vec<DeclarationPolicyOutcome>)>, OleanCheckError> {
        let total = plan.order.len();
        if total == 0 {
            return Err(OleanCheckError::Admission(EngineAdmissionError::EmptyBatch));
        }

        let mut unit_depth = vec![0_u8; total];
        for (order_pos, &unit_index) in plan.order.iter().enumerate() {
            let Some(unit) = plan.units.get(unit_index) else {
                return Err(OleanCheckError::InternalInvariant {
                    detail: "planned declaration unit is outside the unit table",
                });
            };
            unit_depth[order_pos] = declaration_approx_depth(&unit.declaration);
        }

        // Bottom-up critical-path priority: deep proofs and long dependent
        // chains start first so straggler declarations never pile up at the
        // tail of a module.
        let mut critical_weight = vec![0_u32; total];
        for order_pos in (0..total).rev() {
            let own_weight = 1_u32.saturating_add(u32::from(unit_depth[order_pos] >> 4));
            let child_max = plan.order_dependents[order_pos]
                .iter()
                .map(|&dep| critical_weight[dep])
                .max()
                .unwrap_or(0);
            critical_weight[order_pos] = own_weight.saturating_add(child_max);
        }

        let mut remaining_deps = plan.order_in_degree.clone();
        let mut ready: std::collections::BinaryHeap<(u32, u8, std::cmp::Reverse<usize>)> =
            std::collections::BinaryHeap::new();
        let mut ready_non_trivial = 0_usize;
        for (order_pos, &in_degree) in remaining_deps.iter().enumerate() {
            if in_degree == 0 {
                ready.push((
                    critical_weight[order_pos],
                    unit_depth[order_pos],
                    std::cmp::Reverse(order_pos),
                ));
                if !is_trivial_declaration(&plan.units[plan.order[order_pos]].declaration) {
                    ready_non_trivial += 1;
                }
            }
        }

        enum PendingDagStop {
            Inconclusive(Inconclusive),
            InternalFault(InternalFault),
            Failed(EngineAdmissionError),
        }
        let mut global_stop_at = total;
        let mut pending_stop: Option<(usize, PendingDagStop)> = None;
        let mut completed = vec![false; total];
        let mut completed_count = 0_usize;
        let mut outcomes: Vec<Option<DeclarationPolicyOutcome>> =
            (0..total).map(|_| None).collect();
        let mut batch_bytes = (0_u64, 0_u64);
        let mut peak_checker_bytes = 0_u64;
        let mut retained_bytes_since_rebuild = 0_u64;
        let mut module_pre_covered = false;
        let mut first_step = true;
        let mut cached_sample = HostProcessMemorySource.sample();
        let mut cached_sample_at = std::time::Instant::now();
        let mut sample_memory = || -> FrontierMemorySample {
            if cached_sample_at.elapsed() >= std::time::Duration::from_millis(50) {
                cached_sample = HostProcessMemorySource.sample();
                cached_sample_at = std::time::Instant::now();
            }
            cached_sample
        };

        while completed_count < total {
            if let Some((stop_pos, _)) = &pending_stop
                && completed[..*stop_pos].iter().all(|&done| done)
            {
                break;
            }
            let sample = sample_memory();
            let high_pressure = sample
                .limit_bytes
                .is_some_and(|limit| sample.rss_bytes >= (limit / 10).saturating_mul(7));
            if self.checker_environment.is_some()
                && ((first_step
                    && sample
                        .limit_bytes
                        .is_some_and(|limit| sample.rss_bytes >= (limit / 4).saturating_mul(3)))
                    || should_shed_batch_checker_environment(
                        sample,
                        retained_bytes_since_rebuild,
                        batch_bytes.0,
                    ))
            {
                peak_checker_bytes =
                    peak_checker_bytes.max(batch_bytes.0.saturating_add(batch_bytes.1));
                self.checker_environment = None;
                module_pre_covered = false;
                batch_bytes.0 = 0;
                retained_bytes_since_rebuild = 0;
            }
            first_step = false;

            // Zero-barrier dynamic intra-module DAG burst whenever multiple
            // non-trivial declarations are ready and idle threads are available.
            if pending_stop.is_none()
                && !high_pressure
                && ready.len() >= 2
                && ready_non_trivial >= 2
            {
                let initial_helpers =
                    budget.try_acquire_helpers(ready_non_trivial.saturating_sub(1));
                if initial_helpers.count() >= 1 {
                    if !module_pre_covered {
                        let mut remaining_roots: Vec<&Expr> = Vec::new();
                        for (pos, &done) in completed.iter().enumerate() {
                            if !done && pos < global_stop_at {
                                push_declaration_roots(
                                    &plan.units[plan.order[pos]].declaration,
                                    &mut remaining_roots,
                                );
                            }
                        }
                        if let Ok((covered, covered_bytes)) = checker_environment_covering_cached(
                            &self.environment,
                            self.checker_environment.as_ref(),
                            &remaining_roots,
                            limits.checker,
                            projection_cache,
                        ) {
                            self.checker_environment = Some(covered);
                            batch_bytes.0 = batch_bytes.0.saturating_add(covered_bytes);
                            retained_bytes_since_rebuild =
                                retained_bytes_since_rebuild.saturating_add(covered_bytes);
                            module_pre_covered = true;
                        }
                    }

                    if module_pre_covered {
                        struct DagTask {
                            order_pos: usize,
                            snapshot: Admitted,
                        }
                        enum DagResultKind {
                            Accepted {
                                env_entries: Vec<EnvironmentEntry>,
                                checker_entries: Vec<CheckerConstantEntry>,
                                outcome: DeclarationPolicyOutcome,
                            },
                            Inconclusive(Inconclusive),
                            InternalFault(InternalFault),
                            Failed(EngineAdmissionError),
                        }
                        struct DagResult {
                            order_pos: usize,
                            kind: DagResultKind,
                            bytes: (u64, u64),
                        }
                        struct SharedWorkQueue {
                            items: std::collections::VecDeque<DagTask>,
                            closed: bool,
                        }

                        let queue_lock = &std::sync::Mutex::new(SharedWorkQueue {
                            items: std::collections::VecDeque::new(),
                            closed: false,
                        });
                        let queue_cv = &std::sync::Condvar::new();
                        let (done_tx, done_rx) = std::sync::mpsc::channel::<DagResult>();
                        let prev_retained = batch_bytes.0;
                        let mut stop_at = global_stop_at;
                        let mut earliest_stop: Option<(usize, DagResultKind)> = None;
                        let mut merge_error: Option<OleanCheckError> = None;
                        let mut spawned_workers = 0_usize;

                        std::thread::scope(|scope| {
                            let spawn_worker = |idx: usize| {
                                let done_tx = done_tx.clone();
                                std::thread::Builder::new()
                                    .name(format!("fln-dag-{idx}"))
                                    .stack_size(budget.worker_stack_bytes)
                                    .spawn_scoped(scope, move || {
                                        loop {
                                            let task = {
                                                let Ok(mut guard) = queue_lock.lock() else {
                                                    break;
                                                };
                                                while guard.items.is_empty() && !guard.closed {
                                                    let Ok(next) = queue_cv.wait(guard) else {
                                                        return;
                                                    };
                                                    guard = next;
                                                }
                                                match guard.items.pop_front() {
                                                    Some(task) => task,
                                                    None => break,
                                                }
                                            };
                                            let order_pos = task.order_pos;
                                            let unit = &plan.units[plan.order[order_pos]];
                                            let mut local_bytes = (0_u64, 0_u64);
                                            let kind = match std::panic::catch_unwind(
                                                std::panic::AssertUnwindSafe(|| {
                                                    let seat_helper = if limits.policy
                                                        == VerificationPolicy::Release
                                                        && !is_trivial_declaration(
                                                            &unit.declaration,
                                                        )
                                                    {
                                                        budget.try_acquire_helpers(1)
                                                    } else {
                                                        HelperPermits::none()
                                                    };
                                                    let admit_outcome = if seat_helper.count() == 1
                                                    {
                                                        task.snapshot
                                                            .admit_declaration_unrooted_concurrent_release(
                                                                unit.declaration.clone(),
                                                                options,
                                                                limits,
                                                                reading,
                                                                &mut local_bytes,
                                                                budget.worker_stack_bytes,
                                                                projection_cache,
                                                            )
                                                    } else {
                                                        task.snapshot
                                                            .admit_declaration_unrooted_measured(
                                                                unit.declaration.clone(),
                                                                options,
                                                                limits,
                                                                reading,
                                                                None,
                                                                &mut local_bytes,
                                                                projection_cache,
                                                            )
                                                    };
                                                    drop(seat_helper);
                                                    match admit_outcome {
                                                        Ok(Outcome::Complete(admitted)) => {
                                                            let env_entries: Vec<EnvironmentEntry> =
                                                                unit.names
                                                                    .iter()
                                                                    .filter_map(|name| {
                                                                        admitted
                                                                            .engine
                                                                            .environment
                                                                            .entry(name)
                                                                    })
                                                                    .collect();
                                                            let checker_entries = if admitted
                                                                .checker
                                                                .is_some()
                                                            {
                                                                admitted
                                                                    .engine
                                                                    .checker_environment
                                                                    .as_ref()
                                                                    .map(|cenv| {
                                                                        unit.names
                                                                            .iter()
                                                                            .filter_map(|name| {
                                                                                let cname =
                                                                                    decode_checker_name(
                                                                                        name,
                                                                                        limits
                                                                                            .checker
                                                                                            .decode,
                                                                                    )
                                                                                    .ok()?;
                                                                                let decl = cenv
                                                                                    .find(&cname)?;
                                                                                Some(
                                                                                    CheckerConstantEntry::new(
                                                                                        cname,
                                                                                        decl.clone(),
                                                                                    ),
                                                                                )
                                                                            })
                                                                            .collect()
                                                                    })
                                                                    .unwrap_or_default()
                                                            } else {
                                                                Vec::new()
                                                            };
                                                            DagResultKind::Accepted {
                                                                env_entries,
                                                                checker_entries,
                                                                outcome: DeclarationPolicyOutcome {
                                                                    checker: admitted.checker,
                                                                    policy_decision: admitted
                                                                        .policy_decision,
                                                                    k1_step_floor: admitted
                                                                        .k1_step_floor,
                                                                },
                                                            }
                                                        }
                                                        Ok(Outcome::Inconclusive(reason)) => {
                                                            DagResultKind::Inconclusive(reason)
                                                        }
                                                        Ok(Outcome::InternalFault(fault)) => {
                                                            DagResultKind::InternalFault(fault)
                                                        }
                                                        Err(error) => DagResultKind::Failed(error),
                                                    }
                                                }),
                                            ) {
                                                Ok(kind) => kind,
                                                Err(_) => DagResultKind::InternalFault(
                                                    InternalFault::new(
                                                        "FL-INV-07",
                                                        "intra-module DAG worker panicked",
                                                    ),
                                                ),
                                            };
                                            if done_tx
                                                .send(DagResult {
                                                    order_pos,
                                                    kind,
                                                    bytes: local_bytes,
                                                })
                                                .is_err()
                                            {
                                                break;
                                            }
                                        }
                                    })
                                    .ok()
                            };

                            let mut handles = Vec::with_capacity(initial_helpers.count() + 1);
                            let mut extra_helpers: Vec<HelperPermits<'_>> = Vec::new();
                            for idx in 0..(initial_helpers.count() + 1) {
                                if let Some(handle) = spawn_worker(idx) {
                                    handles.push(handle);
                                }
                            }
                            spawned_workers = handles.len();

                            let mut in_flight = 0_usize;
                            let mut burst_high_pressure = false;
                            let mut singleton_streak = 0_usize;

                            if spawned_workers > 0 {
                                loop {
                                    // Dynamically pick up newly freed module threads
                                    // mid-burst if ready non-trivial parallelism outpaces workers.
                                    if stop_at == total
                                        && module_pre_covered
                                        && !burst_high_pressure
                                        && merge_error.is_none()
                                        && ready_non_trivial
                                            > spawned_workers.saturating_sub(in_flight)
                                    {
                                        let want = ready_non_trivial.saturating_sub(
                                            spawned_workers.saturating_sub(in_flight),
                                        );
                                        let more = budget.try_acquire_helpers(want);
                                        if more.count() > 0 {
                                            for _ in 0..more.count() {
                                                if let Some(handle) = spawn_worker(handles.len()) {
                                                    handles.push(handle);
                                                }
                                            }
                                            spawned_workers = handles.len();
                                            extra_helpers.push(more);
                                        }
                                    }

                                    // Dispatch highest-priority ready declarations up
                                    // to our active worker count (no wave barrier).
                                    if module_pre_covered
                                        && !burst_high_pressure
                                        && merge_error.is_none()
                                    {
                                        while in_flight < spawned_workers {
                                            let Some((_, _, std::cmp::Reverse(order_pos))) =
                                                ready.pop()
                                            else {
                                                break;
                                            };
                                            if !is_trivial_declaration(
                                                &plan.units[plan.order[order_pos]].declaration,
                                            ) {
                                                ready_non_trivial =
                                                    ready_non_trivial.saturating_sub(1);
                                            }
                                            if order_pos >= stop_at {
                                                continue;
                                            }
                                            match queue_lock.lock() {
                                                Ok(mut guard) => {
                                                    guard.items.push_back(DagTask {
                                                        order_pos,
                                                        snapshot: self.clone(),
                                                    });
                                                    in_flight += 1;
                                                    queue_cv.notify_one();
                                                }
                                                Err(_) => {
                                                    merge_error = Some(
                                                        OleanCheckError::InternalInvariant {
                                                            detail: "intra-module DAG queue mutex poisoned",
                                                        },
                                                    );
                                                    break;
                                                }
                                            }
                                        }
                                    }

                                    // Release helpers when drained to completion,
                                    // high pressure, or a stopping condition.
                                    if in_flight == 0 {
                                        break;
                                    }
                                    if in_flight >= 2 || ready.len() >= 2 {
                                        singleton_streak = 0;
                                    }

                                    let Ok(result) = done_rx.recv() else {
                                        break;
                                    };
                                    in_flight -= 1;
                                    batch_bytes.0 = batch_bytes.0.saturating_add(result.bytes.0);
                                    batch_bytes.1 = batch_bytes.1.max(result.bytes.1);

                                    match result.kind {
                                        DagResultKind::Accepted {
                                            env_entries,
                                            checker_entries,
                                            outcome,
                                        } => {
                                            if merge_error.is_none() {
                                                for entry in &env_entries {
                                                    match merge_frontier_entry(
                                                        self.environment.clone(),
                                                        entry,
                                                    ) {
                                                        Ok(env) => self.environment = env,
                                                        Err(err) => {
                                                            merge_error = Some(err);
                                                            break;
                                                        }
                                                    }
                                                }
                                            }
                                            if merge_error.is_none()
                                                && let Some(mut cenv) =
                                                    self.checker_environment.take()
                                            {
                                                let mut ok = true;
                                                if outcome.checker.is_some() {
                                                    for centry in checker_entries {
                                                        match cenv.extend(
                                                            centry,
                                                            limits.checker.environment,
                                                        ) {
                                                            CheckerEnvironmentOutcome::Complete {
                                                                environment,
                                                                ..
                                                            } => {
                                                                cenv = environment;
                                                            }
                                                            _ => {
                                                                ok = false;
                                                                break;
                                                            }
                                                        }
                                                    }
                                                } else {
                                                    for entry in &env_entries {
                                                        let Ok(centry) = checker_base_entry(
                                                            entry.declaration(),
                                                            limits.checker.decode,
                                                        ) else {
                                                            ok = false;
                                                            break;
                                                        };
                                                        match cenv.extend(
                                                            centry,
                                                            limits.checker.environment,
                                                        ) {
                                                            CheckerEnvironmentOutcome::Complete {
                                                                environment,
                                                                ..
                                                            } => {
                                                                cenv = environment;
                                                            }
                                                            _ => {
                                                                ok = false;
                                                                break;
                                                            }
                                                        }
                                                    }
                                                }
                                                if ok {
                                                    self.checker_environment = Some(cenv);
                                                } else {
                                                    module_pre_covered = false;
                                                }
                                            }
                                            outcomes[result.order_pos] = Some(outcome);
                                            completed[result.order_pos] = true;
                                            completed_count += 1;
                                            for &dep_pos in &plan.order_dependents[result.order_pos]
                                            {
                                                remaining_deps[dep_pos] -= 1;
                                                if remaining_deps[dep_pos] == 0 && dep_pos < stop_at
                                                {
                                                    ready.push((
                                                        critical_weight[dep_pos],
                                                        unit_depth[dep_pos],
                                                        std::cmp::Reverse(dep_pos),
                                                    ));
                                                    if !is_trivial_declaration(
                                                        &plan.units[plan.order[dep_pos]]
                                                            .declaration,
                                                    ) {
                                                        ready_non_trivial += 1;
                                                    }
                                                }
                                            }
                                        }
                                        other => {
                                            if result.order_pos < stop_at {
                                                stop_at = result.order_pos;
                                                earliest_stop = Some((result.order_pos, other));
                                            }
                                        }
                                    }

                                    let burst_sample = sample_memory();
                                    burst_high_pressure =
                                        burst_sample.limit_bytes.is_some_and(|limit| {
                                            burst_sample.rss_bytes >= (limit / 10).saturating_mul(7)
                                        });
                                    if in_flight == 0 && stop_at == total {
                                        if ready.is_empty() {
                                            break;
                                        }
                                        if ready.len() == 1 {
                                            singleton_streak += 1;
                                            // Avoid tearing down and respawning OS threads
                                            // across brief 1-declaration pinch points; only
                                            // release helpers on a sustained narrow chain.
                                            if singleton_streak >= 4 {
                                                break;
                                            }
                                        } else {
                                            singleton_streak = 0;
                                        }
                                    }
                                }
                            }

                            if let Ok(mut guard) = queue_lock.lock() {
                                guard.closed = true;
                                queue_cv.notify_all();
                            }
                            drop(done_tx);
                            for handle in handles {
                                let _ = handle.join();
                            }
                            drop(extra_helpers);
                        });
                        drop(initial_helpers);

                        retained_bytes_since_rebuild = retained_bytes_since_rebuild
                            .saturating_add(batch_bytes.0.saturating_sub(prev_retained));

                        if let Some(err) = merge_error {
                            *checker_bytes = (*checker_bytes)
                                .max(peak_checker_bytes)
                                .max(batch_bytes.0.saturating_add(batch_bytes.1));
                            return Err(err);
                        }
                        if let Some((stop_pos, stop_kind)) = earliest_stop {
                            let converted = match stop_kind {
                                DagResultKind::Inconclusive(reason) => {
                                    PendingDagStop::Inconclusive(reason)
                                }
                                DagResultKind::InternalFault(fault) => {
                                    PendingDagStop::InternalFault(fault)
                                }
                                DagResultKind::Failed(error) => PendingDagStop::Failed(error),
                                DagResultKind::Accepted { .. } => {
                                    *checker_bytes = (*checker_bytes)
                                        .max(peak_checker_bytes)
                                        .max(batch_bytes.0.saturating_add(batch_bytes.1));
                                    return Err(OleanCheckError::InternalInvariant {
                                        detail: "accepted declaration recorded as earliest DAG stop",
                                    });
                                }
                            };
                            if stop_pos < global_stop_at {
                                global_stop_at = stop_pos;
                                pending_stop = Some((stop_pos, converted));
                            }
                            if completed[..global_stop_at].iter().all(|&done| done) {
                                break;
                            }
                            continue;
                        }
                        if spawned_workers > 0 {
                            continue;
                        }
                    }
                }
            }

            // Single-unit step: bottleneck declaration, high RSS pressure, or
            // all module-pool threads currently busy on sibling modules.
            let order_pos = loop {
                let Some((_, _, std::cmp::Reverse(pos))) = ready.pop() else {
                    if pending_stop.is_some() {
                        break None;
                    }
                    return Err(OleanCheckError::InternalInvariant {
                        detail: "dynamic declaration DAG exhausted ready queue before completion",
                    });
                };
                if !is_trivial_declaration(&plan.units[plan.order[pos]].declaration) {
                    ready_non_trivial = ready_non_trivial.saturating_sub(1);
                }
                if pos < global_stop_at {
                    break Some(pos);
                }
            };
            let Some(order_pos) = order_pos else {
                break;
            };
            let unit = &plan.units[plan.order[order_pos]];
            let trivial = is_trivial_declaration(&unit.declaration);
            let was_empty = self.checker_environment.is_none();
            let prev_retained = batch_bytes.0;
            let helper = if ready.is_empty()
                && !high_pressure
                && limits.policy == VerificationPolicy::Release
                && !trivial
            {
                budget.try_acquire_helpers(1)
            } else {
                HelperPermits::none()
            };
            let result = if helper.count() == 1 {
                self.admit_declaration_unrooted_concurrent_release(
                    unit.declaration.clone(),
                    options,
                    limits,
                    reading,
                    &mut batch_bytes,
                    budget.worker_stack_bytes,
                    projection_cache,
                )
            } else {
                self.admit_declaration_unrooted_measured(
                    unit.declaration.clone(),
                    options,
                    limits,
                    reading,
                    None,
                    &mut batch_bytes,
                    projection_cache,
                )
            };
            drop(helper);
            let admitted = match result {
                Ok(Outcome::Complete(admitted)) => admitted,
                Ok(Outcome::Inconclusive(reason)) => {
                    if order_pos < global_stop_at {
                        global_stop_at = order_pos;
                        pending_stop = Some((order_pos, PendingDagStop::Inconclusive(reason)));
                    }
                    continue;
                }
                Ok(Outcome::InternalFault(fault)) => {
                    if order_pos < global_stop_at {
                        global_stop_at = order_pos;
                        pending_stop = Some((order_pos, PendingDagStop::InternalFault(fault)));
                    }
                    continue;
                }
                Err(error) => {
                    if order_pos < global_stop_at {
                        global_stop_at = order_pos;
                        pending_stop = Some((order_pos, PendingDagStop::Failed(error)));
                    }
                    continue;
                }
            };
            if !was_empty {
                retained_bytes_since_rebuild = retained_bytes_since_rebuild
                    .saturating_add(batch_bytes.0.saturating_sub(prev_retained));
            }
            self = admitted.engine;
            if self.checker_environment.is_none() {
                module_pre_covered = false;
            }
            outcomes[order_pos] = Some(DeclarationPolicyOutcome {
                checker: admitted.checker,
                policy_decision: admitted.policy_decision,
                k1_step_floor: admitted.k1_step_floor,
            });
            completed[order_pos] = true;
            completed_count += 1;
            for &dep_pos in &plan.order_dependents[order_pos] {
                remaining_deps[dep_pos] -= 1;
                if remaining_deps[dep_pos] == 0 && dep_pos < global_stop_at {
                    ready.push((
                        critical_weight[dep_pos],
                        unit_depth[dep_pos],
                        std::cmp::Reverse(dep_pos),
                    ));
                    if !is_trivial_declaration(&plan.units[plan.order[dep_pos]].declaration) {
                        ready_non_trivial += 1;
                    }
                }
            }
        }

        if let Some((stop_pos, stop_kind)) = pending_stop {
            *checker_bytes = (*checker_bytes)
                .max(peak_checker_bytes)
                .max(batch_bytes.0.saturating_add(batch_bytes.1));
            return match stop_kind {
                PendingDagStop::Inconclusive(reason) => Ok(Outcome::Inconclusive(reason)),
                PendingDagStop::InternalFault(fault) => Ok(Outcome::InternalFault(fault)),
                PendingDagStop::Failed(error) => Err(OleanCheckError::Admission(
                    EngineAdmissionError::BatchDeclaration {
                        index: stop_pos,
                        error: Box::new(error),
                    },
                )),
            };
        }

        self.options = options.clone();
        *checker_bytes = (*checker_bytes)
            .max(peak_checker_bytes)
            .max(batch_bytes.0.saturating_add(batch_bytes.1));
        let mut checkers = Vec::with_capacity(total);
        for outcome in outcomes {
            checkers.push(outcome.ok_or(OleanCheckError::InternalInvariant {
                detail: "wave admission omitted an authority unit",
            })?);
        }
        Ok(Outcome::Complete((self, checkers)))
    }
}

fn is_trivial_declaration(declaration: &Declaration) -> bool {
    matches!(
        declaration,
        Declaration::Axiom(_) | Declaration::Quotient(_)
    )
}

/// Whether judging `declaration` takes the kernel and the checker long enough to repay starting a
/// thread for one of them. The verdict does not depend on the answer.
fn is_worth_two_threads(declaration: &Declaration) -> bool {
    /// Distinct subexpressions. A thread costs some tens of microseconds, about what each seat
    /// spends on a few hundred of them.
    const NODES: usize = 512;
    static PARALLEL: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| {
        std::thread::available_parallelism().is_ok_and(|threads| threads.get() > 1)
    });
    if !*PARALLEL {
        return false;
    }
    let mut pending = Vec::new();
    push_declaration_roots(declaration, &mut pending);
    let mut seen = FastSet::default();
    while let Some(expression) = pending.pop() {
        if !seen.insert(expression.allocation_identity()) {
            continue;
        }
        if seen.len() > NODES {
            return true;
        }
        match expression.node() {
            ExprNode::App { f, a } => pending.extend([f, a]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => pending.extend([binder_type, body]),
            ExprNode::LetE {
                type_, value, body, ..
            } => pending.extend([type_, value, body]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
            _ => {}
        }
    }
    false
}

fn declaration_approx_depth(declaration: &Declaration) -> u8 {
    match declaration {
        Declaration::Axiom(a) => a.base.type_.approx_depth(),
        Declaration::Defn(d) => d.base.type_.approx_depth().max(d.value.approx_depth()),
        Declaration::Thm(t) => t.base.type_.approx_depth().max(t.value.approx_depth()),
        Declaration::Opaque(o) => o.base.type_.approx_depth().max(o.value.approx_depth()),
        Declaration::Mutual(ds) => ds
            .iter()
            .map(|d| d.base.type_.approx_depth().max(d.value.approx_depth()))
            .max()
            .unwrap_or(0),
        Declaration::Inductive(b) => b
            .types
            .iter()
            .map(|t| t.base.type_.approx_depth())
            .chain(b.ctors.iter().map(|c| c.base.type_.approx_depth()))
            .chain(b.recursors.iter().map(|r| {
                r.rules
                    .iter()
                    .map(|rule| rule.rhs.approx_depth())
                    .fold(r.base.type_.approx_depth(), u8::max)
            }))
            .max()
            .unwrap_or(0),
        Declaration::Quotient(qs) => qs
            .iter()
            .map(|q| q.base.type_.approx_depth())
            .max()
            .unwrap_or(0),
    }
}

fn push_declaration_roots<'a>(declaration: &'a Declaration, out: &mut Vec<&'a Expr>) {
    match declaration {
        Declaration::Axiom(a) => out.push(&a.base.type_),
        Declaration::Defn(d) => {
            out.push(&d.base.type_);
            out.push(&d.value);
        }
        Declaration::Thm(t) => {
            out.push(&t.base.type_);
            out.push(&t.value);
        }
        Declaration::Opaque(o) => {
            out.push(&o.base.type_);
            out.push(&o.value);
        }
        Declaration::Mutual(ds) => {
            for d in ds {
                out.push(&d.base.type_);
                out.push(&d.value);
            }
        }
        Declaration::Inductive(b) => {
            for t in &b.types {
                out.push(&t.base.type_);
            }
            for c in &b.ctors {
                out.push(&c.base.type_);
            }
            for r in &b.recursors {
                out.push(&r.base.type_);
                for rule in &r.rules {
                    out.push(&rule.rhs);
                }
            }
        }
        Declaration::Quotient(qs) => {
            for q in qs {
                out.push(&q.base.type_);
            }
        }
    }
}

/// Shared non-blocking permit counter coordinating module-level workers and
/// intra-module declaration wave helpers so idle module threads automatically
/// accelerate straggler modules without oversubscribing `--jobs`.
struct IntraModuleBudget {
    total_threads: usize,
    busy_threads: std::sync::atomic::AtomicUsize,
    worker_stack_bytes: usize,
}

struct ModulePermit<'a>(&'a IntraModuleBudget);

impl Drop for ModulePermit<'_> {
    fn drop(&mut self) {
        self.0
            .busy_threads
            .fetch_sub(1, std::sync::atomic::Ordering::AcqRel);
    }
}

struct HelperPermits<'a> {
    budget: Option<&'a IntraModuleBudget>,
    count: usize,
}

impl HelperPermits<'_> {
    const fn none() -> Self {
        Self {
            budget: None,
            count: 0,
        }
    }

    const fn count(&self) -> usize {
        self.count
    }
}

impl Drop for HelperPermits<'_> {
    fn drop(&mut self) {
        if self.count > 0
            && let Some(budget) = self.budget
        {
            budget
                .busy_threads
                .fetch_sub(self.count, std::sync::atomic::Ordering::AcqRel);
        }
    }
}

impl IntraModuleBudget {
    const fn new(total_threads: usize, worker_stack_bytes: usize) -> Self {
        Self {
            total_threads,
            busy_threads: std::sync::atomic::AtomicUsize::new(0),
            worker_stack_bytes,
        }
    }

    fn enter_module(&self) -> ModulePermit<'_> {
        self.busy_threads
            .fetch_add(1, std::sync::atomic::Ordering::AcqRel);
        ModulePermit(self)
    }

    fn try_acquire_helpers(&self, wanted: usize) -> HelperPermits<'_> {
        if wanted == 0 {
            return HelperPermits::none();
        }
        let mut current = self.busy_threads.load(std::sync::atomic::Ordering::Acquire);
        loop {
            let free = self.total_threads.saturating_sub(current);
            let grant = wanted.min(free);
            if grant == 0 {
                return HelperPermits::none();
            }
            match self.busy_threads.compare_exchange_weak(
                current,
                current + grant,
                std::sync::atomic::Ordering::AcqRel,
                std::sync::atomic::Ordering::Acquire,
            ) {
                Ok(_) => {
                    return HelperPermits {
                        budget: Some(self),
                        count: grant,
                    };
                }
                Err(observed) => current = observed,
            }
        }
    }
}

struct BatchAdmissionHooks<'a> {
    memory: &'a dyn FrontierMemorySource,
    on_start: Option<&'a mut dyn FnMut(usize, usize)>,
}

/// Decide whether a sequential unrooted admission loop should drop its
/// retained `checker_environment` projection cache under host memory pressure.
///
/// The projection is purely a cache rebuilt on demand from the authoritative K1
/// `Environment` for the next declaration's transitive cone, so dropping it
/// cannot change any logical verdict. Requiring meaningful checker-projection
/// growth since the previous rebuild prevents thrashing when OS/allocator heap
/// arenas (e.g. glibc `brk`) stay mapped above the high-water mark after free.
fn should_shed_batch_checker_environment(
    sample: FrontierMemorySample,
    retained_bytes_since_rebuild: u64,
    total_retained_bytes: u64,
) -> bool {
    let Some(limit) = sample.limit_bytes else {
        return false;
    };
    let high_water = (limit / 10).saturating_mul(6);
    if sample.rss_bytes < high_water {
        return false;
    }
    if sample.rss_bytes >= (limit / 5).saturating_mul(4) {
        let emergency_growth = (limit / 256).min(64 * 1024 * 1024);
        let emergency_retained = (limit / 32).min(512 * 1024 * 1024);
        return retained_bytes_since_rebuild >= emergency_growth
            || total_retained_bytes >= emergency_retained;
    }
    let min_growth = if sample.rss_bytes >= (limit / 4).saturating_mul(3) {
        (limit / 64).min(256 * 1024 * 1024)
    } else {
        (limit / 32).min(1024 * 1024 * 1024)
    };
    retained_bytes_since_rebuild >= min_growth
}

const PARANOID_WITNESS_UNAVAILABLE_REASON: &str = "paranoid policy requires an independent second kernel lane (K2) or external witness, which is not available in this build";

/// Deterministic domain-separated content digest of one authority unit for
/// [`CheckerPolicyV1`] sampling (plan §8.3c, bead `fln-9908`).
///
/// Uses the same Merkle-DAG `Domain::DeclContent` digest as [`Environment`], so
/// heavily shared expressions hash in O(distinct nodes) with zero runtime
/// randomness and zero dependence on iteration order or thread count.
pub fn declaration_content_digest(declaration: &Declaration) -> CheckerContentDigest {
    let digest = match declaration {
        Declaration::Axiom(v) => Environment::decl_content_digest(&ConstantInfo::Axiom(v.clone())),
        Declaration::Defn(v) => Environment::decl_content_digest(&ConstantInfo::Defn(v.clone())),
        Declaration::Thm(v) => Environment::decl_content_digest(&ConstantInfo::Thm(v.clone())),
        Declaration::Opaque(v) => {
            Environment::decl_content_digest(&ConstantInfo::Opaque(v.clone()))
        }
        Declaration::Mutual(defs) => {
            let mut hasher = DomainHasher::new(Domain::ShadowSampling);
            hasher.update(b"fln.policy.mutual/1\0");
            for def in defs {
                hasher
                    .update(&Environment::decl_content_digest(&ConstantInfo::Defn(def.clone())).0);
            }
            hasher.finalize()
        }
        Declaration::Inductive(block) => {
            let mut hasher = DomainHasher::new(Domain::ShadowSampling);
            hasher.update(b"fln.policy.inductive/1\0");
            for ind in &block.types {
                hasher.update(
                    &Environment::decl_content_digest(&ConstantInfo::Induct(ind.clone())).0,
                );
            }
            for ctor in &block.ctors {
                hasher
                    .update(&Environment::decl_content_digest(&ConstantInfo::Ctor(ctor.clone())).0);
            }
            for rec in &block.recursors {
                hasher.update(&Environment::decl_content_digest(&ConstantInfo::Rec(rec.clone())).0);
            }
            hasher.finalize()
        }
        Declaration::Quotient(quots) => {
            let mut hasher = DomainHasher::new(Domain::ShadowSampling);
            hasher.update(b"fln.policy.quotient/1\0");
            for quot in quots {
                hasher
                    .update(&Environment::decl_content_digest(&ConstantInfo::Quot(quot.clone())).0);
            }
            hasher.finalize()
        }
    };
    CheckerContentDigest::new(digest.0)
}

/// Fast zero-rehash content digest for `Release` / `Paranoid` after publication,
/// reusing the `EnvironmentEntry::digest()` already computed by `publish`.
fn published_declaration_content_digest(
    environment: &Environment,
    declaration: &Declaration,
) -> CheckerContentDigest {
    let single = |name: &Name| environment.entry(name).map(|entry| entry.digest());
    let digest = match declaration {
        Declaration::Axiom(v) => single(&v.base.name),
        Declaration::Defn(v) => single(&v.base.name),
        Declaration::Thm(v) => single(&v.base.name),
        Declaration::Opaque(v) => single(&v.base.name),
        Declaration::Mutual(defs) => {
            let mut hasher = DomainHasher::new(Domain::ShadowSampling);
            hasher.update(b"fln.policy.mutual/1\0");
            let mut complete = true;
            for def in defs {
                match single(&def.base.name) {
                    Some(d) => {
                        hasher.update(&d.0);
                    }
                    None => {
                        complete = false;
                        break;
                    }
                }
            }
            complete.then(|| hasher.finalize())
        }
        Declaration::Inductive(block) => {
            let mut hasher = DomainHasher::new(Domain::ShadowSampling);
            hasher.update(b"fln.policy.inductive/1\0");
            let mut complete = true;
            for ind in &block.types {
                match single(&ind.base.name) {
                    Some(d) => {
                        hasher.update(&d.0);
                    }
                    None => {
                        complete = false;
                        break;
                    }
                }
            }
            if complete {
                for ctor in &block.ctors {
                    match single(&ctor.base.name) {
                        Some(d) => {
                            hasher.update(&d.0);
                        }
                        None => {
                            complete = false;
                            break;
                        }
                    }
                }
            }
            if complete {
                for rec in &block.recursors {
                    match single(&rec.base.name) {
                        Some(d) => {
                            hasher.update(&d.0);
                        }
                        None => {
                            complete = false;
                            break;
                        }
                    }
                }
            }
            complete.then(|| hasher.finalize())
        }
        Declaration::Quotient(quots) => {
            let mut hasher = DomainHasher::new(Domain::ShadowSampling);
            hasher.update(b"fln.policy.quotient/1\0");
            let mut complete = true;
            for quot in quots {
                match single(&quot.base.name) {
                    Some(d) => {
                        hasher.update(&d.0);
                    }
                    None => {
                        complete = false;
                        break;
                    }
                }
            }
            complete.then(|| hasher.finalize())
        }
    };
    match digest {
        Some(digest) => CheckerContentDigest::new(digest.0),
        None => declaration_content_digest(declaration),
    }
}

const HIGH_RISK_UNIVERSE_DEPTH: u32 = 8;

/// Classify a declaration's static plan §8.3c high-risk forms using an
/// iterative, DAG-memoized expression walk (O(distinct nodes), immune to shared
/// expression blowup).
pub fn classify_declaration_risks(declaration: &Declaration) -> CheckerRiskProfile {
    let mut risks = CheckerRiskProfile::none();
    let mut roots: Vec<&Expr> = Vec::new();
    match declaration {
        Declaration::Axiom(axiom) => {
            if axiom.is_unsafe {
                risks = risks.with(CheckerHighRiskForm::NativeReduction);
            }
            roots.push(&axiom.base.type_);
        }
        Declaration::Defn(def) => {
            if def.safety != DefinitionSafety::Safe {
                risks = risks.with(CheckerHighRiskForm::NativeReduction);
            }
            roots.push(&def.base.type_);
            roots.push(&def.value);
        }
        Declaration::Thm(thm) => {
            roots.push(&thm.base.type_);
            roots.push(&thm.value);
        }
        Declaration::Opaque(opaque) => {
            if opaque.is_unsafe {
                risks = risks.with(CheckerHighRiskForm::NativeReduction);
            }
            roots.push(&opaque.base.type_);
            roots.push(&opaque.value);
        }
        Declaration::Mutual(defs) => {
            risks = risks.with(CheckerHighRiskForm::NestedOrMutualInductive);
            for def in defs {
                if def.safety != DefinitionSafety::Safe {
                    risks = risks.with(CheckerHighRiskForm::NativeReduction);
                }
                roots.push(&def.base.type_);
                roots.push(&def.value);
            }
        }
        Declaration::Inductive(block) => {
            risks = risks.with(CheckerHighRiskForm::Recursor);
            if block.types.len() > 1
                || block
                    .types
                    .iter()
                    .any(|ind| ind.num_nested > 0 || ind.is_rec || ind.is_reflexive)
            {
                risks = risks.with(CheckerHighRiskForm::NestedOrMutualInductive);
            }
            if block.types.iter().any(|ind| ind.is_unsafe) {
                risks = risks.with(CheckerHighRiskForm::NativeReduction);
            }
            for ind in &block.types {
                roots.push(&ind.base.type_);
            }
            for ctor in &block.ctors {
                roots.push(&ctor.base.type_);
            }
            for rec in &block.recursors {
                roots.push(&rec.base.type_);
                for rule in &rec.rules {
                    roots.push(&rule.rhs);
                }
            }
        }
        Declaration::Quotient(quots) => {
            risks = risks.with(CheckerHighRiskForm::QuotientPrimitive);
            for quot in quots {
                roots.push(&quot.base.type_);
            }
        }
    }

    let mut seen: FastSet<*const ExprNode> = FastSet::default();
    let mut stack = roots;
    while let Some(expr) = stack.pop() {
        if !seen.insert(std::ptr::from_ref(expr.node())) {
            continue;
        }
        match expr.node() {
            ExprNode::Sort { level } => {
                if level.depth() > HIGH_RISK_UNIVERSE_DEPTH {
                    risks = risks.with(CheckerHighRiskForm::DeepUniverse);
                }
            }
            ExprNode::Const { name, levels } => {
                if levels
                    .iter()
                    .any(|level| level.depth() > HIGH_RISK_UNIVERSE_DEPTH)
                {
                    risks = risks.with(CheckerHighRiskForm::DeepUniverse);
                }
                if is_native_reduction_symbol(name) {
                    risks = risks.with(CheckerHighRiskForm::NativeReduction);
                } else if is_quotient_primitive_symbol(name) {
                    risks = risks.with(CheckerHighRiskForm::QuotientPrimitive);
                }
            }
            ExprNode::Lit {
                literal: Literal::Nat(n),
            } => {
                if n.to_u64().is_none_or(|value| value > 1) {
                    risks = risks.with(CheckerHighRiskForm::LiteralArithmetic);
                }
            }
            ExprNode::App { f, a } => {
                stack.push(f);
                stack.push(a);
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                stack.push(binder_type);
                stack.push(body);
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                stack.push(type_);
                stack.push(value);
                stack.push(body);
            }
            ExprNode::Proj { expr, .. } | ExprNode::MData { expr, .. } => {
                stack.push(expr);
            }
            ExprNode::BVar { .. }
            | ExprNode::FVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Lit {
                literal: Literal::Str(_),
            } => {}
        }
    }
    risks
}

fn name_matches_components(name: &Name, expected: &[&str]) -> bool {
    let mut cursor = name.clone();
    for &part in expected.iter().rev() {
        match cursor.leaf_view() {
            LeafView::Str(actual) if actual == part => {}
            _ => return false,
        }
        cursor = cursor.parent();
    }
    cursor.is_anonymous()
}

fn is_native_reduction_symbol(name: &Name) -> bool {
    match name.leaf_view() {
        LeafView::Str("ofReduceBool") => name_matches_components(name, &["Lean", "ofReduceBool"]),
        LeafView::Str("ofReduceNat") => name_matches_components(name, &["Lean", "ofReduceNat"]),
        LeafView::Str("trustCompiler") => name_matches_components(name, &["Lean", "trustCompiler"]),
        LeafView::Str("reduceBool") => name_matches_components(name, &["Lean", "reduceBool"]),
        LeafView::Str("reduceNat") => name_matches_components(name, &["Lean", "reduceNat"]),
        LeafView::Str("eagerReduce") => name_matches_components(name, &["eagerReduce"]),
        LeafView::Str("decide") => {
            name_matches_components(name, &["decide"])
                || name_matches_components(name, &["Decidable", "decide"])
        }
        _ => false,
    }
}

fn is_quotient_primitive_symbol(name: &Name) -> bool {
    match name.leaf_view() {
        LeafView::Str("lift") => name_matches_components(name, &["Quot", "lift"]),
        LeafView::Str("ind") => name_matches_components(name, &["Quot", "ind"]),
        LeafView::Str("sound") => name_matches_components(name, &["Quot", "sound"]),
        _ => false,
    }
}

fn declaration_kind(declaration: &Declaration) -> &'static str {
    match declaration {
        Declaration::Axiom(_) => "axiom",
        Declaration::Defn(_) => "definition",
        Declaration::Thm(_) => "theorem",
        Declaration::Opaque(_) => "opaque",
        Declaration::Mutual(_) => "mutual block",
        Declaration::Inductive(_) => "inductive block",
        Declaration::Quotient(_) => "quotient initialization",
    }
}

#[derive(Debug)]
struct CheckerReview {
    council: Council,
    agreement: Option<CheckerAgreement>,
    successor_environment: Option<CheckerConstantEnvironment>,
    retained_delta_bytes: u64,
    candidate_bytes: u64,
    allocation_failure: Option<(&'static str, usize)>,
}

impl CheckerReview {
    fn from_seat(
        verdict: SeatVerdict,
        agreement: Option<CheckerAgreement>,
        successor_environment: Option<CheckerConstantEnvironment>,
    ) -> Self {
        Self {
            council: Council::of(vec![Seat::new(
                "fln-checker",
                SeatOrigin::IndependentImplementation,
                SeatBounds::not_established(
                    "fln-checker uses an independent structural budget taxonomy",
                ),
                verdict,
            )]),
            agreement,
            successor_environment,
            retained_delta_bytes: 0,
            candidate_bytes: 0,
            allocation_failure: None,
        }
    }

    fn with_memory(mut self, retained_delta_bytes: u64, candidate_bytes: u64) -> Self {
        self.retained_delta_bytes = retained_delta_bytes;
        self.candidate_bytes = candidate_bytes;
        self
    }

    fn no_answer(reason: String) -> Self {
        Self::from_seat(SeatVerdict::NoAnswer { reason }, None, None)
    }

    fn allocation_failure(resource: &'static str, requested: usize, reason: String) -> Self {
        let mut review = Self::no_answer(reason);
        review.allocation_failure = Some((resource, requested));
        review
    }
}

fn checker_defeq_stop_allocation_failure(
    stop: &fln_checker::defeq::DefEqStop,
) -> Option<(&'static str, usize)> {
    use fln_checker::defeq::DefEqStop;
    use fln_checker::nat_reduce::NatReductionStop;
    use fln_checker::numeric::NatStop;

    match stop {
        DefEqStop::NatReduction { stop, .. } => match stop {
            NatReductionStop::AllocationFailed { requested, .. } => Some((
                "fln-checker Nat reduction buffer",
                usize::try_from(*requested).unwrap_or(usize::MAX),
            )),
            NatReductionStop::Numeric {
                stop:
                    NatStop::AllocationFailed {
                        requested_limbs, ..
                    },
                ..
            } => Some((
                "fln-checker Nat limb buffer",
                usize::try_from(*requested_limbs)
                    .unwrap_or(usize::MAX)
                    .saturating_mul(std::mem::size_of::<u64>()),
            )),
            _ => None,
        },
        _ => None,
    }
}

fn checker_admission_stop_allocation_failure(
    stop: &fln_checker::admit::AdmissionStop,
) -> Option<(&'static str, usize)> {
    use fln_checker::admit::AdmissionStop;
    use fln_checker::infer::InferenceStop;

    match stop {
        AdmissionStop::BodyConversion { stop, .. } => checker_defeq_stop_allocation_failure(stop),
        AdmissionStop::DeclaredTypeInference { stop, .. }
        | AdmissionStop::BodyTypeInference { stop, .. } => match stop.as_ref() {
            InferenceStop::DefEq { stop, .. } | InferenceStop::LetValueDefEq { stop, .. } => {
                checker_defeq_stop_allocation_failure(stop)
            }
            _ => None,
        },
        _ => None,
    }
}

pub fn decode_checker_name(
    name: &Name,
    budget: CheckerDecodeBudget,
) -> Result<CheckerName, String> {
    match checker_decode_name(&name.to_canonical_bytes(), budget) {
        CheckerDecodeOutcome::Complete(Ok(name)) => Ok(name),
        CheckerDecodeOutcome::Complete(Err(malformed)) => {
            Err(format!("canonical name decode failed: {malformed:?}"))
        }
        CheckerDecodeOutcome::Inconclusive(stop) => {
            Err(format!("canonical name decode did not finish: {stop:?}"))
        }
    }
}

/// Write `expression` in the checker's sharing-preserving transport
/// ([`fln_checker::wire::SCHEMA_EXPR_DAG`]): one record per distinct subterm,
/// children before parents, so a term shared in memory crosses as its DAG
/// rather than its tree. `None` once the encoding would pass `limit` bytes,
/// without ever holding more than that.
///
/// Equal terms have the same encoding, however much of either is shared in
/// memory. The checker compares terms by their layout, and
/// [`CheckerProjectionCache`] gives one projection to all constants with the
/// same content.
fn encode_checker_expr_dag(expression: &Expr, limit: usize) -> Option<Vec<u8>> {
    use fln_checker::wire as tag;
    use fln_core::expr::ExprNode;

    fn children(node: &ExprNode) -> [Option<&Expr>; 3] {
        match node {
            ExprNode::App { f, a } => [Some(f), Some(a), None],
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => [Some(binder_type), Some(body), None],
            ExprNode::LetE {
                type_, value, body, ..
            } => [Some(type_), Some(value), Some(body)],
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => [Some(expr), None, None],
            ExprNode::BVar { .. }
            | ExprNode::FVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Const { .. }
            | ExprNode::Lit { .. } => [None, None, None],
        }
    }
    // An address is stable while `expression` is borrowed. Nodes at different
    // addresses can be equal: then their records are, since those of their
    // children are the same by then.
    let identity = |term: &Expr| std::ptr::from_ref(term.node()).addr();

    let mut w = CanonWriter::with_limit(limit);
    w.schema(tag::SCHEMA_EXPR_DAG);
    let count_at = w.written();
    w.u64(0);
    let mut index: FastMap<usize, u32> = FastMap::default();
    // Where each record starts, and the last one before it with the same hash.
    let mut records: Vec<(usize, Option<u32>)> = Vec::new();
    let mut by_hash: FastMap<u64, u32> = FastMap::default();
    let mut pending: Vec<(&Expr, bool)> = vec![(expression, false)];
    while let Some((term, children_done)) = pending.pop() {
        let id = identity(term);
        if index.contains_key(&id) {
            continue;
        }
        if !children_done {
            pending.push((term, true));
            for child in children(term.node()).into_iter().rev().flatten() {
                if !index.contains_key(&identity(child)) {
                    pending.push((child, false));
                }
            }
            continue;
        }
        let reference = |term: &Expr| index[&identity(term)];
        let start = w.written();
        match term.node() {
            ExprNode::BVar { idx } => {
                w.u8(tag::EXPR_BVAR);
                w.u32(*idx);
            }
            ExprNode::FVar { id } => {
                w.u8(tag::EXPR_FVAR);
                id.0.write_body(&mut w);
            }
            ExprNode::MVar { id } => {
                w.u8(tag::EXPR_MVAR);
                id.0.write_body(&mut w);
            }
            ExprNode::Sort { level } => {
                w.u8(tag::EXPR_SORT);
                level.write_body(&mut w);
            }
            ExprNode::Const { name, levels } => {
                w.u8(tag::EXPR_CONST);
                name.write_body(&mut w);
                w.u64(levels.len() as u64);
                for level in levels {
                    level.write_body(&mut w);
                }
            }
            ExprNode::App { f, a } => {
                w.u8(tag::EXPR_APP);
                w.u32(reference(f));
                w.u32(reference(a));
            }
            ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            }
            | ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                w.u8(if matches!(term.node(), ExprNode::Lam { .. }) {
                    tag::EXPR_LAM
                } else {
                    tag::EXPR_FORALL
                });
                binder_name.write_body(&mut w);
                w.u32(reference(binder_type));
                w.u32(reference(body));
                // The upstream `BinderInfo.toUInt64` numbering, as in `SCHEMA_EXPR`.
                w.u8(binder_info.to_u64() as u8);
            }
            ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                non_dep,
            } => {
                w.u8(tag::EXPR_LET);
                decl_name.write_body(&mut w);
                w.u32(reference(type_));
                w.u32(reference(value));
                w.u32(reference(body));
                w.bool(*non_dep);
            }
            ExprNode::Lit { literal } => match literal {
                Literal::Nat(n) => {
                    w.u8(tag::EXPR_LIT_NAT);
                    w.u64(n.limbs_le().len() as u64);
                    for limb in n.limbs_le() {
                        w.u64(*limb);
                    }
                }
                Literal::Str(s) => {
                    w.u8(tag::EXPR_LIT_STR);
                    w.str(s);
                }
            },
            ExprNode::MData { data, expr } => {
                w.u8(tag::EXPR_MDATA);
                data.write_body(&mut w);
                w.u32(reference(expr));
            }
            ExprNode::Proj {
                struct_name,
                idx,
                expr,
            } => {
                w.u8(tag::EXPR_PROJ);
                struct_name.write_body(&mut w);
                w.u64(*idx);
                w.u32(reference(expr));
            }
        }
        if w.overflowed() {
            return None;
        }
        let record = &w.stored()[start..];
        let hash = BuildHasherDefault::<FastHasher>::default().hash_one(record);
        let mut known = by_hash.get(&hash).copied();
        while let Some(at) = known {
            let (from, before) = records[at as usize];
            let to = records.get(at as usize + 1).map_or(start, |next| next.0);
            if w.stored()[from..to] == *record {
                break;
            }
            known = before;
        }
        let at = match known {
            Some(at) => {
                w.truncate(start);
                at
            }
            None => {
                let at = u32::try_from(records.len()).ok()?;
                records.push((start, by_hash.insert(hash, at)));
                at
            }
        };
        index.insert(id, at);
    }
    let mut bytes = w.into_bytes();
    bytes[count_at..count_at + 8].copy_from_slice(&(records.len() as u64).to_le_bytes());
    Some(bytes)
}

fn decode_checker_expr(
    expression: &Expr,
    budget: CheckerDecodeBudget,
) -> Result<CheckerExpr, String> {
    // Terms cross as their DAG: canonical tree bytes do not preserve sharing,
    // and one Init theorem's tree encoding is 727 MB over 7,419 distinct nodes.
    // The checker would refuse anything past its input budget, so never build
    // more encoding than it can read.
    let limit = usize::try_from(budget.max_input_bytes).unwrap_or(usize::MAX);
    let Some(bytes) = encode_checker_expr_dag(expression, limit) else {
        return Err(format!(
            "shared expression encoding exceeds the checker's {limit}-byte decode budget"
        ));
    };
    match checker_decode_expr_dag(&bytes, budget) {
        CheckerDecodeOutcome::Complete(Ok(expression)) => Ok(expression),
        CheckerDecodeOutcome::Complete(Err(malformed)) => {
            Err(format!("shared expression decode failed: {malformed:?}"))
        }
        CheckerDecodeOutcome::Inconclusive(stop) => {
            Err(format!("shared expression decode did not finish: {stop:?}"))
        }
    }
}

fn decode_checker_names(
    names: &[Name],
    budget: CheckerDecodeBudget,
) -> Result<Vec<CheckerName>, String> {
    let mut decoded = Vec::new();
    decoded
        .try_reserve_exact(names.len())
        .map_err(|_| format!("could not reserve {} checker names", names.len()))?;
    for name in names {
        decoded.push(decode_checker_name(name, budget)?);
    }
    Ok(decoded)
}

fn checker_constant_safety(is_unsafe: bool) -> CheckerConstantSafety {
    if is_unsafe {
        CheckerConstantSafety::Unsafe
    } else {
        CheckerConstantSafety::Safe
    }
}

fn checker_entry(
    info: &ConstantInfo,
    budget: CheckerDecodeBudget,
) -> Result<CheckerConstantEntry, String> {
    let base = info.constant_val();
    let name = decode_checker_name(&base.name, budget)?;
    let level_parameters = decode_checker_names(&base.level_params, budget)?;
    let type_ = decode_checker_expr(&base.type_, budget)?;
    let declaration = match info {
        ConstantInfo::Axiom(value) => CheckerConstantDeclaration::header(
            level_parameters,
            type_,
            CheckerConstantKind::Axiom,
            checker_constant_safety(value.is_unsafe),
        ),
        ConstantInfo::Defn(value) => {
            let hint = match value.hints {
                ReducibilityHints::Opaque => CheckerReducibilityHint::Opaque,
                ReducibilityHints::Abbrev => CheckerReducibilityHint::Abbrev,
                ReducibilityHints::Regular(height) => CheckerReducibilityHint::Regular(height),
            };
            let safety = match value.safety {
                DefinitionSafety::Unsafe => CheckerDefinitionSafety::Unsafe,
                DefinitionSafety::Safe => CheckerDefinitionSafety::Safe,
                DefinitionSafety::Partial => CheckerDefinitionSafety::Partial,
            };
            let body = CheckerDefinitionBody::new(
                decode_checker_expr(&value.value, budget)?,
                hint,
                safety,
                decode_checker_names(&value.all, budget)?,
            );
            CheckerConstantDeclaration::definition(
                level_parameters,
                type_,
                checker_constant_safety(matches!(value.safety, DefinitionSafety::Unsafe)),
                body,
            )
        }
        ConstantInfo::Thm(value) => CheckerConstantDeclaration::theorem(
            level_parameters,
            type_,
            decode_checker_expr(&value.value, budget)?,
            decode_checker_names(&value.all, budget)?,
        ),
        ConstantInfo::Opaque(value) => CheckerConstantDeclaration::opaque(
            level_parameters,
            type_,
            checker_constant_safety(value.is_unsafe),
            decode_checker_expr(&value.value, budget)?,
            decode_checker_names(&value.all, budget)?,
        ),
        ConstantInfo::Quot(value) => {
            let kind = match value.kind {
                QuotKind::Type => CheckerQuotientKind::Type,
                QuotKind::Ctor => CheckerQuotientKind::Constructor,
                QuotKind::Lift => CheckerQuotientKind::Lift,
                QuotKind::Ind => CheckerQuotientKind::Induction,
            };
            CheckerConstantDeclaration::quotient(level_parameters, type_, kind)
        }
        ConstantInfo::Induct(value) => CheckerConstantDeclaration::inductive(
            level_parameters,
            type_,
            checker_constant_safety(value.is_unsafe),
            CheckerInductiveDeclaration::new(
                value.num_params,
                value.num_indices,
                decode_checker_names(&value.all, budget)?,
                decode_checker_names(&value.ctors, budget)?,
                value.num_nested,
                value.is_rec,
                value.is_reflexive,
            ),
        ),
        ConstantInfo::Ctor(value) => CheckerConstantDeclaration::constructor(
            level_parameters,
            type_,
            checker_constant_safety(value.is_unsafe),
            CheckerConstructorDeclaration::new(
                decode_checker_name(&value.induct, budget)?,
                value.cidx,
                value.num_params,
                value.num_fields,
            ),
        ),
        ConstantInfo::Rec(value) => {
            let mut rules = Vec::new();
            rules.try_reserve_exact(value.rules.len()).map_err(|_| {
                format!(
                    "could not reserve {} checker recursor rules",
                    value.rules.len()
                )
            })?;
            for rule in &value.rules {
                rules.push(CheckerRecursorRule::new(
                    decode_checker_name(&rule.ctor, budget)?,
                    rule.nfields,
                    decode_checker_expr(&rule.rhs, budget)?,
                ));
            }
            CheckerConstantDeclaration::recursor(
                level_parameters,
                type_,
                checker_constant_safety(value.is_unsafe),
                CheckerRecursorDeclaration::new(
                    decode_checker_names(&value.all, budget)?,
                    value.num_params,
                    value.num_indices,
                    value.num_motives,
                    value.num_minors,
                    rules,
                    value.k,
                ),
            )
        }
    };
    Ok(CheckerConstantEntry::new(name, declaration))
}

/// Constants the independent checker resolves by spelling (literal typing and
/// the Nat, String and Bool reducers) rather than by a reference in the term,
/// so a projection covering a candidate carries them whenever they exist.
const CHECKER_BUILTIN_NAMES: &[&[&str]] = &[
    &["Nat"],
    &["Nat", "zero"],
    &["Nat", "succ"],
    &["Nat", "rec"],
    &["Bool"],
    &["Bool", "true"],
    &["Bool", "false"],
    &["Eq"],
    &["Eq", "refl"],
    &["String"],
    &["String", "ofList"],
    &["Char"],
    &["Char", "ofNat"],
    &["List"],
    &["List", "nil"],
    &["List", "cons"],
];

const QUOTIENT_FAMILY: &[&[&str]] = &[
    &["Quot"],
    &["Quot", "mk"],
    &["Quot", "lift"],
    &["Quot", "ind"],
];

fn collect_constant_names(root: &Expr, seen: &mut FastSet<*const ExprNode>, out: &mut Vec<Name>) {
    let mut stack = vec![root];
    while let Some(expr) = stack.pop() {
        if !seen.insert(std::ptr::from_ref(expr.node())) {
            continue;
        }
        match expr.node() {
            ExprNode::Const { name, .. } => out.push(name.clone()),
            ExprNode::Proj {
                struct_name, expr, ..
            } => {
                out.push(struct_name.clone());
                stack.push(expr);
            }
            ExprNode::App { f, a } => {
                stack.push(f);
                stack.push(a);
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                stack.push(binder_type);
                stack.push(body);
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                stack.push(type_);
                stack.push(value);
                stack.push(body);
            }
            ExprNode::MData { expr, .. } => stack.push(expr),
            ExprNode::BVar { .. }
            | ExprNode::FVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Lit { .. } => {}
        }
    }
}

/// Queue base dependencies for independent-checker projection. Base theorems
/// are projected header-only and hydrated on demand if eager WHNF ever demands
/// unfolding one (e.g., as a recursor major premise), so their proof bodies are
/// not walked eagerly here. Opaque values stay folded.
fn queue_base_dependencies(
    info: &ConstantInfo,
    seen: &mut FastSet<*const ExprNode>,
    pending: &mut Vec<Name>,
) {
    collect_constant_names(&info.constant_val().type_, seen, pending);
    match info {
        ConstantInfo::Defn(value) => collect_constant_names(&value.value, seen, pending),
        ConstantInfo::Induct(value) => {
            pending.extend(value.all.iter().cloned());
            pending.extend(value.ctors.iter().cloned());
        }
        ConstantInfo::Ctor(value) => pending.push(value.induct.clone()),
        ConstantInfo::Rec(value) => {
            pending.extend(value.all.iter().cloned());
            for rule in &value.rules {
                pending.push(rule.ctor.clone());
                collect_constant_names(&rule.rhs, seen, pending);
            }
        }
        ConstantInfo::Quot(_) => pending.extend(
            QUOTIENT_FAMILY
                .iter()
                .map(|parts| Name::from_components(parts.iter().copied())),
        ),
        ConstantInfo::Axiom(_) | ConstantInfo::Opaque(_) | ConstantInfo::Thm(_) => {}
    }
}

/// Rebuild the reducible values available in a retained checker environment.
/// Opaque and Theorem headers suffice by default: opaques cannot unfold, and
/// theorems are hydrated on demand if eager WHNF demands unfolding one.
fn checker_base_entry(
    info: &ConstantInfo,
    budget: CheckerDecodeBudget,
) -> Result<CheckerConstantEntry, String> {
    match info {
        ConstantInfo::Opaque(value) => {
            let base = &value.base;
            Ok(CheckerConstantEntry::new(
                decode_checker_name(&base.name, budget)?,
                CheckerConstantDeclaration::header(
                    decode_checker_names(&base.level_params, budget)?,
                    decode_checker_expr(&base.type_, budget)?,
                    CheckerConstantKind::Opaque,
                    checker_constant_safety(value.is_unsafe),
                ),
            ))
        }
        ConstantInfo::Thm(value) => {
            let base = &value.base;
            Ok(CheckerConstantEntry::elided_theorem(
                decode_checker_name(&base.name, budget)?,
                decode_checker_names(&base.level_params, budget)?,
                decode_checker_expr(&base.type_, budget)?,
            ))
        }
        _ => checker_entry(info, budget),
    }
}

/// The checker environment a candidate is reviewed against: `retained` (or an
/// empty projection) extended with every base constant the candidate's terms
/// can reach and that is not projected yet.
///
/// A constant this walk misses can only make the checker report an unknown
/// constant, which is a non-answer and never an admission. With no retained
/// projection the aggregate environment budget bounds the whole closure; with
/// one, the constants added here are counted against `max_constants` because
/// each `extend` bounds only its own entry.
fn name_footprint_bytes(name: &Name) -> u64 {
    let mut total = 0_u64;
    let mut current = name.clone();
    while !current.is_anonymous() {
        total = total.saturating_add(std::mem::size_of::<Name>() as u64);
        if let fln_core::name::LeafView::Str(text) = current.leaf_view() {
            total = total.saturating_add(text.len() as u64);
        }
        current = current.parent();
    }
    total
}

fn expr_dag_footprint_bytes(root: &Expr, seen: &mut std::collections::HashSet<usize>) -> u64 {
    let mut total = 0_u64;
    let mut stack = vec![root];
    while let Some(expr) = stack.pop() {
        if !seen.insert(std::ptr::from_ref(expr.node()).addr()) {
            continue;
        }
        total = total.saturating_add((std::mem::size_of::<ExprNode>() + 16) as u64);
        match expr.node() {
            ExprNode::Const { name, levels } => {
                total = total
                    .saturating_add(name_footprint_bytes(name))
                    .saturating_add(
                        (levels.len() * std::mem::size_of::<fln_core::level::Level>()) as u64,
                    );
            }
            ExprNode::App { f, a } => {
                stack.push(f);
                stack.push(a);
            }
            ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                ..
            }
            | ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                ..
            } => {
                total = total.saturating_add(name_footprint_bytes(binder_name));
                stack.push(binder_type);
                stack.push(body);
            }
            ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                ..
            } => {
                total = total.saturating_add(name_footprint_bytes(decl_name));
                stack.push(type_);
                stack.push(value);
                stack.push(body);
            }
            ExprNode::Lit { literal } => match literal {
                fln_core::expr::Literal::Nat(nat) => {
                    total = total.saturating_add((nat.limbs_le().len() * 8) as u64);
                }
                fln_core::expr::Literal::Str(text) => {
                    total = total.saturating_add(text.len() as u64);
                }
            },
            ExprNode::MData { expr, .. } => stack.push(expr),
            ExprNode::Proj {
                struct_name, expr, ..
            } => {
                total = total.saturating_add(name_footprint_bytes(struct_name));
                stack.push(expr);
            }
            ExprNode::BVar { .. }
            | ExprNode::FVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. } => {}
        }
    }
    total
}

fn constant_info_footprint_bytes(
    info: &ConstantInfo,
    seen: &mut std::collections::HashSet<usize>,
) -> u64 {
    let base = info.constant_val();
    let mut total = (std::mem::size_of::<ConstantInfo>() as u64)
        .saturating_add(name_footprint_bytes(&base.name))
        .saturating_add(
            base.level_params
                .iter()
                .map(name_footprint_bytes)
                .fold(0_u64, u64::saturating_add),
        )
        .saturating_add(expr_dag_footprint_bytes(&base.type_, seen));
    match info {
        ConstantInfo::Defn(value) => {
            total = total.saturating_add(expr_dag_footprint_bytes(&value.value, seen));
        }
        ConstantInfo::Thm(value) => {
            total = total.saturating_add(expr_dag_footprint_bytes(&value.value, seen));
        }
        ConstantInfo::Opaque(value) => {
            total = total.saturating_add(expr_dag_footprint_bytes(&value.value, seen));
        }
        ConstantInfo::Rec(value) => {
            for rule in &value.rules {
                total = total
                    .saturating_add(name_footprint_bytes(&rule.ctor))
                    .saturating_add(expr_dag_footprint_bytes(&rule.rhs, seen));
            }
        }
        ConstantInfo::Axiom(_)
        | ConstantInfo::Quot(_)
        | ConstantInfo::Induct(_)
        | ConstantInfo::Ctor(_) => {}
    }
    total
}

fn decoded_olean_image_bytes(decoded: &DecodedOlean) -> u64 {
    let mut seen = std::collections::HashSet::new();
    let mut total = std::mem::size_of::<DecodedOlean>() as u64;
    for import in &decoded.module.imports {
        total = total
            .saturating_add(std::mem::size_of_val(import) as u64)
            .saturating_add(name_footprint_bytes(&import.module));
    }
    for name in &decoded.module.const_names {
        total = total.saturating_add((std::mem::size_of::<String>() + name.capacity()) as u64);
    }
    total = total.saturating_add(
        decoded
            .module
            .extra_const_names
            .saturating_mul(std::mem::size_of::<Name>() as u64),
    );
    for info in &decoded.constants {
        total = total.saturating_add(constant_info_footprint_bytes(info, &mut seen));
    }
    match &decoded.independent {
        IndependentReading::Read(entries) => {
            let entry_size = std::mem::size_of::<(CheckerName, fln_hash::domain::Digest)>() as u64;
            // Account for both the reading vector and the `ArtifactReadings` hash table.
            total = total.saturating_add((entries.len() as u64).saturating_mul(entry_size * 2));
        }
        IndependentReading::Unread(reason) => {
            total = total.saturating_add(reason.capacity() as u64);
        }
    }
    total
}

fn environment_entries_bytes(entries: &[EnvironmentEntry]) -> u64 {
    let mut seen = std::collections::HashSet::new();
    let mut total = std::mem::size_of_val(entries) as u64;
    for entry in entries {
        total = total.saturating_add(constant_info_footprint_bytes(
            entry.declaration(),
            &mut seen,
        ));
    }
    total
}

fn frontier_closure_merge_delta_bytes(job: &FrontierJob) -> u64 {
    let Some(base) = &job.base else {
        return 0;
    };
    let mut seen = std::collections::HashSet::new();
    let mut total = 0_u64;
    for module in &job.closure {
        if base.closure.contains(&module.index) {
            continue;
        }
        for entry in &module.admitted {
            total = total
                .saturating_add(constant_info_footprint_bytes(
                    entry.declaration(),
                    &mut seen,
                ))
                .saturating_add(64);
        }
    }
    total
}

fn checker_wire_expr_bytes(
    expr: &fln_checker::wire::WireExpr,
    seen_slices: &mut FastSet<usize>,
) -> u64 {
    let mut total = 0_u64;
    if !expr.nodes().is_empty() && seen_slices.insert(expr.nodes().as_ptr().addr()) {
        total = total.saturating_add((std::mem::size_of_val(expr.nodes()) + 24) as u64);
    }
    if !expr.levels().is_empty() && seen_slices.insert(expr.levels().as_ptr().addr()) {
        total = total.saturating_add((std::mem::size_of_val(expr.levels()) + 24) as u64);
    }
    total
}

fn checker_entries_bytes(entries: &[CheckerConstantEntry]) -> u64 {
    let mut seen_slices = FastSet::default();
    let mut total = 0_u64;
    for entry in entries {
        let decl = entry.declaration();
        total = total
            .saturating_add((std::mem::size_of::<CheckerConstantEntry>() + 64) as u64)
            .saturating_add(checker_wire_expr_bytes(decl.type_(), &mut seen_slices));
        if let Some(body) = decl.body_value() {
            total = total.saturating_add(checker_wire_expr_bytes(body, &mut seen_slices));
        }
        if let Some(rec) = decl.recursor_metadata() {
            for rule in rec.rules() {
                total = total.saturating_add(checker_wire_expr_bytes(rule.rhs(), &mut seen_slices));
            }
        }
    }
    total
}

fn checker_builtin_names() -> &'static [Name] {
    static NAMES: std::sync::OnceLock<Vec<Name>> = std::sync::OnceLock::new();
    NAMES.get_or_init(|| {
        CHECKER_BUILTIN_NAMES
            .iter()
            .map(|parts| Name::from_components(parts.iter().copied()))
            .collect()
    })
}

#[derive(Clone)]
struct CachedBaseProjection {
    validated: CheckerValidatedConstant,
    base_deps: std::sync::Arc<[Name]>,
    bytes: u64,
}

/// Content-addressed (`Digest`-keyed) projection cache shared across workers
/// within a single `schedule_olean_module_set_planned` run, and by the source
/// admissions of a process ([`source_projections`]).
///
/// Keying by the cryptographic BLAKE3 `Digest` of each `ConstantInfo` guarantees
/// schedule independence (`FL-INV-01`) even across subsumed repeat declarations
/// that share a name with distinct proof digests, while ensuring every base
/// constant merged across independent import branches is projected, validated,
/// and allocated once and shared by `Arc` across all downstream modules.
struct CheckerProjectionCache {
    shards: [std::sync::RwLock<ProjectionShard>; 64],
    /// Held by the thread that converts a constant, for the others that need the same one. There
    /// are enough of them that different constants seldom share one.
    converting: [std::sync::Mutex<()>; 512],
    /// What a shard may hold. One that is full starts anew; projections in use stay alive.
    shard_bytes: u64,
}

#[derive(Default)]
struct ProjectionShard {
    entries: std::collections::HashMap<fln_hash::domain::Digest, CachedBaseProjection>,
    bytes: u64,
}

/// The projections source admissions share. A command that declares nothing (`#eval`, `#guard`,
/// `example`) leaves its engine as it was, and a theorem prepared on a worker does so there, so
/// what each of them has the checker read would otherwise be converted again for the next one.
///
/// Only the default bounds share: a projection is made under the caller's bounds, and a hit must
/// not answer for tighter ones.
fn source_projections(limits: CheckerExecutionLimits) -> Option<&'static CheckerProjectionCache> {
    const SHARD_BYTES: u64 = 4 * 1024 * 1024;
    static SHARED: std::sync::LazyLock<CheckerProjectionCache> =
        std::sync::LazyLock::new(|| CheckerProjectionCache::holding(SHARD_BYTES));
    let default = CheckerExecutionLimits::default();
    (limits.decode == default.decode && limits.environment == default.environment).then(|| &*SHARED)
}

impl CheckerProjectionCache {
    fn new() -> Self {
        Self::holding(u64::MAX)
    }

    fn holding(shard_bytes: u64) -> Self {
        Self {
            shards: std::array::from_fn(|_| std::sync::RwLock::default()),
            converting: std::array::from_fn(|_| std::sync::Mutex::default()),
            shard_bytes,
        }
    }

    #[inline]
    fn shard_index(digest: fln_hash::domain::Digest) -> usize {
        usize::from(digest.0[0] & 63)
    }

    fn get_cached(&self, digest: fln_hash::domain::Digest) -> Option<CachedBaseProjection> {
        self.shards[Self::shard_index(digest)]
            .read()
            .ok()
            .and_then(|shard| shard.entries.get(&digest).cloned())
    }

    fn get_or_project(
        &self,
        entry: &EnvironmentEntry,
        limits: CheckerExecutionLimits,
    ) -> Result<CachedBaseProjection, String> {
        let digest = entry.digest();
        if let Some(hit) = self.get_cached(digest) {
            return Ok(hit);
        }
        // The proofs of a file need the same constants at about the same time.
        let lock = usize::from(u16::from_le_bytes([digest.0[1], digest.0[2]]) % 512);
        let _converting = self.converting[lock]
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(hit) = self.get_cached(digest) {
            return Ok(hit);
        }
        let info = entry.declaration();
        let raw = checker_base_entry(info, limits.decode)?;
        let bytes = checker_entries_bytes(std::slice::from_ref(&raw));
        let validated = match CheckerConstantEnvironment::validate_entry(raw, limits.environment) {
            Ok(validated) => validated,
            Err(other) => return Err(checker_projection_failure(other).unwrap_err()),
        };
        let mut seen_nodes = FastSet::default();
        let mut raw_deps = Vec::new();
        queue_base_dependencies(info, &mut seen_nodes, &mut raw_deps);
        let mut seen_names = FastSet::with_capacity_and_hasher(raw_deps.len(), Default::default());
        raw_deps.retain(|dep| seen_names.insert(dep.clone()));
        let cached = CachedBaseProjection {
            validated,
            base_deps: std::sync::Arc::from(raw_deps),
            bytes,
        };
        if let Ok(mut shard) = self.shards[Self::shard_index(digest)].write() {
            if let Some(present) = shard.entries.get(&digest) {
                return Ok(present.clone());
            }
            if shard.bytes.saturating_add(bytes) > self.shard_bytes {
                *shard = ProjectionShard::default();
            }
            if bytes <= self.shard_bytes {
                shard.bytes = shard.bytes.saturating_add(bytes);
                shard.entries.insert(digest, cached.clone());
            }
        }
        Ok(cached)
    }
}

impl Drop for CheckerProjectionCache {
    fn drop(&mut self) {
        #[cfg(not(target_arch = "wasm32"))]
        {
            if std::thread::panicking() {
                return;
            }
            let mut taken = Vec::with_capacity(self.shards.len());
            let mut total = 0usize;
            for shard in &mut self.shards {
                if let Ok(shard) = shard.get_mut() {
                    let map = &mut shard.entries;
                    total = total.saturating_add(map.len());
                    if !map.is_empty() {
                        taken.push(std::mem::take(map));
                    }
                }
            }
            if total < 16_384 || taken.len() < 8 {
                return;
            }
            let workers = 16usize.min(taken.len());
            let chunk_size = taken.len().div_ceil(workers);
            let mut iter = taken.into_iter();
            let mut chunks = Vec::with_capacity(workers);
            loop {
                let chunk: Vec<_> = iter.by_ref().take(chunk_size).collect();
                if chunk.is_empty() {
                    break;
                }
                chunks.push(chunk);
            }
            std::thread::scope(|scope| {
                for chunk in chunks {
                    let _ = std::thread::Builder::new()
                        .name("fln-proj-drop".to_owned())
                        .spawn_scoped(scope, move || drop(chunk));
                }
            });
        }
    }
}

#[cfg(test)]
fn checker_environment_covering(
    environment: &Environment,
    retained: Option<&CheckerConstantEnvironment>,
    roots: &[&Expr],
    limits: CheckerExecutionLimits,
) -> Result<(CheckerConstantEnvironment, u64), String> {
    checker_environment_covering_cached(environment, retained, roots, limits, None)
}

fn checker_environment_covering_cached(
    environment: &Environment,
    retained: Option<&CheckerConstantEnvironment>,
    roots: &[&Expr],
    limits: CheckerExecutionLimits,
    projection_cache: Option<&CheckerProjectionCache>,
) -> Result<(CheckerConstantEnvironment, u64), String> {
    let mut seen = FastSet::default();
    let mut pending = Vec::new();
    for root in roots {
        collect_constant_names(root, &mut seen, &mut pending);
    }
    pending.extend(checker_builtin_names().iter().cloned());
    let mut visited = FastSet::with_capacity_and_hasher(pending.len(), Default::default());
    if let Some(cache) = projection_cache {
        let mut validated_entries = Vec::new();
        let mut covered_bytes = 0_u64;
        while let Some(name) = pending.pop() {
            if !visited.insert(name.clone()) {
                continue;
            }
            let Some(digest) = environment.decl_digest(&name) else {
                continue;
            };
            if let Some(cached) = cache.get_cached(digest) {
                if retained.is_some_and(|env| env.find(cached.validated.name()).is_some()) {
                    continue;
                }
                covered_bytes = covered_bytes.saturating_add(cached.bytes);
                validated_entries.push(cached.validated);
                for dep in cached.base_deps.iter() {
                    if !visited.contains(dep) {
                        pending.push(dep.clone());
                    }
                }
                continue;
            }
            if let Some(env) = retained
                && env
                    .find(&decode_checker_name(&name, limits.decode)?)
                    .is_some()
            {
                continue;
            }
            let Some(entry) = environment.entry(&name) else {
                continue;
            };
            let cached = cache.get_or_project(&entry, limits)?;
            covered_bytes = covered_bytes.saturating_add(cached.bytes);
            validated_entries.push(cached.validated);
            for dep in cached.base_deps.iter() {
                if !visited.contains(dep) {
                    pending.push(dep.clone());
                }
            }
        }
        if validated_entries.is_empty() {
            return Ok((
                retained
                    .cloned()
                    .unwrap_or_else(CheckerConstantEnvironment::empty),
                0,
            ));
        }
        let added = u64::try_from(validated_entries.len()).unwrap_or(u64::MAX);
        if added > limits.environment.max_constants {
            return Err(format!(
                "covering {added} base constants exceeds the checker constant budget {}",
                limits.environment.max_constants
            ));
        }
        let mut projected = retained
            .cloned()
            .unwrap_or_else(CheckerConstantEnvironment::empty);
        for validated in &validated_entries {
            match projected.extend_validated(validated) {
                Ok(environment) => projected = environment,
                Err(dup_name) => {
                    return Err(format!(
                        "checker environment refused its projection: DuplicateConstant {{ name: {dup_name:?} }}"
                    ));
                }
            }
        }
        return Ok((projected, covered_bytes));
    }

    let mut entries = Vec::new();
    while let Some(name) = pending.pop() {
        if !visited.insert(name.clone()) {
            continue;
        }
        let Some(info) = environment.find(&name) else {
            continue;
        };
        if let Some(retained) = retained
            && retained
                .find(&decode_checker_name(&name, limits.decode)?)
                .is_some()
        {
            continue;
        }
        entries.push(checker_base_entry(info, limits.decode)?);
        queue_base_dependencies(info, &mut seen, &mut pending);
    }
    let covered_bytes = checker_entries_bytes(&entries);
    let outcome = match retained {
        None => CheckerConstantEnvironment::build(entries, limits.environment),
        Some(retained) => {
            if entries.is_empty() {
                return Ok((retained.clone(), 0));
            }
            let added = u64::try_from(entries.len()).unwrap_or(u64::MAX);
            if added > limits.environment.max_constants {
                return Err(format!(
                    "covering {added} base constants exceeds the checker constant budget {}",
                    limits.environment.max_constants
                ));
            }
            let mut projected = retained.clone();
            for entry in entries {
                match projected.extend(entry, limits.environment) {
                    CheckerEnvironmentOutcome::Complete { environment, .. } => {
                        projected = environment;
                    }
                    other => {
                        return checker_projection_failure(other).map(|e| (e, covered_bytes));
                    }
                }
            }
            return Ok((projected, covered_bytes));
        }
    };
    match outcome {
        CheckerEnvironmentOutcome::Complete { environment, .. } => Ok((environment, covered_bytes)),
        other => checker_projection_failure(other).map(|e| (e, covered_bytes)),
    }
}

fn checker_projection_failure(
    outcome: CheckerEnvironmentOutcome,
) -> Result<CheckerConstantEnvironment, String> {
    Err(match outcome {
        CheckerEnvironmentOutcome::Complete { .. } => {
            "checker environment projection completed where a failure was reported".to_owned()
        }
        CheckerEnvironmentOutcome::Refused { refusal, .. } => {
            format!("checker environment refused its projection: {refusal:?}")
        }
        CheckerEnvironmentOutcome::Inconclusive(stop) => {
            format!("checker environment projection did not finish: {stop:?}")
        }
        CheckerEnvironmentOutcome::InternalFault { fault, .. } => {
            format!("checker environment projection hit an internal fault: {fault:?}")
        }
    })
}

fn review_mutual_with_independent_checker(
    environment: &Environment,
    retained_environment: Option<&CheckerConstantEnvironment>,
    definitions: &[DefinitionVal],
    limits: CheckerExecutionLimits,
    reading: ReadingCheck<'_>,
    projection_cache: Option<&CheckerProjectionCache>,
) -> CheckerReview {
    let mut candidates = Vec::new();
    if candidates.try_reserve_exact(definitions.len()).is_err() {
        return CheckerReview::no_answer(format!(
            "could not reserve {} checker mutual-block members",
            definitions.len()
        ));
    }
    for (index, definition) in definitions.iter().enumerate() {
        match checker_entry(&ConstantInfo::Defn(definition.clone()), limits.decode) {
            Ok(candidate) => candidates.push(candidate),
            Err(detail) => {
                return CheckerReview::no_answer(format!(
                    "mutual-block member {index} projection into fln-checker failed: {detail}"
                ));
            }
        }
    }
    let candidate_bytes = checker_entries_bytes(&candidates);
    if let Some(review) = reading_review(&candidates, reading) {
        return review.with_memory(0, candidate_bytes);
    }

    let roots: Vec<&Expr> = definitions
        .iter()
        .flat_map(|definition| [&definition.base.type_, &definition.value])
        .collect();
    let (projected, covered_bytes) = match checker_environment_covering_cached(
        environment,
        retained_environment,
        &roots,
        limits,
        projection_cache,
    ) {
        Ok(covered) => covered,
        Err(detail) => {
            return CheckerReview::no_answer(format!(
                "base projection into fln-checker failed: {detail}"
            ))
            .with_memory(0, candidate_bytes);
        }
    };

    let (verdict, work_env, hydrated_bytes) = match retry_with_theorem_hydration_cached(
        environment,
        projected,
        limits,
        projection_cache,
        |checker_env| fln_checker::admit::admit_block(checker_env, &candidates, limits.admission),
        |verdict| match verdict {
            CheckerBlockVerdict::MemberInconclusive { stop, .. } => stop.missing_theorem_body(),
            _ => None,
        },
    ) {
        Ok(result) => result,
        Err(detail) => {
            return CheckerReview::no_answer(format!(
                "on-demand theorem hydration into fln-checker failed: {detail}"
            ))
            .with_memory(covered_bytes, candidate_bytes);
        }
    };
    let covered_bytes = covered_bytes.saturating_add(hydrated_bytes);
    match verdict {
        CheckerBlockVerdict::Admitted(admission) => {
            let agreement = CheckerAgreement {
                schema: admission.schema(),
                ground: admission.ground(),
            };
            let mut successor = work_env;
            for candidate in candidates {
                let member = candidate.name().clone();
                match successor.extend(candidate, limits.environment) {
                    CheckerEnvironmentOutcome::Complete {
                        environment: extended,
                        ..
                    } => successor = extended,
                    CheckerEnvironmentOutcome::Refused { refusal, .. } => {
                        return CheckerReview::no_answer(format!(
                            "fln-checker refused mutual member {member:?} retention: {refusal:?}"
                        ))
                        .with_memory(covered_bytes, candidate_bytes);
                    }
                    CheckerEnvironmentOutcome::Inconclusive(stop) => {
                        return CheckerReview::no_answer(format!(
                            "fln-checker could not retain mutual member {member:?}: {stop:?}"
                        ))
                        .with_memory(covered_bytes, candidate_bytes);
                    }
                    CheckerEnvironmentOutcome::InternalFault { fault, .. } => {
                        return CheckerReview::no_answer(format!(
                            "fln-checker hit an internal fault while retaining mutual member \
                             {member:?}: {fault:?}"
                        ))
                        .with_memory(covered_bytes, candidate_bytes);
                    }
                }
            }
            CheckerReview::from_seat(SeatVerdict::Agrees, Some(agreement), Some(successor))
                .with_memory(
                    covered_bytes.saturating_add(candidate_bytes),
                    candidate_bytes,
                )
        }
        CheckerBlockVerdict::Rejected(rejection) => CheckerReview::from_seat(
            SeatVerdict::Disagrees {
                detail: format!("fln-checker rejected the mutual block: {rejection:?}"),
            },
            None,
            None,
        )
        .with_memory(covered_bytes, candidate_bytes),
        CheckerBlockVerdict::MemberRejected { member, rejection } => CheckerReview::from_seat(
            SeatVerdict::Disagrees {
                detail: format!("fln-checker rejected mutual member {member:?}: {rejection:?}"),
            },
            None,
            None,
        )
        .with_memory(covered_bytes, candidate_bytes),
        CheckerBlockVerdict::MemberDeferred { member, deferred } => CheckerReview::no_answer(
            format!("fln-checker deferred mutual member {member:?}: {deferred:?}"),
        )
        .with_memory(covered_bytes, candidate_bytes),
        CheckerBlockVerdict::MemberInconclusive { member, stop } => CheckerReview::no_answer(
            format!("fln-checker exhausted or was cancelled on mutual member {member:?}: {stop:?}"),
        )
        .with_memory(covered_bytes, candidate_bytes),
        CheckerBlockVerdict::MemberFault { member, fault } => CheckerReview::no_answer(format!(
            "fln-checker hit an internal fault on mutual member {member:?}: {fault:?}"
        ))
        .with_memory(covered_bytes, candidate_bytes),
    }
}

fn review_quotient_with_independent_checker(
    environment: &Environment,
    retained_environment: Option<&CheckerConstantEnvironment>,
    declarations: &[QuotVal],
    limits: CheckerExecutionLimits,
    reading: ReadingCheck<'_>,
    projection_cache: Option<&CheckerProjectionCache>,
) -> CheckerReview {
    let mut candidates = Vec::new();
    if candidates.try_reserve_exact(declarations.len()).is_err() {
        return CheckerReview::no_answer(format!(
            "could not reserve {} checker quotient members",
            declarations.len()
        ));
    }
    for (index, declaration) in declarations.iter().enumerate() {
        match checker_entry(&ConstantInfo::Quot(declaration.clone()), limits.decode) {
            Ok(candidate) => candidates.push(candidate),
            Err(detail) => {
                return CheckerReview::no_answer(format!(
                    "quotient member {index} projection into fln-checker failed: {detail}"
                ));
            }
        }
    }
    let candidate_bytes = checker_entries_bytes(&candidates);
    if let Some(review) = reading_review(&candidates, reading) {
        return review.with_memory(0, candidate_bytes);
    }

    let roots: Vec<&Expr> = declarations
        .iter()
        .map(|declaration| &declaration.base.type_)
        .collect();
    let (environment, covered_bytes) = match checker_environment_covering_cached(
        environment,
        retained_environment,
        &roots,
        limits,
        projection_cache,
    ) {
        Ok(covered) => covered,
        Err(detail) => {
            return CheckerReview::no_answer(format!(
                "base projection into fln-checker failed: {detail}"
            ))
            .with_memory(0, candidate_bytes);
        }
    };

    match fln_checker::admit::admit_quotient(&environment, &candidates, limits.admission) {
        CheckerQuotientVerdict::Admitted(admission) => {
            let agreement = CheckerAgreement {
                schema: admission.schema(),
                ground: admission.ground(),
            };
            let mut successor = environment;
            for candidate in candidates {
                let member = candidate.name().clone();
                match successor.extend(candidate, limits.environment) {
                    CheckerEnvironmentOutcome::Complete {
                        environment: extended,
                        ..
                    } => successor = extended,
                    CheckerEnvironmentOutcome::Refused { refusal, .. } => {
                        return CheckerReview::no_answer(format!(
                            "fln-checker refused quotient member {member:?} retention: {refusal:?}"
                        ))
                        .with_memory(covered_bytes, candidate_bytes);
                    }
                    CheckerEnvironmentOutcome::Inconclusive(stop) => {
                        return CheckerReview::no_answer(format!(
                            "fln-checker could not retain quotient member {member:?}: {stop:?}"
                        ))
                        .with_memory(covered_bytes, candidate_bytes);
                    }
                    CheckerEnvironmentOutcome::InternalFault { fault, .. } => {
                        return CheckerReview::no_answer(format!(
                            "fln-checker faulted while retaining quotient member {member:?}: \
                             {fault:?}"
                        ))
                        .with_memory(covered_bytes, candidate_bytes);
                    }
                }
            }
            CheckerReview::from_seat(SeatVerdict::Agrees, Some(agreement), Some(successor))
                .with_memory(
                    covered_bytes.saturating_add(candidate_bytes),
                    candidate_bytes,
                )
        }
        CheckerQuotientVerdict::Rejected(rejection) => CheckerReview::from_seat(
            SeatVerdict::Disagrees {
                detail: format!("fln-checker rejected quotient initialization: {rejection:?}"),
            },
            None,
            None,
        )
        .with_memory(covered_bytes, candidate_bytes),
        CheckerQuotientVerdict::Inconclusive(stop) => CheckerReview::no_answer(format!(
            "fln-checker exhausted or was cancelled during quotient initialization: {stop:?}"
        ))
        .with_memory(covered_bytes, candidate_bytes),
        CheckerQuotientVerdict::InternalFault(fault) => CheckerReview::no_answer(format!(
            "fln-checker faulted during quotient initialization: {fault:?}"
        ))
        .with_memory(covered_bytes, candidate_bytes),
    }
}

fn review_inductive_with_independent_checker(
    environment: &Environment,
    retained_environment: Option<&CheckerConstantEnvironment>,
    block: &fln_kernel::InductiveBlock,
    limits: CheckerExecutionLimits,
    reading: ReadingCheck<'_>,
    projection_cache: Option<&CheckerProjectionCache>,
) -> CheckerReview {
    let member_count = block
        .types
        .len()
        .saturating_add(block.ctors.len())
        .saturating_add(block.recursors.len());
    let mut candidates = Vec::new();
    if candidates.try_reserve_exact(member_count).is_err() {
        return CheckerReview::no_answer(format!(
            "could not reserve {member_count} checker inductive-block members"
        ));
    }
    for declaration in &block.types {
        match checker_entry(&ConstantInfo::Induct(declaration.clone()), limits.decode) {
            Ok(candidate) => candidates.push(candidate),
            Err(detail) => {
                return CheckerReview::no_answer(format!(
                    "inductive type projection into fln-checker failed: {detail}"
                ));
            }
        }
    }
    for declaration in &block.ctors {
        match checker_entry(&ConstantInfo::Ctor(declaration.clone()), limits.decode) {
            Ok(candidate) => candidates.push(candidate),
            Err(detail) => {
                return CheckerReview::no_answer(format!(
                    "constructor projection into fln-checker failed: {detail}"
                ));
            }
        }
    }
    for declaration in &block.recursors {
        match checker_entry(&ConstantInfo::Rec(declaration.clone()), limits.decode) {
            Ok(candidate) => candidates.push(candidate),
            Err(detail) => {
                return CheckerReview::no_answer(format!(
                    "recursor projection into fln-checker failed: {detail}"
                ));
            }
        }
    }
    let candidate_bytes = checker_entries_bytes(&candidates);
    if let Some(review) = reading_review(&candidates, reading) {
        return review.with_memory(0, candidate_bytes);
    }

    let mut roots: Vec<&Expr> = block
        .types
        .iter()
        .map(|declaration| &declaration.base.type_)
        .chain(
            block
                .ctors
                .iter()
                .map(|declaration| &declaration.base.type_),
        )
        .collect();
    for recursor in &block.recursors {
        roots.push(&recursor.base.type_);
        roots.extend(recursor.rules.iter().map(|rule| &rule.rhs));
    }
    let (projected, covered_bytes) = match checker_environment_covering_cached(
        environment,
        retained_environment,
        &roots,
        limits,
        projection_cache,
    ) {
        Ok(covered) => covered,
        Err(detail) => {
            return CheckerReview::no_answer(format!(
                "base projection into fln-checker failed: {detail}"
            ))
            .with_memory(0, candidate_bytes);
        }
    };

    let (verdict, work_env, hydrated_bytes) = match retry_with_theorem_hydration_cached(
        environment,
        projected,
        limits,
        projection_cache,
        |checker_env| {
            fln_checker::admit::admit_inductive(
                checker_env,
                &candidates,
                limits.admission,
                limits.environment,
            )
        },
        |verdict| match verdict {
            CheckerInductiveVerdict::Inconclusive(stop) => stop.missing_theorem_body(),
            _ => None,
        },
    ) {
        Ok(result) => result,
        Err(detail) => {
            return CheckerReview::no_answer(format!(
                "on-demand theorem hydration into fln-checker failed: {detail}"
            ))
            .with_memory(covered_bytes, candidate_bytes);
        }
    };
    let covered_bytes = covered_bytes.saturating_add(hydrated_bytes);
    match verdict {
        CheckerInductiveVerdict::Admitted(admission) => {
            let agreement = CheckerAgreement {
                schema: admission.schema(),
                ground: admission.ground(),
            };
            let mut successor = work_env;
            for candidate in candidates {
                let member = candidate.name().clone();
                match successor.extend(candidate, limits.environment) {
                    CheckerEnvironmentOutcome::Complete {
                        environment: extended,
                        ..
                    } => successor = extended,
                    CheckerEnvironmentOutcome::Refused { refusal, .. } => {
                        return CheckerReview::no_answer(format!(
                            "fln-checker refused inductive member {member:?} retention: {refusal:?}"
                        ))
                        .with_memory(covered_bytes, candidate_bytes);
                    }
                    CheckerEnvironmentOutcome::Inconclusive(stop) => {
                        return CheckerReview::no_answer(format!(
                            "fln-checker could not retain inductive member {member:?}: {stop:?}"
                        ))
                        .with_memory(covered_bytes, candidate_bytes);
                    }
                    CheckerEnvironmentOutcome::InternalFault { fault, .. } => {
                        return CheckerReview::no_answer(format!(
                            "fln-checker faulted while retaining inductive member {member:?}: \
                             {fault:?}"
                        ))
                        .with_memory(covered_bytes, candidate_bytes);
                    }
                }
            }
            CheckerReview::from_seat(SeatVerdict::Agrees, Some(agreement), Some(successor))
                .with_memory(
                    covered_bytes.saturating_add(candidate_bytes),
                    candidate_bytes,
                )
        }
        CheckerInductiveVerdict::Rejected(rejection) => CheckerReview::from_seat(
            SeatVerdict::Disagrees {
                detail: format!("fln-checker rejected the inductive block: {rejection:?}"),
            },
            None,
            None,
        )
        .with_memory(covered_bytes, candidate_bytes),
        CheckerInductiveVerdict::Deferred(limit) => {
            let names = block
                .types
                .iter()
                .map(|inductive| inductive.base.name.to_display_string())
                .collect::<Vec<_>>()
                .join(", ");
            CheckerReview::no_answer(format!(
                "fln-checker does not yet decide this inductive shape of [{names}]: {limit:?}"
            ))
            .with_memory(covered_bytes, candidate_bytes)
        }
        CheckerInductiveVerdict::Inconclusive(stop) => CheckerReview::no_answer(format!(
            "fln-checker exhausted or was cancelled during inductive admission: {stop:?}"
        ))
        .with_memory(covered_bytes, candidate_bytes),
        CheckerInductiveVerdict::InternalFault(fault) => CheckerReview::no_answer(format!(
            "fln-checker faulted during inductive admission: {fault:?}"
        ))
        .with_memory(covered_bytes, candidate_bytes),
    }
}

fn review_with_independent_checker(
    environment: &Environment,
    retained_environment: Option<&CheckerConstantEnvironment>,
    declaration: &Declaration,
    limits: CheckerExecutionLimits,
    reading: ReadingCheck<'_>,
    projection_cache: Option<&CheckerProjectionCache>,
) -> CheckerReview {
    if let Declaration::Mutual(definitions) = declaration {
        return review_mutual_with_independent_checker(
            environment,
            retained_environment,
            definitions,
            limits,
            reading,
            projection_cache,
        );
    }
    if let Declaration::Quotient(declarations) = declaration {
        return review_quotient_with_independent_checker(
            environment,
            retained_environment,
            declarations,
            limits,
            reading,
            projection_cache,
        );
    }
    if let Declaration::Inductive(block) = declaration {
        return review_inductive_with_independent_checker(
            environment,
            retained_environment,
            block,
            limits,
            reading,
            projection_cache,
        );
    }

    let candidate = match declaration {
        Declaration::Axiom(axiom) => {
            checker_entry(&ConstantInfo::Axiom(axiom.clone()), limits.decode)
        }
        Declaration::Defn(definition) => {
            checker_entry(&ConstantInfo::Defn(definition.clone()), limits.decode)
        }
        Declaration::Thm(theorem) => {
            checker_entry(&ConstantInfo::Thm(theorem.clone()), limits.decode)
        }
        Declaration::Opaque(opaque) => {
            checker_entry(&ConstantInfo::Opaque(opaque.clone()), limits.decode)
        }
        _ => {
            return CheckerReview::no_answer(
                "the facade asked the independent checker to review an unsupported declaration"
                    .to_owned(),
            );
        }
    };
    let candidate = match candidate {
        Ok(candidate) => candidate,
        Err(detail) => {
            return CheckerReview::no_answer(format!(
                "candidate projection into fln-checker failed: {detail}"
            ));
        }
    };
    let candidate_bytes = checker_entries_bytes(std::slice::from_ref(&candidate));
    if let Some(review) = reading_review(std::slice::from_ref(&candidate), reading) {
        return review.with_memory(0, candidate_bytes);
    }
    let roots: Vec<&Expr> = match declaration {
        Declaration::Axiom(axiom) => vec![&axiom.base.type_],
        Declaration::Defn(definition) => vec![&definition.base.type_, &definition.value],
        Declaration::Thm(theorem) => vec![&theorem.base.type_, &theorem.value],
        Declaration::Opaque(opaque) => vec![&opaque.base.type_, &opaque.value],
        _ => Vec::new(),
    };
    let (projected, covered_bytes) = match checker_environment_covering_cached(
        environment,
        retained_environment,
        &roots,
        limits,
        projection_cache,
    ) {
        Ok(covered) => covered,
        Err(detail) => {
            return CheckerReview::no_answer(format!(
                "base projection into fln-checker failed: {detail}"
            ))
            .with_memory(0, candidate_bytes);
        }
    };
    let retained_candidate_bytes = match declaration {
        Declaration::Thm(_) | Declaration::Opaque(_) => {
            // Retained base entries drop theorem/opaque bodies; only header type stays.
            let mut seen = FastSet::default();
            (std::mem::size_of::<CheckerConstantEntry>() + 64) as u64
                + checker_wire_expr_bytes(candidate.declaration().type_(), &mut seen)
        }
        _ => candidate_bytes,
    };

    let (verdict, work_env, hydrated_bytes) = match retry_with_theorem_hydration_cached(
        environment,
        projected,
        limits,
        projection_cache,
        |checker_env| fln_checker::admit::admit(checker_env, &candidate, limits.admission),
        |verdict| match verdict {
            CheckerVerdict::Inconclusive(stop) => stop.missing_theorem_body(),
            _ => None,
        },
    ) {
        Ok(result) => result,
        Err(detail) => {
            return CheckerReview::no_answer(format!(
                "on-demand theorem hydration into fln-checker failed: {detail}"
            ))
            .with_memory(covered_bytes, candidate_bytes);
        }
    };
    let covered_bytes = covered_bytes.saturating_add(hydrated_bytes);
    match verdict {
        CheckerVerdict::Admitted(admission) => {
            let agreement = CheckerAgreement {
                schema: admission.schema(),
                ground: admission.ground(),
            };
            let retained_candidate = candidate.into_header_if_non_definition_body();
            let ext_res = work_env.extend(retained_candidate, limits.environment);
            match ext_res {
                CheckerEnvironmentOutcome::Complete {
                    environment: successor,
                    ..
                } => {
                    CheckerReview::from_seat(SeatVerdict::Agrees, Some(agreement), Some(successor))
                        .with_memory(
                            covered_bytes.saturating_add(retained_candidate_bytes),
                            candidate_bytes,
                        )
                }
                CheckerEnvironmentOutcome::Refused { refusal, .. } => CheckerReview::no_answer(
                    format!("fln-checker refused candidate retention: {refusal:?}"),
                )
                .with_memory(covered_bytes, candidate_bytes),
                CheckerEnvironmentOutcome::Inconclusive(stop) => CheckerReview::no_answer(format!(
                    "fln-checker could not retain the candidate: {stop:?}"
                ))
                .with_memory(covered_bytes, candidate_bytes),
                CheckerEnvironmentOutcome::InternalFault { fault, .. } => {
                    CheckerReview::no_answer(format!(
                        "fln-checker hit an internal fault while retaining the candidate: {fault:?}"
                    ))
                    .with_memory(covered_bytes, candidate_bytes)
                }
            }
        }
        CheckerVerdict::Rejected(rejection) => CheckerReview::from_seat(
            SeatVerdict::Disagrees {
                detail: format!("fln-checker rejected the declaration: {rejection:?}"),
            },
            None,
            None,
        )
        .with_memory(covered_bytes, candidate_bytes),
        CheckerVerdict::Deferred(requirement) => CheckerReview::no_answer(format!(
            "fln-checker deferred the declaration: {requirement:?}"
        ))
        .with_memory(covered_bytes, candidate_bytes),
        CheckerVerdict::Inconclusive(stop) => {
            let reason = format!("fln-checker exhausted or was cancelled: {stop:?}");
            let review = match checker_admission_stop_allocation_failure(&stop) {
                Some((resource, requested)) => {
                    CheckerReview::allocation_failure(resource, requested, reason)
                }
                None => CheckerReview::no_answer(reason),
            };
            review.with_memory(covered_bytes, candidate_bytes)
        }
        CheckerVerdict::InternalFault(fault) => {
            CheckerReview::no_answer(format!("fln-checker hit an internal fault: {fault:?}"))
                .with_memory(covered_bytes, candidate_bytes)
        }
    }
}

const MAX_ON_DEMAND_THEOREM_HYDRATIONS: usize = 4096;

fn wire_name_to_core(wire: &fln_checker::wire::WireName) -> Option<Name> {
    let mut name = Name::anonymous();
    for part in wire.parts() {
        match part {
            fln_checker::wire::NamePart::Text(text) => name = Name::str(name, text.as_str()),
            fln_checker::wire::NamePart::Numeric {
                value,
                overflowed: false,
            } => name = Name::num(name, *value),
            fln_checker::wire::NamePart::Numeric {
                overflowed: true, ..
            } => return None,
        }
    }
    Some(name)
}

#[cfg(test)]
fn hydrate_checker_theorem(
    source_environment: &Environment,
    work_env: &CheckerConstantEnvironment,
    missing: &fln_checker::wire::WireName,
    limits: CheckerExecutionLimits,
) -> Result<(CheckerConstantEnvironment, u64), String> {
    hydrate_checker_theorem_cached(source_environment, work_env, missing, limits, None)
}

fn hydrate_checker_theorem_cached(
    source_environment: &Environment,
    work_env: &CheckerConstantEnvironment,
    missing: &fln_checker::wire::WireName,
    limits: CheckerExecutionLimits,
    projection_cache: Option<&CheckerProjectionCache>,
) -> Result<(CheckerConstantEnvironment, u64), String> {
    let core_name = wire_name_to_core(missing)
        .ok_or_else(|| format!("theorem name {missing:?} cannot be converted to a core Name"))?;
    let info = source_environment
        .find(&core_name)
        .ok_or_else(|| format!("missing theorem {core_name:?} not found in base environment"))?;
    let ConstantInfo::Thm(thm) = info else {
        return Err(format!(
            "hydration requested for non-theorem constant {core_name:?}"
        ));
    };
    let (covered_env, dep_bytes) = checker_environment_covering_cached(
        source_environment,
        Some(work_env),
        &[&thm.value],
        limits,
        projection_cache,
    )?;
    source_environment.proof_of(thm);
    let full_entry = checker_entry(info, limits.decode)?;
    let entry_bytes = checker_entries_bytes(std::slice::from_ref(&full_entry));
    let outcome = if covered_env.find(missing).is_some() {
        covered_env.hydrate_theorem(full_entry, limits.environment)
    } else {
        covered_env.extend(full_entry, limits.environment)
    };
    match outcome {
        CheckerEnvironmentOutcome::Complete { environment, .. } => {
            Ok((environment, dep_bytes.saturating_add(entry_bytes)))
        }
        other => checker_projection_failure(other)
            .map(|environment| (environment, dep_bytes.saturating_add(entry_bytes))),
    }
}

#[cfg(test)]
fn retry_with_theorem_hydration<V>(
    source_environment: &Environment,
    work_env: CheckerConstantEnvironment,
    limits: CheckerExecutionLimits,
    run: impl FnMut(&CheckerConstantEnvironment) -> V,
    missing_theorem: impl Fn(&V) -> Option<&fln_checker::wire::WireName>,
) -> Result<(V, CheckerConstantEnvironment, u64), String> {
    retry_with_theorem_hydration_cached(
        source_environment,
        work_env,
        limits,
        None,
        run,
        missing_theorem,
    )
}

fn retry_with_theorem_hydration_cached<V>(
    source_environment: &Environment,
    mut work_env: CheckerConstantEnvironment,
    limits: CheckerExecutionLimits,
    projection_cache: Option<&CheckerProjectionCache>,
    mut run: impl FnMut(&CheckerConstantEnvironment) -> V,
    missing_theorem: impl Fn(&V) -> Option<&fln_checker::wire::WireName>,
) -> Result<(V, CheckerConstantEnvironment, u64), String> {
    let mut hydrated = BTreeSet::new();
    let mut extra_bytes = 0_u64;
    loop {
        let verdict = run(&work_env);
        let Some(missing) = missing_theorem(&verdict).cloned() else {
            return Ok((verdict, work_env, extra_bytes));
        };
        if hydrated.len() >= MAX_ON_DEMAND_THEOREM_HYDRATIONS || !hydrated.insert(missing.clone()) {
            return Ok((verdict, work_env, extra_bytes));
        }
        let (next_env, added_bytes) = hydrate_checker_theorem_cached(
            source_environment,
            &work_env,
            &missing,
            limits,
            projection_cache,
        )?;
        work_env = next_env;
        extra_bytes = extra_bytes.saturating_add(added_bytes);
    }
}
/// Independent checker bounds for one facade execution.
///
/// These defaults are finite and deliberately separate from K1's calibrated
/// stack budget. Callers may tighten or expand them explicitly without making a
/// checker non-answer count as agreement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CheckerExecutionLimits {
    pub decode: CheckerDecodeBudget,
    pub environment: CheckerEnvironmentBudget,
    pub admission: CheckerAdmissionBudget,
}

impl CheckerExecutionLimits {
    /// Scale the independent checker's WHNF, inference, defeq, and term step
    /// ceilings to match an explicit caller-supplied per-declaration step limit.
    /// At `steps == 500_000_000` this reproduces [`Self::default`] identically.
    pub fn with_max_steps(mut self, steps: u64) -> Self {
        let reductions = (steps / 5).max(100_000_000).min(steps);
        let term_steps = (steps / 5).max(100_000_000).min(steps);
        let term = fln_checker::term::TermBudget::new(term_steps, term_steps.saturating_mul(2))
            .with_max_arena_nodes(100_000_000);
        let whnf = fln_checker::whnf::WhnfBudget::new(steps, reductions, term);
        let inference =
            fln_checker::infer::InferenceBudget::new(steps, reductions, term, term).with_whnf(whnf);
        self.admission = CheckerAdmissionBudget::new(inference, whnf, inference.defeq);
        self
    }
}

impl Default for CheckerExecutionLimits {
    fn default() -> Self {
        let term = fln_checker::term::TermBudget::new(100_000_000, 200_000_000)
            .with_max_arena_nodes(100_000_000);
        // Align WHNF/inference step ceilings with K1's `Budget::DEFAULT_STEPS`
        // (500_000_000): `fln-checker` charges ~8 micro-steps per beta/iota/delta
        // reduction (spine peeling, cursor dispatch, binder steps), so heavy
        // kernel-reduced `decide +kernel` proofs (e.g. `ZMod 80` in GRH) that K1
        // and stock `leanchecker` accept in a few seconds (~15-25M reductions)
        // exceed 100M micro-steps while staying well below 100M reductions.
        let whnf = fln_checker::whnf::WhnfBudget::new(500_000_000, 100_000_000, term);
        let inference =
            fln_checker::infer::InferenceBudget::new(500_000_000, 100_000_000, term, term)
                .with_whnf(whnf);
        // Every unit the decoder produces reads at least one input byte right
        // after it is charged, so the byte bound already bounds the units. A
        // unit bound below it would refuse inputs the byte bound admits: at
        // 1_000_000 it stopped five whole-Init frontier modules on proofs well
        // under 16 MiB.
        // Large Mathlib/GRH proof DAGs (e.g. >2M shared App nodes) can exceed
        // 16 MiB in SCHEMA_EXPR_DAG while remaining well within host memory;
        // 64 MiB bounds internal projection transport without relaxing checker
        // step, environment, or memory limits.
        let decode_bytes = 64 * 1024 * 1024;
        Self {
            decode: CheckerDecodeBudget::new(decode_bytes, decode_bytes),
            environment: CheckerEnvironmentBudget::new(
                20_000_000,
                100_000,
                100_000,
                100_000,
                20_000_000,
                200_000_000,
            ),
            admission: CheckerAdmissionBudget::new(inference, whnf, inference.defeq),
        }
    }
}

/// Caller-supplied bounds for admission and immutable environment publication.
///
/// There is deliberately no `Default`: as with [`EngineExecutionLimits`], the
/// kernel budget must be calibrated to the native stack on which it runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EngineAdmissionLimits {
    pub kernel: Budget,
    pub checker: CheckerExecutionLimits,
    pub declaration: DeclarationBudget,
    pub collisions: CollisionBudget,
    /// Plan §8.3c council verification policy (default [`VerificationPolicy::Release`]).
    pub policy: VerificationPolicy,
    /// K1 step threshold above which `standard` and `compat-bench` treat a
    /// declaration as high-risk and unconditionally route it to `fln-checker`.
    pub high_risk_k1_steps: u64,
}

impl EngineAdmissionLimits {
    /// Use subsystem defaults around an explicitly calibrated kernel budget.
    pub fn new(kernel: Budget) -> Self {
        Self {
            kernel,
            checker: CheckerExecutionLimits::default(),
            declaration: DeclarationBudget::default(),
            collisions: CollisionBudget::default(),
            policy: VerificationPolicy::Release,
            high_risk_k1_steps: DEFAULT_HIGH_RISK_K1_STEPS,
        }
    }

    /// Calibrate admission limits to the specified thread stack size in bytes.
    pub fn for_stack_bytes(bytes: usize) -> Self {
        Self::new(Budget::for_stack_bytes(bytes))
    }

    /// Select the plan §8.3c council verification policy.
    pub fn with_policy(mut self, policy: VerificationPolicy) -> Self {
        self.policy = policy;
        self
    }

    /// Override the K1 step threshold for the high-risk checker floor.
    pub fn with_high_risk_k1_steps(mut self, steps: u64) -> Self {
        self.high_risk_k1_steps = steps;
        self
    }

    /// Override the per-declaration execution step budget for both K1 and
    /// `fln-checker` consistently.
    pub fn with_max_steps(mut self, steps: u64) -> Self {
        self.kernel.steps = steps;
        self.checker = self.checker.with_max_steps(steps);
        self
    }
}

/// The independent checker's exact completed admission observation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CheckerAgreement {
    pub schema: &'static str,
    pub ground: CheckerAdmissionGround,
}

/// The authoritative outputs of one completed admission-only transition.
#[derive(Debug)]
pub struct DeclarationAdmission<E = Admitted> {
    /// The immutable snapshot containing the newly published declaration.
    pub engine: E,
    /// The exact declaration admitted by K1 and independently reviewed.
    pub declaration: Declaration,
    /// The exact base-environment identity under the caller's options.
    pub base_logical_root: DeferredRoot,
    /// The exact successor-environment identity under the same options.
    pub result_logical_root: DeferredRoot,
    /// The independent checker observation that allowed the council to agree.
    pub checker: CheckerAgreement,
}

impl<E> DeclarationAdmission<E> {
    /// The same admission around another representation of its successor engine.
    pub fn map_engine<F>(self, map: impl FnOnce(E) -> F) -> DeclarationAdmission<F> {
        DeclarationAdmission {
            engine: map(self.engine),
            declaration: self.declaration,
            base_logical_root: self.base_logical_root,
            result_logical_root: self.result_logical_root,
            checker: self.checker,
        }
    }
}

/// One admission without its root transition: what
/// `Engine::admit_declaration_unrooted` returns, and all the `.olean` check reads.
pub struct UnrootedAdmission<E = Admitted> {
    pub engine: E,
    pub declaration: Declaration,
    pub checker: Option<CheckerAgreement>,
    pub policy_decision: CheckerSelectionDecision,
    pub k1_step_floor: bool,
}

impl<E> UnrootedAdmission<E> {
    /// The same admission around another representation of its successor engine.
    pub fn map_engine<F>(self, map: impl FnOnce(E) -> F) -> UnrootedAdmission<F> {
        UnrootedAdmission {
            engine: map(self.engine),
            declaration: self.declaration,
            checker: self.checker,
            policy_decision: self.policy_decision,
            k1_step_floor: self.k1_step_floor,
        }
    }
}

/// A completed refusal before an admission-only successor is exposed.
/// Non-answers live in [`Outcome`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EngineAdmissionError {
    EmptyBatch,
    AllocationFailure {
        resource: &'static str,
        requested: usize,
    },
    BatchDeclaration {
        index: usize,
        error: Box<EngineAdmissionError>,
    },
    UnsupportedDeclaration {
        kind: &'static str,
    },
    KernelRejected {
        class: RejectClass,
        message: String,
    },
    /// A council seat disagreed with the kernel's acceptance.
    CouncilHalted {
        summary: String,
    },
    /// Every objecting seat was silent or ran out: nothing was learned about the
    /// declaration (FL-INV-07), and it was not published.
    CouncilNoAnswer {
        summary: String,
    },
    CheckerBridge {
        detail: String,
    },
    DuplicateName {
        name: Name,
    },
    UnexpectedPublication {
        detail: &'static str,
    },
}

impl fmt::Display for EngineAdmissionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyBatch => write!(formatter, "declaration batch must not be empty"),
            Self::AllocationFailure {
                resource,
                requested,
            } => write!(
                formatter,
                "could not reserve {requested} entries for {resource}"
            ),
            Self::BatchDeclaration { index, error } => {
                write!(formatter, "declaration batch item {index} failed: {error}")
            }
            Self::UnsupportedDeclaration { kind } => write!(
                formatter,
                "cannot admit {kind}: the independent checker has no completed representation"
            ),
            Self::KernelRejected { class, message } => {
                write!(
                    formatter,
                    "kernel rejected declaration ({class:?}): {message}"
                )
            }
            Self::CouncilHalted { summary } => write!(formatter, "council halted: {summary}"),
            Self::CouncilNoAnswer { summary } => {
                write!(formatter, "council had no answer: {summary}")
            }
            Self::CheckerBridge { detail } => {
                write!(formatter, "independent checker bridge failed: {detail}")
            }
            Self::DuplicateName { name } => write!(
                formatter,
                "environment already contains {}",
                name.to_display_string()
            ),
            Self::UnexpectedPublication { detail } => {
                write!(formatter, "unexpected publication result: {detail}")
            }
        }
    }
}

impl std::error::Error for EngineAdmissionError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::BatchDeclaration { error, .. } => Some(error.as_ref()),
            _ => None,
        }
    }
}

#[cfg(test)]
mod module_header_tests;

#[cfg(test)]
mod tests {
    use super::{
        Environment, Expr, Name, OleanCheckError, OleanDeclarationError, OleanDecodeError,
    };
    use fln_core::expr::BinderInfo;
    use fln_core::level::Level;
    use fln_env::constants::{ConstantInfo, ConstantVal, TheoremVal};

    #[test]
    fn the_default_checker_decode_budget_binds_on_bytes_not_units() {
        let default = super::CheckerExecutionLimits::default().decode;
        assert!(
            default.max_produced_units >= default.max_input_bytes,
            "each produced unit reads at least one byte, so a unit bound below \
             the byte bound refuses inputs the byte bound admits"
        );
        // A left-nested application spine with another leaf per argument: no two
        // subterms are equal, so the shared transport carries all 1,200,001 of
        // them as records (an application is 9 bytes, a bound variable 5), past
        // the old 1_000_000-unit bound and under the byte bound.
        let mut spine = Expr::bvar(0).expect("small index");
        for index in 1..=600_000u32 {
            spine = Expr::app(spine, Expr::bvar(index).expect("small index"));
        }
        let bytes = super::encode_checker_expr_dag(&spine, usize::MAX)
            .expect("unbounded")
            .len() as u64;
        assert!(
            bytes > 1_200_001 && bytes < default.max_input_bytes,
            "{bytes}"
        );
        super::decode_checker_expr(&spine, default)
            .expect("an expression within the byte bound decodes under the default budget");
        // The control: the old unit bound refuses this same input on units.
        let refusal = super::decode_checker_expr(
            &spine,
            super::CheckerDecodeBudget::new(default.max_input_bytes, 1_000_000),
        )
        .expect_err("the old unit bound stops before the spine is decoded");
        assert!(refusal.contains("ProducedUnits"), "{refusal}");
    }

    #[test]
    fn terms_cross_to_the_checker_as_their_dag() {
        use fln_hash::canon::Canonical;
        // A balanced application tree of depth 40 over `Sort 0`, shared in
        // memory: 2^41 - 1 tree nodes over 41 distinct ones. Its tree encoding
        // could never be built; its shared encoding is 41 records.
        let mut tree = Expr::sort(Level::zero());
        for _ in 0..40 {
            tree = Expr::app(tree.clone(), tree);
        }
        assert!(tree.to_canonical_bytes_within(1 << 20).is_none());
        let decoded =
            super::decode_checker_expr(&tree, super::CheckerExecutionLimits::default().decode)
                .expect("the shared encoding fits");
        assert_eq!(decoded.nodes().len(), 41);
    }

    /// The checker goes by the layout when it compares terms, and constants with the same content
    /// share one projection. A theorem that was elaborated twice would not be itself otherwise.
    #[test]
    fn equal_terms_cross_the_same_whatever_they_share_in_memory() {
        let leaf = |name: &str| {
            let levels = vec![Level::succ(Level::zero()).unwrap()];
            Expr::const_(Name::from_components([name]), levels)
        };
        let pair = |left: Expr, right: Expr| Expr::app(Expr::app(leaf("P"), left), right);
        let binder = |name: &str, body: Expr| {
            let name = Name::from_components([name]);
            Expr::forall_e(name, leaf("T"), body, BinderInfo::Default)
        };
        let all_shared = {
            let part = pair(leaf("a"), leaf("b"));
            binder("x", pair(part.clone(), pair(part.clone(), part)))
        };
        let none_shared = {
            let part = || pair(leaf("a"), leaf("b"));
            binder("x", pair(part(), pair(part(), part())))
        };
        assert_eq!(all_shared, none_shared);
        let limits = super::CheckerExecutionLimits::default();
        let crossed = |term: &Expr| super::decode_checker_expr(term, limits.decode).unwrap();
        assert_eq!(crossed(&all_shared), crossed(&none_shared));
        // T, P, a, b, `P a`, `p := P a b`, `P p`, `P p p`, `P p (P p p)`, and the binder.
        assert_eq!(crossed(&none_shared).nodes().len(), 10);
        // Equal is what the kernel stores, so another name of a bound variable is another term.
        let renamed = binder("y", pair(leaf("a"), leaf("b")));
        let named = binder("x", pair(leaf("a"), leaf("b")));
        assert_ne!(crossed(&renamed), crossed(&named));

        // A projection made from one of them is the header of the other.
        let theorem = |type_: Expr| {
            ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: Name::from_components(["t"]),
                    level_params: Vec::new(),
                    type_,
                },
                value: leaf("proof"),
                all: vec![Name::from_components(["t"])],
            })
        };
        let world = |type_: Expr| Environment::new().add_decl(theorem(type_)).unwrap();
        let (first, again) = (world(all_shared), world(none_shared));
        let name = Name::from_components(["t"]);
        assert_eq!(first.decl_digest(&name), again.decl_digest(&name));
        let cache = super::CheckerProjectionCache::new();
        cache
            .get_or_project(&first.entry(&name).unwrap(), limits)
            .unwrap();
        let user = Expr::const_(name.clone(), Vec::new());
        let (covered, _) = super::checker_environment_covering_cached(
            &again,
            None,
            &[&user],
            limits,
            Some(&cache),
        )
        .unwrap();
        let missing = super::decode_checker_name(&name, limits.decode).unwrap();
        let (hydrated, _) =
            super::hydrate_checker_theorem_cached(&again, &covered, &missing, limits, Some(&cache))
                .unwrap();
        assert!(hydrated.find(&missing).unwrap().body_value().is_some());
    }

    /// A construct this implementation cannot judge yet is a typed `Unsupported`
    /// non-answer naming the construct, never `failed` (FL-INV-07): the decoder's
    /// `Name.num` that needs an `mpz`, and the planner's four `*Unsupported` refusals.
    /// None occurs in the stdlib receipt or S20's 5,712 rows, so each is planted. A
    /// genuinely malformed declaration payload stays `failed`.
    #[test]
    fn frontier_rows_type_unsupported_constructs_as_inconclusive_naming_them() {
        use fln_core::outcome::{Inconclusive, InconclusiveCause};

        let module = Name::from_components(["Planted"]);
        let name = |text: &str| Name::from_components(text.split('.'));
        let mpz = || OleanDeclarationError::Unsupported {
            offset: 4096,
            what: "Name.num mpz",
        };
        let cases = [
            (
                OleanCheckError::Decode(OleanDecodeError::Declaration(mpz())),
                "Name.num mpz",
            ),
            (
                OleanCheckError::ModuleDecode {
                    module: module.clone(),
                    error: OleanDecodeError::CompanionDeclaration {
                        part: super::OleanCompanionPart::Private,
                        error: mpz(),
                    },
                },
                "Name.num mpz",
            ),
            (
                OleanCheckError::UnsupportedDeclaration {
                    name: name("Planted.Quot"),
                    kind: "quotient",
                },
                "Planted.Quot",
            ),
            (
                OleanCheckError::MutualEnvelopeUnsupported {
                    name: name("Planted.left"),
                    members: vec![name("Planted.left"), name("Planted.right")],
                },
                "mutual declaration envelope for `Planted.left`",
            ),
            (
                OleanCheckError::InductiveEnvelopeUnsupported {
                    name: name("Planted.T"),
                    members: vec![name("Planted.T.mk")],
                },
                "inductive declaration envelope for `Planted.T`",
            ),
            (
                OleanCheckError::QuotientEnvelopeUnsupported {
                    names: vec![name("Quot"), name("Quot.mk")],
                },
                "quotient initialization envelope",
            ),
        ];
        for (error, construct) in cases {
            let verdict = super::frontier_error_verdict(error);
            match &verdict {
                super::OleanModuleVerdict::Inconclusive(Inconclusive {
                    cause: InconclusiveCause::Unsupported { construct: named },
                    ..
                }) => assert!(
                    named.text().contains(construct),
                    "the row names the construct `{construct}`: {named:?}"
                ),
                other => panic!("an unsupported construct is a typed non-answer, got {other:?}"),
            }
        }
        let malformed = super::frontier_error_verdict(OleanCheckError::Decode(
            OleanDecodeError::Declaration(OleanDeclarationError::Shape {
                offset: 64,
                what: "planted shape",
            }),
        ));
        assert!(
            matches!(malformed, super::OleanModuleVerdict::Failed(_)),
            "malformed input stays failed, got {malformed:?}"
        );
    }

    fn empty_admitted() -> super::Admitted {
        super::Admitted {
            environment: fln_env::environment::Environment::new(),
            checker_environment: None,
            imported_modules: std::sync::Arc::default(),
            imported_environment: None,
            imported_module_dependencies: std::sync::Arc::default(),
            executable_opaques: std::sync::Arc::default(),
            runtime_initializers: std::sync::Arc::default(),
            options: fln_core::options::KVMap::new(),
        }
    }

    #[test]
    fn replay_requires_checker_agreement_and_preserves_source_opaque_execution() {
        use fln_core::options::KVMap;
        use fln_core::outcome::Outcome;
        use fln_env::constants::{AxiomVal, ConstantVal, OpaqueVal};
        use fln_kernel::Declaration;

        let initial = empty_admitted();
        let limits = super::EngineAdmissionLimits::for_stack_bytes(2 * 1024 * 1024);
        let options = KVMap::new();
        let name = |s| Name::from_components([s]);
        let base = |s, type_| ConstantVal {
            name: name(s),
            level_params: Vec::new(),
            type_,
        };
        let axiom = |s, ty| {
            Declaration::Axiom(AxiomVal {
                base: base(s, ty),
                is_unsafe: false,
            })
        };
        let ty = Expr::const_(name("P"), Vec::new());
        let proposition = axiom("P", Expr::sort(Level::zero()));
        let hidden = Declaration::Opaque(OpaqueVal {
            base: base("hidden", ty.clone()),
            value: Expr::const_(name("witness"), Vec::new()),
            is_unsafe: false,
            all: vec![name("hidden")],
        });
        assert!(matches!(
            initial.replay_declaration(proposition.clone(), &options, limits.with_max_steps(0)),
            Ok(Outcome::Inconclusive(_))
        ));
        let mut rooted = empty_admitted();
        let mut replayed = empty_admitted();
        for declaration in [proposition.clone(), axiom("witness", ty), hidden] {
            let before = replayed.logical_root(&options);
            let receipt = rooted
                .admit_declaration(declaration.clone(), &options, limits)
                .unwrap()
                .into_complete()
                .unwrap();
            replayed = replayed
                .replay_declaration(declaration, &options, limits)
                .unwrap()
                .into_complete()
                .unwrap();
            assert_eq!(receipt.base_logical_root, before);
            assert_eq!(receipt.result_logical_root, replayed.logical_root(&options));
            rooted = receipt.engine;
            assert_eq!(rooted.executable_opaques, replayed.executable_opaques);
        }
        assert!(replayed.executable_opaques.contains(&name("hidden")));
        assert!(
            replayed
                .replay_declaration(proposition, &options, limits)
                .is_err()
        );
        assert!(!initial.environment.contains(&name("P")));

        // Find a real policy skip. The artifact path may return a successor
        // without a checker seat, but neither source API may publish it.
        let sampled = limits.with_policy(super::VerificationPolicy::CompatBench);
        for i in 0..32 {
            let mut candidate = axiom("sample", Expr::sort(Level::zero()));
            if let Declaration::Axiom(value) = &mut candidate {
                value.base.name = Name::num(name("sample"), i);
            }
            let raw = initial
                .admit_declaration_unrooted(
                    candidate.clone(),
                    &options,
                    sampled,
                    super::ReadingCheck::Unread,
                )
                .unwrap()
                .into_complete()
                .unwrap();
            if raw.checker.is_none() {
                assert!(matches!(
                    initial.admit_declaration(candidate.clone(), &options, sampled),
                    Err(super::EngineAdmissionError::CheckerBridge { .. })
                ));
                assert!(matches!(
                    initial.replay_declaration(candidate, &options, sampled),
                    Err(super::EngineAdmissionError::CheckerBridge { .. })
                ));
                return;
            }
        }
        panic!("expected a declaration outside the checker sample");
    }

    #[test]
    fn rebuilt_projection_retains_theorem_reduction_and_its_dependencies() {
        use fln_checker::whnf::{WhnfBudget, WhnfContext, WhnfOutcome, whnf};
        use fln_core::options::KVMap;
        use fln_core::outcome::Outcome;
        use fln_env::constants::{AxiomVal, ConstantVal, OpaqueVal, TheoremVal};
        use fln_kernel::Declaration;

        let options = KVMap::new();
        let limits = super::EngineAdmissionLimits::for_stack_bytes(8 * 1024 * 1024);
        let constant = |name| Expr::const_(Name::from_components([name]), Vec::new());
        let base = |name, type_| ConstantVal {
            name: Name::from_components([name]),
            level_params: Vec::new(),
            type_,
        };
        let proof = constant("recordProof");
        let witness = constant("witness");
        let hidden = constant("hiddenValue");
        let declarations = [
            Declaration::Axiom(AxiomVal {
                base: base("P", Expr::sort(Level::zero())),
                is_unsafe: false,
            }),
            Declaration::Axiom(AxiomVal {
                base: base("witness", constant("P")),
                is_unsafe: false,
            }),
            Declaration::Thm(TheoremVal {
                base: base("recordProof", constant("P")),
                value: witness.clone(),
                all: vec![Name::from_components(["recordProof"])],
            }),
            Declaration::Opaque(OpaqueVal {
                base: base("hiddenValue", constant("P")),
                value: witness.clone(),
                is_unsafe: false,
                all: vec![Name::from_components(["hiddenValue"])],
            }),
        ];
        let mut admitted = empty_admitted();
        for declaration in declarations {
            let result = admitted
                .admit_declaration_unrooted(
                    declaration,
                    &options,
                    limits,
                    super::ReadingCheck::Unread,
                )
                .expect("both checker seats admit the fixture");
            let Outcome::Complete(result) = result else {
                panic!("fixture declaration did not settle");
            };
            admitted = result.engine;
        }
        let decode = |expr: &Expr| super::decode_checker_expr(expr, limits.checker.decode).unwrap();
        let check = |term: &Expr, environment| {
            let context = WhnfContext::new(Vec::new(), Vec::new(), environment);
            let WhnfOutcome::Complete(result) =
                whnf(&decode(term), &context, WhnfBudget::unlimited())
            else {
                panic!("fixture reduction did not settle");
            };
            result.term
        };
        let proof_name = super::decode_checker_name(
            &Name::from_components(["recordProof"]),
            limits.checker.decode,
        )
        .unwrap();
        let witness_name =
            super::decode_checker_name(&Name::from_components(["witness"]), limits.checker.decode)
                .unwrap();
        let retained = admitted.checker_environment.as_ref().unwrap();
        assert!(
            retained
                .find(&proof_name)
                .expect("recordProof retained")
                .has_elided_theorem_body()
        );
        let retained_ctx = WhnfContext::new(Vec::new(), Vec::new(), retained.clone());
        match whnf(&decode(&proof), &retained_ctx, WhnfBudget::unlimited()) {
            WhnfOutcome::Inconclusive(stop) => {
                assert_eq!(stop.missing_theorem_body(), Some(&proof_name));
            }
            other => {
                panic!("expected MissingTheoremBody on elided retained theorem, got {other:?}")
            }
        }
        let (hydrated_retained, _) = super::hydrate_checker_theorem(
            &admitted.environment,
            retained,
            &proof_name,
            limits.checker,
        )
        .expect("hydrate retained theorem on demand");
        assert_eq!(check(&proof, hydrated_retained), decode(&witness));

        let (cold, _) = super::checker_environment_covering(
            &admitted.environment,
            None,
            &[&proof],
            limits.checker,
        )
        .expect("rebuild the theorem's header projection");
        assert!(
            cold.find(&witness_name).is_none(),
            "unused proof witness is deferred until hydration"
        );
        let cold_ctx = WhnfContext::new(Vec::new(), Vec::new(), cold.clone());
        match whnf(&decode(&proof), &cold_ctx, WhnfBudget::unlimited()) {
            WhnfOutcome::Inconclusive(stop) => {
                assert_eq!(stop.missing_theorem_body(), Some(&proof_name));
            }
            other => panic!("expected MissingTheoremBody on elided cold theorem, got {other:?}"),
        }
        let (hydrated_cold, _) = super::hydrate_checker_theorem(
            &admitted.environment,
            &cold,
            &proof_name,
            limits.checker,
        )
        .expect("hydrate cold theorem and its dependencies on demand");
        assert!(
            hydrated_cold.find(&witness_name).is_some(),
            "the hydrated proof's dependency must be present"
        );
        assert_eq!(check(&proof, hydrated_cold), decode(&witness));

        let (opaque_only, _) = super::checker_environment_covering(
            &admitted.environment,
            None,
            &[&hidden],
            limits.checker,
        )
        .expect("rebuild the opaque header");
        assert!(opaque_only.find(&witness_name).is_none());
        assert_eq!(check(&hidden, opaque_only), decode(&hidden));
    }

    #[test]
    fn frontier_engines_shed_idle_checker_environments_preserves_env_and_kept_base() {
        let mut engines = super::FrontierEngines::new(vec![None, Some(0), Some(1), Some(0)]);
        assert_eq!(engines.base_of(1), Some(0));
        assert_eq!(engines.base_users(1), Some(2));
        assert_eq!(engines.base_users(2), Some(1));

        let mut base0 = empty_admitted();
        base0.checker_environment = Some(super::CheckerConstantEnvironment::empty());
        let mut base1 = empty_admitted();
        base1.checker_environment = Some(super::CheckerConstantEnvironment::empty());
        engines.keep(0, Some(base0));
        engines.keep(1, Some(base1));

        // Shedding with keep_base=Some(1) clears base 0's checker projection while
        // preserving base 1's projection and both K1 environments.
        let shed = engines.shed_idle_checker_environments(Some(1));
        assert_eq!(shed, 1);
        assert!(
            engines.engines[0]
                .as_ref()
                .expect("base 0 kept")
                .checker_environment
                .is_none()
        );
        assert!(
            engines.engines[1]
                .as_ref()
                .expect("base 1 kept")
                .checker_environment
                .is_some()
        );
        // Shedding with None clears the remaining idle projection too; a second
        // sweep is a no-op.
        assert_eq!(engines.shed_idle_checker_environments(None), 1);
        assert_eq!(engines.shed_idle_checker_environments(None), 0);
        assert!(
            engines.engines[1]
                .as_ref()
                .expect("base 1 still kept")
                .checker_environment
                .is_none()
        );
    }

    #[test]
    fn streaming_frontier_rows_match_upfront_frontier_and_evict_accepted_payloads() {
        use fln_core::expr::Expr;
        use fln_core::level::Level;
        use fln_core::options::KVMap;
        use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal, TheoremVal};
        use fln_kernel::verdict::Budget;
        use fln_olean::region::ModuleImport;
        use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget, encode_module};
        use std::num::NonZeroUsize;

        let n = |text: &str| Name::from_components(text.split('.'));
        let header = OleanWriteHeader {
            version: 2,
            flags: 1,
            lean_version: fln_olean::pin::PINNED_EPOCH.lean_version,
            githash: fln_olean::format::PIN_COMMIT,
            base_addr: 0x20_000,
        };
        let make_mod = |name: &str, constants: Vec<ConstantInfo>, imports: &[&str]| {
            let imports: Vec<ModuleImport> = imports
                .iter()
                .map(|imp| ModuleImport {
                    module: n(imp),
                    import_all: false,
                    is_exported: true,
                    is_meta: false,
                })
                .collect();
            let input = ModuleWriteInput {
                is_module: false,
                imports: &imports,
                constants: &constants,
                extra_const_names: &[],
            };
            (
                n(name),
                encode_module(input, header, WriteBudget::default())
                    .expect("encode olean")
                    .bytes,
            )
        };
        let prop = Expr::sort(Level::zero());
        let p_const = Expr::const_(n("Stream.P"), Vec::new());
        let p_proof = Expr::const_(n("Stream.hp"), Vec::new());

        // Diamond A -> {B, C} -> D so D exercises both base engine reuse (B) and
        // delta closure merge (C), plus leaf eviction on A, B, C, D.
        let set = [
            make_mod(
                "Stream.A",
                vec![
                    ConstantInfo::Axiom(AxiomVal {
                        base: ConstantVal {
                            name: n("Stream.P"),
                            level_params: Vec::new(),
                            type_: prop,
                        },
                        is_unsafe: false,
                    }),
                    ConstantInfo::Axiom(AxiomVal {
                        base: ConstantVal {
                            name: n("Stream.hp"),
                            level_params: Vec::new(),
                            type_: p_const.clone(),
                        },
                        is_unsafe: false,
                    }),
                ],
                &[],
            ),
            make_mod(
                "Stream.B",
                vec![ConstantInfo::Thm(TheoremVal {
                    base: ConstantVal {
                        name: n("Stream.tb"),
                        level_params: Vec::new(),
                        type_: p_const.clone(),
                    },
                    value: p_proof.clone(),
                    all: vec![n("Stream.tb")],
                })],
                &["Stream.A"],
            ),
            make_mod(
                "Stream.C",
                vec![ConstantInfo::Thm(TheoremVal {
                    base: ConstantVal {
                        name: n("Stream.tc"),
                        level_params: Vec::new(),
                        type_: p_const.clone(),
                    },
                    value: p_proof,
                    all: vec![n("Stream.tc")],
                })],
                &["Stream.A"],
            ),
            make_mod(
                "Stream.D",
                vec![ConstantInfo::Thm(TheoremVal {
                    base: ConstantVal {
                        name: n("Stream.td"),
                        level_params: Vec::new(),
                        type_: p_const,
                    },
                    value: Expr::const_(n("Stream.tc"), Vec::new()),
                    all: vec![n("Stream.td")],
                })],
                &["Stream.B", "Stream.C"],
            ),
        ];
        let inputs: Vec<super::OleanModuleInput<'_>> = set
            .iter()
            .map(|(name, bytes)| super::OleanModuleInput {
                name,
                artifact: bytes,
                server_artifact: None,
                private_artifact: None,
            })
            .collect();
        let total_bytes: usize = set.iter().map(|(_, b)| b.len()).sum();
        let budget = Budget::for_stack_bytes(2 * 1024 * 1024);
        let limits = super::OleanCheckLimits::new(total_bytes, budget);
        let admitted = empty_admitted();
        let options = KVMap::new();

        let upfront = admitted
            .check_olean_frontier_scheduled(
                &inputs,
                &options,
                limits,
                super::OleanFrontierJobs::SERIAL,
                &mut |_| {},
            )
            .expect("upfront frontier");

        for threads in [1_usize, 3] {
            let jobs = super::OleanFrontierJobs {
                threads: NonZeroUsize::new(threads).unwrap(),
                worker_stack_bytes: 8 * 1024 * 1024,
            };
            let hooks = super::FrontierRunHooks {
                check: &|job| admitted.frontier_check_module(job, &options, limits),
                decode: &|index| {
                    super::decode_olean_module_input_with(
                        &inputs[index],
                        limits,
                        super::CheckerReading::Read,
                    )
                },
                memory: &super::HostProcessMemorySource,
            };
            let phase1 = admitted
                .check_olean_frontier_phase1_core_with_options(
                    &inputs,
                    limits,
                    jobs,
                    &mut |_| {},
                    hooks,
                    super::FrontierExecutionOptions::STREAMING_ROWS,
                )
                .expect("streaming phase1");
            // Every accepted payload must be evicted once all consumers settle.
            assert!(
                phase1.accepted.iter().all(Option::is_none),
                "streaming rows must evict all accepted payloads after completion (threads={threads})"
            );
            assert!(
                phase1
                    .frontier
                    .engine
                    .as_ref()
                    .expect("no union error")
                    .is_none(),
                "streaming rows must not build a union engine"
            );
            assert_eq!(phase1.frontier.rows.len(), upfront.rows.len());
            assert_eq!(phase1.frontier.policy_summary, upfront.policy_summary);
            for (stream_row, up_row) in phase1.frontier.rows.iter().zip(&upfront.rows) {
                assert_eq!(stream_row.name, up_row.name);
                match (&stream_row.verdict, &up_row.verdict) {
                    (
                        super::OleanModuleVerdict::Accepted { declarations: a },
                        super::OleanModuleVerdict::Accepted { declarations: b },
                    ) => assert_eq!(a, b),
                    other => panic!(
                        "unexpected verdict pair for {}: {other:?}",
                        stream_row.name.to_display_string()
                    ),
                }
            }
        }
    }

    #[test]
    fn reassemble_with_shed_checker_entries_preserves_root_and_downstream_admission() {
        use fln_core::expr::Expr;
        use fln_core::level::Level;
        use fln_core::options::KVMap;
        use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal, TheoremVal};
        use fln_kernel::verdict::Budget;
        use fln_olean::region::ModuleImport;
        use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget, encode_module};
        use std::num::NonZeroUsize;

        let n = |text: &str| Name::from_components(text.split('.'));
        let header = OleanWriteHeader {
            version: 2,
            flags: 1,
            lean_version: fln_olean::format::PIN_TAG.trim_start_matches('v'),
            githash: fln_olean::format::PIN_COMMIT,
            base_addr: 0x20_000,
        };
        let prop = Expr::sort(Level::zero());
        let p_const = Expr::const_(n("Shed.P"), Vec::new());
        let p_proof = Expr::const_(n("Shed.hp"), Vec::new());
        let mod_a = encode_module(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[
                    ConstantInfo::Axiom(AxiomVal {
                        base: ConstantVal {
                            name: n("Shed.P"),
                            level_params: Vec::new(),
                            type_: prop,
                        },
                        is_unsafe: false,
                    }),
                    ConstantInfo::Axiom(AxiomVal {
                        base: ConstantVal {
                            name: n("Shed.hp"),
                            level_params: Vec::new(),
                            type_: p_const.clone(),
                        },
                        is_unsafe: false,
                    }),
                ],
                extra_const_names: &[],
            },
            header,
            WriteBudget::default(),
        )
        .expect("encode Shed.A")
        .bytes;
        let mod_b = encode_module(
            ModuleWriteInput {
                is_module: false,
                imports: &[ModuleImport {
                    module: n("Shed.A"),
                    import_all: false,
                    is_exported: true,
                    is_meta: false,
                }],
                constants: &[ConstantInfo::Thm(TheoremVal {
                    base: ConstantVal {
                        name: n("Shed.tb"),
                        level_params: Vec::new(),
                        type_: p_const.clone(),
                    },
                    value: p_proof,
                    all: vec![n("Shed.tb")],
                })],
                extra_const_names: &[],
            },
            header,
            WriteBudget::default(),
        )
        .expect("encode Shed.B")
        .bytes;
        let name_a = n("Shed.A");
        let name_b = n("Shed.B");
        let inputs = [
            super::OleanModuleInput {
                name: &name_a,
                artifact: &mod_a,
                server_artifact: None,
                private_artifact: None,
            },
            super::OleanModuleInput {
                name: &name_b,
                artifact: &mod_b,
                server_artifact: None,
                private_artifact: None,
            },
        ];
        let total_bytes = mod_a.len() + mod_b.len();
        let budget = Budget::for_stack_bytes(2 * 1024 * 1024);
        let limits = super::OleanCheckLimits::new(total_bytes, budget);
        let options = KVMap::new();
        let jobs = super::OleanFrontierJobs {
            threads: NonZeroUsize::new(2).unwrap(),
            worker_stack_bytes: 8 * 1024 * 1024,
        };
        let admitted = empty_admitted();
        let ordered = admitted
            .decode_olean_module_set(&inputs, limits, super::CheckerReading::Read, jobs)
            .expect("decode set");
        let names: Vec<Name> = ordered.iter().map(|(name, _)| name.clone()).collect();
        let scheduled = admitted
            .schedule_olean_module_set(ordered, &options, limits, jobs, None, &mut None)
            .expect("schedule")
            .into_complete()
            .expect("complete");
        let full = admitted
            .reassemble_olean_module_set(names.clone(), scheduled, true, &options, limits)
            .expect("full reassembly");

        let ordered_shed = admitted
            .decode_olean_module_set(&inputs, limits, super::CheckerReading::Read, jobs)
            .expect("decode set");
        let mut scheduled_shed = admitted
            .schedule_olean_module_set(ordered_shed, &options, limits, jobs, None, &mut None)
            .expect("schedule")
            .into_complete()
            .expect("complete");
        for item in &mut scheduled_shed {
            item.checker_entries = None;
        }
        let shed = admitted
            .reassemble_olean_module_set(names, scheduled_shed, true, &options, limits)
            .expect("shed reassembly");

        assert_eq!(shed.base_logical_root, full.base_logical_root);
        assert_eq!(shed.result_logical_root, full.result_logical_root);
        assert!(shed.engine.environment == full.engine.environment);
        assert!(shed.engine.checker_environment.is_none());

        let followup = super::Declaration::Thm(TheoremVal {
            base: ConstantVal {
                name: n("Shed.tc"),
                level_params: Vec::new(),
                type_: p_const,
            },
            value: Expr::const_(n("Shed.tb"), Vec::new()),
            all: vec![n("Shed.tc")],
        });
        let after = shed
            .engine
            .admit_declaration(followup, &options, limits.admission)
            .expect("admit after shed")
            .into_complete()
            .expect("complete downstream admission");
        assert!(after.engine.environment.contains(&n("Shed.tc")));
    }

    #[test]
    fn scheduled_on_demand_decode_matches_serial_and_handles_refusals() {
        use fln_core::expr::Expr;
        use fln_core::level::Level;
        use fln_core::options::KVMap;
        use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal, TheoremVal};
        use fln_kernel::verdict::Budget;
        use fln_olean::region::ModuleImport;
        use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget, encode_module};
        use std::num::NonZeroUsize;

        let n = |text: &str| Name::from_components(text.split('.'));
        let header = OleanWriteHeader {
            version: 2,
            flags: 1,
            lean_version: fln_olean::format::PIN_TAG.trim_start_matches('v'),
            githash: fln_olean::format::PIN_COMMIT,
            base_addr: 0x20_000,
        };
        let prop = Expr::sort(Level::zero());
        let p_const = Expr::const_(n("OnDemand.P"), Vec::new());
        let p_proof = Expr::const_(n("OnDemand.p"), Vec::new());

        let encode = |imports: &[&str], constants: &[ConstantInfo]| -> Vec<u8> {
            let imports: Vec<ModuleImport> = imports
                .iter()
                .map(|m| ModuleImport {
                    module: n(m),
                    import_all: false,
                    is_exported: true,
                    is_meta: false,
                })
                .collect();
            encode_module(
                ModuleWriteInput {
                    is_module: false,
                    imports: &imports,
                    constants,
                    extra_const_names: &[],
                },
                header,
                WriteBudget::default(),
            )
            .expect("encode fixture module")
            .bytes
        };

        let mod_a = encode(
            &[],
            &[
                ConstantInfo::Axiom(AxiomVal {
                    base: ConstantVal {
                        name: n("OnDemand.P"),
                        level_params: Vec::new(),
                        type_: prop,
                    },
                    is_unsafe: false,
                }),
                ConstantInfo::Axiom(AxiomVal {
                    base: ConstantVal {
                        name: n("OnDemand.p"),
                        level_params: Vec::new(),
                        type_: p_const.clone(),
                    },
                    is_unsafe: false,
                }),
            ],
        );
        let mod_b = encode(
            &["OnDemand.A"],
            &[ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: n("OnDemand.tb"),
                    level_params: Vec::new(),
                    type_: p_const.clone(),
                },
                value: p_proof.clone(),
                all: vec![n("OnDemand.tb")],
            })],
        );
        let mod_c = encode(
            &["OnDemand.A"],
            &[ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: n("OnDemand.tc"),
                    level_params: Vec::new(),
                    type_: p_const.clone(),
                },
                value: p_proof,
                all: vec![n("OnDemand.tc")],
            })],
        );
        let mod_d = encode(
            &["OnDemand.B", "OnDemand.C"],
            &[ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: n("OnDemand.td"),
                    level_params: Vec::new(),
                    type_: p_const,
                },
                value: Expr::const_(n("OnDemand.tb"), Vec::new()),
                all: vec![n("OnDemand.td")],
            })],
        );

        let name_a = n("OnDemand.A");
        let name_b = n("OnDemand.B");
        let name_c = n("OnDemand.C");
        let name_d = n("OnDemand.D");
        let inputs = [
            super::OleanModuleInput {
                name: &name_d,
                artifact: &mod_d,
                server_artifact: None,
                private_artifact: None,
            },
            super::OleanModuleInput {
                name: &name_c,
                artifact: &mod_c,
                server_artifact: None,
                private_artifact: None,
            },
            super::OleanModuleInput {
                name: &name_b,
                artifact: &mod_b,
                server_artifact: None,
                private_artifact: None,
            },
            super::OleanModuleInput {
                name: &name_a,
                artifact: &mod_a,
                server_artifact: None,
                private_artifact: None,
            },
        ];
        let total_bytes = mod_a.len() + mod_b.len() + mod_c.len() + mod_d.len();
        let limits =
            super::OleanCheckLimits::new(total_bytes, Budget::for_stack_bytes(2 * 1024 * 1024));
        let options = KVMap::new();
        let admitted = empty_admitted();
        let serial = admitted
            .check_olean_modules(&inputs, &options, limits)
            .expect("serial check")
            .into_complete()
            .expect("serial complete");
        for threads in [2_usize, 3] {
            let jobs = super::OleanFrontierJobs {
                threads: NonZeroUsize::new(threads).unwrap(),
                worker_stack_bytes: 8 * 1024 * 1024,
            };
            let scheduled = admitted
                .check_olean_modules_scheduled(&inputs, &options, limits, jobs, None)
                .expect("scheduled check")
                .into_complete()
                .expect("scheduled complete");
            assert_eq!(scheduled.base_logical_root, serial.base_logical_root);
            assert_eq!(scheduled.result_logical_root, serial.result_logical_root);
            assert!(scheduled.engine.environment == serial.engine.environment);
            assert_eq!(scheduled.modules.len(), serial.modules.len());
            for (lhs, rhs) in scheduled.modules.iter().zip(&serial.modules) {
                assert_eq!(lhs.name, rhs.name);
                assert_eq!(lhs.base_logical_root, rhs.base_logical_root);
                assert_eq!(lhs.result_logical_root, rhs.result_logical_root);
                assert_eq!(lhs.declarations, rhs.declarations);
            }
        }

        // Missing import refusal matches serial upfront.
        let jobs = super::OleanFrontierJobs {
            threads: NonZeroUsize::new(2).unwrap(),
            worker_stack_bytes: 8 * 1024 * 1024,
        };
        let without_a = &inputs[..3];
        assert!(matches!(
            admitted.check_olean_modules_scheduled(without_a, &options, limits, jobs, None),
            Err(super::OleanCheckError::MissingModuleImports { .. })
        ));

        // Bad magic refusal matches serial upfront.
        let mut bad_c = mod_c.clone();
        bad_c[0] ^= u8::MAX;
        let bad_inputs = [
            inputs[0],
            super::OleanModuleInput {
                name: &name_c,
                artifact: &bad_c,
                server_artifact: None,
                private_artifact: None,
            },
            inputs[2],
            inputs[3],
        ];
        assert!(matches!(
            admitted.check_olean_modules_scheduled(&bad_inputs, &options, limits, jobs, None),
            Err(super::OleanCheckError::ModuleDecode { .. })
        ));
    }

    #[test]
    fn batch_checker_environment_shedding_matches_untrimmed_and_avoids_thrash() {
        use fln_core::expr::Expr;
        use fln_core::level::Level;
        use fln_core::name::Name;
        use fln_core::options::KVMap;
        use fln_env::constants::{AxiomVal, ConstantVal, TheoremVal};
        use fln_kernel::verdict::Budget;
        use std::sync::atomic::{AtomicUsize, Ordering};

        let n = |s: &str| Name::from_components(s.split('.'));
        let gib: u64 = 1024 * 1024 * 1024;
        let limit = 30 * gib;

        assert!(!super::should_shed_batch_checker_environment(
            super::FrontierMemorySample {
                rss_bytes: 17 * gib,
                limit_bytes: Some(limit),
            },
            10 * gib,
            10 * gib,
        ));
        assert!(!super::should_shed_batch_checker_environment(
            super::FrontierMemorySample {
                rss_bytes: 19 * gib,
                limit_bytes: Some(limit),
            },
            512 * 1024 * 1024,
            512 * 1024 * 1024,
        ));
        assert!(super::should_shed_batch_checker_environment(
            super::FrontierMemorySample {
                rss_bytes: 19 * gib,
                limit_bytes: Some(limit),
            },
            limit / 32,
            limit / 32,
        ));
        assert!(super::should_shed_batch_checker_environment(
            super::FrontierMemorySample {
                rss_bytes: 23 * gib,
                limit_bytes: Some(limit),
            },
            256 * 1024 * 1024,
            256 * 1024 * 1024,
        ));
        assert!(!super::should_shed_batch_checker_environment(
            super::FrontierMemorySample {
                rss_bytes: 24 * gib,
                limit_bytes: Some(limit),
            },
            32 * 1024 * 1024,
            256 * 1024 * 1024,
        ));
        assert!(super::should_shed_batch_checker_environment(
            super::FrontierMemorySample {
                rss_bytes: 24 * gib,
                limit_bytes: Some(limit),
            },
            0,
            512 * 1024 * 1024,
        ));
        assert!(super::should_shed_batch_checker_environment(
            super::FrontierMemorySample {
                rss_bytes: 24 * gib,
                limit_bytes: Some(limit),
            },
            64 * 1024 * 1024,
            64 * 1024 * 1024,
        ));
        assert!(!super::should_shed_batch_checker_environment(
            super::FrontierMemorySample {
                rss_bytes: 25 * gib,
                limit_bytes: None,
            },
            10 * gib,
            10 * gib,
        ));
        assert!(super::should_shed_batch_checker_environment(
            super::FrontierMemorySample {
                rss_bytes: 1,
                limit_bytes: Some(1),
            },
            0,
            0,
        ));

        struct CountingMemory {
            sample: super::FrontierMemorySample,
            calls: AtomicUsize,
        }
        impl super::FrontierMemorySource for CountingMemory {
            fn sample(&self) -> super::FrontierMemorySample {
                self.calls.fetch_add(1, Ordering::Relaxed);
                self.sample
            }
        }

        let prop = Expr::sort(Level::zero());
        let p_name = n("BatchShed.P");
        let p_const = Expr::const_(p_name.clone(), Vec::new());
        let declarations = vec![
            super::Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("BatchShed.unrelated"),
                    level_params: Vec::new(),
                    type_: prop.clone(),
                },
                is_unsafe: false,
            }),
            super::Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: p_name,
                    level_params: Vec::new(),
                    type_: prop,
                },
                is_unsafe: false,
            }),
            super::Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("BatchShed.p"),
                    level_params: Vec::new(),
                    type_: p_const.clone(),
                },
                is_unsafe: false,
            }),
            super::Declaration::Thm(TheoremVal {
                base: ConstantVal {
                    name: n("BatchShed.t1"),
                    level_params: Vec::new(),
                    type_: p_const.clone(),
                },
                value: Expr::const_(n("BatchShed.p"), Vec::new()),
                all: vec![n("BatchShed.t1")],
            }),
            super::Declaration::Thm(TheoremVal {
                base: ConstantVal {
                    name: n("BatchShed.t2"),
                    level_params: Vec::new(),
                    type_: p_const,
                },
                value: Expr::const_(n("BatchShed.t1"), Vec::new()),
                all: vec![n("BatchShed.t2")],
            }),
        ];

        let admitted = empty_admitted();
        let options = KVMap::new();
        let limits = super::EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
            .with_policy(super::VerificationPolicy::Release);
        let relaxed = CountingMemory {
            sample: super::FrontierMemorySample {
                rss_bytes: 0,
                limit_bytes: Some(limit),
            },
            calls: AtomicUsize::new(0),
        };
        let pressured = CountingMemory {
            sample: super::FrontierMemorySample {
                rss_bytes: 1,
                limit_bytes: Some(1),
            },
            calls: AtomicUsize::new(0),
        };

        let mut relaxed_bytes = 0_u64;
        let mut relaxed_progress = Vec::new();
        let (relaxed_engine, relaxed_outcomes) = admitted
            .admit_declarations_unrooted_measured_with_hooks(
                declarations.clone().into_iter(),
                &options,
                limits,
                super::ReadingCheck::Unread,
                &mut relaxed_bytes,
                super::BatchAdmissionHooks {
                    memory: &relaxed,
                    on_start: Some(&mut |index, total| relaxed_progress.push((index, total))),
                },
            )
            .expect("relaxed batch")
            .into_complete()
            .expect("relaxed complete");

        let mut pressured_bytes = 0_u64;
        let mut pressured_progress = Vec::new();
        let (pressured_engine, pressured_outcomes) = admitted
            .admit_declarations_unrooted_measured_with_hooks(
                declarations.into_iter(),
                &options,
                limits,
                super::ReadingCheck::Unread,
                &mut pressured_bytes,
                super::BatchAdmissionHooks {
                    memory: &pressured,
                    on_start: Some(&mut |index, total| pressured_progress.push((index, total))),
                },
            )
            .expect("pressured batch")
            .into_complete()
            .expect("pressured complete");

        assert!(pressured.calls.load(Ordering::Relaxed) >= 1);
        assert!(pressured_bytes > 0);
        assert_eq!(
            relaxed_engine
                .checker_environment
                .as_ref()
                .expect("relaxed checker env")
                .len(),
            5
        );
        let pressured_env = pressured_engine
            .checker_environment
            .as_ref()
            .expect("pressured checker env");
        assert_eq!(pressured_env.len(), 4);
        let unrelated_wire =
            super::decode_checker_name(&n("BatchShed.unrelated"), limits.checker.decode)
                .expect("encode BatchShed.unrelated");
        let t1_wire = super::decode_checker_name(&n("BatchShed.t1"), limits.checker.decode)
            .expect("encode BatchShed.t1");
        assert!(pressured_env.find(&unrelated_wire).is_none());
        assert!(
            pressured_env
                .find(&t1_wire)
                .expect("t1 retained as elided theorem header")
                .has_elided_theorem_body()
        );
        assert_eq!(pressured_progress, relaxed_progress);
        assert!(pressured_engine.environment == relaxed_engine.environment);
        assert_eq!(pressured_outcomes.len(), relaxed_outcomes.len());
        for (lhs, rhs) in pressured_outcomes.iter().zip(&relaxed_outcomes) {
            assert_eq!(lhs.checker, rhs.checker);
            assert_eq!(lhs.policy_decision, rhs.policy_decision);
            assert_eq!(lhs.k1_step_floor, rhs.k1_step_floor);
        }
    }

    #[test]
    fn inherited_checker_environment_sheds_at_batch_start_and_retry_base_drops_it() {
        use fln_core::expr::Expr;
        use fln_core::level::Level;
        use fln_core::name::Name;
        use fln_core::options::KVMap;
        use fln_env::constants::{AxiomVal, ConstantVal, TheoremVal};
        use fln_kernel::verdict::Budget;
        use std::collections::BTreeSet;
        use std::sync::Arc;

        let n = |s: &str| Name::from_components(s.split('.'));
        let prop = Expr::sort(Level::zero());
        let p_name = n("InheritShed.P");
        let p_const = Expr::const_(p_name.clone(), Vec::new());
        let seed_decls = vec![
            super::Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("InheritShed.unrelated"),
                    level_params: Vec::new(),
                    type_: prop.clone(),
                },
                is_unsafe: false,
            }),
            super::Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: p_name,
                    level_params: Vec::new(),
                    type_: prop,
                },
                is_unsafe: false,
            }),
            super::Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("InheritShed.p"),
                    level_params: Vec::new(),
                    type_: p_const.clone(),
                },
                is_unsafe: false,
            }),
        ];
        let options = KVMap::new();
        let limits = super::EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
            .with_policy(super::VerificationPolicy::Release);
        let (seeded, _) = empty_admitted()
            .admit_declarations_unrooted(&seed_decls, &options, limits, super::ReadingCheck::Unread)
            .expect("seed batch")
            .into_complete()
            .expect("seed complete");
        assert_eq!(
            seeded
                .checker_environment
                .as_ref()
                .expect("seeded checker env")
                .len(),
            3
        );

        let base = super::FrontierBase {
            engine: Arc::new(seeded.clone()),
            closure: Arc::new(BTreeSet::from([0_usize])),
        };
        let retry_base = base.without_checker_environment();
        assert!(retry_base.engine.checker_environment.is_none());
        assert!(retry_base.engine.environment == seeded.environment);
        assert_eq!(retry_base.closure, base.closure);

        struct FixedMemory(super::FrontierMemorySample);
        impl super::FrontierMemorySource for FixedMemory {
            fn sample(&self) -> super::FrontierMemorySample {
                self.0
            }
        }
        let gib: u64 = 1024 * 1024 * 1024;
        let high = FixedMemory(super::FrontierMemorySample {
            rss_bytes: 24 * gib,
            limit_bytes: Some(32 * gib),
        });
        let single_thm = vec![super::Declaration::Thm(TheoremVal {
            base: ConstantVal {
                name: n("InheritShed.t"),
                level_params: Vec::new(),
                type_: p_const,
            },
            value: Expr::const_(n("InheritShed.p"), Vec::new()),
            all: vec![n("InheritShed.t")],
        })];
        let mut bytes = 0_u64;
        let (post, outcomes) = seeded
            .clone()
            .into_admit_declarations_unrooted_measured_with_hooks(
                single_thm.clone().into_iter(),
                &options,
                limits,
                super::ReadingCheck::Unread,
                &mut bytes,
                super::BatchAdmissionHooks {
                    memory: &high,
                    on_start: None,
                },
            )
            .expect("high-rss single decl")
            .into_complete()
            .expect("complete");
        let post_env = post.checker_environment.as_ref().expect("post checker env");
        let unrelated_wire =
            super::decode_checker_name(&n("InheritShed.unrelated"), limits.checker.decode)
                .expect("encode unrelated");
        assert!(
            post_env.find(&unrelated_wire).is_none(),
            "inherited unrelated constant should have been shed before index 0"
        );
        assert_eq!(post_env.len(), 3);
        let (untrimmed, untrimmed_outcomes) = seeded
            .admit_declarations_unrooted(&single_thm, &options, limits, super::ReadingCheck::Unread)
            .expect("untrimmed single decl")
            .into_complete()
            .expect("untrimmed complete");
        assert!(post.environment == untrimmed.environment);
        assert_eq!(outcomes.len(), untrimmed_outcomes.len());
        assert_eq!(outcomes[0].checker, untrimmed_outcomes[0].checker);
    }

    #[test]
    fn reassemble_parallel_roots_match_serial_and_budget_omits_optional_cache() {
        use fln_core::expr::Expr;
        use fln_core::level::Level;
        use fln_core::options::KVMap;
        use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal, TheoremVal};
        use fln_kernel::verdict::Budget;
        use fln_olean::region::ModuleImport;
        use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget, encode_module};
        use std::num::NonZeroUsize;

        let n = |text: &str| Name::from_components(text.split('.'));
        let header = OleanWriteHeader {
            version: 2,
            flags: 1,
            lean_version: fln_olean::format::PIN_TAG.trim_start_matches('v'),
            githash: fln_olean::format::PIN_COMMIT,
            base_addr: 0x20_000,
        };
        let prop = Expr::sort(Level::zero());
        let p_const = Expr::const_(n("ParReasm.P"), Vec::new());
        let p_proof = Expr::const_(n("ParReasm.hp"), Vec::new());
        let mod_a = encode_module(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[
                    ConstantInfo::Axiom(AxiomVal {
                        base: ConstantVal {
                            name: n("ParReasm.P"),
                            level_params: Vec::new(),
                            type_: prop,
                        },
                        is_unsafe: false,
                    }),
                    ConstantInfo::Axiom(AxiomVal {
                        base: ConstantVal {
                            name: n("ParReasm.hp"),
                            level_params: Vec::new(),
                            type_: p_const.clone(),
                        },
                        is_unsafe: false,
                    }),
                ],
                extra_const_names: &[],
            },
            header,
            WriteBudget::default(),
        )
        .expect("encode ParReasm.A")
        .bytes;
        let mod_b = encode_module(
            ModuleWriteInput {
                is_module: false,
                imports: &[ModuleImport {
                    module: n("ParReasm.A"),
                    import_all: false,
                    is_exported: true,
                    is_meta: false,
                }],
                constants: &[ConstantInfo::Thm(TheoremVal {
                    base: ConstantVal {
                        name: n("ParReasm.t1"),
                        level_params: Vec::new(),
                        type_: p_const.clone(),
                    },
                    value: p_proof,
                    all: vec![n("ParReasm.t1")],
                })],
                extra_const_names: &[],
            },
            header,
            WriteBudget::default(),
        )
        .expect("encode ParReasm.B")
        .bytes;
        let mod_c = encode_module(
            ModuleWriteInput {
                is_module: false,
                imports: &[ModuleImport {
                    module: n("ParReasm.B"),
                    import_all: false,
                    is_exported: true,
                    is_meta: false,
                }],
                constants: &[ConstantInfo::Thm(TheoremVal {
                    base: ConstantVal {
                        name: n("ParReasm.t2"),
                        level_params: Vec::new(),
                        type_: p_const,
                    },
                    value: Expr::const_(n("ParReasm.t1"), Vec::new()),
                    all: vec![n("ParReasm.t2")],
                })],
                extra_const_names: &[],
            },
            header,
            WriteBudget::default(),
        )
        .expect("encode ParReasm.C")
        .bytes;

        let (na, nb, nc) = (n("ParReasm.A"), n("ParReasm.B"), n("ParReasm.C"));
        let inputs = [
            super::OleanModuleInput {
                name: &na,
                artifact: &mod_a,
                server_artifact: None,
                private_artifact: None,
            },
            super::OleanModuleInput {
                name: &nb,
                artifact: &mod_b,
                server_artifact: None,
                private_artifact: None,
            },
            super::OleanModuleInput {
                name: &nc,
                artifact: &mod_c,
                server_artifact: None,
                private_artifact: None,
            },
        ];
        let total_bytes = mod_a.len() + mod_b.len() + mod_c.len();
        let limits =
            super::OleanCheckLimits::new(total_bytes, Budget::for_stack_bytes(2 * 1024 * 1024));
        let options = KVMap::new();
        let jobs = super::OleanFrontierJobs {
            threads: NonZeroUsize::new(2).unwrap(),
            worker_stack_bytes: 8 * 1024 * 1024,
        };
        let admitted = empty_admitted();
        let serial = admitted
            .check_olean_modules(&inputs, &options, limits)
            .expect("serial")
            .into_complete()
            .expect("serial complete");
        let parallel = admitted
            .check_olean_modules_scheduled(&inputs, &options, limits, jobs, None)
            .expect("parallel")
            .into_complete()
            .expect("parallel complete");
        assert_eq!(parallel.base_logical_root, serial.base_logical_root);
        assert_eq!(parallel.result_logical_root, serial.result_logical_root);
        assert_eq!(parallel.modules.len(), serial.modules.len());
        for (p, s) in parallel.modules.iter().zip(&serial.modules) {
            assert_eq!(p.name, s.name);
            assert_eq!(p.base_logical_root, s.base_logical_root);
            assert_eq!(p.result_logical_root, s.result_logical_root);
        }

        // Tightening the optional retained checker environment budget omits the
        // optional cache cleanly instead of failing with InternalInvariant.
        let ordered = admitted
            .decode_olean_module_set(&inputs, limits, super::CheckerReading::Read, jobs)
            .expect("decode");
        let names: Vec<Name> = ordered.iter().map(|(name, _)| name.clone()).collect();
        let scheduled = admitted
            .schedule_olean_module_set(ordered, &options, limits, jobs, None, &mut None)
            .expect("schedule")
            .into_complete()
            .expect("complete");
        let mut tight_limits = limits;
        tight_limits.admission.checker.environment.max_constants = 2;
        let omitted = admitted
            .reassemble_olean_module_set(names, scheduled, true, &options, tight_limits)
            .expect("tight optional cache budget must omit cache cleanly");
        assert!(omitted.engine.checker_environment.is_none());
        assert_eq!(omitted.result_logical_root, serial.result_logical_root);
    }

    #[test]
    fn elided_theorem_proof_irrelevance_skips_hydration_on_application_domain() {
        use fln_core::expr::{BinderInfo, Expr};
        use fln_core::level::Level;
        use fln_core::options::KVMap;
        use fln_core::outcome::Outcome;
        use fln_env::constants::{AxiomVal, ConstantVal, TheoremVal};
        use fln_kernel::Declaration;

        let n = |text: &str| Name::from_components(text.split('.'));
        let prop = Expr::sort(Level::zero());
        let p = Expr::const_(n("ElidedIrrel.P"), Vec::new());
        let witness = Expr::const_(n("ElidedIrrel.witness"), Vec::new());
        let f_type = Expr::forall_e(
            Name::from_components(["_"]),
            p.clone(),
            prop.clone(),
            BinderInfo::Default,
        );
        let fam = Expr::const_(n("ElidedIrrel.F"), Vec::new());
        let p1 = Expr::const_(n("ElidedIrrel.p1"), Vec::new());
        let p2 = Expr::const_(n("ElidedIrrel.p2"), Vec::new());
        let fp1 = Expr::app(fam.clone(), p1);
        let fp2 = Expr::app(fam, p2);
        let f = Expr::const_(n("ElidedIrrel.f"), Vec::new());
        let x = Expr::const_(n("ElidedIrrel.x"), Vec::new());

        let limits = super::EngineAdmissionLimits::for_stack_bytes(8 * 1024 * 1024);
        let options = KVMap::new();
        let mut admitted = empty_admitted();
        for decl in [
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("ElidedIrrel.P"),
                    level_params: Vec::new(),
                    type_: prop,
                },
                is_unsafe: false,
            }),
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("ElidedIrrel.witness"),
                    level_params: Vec::new(),
                    type_: p.clone(),
                },
                is_unsafe: false,
            }),
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("ElidedIrrel.F"),
                    level_params: Vec::new(),
                    type_: f_type,
                },
                is_unsafe: false,
            }),
            Declaration::Thm(TheoremVal {
                base: ConstantVal {
                    name: n("ElidedIrrel.p1"),
                    level_params: Vec::new(),
                    type_: p.clone(),
                },
                value: witness.clone(),
                all: vec![n("ElidedIrrel.p1")],
            }),
            Declaration::Thm(TheoremVal {
                base: ConstantVal {
                    name: n("ElidedIrrel.p2"),
                    level_params: Vec::new(),
                    type_: p.clone(),
                },
                value: witness,
                all: vec![n("ElidedIrrel.p2")],
            }),
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("ElidedIrrel.f"),
                    level_params: Vec::new(),
                    type_: Expr::forall_e(
                        Name::from_components(["_"]),
                        fp1,
                        p.clone(),
                        BinderInfo::Default,
                    ),
                },
                is_unsafe: false,
            }),
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("ElidedIrrel.x"),
                    level_params: Vec::new(),
                    type_: fp2,
                },
                is_unsafe: false,
            }),
        ] {
            let Outcome::Complete(result) = admitted
                .admit_declaration_unrooted(decl, &options, limits, super::ReadingCheck::Unread)
                .expect("fixture declaration admitted")
            else {
                panic!("fixture declaration did not settle");
            };
            admitted = result.engine;
        }

        let use_f = Declaration::Thm(TheoremVal {
            base: ConstantVal {
                name: n("ElidedIrrel.use_f"),
                level_params: Vec::new(),
                type_: p,
            },
            value: Expr::app(f, x),
            all: vec![n("ElidedIrrel.use_f")],
        });
        let Outcome::Complete(result) = admitted
            .admit_declaration_unrooted(use_f, &options, limits, super::ReadingCheck::Unread)
            .expect("use_f admitted")
        else {
            panic!("use_f did not settle");
        };
        assert!(result.checker.is_some());
        let retained = result
            .engine
            .checker_environment
            .as_ref()
            .expect("retained checker env");
        let p1_wire = super::decode_checker_name(&n("ElidedIrrel.p1"), limits.checker.decode)
            .expect("p1 wire");
        let p2_wire = super::decode_checker_name(&n("ElidedIrrel.p2"), limits.checker.decode)
            .expect("p2 wire");
        assert!(
            retained
                .find(&p1_wire)
                .expect("p1 retained")
                .has_elided_theorem_body(),
            "proof irrelevance must settle F p2 == F p1 without hydrating p1"
        );
        assert!(
            retained
                .find(&p2_wire)
                .expect("p2 retained")
                .has_elided_theorem_body(),
            "proof irrelevance must settle F p2 == F p1 without hydrating p2"
        );
    }

    #[test]
    fn retry_with_theorem_hydration_handles_more_than_64_theorems() {
        use fln_core::expr::Expr;
        use fln_core::level::Level;
        use fln_core::options::KVMap;
        use fln_core::outcome::Outcome;
        use fln_env::constants::{AxiomVal, ConstantVal, TheoremVal};
        use fln_kernel::Declaration;

        let n = |text: &str| Name::from_components(text.split('.'));
        let prop = Expr::sort(Level::zero());
        let p = Expr::const_(n("ManyHydrate.P"), Vec::new());
        let witness = Expr::const_(n("ManyHydrate.witness"), Vec::new());
        let limits = super::EngineAdmissionLimits::for_stack_bytes(8 * 1024 * 1024);
        let options = KVMap::new();
        let mut admitted = empty_admitted();
        for decl in [
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("ManyHydrate.P"),
                    level_params: Vec::new(),
                    type_: prop,
                },
                is_unsafe: false,
            }),
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("ManyHydrate.witness"),
                    level_params: Vec::new(),
                    type_: p.clone(),
                },
                is_unsafe: false,
            }),
        ] {
            let Outcome::Complete(result) = admitted
                .admit_declaration_unrooted(decl, &options, limits, super::ReadingCheck::Unread)
                .expect("base axiom admitted")
            else {
                panic!("base axiom did not settle");
            };
            admitted = result.engine;
        }
        let mut wire_names = Vec::new();
        for idx in 0..70_usize {
            let name = n(&format!("ManyHydrate.t{idx}"));
            let decl = Declaration::Thm(TheoremVal {
                base: ConstantVal {
                    name: name.clone(),
                    level_params: Vec::new(),
                    type_: p.clone(),
                },
                value: witness.clone(),
                all: vec![name.clone()],
            });
            let Outcome::Complete(result) = admitted
                .admit_declaration_unrooted(decl, &options, limits, super::ReadingCheck::Unread)
                .expect("theorem admitted")
            else {
                panic!("theorem did not settle");
            };
            admitted = result.engine;
            wire_names.push(
                super::decode_checker_name(&name, limits.checker.decode).expect("theorem wire"),
            );
        }
        let initial = admitted
            .checker_environment
            .clone()
            .expect("retained checker env");
        let (done, final_env, _) = super::retry_with_theorem_hydration(
            &admitted.environment,
            initial,
            limits.checker,
            |env| {
                wire_names
                    .iter()
                    .find(|wire| env.find(wire).is_none_or(|c| c.has_elided_theorem_body()))
                    .cloned()
            },
            |missing| missing.as_ref(),
        )
        .expect("hydration loop completes");
        assert!(
            done.is_none(),
            "all 70 theorems must hydrate without hitting cap"
        );
        for wire in &wire_names {
            assert!(
                !final_env
                    .find(wire)
                    .expect("hydrated theorem present")
                    .has_elided_theorem_body()
            );
        }
    }

    #[test]
    fn checker_projection_cache_matches_uncached_and_shares_declaration_arcs() {
        use fln_core::expr::Expr;
        use fln_core::level::Level;
        use fln_core::options::KVMap;
        use fln_core::outcome::Outcome;
        use fln_env::constants::{
            AxiomVal, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
        };
        use fln_kernel::Declaration;

        let n = |text: &str| Name::from_components(text.split('.'));
        let mut admitted = empty_admitted();
        let options = KVMap::new();
        let limits = super::EngineAdmissionLimits::for_stack_bytes(8 * 1024 * 1024);
        let prop = Expr::sort(Level::zero());
        let p = Expr::const_(n("CacheShare.P"), Vec::new());
        let w = Expr::const_(n("CacheShare.w"), Vec::new());
        for decl in [
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("CacheShare.P"),
                    level_params: Vec::new(),
                    type_: prop,
                },
                is_unsafe: false,
            }),
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("CacheShare.w"),
                    level_params: Vec::new(),
                    type_: p.clone(),
                },
                is_unsafe: false,
            }),
            Declaration::Defn(DefinitionVal {
                base: ConstantVal {
                    name: n("CacheShare.d"),
                    level_params: Vec::new(),
                    type_: p,
                },
                value: w,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: vec![n("CacheShare.d")],
            }),
        ] {
            let Outcome::Complete(result) = admitted
                .admit_declaration_unrooted(decl, &options, limits, super::ReadingCheck::Unread)
                .expect("declaration admitted")
            else {
                panic!("declaration did not settle");
            };
            admitted = result.engine;
        }
        let root = Expr::const_(n("CacheShare.d"), Vec::new());
        let empty = fln_checker::environment::ConstantEnvironment::empty();
        let (uncached, _) = super::checker_environment_covering_cached(
            &admitted.environment,
            Some(&empty),
            &[&root],
            limits.checker,
            None,
        )
        .expect("uncached projection succeeds");
        let cache = super::CheckerProjectionCache::new();
        let (first, _) = super::checker_environment_covering_cached(
            &admitted.environment,
            Some(&empty),
            &[&root],
            limits.checker,
            Some(&cache),
        )
        .expect("first cached projection succeeds");
        let (second, _) = super::checker_environment_covering_cached(
            &admitted.environment,
            None,
            &[&root],
            limits.checker,
            Some(&cache),
        )
        .expect("fresh cached projection succeeds");
        assert_eq!(first, uncached);
        assert_eq!(second, uncached);
        let d_wire = super::decode_checker_name(&n("CacheShare.d"), limits.checker.decode)
            .expect("wire name");
        let ptr_first = std::ptr::from_ref(first.find(&d_wire).expect("d in first"));
        let ptr_second = std::ptr::from_ref(second.find(&d_wire).expect("d in second"));
        assert!(
            std::ptr::eq(ptr_first, ptr_second),
            "cache hits (including retained = None) must share the exact Arc<ConstantDeclaration> allocation"
        );
    }

    /// Three axioms, and what the checker is given for each by a cache that can hold `shard_bytes`.
    fn projected_through(shard_bytes: u64) -> (super::CheckerProjectionCache, Vec<bool>) {
        use super::{ConstantInfo, Environment};
        use fln_env::constants::{AxiomVal, ConstantVal};
        let n = |text: &str| Name::from_components(text.split('.'));
        let limits = super::CheckerExecutionLimits::default();
        let cache = super::CheckerProjectionCache::holding(shard_bytes);
        let mut environment = Environment::new();
        for name in ["Shard.a", "Shard.b", "Shard.c"] {
            environment = environment
                .add_decl(ConstantInfo::Axiom(AxiomVal {
                    base: ConstantVal {
                        name: n(name),
                        level_params: Vec::new(),
                        type_: Expr::sort(Level::zero()),
                    },
                    is_unsafe: false,
                }))
                .expect("a fresh name");
        }
        let kept = ["Shard.a", "Shard.b", "Shard.c"]
            .map(|name| {
                let entry = environment.entry(&n(name)).expect("declared above");
                let uncached = super::checker_base_entry(entry.declaration(), limits.decode)
                    .expect("an axiom has a projection");
                let projected = cache.get_or_project(&entry, limits).expect("projected");
                assert_eq!(
                    projected.validated.name(),
                    uncached.name(),
                    "a cache of any size answers for the constant asked about"
                );
                cache.get_cached(entry.digest()).is_some()
            })
            .to_vec();
        (cache, kept)
    }

    #[test]
    fn a_projection_cache_keeps_within_its_bound() {
        let (cache, kept) = projected_through(u64::MAX);
        assert_eq!(kept, [true; 3]);
        let held: u64 = cache
            .shards
            .iter()
            .map(|shard| shard.read().expect("unpoisoned").bytes)
            .sum();
        assert!(held > 0);
        // Nothing fits, and every projection is still made.
        let (cache, kept) = projected_through(1);
        assert_eq!(kept, [false; 3]);
        assert!(cache.shards.iter().all(|shard| {
            let shard = shard.read().expect("unpoisoned");
            shard.entries.is_empty() && shard.bytes == 0
        }));
        // Room for one: what a shard holds never exceeds it, and the last one asked for is there.
        let (cache, kept) = projected_through(held / 3 + 1);
        assert_eq!(kept, [true; 3]);
        for shard in &cache.shards {
            let shard = shard.read().expect("unpoisoned");
            assert!(shard.bytes <= held / 3 + 1);
            assert_eq!(
                shard.bytes,
                shard.entries.values().map(|entry| entry.bytes).sum::<u64>()
            );
        }
    }

    #[test]
    fn tighter_bounds_do_not_share_source_projections() {
        let default = super::CheckerExecutionLimits::default();
        assert!(super::source_projections(default).is_some());
        let mut decode = default;
        decode.decode = super::CheckerDecodeBudget::new(1024, 1024);
        assert!(super::source_projections(decode).is_none());
        let mut environment = default;
        environment.environment.max_constants -= 1;
        assert!(super::source_projections(environment).is_none());
        // How long the checker may think does not change what it is given to read.
        assert!(super::source_projections(default.with_max_steps(1_000)).is_some());
    }
}
