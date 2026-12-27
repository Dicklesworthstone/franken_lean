//! The Grimoire environment (plan §7.1): semantically the Reference's name→constant
//! map plus contract-registered extensions; mechanically ours — persistent maps with
//! structural sharing, so a snapshot is an O(1) clone and mutation after a fork is
//! invisible to the fork (the primitive under Athanor's speculative parallelism,
//! Lantern's per-request views, and Envoy's search trees).
//!
//! Every commit exposes two roots: the **logical root** (declarations + extension
//! deltas + options; the cache key the Ledger, receipts, and Envoy speak) and a
//! separate **operational-metadata root** — two hosts producing the same trusted
//! environment share a logical root even when their operational manifests differ.

use std::{
    collections::BTreeSet,
    sync::{Arc, OnceLock, Weak},
};

use fln_core::diag::{ResourceReason, StructuralUnit};
use fln_core::expr::Expr;
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_core::outcome::{Inconclusive, InternalFault, Outcome, ResourceUsage};
use fln_hash::canon::{CanonHasher, CanonWriter, Canonical, ExprMerkle};
use fln_hash::domain::{Digest, Domain, DomainHasher, hash};
use fln_hash::root::{LogicalRoot, LogicalRootPrefix, pmap_merkle_logical_root};

use crate::base_layer::{
    BASE_KIND_CTOR, BASE_KIND_DEFN, BASE_KIND_INDUCT, BASE_KIND_OPAQUE, BASE_KIND_THM,
    BaseLayerOverlay, EnvBaseLayer,
};
use crate::constants::{
    ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, QuotKind, ReducibilityHints,
};
use crate::extensions::{
    CheckpointError, CheckpointLimits, CheckpointSemantics, ExtensionCheckpoint,
    ExtensionDescriptor, ExtensionEntry, ExtensionState, ProofBudget,
};
#[cfg(test)]
use crate::extensions::{MergeSemantics, PayloadProvenance};
use crate::modules::{CancellationProbe, ModuleEpoch};
use crate::observation::Observations;
use crate::pmap::{CollisionBudget, DigestPolicy, PKey, PMap};
use crate::terms::WeightBudget;

pub mod draft;

/// Stable `Domain::DeclContent` tags. These are schema values, not Rust enum
/// discriminants: changing them requires an explicit identity/epoch decision.
#[forbid(clippy::as_conversions)]
const fn definition_safety_tag(safety: DefinitionSafety) -> u8 {
    match safety {
        DefinitionSafety::Unsafe => 0,
        DefinitionSafety::Safe => 1,
        DefinitionSafety::Partial => 2,
    }
}

#[forbid(clippy::as_conversions)]
const fn quot_kind_tag(kind: QuotKind) -> u8 {
    match kind {
        QuotKind::Type => 0,
        QuotKind::Ctor => 1,
        QuotKind::Lift => 2,
        QuotKind::Ind => 3,
    }
}

/// Lossless on FrankenLean's certified Rust targets, whose pointer widths are at
/// most 64 bits. This conversion stays outside the enum-tag cast prohibition so
/// that the policy does not introduce a fallible or panicking length path.
#[allow(clippy::as_conversions)]
const fn usize_to_u64(value: usize) -> u64 {
    value as u64
}

/// Write a mutual-block membership list into declaration identity.
///
/// The order and multiplicity are semantic input. Keep this as one forward pass:
/// no sorting, deduplication, or structure proportional to the containing
/// [`Environment`] belongs in declaration identity.
/// Which declaration row family bound a [`DeclarationBudget`].
///
/// This is a fact on the outcome's own report, deliberately **not** a new
/// [`StructuralUnit`]. All four families are `ProducedNodes` under the closed D8
/// taxonomy, whose stated bar for a new unit is not "it is a different number" but
/// "a caller has to react differently" — and a caller reacts to all four the same
/// way, by shrinking the declaration. The finer fact still has to survive, so it
/// lives here rather than growing a closed taxonomy that breaks every consumer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DeclarationDimension {
    LevelParams,
    MutualRows,
    ConstructorRows,
    RecursorRules,
    /// Bytes the canonical `Domain::DeclContent` encoder emits.
    ///
    /// Reported through `StructuralUnit::InputBytes` rather than a fourth D8 unit,
    /// because a caller reacts to a byte bound the same way it reacts to a row bound —
    /// by shrinking the declaration — and that reaction, not the number, is the
    /// taxonomy's stated bar for a new unit. Which side of the codec the bytes are on is
    /// the finer fact, and it lives here, exactly as the four row families' finer facts
    /// do.
    CanonicalBytes,
}

/// Frozen cancellation observation points for declaration preflight.
///
/// Numbered and fixed, because "cancellation is checked somewhere in here" is not a
/// contract a caller can rely on: a probe that trips must produce the *same*
/// checkpoint every run, or the outcome is schedule-dependent.
///
/// The row families are not a checkpoint. There is nothing to abandon there — every
/// count is a `len()` on a materialized vector — and claiming a checkpoint that
/// cannot fire would be an untruthful contract.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DeclarationCheckpoint {
    /// Before measuring the expression at this frozen index. See
    /// [`declaration_expressions`] for the order.
    BeforeExpression(usize),
    /// After a plan revalidated its base and before it publishes. The last point at
    /// which a caller who gave up can still prevent a declaration being published on
    /// their behalf.
    BeforePublication,
}

impl std::fmt::Display for DeclarationCheckpoint {
    /// The wire form a cancellation carries in its `at` field. Stable, because a test
    /// pins it and a caller distinguishing checkpoints reads it.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            DeclarationCheckpoint::BeforeExpression(index) => {
                write!(f, "before-expression/{index}")
            }
            DeclarationCheckpoint::BeforePublication => write!(f, "before-publication"),
        }
    }
}

/// The schema of a [`PreparedDeclarationAdmission`]. Bumping it invalidates every plan
/// in flight, which is the point: a plan decided under one identity schema must not be
/// committed under another.
const DECLARATION_PLAN_SCHEMA: u16 = 1;

/// What preflighting one declaration against a base concluded.
///
/// A duplicate name is [`DeclarationPlan::DuplicateName`] rather than a non-answer,
/// because it is a *completed determination about the declaration* — the bounded lookup
/// finished and the answer is no. Per decision `fln-um4a` a domain rejection belongs
/// inside [`Outcome::Complete`], never beside `Inconclusive` where the two would look
/// symmetric and invite one being read as the other.
#[derive(Debug)]
pub enum DeclarationPlan {
    /// Admissible as far as this base can tell. Commit to publish.
    Prepared(PreparedDeclarationAdmission),
    /// Already present. No plan exists, because there is nothing to publish.
    DuplicateName { name: Name },
}

/// One published declaration, with the identity that publication made authoritative.
#[derive(Debug, Clone)]
pub struct DeclarationPublication {
    /// The one immutable environment this transaction published.
    pub environment: Environment,
    /// The content digest of the admitted declaration.
    ///
    /// Authoritative **because it was published**. The same value existed inside the
    /// plan as a provisional digest with no accessor, so a plan that never commits
    /// cannot hand it out, log it, or have it cached — a provisional identity that
    /// escapes is a cache key for a declaration nobody admitted.
    pub digest: Digest,
    /// Exact preflight facts for the admitted declaration.
    pub usage: DeclarationUsage,
}

/// The result of committing a prepared admission.
#[derive(Debug, Clone)]
pub enum DeclarationCommitted {
    Published(DeclarationPublication),
    /// The name was taken between planning and committing. A completed determination,
    /// not a non-answer: the lookup finished.
    DuplicateName {
        name: Name,
    },
}

/// A declaration with its environment-independent admission facts, from
/// [`Environment::measure_declaration`]. Only a plan can publish it.
#[derive(Debug)]
pub struct MeasuredDeclaration {
    info: ConstantInfo,
    provisional_digest: Digest,
    usage: DeclarationUsage,
}

impl MeasuredDeclaration {
    /// The declaration that was measured.
    pub fn declaration(&self) -> &ConstantInfo {
        &self.info
    }

    /// Its [`Environment::decl_content_digest`].
    pub fn content_digest(&self) -> Digest {
        self.provisional_digest
    }
}

/// An immutable, non-authoritative declaration admission decided against one base.
///
/// Holding material is not authority. Nothing here is reachable as an environment, it
/// is never cacheable, and [`Self::commit`] revalidates before publishing. The type is
/// the twin of `ModuleGraphAdmissionPlan`/`PreparedAdmission` in
/// [`crate::modules`] on purpose rather than a second invention: one plan shape in the
/// crate, so a reader who has understood one has understood both.
#[derive(Debug)]
pub struct PreparedDeclarationAdmission {
    schema: u16,
    info: Arc<ConstantInfo>,
    /// Never exposed. See [`DeclarationPublication::digest`].
    provisional_digest: Digest,
    usage: DeclarationUsage,
    /// The exact declaration trie this plan was decided against, held as an O(1)
    /// persistent snapshot. Journals and metadata validators do not affect the
    /// measured insertion weight and are taken from the commit environment.
    base_constants: PMap<Name, Arc<ConstantInfo>>,
    base_layer: Option<Arc<EnvironmentBase>>,
    /// The insertion weight to charge, **measured** rather than supplied.
    admission_weight: u64,
    collision_budget: CollisionBudget,
}

impl PreparedDeclarationAdmission {
    /// **Never.** A plan is a decision in flight, not a result.
    pub const fn is_cacheable(&self) -> bool {
        false
    }

    /// The declaration this plan would admit.
    pub fn declaration(&self) -> &ConstantInfo {
        &self.info
    }

    /// Exact preflight facts. Available before commit because they describe the
    /// *input*, which is already known; the identity they support is not.
    pub const fn usage(&self) -> &DeclarationUsage {
        &self.usage
    }

    /// Whether this plan is still meaningful against `env`.
    ///
    /// Same constants map by construction. Deliberately conservative: an environment
    /// rebuilt to identical contents answers `false` and the plan must be re-decided,
    /// which is inconclusive and recoverable. The alternative — accepting it — would
    /// publish a measured insertion weight taken against a different trie shape.
    pub fn is_valid_for(&self, env: &Environment) -> bool {
        self.schema == DECLARATION_PLAN_SCHEMA
            && self.base_constants.is_same_structure(&env.constants)
            && same_base_layer(&self.base_layer, &env.base_layer)
    }

    /// Revalidate against `env` and publish exactly once.
    ///
    /// Four things are rechecked immediately before publication and **nothing is
    /// recomputed**: the plan's own schema, the duplicate-name observation, the base
    /// binding, and cancellation — in that order, because a taken name is a complete
    /// verdict about the declaration that publishes nothing, whereas a moved base is
    /// only a statement about this plan. Checking the base first would make the
    /// duplicate branch unreachable, since an environment that gained a name is a
    /// different persistent value. The canonical bytes, the digest, and the measured
    /// insertion weight are consumed as decided — recomputing them here would make the
    /// commit a second measurement that could disagree with the one the plan was
    /// decided on, and charging the insertion twice is one of the defects this bead
    /// names.
    ///
    /// A superseded base is [`InconclusiveCause::AuthorityIncomplete`]: its own
    /// definition is a source that changed underfoot, and the base moving says nothing
    /// about whether this declaration is admissible. Caching it as a refusal would
    /// record "the environment was busy" as "this declaration is invalid".
    ///
    /// Atomicity is structural, not procedural. `Environment` is immutable and
    /// persistent, so no path through this function can mutate `env`: every non-published
    /// arm leaves the caller's environment the same value it already held, with the same
    /// logical root and the same structural sharing. There is no partial-insert state to
    /// roll back because there is no in-place insert.
    pub fn commit(
        self,
        env: &Environment,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Outcome<DeclarationCommitted> {
        if self.schema != DECLARATION_PLAN_SCHEMA {
            return Outcome::Inconclusive(Inconclusive::authority_incomplete(
                "declaration admission plan carries a superseded schema",
            ));
        }
        // Re-observed on the commit target, not trusted from the plan, and deliberately
        // *before* the base binding.
        //
        // The name being taken is a complete determination about this declaration and it
        // is true of the environment being committed against, whichever base the plan was
        // decided on — and reporting it publishes nothing, so no stale fact is consumed.
        // Checking the base first would make this branch unreachable: an environment that
        // gained a name is a different persistent value, so the base binding would
        // already have refused, and "superseded" is strictly less informative than
        // "that name is taken". A check that cannot fire is not defence in depth, it is
        // an untruthful contract.
        let name = self.info.name().clone();
        if env.contains(&name) {
            return Outcome::complete(DeclarationCommitted::DuplicateName { name });
        }
        if !self.is_valid_for(env) {
            return Outcome::Inconclusive(Inconclusive::authority_incomplete(
                "declaration admission plan decided against a superseded environment",
            ));
        }
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Outcome::Inconclusive(Inconclusive::cancelled(
                DeclarationCheckpoint::BeforePublication.to_string(),
            ));
        }
        // The PMap insert now speaks the shared vocabulary, so this is a fold rather than a
        // translation. The `InternalFault` that used to live here — for a collision overage
        // that could not be expressed in `ResourceUsage`'s `u64` fields — is GONE, because
        // `CollisionBudget::max_expanded_weight` is now a `u64` limit and the numbers fit by
        // construction (bead `franken_lean-pmap-refusal-outcome-taxonomy-i1z9`). Deleting it
        // is how that bead proves it closed the gap instead of papering it.
        let digests = env
            .digests
            .insert(name.clone(), NamedDigest::new(self.provisional_digest));
        let base_merged_digests =
            env.insert_base_merged_digest(name.clone(), NamedDigest::new(self.provisional_digest));
        let inserted = name.clone();
        env.constants
            .try_insert_with_budget(
                name,
                Arc::clone(&self.info),
                self.admission_weight,
                self.collision_budget,
            )
            .map_complete(|constants| {
                DeclarationCommitted::Published(DeclarationPublication {
                    environment: Environment::of(EnvironmentState {
                        constants,
                        digests,
                        extensions: env.extensions.clone(),
                        metadata_validation: env.metadata_validation.clone(),
                        assumptions: env.assumptions.clone(),
                        base_layer: env.base_layer.clone(),
                        base_merged_digests,
                        lineage: env.lineage.advance(inserted),
                        observer: env.observer.clone(),
                    }),
                    digest: self.provisional_digest,
                    usage: self.usage,
                })
            })
    }
}

impl DeclarationDimension {
    /// Frozen order, and it is the reported-reason order for simultaneous breaches
    /// (bead `franken_lean-j8h`). Signature before membership before the
    /// per-variant families: most general first, so the primary reason names the
    /// dimension a caller can act on with the least knowledge of the variant.
    ///
    /// Schedule-independent by construction — the scan is a fixed sequence over an
    /// immutable value, so two threads preflighting the same declaration report the
    /// same primary dimension.
    const ORDER: [DeclarationDimension; 5] = [
        DeclarationDimension::LevelParams,
        DeclarationDimension::MutualRows,
        DeclarationDimension::ConstructorRows,
        DeclarationDimension::RecursorRules,
        // Last, because it is the only dimension whose exact value is not known until
        // the encoder has run. The frozen order is still what selects the primary reason,
        // so a declaration over both rows and bytes reports the cheap dimension.
        DeclarationDimension::CanonicalBytes,
    ];

    const fn as_str(self) -> &'static str {
        match self {
            DeclarationDimension::LevelParams => "level_params",
            DeclarationDimension::MutualRows => "mutual_rows",
            DeclarationDimension::ConstructorRows => "constructor_rows",
            DeclarationDimension::RecursorRules => "recursor_rules",
            DeclarationDimension::CanonicalBytes => "canonical_bytes",
        }
    }

    /// The D8 unit a refusal on this dimension reports.
    const fn unit(self) -> StructuralUnit {
        match self {
            DeclarationDimension::LevelParams
            | DeclarationDimension::MutualRows
            | DeclarationDimension::ConstructorRows
            | DeclarationDimension::RecursorRules => StructuralUnit::ProducedNodes,
            // The byte-shaped unit. Its documented wording says "consumed", which is the
            // one wart; the dimension name in `progress` carries the side, and widening
            // that wording is fln-core's call and is not needed for this to be truthful.
            DeclarationDimension::CanonicalBytes => StructuralUnit::InputBytes,
        }
    }
}

/// Exact logical row facts for one declaration (bead `franken_lean-j8h`).
///
/// **Logical and reproducible**, which is the whole claim: these are counts of rows
/// the canonical encoding visits, not CPU instructions, allocator-resident bytes, or
/// unique `Arc` node counts. Two runs over the same declaration produce identical
/// facts on any schedule.
///
/// # Maximum logical depth is now reported, and it is a fact rather than a limit
///
/// This block previously recorded depth as the one dimension `franken_lean-j8h` names
/// that was not reported, because [`crate::terms::WeightReport`] did not carry it.
/// It does now: depth folds beside the weight over the same post-order traversal, so
/// the fact costs one `u64` per distinct node and no second walk.
///
/// It is reported as an exact usage fact and is deliberately **not** yet a budgeted
/// [`DeclarationDimension`]. A dimension needs a `StructuralUnit`, and none of the three
/// says what a depth bound means: `InputBytes` and `ExpandedWeight` describe sizes, and
/// `ProducedNodes` would render a depth stop as "produced nodes: 65, allowed 64" when
/// the declaration in fact produced far more nodes than 65 — a false fact, which is the
/// thing this whole struct exists to avoid. Adding the limit is a `fln-core` taxonomy
/// question and is asked there rather than answered here.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct DeclarationUsage {
    /// Level parameters on the constant's signature.
    pub level_params: u64,
    /// Mutual-block member rows (`all`) on an all-bearing variant.
    pub mutual_rows: u64,
    /// Constructor-name rows on an inductive.
    pub constructor_rows: u64,
    /// Recursor rule rows.
    pub recursor_rules: u64,
    /// Bytes the canonical encoder emits for this declaration. Exact, because it is the
    /// length of the one stream the digest is taken over rather than a model of it.
    pub canonical_bytes: u64,
    /// Expressions measured: the signature type, a body if the variant has one, and
    /// one per recursor rule.
    pub expressions: u64,
    /// Distinct expression nodes stored across every expression, summed with checked
    /// arithmetic.
    pub expr_nodes: u64,
    /// Total denoted (fully expanded) tree size across every expression, computed
    /// without expanding it. `u128` because a shared graph denotes a tree that can
    /// exceed `u64` while the graph itself stays small.
    pub expanded_weight: u128,
    /// Deepest root-to-leaf path across every expression of this declaration.
    ///
    /// The **maximum** of the per-expression depths, not their sum: a declaration is as
    /// deep as its deepest expression, and adding a second shallow expression does not
    /// make it deeper. Every other expression fact on this struct is a total, which is
    /// exactly why this one says so.
    pub max_logical_depth: u64,
}

impl DeclarationUsage {
    const fn get(&self, dimension: DeclarationDimension) -> u64 {
        match dimension {
            DeclarationDimension::LevelParams => self.level_params,
            DeclarationDimension::MutualRows => self.mutual_rows,
            DeclarationDimension::ConstructorRows => self.constructor_rows,
            DeclarationDimension::RecursorRules => self.recursor_rules,
            DeclarationDimension::CanonicalBytes => self.canonical_bytes,
        }
    }
}

/// What a caller allows one declaration's row families to cost.
///
/// `UNBOUNDED` and the `Default` impl mirror [`CollisionBudget`] rather than
/// inventing a second convention: an unset budget must behave exactly as the
/// pre-budget code did, or adding the parameter would silently change identity.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DeclarationBudget {
    pub max_level_params: u64,
    pub max_mutual_rows: u64,
    pub max_constructor_rows: u64,
    pub max_recursor_rules: u64,
    /// Bytes the canonical encoder may emit for this declaration.
    pub max_canonical_bytes: u64,
    /// Distinct expression nodes across **the whole declaration**, not per expression.
    pub max_expr_nodes: u64,
    /// Denoted tree size across the whole declaration.
    pub max_expanded_weight: u64,
}

impl DeclarationBudget {
    pub const UNBOUNDED: DeclarationBudget = DeclarationBudget {
        max_level_params: u64::MAX,
        max_mutual_rows: u64::MAX,
        max_constructor_rows: u64::MAX,
        max_recursor_rules: u64::MAX,
        max_canonical_bytes: u64::MAX,
        max_expr_nodes: u64::MAX,
        max_expanded_weight: u64::MAX,
    };

    const fn get(&self, dimension: DeclarationDimension) -> u64 {
        match dimension {
            DeclarationDimension::LevelParams => self.max_level_params,
            DeclarationDimension::MutualRows => self.max_mutual_rows,
            DeclarationDimension::ConstructorRows => self.max_constructor_rows,
            DeclarationDimension::RecursorRules => self.max_recursor_rules,
            DeclarationDimension::CanonicalBytes => self.max_canonical_bytes,
        }
    }
}

impl Default for DeclarationBudget {
    fn default() -> Self {
        Self::UNBOUNDED
    }
}

/// Count the row families of `info`, then refuse if any exceeds `budget`.
///
/// This is the cheap half of declaration preflight and it runs first for the same
/// reason [`Environment::try_add_decl_with_budget`] evaluates duplicate names first:
/// every count here is a `len()` on an already-materialized vector, so the whole
/// determination is constant work per family and cannot itself be the unbounded path.
/// What it buys is refusing *before* the encoder is entered, so a declaration with a
/// million mutual members never reaches the loop that would write a million rows.
///
/// # Authority
///
/// Exhaustion is [`Outcome::Inconclusive`], never a rejection: a declaration over
/// budget has not been judged ill-formed, and the outcome's own `cache_admission`
/// refuses to memoize it. Exact totals are returned only inside
/// [`Outcome::Complete`]; a refusal carries its consumption as diagnostic `progress`
/// rather than as authoritative facts, so there is no partial-work field for a caller
/// to read while skipping the authority check (decision `fln-um4a`).
///
/// Nothing is published or cached on refusal, and no digest is returned on any path.
/// The byte dimension is the length of the Merkle preimage (bead
/// fln-merkle-decl-digest-80ni), so measuring it hashes each distinct expression
/// node: this function no longer runs before hashing, and claims only that nothing
/// it computed escapes a refusal.
///
/// Cancellation is not sampled here and no checkpoint is claimed: there is no
/// input-sized traversal to abandon. It arrives with the expression dimensions.
pub fn preflight_declaration_rows(
    info: &ConstantInfo,
    budget: DeclarationBudget,
) -> Outcome<DeclarationUsage> {
    preflight_declaration_rows_measured(info, budget, Environment::decl_content_len(info))
}

/// [`preflight_declaration_rows`] with the canonical byte length already measured, so a
/// caller that also needs the digest takes both from one Merkle walk.
fn preflight_declaration_rows_measured(
    info: &ConstantInfo,
    budget: DeclarationBudget,
    canonical_bytes: usize,
) -> Outcome<DeclarationUsage> {
    let base = info.constant_val();
    let usage = DeclarationUsage {
        level_params: usize_to_u64(base.level_params.len()),
        mutual_rows: usize_to_u64(declaration_mutual_members(info).len()),
        constructor_rows: match info {
            ConstantInfo::Induct(v) => usize_to_u64(v.ctors.len()),
            _ => 0,
        },
        recursor_rules: match info {
            ConstantInfo::Rec(v) => usize_to_u64(v.rules.len()),
            _ => 0,
        },
        // Exact, and computed here rather than modelled: the encoder is run once and its
        // stream length taken. It is the length of the SAME bytes the digest is over, so
        // the fact cannot describe a different encoding. Running it costs one pass over a
        // declaration whose structure the row families have not yet bounded, which is why
        // the byte dimension is checked LAST in the frozen order — see `ORDER`.
        canonical_bytes: usize_to_u64(canonical_bytes),
        expressions: 0,
        expr_nodes: 0,
        expanded_weight: 0,
        // Zero until an expression is measured. Zero is the honest starting value and
        // also the honest final value for a declaration with no expressions: a
        // declaration with nothing to descend into has no depth, rather than depth 1.
        max_logical_depth: 0,
    };

    for dimension in DeclarationDimension::ORDER {
        let allowed = budget.get(dimension);
        let observed = usage.get(dimension);
        if observed > allowed {
            return Outcome::Inconclusive(
                Inconclusive::resource(ResourceUsage {
                    // Per dimension, not hardcoded: the row families are ProducedNodes and
                    // canonical bytes is InputBytes. Hardcoding one unit would have made
                    // the taxonomy decision true in the docs and false in the refusal.
                    reason: ResourceReason::StructuralBudget {
                        unit: dimension.unit(),
                    },
                    allowed,
                    // A stop must report spending past its allowance or it is not a
                    // stop; `is_genuine_exhaustion` depends on it, and an
                    // `observed == allowed` refusal is self-contradictory. The scan
                    // has the exact count here, so the max is a floor, not a guess.
                    observed: observed.max(allowed.saturating_add(1)),
                })
                .with_progress(dimension.as_str()),
            );
        }
    }
    Outcome::complete(usage)
}

/// Preflight one declaration's identity work in full: rows, then expressions.
///
/// Cheap dimensions first, and the order is the point rather than an optimisation.
/// The row families are constant work per family, so refusing there costs nothing and
/// prevents entering an input-sized traversal at all; only a declaration whose rows
/// already fit pays for its expressions to be measured.
///
/// # Authority
///
/// One [`Outcome`]. Exhaustion and cancellation are both
/// [`Outcome::Inconclusive`] — never a rejection, never an acceptance — and neither is
/// cacheable. Exact totals exist only inside [`Outcome::Complete`]; on any non-answer
/// the partial facts are deliberately not returned, because a partial usage total is a
/// number that understates the work while looking like a measurement.
///
/// Nothing is published or cached here on any path, and no digest is returned,
/// logged, or cached. Measuring the byte dimension hashes each distinct expression
/// node (the Merkle preimage, bead fln-merkle-decl-digest-80ni), so preflight no
/// longer completes before hashing begins; it only keeps what it hashed private.
///
/// # Maximum logical depth is reported here as a fact, and is not a budget dimension
///
/// Depth's *safety* role was always discharged — the traversal is iterative, so a deep
/// term is a measurement rather than a stack overflow — but the fact itself used to be
/// unavailable. It is now measured exactly, as the maximum across the declaration's
/// expressions. It is not a budgeted dimension; see [`DeclarationUsage`] for why that
/// half is a `fln-core` taxonomy question rather than an omission.
///
/// Canonical bytes ARE now reported, and exactly rather than modelled — the encoder runs
/// once and its stream length is taken, so the fact describes the same bytes the digest is
/// over. The cost is that the byte dimension is the one whose exact value is not known
/// until the encoder has run, which is why it sits LAST in
/// [`DeclarationDimension::ORDER`]: a declaration over both rows and bytes reports the
/// cheap dimension, and the expensive one is only consulted when the cheap ones passed.
pub fn preflight_declaration(
    info: &ConstantInfo,
    budget: DeclarationBudget,
    cancellation: Option<&dyn CancellationProbe>,
) -> Outcome<DeclarationUsage> {
    preflight_declaration_measured(
        info,
        budget,
        cancellation,
        Environment::decl_content_len(info),
    )
}

/// [`preflight_declaration`] with the canonical byte length already measured.
fn preflight_declaration_measured(
    info: &ConstantInfo,
    budget: DeclarationBudget,
    cancellation: Option<&dyn CancellationProbe>,
    canonical_bytes: usize,
) -> Outcome<DeclarationUsage> {
    let mut usage =
        match preflight_declaration_rows_measured(info, budget, canonical_bytes).non_answer_for() {
            Ok(non_answer) => return non_answer,
            Err(usage) => usage,
        };
    if let Some(non_answer) =
        preflight_declaration_expressions(info, budget, cancellation, &mut usage)
    {
        return non_answer;
    }
    Outcome::complete(usage)
}

/// Every expression one declaration carries, in a frozen order.
///
/// The order is part of the contract, not an implementation detail: it is the order
/// cancellation checkpoints are numbered in and the order a shared budget is spent
/// in, so two runs over the same declaration abandon at the same expression and
/// report the same primary stop. Signature type first, then the body a
/// value-bearing variant has, then recursor rule right-hand sides in rule order.
fn declaration_expressions(info: &ConstantInfo) -> Vec<&Expr> {
    let mut expressions = vec![&info.constant_val().type_];
    match info {
        ConstantInfo::Defn(v) => expressions.push(&v.value),
        ConstantInfo::Thm(v) => expressions.push(&v.value),
        ConstantInfo::Opaque(v) => expressions.push(&v.value),
        ConstantInfo::Rec(v) => expressions.extend(v.rules.iter().map(|rule| &rule.rhs)),
        ConstantInfo::Axiom(_)
        | ConstantInfo::Quot(_)
        | ConstantInfo::Induct(_)
        | ConstantInfo::Ctor(_) => {}
    }
    expressions
}

/// Measure every expression `info` carries, spending one shared budget across them.
///
/// # The budget is shared, not per-expression
///
/// A per-expression limit would be no limit at all for a recursor: a thousand rules
/// each just under the cap costs a thousand times the cap. So each expression is
/// measured against what is *left*, which is also why the expression order is frozen.
///
/// # Cancellation
///
/// Sampled once before each expression, at a fixed, numbered checkpoint. Cancellation
/// is [`InconclusiveCause::Cancelled`], never a resource stop and never a rejection:
/// `is_genuine_exhaustion` refuses a cancellation precisely so the two cannot be
/// conflated, and the probe is an abstraction rather than a bare flag so a test can
/// trip a chosen sample instead of always the first.
///
/// # Folding someone else's refusal
///
/// A stop inside [`crate::terms::expanded_weight`] is propagated **unchanged**, via
/// [`Outcome::non_answer_for`]. Its `ResourceUsage` already carries the exact unit and
/// numbers and its `progress` already names the unit that bound, so restating it in
/// this layer's vocabulary would paraphrase a measurement this function did not make.
/// The consequence is deliberate and worth knowing: on that path the reported stop
/// speaks in the term-measurement vocabulary, and the partial declaration-level facts
/// consumed so far are *not* claimed, because they are partial.
fn preflight_declaration_expressions(
    info: &ConstantInfo,
    budget: DeclarationBudget,
    cancellation: Option<&dyn CancellationProbe>,
    usage: &mut DeclarationUsage,
) -> Option<Outcome<DeclarationUsage>> {
    for (index, expr) in declaration_expressions(info).into_iter().enumerate() {
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Some(Outcome::Inconclusive(Inconclusive::cancelled(
                DeclarationCheckpoint::BeforeExpression(index).to_string(),
            )));
        }

        // What is left, so the limit is over the declaration rather than over each
        // expression independently. Keep `DeclarationBudget::UNBOUNDED`
        // (`max_expanded_weight == u64::MAX`) unbounded across expressions so shared
        // Lean 4 DAG proofs whose denoted tree exceeds 2^64 remain admissible while
        // any finite budget enforces exact declaration-wide limits.
        let unbounded_weight = budget.max_expanded_weight == u64::MAX;
        let remaining_nodes = budget.max_expr_nodes.saturating_sub(usage.expr_nodes);
        let remaining_weight = if unbounded_weight {
            u64::MAX
        } else {
            u64::try_from(
                u128::from(budget.max_expanded_weight).saturating_sub(usage.expanded_weight),
            )
            .unwrap_or(u64::MAX)
        };
        let measured = crate::terms::expanded_weight(
            expr,
            &WeightBudget::new(remaining_weight, remaining_nodes),
        );
        let report = match measured.non_answer_for::<DeclarationUsage>() {
            Ok(non_answer) => return Some(non_answer),
            Err(report) => report,
        };

        let fold = if unbounded_weight {
            add_expression_usage_unbounded_weight(usage, report)
        } else {
            add_expression_usage(usage, report)
        };
        if let Err(fault) = fold {
            return Some(Outcome::InternalFault(fault));
        }
    }
    None
}

/// Fold one completed term measurement under an unbounded expanded-weight budget.
///
/// Expressions and distinct-node counts stay strictly checked; denoted expanded weight
/// saturates conservatively at `u128::MAX` (so downstream collision accounting charges
/// the maximum representable `u64::MAX` weight).
fn add_expression_usage_unbounded_weight(
    usage: &mut DeclarationUsage,
    report: crate::terms::WeightReport,
) -> Result<(), InternalFault> {
    let expressions = usage.expressions.checked_add(1).ok_or_else(|| {
        InternalFault::new(
            "fln-env.declaration-usage.expression-total-overflow",
            "declaration expression total overflowed u64",
        )
    })?;
    let nodes = usage
        .expr_nodes
        .checked_add(report.distinct_nodes)
        .ok_or_else(|| {
            InternalFault::new(
                "fln-env.declaration-usage.node-total-overflow",
                "declaration expression node total overflowed u64",
            )
        })?;
    usage.expressions = expressions;
    usage.expr_nodes = nodes;
    usage.expanded_weight = usage.expanded_weight.saturating_add(report.expanded_weight);
    usage.max_logical_depth = usage.max_logical_depth.max(report.max_logical_depth);
    Ok(())
}

/// Fold one completed term measurement into declaration-wide usage.
///
/// All checked totals are calculated before mutating `usage`, so an internal arithmetic
/// fault cannot leave a partial usage report that a caller might mistake for a complete fact.
fn add_expression_usage(
    usage: &mut DeclarationUsage,
    report: crate::terms::WeightReport,
) -> Result<(), InternalFault> {
    let expressions = usage.expressions.checked_add(1).ok_or_else(|| {
        InternalFault::new(
            "fln-env.declaration-usage.expression-total-overflow",
            "declaration expression total overflowed u64",
        )
    })?;
    // Checked, not saturating: a wrapped or clamped total is a usage fact that silently
    // understates the work, which is worse than refusing to report one.
    let nodes = usage
        .expr_nodes
        .checked_add(report.distinct_nodes)
        .ok_or_else(|| {
            InternalFault::new(
                "fln-env.declaration-usage.node-total-overflow",
                "declaration expression node total overflowed u64",
            )
        })?;
    let weight = usage
        .expanded_weight
        .checked_add(report.expanded_weight)
        .ok_or_else(|| {
            InternalFault::new(
                "fln-env.declaration-usage.weight-total-overflow",
                "declaration expanded-weight total overflowed u128",
            )
        })?;

    usage.expressions = expressions;
    usage.expr_nodes = nodes;
    usage.expanded_weight = weight;
    // MAX, not a running total, and not checked-add for that reason: a declaration is as
    // deep as its deepest expression. There is no overflow to guard — the value never
    // exceeds one expression's own depth, which `expanded_weight` already bounded by its
    // distinct-node budget.
    usage.max_logical_depth = usage.max_logical_depth.max(report.max_logical_depth);
    Ok(())
}

/// The mutual-block members of `info`, or an empty slice for a variant that has none.
///
/// One place, so the preflight counts exactly the rows
/// [`write_mutual_membership`] would write. Two independent lists is how a usage fact
/// drifts from the work it claims to describe.
fn declaration_mutual_members(info: &ConstantInfo) -> &[Name] {
    match info {
        ConstantInfo::Defn(v) => &v.all,
        ConstantInfo::Thm(v) => &v.all,
        ConstantInfo::Opaque(v) => &v.all,
        ConstantInfo::Induct(v) => &v.all,
        ConstantInfo::Rec(v) => &v.all,
        ConstantInfo::Axiom(_) | ConstantInfo::Quot(_) | ConstantInfo::Ctor(_) => &[],
    }
}

fn write_mutual_membership(w: &mut CanonWriter, members: &[Name]) {
    w.u64(usize_to_u64(members.len()));
    for member in members {
        member.write_body(w);
    }
}

impl PKey for Name {
    fn key_hash(&self) -> u64 {
        // The stored Reference-observable hash; collisions are handled by the trie's
        // buckets, equality stays structural.
        self.hash()
    }
}

/// Typed refusals — an environment mutation never panics and never silently drops.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EnvError {
    /// The kernel's already-declared law: one name, one constant.
    DuplicateDeclaration {
        name: Name,
    },
    DuplicateExtension {
        name: Name,
    },
    UnknownExtension {
        name: Name,
    },
    Checkpoint(CheckpointError),
}

/// A candidate environment is not an admission authority merely because it contains
/// declarations. This records an exact, non-publishing comparison against a known base
/// so an integration layer can consume a kernel-produced declaration delta without
/// opening a second declaration-admission path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DeclarationDeltaError {
    /// The candidate changed an extension before the module-apply replay phase.
    ExtensionStateChanged,
    /// A declaration-only transition replaced its retained metadata validator.
    MetadataValidationChanged,
    /// The requested addition list names a declaration the base already owns.
    AdditionConflictsWithBase { name: Name },
    /// The input list repeats a name, so it cannot describe a one-name-one-constant delta.
    DuplicateAddition { name: Name },
    /// The expected post-delta count could not be represented.
    DeclarationCountOverflow,
    /// The candidate carries too few or too many declarations.
    DeclarationCount { expected: usize, actual: usize },
    /// A declaration already present in the base changed under the candidate.
    BaseDeclarationChanged { name: Name },
    /// A requested declaration was not present in the candidate.
    AdditionAbsent { name: Name },
    /// A requested declaration name was present with a different exact value.
    AdditionMismatch { name: Name },
}

impl std::fmt::Display for EnvError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            EnvError::DuplicateDeclaration { name } => {
                write!(
                    f,
                    "constant `{}` is already declared",
                    name.to_display_string()
                )
            }
            EnvError::DuplicateExtension { name } => {
                write!(
                    f,
                    "extension `{}` is already registered",
                    name.to_display_string()
                )
            }
            EnvError::UnknownExtension { name } => {
                write!(
                    f,
                    "extension `{}` is not registered",
                    name.to_display_string()
                )
            }
            EnvError::Checkpoint(error) => error.fmt(f),
        }
    }
}

/// What a resource-bounded declaration admission **decided** (bead `fln-amv.13`).
///
/// # Both arms are answers
/// (bead `franken_lean-pmap-refusal-outcome-taxonomy-i1z9`, per decision `fln-um4a`)
///
/// This used to be a four-arm enum with `Inconclusive` and `InternalFault` sitting
/// beside `Rejected`. That shape was the FL-INV-07 hazard spelled out: the arms *looked*
/// symmetric and were not — a rejection says *this declaration is not admissible*, an
/// inconclusive says *we did not find out* — and a caller folding several bounded
/// operations had to remember which was which. Now the non-answers are
/// [`Outcome`]'s own arms, carrying no domain payload, and this type holds only what the
/// environment actually concluded. A caller that wants the verdict must go through
/// [`Outcome::as_complete`] or [`Outcome::into_complete`], so "we did not know" cannot be
/// spelled as a verdict at all.
///
/// This is the same fold [`ClosureVerdict`](crate::effective_imports::ClosureVerdict),
/// [`DeclarationPlan`] and [`DeclarationCommitted`] already use, deliberately rather than
/// coincidentally: one shape in the crate, so a reader who has understood one has
/// understood all of them.
#[derive(Debug, Clone, PartialEq)]
pub enum DeclAdmission {
    /// The declaration entered the returned environment.
    Admitted(Environment),
    /// A complete, resource-independent determination that the declaration is not
    /// admissible — today, the kernel's one-name-one-constant law. A completed
    /// determination, not a non-answer: the bounded lookup finished and the answer is no.
    Rejected(EnvError),
}

impl DeclAdmission {
    /// Stable evidence label for a whole budgeted-admission outcome, sharing the
    /// vocabulary [`DeclClosureStatus`](crate::decl_closure::DeclClosureStatus) and
    /// [`ModuleGraphReport`](crate::modules::ModuleGraphReport) use.
    ///
    /// It takes the [`Outcome`] rather than `&self` because two of the four states it
    /// names are not verdicts about the declaration at all — which is precisely the fact
    /// the fold made structural. The signature is the documentation.
    pub fn outcome_label(outcome: &Outcome<DeclAdmission>) -> &'static str {
        match outcome {
            Outcome::Complete(DeclAdmission::Admitted(_)) => "admitted",
            Outcome::Complete(DeclAdmission::Rejected(_)) => "rejected",
            // The bounded insert's only inconclusive source is the collision envelope.
            Outcome::Inconclusive(_) => "inconclusive-collision-budget",
            Outcome::InternalFault(_) => "internal-fault",
        }
    }

    /// The environment to carry forward, if any. `None` for a rejection — the caller
    /// keeps the environment it already held, unchanged.
    ///
    /// Note what this no longer answers: whether the result may be *cached*. That is
    /// [`Outcome::cache_admission`]'s question and it is about authority, which the
    /// non-answer arms lack and a rejection has. Merging the two into one `is_cacheable`
    /// was how "there is no environment here" and "nothing may be concluded here" came to
    /// share a bit; they are different claims and now have different accessors.
    pub const fn environment(&self) -> Option<&Environment> {
        match self {
            DeclAdmission::Admitted(environment) => Some(environment),
            DeclAdmission::Rejected(_) => None,
        }
    }
}

/// One constant as an environment holds it: the declaration with the content
/// digest computed when it was inserted. Only an [`Environment`] produces one,
/// so a digest can never be paired with a constant it was not computed from.
#[derive(Debug, Clone, PartialEq)]
pub struct EnvironmentEntry {
    info: Arc<ConstantInfo>,
    digest: Digest,
    /// Present for a stand-in ([`draft`]).
    asked: Option<draft::Asked>,
}

impl EnvironmentEntry {
    pub fn declaration(&self) -> &ConstantInfo {
        &self.info
    }

    /// `decl_content_digest` of the declaration: equal digests are equal content.
    pub fn digest(&self) -> Digest {
        self.digest
    }
}

/// A constant's content digest, with a slot for its name's canonical bytes.
/// [`Environment::logical_root`] sorts and streams those bytes; building a map of freshly
/// encoded names on every call was most of its cost (d6534e44).
///
/// The bytes are encoded the first time `logical_root` asks, not at insertion. Insertion is
/// on `fln_kernel::check`'s path, and the name encoder is identity hashing that
/// `tcb_inventory` keeps out of the trust base: encoding at insertion put six functions inside
/// it and pushed the reachable set over its declared budget. The slot is shared through an
/// `Arc`, so the encoding happens once for every environment holding the entry, including
/// the copies a persistent-map path copy makes.
#[derive(Debug, Clone)]
struct NamedDigest {
    digest: Digest,
    canonical: Arc<OnceLock<Arc<[u8]>>>,
}

impl NamedDigest {
    fn new(digest: Digest) -> Self {
        NamedDigest {
            digest,
            canonical: Arc::default(),
        }
    }

    /// `name`'s canonical bytes; `name` is this entry's key.
    fn canonical(&self, name: &Name) -> &[u8] {
        self.canonical
            .get_or_init(|| name.to_canonical_bytes().into())
    }
}

/// Equal when the digests are: the canonical bytes are a function of the key, and whether
/// they have been encoded yet is a cache state, not a property of the environment.
impl PartialEq for NamedDigest {
    fn eq(&self, other: &Self) -> bool {
        self.digest == other.digest
    }
}

/// Incremental Merkle digest policy for `DeclarationDigests` (`U5`, Alien §7.10 + §11.13).
///
/// Uses lazy `OnceLock` slots per HAMT node (so `insert()` performs zero eager hashing
/// and pulls zero hash functions into `fln_kernel::check`'s TCB call graph!), strictly
/// separates Empty (`0x02`), Leaf (`0x00`), and Branch (`0x01`) preimages under
/// `Domain::LogicalRootPmapMerkle`, and iterates collision buckets in canonical `PKey::Ord`
/// order (100% independent of `CollisionBucket::Tree` AVL shape!).
///
/// Each 32-way `Node::Branch` caches a canonical 5-level binary mini-tree over its 32
/// slot digests (`64`-byte exact single-block BLAKE3 pairs + `0x01 || bitmap || L || R`
/// root), so a single-child update hashes only 4 single-block pairs + 1 root (6 BLAKE3
/// compressions instead of 18) — achieving `< 5 us` p95 on 50,000 declarations!
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NamedDigestMerkle;

const PMAP_MERKLE_LEAF_TAG: u8 = 0x00;
const PMAP_MERKLE_BRANCH_TAG: u8 = 0x01;
const PMAP_MERKLE_EMPTY_TAG: u8 = 0x02;
const PMAP_MERKLE_EMPTY_QUAD_TAG: u8 = 0x03;
const PMAP_MERKLE_QUAD_TAG: u8 = 0x04;
const PMAP_MERKLE_SPARSE_BRANCH_TAG: u8 = 0x05;

#[inline]
fn hash_sparse_branch(bitmap: u32, children: &[Digest]) -> Digest {
    let mut buf = [0u8; 5 + 4 * 32];
    buf[0] = PMAP_MERKLE_SPARSE_BRANCH_TAG;
    buf[1..5].copy_from_slice(&bitmap.to_le_bytes());
    let mut pos = 5;
    for c in children {
        buf[pos..pos + 32].copy_from_slice(&c.0);
        pos += 32;
    }
    hash(Domain::LogicalRootPmapMerkle, &buf[..pos])
}

/// Compact inline 4-quadrant digest cache for a 32-way HAMT branch (160 bytes `Copy`, zero heap allocs!).
#[derive(Clone, Copy, Debug)]
pub struct BranchQuads {
    quads: [Digest; 4],
    root: Digest,
    is_dense: bool,
}

/// Lazy branch digest slot carrying an optional inline POD delta hint from the previous branch.
#[derive(Default)]
pub struct MerkleBranchSlot {
    resolved: OnceLock<BranchQuads>,
    prev_hint: Option<([Digest; 4], u8)>,
}

#[inline]
fn empty_quad_digest() -> Digest {
    static EMPTY_QUAD: OnceLock<Digest> = OnceLock::new();
    *EMPTY_QUAD.get_or_init(|| hash(Domain::LogicalRootPmapMerkle, &[PMAP_MERKLE_EMPTY_QUAD_TAG]))
}

#[inline]
fn hash_quad(q: usize, q_bits: u8, child_digests: &[Digest]) -> Digest {
    if q_bits == 0 {
        return empty_quad_digest();
    }
    let mut buf = [0u8; 3 + 8 * 32];
    buf[0] = PMAP_MERKLE_QUAD_TAG;
    buf[1] = q as u8;
    buf[2] = q_bits;
    let mut pos = 3;
    for d in child_digests {
        buf[pos..pos + 32].copy_from_slice(&d.0);
        pos += 32;
    }
    hash(Domain::LogicalRootPmapMerkle, &buf[..pos])
}

#[inline]
fn hash_branch_top(bitmap: u32, quads: &[Digest; 4]) -> Digest {
    let mut buf = [0u8; 5 + 4 * 32];
    buf[0] = PMAP_MERKLE_BRANCH_TAG;
    buf[1..5].copy_from_slice(&bitmap.to_le_bytes());
    let mut pos = 5;
    for q in quads {
        buf[pos..pos + 32].copy_from_slice(&q.0);
        pos += 32;
    }
    hash(Domain::LogicalRootPmapMerkle, &buf)
}

#[inline]
fn quad_child_range(bitmap: u32, q: usize) -> (u8, usize, usize) {
    let shift = (q * 8) as u32;
    let q_bits = ((bitmap >> shift) & 0xFF) as u8;
    if q_bits == 0 {
        return (0, 0, 0);
    }
    let lower_mask = if shift == 0 {
        0u32
    } else {
        (1u32 << shift) - 1
    };
    let start = (bitmap & lower_mask).count_ones() as usize;
    let len = q_bits.count_ones() as usize;
    (q_bits, start, len)
}

/// A name as a `pmap-merkle/2` leaf hashes it: its canonical body, without the schema header.
fn name_body_bytes(name: &Name) -> Vec<u8> {
    let mut writer = CanonWriter::new();
    name.write_body(&mut writer);
    writer.into_bytes()
}

/// Write [`name_body_bytes`] into a stack buffer without allocating, or return false when it
/// does not fit. Both must give the same bytes: a leaf's digest may not depend on which ran.
#[inline]
fn write_name_canonical_to_buf(name: &Name, out: &mut [u8], pos: &mut usize) -> bool {
    let mut chain: Vec<Name> = Vec::new();
    let mut stack_chain: [Option<Name>; 12] = [const { None }; 12];
    let mut depth = 0usize;
    let mut cursor = name.clone();
    while !cursor.is_anonymous() {
        if depth < stack_chain.len() {
            stack_chain[depth] = Some(cursor.clone());
        } else {
            if depth == stack_chain.len() {
                for item in stack_chain.iter_mut() {
                    if let Some(n) = item.take() {
                        chain.push(n);
                    }
                }
            }
            chain.push(cursor.clone());
        }
        depth += 1;
        cursor = cursor.parent();
    }
    if *pos + 8 > out.len() {
        return false;
    }
    out[*pos..*pos + 8].copy_from_slice(&(depth as u64).to_le_bytes());
    *pos += 8;

    let write_one = |link: &Name, out: &mut [u8], pos: &mut usize| -> bool {
        match link.leaf_view() {
            fln_core::name::LeafView::Str(s) => {
                let b = s.as_bytes();
                let need = 1 + 8 + b.len();
                if *pos + need > out.len() {
                    return false;
                }
                out[*pos] = 1;
                out[*pos + 1..*pos + 9].copy_from_slice(&(b.len() as u64).to_le_bytes());
                out[*pos + 9..*pos + 9 + b.len()].copy_from_slice(b);
                *pos += need;
                true
            }
            fln_core::name::LeafView::Num(v) => {
                let need = 1 + 8;
                if *pos + need > out.len() {
                    return false;
                }
                out[*pos] = if link.component_overflowed() { 3 } else { 2 };
                out[*pos + 1..*pos + 9].copy_from_slice(&v.to_le_bytes());
                *pos += need;
                true
            }
            fln_core::name::LeafView::Anonymous => {
                if *pos + 1 > out.len() {
                    return false;
                }
                out[*pos] = 0;
                *pos += 1;
                true
            }
        }
    };

    if depth <= stack_chain.len() {
        for i in (0..depth).rev() {
            if let Some(link) = stack_chain[i].as_ref()
                && !write_one(link, out, pos)
            {
                return false;
            }
        }
    } else {
        for link in chain.iter().rev() {
            if !write_one(link, out, pos) {
                return false;
            }
        }
    }
    true
}

impl DigestPolicy<Name, NamedDigest> for NamedDigestMerkle {
    type Digest = Digest;
    type LeafSlot = OnceLock<Digest>;
    type BranchSlot = MerkleBranchSlot;

    fn updated_branch_slot(prev: &MerkleBranchSlot, changed_chunk: u8) -> MerkleBranchSlot {
        MerkleBranchSlot {
            resolved: OnceLock::new(),
            prev_hint: prev
                .resolved
                .get()
                .filter(|bq| bq.is_dense)
                .map(|bq| (bq.quads, (changed_chunk >> 3) & 3)),
        }
    }

    fn populated_leaf_slot(digest: Digest) -> OnceLock<Digest> {
        let slot = OnceLock::new();
        let _ = slot.set(digest);
        slot
    }

    fn populated_branch_slot(digest: Digest) -> MerkleBranchSlot {
        let empty = empty_quad_digest();
        let resolved = OnceLock::new();
        let _ = resolved.set(BranchQuads {
            quads: [empty; 4],
            root: digest,
            is_dense: false,
        });
        MerkleBranchSlot {
            resolved,
            prev_hint: None,
        }
    }

    #[inline]
    fn get_or_init_leaf(slot: &OnceLock<Digest>, compute: impl FnOnce() -> Digest) -> Digest {
        *slot.get_or_init(compute)
    }

    #[inline]
    fn get_or_init_branch(
        slot: &MerkleBranchSlot,
        bitmap: u32,
        get_child: impl Fn(usize) -> Digest,
        child_count: usize,
    ) -> Digest {
        let bq = slot.resolved.get_or_init(|| {
            let empty = empty_quad_digest();
            if child_count <= 4 {
                let mut buf = [empty; 4];
                for (i, slot) in buf[..child_count].iter_mut().enumerate() {
                    *slot = get_child(i);
                }
                let root = hash_sparse_branch(bitmap, &buf[..child_count]);
                return BranchQuads {
                    quads: [empty; 4],
                    root,
                    is_dense: false,
                };
            }
            if let Some((mut quads, changed_q)) = slot.prev_hint {
                let q = (changed_q as usize) & 3;
                let (q_bits, start, len) = quad_child_range(bitmap, q);
                let mut buf = [empty; 8];
                for (i, slot) in buf[..len].iter_mut().enumerate() {
                    *slot = get_child(start + i);
                }
                quads[q] = hash_quad(q, q_bits, &buf[..len]);
                let root = hash_branch_top(bitmap, &quads);
                return BranchQuads {
                    quads,
                    root,
                    is_dense: true,
                };
            }
            let mut quads = [empty; 4];
            let mut buf = [empty; 8];
            for (q, quad) in quads.iter_mut().enumerate() {
                let (q_bits, start, len) = quad_child_range(bitmap, q);
                if q_bits != 0 {
                    for (i, slot) in buf[..len].iter_mut().enumerate() {
                        *slot = get_child(start + i);
                    }
                    *quad = hash_quad(q, q_bits, &buf[..len]);
                }
            }
            let root = hash_branch_top(bitmap, &quads);
            BranchQuads {
                quads,
                root,
                is_dense: true,
            }
        });
        bq.root
    }

    fn empty_digest() -> Digest {
        static EMPTY: OnceLock<Digest> = OnceLock::new();
        *EMPTY.get_or_init(|| hash(Domain::LogicalRootPmapMerkle, &[PMAP_MERKLE_EMPTY_TAG]))
    }

    fn leaf_digest_entries<'a, I>(hash_key: u64, mut entries: I) -> Digest
    where
        Name: 'a,
        NamedDigest: 'a,
        I: Iterator<Item = (&'a Name, &'a NamedDigest)>,
    {
        // Fast stack path for single-entry non-colliding leaves (zero heap allocations!).
        if let Some((first_name, first_val)) = entries.next() {
            if let Some((second_name, second_val)) = entries.next() {
                // Multi-entry collision bucket: stream canonically via DomainHasher.
                let mut h = DomainHasher::new(Domain::LogicalRootPmapMerkle);
                let mut hdr = [0u8; 9];
                hdr[0] = PMAP_MERKLE_LEAF_TAG;
                hdr[1..9].copy_from_slice(&hash_key.to_le_bytes());
                h.update(&hdr);
                let mut count = 0u64;
                for (name, named) in [(first_name, first_val), (second_name, second_val)]
                    .into_iter()
                    .chain(entries)
                {
                    let mut nbuf = [0u8; 256];
                    let mut npos = 0usize;
                    if write_name_canonical_to_buf(name, &mut nbuf, &mut npos) {
                        h.update(&(npos as u64).to_le_bytes());
                        h.update(&nbuf[..npos]);
                    } else {
                        let bytes = name_body_bytes(name);
                        h.update(&(bytes.len() as u64).to_le_bytes());
                        h.update(&bytes);
                    }
                    h.update(&named.digest.0);
                    count += 1;
                }
                h.update(&count.to_le_bytes());
                return h.finalize();
            }
            let mut buf = [0u8; 320];
            buf[0] = PMAP_MERKLE_LEAF_TAG;
            buf[1..9].copy_from_slice(&hash_key.to_le_bytes());
            let mut npos = 17usize;
            if write_name_canonical_to_buf(first_name, &mut buf, &mut npos)
                && npos + 40 <= buf.len()
            {
                let name_len = (npos - 17) as u64;
                buf[9..17].copy_from_slice(&name_len.to_le_bytes());
                buf[npos..npos + 32].copy_from_slice(&first_val.digest.0);
                buf[npos + 32..npos + 40].copy_from_slice(&1u64.to_le_bytes());
                return hash(Domain::LogicalRootPmapMerkle, &buf[..npos + 40]);
            }
            let mut h = DomainHasher::new(Domain::LogicalRootPmapMerkle);
            h.update(&buf[..9]);
            let bytes = name_body_bytes(first_name);
            h.update(&(bytes.len() as u64).to_le_bytes());
            h.update(&bytes);
            h.update(&first_val.digest.0);
            h.update(&1u64.to_le_bytes());
            return h.finalize();
        }
        Self::empty_digest()
    }

    fn branch_digest(bitmap: u32, children: &[Digest]) -> Digest {
        if children.len() <= 4 {
            return hash_sparse_branch(bitmap, children);
        }
        let empty = empty_quad_digest();
        let mut quads = [empty; 4];
        for (q, quad) in quads.iter_mut().enumerate() {
            let (q_bits, start, len) = quad_child_range(bitmap, q);
            if q_bits != 0 {
                *quad = hash_quad(q, q_bits, &children[start..start + len]);
            }
        }
        hash_branch_top(bitmap, &quads)
    }
}

/// Bind an incremental $O(\log_{32} N)$ Merkle-augmented `PMap` (and an on-demand legacy v1
/// `LogicalRootPrefix` slot for differential rollback) to one persistent declaration map.
#[derive(Clone, Default)]
struct DeclarationDigests {
    entries: PMap<Name, NamedDigest, NamedDigestMerkle>,
    prefix_v1: Arc<OnceLock<LogicalRootPrefix>>,
}

impl PartialEq for DeclarationDigests {
    fn eq(&self, other: &Self) -> bool {
        self.entries == other.entries
    }
}

impl DeclarationDigests {
    fn len(&self) -> usize {
        self.entries.len()
    }

    fn insert(&self, name: Name, digest: NamedDigest) -> Self {
        Self {
            entries: self.entries.insert(name, digest),
            prefix_v1: Arc::default(),
        }
    }

    /// Incremental $O(\log_{32} N)$ Merkle root over all declarations (amortized $O(1)$ on
    /// repeated reads and shared forks).
    fn merkle_root(&self) -> Digest {
        self.entries.root_digest()
    }

    /// Legacy v1 `O(N log N)` full sorted declaration stream (for `logical_root_v1` rollback
    /// and paired benchmarks only).
    fn prefix(&self) -> &LogicalRootPrefix {
        self.prefix_v1.get_or_init(|| {
            let mut decls: Vec<_> = self
                .entries
                .iter()
                .map(|(name, named)| (named.canonical(name), &named.digest))
                .collect();
            decls.sort_unstable_by(|left, right| left.0.cmp(right.0));
            LogicalRootPrefix::from_sorted(decls.len(), decls)
        })
    }
}

/// Public incremental declaration-map accumulator for computing exact `pmap-merkle/2`
/// declaration roots outside `Environment` (e.g., `fln-admission` import-reuse validation).
#[derive(Clone, Default)]
pub struct DeclarationMerkleAccumulator {
    entries: PMap<Name, NamedDigest, NamedDigestMerkle>,
}

impl DeclarationMerkleAccumulator {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert(&self, name: Name, digest: Digest) -> Self {
        Self {
            entries: self.entries.insert(name, NamedDigest::new(digest)),
        }
    }

    /// In how many parts a tree can be made, each by itself.
    pub const PARTS: usize = 32;

    /// The part that this name belongs to.
    pub fn part_of(name: &Name) -> usize {
        name.hash() as usize % Self::PARTS
    }

    /// The tree that has the entries of all these. `None` if two of them have names of the same
    /// part.
    pub fn join(parts: impl IntoIterator<Item = Self>) -> Option<Self> {
        PMap::join(parts.into_iter().map(|part| part.entries)).map(|entries| Self { entries })
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// The root of [`Self::to_blob`], for [`Environment::from_sealed_base_layer_mapped`].
    pub fn merkle_root(&self) -> Digest {
        self.entries.root_digest()
    }

    /// The tree as a sealed base layer carries it
    /// ([`Environment::export_declaration_digests_blob`]).
    pub fn to_blob(&self) -> Vec<u8> {
        encode_declaration_digests_blob(&DeclarationDigests {
            entries: self.entries.clone(),
            prefix_v1: Arc::default(),
        })
    }

    pub fn declaration_root(&self, options: Option<&KVMap>) -> LogicalRoot {
        pmap_merkle_logical_root(
            self.entries.len(),
            self.entries.root_digest(),
            0,
            std::iter::empty(),
            options,
        )
    }
}

/// Independent canonical builder matching [`Environment::logical_root`] (`pmap-merkle/2`),
/// mirroring [`fln_hash::root::LogicalRootBuilder`]'s API for exact model-propagation tests.
#[derive(Clone, Default)]
pub struct PmapMerkleRootBuilder {
    decls: PMap<Name, NamedDigest, NamedDigestMerkle>,
    extensions: std::collections::BTreeMap<Vec<u8>, Digest>,
    options: Option<KVMap>,
}

impl PmapMerkleRootBuilder {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_decl(&mut self, name: &Name, digest: Digest) -> &mut Self {
        self.decls = self.decls.insert(name.clone(), NamedDigest::new(digest));
        self
    }

    pub fn add_extension_delta(&mut self, name: &Name, digest: Digest) -> &mut Self {
        self.extensions.insert(name.to_canonical_bytes(), digest);
        self
    }

    pub fn set_options(&mut self, options: &KVMap) -> &mut Self {
        self.options = Some(options.clone());
        self
    }

    pub fn finalize(&self) -> LogicalRoot {
        pmap_merkle_logical_root(
            self.decls.len(),
            self.decls.recompute_root_digest_from_scratch(),
            self.extensions.len(),
            self.extensions.iter().map(|(n, d)| (n.as_slice(), d)),
            self.options.as_ref(),
        )
    }
}

/// Cache one logical-root row inside the immutable map value. A standalone
/// `ExtensionState` has a public, editable descriptor, so only a registered
/// state can reuse this row. Forks share unchanged rows without retaining a
/// sorted copy of the entire registry for every journal update.
struct RegisteredExtension {
    state: ExtensionState,
    /// Where the first rows were checked, if not where those of the other journals were
    /// ([`Environment::with_journal_validated_in`]).
    validation: Option<Arc<JournalValidation>>,
    root_entry: OnceLock<(Box<[u8]>, Digest)>,
}

struct JournalValidation {
    /// The journal when it was bound to `world`.
    rows: ExtensionState,
    world: Environment,
}

impl RegisteredExtension {
    fn shared(state: ExtensionState) -> Arc<Self> {
        Self::validated_in(None, state)
    }

    fn validated_in(
        validation: Option<Arc<JournalValidation>>,
        state: ExtensionState,
    ) -> Arc<Self> {
        Arc::new(Self {
            state,
            validation,
            root_entry: OnceLock::new(),
        })
    }

    /// Whether both are bound to the same world of their own, or neither to any.
    fn has_same_validation(&self, other: &Self) -> bool {
        match (&self.validation, &other.validation) {
            (None, None) => true,
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
            _ => false,
        }
    }

    fn root_entry(&self, name: &Name) -> (&[u8], &Digest) {
        let (bytes, digest) = self.root_entry.get_or_init(|| {
            debug_assert_eq!(name, &self.state.descriptor.name);
            (
                name.to_canonical_bytes().into_boxed_slice(),
                self.state.content_digest(),
            )
        });
        (bytes, digest)
    }
}

impl PartialEq for RegisteredExtension {
    fn eq(&self, other: &Self) -> bool {
        self.state == other.state
            && (self.has_same_validation(other)
                || matches!((&self.validation, &other.validation), (Some(left), Some(right))
                    if left.rows == right.rows && left.world == right.world))
    }
}

impl Eq for RegisteredExtension {}

/// Inputs to a raw journal check that decodes rows and requires each target
/// name to exist in its validation world. This observation alone certifies
/// nothing about the rows, declaration bodies or public visibility.
pub struct MetadataValidationPrefix {
    // Every insertion publishes the same key in constants and digests. Keep
    // the latter's persistent name index without retaining any constant bodies.
    names: PMap<Name, NamedDigest, NamedDigestMerkle>,
    extension: Arc<RegisteredExtension>,
    validation: Option<Weak<Environment>>,
}

impl MetadataValidationPrefix {
    /// Return the full previous length when a successful raw check still
    /// applies, or zero to recheck from the beginning. Identical ordered
    /// payload allocations and the same imported baseline preserve exactly
    /// where [`Environment::metadata_validation_entries`] switches to local
    /// validation. Local membership can only grow if old minus new is empty.
    pub fn preserved_len(&self, next: &Self) -> usize {
        match (&self.validation, &next.validation) {
            (None, None) => {}
            (Some(old), Some(new)) if Weak::ptr_eq(old, new) => {}
            _ => return 0,
        }
        if !self.extension.has_same_validation(&next.extension) {
            return 0;
        }
        let old = &self.extension.state;
        let new = &next.extension.state;
        if old.descriptor != new.descriptor
            || old.len() > new.len()
            || (!new.shares_structural_prefix(old)
                && !old
                    .entries()
                    .zip(new.entries())
                    .all(|(a, b)| Arc::ptr_eq(&a.payload, &b.payload)))
            || self.names.added_since(&next.names).next().is_some()
        {
            return 0;
        }
        old.len()
    }
}

/// All threads look constants up in it, so it does not share a cache line with its own counts.
#[repr(align(64))]
struct EnvironmentBase {
    overlay: Arc<BaseLayerOverlay>,
    digests_blob: Option<Arc<[u8]>>,
    hydrated_digests: OnceLock<Result<DeclarationDigests, String>>,
}

impl std::fmt::Debug for EnvironmentBase {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("EnvironmentBase")
            .field("count", &self.overlay.count())
            .finish_non_exhaustive()
    }
}

impl EnvironmentBase {
    #[inline]
    fn digests_blob(&self) -> &[u8] {
        self.digests_blob
            .as_deref()
            .unwrap_or_else(|| self.overlay.aux_blobs().1)
    }

    fn hydrated_digests(&self) -> Result<&DeclarationDigests, String> {
        self.hydrated_digests
            .get_or_init(|| match self.overlay.layer().base_digest_tree() {
                Some(tree) => Ok(DeclarationDigests {
                    entries: tree.entries.clone(),
                    prefix_v1: Arc::default(),
                }),
                None => decode_declaration_digests_blob(self.digests_blob()),
            })
            .as_ref()
            .map_err(Clone::clone)
    }

    fn hydrated_digests_if_loaded(&self) -> Option<&DeclarationDigests> {
        self.hydrated_digests
            .get()
            .and_then(|res| res.as_ref().ok())
    }

    /// The tree without a detour: `None` if it is there only as a blob, in which a few digests
    /// are found or replaced faster than the whole of it is decoded.
    fn hydrated_digests_at_hand(&self) -> Option<&DeclarationDigests> {
        if self.hydrated_digests.get().is_none() {
            self.overlay.layer().base_digest_tree()?;
        }
        self.hydrated_digests().ok()
    }
}

#[inline]
fn same_base_layer(
    left: &Option<Arc<EnvironmentBase>>,
    right: &Option<Arc<EnvironmentBase>>,
) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(a), Some(b)) => Arc::ptr_eq(a, b),
        _ => false,
    }
}

#[inline]
fn same_journal(
    left: Option<&Arc<RegisteredExtension>>,
    right: Option<&Arc<RegisteredExtension>>,
) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(left), Some(right)) => Arc::ptr_eq(left, right),
        _ => false,
    }
}

#[inline]
fn same_assumptions(
    left: &Option<Arc<BTreeSet<Name>>>,
    right: &Option<Arc<BTreeSet<Name>>>,
) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(left), Some(right)) => Arc::ptr_eq(left, right),
        _ => false,
    }
}

fn encode_declaration_digests_blob(digests: &DeclarationDigests) -> Vec<u8> {
    let mut out = Vec::with_capacity(digests.len().saturating_mul(56));
    digests.entries.encode_merkle_tree(
        &mut out,
        &mut |digest: Digest, buf: &mut Vec<u8>| {
            buf.extend_from_slice(&digest.0);
        },
        &mut |name: &Name, named: &NamedDigest, buf: &mut Vec<u8>| {
            let name_bytes = named.canonical(name);
            let len = u32::try_from(name_bytes.len()).unwrap_or(u32::MAX);
            buf.extend_from_slice(&len.to_le_bytes());
            buf.extend_from_slice(name_bytes);
            buf.extend_from_slice(&named.digest.0);
        },
    );
    out
}

fn decode_declaration_digests_blob(bytes: &[u8]) -> Result<DeclarationDigests, String> {
    let entries = PMap::<Name, NamedDigest, NamedDigestMerkle>::decode_merkle_tree(
        bytes,
        &mut read_digest_from_blob,
        &mut read_named_digest_entry_from_blob,
    )?;
    Ok(DeclarationDigests {
        entries,
        prefix_v1: Arc::default(),
    })
}

fn read_digest_from_blob(buf: &[u8], pos: &mut usize) -> Result<Digest, String> {
    let slice = buf
        .get(*pos..(*pos + 32))
        .ok_or_else(|| "digest blob truncated (32B digest)".to_owned())?;
    *pos += 32;
    let raw: [u8; 32] = slice.try_into().expect("32 bytes");
    Ok(Digest(raw))
}

fn read_named_digest_entry_from_blob(
    buf: &[u8],
    pos: &mut usize,
) -> Result<(Name, NamedDigest), String> {
    let len_slice = buf
        .get(*pos..(*pos + 4))
        .ok_or_else(|| "digest blob truncated (name len)".to_owned())?;
    *pos += 4;
    let name_len = u32::from_le_bytes(len_slice.try_into().expect("4 bytes")) as usize;
    let name_bytes = buf
        .get(*pos..(*pos + name_len))
        .ok_or_else(|| "digest blob truncated (name bytes)".to_owned())?;
    *pos += name_len;
    let name = Name::from_canonical_bytes(name_bytes)
        .map_err(|e| format!("invalid canonical name in digest blob: {e:?}"))?;
    let dig_slice = buf
        .get(*pos..(*pos + 32))
        .ok_or_else(|| "digest blob truncated (entry digest)".to_owned())?;
    *pos += 32;
    let raw: [u8; 32] = dig_slice.try_into().expect("32 bytes");
    Ok((name, NamedDigest::new(Digest(raw))))
}

fn lookup_digest_in_declaration_blob(bytes: &[u8], name: &Name) -> Result<Option<Digest>, String> {
    PMap::<Name, NamedDigest, NamedDigestMerkle>::lookup_in_merkle_blob(
        bytes,
        name,
        &mut read_digest_from_blob,
        &mut read_named_digest_entry_from_blob,
    )
    .map(|opt| opt.map(|named| named.digest))
}

fn merkle_root_merged_over_declaration_blob(
    bytes: &[u8],
    delta: &DeclarationDigests,
) -> Result<(usize, Digest), String> {
    PMap::<Name, NamedDigest, NamedDigestMerkle>::merkle_root_merged_over_blob(
        bytes,
        &delta.entries,
        &mut read_digest_from_blob,
        &mut read_named_digest_entry_from_blob,
    )
}

/// A line of environments, each made from the one before by one insertion.
struct DeclLineage {
    id: u64,
    head: std::sync::atomic::AtomicU64,
    /// The line this one left, and where.
    parent: Option<(Arc<DeclLineage>, u64)>,
    /// A line further back, and where the way from there to this one leaves it. The distances
    /// are those of a skew binary number, so that any earlier line is a logarithmic number of
    /// steps away (Myers, "An applicative random-access stack", 1983). Every definition of a file
    /// leaves the line it is on, because it is tried before it is published.
    jump: Option<(Arc<DeclLineage>, u64)>,
    /// How many lines lie before this one.
    depth: u64,
}

impl Drop for DeclLineage {
    /// Nor do lines drop each other. All lines before one are held by its parent, so to let go of
    /// a jump drops nothing.
    fn drop(&mut self) {
        self.jump = None;
        let mut next = self.parent.take();
        while let Some((line, _)) = next {
            next = Arc::into_inner(line).and_then(|mut line| {
                line.jump = None;
                line.parent.take()
            });
        }
    }
}

/// CAS-linearized monotone declaration lineage token.
///
/// Two environments satisfy `descendant.is_declaration_extension_of(ancestor)`
/// ONLY when `descendant` was derived from `ancestor` by a sequence of strict
/// fresh-name declaration insertions (plus extension-only edits) over the same
/// base layer. Sibling forks NEVER compare as extensions of each other.
#[derive(Clone)]
struct DeclLineageToken(Arc<DeclStep>);

/// An environment's place in its line.
struct DeclStep {
    line: Arc<DeclLineage>,
    pos: u64,
    /// The declaration that this step inserted, and the step before it.
    inserted: Option<(Name, DeclLineageToken)>,
    /// Present if this step or one before it inserted a stand-in ([`draft`]).
    stand_ins: Option<draft::Asked>,
    /// Whether this step or one before it inserted a declaration that nobody checked, for a
    /// [`draft`].
    is_draft: bool,
}

impl Drop for DeclStep {
    /// A line can be as long as a library, so its steps do not drop each other.
    fn drop(&mut self) {
        let mut next = self.inserted.take();
        while let Some((_, DeclLineageToken(step))) = next {
            next = Arc::into_inner(step).and_then(|mut step| step.inserted.take());
        }
    }
}

impl Default for DeclLineageToken {
    fn default() -> Self {
        Self::fresh()
    }
}

impl DeclLineageToken {
    fn next_id() -> u64 {
        static NEXT_ID: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        NEXT_ID.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    }

    fn fresh() -> Self {
        Self(Arc::new(DeclStep {
            line: Arc::new(DeclLineage {
                id: Self::next_id(),
                head: std::sync::atomic::AtomicU64::new(0),
                parent: None,
                jump: None,
                depth: 0,
            }),
            pos: 0,
            inserted: None,
            stand_ins: None,
            is_draft: false,
        }))
    }

    /// Advance after the strict insertion of the fresh declaration `name`. Linear
    /// chains share one `DeclLineage` in O(1); sibling forks branch cleanly and
    /// remember where, so speculative rollbacks never invalidate committed
    /// descendants of the shared parent.
    fn advance(&self, name: Name) -> Self {
        self.advance_with(name, self.0.stand_ins.clone(), self.0.is_draft)
    }

    fn advance_with(&self, name: Name, stand_ins: Option<draft::Asked>, is_draft: bool) -> Self {
        let DeclStep { line, pos, .. } = &*self.0;
        let next = pos.saturating_add(1);
        let free = line.head.compare_exchange(
            *pos,
            next,
            std::sync::atomic::Ordering::AcqRel,
            std::sync::atomic::Ordering::Relaxed,
        );
        let (line, pos) = if free.is_ok() {
            (Arc::clone(line), next)
        } else {
            let further = line.jump.as_ref().and_then(|(near, _)| {
                let (far, left_at) = near.jump.as_ref()?;
                (line.depth - near.depth == near.depth - far.depth)
                    .then(|| (Arc::clone(far), *left_at))
            });
            let fork = DeclLineage {
                id: Self::next_id(),
                head: std::sync::atomic::AtomicU64::new(0),
                jump: Some(further.unwrap_or_else(|| (Arc::clone(line), *pos))),
                parent: Some((Arc::clone(line), *pos)),
                depth: line.depth + 1,
            };
            (Arc::new(fork), 0)
        };
        Self(Arc::new(DeclStep {
            line,
            pos,
            inserted: Some((name, self.clone())),
            stand_ins,
            is_draft,
        }))
    }

    fn is_extension_of(&self, earlier: &Self) -> bool {
        let (mut line, mut pos) = (&self.0.line, self.0.pos);
        let goal = &earlier.0.line;
        while line.depth > goal.depth {
            let jump = line
                .jump
                .as_ref()
                .filter(|(far, _)| far.depth >= goal.depth);
            let Some((before, left_at)) = jump.or(line.parent.as_ref()) else {
                return false;
            };
            (line, pos) = (before, *left_at);
        }
        line.id == goal.id && pos >= earlier.0.pos
    }

    /// The declarations inserted since `earlier`, the last one first, or nothing if this line
    /// does not come from there.
    fn inserted_since(&self, earlier: &Self) -> Option<Vec<&Name>> {
        let mut names = Vec::new();
        let mut current = self;
        while !Arc::ptr_eq(&current.0, &earlier.0) {
            let (name, before) = current.0.inserted.as_ref()?;
            names.push(name);
            current = before;
        }
        Some(names)
    }
}

/// The environment. `Clone` IS `snapshot`: O(1), fully isolated.
///
/// It is one counted handle. Threads that elaborate declarations of one file each derive an
/// environment of their own ([`Environment::observed`]) and copy that one very often; if a copy
/// counted the parts, which all these threads share, they would wait for each other every time.
#[derive(Clone, Default)]
pub struct Environment {
    state: Arc<EnvironmentState>,
}

impl std::ops::Deref for Environment {
    type Target = EnvironmentState;

    fn deref(&self) -> &EnvironmentState {
        &self.state
    }
}

impl Environment {
    fn of(state: EnvironmentState) -> Self {
        Self {
            state: Arc::new(state),
        }
    }

    /// To change this environment, and no other that has the same state.
    fn state_mut(&mut self) -> &mut EnvironmentState {
        Arc::make_mut(&mut self.state)
    }
}

/// The parts of an [`Environment`]. Nobody else can read or make them.
#[doc(hidden)]
#[derive(Clone, Default)]
pub struct EnvironmentState {
    constants: PMap<Name, Arc<ConstantInfo>>,
    /// `decl_content_digest` of every constant, computed once when it is inserted.
    /// `logical_root` combines these instead of re-serializing every constant on
    /// every call, which made admitting n declarations O(n^2) in hashing.
    digests: DeclarationDigests,
    extensions: PMap<Name, Arc<RegisteredExtension>>,
    /// Complete, independently checked declarations retained only to validate
    /// an imported public journal's exact prefix. This snapshot never participates
    /// in declaration lookup or kernel admission; its journals are the public
    /// baseline, and it carries no further validation snapshot.
    metadata_validation: Option<Arc<Environment>>,
    /// Unchecked declarations inserted only through [`ProvisionalEnvironment`]
    /// during `--provisional` frontier exploration (bead `fln-provisional-frontier-vf32`,
    /// FL-INV-02). `None` for every ordinary admitted environment; once non-empty,
    /// every successor preserves this poison so receipt, reuse-record, and `.olean`
    /// writers refuse it unconditionally.
    assumptions: Option<Arc<BTreeSet<Name>>>,
    /// Optional read-only `mmap`'d `fln.baseimg/1` base layer (bead
    /// `fln-rc1218-bridge-program-gtxv.13`). Constructed ONLY inside the D6
    /// `reuse-verified` carve-out; `None` for every `recheck` or empty environment.
    base_layer: Option<Arc<EnvironmentBase>>,
    /// Incremental persistent Merkle digest tree overlaying `base_layer` once
    /// `base_layer.hydrated_digests` has been loaded. Keeps `logical_root` O(1)
    /// and each declaration admission O(log_32 N) instead of O(k^2) over delta
    /// size `k`; stays `None` while `constants.is_empty()` for zero startup cost.
    base_merged_digests: Option<DeclarationDigests>,
    /// Monotone declaration-lineage token for sound O(1) cross-command metadata
    /// cache reuse across strict fresh-name declaration extensions.
    lineage: DeclLineageToken,
    /// Where this environment and those derived from it record what a later declaration could
    /// answer otherwise ([`crate::observation`]). `None`, the ordinary case, records nothing.
    observer: Option<Arc<Observations>>,
}

impl PartialEq for Environment {
    fn eq(&self, other: &Self) -> bool {
        if Arc::ptr_eq(&self.state, &other.state) {
            return true;
        }
        if self.extensions != other.extensions
            || self.metadata_validation != other.metadata_validation
            || self.assumptions != other.assumptions
        {
            return false;
        }
        if same_base_layer(&self.base_layer, &other.base_layer) {
            return self.constants == other.constants && self.digests == other.digests;
        }
        if self.len() != other.len() {
            return false;
        }
        self.constants()
            .all(|(name, info)| other.find(name).is_some_and(|o| o == info))
    }
}

impl std::fmt::Debug for Environment {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // Summarize in O(1): formatting every ConstantInfo Expr tree in a
        // loaded stdlib Environment produces hundreds of megabytes of output
        // and can hang assertion panics for hours.
        f.debug_struct("Environment")
            .field("constants", &self.len())
            .field("delta_constants", &self.constants.len())
            .field("digests", &self.digests.entries.len())
            .field("extensions", &self.extensions.len())
            .field("has_base_layer", &self.base_layer.is_some())
            .field(
                "has_metadata_validation",
                &self.metadata_validation.is_some(),
            )
            .field("assumed", &self.assumed_count())
            .finish()
    }
}

impl Drop for EnvironmentState {
    fn drop(&mut self) {
        if self.constants.len() >= 32_768 {
            let _ = self.assumptions.take();
            let _ = self.metadata_validation.take();
            std::mem::take(&mut self.extensions).drop_parallel_if_unique(16);
            std::mem::take(&mut self.digests.entries).drop_parallel_if_unique(16);
            std::mem::take(&mut self.constants).drop_parallel_if_unique(16);
        }
    }
}

impl Environment {
    /// Drop a large uniquely-owned environment in parallel across up to
    /// `max_threads` worker threads. No-op beyond normal drop when small or
    /// structurally shared.
    pub fn drop_parallel_if_unique(mut self, max_threads: usize) {
        if max_threads <= 1 || self.constants.len() < 32_768 {
            return;
        }
        let Some(state) = Arc::get_mut(&mut self.state) else {
            return;
        };
        let _ = state.assumptions.take();
        let _ = state.metadata_validation.take();
        std::mem::take(&mut state.extensions).drop_parallel_if_unique(max_threads);
        std::mem::take(&mut state.digests.entries).drop_parallel_if_unique(max_threads);
        std::mem::take(&mut state.constants).drop_parallel_if_unique(max_threads);
    }
    pub fn new() -> Environment {
        Environment::default()
    }

    /// Construct a read-only base-layered environment backed by a cryptographically
    /// sealed `mmap`'d `fln.baseimg/1` image (bead `fln-rc1218-bridge-program-gtxv.13`).
    ///
    /// Callers MUST verify the image's cryptographic seal (`authority_digest`,
    /// `inputs_digest`, `logical_root`) before calling this constructor; `recheck`
    /// and `fln check-olean` doors never call this.
    pub fn from_sealed_base_layer(
        layer: Arc<dyn EnvBaseLayer>,
        decls_merkle_root: Digest,
        digests_blob: Vec<u8>,
    ) -> Environment {
        let overlay = Arc::new(BaseLayerOverlay::new(layer, decls_merkle_root));
        Environment::of(EnvironmentState {
            constants: PMap::new(),
            digests: DeclarationDigests::default(),
            extensions: PMap::new(),
            metadata_validation: None,
            assumptions: None,
            base_layer: Some(Arc::new(EnvironmentBase {
                overlay,
                digests_blob: Some(digests_blob.into()),
                hydrated_digests: OnceLock::new(),
            })),
            base_merged_digests: None,
            lineage: DeclLineageToken::fresh(),
            observer: None,
        })
    }

    /// Construct a read-only base-layered environment reading the sealed
    /// `pmap-merkle/2` declaration-digest tree directly out of the `mmap`'d
    /// `layer.base_aux_blobs().1` slice with zero heap copy.
    pub fn from_sealed_base_layer_mapped(
        layer: Arc<dyn EnvBaseLayer>,
        decls_merkle_root: Digest,
    ) -> Environment {
        let overlay = Arc::new(BaseLayerOverlay::new(layer, decls_merkle_root));
        Environment::of(EnvironmentState {
            constants: PMap::new(),
            digests: DeclarationDigests::default(),
            extensions: PMap::new(),
            metadata_validation: None,
            assumptions: None,
            base_layer: Some(Arc::new(EnvironmentBase {
                overlay,
                digests_blob: None,
                hydrated_digests: OnceLock::new(),
            })),
            base_merged_digests: None,
            lineage: DeclLineageToken::fresh(),
            observer: None,
        })
    }

    /// Export the canonical pre-hashed `pmap-merkle/2` declaration-digest tree
    /// for embedding into Section 9 (`TAG_DISCR_TREE_BLOB`) of `fln.baseimg/1`.
    pub fn export_declaration_digests_blob(&self) -> (Digest, Vec<u8>) {
        if let Some(base) = &self.base_layer
            && self.constants.is_empty()
        {
            return (
                base.overlay.decls_merkle_root(),
                base.digests_blob().to_vec(),
            );
        }
        let merged = self.merged_digests_owned();
        let root = merged.merkle_root();
        let blob = encode_declaration_digests_blob(&merged);
        (root, blob)
    }

    /// Whether this environment is backed by a sealed `mmap`'d `fln.baseimg/1` base layer.
    pub fn has_base_layer(&self) -> bool {
        self.base_layer.is_some()
    }

    /// Whether `self` and `other` share the exact same sealed `base_layer` instance.
    pub fn has_same_base_layer(&self, other: &Self) -> bool {
        same_base_layer(&self.base_layer, &other.base_layer)
    }

    /// Attach the exact precomputed `sorryAx`-dependent base constant name set
    /// to this environment's sealed `base_layer`.
    pub fn set_base_sorry_dependents(&self, dependents: Arc<BTreeSet<Name>>) {
        if let Some(base) = &self.base_layer {
            base.overlay.set_sorry_dependents(dependents);
        }
    }

    /// Borrow the precomputed `sorryAx`-dependent base constant name set when
    /// backed by a sealed `base_layer` with that index populated.
    pub fn base_sorry_dependents(&self) -> Option<&BTreeSet<Name>> {
        self.base_layer.as_ref()?.overlay.sorry_dependents()
    }

    /// Whether `name` lives in the mutable delta (as opposed to the sealed base layer).
    pub fn has_delta_constant(&self, name: &Name) -> bool {
        self.observe(name);
        self.constants.contains_key(name)
    }

    /// Whether `name` is present exclusively in the sealed immutable base layer
    /// (absent from the mutable delta).
    pub fn is_pure_base_constant(&self, name: &Name) -> bool {
        self.observe(name);
        !self.constants.contains_key(name)
            && self
                .base_layer
                .as_ref()
                .is_some_and(|base| base.overlay.contains(name))
    }

    /// Fast FST namespace prefix query when backed by a `fln.baseimg/1` base layer.
    pub fn base_layer_prefix_search(
        &self,
        prefix: &str,
        limit: usize,
    ) -> Option<Result<Vec<String>, String>> {
        self.base_layer
            .as_ref()
            .map(|b| b.overlay.prefix_search(prefix, limit))
    }

    /// Whether this snapshot carries any unchecked provisional assumption
    /// (FL-INV-02). An environment with assumptions is never authoritative:
    /// reuse-record, receipt, and `.olean` publishers must refuse it. The same
    /// goes for a [`draft`], in which nobody has checked anything.
    pub fn has_assumptions(&self) -> bool {
        self.is_provisional() || self.is_draft()
    }

    /// Whether this snapshot carries an assumption made for `--provisional`.
    pub fn is_provisional(&self) -> bool {
        self.assumptions.as_ref().is_some_and(|set| !set.is_empty())
    }

    /// Number of unchecked provisional assumptions held in this snapshot.
    pub fn assumed_count(&self) -> usize {
        self.assumptions.as_ref().map_or(0, |set| set.len())
    }

    /// Whether `name` was inserted as an unchecked provisional assumption.
    pub fn is_assumed(&self, name: &Name) -> bool {
        self.assumptions
            .as_ref()
            .is_some_and(|set| set.contains(name))
    }

    /// Deterministic sorted iterator over unchecked provisional assumption names.
    pub fn assumed_names(&self) -> impl Iterator<Item = &Name> {
        self.assumptions.iter().flat_map(|set| set.iter())
    }

    pub fn len(&self) -> usize {
        self.constants.len()
            + self
                .base_layer
                .as_ref()
                .map_or(0, |base| base.overlay.count())
    }

    pub fn is_empty(&self) -> bool {
        self.constants.is_empty()
            && self
                .base_layer
                .as_ref()
                .is_none_or(|base| base.overlay.count() == 0)
    }

    /// `Environment.find`.
    pub fn find(&self, name: &Name) -> Option<&ConstantInfo> {
        if let Some(info) = self.constants.get(name) {
            return Some(info.as_ref());
        }
        let found = self
            .base_layer
            .as_ref()
            .and_then(|base| base.overlay.find(name));
        if found.is_none() {
            self.record_absent(name);
        }
        found
    }

    pub fn contains(&self, name: &Name) -> bool {
        let found = self.holds(name);
        if !found {
            self.record_absent(name);
        }
        found
    }

    /// Record that a reader looked for `name` in vain.
    fn record_absent(&self, name: &Name) {
        match &self.observer {
            Some(observer) => observer.absent(name),
            None => self.asked_without_record(name),
        }
    }

    /// [`Self::contains`] without recording the question.
    fn holds(&self, name: &Name) -> bool {
        self.constants.contains_key(name)
            || self
                .base_layer
                .as_ref()
                .is_some_and(|base| base.overlay.contains(name))
    }

    /// Record that `name` is absent, if it is, for a reader below that answers without
    /// [`Self::find`].
    fn observe(&self, name: &Name) {
        if (self.observer.is_some() || self.has_stand_ins()) && !self.holds(name) {
            self.record_absent(name);
        }
    }

    /// Record that a reader goes through all constants.
    fn observe_every_constant(&self) {
        if let Some(observer) = &self.observer {
            observer.every_constant();
        }
    }

    /// This environment, and an empty record of what is asked of it and of those derived from it.
    #[must_use]
    pub fn observed(&self) -> (Self, Arc<Observations>) {
        let observer = Arc::new(Observations::default());
        let mut observed = self.clone();
        observed.state_mut().observer = Some(Arc::clone(&observer));
        (observed, observer)
    }

    /// This environment for somebody who only copies from it, and whose readers report what they
    /// ask of the copy ([`Self::reporting_to`]).
    #[must_use]
    pub fn unobserved(&self) -> Self {
        let mut quiet = self.clone();
        if quiet.observer.is_some() {
            quiet.state_mut().observer = None;
        }
        quiet
    }

    /// This environment, where what is asked of it also counts as asked of `source`, from which
    /// part of it was copied.
    #[must_use]
    pub fn reporting_to(&self, source: &Self) -> Self {
        let mut copy = self.clone();
        let Some(theirs) = &source.observer else {
            return copy;
        };
        if let Some(own) = &self.observer {
            if Arc::ptr_eq(own, theirs) {
                return copy;
            }
            let both = Arc::new(Observations::default());
            own.include(&both);
            theirs.include(&both);
            copy.state_mut().observer = Some(both);
        } else {
            copy.state_mut().observer = Some(Arc::clone(theirs));
        }
        copy
    }

    /// Record that a result with these observations was used here instead of computing it again.
    pub fn relies_on(&self, observations: &Arc<Observations>) {
        if let Some(observer) = &self.observer {
            observer.include(observations);
        }
    }

    /// Whether everything `observations` recorded of `earlier` is still so here: this environment
    /// only adds declarations to it, none of which a reader had looked for in vain, no reader went
    /// through all constants if there are new ones, and the journals read are the same.
    pub fn answers_as(&self, earlier: &Self, observations: &Observations) -> bool {
        self.answers_apart_from(earlier, observations, |_| false)
    }

    /// [`Self::answers_as`], not counting the declarations that are the reader's `own`: it found
    /// their names free and then declared them itself.
    pub fn answers_apart_from(
        &self,
        earlier: &Self,
        observations: &Observations,
        own: impl Fn(&Name) -> bool,
    ) -> bool {
        self.still_answers(earlier, observations, own, |_| false)
    }

    /// [`Self::answers_as`] for a caller that has compared some of the journals itself: `vouched`
    /// says of a journal that has grown that nothing asked of it has another answer now.
    pub fn answers_as_vouched(
        &self,
        earlier: &Self,
        observations: &Observations,
        vouched: impl Fn(&Name) -> bool,
    ) -> bool {
        self.still_answers(earlier, observations, |_| false, vouched)
    }

    fn still_answers(
        &self,
        earlier: &Self,
        observations: &Observations,
        own: impl Fn(&Name) -> bool,
        vouched: impl Fn(&Name) -> bool,
    ) -> bool {
        if !self.is_declaration_extension_of(earlier)
            || !self.has_same_metadata_validation(earlier)
            || !same_assumptions(&self.assumptions, &earlier.assumptions)
        {
            return false;
        }
        let journals_hold = self.same_extension_maps(earlier)
            || observations.journals_hold(&|journal| {
                journal.is_some_and(|journal| {
                    same_journal(
                        self.extensions.get(journal),
                        earlier.extensions.get(journal),
                    ) || vouched(journal)
                })
            });
        journals_hold
            && (self.same_declaration_maps(earlier)
                || (observations.allows_additions() && {
                    let mut added = self.names_added_since(earlier);
                    added.retain(|name| !own(name));
                    !observations.any_was_absent(&added)
                }))
    }

    /// The name, universe parameters and type of `name`. Unlike [`Self::find`], this does not decode
    /// the proof of a theorem that lies in a sealed base layer.
    pub fn statement(&self, name: &Name) -> Option<&ConstantVal> {
        self.observe(name);
        if let Some(info) = self.constants.get(name) {
            return Some(info.constant_val());
        }
        self.base_layer.as_ref()?.overlay.statement(name)
    }

    /// `name` as a definition. Any other constant of a sealed base layer is not decoded.
    pub fn find_defn(&self, name: &Name) -> Option<&DefinitionVal> {
        if !self.is_defn(name)? {
            return None;
        }
        match self.find(name) {
            Some(ConstantInfo::Defn(definition)) => Some(definition),
            _ => None,
        }
    }

    /// Classify whether `name` is present in `self` and whether it is a
    /// `ConstantInfo::Defn`, without decoding `Expr` payloads from a sealed
    /// base layer (`None` if absent, `Some(true)` if `Defn`, `Some(false)` otherwise).
    pub fn is_defn(&self, name: &Name) -> Option<bool> {
        self.observe(name);
        if let Some(info) = self.constants.get(name) {
            return Some(matches!(info.as_ref(), ConstantInfo::Defn(_)));
        }
        self.base_layer
            .as_ref()?
            .overlay
            .kind_tag(name)
            .map(|tag| tag == BASE_KIND_DEFN)
    }

    /// Classify whether `name` is present in `self` and whether it is a
    /// `ConstantInfo::Thm`, without decoding `Expr` payloads from a sealed
    /// base layer (`None` if absent, `Some(true)` if `Thm`, `Some(false)` otherwise).
    pub fn is_thm(&self, name: &Name) -> Option<bool> {
        self.observe(name);
        if let Some(info) = self.constants.get(name) {
            return Some(matches!(info.as_ref(), ConstantInfo::Thm(_)));
        }
        self.base_layer
            .as_ref()?
            .overlay
            .kind_tag(name)
            .map(|tag| tag == BASE_KIND_THM)
    }

    /// Classify whether `name` is present in `self` and is a `ConstantInfo::Ctor`
    /// without decoding `Expr` payloads from a sealed base layer.
    pub fn is_ctor(&self, name: &Name) -> Option<bool> {
        self.observe(name);
        if let Some(info) = self.constants.get(name) {
            return Some(matches!(info.as_ref(), ConstantInfo::Ctor(_)));
        }
        self.base_layer
            .as_ref()?
            .overlay
            .kind_tag(name)
            .map(|tag| tag == BASE_KIND_CTOR)
    }

    /// Classify whether `name` is present in `self` and is either a `Defn` or
    /// `Opaque` without decoding `Expr` payloads from a sealed base layer.
    pub fn is_defn_or_opaque(&self, name: &Name) -> Option<bool> {
        self.observe(name);
        if let Some(info) = self.constants.get(name) {
            return Some(matches!(
                info.as_ref(),
                ConstantInfo::Defn(_) | ConstantInfo::Opaque(_)
            ));
        }
        self.base_layer
            .as_ref()?
            .overlay
            .kind_tag(name)
            .map(|tag| tag == BASE_KIND_DEFN || tag == BASE_KIND_OPAQUE)
    }

    /// Classify whether `name` is present in `self` and is a non-mutual `Defn`
    /// (`all.len() == 1`) without decoding `Expr` payloads from a sealed base layer.
    pub fn is_non_mutual_defn(&self, name: &Name) -> Option<bool> {
        self.observe(name);
        if let Some(info) = self.constants.get(name) {
            return Some(matches!(info.as_ref(), ConstantInfo::Defn(d) if d.all.len() == 1));
        }
        let base = self.base_layer.as_ref()?;
        if !base.overlay.contains(name) {
            return None;
        }
        base.overlay.is_non_mutual_defn(name)
    }

    /// Zero-decode check for whether `name` is a non-unsafe `Induct` or `Axiom`
    /// (valid typeclass target), returning `None` if absent or unsupported by the base layer.
    pub fn is_valid_instance_class(&self, name: &Name) -> Option<bool> {
        self.observe(name);
        if let Some(info) = self.constants.get(name) {
            return Some(match info.as_ref() {
                ConstantInfo::Induct(value) => !value.is_unsafe,
                ConstantInfo::Axiom(value) => !value.is_unsafe,
                _ => false,
            });
        }
        let base = self.base_layer.as_ref()?;
        if !base.overlay.contains(name) {
            return Some(false);
        }
        base.overlay.is_valid_class(name)
    }

    /// Zero-decode check for whether `name` is a `Safe` `Abbrev` `Defn` (which
    /// `metered_instance_telescope` must unfold).
    pub fn is_safe_abbrev_defn(&self, name: &Name) -> Option<bool> {
        self.observe(name);
        if let Some(info) = self.constants.get(name) {
            return Some(matches!(
                info.as_ref(),
                ConstantInfo::Defn(d)
                    if d.safety == crate::constants::DefinitionSafety::Safe
                        && d.hints == crate::constants::ReducibilityHints::Abbrev
            ));
        }
        let Some(base) = self.base_layer.as_ref() else {
            return Some(false);
        };
        if !base.overlay.contains(name) {
            return Some(false);
        }
        base.overlay.is_safe_abbrev_defn(name)
    }

    /// Zero-decode syntactic return-head walk on a sealed base-layer constant,
    /// returning `None` when `name` lives in the mutable delta or requires full
    /// `Expr` hydration / WHNF unfolding.
    pub fn base_instance_type_head(
        &self,
        name: &Name,
        remaining: &mut usize,
    ) -> Option<crate::base_layer::BaseInstanceTypeHead> {
        self.observe(name);
        if self.constants.contains_key(name) {
            return None;
        }
        self.base_layer
            .as_ref()?
            .overlay
            .instance_type_head(name, remaining)
    }

    /// Zero-decode `ForallE*`/`MData*` -> `Sort` arity walk on a sealed
    /// base-layer class declaration, returning `None` when `name` lives in the
    /// mutable delta or is absent from the base layer.
    pub fn base_class_forall_sort_arity(
        &self,
        name: &Name,
        remaining: &mut usize,
    ) -> Option<Result<Option<u32>, ()>> {
        self.observe(name);
        if self.constants.contains_key(name) {
            return None;
        }
        self.base_layer
            .as_ref()?
            .overlay
            .class_forall_sort_arity(name, remaining)
    }

    /// Whether the immutable declaration maps share the same root. This is an
    /// O(1), sufficient cache-reuse test, not content equality. Independently
    /// rebuilt equal maps may return false; extension changes are irrelevant.
    ///
    /// Environments that report to different records ([`crate::observation`]) are never the same.
    pub fn has_same_declarations(&self, other: &Self) -> bool {
        self.same_observer(other) && self.same_declaration_maps(other)
    }

    fn same_observer(&self, other: &Self) -> bool {
        match (&self.observer, &other.observer) {
            (None, None) => true,
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
            _ => false,
        }
    }

    fn same_declaration_maps(&self, other: &Self) -> bool {
        self.constants.is_same_structure(&other.constants)
            && same_base_layer(&self.base_layer, &other.base_layer)
    }

    /// Whether the immutable extension maps share the same root. This is a
    /// conservative O(1) cache-reuse test, analogous to [`Self::has_same_declarations`].
    pub fn has_same_extensions(&self, other: &Self) -> bool {
        if !self.same_observer(other) {
            for observer in [&self.observer, &other.observer].into_iter().flatten() {
                observer.every_journal();
            }
        }
        self.same_extension_maps(other)
    }

    fn same_extension_maps(&self, other: &Self) -> bool {
        self.extensions.is_same_structure(&other.extensions)
    }

    /// Whether both snapshots retain the same imported metadata validation
    /// context by construction. This is a conservative O(1) cache test; it
    /// never substitutes a declaration count or journal digest for identity.
    pub fn has_same_metadata_validation(&self, other: &Self) -> bool {
        match (&self.metadata_validation, &other.metadata_validation) {
            (None, None) => true,
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
            _ => false,
        }
    }

    /// Conservative O(1) cache-reuse test across declarations, extensions,
    /// imported metadata validation, and provisional assumptions.
    pub fn has_same_snapshot(&self, other: &Self) -> bool {
        self.has_same_declarations(other)
            && self.same_extension_maps(other)
            && self.has_same_metadata_validation(other)
            && same_assumptions(&self.assumptions, &other.assumptions)
    }

    /// Conservative O(1) test: `self` was derived from `earlier` solely by zero
    /// or more strict fresh-name declaration insertions (and/or extension edits)
    /// over the same base layer. Every constant present in `earlier` is
    /// guaranteed identical in `self`. Sibling forks always return `false`.
    pub fn is_declaration_extension_of(&self, earlier: &Self) -> bool {
        if self.same_declaration_maps(earlier) {
            return true;
        }
        same_base_layer(&self.base_layer, &earlier.base_layer)
            && self.len() >= earlier.len()
            && self.lineage.is_extension_of(&earlier.lineage)
    }

    /// Conservative O(1) test: `self` is a monotone fresh-name declaration
    /// extension of `earlier` whose extension journals, metadata-validation
    /// snapshot, and assumption set are structurally identical.
    ///
    /// Any journal-derived metadata table read from `earlier` with zero hidden
    /// (filtered-out) entries is mathematically identical on `self`.
    pub fn preserves_journals_from(&self, earlier: &Self) -> bool {
        if let Some(observer) = &self.observer {
            observer.every_journal();
        }
        if self.has_same_snapshot(earlier) {
            return true;
        }
        self.is_declaration_extension_of(earlier)
            && earlier.same_extension_maps(self)
            && earlier.has_same_metadata_validation(self)
            && same_assumptions(&self.assumptions, &earlier.assumptions)
    }

    /// Conservative O(1) test: `self` is a monotone fresh-name declaration
    /// extension of `earlier` whose metadata-validation snapshot, assumptions,
    /// AND every named extension in `ext_names` are structurally identical
    /// (`Arc::ptr_eq` or both absent).
    ///
    /// Changes to unrelated extensions (e.g. `FrankenLean.sourceDefEq.v1`
    /// appended by `:= rfl`) never invalidate caches whose journals are in
    /// `ext_names`.
    pub fn preserves_extensions_from(&self, earlier: &Self, ext_names: &[&Name]) -> bool {
        if let Some(observer) = &self.observer {
            for name in ext_names {
                observer.journal(name);
            }
        }
        if self.has_same_snapshot(earlier) {
            return true;
        }
        if !self.is_declaration_extension_of(earlier)
            || !earlier.has_same_metadata_validation(self)
            || !same_assumptions(&self.assumptions, &earlier.assumptions)
        {
            return false;
        }
        if earlier.same_extension_maps(self) {
            return true;
        }
        ext_names
            .iter()
            .all(|name| same_journal(self.extensions.get(name), earlier.extensions.get(name)))
    }

    /// Verify in `O(|added_delta|)` that none of the previously hidden names in
    /// `hidden` (names absent from `earlier`) were introduced by declarations
    /// added between `earlier` and `self`. Returns `false` if `self` is not a
    /// monotone declaration extension of `earlier`.
    pub fn hidden_names_still_absent(&self, earlier: &Self, hidden: &BTreeSet<Name>) -> bool {
        if let Some(observer) = &self.observer {
            observer.all_absent(hidden);
        }
        if self.same_declaration_maps(earlier) {
            return true;
        }
        if !self.is_declaration_extension_of(earlier) {
            return false;
        }
        if hidden.is_empty() {
            return true;
        }
        self.names_added_since(earlier)
            .into_iter()
            .all(|name| !hidden.contains(name))
    }

    /// Bind exact imported public metadata to its checked complete implementation.
    ///
    /// This is a low-level import-pipeline operation, not declaration admission.
    /// The caller must already have checked both declaration worlds and activated
    /// these exact exported journals against `checked_complete`. The Reference
    /// exports some metadata for hidden constructors, classes, and aliases; those
    /// rows remain valid without making their implementation declarations visible.
    ///
    /// Only the current journal prefixes receive this validation context. New or
    /// changed rows must validate against the visible environment. Retaining the
    /// exact persistent journal payloads also avoids treating a digest collision
    /// as authority. The logical root still includes every actual journal byte;
    /// the separately retained implementation cannot change logical lookup.
    #[must_use]
    pub fn with_imported_metadata_validation(&self, checked_complete: &Self) -> Self {
        // This is for all journals, also for those that have been bound on their own.
        let mut extensions = self.extensions.clone();
        for (name, journal) in self.extensions.iter() {
            if journal.validation.is_some() {
                let journal = RegisteredExtension::shared(journal.state.clone());
                extensions = extensions.insert(name.clone(), journal);
            }
        }
        let validation = Environment::of(EnvironmentState {
            constants: checked_complete.constants.clone(),
            digests: checked_complete.digests.clone(),
            extensions: extensions.clone(),
            metadata_validation: None,
            assumptions: checked_complete.assumptions.clone(),
            base_layer: checked_complete.base_layer.clone(),
            base_merged_digests: checked_complete.base_merged_digests.clone(),
            lineage: checked_complete.lineage.clone(),
            // The real world is bound to one that says more than a draft does.
            observer: checked_complete.is_draft().then(Arc::default),
        });
        Environment::of(EnvironmentState {
            constants: self.constants.clone(),
            digests: self.digests.clone(),
            extensions,
            metadata_validation: Some(Arc::new(validation)),
            assumptions: self.assumptions.clone(),
            base_layer: self.base_layer.clone(),
            base_merged_digests: self.base_merged_digests.clone(),
            lineage: self.lineage.clone(),
            observer: self.observer.clone(),
        })
    }

    /// [`Self::with_imported_metadata_validation`] for the rows of one journal, where
    /// `checked_complete` has been checked in the same way. The other journals stay with the world
    /// their rows were validated in, so whatever was read from them still holds.
    ///
    /// This is for a journal whose rows are about single declarations, of which a later row says
    /// that they are something the visible environment does not show. A table that goes on from
    /// the first rows of an earlier journal must see that these were validated in the same world
    /// ([`Self::validates_as`]).
    #[must_use]
    pub fn with_journal_validated_in(&self, journal: &Name, checked_complete: &Self) -> Self {
        let Some(registered) = self.registered(journal) else {
            return self.clone();
        };
        let mut world = checked_complete.clone();
        // As in a world for all journals.
        world.state_mut().observer = checked_complete.is_draft().then(Arc::default);
        let state = registered.state.clone();
        let validation = JournalValidation {
            rows: state.clone(),
            world,
        };
        let bound = RegisteredExtension::validated_in(Some(Arc::new(validation)), state);
        let mut result = self.clone();
        result.state_mut().extensions = self.extensions.insert(journal.clone(), bound);
        result
    }

    /// Whether the rows of `journal` that were not validated where they were added were validated
    /// in the same world here as in `other`. Conservative, like [`Self::has_same_snapshot`].
    pub fn validates_as(&self, other: &Self, journal: &Name) -> bool {
        self.has_same_metadata_validation(other)
            && match (self.registered(journal), other.registered(journal)) {
                (Some(here), Some(there)) => here.has_same_validation(there),
                (Some(only), None) | (None, Some(only)) => only.validation.is_none(),
                (None, None) => true,
            }
    }

    /// Whether this environment carries a distinct imported metadata-validation
    /// baseline (used for projected/private imported modules). When `false`,
    /// every metadata journal row was validated directly against `self`.
    pub fn has_imported_metadata_validation(&self) -> bool {
        self.metadata_validation.is_some()
    }

    /// Capture one journal's validation inputs in O(1). The weak identity
    /// keeps a dropped implementation's address from being reused without
    /// keeping its private declarations alive. Exclude provisional worlds.
    pub fn metadata_validation_prefix(&self, name: &Name) -> Option<MetadataValidationPrefix> {
        if let Some(observer) = &self.observer {
            observer.journal(name);
        }
        let extension = self.extensions.get(name)?;
        let own = extension.validation.as_deref().map(|own| &own.world);
        let worlds = [Some(self), self.metadata_validation.as_deref(), own];
        if worlds.into_iter().flatten().any(Self::is_provisional) {
            return None;
        }
        Some(MetadataValidationPrefix {
            names: self.digests.entries.clone(),
            extension: Arc::clone(extension),
            validation: self.metadata_validation.as_ref().map(Arc::downgrade),
        })
    }

    /// Exact journal entries paired with the declarations that may validate them.
    ///
    /// An unchanged imported prefix uses its complete checked implementation.
    /// The first changed descriptor or payload ends that prefix permanently;
    /// appended rows, even byte-identical copies, use the logical environment.
    /// Readers must still validate every row and must select candidates only
    /// when their owners are visible through ordinary [`Self::contains`].
    pub fn metadata_validation_entries(
        &self,
        name: &Name,
    ) -> impl Iterator<Item = (&ExtensionEntry, &Environment)> {
        let current = self.registered(name);
        // Only the rows that are here as well tell the reader anything, and it has asked for those.
        let (baseline, validation) = match current.and_then(|journal| journal.validation.as_deref())
        {
            Some(own) => (Some(&own.rows), Some(&own.world)),
            None => {
                let all = self.metadata_validation.as_deref();
                let journal = all.and_then(|env| env.extensions.get(name));
                (journal.map(|journal| &journal.state), all)
            }
        };
        let current = current.map(|journal| &journal.state);
        let mut prefix = matches!((current, baseline), (Some(current), Some(baseline))
            if current.descriptor == baseline.descriptor);
        let mut prior = baseline.into_iter().flat_map(ExtensionState::entries);
        current
            .into_iter()
            .flat_map(ExtensionState::entries)
            .map(move |entry| {
                if prefix {
                    prefix = prior
                        .next()
                        .is_some_and(|old| Arc::ptr_eq(&old.payload, &entry.payload));
                }
                let environment = if prefix {
                    validation.unwrap_or(self)
                } else {
                    self
                };
                (entry, environment)
            })
    }

    /// Return the pre-computed `decl_content_digest` of `name` without decoding
    /// `ConstantInfo` or re-hashing `Expr` trees when backed by a sealed framed
    /// `pmap-merkle/2` base layer.
    pub fn decl_digest(&self, name: &Name) -> Option<Digest> {
        self.observe(name);
        if let Some(named) = self.digests.entries.get(name) {
            return Some(named.digest);
        }
        let base = self.base_layer.as_ref()?;
        let slot = base.overlay.lookup_slot(name)?;
        if let Some(cached) = base.overlay.cached_digest(slot) {
            return Some(cached);
        }
        if let Some(digest) = base.overlay.layer().base_slot_digest(slot) {
            return Some(digest);
        }
        if let Some(hydrated) = base.hydrated_digests_if_loaded() {
            let digest = hydrated.entries.get(name)?.digest;
            return Some(base.overlay.cache_digest(slot, digest));
        }
        if let Ok(Some(digest)) = lookup_digest_in_declaration_blob(base.digests_blob(), name) {
            return Some(base.overlay.cache_digest(slot, digest));
        }
        base.overlay.entry(name).map(|(_, digest)| digest)
    }

    /// The constant named `name` with the digest this environment computed for
    /// it, to carry into another environment without re-hashing.
    pub fn entry(&self, name: &Name) -> Option<EnvironmentEntry> {
        self.observe(name);
        if let Some(info) = self.constants.get(name) {
            return Some(EnvironmentEntry {
                info: Arc::clone(info),
                digest: self.digests.entries.get(name)?.digest,
                asked: self.asked_of(info),
            });
        }
        let base = self.base_layer.as_ref()?;
        if let Some(digest) = self.decl_digest(name) {
            let (info, digest) = base.overlay.entry_with_digest(name, digest)?;
            return Some(EnvironmentEntry {
                info,
                digest,
                asked: None,
            });
        }
        let (info, digest) = base.overlay.entry(name)?;
        Some(EnvironmentEntry {
            info,
            digest,
            asked: None,
        })
    }

    /// [`Environment::add_decl`] for an entry taken from another environment:
    /// the same duplicate law, but the stored digest is reused. Assembling an
    /// import closure from environments that already hold each constant would
    /// otherwise re-hash every proof once per importing module, and one Init
    /// proof's canonical tree is 64 million nodes.
    pub fn with_entry(&self, entry: EnvironmentEntry) -> Result<Environment, EnvError> {
        let name = entry.info.name().clone();
        if self.contains(&name) {
            return Err(EnvError::DuplicateDeclaration { name });
        }
        let named = NamedDigest::new(entry.digest);
        let base_merged_digests = self.insert_base_merged_digest(name.clone(), named.clone());
        Ok(Environment::of(EnvironmentState {
            digests: self.digests.insert(name.clone(), named),
            lineage: self.lineage.advance_by(name.clone(), entry.asked),
            constants: self.constants.insert(name, entry.info),
            extensions: self.extensions.clone(),
            metadata_validation: self.metadata_validation.clone(),
            assumptions: self.assumptions.clone(),
            base_layer: self.base_layer.clone(),
            base_merged_digests,
            observer: self.observer.clone(),
        }))
    }

    /// Borrow every constant in deterministic persistent-map order (plus any
    /// sealed base-layer constants in deterministic slot order).
    ///
    /// This is an observation surface only: callers receive neither owned
    /// declarations nor a way to mutate the snapshot. Importers and independent
    /// checkers use it to derive a complete view instead of maintaining a second,
    /// caller-supplied declaration inventory that can drift from the environment.
    pub fn constants(&self) -> impl Iterator<Item = (&Name, &ConstantInfo)> {
        self.observe_every_constant();
        let delta = self
            .constants
            .iter()
            .map(|(name, info)| (name, info.as_ref()));
        let base_slots = self
            .base_layer
            .as_ref()
            .map_or(0usize, |b| b.overlay.count());
        let base_iter = (0..base_slots).filter_map(move |slot| {
            let base = self.base_layer.as_ref()?;
            base.overlay.slot_pair(u32::try_from(slot).ok()?)
        });
        delta.chain(base_iter)
    }

    /// Borrow every constant's `Name` without decoding `ConstantInfo` / `Expr`
    /// payloads for sealed base-layer entries.
    pub fn constant_names(&self) -> impl Iterator<Item = &Name> {
        self.observe_every_constant();
        let delta = self.constants.iter().map(|(name, _)| name);
        let base_slots = self
            .base_layer
            .as_ref()
            .map_or(0usize, |b| b.overlay.count());
        let base_iter = (0..base_slots).filter_map(move |slot| {
            let base = self.base_layer.as_ref()?;
            base.overlay.slot_name(u32::try_from(slot).ok()?)
        });
        delta.chain(base_iter)
    }

    /// Borrow only mutable delta constant names (excluding sealed base-layer
    /// constants).
    pub fn delta_constant_names(&self) -> impl Iterator<Item = &Name> {
        self.observe_every_constant();
        self.constants.iter().map(|(name, _)| name)
    }

    /// Zero-allocation scan over sealed base-layer constant names for
    /// `._hyg.<num>*` macro-hygiene entries (`None` when no base layer is
    /// attached or the base layer does not implement zero-alloc scanning).
    pub fn scan_base_hygienic_names(
        &self,
        max_work: usize,
        max_components: usize,
    ) -> Option<Result<crate::base_layer::BaseHygienicScan, crate::base_layer::BaseHygienicScanError>>
    {
        self.base_layer
            .as_ref()?
            .overlay
            .scan_hygienic_names(max_work, max_components)
    }

    /// Borrow every `ConstantInfo::Ctor` whose leaf component matches `leaves`
    /// (or is non-`Str` when `include_non_str` is set), filtering sealed
    /// base-layer slots via 1-byte kind tag + zero-allocation `mmap` leaf-string
    /// inspection before hydrating any `ConstantInfo` or `Expr`.
    pub fn ctors_matching_leaves<'a>(
        &'a self,
        leaves: &'a std::collections::HashSet<String>,
        include_non_str: bool,
    ) -> impl Iterator<Item = (&'a Name, &'a ConstantInfo)> {
        self.observe_every_constant();
        let name_matches = move |name: &Name| match name.leaf_view() {
            fln_core::name::LeafView::Str(text) => leaves.contains(text),
            _ => include_non_str,
        };
        let delta = self
            .constants
            .iter()
            .filter(move |(name, info)| {
                matches!(info.as_ref(), ConstantInfo::Ctor(_)) && name_matches(name)
            })
            .map(|(name, info)| (name, info.as_ref()));
        let base_slots = self
            .base_layer
            .as_ref()
            .map_or(0usize, |b| b.overlay.count());
        let base_iter = (0..base_slots).filter_map(move |slot| {
            let base = self.base_layer.as_ref()?;
            let s = u32::try_from(slot).ok()?;
            if base.overlay.slot_kind_tag(s)? != BASE_KIND_CTOR {
                return None;
            }
            match base.overlay.slot_leaf_str(s) {
                Some(Some(leaf)) => {
                    if !leaves.contains(leaf) {
                        return None;
                    }
                }
                Some(None) => {
                    if !include_non_str {
                        return None;
                    }
                }
                None => {
                    let name = base.overlay.slot_name(s)?;
                    if !name_matches(name) {
                        return None;
                    }
                }
            }
            base.overlay.slot_pair(s)
        });
        delta.chain(base_iter)
    }

    /// Borrow every `ConstantInfo::Ctor` and `ConstantInfo::Induct` (plus any
    /// delta constants) while skipping 98% of non-inductive base-layer slots
    /// via their 1-byte kind tag without decoding `Expr` payloads.
    pub fn ctors_and_inducts(&self) -> impl Iterator<Item = (&Name, &ConstantInfo)> {
        self.observe_every_constant();
        let delta = self
            .constants
            .iter()
            .filter(|(_, info)| {
                matches!(
                    info.as_ref(),
                    ConstantInfo::Ctor(_) | ConstantInfo::Induct(_)
                )
            })
            .map(|(name, info)| (name, info.as_ref()));
        let base_slots = self
            .base_layer
            .as_ref()
            .map_or(0usize, |b| b.overlay.count());
        let base_iter = (0..base_slots).filter_map(move |slot| {
            let base = self.base_layer.as_ref()?;
            let s = u32::try_from(slot).ok()?;
            let tag = base.overlay.slot_kind_tag(s)?;
            if tag != BASE_KIND_INDUCT && tag != BASE_KIND_CTOR {
                return None;
            }
            base.overlay.slot_pair(s)
        });
        delta.chain(base_iter)
    }

    /// Borrow every constant present in `self` and absent from `base` in
    /// deterministic persistent-map order, pruning unchanged shared subtrees.
    pub fn constants_added_since<'a>(
        &'a self,
        base: &'a Environment,
    ) -> impl Iterator<Item = (&'a Name, &'a ConstantInfo)> {
        self.observe_every_constant();
        self.added_since(base)
    }

    /// The names in [`Self::added_since`], in no particular order.
    fn names_added_since<'a>(&'a self, earlier: &'a Environment) -> Vec<&'a Name> {
        if same_base_layer(&self.base_layer, &earlier.base_layer)
            && let Some(names) = self.lineage.inserted_since(&earlier.lineage)
        {
            return names;
        }
        self.added_since(earlier).map(|(name, _)| name).collect()
    }

    fn added_since<'a>(
        &'a self,
        base: &'a Environment,
    ) -> impl Iterator<Item = (&'a Name, &'a ConstantInfo)> {
        let shared_base = same_base_layer(&self.base_layer, &base.base_layer);
        let delta = self
            .constants
            .added_since(&base.constants)
            .filter(move |(name, _)| shared_base || !base.contains(name))
            .map(|(name, info)| (name, info.as_ref()));
        let base_slots = if shared_base {
            0usize
        } else {
            self.base_layer
                .as_ref()
                .map_or(0usize, |b| b.overlay.count())
        };
        let base_iter = (0..base_slots).filter_map(move |slot| {
            let overlay = &self.base_layer.as_ref()?.overlay;
            let s = u32::try_from(slot).ok()?;
            let name = overlay.slot_name(s)?;
            if base.contains(name) {
                return None;
            }
            overlay.slot_pair(s)
        });
        delta.chain(base_iter)
    }

    /// Borrow every registered extension in deterministic persistent-map order.
    pub fn extensions(&self) -> impl Iterator<Item = (&Name, &crate::extensions::ExtensionState)> {
        if let Some(observer) = &self.observer {
            observer.every_journal();
        }
        self.extensions
            .iter()
            .map(|(name, registered)| (name, &registered.state))
    }

    /// Verify that `self` differs from `base` by exactly `additions` and by nothing
    /// else. This is a comparison boundary, never declaration admission: it allocates
    /// no environment state, does not derive an authority token, and cannot make an
    /// unadmitted declaration reachable.
    ///
    /// Module application consumes this after the kernel has performed the only
    /// authorised declaration-admission step. The extension map must remain byte-for-
    /// byte equivalent at this point; replaying extension payloads is a later, separate
    /// phase so a substituted candidate cannot smuggle a semantic delta past the
    /// transaction envelope.
    pub fn verify_declaration_delta(
        &self,
        base: &Environment,
        additions: &[Arc<ConstantInfo>],
    ) -> Result<(), DeclarationDeltaError> {
        if self.extensions != base.extensions {
            return Err(DeclarationDeltaError::ExtensionStateChanged);
        }
        if !self.has_same_metadata_validation(base) {
            return Err(DeclarationDeltaError::MetadataValidationChanged);
        }
        let expected = base
            .len()
            .checked_add(additions.len())
            .ok_or(DeclarationDeltaError::DeclarationCountOverflow)?;
        if self.len() != expected {
            return Err(DeclarationDeltaError::DeclarationCount {
                expected,
                actual: self.len(),
            });
        }
        let mut added_names = BTreeSet::new();
        for addition in additions {
            let name = addition.name();
            if base.contains(name) {
                return Err(DeclarationDeltaError::AdditionConflictsWithBase {
                    name: name.clone(),
                });
            }
            if !added_names.insert(name.clone()) {
                return Err(DeclarationDeltaError::DuplicateAddition { name: name.clone() });
            }
        }
        for (name, expected) in base.constants.iter() {
            match self.constants.get(name) {
                Some(actual) if actual == expected => {}
                _ => {
                    return Err(DeclarationDeltaError::BaseDeclarationChanged {
                        name: name.clone(),
                    });
                }
            }
        }
        for addition in additions {
            let name = addition.name();
            match self.constants.get(name) {
                None => {
                    return Err(DeclarationDeltaError::AdditionAbsent { name: name.clone() });
                }
                Some(actual) if actual.as_ref() == addition.as_ref() => {}
                Some(_) => {
                    return Err(DeclarationDeltaError::AdditionMismatch { name: name.clone() });
                }
            }
        }
        Ok(())
    }

    /// Add a constant. One name, one constant — a duplicate is a typed refusal
    /// (the kernel's admission law; nothing here can overwrite a declaration).
    ///
    /// # NOT AUTHORITATIVE FOR RESOURCE PURPOSES (bead `franken_lean-j8h`)
    ///
    /// This path reports **no declaration work at all**. It traverses and buffers
    /// input-sized state with no limit, no cancellation, and no usage facts, and its
    /// `Result` has no way to express the difference between "this declaration is
    /// invalid" and "we did not finish deciding" — so a caller cannot uphold FL-INV-07
    /// through it even by trying. It survives as a convenience for fixtures and for
    /// callers that have already established their input is trusted and bounded, and it
    /// is named here as non-authoritative rather than quietly left looking equivalent.
    ///
    /// **Production admission of untrusted input goes through
    /// [`Environment::plan_add_decl`]**, which measures the work, refuses as typed
    /// [`Outcome::Inconclusive`], and makes hashing and insertion one atomic
    /// transaction. `franken_lean-j8h` owns removing the remaining production callers
    /// of this method; the ones outside this crate live in `fln-kernel` and are tracked
    /// separately, so this is deliberately **not** `#[deprecated]` — turning a peer
    /// crate red under `-D warnings` is not a migration.
    ///
    /// This is the unbounded *semantic* operation in the narrower sense too: it never
    /// refuses a valid declaration merely because its 64-bit hash collides with
    /// another's. [`Environment::try_add_decl_with_budget`] bounds that specific
    /// adversarial collision work — but only that, and it takes the declaration's
    /// weight as an unverified caller-supplied number, which is the defect
    /// `plan_add_decl` fixes by measuring it.
    pub fn add_decl(&self, info: ConstantInfo) -> Result<Environment, EnvError> {
        let name = info.name().clone();
        if self.contains(&name) {
            return Err(EnvError::DuplicateDeclaration { name });
        }
        let digest = Environment::decl_content_digest(&info);
        let named = NamedDigest::new(digest);
        let base_merged_digests = self.insert_base_merged_digest(name.clone(), named.clone());
        Ok(Environment::of(EnvironmentState {
            digests: self.digests.insert(name.clone(), named),
            lineage: self.lineage.advance(name.clone()),
            constants: self.constants.insert(name, Arc::new(info)),
            extensions: self.extensions.clone(),
            metadata_validation: self.metadata_validation.clone(),
            assumptions: self.assumptions.clone(),
            base_layer: self.base_layer.clone(),
            base_merged_digests,
            observer: self.observer.clone(),
        }))
    }

    /// Resource-bounded declaration admission (bead `fln-amv.13`).
    ///
    /// `add_decl`'s duplicate law still applies and is evaluated first, because it
    /// is a complete determination that costs a single bounded lookup. Only then is
    /// the insertion preflighted against `budget`, so a crafted family of names
    /// sharing one `key_hash` cannot drive unbounded work through this boundary.
    ///
    /// Exhaustion is atomic and **inconclusive**, never a rejection: `self` is
    /// unchanged, nothing is published, and the caller learns that no verdict was
    /// reached about this declaration (FL-INV-07). Refusing the *insertion* is not
    /// the same as refusing the *declaration*, and returning
    /// [`Outcome<DeclAdmission>`](Outcome) makes conflating them a type error rather than
    /// a convention: the verdict is reachable only through the authoritative arm.
    ///
    /// `expanded_weight` is supplied by the caller because a generic map cannot
    /// infer the semantic weight of an opaque declaration; the decoder or
    /// admission boundary that parsed it can.
    ///
    /// # Partially authoritative, and the part it lacks is the point
    /// (bead `franken_lean-j8h`)
    ///
    /// This bounds the persistent-map insertion and nothing else. `expanded_weight` is
    /// an **unverified number crossing the boundary**: the caller asserts the
    /// declaration's weight and this method charges what it was told, so a caller that
    /// understates it buys unbounded insertion work with a small integer. It also
    /// reports no identity work — nothing about canonical bytes, expression nodes, rows,
    /// or depth.
    ///
    /// [`Environment::plan_add_decl`] measures the weight instead of trusting it. The
    /// refusal shape is no longer a difference between the two: both report through
    /// [`Outcome`] as of `franken_lean-pmap-refusal-outcome-taxonomy-i1z9`.
    pub fn try_add_decl_with_budget(
        &self,
        info: ConstantInfo,
        expanded_weight: u64,
        budget: CollisionBudget,
    ) -> Outcome<DeclAdmission> {
        let name = info.name().clone();
        if self.contains(&name) {
            // A completed determination, so it travels inside the authoritative arm.
            return Outcome::complete(DeclAdmission::Rejected(EnvError::DuplicateDeclaration {
                name,
            }));
        }
        // A pure fold now: the bounded insert already speaks this vocabulary, so the
        // inconclusive and fault arms pass through untouched rather than being translated
        // into local ones. There is no arm here that could launder a fault into "this
        // declaration is inadmissible" or report it as a budget stop, because there is no
        // longer anywhere local for either to go.
        let named = NamedDigest::new(Environment::decl_content_digest(&info));
        let digests = self.digests.insert(name.clone(), named.clone());
        let base_merged_digests = self.insert_base_merged_digest(name.clone(), named);
        let inserted = name.clone();
        self.constants
            .try_insert_with_budget(name, Arc::new(info), expanded_weight, budget)
            .map_complete(|constants| {
                DeclAdmission::Admitted(Environment::of(EnvironmentState {
                    constants,
                    digests,
                    extensions: self.extensions.clone(),
                    metadata_validation: self.metadata_validation.clone(),
                    assumptions: self.assumptions.clone(),
                    base_layer: self.base_layer.clone(),
                    base_merged_digests,
                    lineage: self.lineage.advance(inserted),
                    observer: self.observer.clone(),
                }))
            })
    }

    /// Preflight one declaration's identity and admission as a single decision
    /// (bead `franken_lean-j8h`).
    ///
    /// This is the bounded entry point: hashing and admission become one preflighted
    /// transaction rather than two independent calls, so there is no window in which a
    /// declaration has been hashed but not admitted and no way to publish work facts
    /// that describe a different base.
    ///
    /// # Order, and why it is this order
    ///
    /// 1. **Duplicate name.** A single bounded lookup and a complete determination, so
    ///    it runs first and nothing further is spent on a declaration that cannot be
    ///    admitted.
    /// 2. **Row families.** Constant work per family, and refusing here means the
    ///    encoder is never entered.
    /// 3. **Expressions.** The only input-sized measurement, bounded and cancellable.
    /// 4. **The digest.** Computed last, so a declaration that was going to be refused
    ///    never had a provisional identity computed for it at all.
    ///
    /// # The insertion weight is measured, not supplied
    ///
    /// [`Environment::try_add_decl_with_budget`] takes `expanded_weight` as a caller
    /// -supplied `u64`, which means that boundary trusts a number instead of measuring
    /// one — the concrete form of this bead's complaint that no API can truthfully
    /// report declaration work. Here the weight comes from the preflight's own
    /// measurement. A total that exceeds `u64` saturates to `u64::MAX`, which charges
    /// the most rather than the least: the conservative direction refuses, and a charge
    /// that silently understated the work would be the untruthful fact.
    ///
    /// # KERNEL-ONLY BY D6 (bead `franken_lean-oof9`)
    ///
    /// Bounded is not the same as authorised. This path measures and refuses truthfully,
    /// but it does not require that anything CHECKED the declaration — so under D6
    /// ("nothing but the kernel may admit a constant") the only legitimate production
    /// callers are in `fln-kernel`, and today there are exactly two:
    /// `fln-kernel/src/admit.rs` and `fln-kernel/src/capability.rs`. D6 has one named
    /// carve-out beside them (bead `fln-uyuz`): `fln-admission/src/reuse.rs`
    /// rebuilds an `.olean` closure the council admitted earlier and keeps it only if
    /// it reaches every logical root that admission reached.
    ///
    /// That restriction cannot be expressed in this signature. `fln-env` is rank 4 and
    /// `fln-kernel` sits above it, so a kernel-bound capability type can never appear
    /// here without inverting a layering edge. A sealed trait does not help either: sealing
    /// means only `fln-env` may implement, which excludes the one crate that should. So the
    /// property is enforced by a structure-guard allowlist rather than by the type system,
    /// and this comment exists so the next reader knows that is a deliberate limit rather
    /// than an oversight.
    ///
    /// [`Environment::add_decl`] is the *unbounded* sibling and has no legitimate
    /// production caller anywhere.
    pub fn plan_add_decl(
        &self,
        info: ConstantInfo,
        budget: DeclarationBudget,
        collision_budget: CollisionBudget,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Outcome<DeclarationPlan> {
        let name = info.name().clone();
        if self.contains(&name) {
            return Outcome::complete(DeclarationPlan::DuplicateName { name });
        }
        match Environment::measure_declaration(info, budget, cancellation) {
            Outcome::Complete(content) => self.plan_measured_decl(content, collision_budget),
            Outcome::Inconclusive(inconclusive) => Outcome::Inconclusive(inconclusive),
            Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
        }
    }

    /// The facts [`Environment::plan_add_decl`] decides a declaration on that do not
    /// depend on any environment: its provisional content digest and its exact
    /// preflight usage under `budget`, or the non-answer that preflight reaches.
    ///
    /// It reads only `info`, so callers may measure many declarations at once (on
    /// several threads) and plan each against the environment of its turn with
    /// [`Environment::plan_measured_decl`]; the plan is the one `plan_add_decl`
    /// would have made from the same declaration and budget.
    pub fn measure_declaration(
        info: ConstantInfo,
        budget: DeclarationBudget,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Outcome<MeasuredDeclaration> {
        // One Merkle walk gives both the byte fact preflight budgets and the digest;
        // they used to be two walks. A refusal drops the digest unpublished.
        let (provisional_digest, canonical_bytes) = Environment::decl_content_digest_and_len(&info);
        match preflight_declaration_measured(&info, budget, cancellation, canonical_bytes)
            .non_answer_for()
        {
            Ok(non_answer) => non_answer,
            Err(usage) => Outcome::complete(MeasuredDeclaration {
                info,
                provisional_digest,
                usage,
            }),
        }
    }

    /// Plan a measured declaration against this environment: the duplicate-name
    /// observation and the base binding of [`Environment::plan_add_decl`], with the
    /// measurement taken from `content` instead of recomputed.
    pub fn plan_measured_decl(
        &self,
        content: MeasuredDeclaration,
        collision_budget: CollisionBudget,
    ) -> Outcome<DeclarationPlan> {
        let MeasuredDeclaration {
            info,
            provisional_digest,
            usage,
        } = content;
        let name = info.name().clone();
        if self.contains(&name) {
            return Outcome::complete(DeclarationPlan::DuplicateName { name });
        }
        Outcome::complete(DeclarationPlan::Prepared(PreparedDeclarationAdmission {
            schema: DECLARATION_PLAN_SCHEMA,
            info: Arc::new(info),
            provisional_digest,
            usage,
            base_constants: self.constants.clone(),
            base_layer: self.base_layer.clone(),
            admission_weight: u64::try_from(usage.expanded_weight).unwrap_or(u64::MAX),
            collision_budget,
        }))
    }

    /// Register an extension with its declared contracts.
    pub fn register_extension(
        &self,
        descriptor: ExtensionDescriptor,
    ) -> Result<Environment, EnvError> {
        let name = descriptor.name.clone();
        if self.extension(&name).is_some() {
            return Err(EnvError::DuplicateExtension { name });
        }
        Ok(Environment::of(EnvironmentState {
            constants: self.constants.clone(),
            digests: self.digests.clone(),
            extensions: self.extensions.insert(
                name,
                RegisteredExtension::shared(ExtensionState::new(descriptor)),
            ),
            metadata_validation: self.metadata_validation.clone(),
            assumptions: self.assumptions.clone(),
            base_layer: self.base_layer.clone(),
            base_merged_digests: self.base_merged_digests.clone(),
            lineage: self.lineage.clone(),
            observer: self.observer.clone(),
        }))
    }

    /// Install pre-built extension journals in bulk on a sealed base-layered
    /// environment (fails closed on duplicate extension names).
    pub fn with_extensions_bulk(
        &self,
        states: impl IntoIterator<Item = ExtensionState>,
    ) -> Result<Environment, EnvError> {
        let mut extensions = self.extensions.clone();
        for state in states {
            let name = state.descriptor.name.clone();
            if extensions.contains_key(&name) {
                return Err(EnvError::DuplicateExtension { name });
            }
            extensions = extensions.insert(name, RegisteredExtension::shared(state));
        }
        Ok(Environment::of(EnvironmentState {
            constants: self.constants.clone(),
            digests: self.digests.clone(),
            extensions,
            metadata_validation: self.metadata_validation.clone(),
            assumptions: self.assumptions.clone(),
            base_layer: self.base_layer.clone(),
            base_merged_digests: self.base_merged_digests.clone(),
            lineage: self.lineage.clone(),
            observer: self.observer.clone(),
        }))
    }

    /// Append one replay entry to a registered extension.
    pub fn push_extension_entry(
        &self,
        extension: &Name,
        payload: impl Into<Arc<[u8]>>,
    ) -> Result<Environment, EnvError> {
        let Some(journal) = self.registered(extension) else {
            return Err(EnvError::UnknownExtension {
                name: extension.clone(),
            });
        };
        let next = journal.state.push_entry(payload);
        let next = RegisteredExtension::validated_in(journal.validation.clone(), next);
        Ok(Environment::of(EnvironmentState {
            constants: self.constants.clone(),
            digests: self.digests.clone(),
            extensions: self.extensions.insert(extension.clone(), next),
            metadata_validation: self.metadata_validation.clone(),
            assumptions: self.assumptions.clone(),
            base_layer: self.base_layer.clone(),
            base_merged_digests: self.base_merged_digests.clone(),
            lineage: self.lineage.clone(),
            observer: self.observer.clone(),
        }))
    }

    /// Append the `rows` of `journal` to the extension of that name, which is registered first if
    /// it is not. The same as [`Self::register_extension`] and one [`Self::push_extension_entry`]
    /// for each row.
    pub fn with_rows_of(
        &self,
        journal: &ExtensionState,
        rows: std::ops::Range<usize>,
    ) -> Result<Environment, EnvError> {
        let name = &journal.descriptor.name;
        let registered = match self.registered(name) {
            Some(known) if known.state.descriptor != journal.descriptor => {
                return Err(EnvError::Checkpoint(CheckpointError::ContractMismatch {
                    expected: known.state.descriptor.clone(),
                    actual: journal.descriptor.clone(),
                }));
            }
            known => known,
        };
        let (validation, mut state) = match registered {
            Some(known) => (known.validation.clone(), known.state.clone()),
            None => (None, ExtensionState::new(journal.descriptor.clone())),
        };
        for row in journal.entries_from(rows.start).take(rows.len()) {
            state = state.push_entry(Arc::clone(&row.payload));
        }
        let next = RegisteredExtension::validated_in(validation, state);
        Ok(Environment::of(EnvironmentState {
            constants: self.constants.clone(),
            digests: self.digests.clone(),
            extensions: self.extensions.insert(name.clone(), next),
            metadata_validation: self.metadata_validation.clone(),
            assumptions: self.assumptions.clone(),
            base_layer: self.base_layer.clone(),
            base_merged_digests: self.base_merged_digests.clone(),
            lineage: self.lineage.clone(),
            observer: self.observer.clone(),
        }))
    }

    pub fn extension(&self, name: &Name) -> Option<&ExtensionState> {
        self.registered(name).map(|registered| &registered.state)
    }

    fn registered(&self, name: &Name) -> Option<&RegisteredExtension> {
        if let Some(observer) = &self.observer {
            observer.journal(name);
        }
        self.extensions.get(name).map(Arc::as_ref)
    }

    /// Replace one registered extension slot with the exact immutable state from
    /// `base` (or an empty state with the same descriptor if `base` did not register
    /// it), preserving `Arc` payload sharing for every inherited entry.
    pub fn reset_extension_from(
        &self,
        base: &Environment,
        name: &Name,
    ) -> Result<Environment, EnvError> {
        let Some(current) = self.extension(name) else {
            return Err(EnvError::UnknownExtension { name: name.clone() });
        };
        let replacement = match base.extensions.get(name) {
            Some(prior) => {
                if prior.state.descriptor != current.descriptor {
                    return Err(EnvError::Checkpoint(CheckpointError::ContractMismatch {
                        expected: current.descriptor.clone(),
                        actual: prior.state.descriptor.clone(),
                    }));
                }
                Arc::clone(prior)
            }
            None => RegisteredExtension::shared(ExtensionState::new(current.descriptor.clone())),
        };
        Ok(Environment::of(EnvironmentState {
            constants: self.constants.clone(),
            digests: self.digests.clone(),
            extensions: self.extensions.insert(name.clone(), replacement),
            metadata_validation: self.metadata_validation.clone(),
            assumptions: self.assumptions.clone(),
            base_layer: self.base_layer.clone(),
            base_merged_digests: self.base_merged_digests.clone(),
            lineage: self.lineage.clone(),
            observer: self.observer.clone(),
        }))
    }

    /// Capture one registered extension under its declared checkpoint contract.
    /// A suffix base is another immutable environment snapshot; full-journal mode
    /// requires `None` and carries no ambient extension history.
    /// Cancellation is threaded through because capture proves ancestry by exact
    /// comparison when the digest accelerator only passes, and an input-sized proof a
    /// caller has withdrawn from must be abandonable. Exhaustion and cancellation are
    /// FL-INV-07 non-answers and arrive as [`Outcome::Inconclusive`]; a wrong descriptor
    /// or a non-prefix base is a completed verdict and arrives as `Err` inside
    /// [`Outcome::Complete`] (bead `fln-extension-history-checkpoint-identity-41s`).
    pub fn checkpoint_extension(
        &self,
        extension: &Name,
        base: Option<&Environment>,
        limits: CheckpointLimits,
        proof: ProofBudget,
        epoch: &ModuleEpoch,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Outcome<Result<ExtensionCheckpoint, EnvError>> {
        let Some(state) = self.extension(extension) else {
            return Outcome::complete(Err(EnvError::UnknownExtension {
                name: extension.clone(),
            }));
        };
        let base_state = match base {
            Some(base) => match base.extension(extension) {
                Some(state) => Some(state),
                None => {
                    return Outcome::complete(Err(EnvError::UnknownExtension {
                        name: extension.clone(),
                    }));
                }
            },
            None => None,
        };
        state
            .try_checkpoint(base_state, limits, proof, epoch, cancellation)
            .map_complete(|captured| captured.map_err(EnvError::Checkpoint))
    }

    /// Apply a checkpoint to the matching registry slot and return a new isolated
    /// environment snapshot. Declarations and unrelated extensions remain shared.
    /// Non-answers are threaded for the same reason as
    /// [`Environment::checkpoint_extension`]: restore proves base identity by exact
    /// comparison when structural identity does not apply, and a cancelled or exhausted
    /// proof reached no verdict about the checkpoint.
    pub fn apply_extension_checkpoint(
        &self,
        checkpoint: &ExtensionCheckpoint,
        limits: CheckpointLimits,
        proof: ProofBudget,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Outcome<Result<Environment, EnvError>> {
        let name = &checkpoint.descriptor().name;
        let Some(journal) = self.registered(name) else {
            return Outcome::complete(Err(EnvError::UnknownExtension { name: name.clone() }));
        };
        let registered = &journal.state;
        if checkpoint.mode() == CheckpointSemantics::FullJournal
            && registered.descriptor != *checkpoint.descriptor()
        {
            let error = if registered.descriptor.name != checkpoint.descriptor().name {
                CheckpointError::ExtensionNameMismatch {
                    expected: checkpoint.descriptor().name.clone(),
                    actual: registered.descriptor.name.clone(),
                }
            } else {
                CheckpointError::ContractMismatch {
                    expected: checkpoint.descriptor().clone(),
                    actual: registered.descriptor.clone(),
                }
            };
            return Outcome::complete(Err(EnvError::Checkpoint(error)));
        }
        let base = match checkpoint.mode() {
            CheckpointSemantics::JournalSuffix => Some(registered),
            CheckpointSemantics::FullJournal => None,
        };
        ExtensionState::try_restore(base, checkpoint, limits, proof, cancellation).map_complete(
            |restored| {
                restored
                    .map(|state| {
                        let validation = journal.validation.clone();
                        let restored = RegisteredExtension::validated_in(validation, state);
                        Environment::of(EnvironmentState {
                            constants: self.constants.clone(),
                            digests: self.digests.clone(),
                            extensions: self.extensions.insert(name.clone(), restored),
                            metadata_validation: self.metadata_validation.clone(),
                            assumptions: self.assumptions.clone(),
                            base_layer: self.base_layer.clone(),
                            base_merged_digests: self.base_merged_digests.clone(),
                            lineage: self.lineage.clone(),
                            observer: self.observer.clone(),
                        })
                    })
                    .map_err(EnvError::Checkpoint)
            },
        )
    }

    /// The canonical content digest of one constant (Domain::DeclContent): the
    /// deterministic projection the logical root aggregates. Byte-level olean parity
    /// is the codec's business; this digest is FrankenLean's own identity.
    #[forbid(clippy::as_conversions)]
    /// Each expression enters as its Merkle root ([`ExprMerkle`]), so a heavily
    /// shared term is hashed once per distinct node rather than once per occurrence:
    /// its tree encoding ran to hundreds of megabytes (bead
    /// fln-merkle-decl-digest-80ni), and materializing that encoding had made one
    /// digest a multi-gigabyte allocation (bead fln-frontier-oom-abort-w9dx).
    pub fn decl_content_digest(info: &ConstantInfo) -> Digest {
        let mut merkle = ExprMerkle::new_digest_only();
        let mut w = CanonHasher::new(Domain::DeclContent);
        Environment::write_decl_content(info, &mut w, &mut merkle);
        w.finish()
    }

    /// [`Self::decl_content_digest`] and [`Self::decl_content_len`] from one Merkle
    /// walk: the stream is hashed as it is written, and its length is counted as it
    /// is hashed.
    fn decl_content_digest_and_len(info: &ConstantInfo) -> (Digest, usize) {
        let mut merkle = ExprMerkle::new();
        let mut w = CanonHasher::new(Domain::DeclContent);
        Environment::write_decl_content(info, &mut w, &mut merkle);
        let stream = w.written();
        let records = usize::try_from(merkle.record_bytes()).unwrap_or(usize::MAX);
        (w.finish(), stream.saturating_add(records))
    }

    /// The bytes the digest is over: the declaration's own stream, plus each distinct
    /// expression-node record once. A function of the declaration's content, not of
    /// how its terms are shared in memory.
    fn decl_content_len(info: &ConstantInfo) -> usize {
        let mut merkle = ExprMerkle::new();
        let mut w = CanonWriter::counting();
        Environment::write_decl_content(info, &mut w, &mut merkle);
        let records = usize::try_from(merkle.record_bytes()).unwrap_or(usize::MAX);
        w.written().saturating_add(records)
    }

    /// The declaration's own `Domain::DeclContent` stream, with each expression as its
    /// 32-byte Merkle root.
    ///
    /// One encoder, so the digest and the canonical-byte usage fact cannot diverge — a
    /// measured byte count taken from a second implementation would be a fact about the
    /// wrong bytes (bead `franken_lean-j8h`).
    #[cfg(test)]
    fn decl_content_bytes(info: &ConstantInfo) -> Vec<u8> {
        let mut merkle = ExprMerkle::new();
        let mut w = CanonWriter::new();
        Environment::write_decl_content(info, &mut w, &mut merkle);
        w.into_bytes()
    }

    /// The one encoder behind the digest, the length and the stored bytes.
    fn write_decl_content<'info>(
        info: &'info ConstantInfo,
        w: &mut CanonWriter,
        merkle: &mut ExprMerkle<'info>,
    ) {
        w.str(info.kind_name());
        info.name().write_body(w);
        let base = info.constant_val();
        w.u64(usize_to_u64(base.level_params.len()));
        for p in &base.level_params {
            p.write_body(w);
        }
        w.digest(&merkle.root(&base.type_));
        match info {
            ConstantInfo::Axiom(v) => w.bool(v.is_unsafe),
            ConstantInfo::Defn(v) => {
                w.digest(&merkle.root(&v.value));
                match v.hints {
                    ReducibilityHints::Opaque => w.u8(0),
                    ReducibilityHints::Abbrev => w.u8(1),
                    ReducibilityHints::Regular(h) => {
                        w.u8(2);
                        w.u32(h);
                    }
                }
                w.u8(definition_safety_tag(v.safety));
                write_mutual_membership(w, &v.all);
            }
            ConstantInfo::Thm(v) => {
                w.digest(&merkle.root(&v.value));
                write_mutual_membership(w, &v.all);
            }
            ConstantInfo::Opaque(v) => {
                w.digest(&merkle.root(&v.value));
                w.bool(v.is_unsafe);
                write_mutual_membership(w, &v.all);
            }
            ConstantInfo::Quot(v) => w.u8(quot_kind_tag(v.kind)),
            ConstantInfo::Induct(v) => {
                w.u32(v.num_params);
                w.u32(v.num_indices);
                w.u32(v.num_nested);
                w.bool(v.is_rec);
                w.bool(v.is_unsafe);
                w.bool(v.is_reflexive);
                w.u64(usize_to_u64(v.ctors.len()));
                for n in &v.ctors {
                    n.write_body(w);
                }
                // The mutual-inductive block is part of the declaration's content
                // (as it is for `Defn`/`Thm`): two inductives identical except for
                // their block grouping are distinct declarations and must not share
                // a content digest.
                write_mutual_membership(w, &v.all);
            }
            ConstantInfo::Ctor(v) => {
                v.induct.write_body(w);
                w.u32(v.cidx);
                w.u32(v.num_params);
                w.u32(v.num_fields);
                w.bool(v.is_unsafe);
            }
            ConstantInfo::Rec(v) => {
                w.u32(v.num_params);
                w.u32(v.num_indices);
                w.u32(v.num_motives);
                w.u32(v.num_minors);
                w.bool(v.k);
                w.bool(v.is_unsafe);
                w.u64(usize_to_u64(v.rules.len()));
                for rule in &v.rules {
                    rule.ctor.write_body(w);
                    w.u32(rule.nfields);
                    w.digest(&merkle.root(&rule.rhs));
                }
                // The mutual block is content here too (mirrors `Defn`/`Thm`).
                write_mutual_membership(w, &v.all);
            }
        }
    }

    fn insert_base_merged_digest(
        &self,
        name: Name,
        named: NamedDigest,
    ) -> Option<DeclarationDigests> {
        let base = self.base_layer.as_ref()?;
        if let Some(existing) = &self.base_merged_digests {
            return Some(existing.insert(name, named));
        }
        let base_digests = base.hydrated_digests_if_loaded()?;
        let mut merged = base_digests.clone();
        for (existing_name, existing_named) in self.digests.entries.iter() {
            merged = merged.insert(existing_name.clone(), existing_named.clone());
        }
        Some(merged.insert(name, named))
    }

    fn merged_digests_owned(&self) -> DeclarationDigests {
        let Some(base) = &self.base_layer else {
            return self.digests.clone();
        };
        if let Some(merged) = &self.base_merged_digests {
            return merged.clone();
        }
        let mut merged = match base.hydrated_digests() {
            Ok(base_digests) => base_digests.clone(),
            Err(_) => {
                // Fail-closed fallback: recompute digests from base overlay if blob unreadable.
                let mut rebuilt = DeclarationDigests::default();
                for slot in 0..base.overlay.count() {
                    if let Some((name, info)) = u32::try_from(slot)
                        .ok()
                        .and_then(|s| base.overlay.slot_pair(s))
                    {
                        let d = Environment::decl_content_digest(info);
                        rebuilt = rebuilt.insert(name.clone(), NamedDigest::new(d));
                    }
                }
                rebuilt
            }
        };
        for (name, named) in self.digests.entries.iter() {
            merged = merged.insert(name.clone(), named.clone());
        }
        merged
    }

    /// The logical root of this commit (`pmap-merkle/2`, `Domain::LogicalRootPmapMerkle`,
    /// bead `U5`): incremental $O(\log_{32} N)$ declaration Merkle HAMT root + sorted extension
    /// deltas + order-sensitive options — and nothing else (wall-clock, paths, and schedule
    /// have no way in).
    pub fn logical_root(&self, options: &KVMap) -> LogicalRoot {
        self.observe_every_constant();
        let (decl_count, decls_root) = match &self.base_layer {
            None => (self.digests.len(), self.digests.merkle_root()),
            Some(base) if self.constants.is_empty() => {
                (base.overlay.count(), base.overlay.decls_merkle_root())
            }
            Some(base) => {
                if let Some(merged) = &self.base_merged_digests {
                    (merged.len(), merged.merkle_root())
                } else if self.digests.len() <= 128
                    && base.hydrated_digests_at_hand().is_none()
                    && let Ok((merged_len, merged_root)) =
                        merkle_root_merged_over_declaration_blob(base.digests_blob(), &self.digests)
                {
                    (merged_len, merged_root)
                } else {
                    let merged = self.merged_digests_owned();
                    (merged.len(), merged.merkle_root())
                }
            }
        };
        if self.extensions.is_empty() {
            return pmap_merkle_logical_root(
                decl_count,
                decls_root,
                0,
                std::iter::empty(),
                Some(options),
            );
        }
        let mut extensions: Vec<_> = self
            .extensions
            .iter()
            .map(|(name, registered)| registered.root_entry(name))
            .collect();
        extensions.sort_unstable_by(|left, right| left.0.cmp(right.0));
        pmap_merkle_logical_root(
            decl_count,
            decls_root,
            extensions.len(),
            extensions,
            Some(options),
        )
    }

    /// [`Self::logical_root`], to be computed when somebody reads it.
    pub fn deferred_root(&self, options: &KVMap) -> DeferredRoot {
        DeferredRoot(Arc::new(RootInput {
            root: OnceLock::new(),
            of: Some((self.clone(), options.clone())),
        }))
    }

    /// Legacy v1 logical root (`Domain::LogicalRoot`, full $O(N \log N)$ sorted stream via
    /// [`LogicalRootPrefix`]), retained for explicit legacy receipt verification,
    /// `--logical-root-v1` differential rollback, and paired benchmarks (`U5`).
    pub fn logical_root_v1(&self, options: &KVMap) -> LogicalRoot {
        self.observe_every_constant();
        let owned_merged;
        let digests_ref = if self.base_layer.is_some() {
            owned_merged = self.merged_digests_owned();
            &owned_merged
        } else {
            &self.digests
        };
        let prefix = digests_ref.prefix();
        let mut extensions: Vec<_> = self
            .extensions
            .iter()
            .map(|(name, registered)| registered.root_entry(name))
            .collect();
        extensions.sort_unstable_by(|left, right| left.0.cmp(right.0));
        prefix.finish(extensions.len(), extensions, options)
    }

    /// From-scratch canonical recomputation of [`Self::logical_root`] (verification oracle).
    pub fn recompute_logical_root_from_scratch(&self, options: &KVMap) -> LogicalRoot {
        self.observe_every_constant();
        let owned_merged;
        let digests_ref = if self.base_layer.is_some() {
            owned_merged = self.merged_digests_owned();
            &owned_merged
        } else {
            &self.digests
        };
        let decls_root = digests_ref.entries.recompute_root_digest_from_scratch();
        let mut extensions: Vec<_> = self
            .extensions
            .iter()
            .map(|(name, registered)| registered.root_entry(name))
            .collect();
        extensions.sort_unstable_by(|left, right| left.0.cmp(right.0));
        pmap_merkle_logical_root(
            digests_ref.len(),
            decls_root,
            extensions.len(),
            extensions,
            Some(options),
        )
    }

    /// The operational-metadata root: host facts, paths, timings — everything the
    /// logical root deliberately excludes, digested separately so receipts can carry
    /// both without ever mixing them.
    pub fn operational_root(metadata: &KVMap) -> Digest {
        hash(Domain::OperationalMeta, &metadata.to_canonical_bytes())
    }
}

/// The logical root of a snapshot that has it computed on the first reading. Publishing a
/// declaration needs no root; the receipt of a module or an artifact does, and most programs
/// write neither. The snapshot is immutable, so when the root is read does not matter.
#[derive(Clone)]
pub struct DeferredRoot(Arc<RootInput>);

struct RootInput {
    root: OnceLock<LogicalRoot>,
    /// What to compute it from, unless it is known from the start.
    of: Option<(Environment, KVMap)>,
}

impl DeferredRoot {
    pub fn get(&self) -> LogicalRoot {
        *self.0.root.get_or_init(|| {
            let (environment, options) = self.0.of.as_ref().expect("an unknown root has a source");
            environment.logical_root(options)
        })
    }
}

impl From<LogicalRoot> for DeferredRoot {
    fn from(root: LogicalRoot) -> Self {
        Self(Arc::new(RootInput {
            root: OnceLock::from(root),
            of: None,
        }))
    }
}

impl std::fmt::Debug for DeferredRoot {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.get().fmt(f)
    }
}

impl PartialEq for DeferredRoot {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0) || self.get() == other.get()
    }
}

impl Eq for DeferredRoot {}

impl PartialEq<LogicalRoot> for DeferredRoot {
    fn eq(&self, other: &LogicalRoot) -> bool {
        self.get() == *other
    }
}

impl PartialEq<DeferredRoot> for LogicalRoot {
    fn eq(&self, other: &DeferredRoot) -> bool {
        *self == other.get()
    }
}

/// Non-authoritative environment wrapper for `--provisional` frontier exploration
/// (bead `fln-provisional-frontier-vf32`, FL-INV-02 / FL-INV-06 / FL-INV-07).
///
/// An assumption is **never** an admission: `ProvisionalEnvironment` is a distinct
/// type that cannot be converted back into an authoritative [`Environment`] or
/// `Admitted` engine. Its inner [`Environment`] is poisoned with the exact set of
/// unchecked assumed constant names so that any successor produced by K1/checker
/// review retains `has_assumptions() == true`, and every receipt, import-reuse,
/// and `.olean` publisher refuses it unconditionally.
#[derive(Debug, Clone, PartialEq)]
pub struct ProvisionalEnvironment {
    inner: Environment,
}

impl ProvisionalEnvironment {
    /// Start a provisional workspace from an admitted base environment.
    pub fn from_admitted(environment: Environment) -> Self {
        Self { inner: environment }
    }

    /// Borrow the underlying environment strictly for read-only K1 / independent-checker
    /// declaration checks. Any successor environment published from this borrow
    /// automatically inherits `has_assumptions()`.
    pub fn as_check_environment(&self) -> &Environment {
        &self.inner
    }

    /// Wrap a successor [`Environment`] returned by checking a declaration against
    /// [`Self::as_check_environment`], preserving all existing assumptions.
    pub fn with_checked_successor(&self, mut checked: Environment) -> Result<Self, EnvError> {
        if let Some(existing) = &self.inner.assumptions
            && !existing.is_empty()
        {
            let merged = match &checked.assumptions {
                Some(next) if existing.is_subset(next) => Arc::clone(next),
                Some(next) => {
                    let mut combined = (**existing).clone();
                    combined.extend(next.iter().cloned());
                    Arc::new(combined)
                }
                None => Arc::clone(existing),
            };
            checked.state_mut().assumptions = Some(merged);
        }
        Ok(Self { inner: checked })
    }

    /// Insert an atomic unit of unchecked declarations (a single declaration, or an
    /// entire mutual/inductive/quotient block — never a partial block) as provisional
    /// assumptions. Records every newly inserted constant name in `assumptions`.
    pub fn assume_constants(&self, constants: &[ConstantInfo]) -> Result<Self, EnvError> {
        let mut next = self.inner.clone();
        let mut assumed = next.assumptions.as_deref().cloned().unwrap_or_default();
        for info in constants {
            let name = info.name().clone();
            if let Some(existing) = next.constants.get(&name) {
                if existing.as_ref() == info {
                    continue;
                }
                return Err(EnvError::DuplicateDeclaration { name });
            }
            let digest = Environment::decl_content_digest(info);
            let named = NamedDigest::new(digest);
            let merged = next.insert_base_merged_digest(name.clone(), named.clone());
            let state = next.state_mut();
            state.base_merged_digests = merged;
            state.digests = state.digests.insert(name.clone(), named);
            state.constants = state.constants.insert(name.clone(), Arc::new(info.clone()));
            state.lineage = state.lineage.advance(name.clone());
            assumed.insert(name);
        }
        if !assumed.is_empty() {
            next.state_mut().assumptions = Some(Arc::new(assumed));
        }
        Ok(Self { inner: next })
    }

    /// Merge an entry produced by an earlier Phase-1 or Phase-2 module. If `assumed`
    /// is true (or if `self` already holds assumptions), the poison flag is preserved.
    pub fn merge_entry(&self, entry: EnvironmentEntry, assumed: bool) -> Result<Self, EnvError> {
        let name = entry.info.name().clone();
        if let Some(existing) = self.inner.constants.get(&name) {
            if existing.as_ref() == entry.info.as_ref() {
                if assumed && !self.inner.is_assumed(&name) {
                    let mut next = self.inner.clone();
                    let mut set = next.assumptions.as_deref().cloned().unwrap_or_default();
                    set.insert(name);
                    next.state_mut().assumptions = Some(Arc::new(set));
                    return Ok(Self { inner: next });
                }
                return Ok(self.clone());
            }
            return Err(EnvError::DuplicateDeclaration { name });
        }
        let mut next = self.inner.with_entry(entry)?;
        if assumed {
            let mut set = next.assumptions.as_deref().cloned().unwrap_or_default();
            set.insert(name);
            next.state_mut().assumptions = Some(Arc::new(set));
        }
        Ok(Self { inner: next })
    }

    /// Mark a batch of already-present declaration names as provisional assumptions
    /// in a single persistent update.
    pub fn mark_assumed_batch(&self, names: impl IntoIterator<Item = Name>) -> Self {
        let mut iter = names.into_iter().peekable();
        if iter.peek().is_none() {
            return self.clone();
        }
        let mut next = self.inner.clone();
        let mut set = next.assumptions.as_deref().cloned().unwrap_or_default();
        set.extend(iter);
        if !set.is_empty() {
            next.state_mut().assumptions = Some(Arc::new(set));
        }
        Self { inner: next }
    }

    pub fn has_assumptions(&self) -> bool {
        self.inner.has_assumptions()
    }

    pub fn assumed_count(&self) -> usize {
        self.inner.assumed_count()
    }

    pub fn is_assumed(&self, name: &Name) -> bool {
        self.inner.is_assumed(name)
    }

    pub fn assumed_names(&self) -> impl Iterator<Item = &Name> {
        self.inner.assumed_names()
    }

    pub fn contains(&self, name: &Name) -> bool {
        self.inner.contains(name)
    }

    pub fn find(&self, name: &Name) -> Option<&ConstantInfo> {
        self.inner.find(name)
    }

    pub fn entry(&self, name: &Name) -> Option<EnvironmentEntry> {
        self.inner.entry(name)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::constants::{
        AxiomVal, ConstantVal, ConstructorVal, DefinitionVal, InductiveVal, OpaqueVal, QuotVal,
        RecursorRule, RecursorVal, TheoremVal,
    };
    use crate::pmap::CollisionResource;
    use fln_core::expr::{BinderInfo, Expr, ExprNode, Literal};
    use fln_core::level::Level;
    use fln_core::options::DataValue;
    use fln_core::outcome::{Authority, CacheAdmission, InconclusiveCause};
    use fln_hash::root::LogicalRootBuilder;
    use std::collections::HashSet;

    fn n(s: &str) -> Name {
        Name::str(Name::anonymous(), s)
    }

    fn axiom(name: &str) -> ConstantInfo {
        ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: n(name),
                level_params: vec![],
                type_: Expr::sort(Level::zero()),
            },
            is_unsafe: false,
        })
    }

    #[test]
    fn an_entry_carries_its_digest_into_another_environment() {
        let source = Environment::new()
            .add_decl(axiom("alpha"))
            .expect("unique")
            .add_decl(axiom("beta"))
            .expect("unique");
        let alpha = source.entry(&n("alpha")).expect("present");
        assert_eq!(alpha.declaration(), &axiom("alpha"));
        assert_eq!(
            alpha.digest(),
            Environment::decl_content_digest(&axiom("alpha"))
        );
        assert!(source.entry(&n("gamma")).is_none());

        // Carried entries build the same environment, root included, as
        // re-adding the declarations would.
        let carried = Environment::new()
            .with_entry(alpha.clone())
            .expect("unique")
            .with_entry(source.entry(&n("beta")).expect("present"))
            .expect("unique");
        assert_eq!(carried, source);
        assert_eq!(
            carried.logical_root(&KVMap::new()),
            source.logical_root(&KVMap::new())
        );
        assert!(matches!(
            carried.with_entry(alpha),
            Err(EnvError::DuplicateDeclaration { name }) if name == n("alpha")
        ));
    }

    /// `earlier` as a reader sees it, and what later environment answers it the same way.
    fn world() -> Environment {
        Environment::new()
            .register_extension(descriptor("read"))
            .unwrap()
            .register_extension(descriptor("other"))
            .unwrap()
            .add_decl(axiom("here"))
            .unwrap()
    }

    #[test]
    fn a_present_constant_is_no_reason_to_look_again() {
        let earlier = world();
        let (observed, log) = earlier.observed();
        assert!(observed.find(&n("here")).is_some());
        assert!(observed.contains(&n("here")));
        assert!(observed.statement(&n("here")).is_some());
        assert_eq!(observed.is_thm(&n("here")), Some(false));
        assert!(!log.was_absent(&n("here")));
        let later = earlier
            .add_decl(axiom("new"))
            .unwrap()
            .push_extension_entry(&n("other"), vec![1])
            .unwrap();
        assert!(earlier.answers_as(&earlier, &log));
        assert!(later.answers_as(&earlier, &log));
    }

    #[test]
    fn every_reader_of_one_constant_records_that_it_is_absent() {
        type Reader = fn(&Environment, &Name);
        let readers: [(&str, Reader); 17] = [
            ("find", |env, name| assert!(env.find(name).is_none())),
            ("contains", |env, name| assert!(!env.contains(name))),
            ("statement", |env, name| {
                assert!(env.statement(name).is_none());
            }),
            ("find_defn", |env, name| {
                assert!(env.find_defn(name).is_none());
            }),
            ("is_defn", |env, name| assert!(env.is_defn(name).is_none())),
            ("is_thm", |env, name| assert!(env.is_thm(name).is_none())),
            ("is_ctor", |env, name| assert!(env.is_ctor(name).is_none())),
            ("is_defn_or_opaque", |env, name| {
                assert!(env.is_defn_or_opaque(name).is_none());
            }),
            ("is_non_mutual_defn", |env, name| {
                assert!(env.is_non_mutual_defn(name).is_none());
            }),
            ("is_valid_instance_class", |env, name| {
                assert_ne!(env.is_valid_instance_class(name), Some(true));
            }),
            ("is_safe_abbrev_defn", |env, name| {
                assert_ne!(env.is_safe_abbrev_defn(name), Some(true));
            }),
            ("decl_digest", |env, name| {
                assert!(env.decl_digest(name).is_none());
            }),
            ("entry", |env, name| assert!(env.entry(name).is_none())),
            ("has_delta_constant", |env, name| {
                assert!(!env.has_delta_constant(name));
            }),
            ("is_pure_base_constant", |env, name| {
                assert!(!env.is_pure_base_constant(name));
            }),
            ("base_instance_type_head", |env, name| {
                assert!(env.base_instance_type_head(name, &mut 9).is_none());
            }),
            ("base_class_forall_sort_arity", |env, name| {
                assert!(env.base_class_forall_sort_arity(name, &mut 9).is_none());
            }),
        ];
        let earlier = world();
        let with_new = earlier.add_decl(axiom("new")).unwrap();
        let with_another = earlier.add_decl(axiom("another")).unwrap();
        for (reader, read) in readers {
            let (observed, log) = earlier.observed();
            read(&observed, &n("new"));
            assert!(log.was_absent(&n("new")), "{reader}");
            assert!(!with_new.answers_as(&earlier, &log), "{reader}");
            assert!(with_another.answers_as(&earlier, &log), "{reader}");
        }
    }

    #[test]
    fn a_reader_of_all_constants_answers_for_no_later_one() {
        type Reader = fn(&Environment);
        let readers: [(&str, Reader); 9] = [
            ("constants", |env| assert_eq!(env.constants().count(), 1)),
            ("constant_names", |env| {
                assert_eq!(env.constant_names().count(), 1);
            }),
            ("delta_constant_names", |env| {
                assert_eq!(env.delta_constant_names().count(), 1);
            }),
            ("ctors_and_inducts", |env| {
                assert_eq!(env.ctors_and_inducts().count(), 0);
            }),
            ("ctors_matching_leaves", |env| {
                let leaves = std::collections::HashSet::new();
                assert_eq!(env.ctors_matching_leaves(&leaves, false).count(), 0);
            }),
            ("constants_added_since", |env| {
                assert_eq!(env.constants_added_since(&Environment::new()).count(), 1);
            }),
            ("logical_root", |env| {
                env.logical_root(&KVMap::new());
            }),
            ("logical_root_v1", |env| {
                env.logical_root_v1(&KVMap::new());
            }),
            ("recompute_logical_root_from_scratch", |env| {
                env.recompute_logical_root_from_scratch(&KVMap::new());
            }),
        ];
        let earlier = world();
        let later = earlier.add_decl(axiom("new")).unwrap();
        for (reader, read) in readers {
            let (observed, log) = earlier.observed();
            read(&observed);
            assert!(earlier.answers_as(&earlier, &log), "{reader}");
            assert!(!later.answers_as(&earlier, &log), "{reader}");
        }
    }

    #[test]
    fn a_reader_of_a_journal_answers_while_that_journal_stands() {
        type Reader = fn(&Environment, &Environment);
        let readers: [(&str, bool, Reader); 8] = [
            ("extension", false, |env, _| {
                assert!(env.extension(&n("read")).is_some());
            }),
            ("metadata_validation_entries", false, |env, _| {
                assert_eq!(env.metadata_validation_entries(&n("read")).count(), 0);
            }),
            ("metadata_validation_prefix", false, |env, _| {
                assert!(env.metadata_validation_prefix(&n("read")).is_some());
            }),
            ("register_extension", false, |env, _| {
                assert!(env.register_extension(descriptor("read")).is_err());
            }),
            ("preserves_extensions_from", false, |env, earlier| {
                assert!(env.preserves_extensions_from(earlier, &[&n("read")]));
            }),
            ("preserves_journals_from", true, |env, earlier| {
                assert!(env.preserves_journals_from(earlier));
            }),
            ("has_same_extensions", true, |env, earlier| {
                assert!(env.has_same_extensions(earlier));
            }),
            ("extensions", true, |env, _| {
                assert_eq!(env.extensions().count(), 2);
            }),
        ];
        let earlier = world();
        let push = |journal: &str| earlier.push_extension_entry(&n(journal), vec![1]).unwrap();
        for (reader, all, read) in readers {
            let (observed, log) = earlier.observed();
            read(&observed, &earlier);
            assert!(earlier.answers_as(&earlier, &log), "{reader}");
            assert!(!push("read").answers_as(&earlier, &log), "{reader}");
            assert_eq!(push("other").answers_as(&earlier, &log), !all, "{reader}");
            let declared = earlier.add_decl(axiom("new")).unwrap();
            assert!(declared.answers_as(&earlier, &log), "{reader}");
        }
        // A journal that was not there when it was asked for.
        let (observed, log) = earlier.observed();
        assert!(observed.extension(&n("third")).is_none());
        let third = earlier.register_extension(descriptor("third")).unwrap();
        assert!(!third.answers_as(&earlier, &log));
    }

    #[test]
    fn a_vouched_journal_may_have_grown_and_nothing_else_is_excused() {
        let earlier = world();
        let (observed, log) = earlier.observed();
        assert!(observed.extension(&n("read")).is_some());
        assert!(observed.find(&n("missing")).is_none());
        let read = |journal: &Name| *journal == n("read");
        let grown = earlier.push_extension_entry(&n("read"), vec![1]).unwrap();
        assert!(!grown.answers_as_vouched(&earlier, &log, |_| false));
        assert!(!grown.answers_as_vouched(&earlier, &log, |journal| *journal == n("other")));
        assert!(grown.answers_as_vouched(&earlier, &log, read));
        let declared = grown.add_decl(axiom("new")).unwrap();
        assert!(declared.answers_as_vouched(&earlier, &log, read));
        // A name looked for in vain is there now, or the environment is of another line.
        let found = grown.add_decl(axiom("missing")).unwrap();
        assert!(!found.answers_as_vouched(&earlier, &log, |_| true));
        assert!(!world().answers_as_vouched(&earlier, &log, |_| true));
        // Another journal that was read is not covered by the first.
        assert!(observed.extension(&n("other")).is_some());
        let both = grown.push_extension_entry(&n("other"), vec![1]).unwrap();
        assert!(!both.answers_as_vouched(&earlier, &log, read));
        // Whoever read all journals depends on more than the vouched one.
        assert_eq!(observed.extensions().count(), 2);
        assert!(!grown.answers_as_vouched(&earlier, &log, read));
    }

    #[test]
    fn what_a_cache_hides_is_reported_to_the_reader_it_serves() {
        let earlier = world();
        let hidden = BTreeSet::from([n("new")]);
        let (observed, log) = earlier.observed();
        // The cached table was decoded without a reader, or for another one: never "the same
        // snapshot", so the cache must name what the table depends on.
        assert!(!observed.has_same_snapshot(&earlier));
        assert!(!observed.has_same_declarations(&earlier));
        let (other, _) = earlier.observed();
        assert!(!observed.has_same_snapshot(&other));
        assert!(observed.has_same_snapshot(&observed.clone()));
        assert!(observed.hidden_names_still_absent(&earlier, &hidden));
        assert!(log.was_absent(&n("new")));
        let later = earlier.add_decl(axiom("new")).unwrap();
        assert!(!later.answers_as(&earlier, &log));
    }

    #[test]
    fn a_derived_environment_reports_to_the_same_log() {
        let earlier = world();
        let (observed, log) = earlier.observed();
        let derived = observed
            .add_decl(axiom("own"))
            .unwrap()
            .push_extension_entry(&n("other"), vec![1])
            .unwrap()
            .register_extension(descriptor("third"))
            .unwrap();
        // Declaring a name is asking whether it is free; its own name is then no absence.
        assert!(log.was_absent(&n("own")));
        assert!(derived.contains(&n("own")));
        assert!(!derived.contains(&n("new")));
        assert!(log.was_absent(&n("new")));
        let later = earlier.add_decl(axiom("own")).unwrap();
        assert!(!later.answers_as(&earlier, &log));
    }

    #[test]
    fn only_a_later_environment_of_the_same_line_answers() {
        let earlier = world();
        let (_, log) = earlier.observed();
        let left = earlier.add_decl(axiom("left")).unwrap();
        let right = earlier.add_decl(axiom("right")).unwrap();
        assert!(left.answers_as(&earlier, &log));
        assert!(!left.answers_as(&right, &log));
        assert!(!earlier.answers_as(&left, &log));
        assert!(!world().answers_as(&earlier, &log));
        let validated = earlier.with_imported_metadata_validation(&left);
        assert!(!validated.answers_as(&earlier, &log));
        let assumed = ProvisionalEnvironment::from_admitted(earlier.clone())
            .assume_constants(&[axiom("assumed")])
            .unwrap();
        assert!(!assumed.as_check_environment().answers_as(&earlier, &log));
    }

    /// The steps of a line name what the maps of its environments differ by, across forks and
    /// changes of journals.
    #[test]
    fn a_line_names_what_was_inserted_since() {
        let mut line = vec![world()];
        for (at, from) in [0, 1, 2, 1, 4, 5, 2, 0, 8, 9].into_iter().enumerate() {
            let next = line[from].add_decl(axiom(&format!("step{at}"))).unwrap();
            line.push(
                next.register_extension(descriptor(&format!("ext{at}")))
                    .unwrap(),
            );
        }
        let mut compared = 0;
        for later in &line {
            for earlier in &line {
                let by_maps: BTreeSet<_> =
                    later.added_since(earlier).map(|(name, _)| name).collect();
                let by_line = later.names_added_since(earlier);
                assert_eq!(by_line.len(), by_maps.len());
                assert_eq!(by_line.into_iter().collect::<BTreeSet<_>>(), by_maps);
                compared += usize::from(later.lineage.inserted_since(&earlier.lineage).is_some());
            }
        }
        assert!(compared > line.len(), "no line was followed");

        // Each second child of a step begins a line of its own.
        let first = world();
        let mut current = first.clone();
        let depth = 200;
        for at in 0..depth {
            let aside = current.add_decl(axiom(&format!("aside{at}"))).unwrap();
            current = current.add_decl(axiom(&format!("deep{at}"))).unwrap();
            assert!(current.is_declaration_extension_of(&first));
            assert!(!current.is_declaration_extension_of(&aside));
        }
        assert_eq!(current.names_added_since(&first).len(), depth);
    }

    /// Against the parents of every step, in a tree with short and long branches.
    #[test]
    fn every_ancestor_is_found_and_nothing_else() {
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        let mut random = |below: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state % below as u64) as usize
        };
        let mut tokens = vec![DeclLineageToken::fresh()];
        let mut parents = vec![0];
        while tokens.len() < 2_000 {
            // Mostly on from the last one, after one or more attempts that lead nowhere.
            let last = tokens.len() - 1;
            let from = match random(200) {
                0 => random(tokens.len()),
                1..=20 => last - random(tokens.len().min(30)),
                _ => last,
            };
            for _ in 0..=random(3) {
                tokens.push(tokens[from].advance(n("step")));
                parents.push(from);
            }
        }
        let unrelated = DeclLineageToken::fresh();
        let deepest = tokens.iter().map(|token| token.0.line.depth).max();
        assert!(deepest > Some(200), "{deepest:?}");
        for (at, token) in tokens.iter().enumerate() {
            let mut ancestors = vec![false; tokens.len()];
            let mut current = at;
            while !std::mem::replace(&mut ancestors[current], true) {
                current = parents[current];
            }
            for (earlier, is_ancestor) in tokens.iter().zip(&ancestors) {
                assert_eq!(token.is_extension_of(earlier), *is_ancestor);
            }
            assert!(!token.is_extension_of(&unrelated));
            assert!(!unrelated.is_extension_of(token));
        }
    }

    #[test]
    fn a_long_line_is_dropped_without_recursion() {
        let work = || {
            let mut token = DeclLineageToken::fresh();
            let start = token.clone();
            for _ in 0..200_000 {
                token = token.advance(n("step"));
            }
            assert_eq!(token.inserted_since(&start).unwrap().len(), 200_000);
            // The same with a line of its own for every step.
            let mut token = DeclLineageToken::fresh();
            let start = token.clone();
            for _ in 0..200_000 {
                let aside = token.advance(n("aside"));
                token = token.advance(n("step"));
                assert!(!token.is_extension_of(&aside));
            }
            assert_eq!(token.0.line.depth, 200_000);
            assert!(token.is_extension_of(&start));
            // Also if the steps go first and leave the lines to each other.
            let line = Arc::clone(&token.0.line);
            drop((token, start));
            drop(line);
        };
        let thread = std::thread::Builder::new().stack_size(128 * 1024);
        thread.spawn(work).unwrap().join().unwrap();
    }

    #[test]
    fn metadata_validation_prefix_releases_bodies_and_unrelated_journals() {
        let name = n("metadata");
        let public = Environment::new()
            .add_decl(axiom("visible"))
            .unwrap()
            .register_extension(descriptor("other"))
            .unwrap()
            .register_extension(descriptor("metadata"))
            .unwrap()
            .push_extension_entry(&name, vec![11])
            .unwrap();
        let complete = public.add_decl(axiom("private")).unwrap();
        let bound = public.with_imported_metadata_validation(&complete);
        let prefix = bound.metadata_validation_prefix(&name).unwrap();
        let visible = Arc::downgrade(public.constants.get(&n("visible")).unwrap());
        let private = Arc::downgrade(complete.constants.get(&n("private")).unwrap());
        let other = Arc::downgrade(public.extensions.get(&n("other")).unwrap());
        let validation = Arc::downgrade(bound.metadata_validation.as_ref().unwrap());
        drop((public, complete, bound));
        assert!(visible.upgrade().is_none());
        assert!(private.upgrade().is_none());
        assert!(other.upgrade().is_none());
        assert!(validation.upgrade().is_none());
        drop(prefix);
    }

    #[test]
    fn metadata_validation_prefix_excludes_assumptions_in_either_world() {
        let public = Environment::new()
            .register_extension(descriptor("metadata"))
            .unwrap()
            .push_extension_entry(&n("metadata"), vec![11])
            .unwrap();
        let provisional = ProvisionalEnvironment::from_admitted(public.clone())
            .assume_constants(&[axiom("private")])
            .unwrap();
        let assumed = provisional.as_check_environment();
        let bound = public.with_imported_metadata_validation(assumed);
        assert!(public.metadata_validation_prefix(&n("metadata")).is_some());
        assert!(assumed.metadata_validation_prefix(&n("metadata")).is_none());
        assert!(bound.metadata_validation_prefix(&n("metadata")).is_none());
    }

    #[test]
    fn imported_metadata_validation_never_publishes_private_declarations() {
        let complete = Environment::new()
            .add_decl(axiom("visible"))
            .unwrap()
            .add_decl(axiom("private"))
            .unwrap();
        let public = Environment::new()
            .with_entry(complete.entry(&n("visible")).unwrap())
            .unwrap()
            .register_extension(descriptor("metadata"))
            .unwrap()
            .push_extension_entry(&n("metadata"), vec![11])
            .unwrap()
            .push_extension_entry(&n("metadata"), vec![22])
            .unwrap();
        let bound = public.with_imported_metadata_validation(&complete);
        assert_eq!(bound.len(), public.len());
        assert!(bound.find(&n("private")).is_none());
        assert!(!bound.contains(&n("private")));
        assert!(bound.has_same_declarations(&public));
        assert_eq!(
            bound.logical_root(&KVMap::new()),
            public.logical_root(&KVMap::new())
        );
        assert_ne!(
            bound, public,
            "validated-reader caches must bind this context"
        );
        assert_eq!(
            bound.verify_declaration_delta(&public, &[]),
            Err(DeclarationDeltaError::MetadataValidationChanged)
        );
        assert_eq!(bound.verify_declaration_delta(&bound.clone(), &[]), Ok(()));
        let rebound = bound.with_imported_metadata_validation(&complete);
        assert_eq!(
            rebound.verify_declaration_delta(&bound, &[]),
            Err(DeclarationDeltaError::MetadataValidationChanged),
            "declaration-only transitions must preserve the exact retained authority"
        );
        assert_eq!(
            bound
                .metadata_validation_entries(&n("metadata"))
                .map(|(_, validation)| validation.contains(&n("private")))
                .collect::<Vec<_>>(),
            [true, true]
        );
        let local = bound
            .add_decl(axiom("local"))
            .unwrap()
            .push_extension_entry(&n("metadata"), vec![22])
            .unwrap();
        assert_eq!(
            local
                .metadata_validation_entries(&n("metadata"))
                .map(|(_, validation)| (
                    validation.contains(&n("private")),
                    validation.contains(&n("local")),
                ))
                .collect::<Vec<_>>(),
            [(true, false), (true, false), (false, true)],
            "an appended copy is a local row, and baseline validation is immutable"
        );
        assert_ne!(
            local.logical_root(&KVMap::new()),
            bound.logical_root(&KVMap::new())
        );
    }

    /// Which of `worlds` the rows of `journal` are validated in, `None` if in `env` itself.
    fn validated_in(env: &Environment, journal: &str, marks: &[&str]) -> Vec<Option<usize>> {
        env.metadata_validation_entries(&n(journal))
            .map(|(_, world)| marks.iter().rposition(|mark| world.contains(&n(mark))))
            .collect()
    }

    #[test]
    fn a_journal_that_is_bound_alone_leaves_the_others_where_they_were() {
        let row = |env: &Environment, journal: &str, row: u8| {
            env.push_extension_entry(&n(journal), vec![row]).unwrap()
        };
        let add = |env: &Environment, name: &str| env.add_decl(axiom(name)).unwrap();
        let mut start = add(&Environment::new(), "visible");
        for journal in ["one", "two"] {
            start = start.register_extension(descriptor(journal)).unwrap();
            start = row(&start, journal, 1);
        }
        // Three worlds that each show more than the one before.
        let marks = ["imported", "hidden", "second"];
        let imported = add(&start, marks[0]);
        let complete = add(&imported, marks[1]);
        let later = add(&complete, marks[2]);
        let public = start.with_imported_metadata_validation(&imported);
        let of = |env: &Environment, journal| validated_in(env, journal, &marks);
        assert_eq!([of(&public, "one"), of(&public, "two")], [[Some(0)]; 2]);

        let before = row(&public, "one", 2);
        assert_eq!(of(&before, "one"), [Some(0), None]);
        let alone = before.with_journal_validated_in(&n("one"), &complete);
        assert_eq!(of(&alone, "one"), [Some(1); 2]);
        assert_eq!(of(&alone, "two"), [Some(0)]);
        assert!(!alone.contains(&n("hidden")) && alone.has_same_declarations(&before));
        let options = KVMap::new();
        assert_eq!(alone.logical_root(&options), before.logical_root(&options));

        // What was read from the other journal still holds, and nothing that depends on this one.
        assert!(alone.has_same_metadata_validation(&before));
        assert!(alone.preserves_extensions_from(&before, &[&n("two")]));
        assert!(!alone.preserves_extensions_from(&before, &[&n("one")]));
        assert!(alone.validates_as(&before, &n("two")));
        assert!(!alone.validates_as(&before, &n("one")));
        assert!(!before.validates_as(&alone, &n("one")));
        assert!(!alone.has_same_snapshot(&before));
        assert_ne!(alone, before);
        assert_eq!(
            alone,
            before.with_journal_validated_in(&n("one"), &complete)
        );
        assert_eq!(
            alone.verify_declaration_delta(&before, &[]),
            Err(DeclarationDeltaError::ExtensionStateChanged)
        );
        let prefix = |env: &Environment| env.metadata_validation_prefix(&n("one")).unwrap();
        assert_eq!(prefix(&before).preserved_len(&prefix(&alone)), 0);

        // Rows that are added later are validated where they are added, and it stays bound.
        let next = add(&row(&alone, "one", 3), "local");
        assert_eq!(of(&next, "one"), [Some(1), Some(1), None]);
        assert_eq!(of(&row(&next, "two", 2), "two"), [Some(0), None]);
        assert!(next.validates_as(&alone, &n("one")));
        assert_eq!(prefix(&alone).preserved_len(&prefix(&next)), 2);
        // Another world takes the place of the first one, for all rows that are there.
        let next = next.with_journal_validated_in(&n("one"), &later);
        assert_eq!(of(&next, "one"), [Some(2); 3]);
        assert_eq!(of(&next, "two"), [Some(0)]);
        assert!(!next.validates_as(&alone, &n("one")));
        // So does one for all journals.
        let all = next.with_imported_metadata_validation(&complete);
        assert_eq!(of(&all, "one"), [Some(1); 3]);
        assert_eq!(of(&all, "two"), [Some(1)]);
        assert!(all.validates_as(&all.clone(), &n("one")));
        // A journal that is taken from elsewhere brings its world along.
        let taken = before.reset_extension_from(&next, &n("one")).unwrap();
        assert_eq!(of(&taken, "one"), [Some(2); 3]);
        // Nothing is there to be bound.
        let nothing = before.with_journal_validated_in(&n("three"), &complete);
        assert!(nothing.has_same_snapshot(&before));
        assert!(nothing.validates_as(&before, &n("three")));
        // An assumption is not a checked declaration.
        let assumed = ProvisionalEnvironment::from_admitted(start.clone())
            .assume_constants(&[axiom("private")])
            .unwrap();
        let assumed = before.with_journal_validated_in(&n("one"), assumed.as_check_environment());
        assert!(assumed.metadata_validation_prefix(&n("one")).is_none());
        assert!(assumed.metadata_validation_prefix(&n("two")).is_some());
    }

    #[test]
    fn imported_metadata_validation_ends_at_the_first_changed_payload_or_contract() {
        let complete = Environment::new().add_decl(axiom("private")).unwrap();
        let public = Environment::new()
            .register_extension(descriptor("metadata"))
            .unwrap()
            .push_extension_entry(&n("metadata"), vec![11])
            .unwrap()
            .push_extension_entry(&n("metadata"), vec![22])
            .unwrap();
        let bound = public.with_imported_metadata_validation(&complete);
        let rebuilt = ExtensionState::new(descriptor("metadata"))
            .push_entry(vec![11])
            .push_entry(vec![22]);
        let mut same = bound.clone();
        same.state_mut().extensions = bound
            .extensions
            .insert(n("metadata"), RegisteredExtension::shared(rebuilt));
        assert!(
            same.metadata_validation_entries(&n("metadata"))
                .all(|(_, validation)| !validation.contains(&n("private"))),
            "independently copied bytes require logical validation or a checked rebind"
        );
        assert!(
            same.with_imported_metadata_validation(&complete)
                .metadata_validation_entries(&n("metadata"))
                .all(|(_, validation)| validation.contains(&n("private")))
        );
        let changed = ExtensionState::new(descriptor("metadata"))
            .push_entry(vec![99])
            .push_entry(vec![22]);
        let mut changed_env = bound.clone();
        changed_env.state_mut().extensions = bound
            .extensions
            .insert(n("metadata"), RegisteredExtension::shared(changed));
        let changed = changed_env;
        assert!(
            changed
                .metadata_validation_entries(&n("metadata"))
                .all(|(_, validation)| !validation.contains(&n("private")))
        );
        assert_ne!(
            changed.logical_root(&KVMap::new()),
            bound.logical_root(&KVMap::new())
        );
        // Clone a warmed state and change only the descriptor, keeping the
        // exact same payload Arcs. The clone cannot inherit a cached digest.
        let options = KVMap::new();
        let before = bound.logical_root(&options);
        let mut changed_contract = bound.extension(&n("metadata")).expect("registered").clone();
        changed_contract.descriptor.provenance = PayloadProvenance::Opaque;
        let mut changed_contract_env = bound;
        changed_contract_env.state_mut().extensions = changed_contract_env
            .extensions
            .insert(n("metadata"), RegisteredExtension::shared(changed_contract));
        let changed_contract = changed_contract_env;
        let after = changed_contract.logical_root(&options);
        assert_ne!(before, after);
        assert_eq!(after, recomputed_root(&changed_contract, &options));
        assert!(
            changed_contract
                .metadata_validation_entries(&n("metadata"))
                .all(|(_, validation)| !validation.contains(&n("private")))
        );
    }

    #[test]
    fn constant_observation_is_complete_deterministic_and_key_bound() {
        let forward = Environment::new()
            .add_decl(axiom("alpha"))
            .expect("first fixture declaration is unique")
            .add_decl(axiom("beta"))
            .expect("second fixture declaration is unique");
        let reverse = Environment::new()
            .add_decl(axiom("beta"))
            .expect("first reverse fixture declaration is unique")
            .add_decl(axiom("alpha"))
            .expect("second reverse fixture declaration is unique");

        let forward_names: Vec<_> = forward
            .constants()
            .map(|(name, info)| {
                assert_eq!(name, info.name(), "map key drifted from declaration name");
                name.clone()
            })
            .collect();
        let reverse_names: Vec<_> = reverse
            .constants()
            .map(|(name, info)| {
                assert_eq!(name, info.name(), "map key drifted from declaration name");
                name.clone()
            })
            .collect();

        assert_eq!(forward_names.len(), forward.len());
        assert_eq!(forward_names, reverse_names);
        assert!(forward_names.contains(&n("alpha")));
        assert!(forward_names.contains(&n("beta")));
    }

    /// Successor chains over every enum whose variants reach `Domain::DeclContent`.
    ///
    /// `definition_safety_tag` and `quot_kind_tag` already force a new variant to be
    /// *tagged*, because their matches are exhaustive. Nothing forced a new variant
    /// into the *test matrix* while `DeclarationTagCase::ALL` was a hand-written
    /// array: the author would satisfy the tag matches, ship, and the variant would
    /// carry no golden, no pairwise-distinction row, no named mutant and no E2E
    /// record — silently untested identity, which is this bead's own failure mode one
    /// level up. Rust has no enum reflection, so the forcing function has to be an
    /// exhaustive match that *generates* the matrix rather than one that merely
    /// validates it. Adding a variant fails to compile here until it is placed in a
    /// chain, and the chains are what build `ALL`, so tagging a variant and covering
    /// it become the same edit.
    const fn succ_definition_safety(safety: DefinitionSafety) -> Option<DefinitionSafety> {
        match safety {
            DefinitionSafety::Unsafe => Some(DefinitionSafety::Safe),
            DefinitionSafety::Safe => Some(DefinitionSafety::Partial),
            DefinitionSafety::Partial => None,
        }
    }

    const fn succ_quot_kind(kind: QuotKind) -> Option<QuotKind> {
        match kind {
            QuotKind::Type => Some(QuotKind::Ctor),
            QuotKind::Ctor => Some(QuotKind::Lift),
            QuotKind::Lift => Some(QuotKind::Ind),
            QuotKind::Ind => None,
        }
    }

    const FIRST_DEFINITION_SAFETY: DefinitionSafety = DefinitionSafety::Unsafe;
    const FIRST_QUOT_KIND: QuotKind = QuotKind::Type;

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum DeclarationTagCase {
        Definition(DefinitionSafety),
        Quotient(QuotKind),
    }

    impl DeclarationTagCase {
        /// Frozen number of declaration-tag cases, and the count
        /// `scripts/evidence.py`'s strict `declaration-tag-matrix` validator pins;
        /// the two move together.
        ///
        /// Lengthening a successor chain without bumping this fails const evaluation
        /// of `derive_all`. Shortening one fails it too — that is the single way to
        /// satisfy an exhaustive match while orphaning a variant (write
        /// `New => None` and drop the arm that reached `Partial`), so the count is
        /// asserted in both directions rather than as an upper bound.
        const COUNT: usize = 7;

        const FIRST: DeclarationTagCase = DeclarationTagCase::Definition(FIRST_DEFINITION_SAFETY);

        /// Derived from the successor chains, never hand-written. Every golden, every
        /// pairwise-distinction check, every named mutant and the E2E producer iterate
        /// this, so generating it is what makes coverage total rather than customary.
        const ALL: [DeclarationTagCase; Self::COUNT] = Self::derive_all();

        const fn succ(self) -> Option<DeclarationTagCase> {
            match self {
                DeclarationTagCase::Definition(safety) => match succ_definition_safety(safety) {
                    Some(next) => Some(DeclarationTagCase::Definition(next)),
                    // The families are chained end to end so that one walk enumerates
                    // the whole matrix: the definition chain running out enters the
                    // quotient chain.
                    None => Some(DeclarationTagCase::Quotient(FIRST_QUOT_KIND)),
                },
                DeclarationTagCase::Quotient(kind) => match succ_quot_kind(kind) {
                    Some(next) => Some(DeclarationTagCase::Quotient(next)),
                    None => None,
                },
            }
        }

        const fn derive_all() -> [DeclarationTagCase; Self::COUNT] {
            let mut cases = [Self::FIRST; Self::COUNT];
            let mut cursor = Self::FIRST;
            let mut filled = 1;
            while let Some(next) = cursor.succ() {
                // A chain that is too long, or one that cycles, is caught here rather
                // than by writing past the end of the array.
                assert!(
                    filled < Self::COUNT,
                    "declaration-tag successor chains yield more cases than DeclarationTagCase::COUNT"
                );
                cases[filled] = next;
                cursor = next;
                filled += 1;
            }
            assert!(
                filled == Self::COUNT,
                "declaration-tag successor chains yield fewer cases than DeclarationTagCase::COUNT: a variant is orphaned"
            );
            cases
        }

        const fn family(self) -> &'static str {
            match self {
                DeclarationTagCase::Definition(_) => "definition_safety",
                DeclarationTagCase::Quotient(_) => "quot_kind",
            }
        }

        const fn variant(self) -> &'static str {
            match self {
                DeclarationTagCase::Definition(DefinitionSafety::Unsafe) => "unsafe",
                DeclarationTagCase::Definition(DefinitionSafety::Safe) => "safe",
                DeclarationTagCase::Definition(DefinitionSafety::Partial) => "partial",
                DeclarationTagCase::Quotient(QuotKind::Type) => "type",
                DeclarationTagCase::Quotient(QuotKind::Ctor) => "ctor",
                DeclarationTagCase::Quotient(QuotKind::Lift) => "lift",
                DeclarationTagCase::Quotient(QuotKind::Ind) => "ind",
            }
        }

        const fn kind_name(self) -> &'static str {
            match self {
                DeclarationTagCase::Definition(_) => "definition",
                DeclarationTagCase::Quotient(_) => "quotient",
            }
        }

        const fn canonical_tag(self) -> u8 {
            match self {
                DeclarationTagCase::Definition(DefinitionSafety::Unsafe) => 0,
                DeclarationTagCase::Definition(DefinitionSafety::Safe) => 1,
                DeclarationTagCase::Definition(DefinitionSafety::Partial) => 2,
                DeclarationTagCase::Quotient(QuotKind::Type) => 0,
                DeclarationTagCase::Quotient(QuotKind::Ctor) => 1,
                DeclarationTagCase::Quotient(QuotKind::Lift) => 2,
                DeclarationTagCase::Quotient(QuotKind::Ind) => 3,
            }
        }

        const fn production_tag(self) -> u8 {
            match self {
                DeclarationTagCase::Definition(safety) => definition_safety_tag(safety),
                DeclarationTagCase::Quotient(kind) => quot_kind_tag(kind),
            }
        }

        /// Frozen `rich-same-name-v1` complete-stream goldens. These constants
        /// prevent coordinated drift in both the production encoder and the
        /// independent in-file model from silently redefining declaration identity.
        const fn golden_stream_bytes(self) -> usize {
            match self {
                DeclarationTagCase::Definition(_) => 207,
                DeclarationTagCase::Quotient(_) => 116,
            }
        }

        const fn golden_stream_hash(self) -> &'static str {
            match self {
                DeclarationTagCase::Definition(DefinitionSafety::Unsafe) => {
                    "d8f66eaebe3bd757c3a9652473dc9fa0a176f80acdb66dd3becf01e272c01b61"
                }
                DeclarationTagCase::Definition(DefinitionSafety::Safe) => {
                    "fd3c2b8314cc3b300d047f6cbdbf52bb78a2b17296818044499d9fc00e6d215c"
                }
                DeclarationTagCase::Definition(DefinitionSafety::Partial) => {
                    "c7f605e2ecbec5e4e6a69ecbec079bae8f9049ed8a7b6cb7ef5751b39f290a5b"
                }
                DeclarationTagCase::Quotient(QuotKind::Type) => {
                    "4af4ecc976ea4749b561074b54556e693941a868883abde3f472344c18d289ce"
                }
                DeclarationTagCase::Quotient(QuotKind::Ctor) => {
                    "74e8869f947fbf6e78a156484956373630c445c919e30b02eb2d960ebf5c3673"
                }
                DeclarationTagCase::Quotient(QuotKind::Lift) => {
                    "e3202ab09a1f795c7e35b25538f91f02f5bda4027b1ef9305bfff01c796d659a"
                }
                DeclarationTagCase::Quotient(QuotKind::Ind) => {
                    "ccfeaea2498cd2bf2c1f50d46bf545c0b704fec82af39dc3c3a6c1251d9d21f2"
                }
            }
        }

        const fn golden_digest(self) -> &'static str {
            match self {
                DeclarationTagCase::Definition(DefinitionSafety::Unsafe) => {
                    "6b9c01d69ac98d8de525153a28bb2c3dace1bfe9eb8caa09ceae520dcdaf0b41"
                }
                DeclarationTagCase::Definition(DefinitionSafety::Safe) => {
                    "c78070291d6aad45f3d5390df51e10a0d0d4e73505efdfda2b9449a4f01c23fe"
                }
                DeclarationTagCase::Definition(DefinitionSafety::Partial) => {
                    "03efd291a665a8375ad9a0f3d7bc1a5ad39d093848c019b97f4585669654bab9"
                }
                DeclarationTagCase::Quotient(QuotKind::Type) => {
                    "3d1d324b37f2bacc705787d214429add28f6a42352c5b8c7fda574c5e02115b1"
                }
                DeclarationTagCase::Quotient(QuotKind::Ctor) => {
                    "cd43341a2e2aeef6ad17c9c70ace92e58c32e004843094b9f66a06881d76bf23"
                }
                DeclarationTagCase::Quotient(QuotKind::Lift) => {
                    "1013d270748d2a98ff9b30b3c3ad13bad4fdda441de46a8dde82e9fd72a9c83c"
                }
                DeclarationTagCase::Quotient(QuotKind::Ind) => {
                    "0e2a8e5c34cf117dba3f9d915087cff93b0f6c6e8c8da1363ae490e68d758ab0"
                }
            }
        }

        const fn golden_root(self) -> &'static str {
            match self {
                DeclarationTagCase::Definition(DefinitionSafety::Unsafe) => {
                    "99507b7f9cb3e1a321a43a46ba60cc9a0eb2aedf19891e95c8f8d380ae7651e9"
                }
                DeclarationTagCase::Definition(DefinitionSafety::Safe) => {
                    "b92b714e41fc4b41a0ecff382f48b6857291261b23a41a6d27846c024965dcf2"
                }
                DeclarationTagCase::Definition(DefinitionSafety::Partial) => {
                    "7971023b6d09e3609f82bee0239b688b3298ba61ba03325c53ce8699f531bb7f"
                }
                DeclarationTagCase::Quotient(QuotKind::Type) => {
                    "647c82d4da863383fccdc25777ec77a0dd8cd2a86c4fcd3ebe91265d8452b12e"
                }
                DeclarationTagCase::Quotient(QuotKind::Ctor) => {
                    "53f7eb479d59238029cfdd7e3bd9dbdcc7d7519e4284ed8bb29d760a2e4a475e"
                }
                DeclarationTagCase::Quotient(QuotKind::Lift) => {
                    "ba13ccf0f8446ab1a928c7681361566df7a605b39003caa25e8b5b1a8eb05b66"
                }
                DeclarationTagCase::Quotient(QuotKind::Ind) => {
                    "75f1abec47787570ff269b71c83d2f34f4bed05b521e4d771fda3acece30ac1c"
                }
            }
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum DeclarationTagDigestModel {
        Canonical,
        OmitTag,
        DebugText,
        CastAfterSourceReorder,
        MoveTagAcrossAdjacentField,
        WrongDomain,
    }

    fn tagged_declaration(case: DeclarationTagCase, unique_name: bool) -> ConstantInfo {
        let name = if unique_name {
            format!("tagged.{}.{}", case.family(), case.variant())
        } else {
            "tagged".to_owned()
        };
        let name = Name::str(Name::anonymous(), name);
        let base = ConstantVal {
            name: name.clone(),
            level_params: vec![n("u"), n("v")],
            type_: Expr::app(
                Expr::sort(Level::param(n("u"))),
                Expr::const_(n("carrier"), vec![Level::param(n("v"))]),
            ),
        };
        match case {
            DeclarationTagCase::Definition(safety) => ConstantInfo::Defn(DefinitionVal {
                base,
                value: Expr::app(
                    Expr::const_(n("body"), vec![Level::param(n("u"))]),
                    Expr::sort(Level::param(n("v"))),
                ),
                hints: ReducibilityHints::Regular(0xa1b2_c3d4),
                safety,
                all: vec![name, n("peer")],
            }),
            DeclarationTagCase::Quotient(kind) => ConstantInfo::Quot(QuotVal { base, kind }),
        }
    }

    /// An independent model of an expression's Merkle digest (bead
    /// fln-merkle-decl-digest-80ni): plain recursion with no memo, with the record tags
    /// written out here, sharing only the primitive codecs and the registered hash with
    /// production. Fixture terms are small, so the tree recursion is cheap.
    fn modeled_expr_digest(expr: &Expr) -> Digest {
        modeled_expr_record(expr, &mut HashSet::new())
    }

    /// [`modeled_expr_digest`], also collecting every node record into `records`.
    fn modeled_expr_record(expr: &Expr, records: &mut HashSet<Vec<u8>>) -> Digest {
        let binder = |info: BinderInfo| u8::try_from(info.to_u64()).expect("binder tags fit u8");
        let mut w = CanonWriter::new();
        match expr.node() {
            ExprNode::BVar { idx } => {
                w.u8(0);
                w.u32(*idx);
            }
            ExprNode::FVar { id } => {
                w.u8(1);
                id.0.write_body(&mut w);
            }
            ExprNode::MVar { id } => {
                w.u8(2);
                id.0.write_body(&mut w);
            }
            ExprNode::Sort { level } => {
                w.u8(3);
                level.write_body(&mut w);
            }
            ExprNode::Const { name, levels } => {
                w.u8(4);
                name.write_body(&mut w);
                w.u64(usize_to_u64(levels.len()));
                for level in levels {
                    level.write_body(&mut w);
                }
            }
            ExprNode::App { f, a } => {
                w.u8(5);
                w.digest(&modeled_expr_record(f, records));
                w.digest(&modeled_expr_record(a, records));
            }
            ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                w.u8(6);
                binder_name.write_body(&mut w);
                w.u8(binder(*binder_info));
                w.digest(&modeled_expr_record(binder_type, records));
                w.digest(&modeled_expr_record(body, records));
            }
            ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                w.u8(7);
                binder_name.write_body(&mut w);
                w.u8(binder(*binder_info));
                w.digest(&modeled_expr_record(binder_type, records));
                w.digest(&modeled_expr_record(body, records));
            }
            ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                non_dep,
            } => {
                w.u8(8);
                decl_name.write_body(&mut w);
                w.bool(*non_dep);
                w.digest(&modeled_expr_record(type_, records));
                w.digest(&modeled_expr_record(value, records));
                w.digest(&modeled_expr_record(body, records));
            }
            ExprNode::Lit { literal } => match literal {
                Literal::Nat(n) => {
                    w.u8(9);
                    w.u64(usize_to_u64(n.limbs_le().len()));
                    for limb in n.limbs_le() {
                        w.u64(*limb);
                    }
                }
                Literal::Str(text) => {
                    w.u8(10);
                    w.str(text);
                }
            },
            ExprNode::MData { data, expr } => {
                w.u8(11);
                data.write_body(&mut w);
                w.digest(&modeled_expr_record(expr, records));
            }
            ExprNode::Proj {
                struct_name,
                idx,
                expr,
            } => {
                w.u8(12);
                struct_name.write_body(&mut w);
                w.u64(*idx);
                w.digest(&modeled_expr_record(expr, records));
            }
        }
        let record = w.into_bytes();
        let digest = hash(Domain::ExprNode, &record);
        records.insert(record);
        digest
    }

    /// The bytes a declaration's digest is over, modelled: its own stream plus each
    /// content-distinct expression-node record once.
    fn modeled_canonical_bytes(info: &ConstantInfo) -> u64 {
        let mut records = HashSet::new();
        modeled_expr_record(&info.constant_val().type_, &mut records);
        match info {
            ConstantInfo::Defn(value) => {
                modeled_expr_record(&value.value, &mut records);
            }
            ConstantInfo::Thm(value) => {
                modeled_expr_record(&value.value, &mut records);
            }
            ConstantInfo::Opaque(value) => {
                modeled_expr_record(&value.value, &mut records);
            }
            ConstantInfo::Rec(value) => {
                for rule in &value.rules {
                    modeled_expr_record(&rule.rhs, &mut records);
                }
            }
            _ => {}
        }
        let stream = usize_to_u64(Environment::decl_content_bytes(info).len());
        records
            .iter()
            .fold(stream, |total, record| total + usize_to_u64(record.len()))
    }

    fn write_modeled_declaration_tag(
        w: &mut CanonWriter,
        case: DeclarationTagCase,
        model: DeclarationTagDigestModel,
    ) {
        match model {
            DeclarationTagDigestModel::OmitTag => {}
            DeclarationTagDigestModel::DebugText => w.str(case.variant()),
            DeclarationTagDigestModel::CastAfterSourceReorder => {
                let source_order_tag = match case {
                    DeclarationTagCase::Definition(DefinitionSafety::Unsafe) => 1,
                    DeclarationTagCase::Definition(DefinitionSafety::Safe) => 2,
                    DeclarationTagCase::Definition(DefinitionSafety::Partial) => 0,
                    DeclarationTagCase::Quotient(QuotKind::Type) => 1,
                    DeclarationTagCase::Quotient(QuotKind::Ctor) => 2,
                    DeclarationTagCase::Quotient(QuotKind::Lift) => 3,
                    DeclarationTagCase::Quotient(QuotKind::Ind) => 0,
                };
                w.u8(source_order_tag);
            }
            DeclarationTagDigestModel::Canonical
            | DeclarationTagDigestModel::MoveTagAcrossAdjacentField
            | DeclarationTagDigestModel::WrongDomain => w.u8(case.canonical_tag()),
        }
    }

    /// Control-flow-independent model of the complete Definition/Quotient
    /// declaration streams. It intentionally avoids production kind/base/tag and
    /// mutual-membership helpers.
    fn modeled_tagged_declaration_bytes(
        case: DeclarationTagCase,
        info: &ConstantInfo,
        model: DeclarationTagDigestModel,
    ) -> Vec<u8> {
        let base = match (case, info) {
            (DeclarationTagCase::Definition(_), ConstantInfo::Defn(value)) => &value.base,
            (DeclarationTagCase::Quotient(_), ConstantInfo::Quot(value)) => &value.base,
            _ => unreachable!("tagged declaration case and fixture must agree"),
        };
        let mut w = CanonWriter::new();
        w.str(case.kind_name());
        base.name.write_body(&mut w);
        w.u64(usize_to_u64(base.level_params.len()));
        for parameter in &base.level_params {
            parameter.write_body(&mut w);
        }
        if matches!(
            (case, model),
            (
                DeclarationTagCase::Quotient(_),
                DeclarationTagDigestModel::MoveTagAcrossAdjacentField
            )
        ) {
            write_modeled_declaration_tag(&mut w, case, model);
        }
        w.digest(&modeled_expr_digest(&base.type_));
        match (case, info) {
            (DeclarationTagCase::Definition(_), ConstantInfo::Defn(value)) => {
                w.digest(&modeled_expr_digest(&value.value));
                let move_tag_across_adjacent_field =
                    matches!(model, DeclarationTagDigestModel::MoveTagAcrossAdjacentField);
                if move_tag_across_adjacent_field {
                    write_modeled_declaration_tag(&mut w, case, model);
                }
                match value.hints {
                    ReducibilityHints::Opaque => w.u8(0),
                    ReducibilityHints::Abbrev => w.u8(1),
                    ReducibilityHints::Regular(height) => {
                        w.u8(2);
                        w.u32(height);
                    }
                }
                if !move_tag_across_adjacent_field {
                    write_modeled_declaration_tag(&mut w, case, model);
                }
                w.u64(usize_to_u64(value.all.len()));
                for member in &value.all {
                    member.write_body(&mut w);
                }
            }
            (DeclarationTagCase::Quotient(_), ConstantInfo::Quot(_)) => {
                if !matches!(model, DeclarationTagDigestModel::MoveTagAcrossAdjacentField) {
                    write_modeled_declaration_tag(&mut w, case, model);
                }
            }
            _ => unreachable!("tagged declaration case and fixture must agree"),
        }
        w.into_bytes()
    }

    fn modeled_tagged_declaration_digest(
        case: DeclarationTagCase,
        info: &ConstantInfo,
        model: DeclarationTagDigestModel,
    ) -> Digest {
        let bytes = modeled_tagged_declaration_bytes(case, info, model);
        let domain = if matches!(model, DeclarationTagDigestModel::WrongDomain) {
            Domain::Fixture
        } else {
            Domain::DeclContent
        };
        hash(domain, &bytes)
    }

    fn tagged_environment(cases: impl IntoIterator<Item = DeclarationTagCase>) -> Environment {
        let mut environment = Environment::new();
        for case in cases {
            environment = environment
                .add_decl(tagged_declaration(case, true))
                .expect("tagged declaration fixture builds");
        }
        environment
    }

    fn permuted_tag_cases(
        cases: &[DeclarationTagCase],
        worker_index: usize,
    ) -> Vec<DeclarationTagCase> {
        let start = worker_index % cases.len();
        let step = 1 + (worker_index / cases.len()) % (cases.len() - 1);
        (0..cases.len())
            .map(|offset| cases[(start + offset * step) % cases.len()])
            .collect()
    }

    fn tag_case_order_id(cases: &[DeclarationTagCase]) -> Digest {
        let mut w = CanonWriter::new();
        w.str("fln.test.declaration-tag-order");
        w.u16(1);
        w.u64(usize_to_u64(cases.len()));
        for case in cases {
            w.str(case.family());
            w.str(case.variant());
        }
        hash(Domain::Fixture, &w.into_bytes())
    }

    #[derive(Debug, Clone, Copy)]
    enum AllBearingKind {
        Definition,
        Theorem,
        Opaque,
        Inductive,
        Recursor,
    }

    impl AllBearingKind {
        const ALL: [AllBearingKind; 5] = [
            AllBearingKind::Definition,
            AllBearingKind::Theorem,
            AllBearingKind::Opaque,
            AllBearingKind::Inductive,
            AllBearingKind::Recursor,
        ];

        const fn label(self) -> &'static str {
            match self {
                AllBearingKind::Definition => "definition",
                AllBearingKind::Theorem => "theorem",
                AllBearingKind::Opaque => "opaque",
                AllBearingKind::Inductive => "inductive",
                AllBearingKind::Recursor => "recursor",
            }
        }
    }

    #[derive(Debug, Clone, Copy)]
    enum MembershipModel {
        Canonical,
        DropList,
        OmitCount,
        SortMembers,
    }

    fn all_bearing_decl(kind: AllBearingKind, all: Vec<Name>) -> ConstantInfo {
        let body = || Expr::const_(n("body"), vec![Level::param(n("u"))]);
        let base = || ConstantVal {
            name: n("d"),
            level_params: vec![n("u")],
            type_: Expr::sort(Level::param(n("u"))),
        };
        match kind {
            AllBearingKind::Definition => ConstantInfo::Defn(DefinitionVal {
                base: base(),
                value: body(),
                hints: ReducibilityHints::Regular(7),
                safety: DefinitionSafety::Partial,
                all,
            }),
            AllBearingKind::Theorem => ConstantInfo::Thm(TheoremVal {
                base: base(),
                value: body(),
                all,
            }),
            AllBearingKind::Opaque => ConstantInfo::Opaque(OpaqueVal {
                base: base(),
                value: body(),
                is_unsafe: true,
                all,
            }),
            AllBearingKind::Inductive => ConstantInfo::Induct(InductiveVal {
                base: base(),
                num_params: 2,
                num_indices: 1,
                all,
                ctors: vec![n("mk"), n("mkAlt")],
                num_nested: 3,
                is_rec: true,
                is_unsafe: true,
                is_reflexive: true,
            }),
            AllBearingKind::Recursor => ConstantInfo::Rec(RecursorVal {
                base: base(),
                all,
                num_params: 2,
                num_indices: 1,
                num_motives: 1,
                num_minors: 2,
                rules: vec![
                    RecursorRule {
                        ctor: n("mk"),
                        nfields: 3,
                        rhs: body(),
                    },
                    RecursorRule {
                        ctor: n("mkAlt"),
                        nfields: 4,
                        rhs: Expr::const_(n("bodyAlt"), vec![Level::zero()]),
                    },
                ],
                k: true,
                is_unsafe: true,
            }),
        }
    }

    fn write_membership_model(w: &mut CanonWriter, members: &[Name], model: MembershipModel) {
        match model {
            MembershipModel::Canonical => {
                w.u64(usize_to_u64(members.len()));
                for member in members {
                    member.write_body(w);
                }
            }
            MembershipModel::DropList => {}
            MembershipModel::OmitCount => {
                for member in members {
                    member.write_body(w);
                }
            }
            MembershipModel::SortMembers => {
                let mut sorted = members.to_vec();
                sorted.sort();
                w.u64(usize_to_u64(sorted.len()));
                for member in &sorted {
                    member.write_body(w);
                }
            }
        }
    }

    /// Control-flow-independent declaration layout model for the five variants
    /// carrying mutual-block membership. It intentionally shares only the primitive
    /// canonical codecs and registered hash implementation with production.
    fn modeled_all_bearing_digest(
        info: &ConstantInfo,
        membership_model: MembershipModel,
        domain: Domain,
    ) -> Digest {
        let mut w = CanonWriter::new();
        let kind_name = match info {
            ConstantInfo::Defn(_) => "definition",
            ConstantInfo::Thm(_) => "theorem",
            ConstantInfo::Opaque(_) => "opaque",
            ConstantInfo::Induct(_) => "inductive",
            ConstantInfo::Rec(_) => "recursor",
            _ => unreachable!("the model accepts only all-bearing declarations"),
        };
        w.str(kind_name);
        info.name().write_body(&mut w);
        let base = info.constant_val();
        w.u64(usize_to_u64(base.level_params.len()));
        for parameter in &base.level_params {
            parameter.write_body(&mut w);
        }
        w.digest(&modeled_expr_digest(&base.type_));
        match info {
            ConstantInfo::Defn(value) => {
                w.digest(&modeled_expr_digest(&value.value));
                match value.hints {
                    ReducibilityHints::Opaque => w.u8(0),
                    ReducibilityHints::Abbrev => w.u8(1),
                    ReducibilityHints::Regular(height) => {
                        w.u8(2);
                        w.u32(height);
                    }
                }
                let safety_tag = match value.safety {
                    DefinitionSafety::Unsafe => 0,
                    DefinitionSafety::Safe => 1,
                    DefinitionSafety::Partial => 2,
                };
                w.u8(safety_tag);
                write_membership_model(&mut w, &value.all, membership_model);
            }
            ConstantInfo::Thm(value) => {
                w.digest(&modeled_expr_digest(&value.value));
                write_membership_model(&mut w, &value.all, membership_model);
            }
            ConstantInfo::Opaque(value) => {
                w.digest(&modeled_expr_digest(&value.value));
                w.bool(value.is_unsafe);
                write_membership_model(&mut w, &value.all, membership_model);
            }
            ConstantInfo::Induct(value) => {
                w.u32(value.num_params);
                w.u32(value.num_indices);
                w.u32(value.num_nested);
                w.bool(value.is_rec);
                w.bool(value.is_unsafe);
                w.bool(value.is_reflexive);
                w.u64(usize_to_u64(value.ctors.len()));
                for ctor in &value.ctors {
                    ctor.write_body(&mut w);
                }
                write_membership_model(&mut w, &value.all, membership_model);
            }
            ConstantInfo::Rec(value) => {
                w.u32(value.num_params);
                w.u32(value.num_indices);
                w.u32(value.num_motives);
                w.u32(value.num_minors);
                w.bool(value.k);
                w.bool(value.is_unsafe);
                w.u64(usize_to_u64(value.rules.len()));
                for rule in &value.rules {
                    rule.ctor.write_body(&mut w);
                    w.u32(rule.nfields);
                    w.digest(&modeled_expr_digest(&rule.rhs));
                }
                write_membership_model(&mut w, &value.all, membership_model);
            }
            _ => unreachable!("the model accepts only all-bearing declarations"),
        }
        hash(domain, &w.into_bytes())
    }

    fn canonical_name_body_bytes(names: &[Name]) -> usize {
        names
            .iter()
            .map(|name| {
                let mut w = CanonWriter::new();
                name.write_body(&mut w);
                w.into_bytes().len()
            })
            .sum()
    }

    fn descriptor(name: &str) -> ExtensionDescriptor {
        ExtensionDescriptor {
            name: n(name),
            merge: MergeSemantics::AppendOrdered,
            checkpoint: CheckpointSemantics::JournalSuffix,
            provenance: PayloadProvenance::Understood,
        }
    }

    #[test]
    fn add_find_and_the_one_name_one_constant_law() {
        let env = Environment::new().add_decl(axiom("a")).expect("adds");
        assert_eq!(env.len(), 1);
        assert_eq!(env.find(&n("a")).expect("found").kind_name(), "axiom");
        assert!(env.find(&n("b")).is_none());
        let dup = env.add_decl(axiom("a")).expect_err("duplicate refused");
        assert_eq!(dup, EnvError::DuplicateDeclaration { name: n("a") });
    }

    #[test]
    fn snapshots_are_isolated_forks() {
        let base = Environment::new().add_decl(axiom("a")).expect("adds");
        let fork = base.clone(); // O(1) snapshot
        let extended = base.add_decl(axiom("b")).expect("adds");
        assert_eq!(
            fork.len(),
            1,
            "mutation after fork is invisible to the fork"
        );
        assert_eq!(extended.len(), 2);
        assert!(fork.find(&n("b")).is_none());
        // And the fork can diverge independently.
        let fork2 = fork.add_decl(axiom("c")).expect("adds");
        assert!(extended.find(&n("c")).is_none());
        assert!(fork2.find(&n("b")).is_none());
    }

    #[test]
    fn logical_roots_are_insertion_order_independent_and_semantic() {
        let forward = Environment::new()
            .add_decl(axiom("a"))
            .and_then(|e| e.add_decl(axiom("b")))
            .and_then(|e| e.add_decl(axiom("c")))
            .expect("builds");
        let reverse = Environment::new()
            .add_decl(axiom("c"))
            .and_then(|e| e.add_decl(axiom("b")))
            .and_then(|e| e.add_decl(axiom("a")))
            .expect("builds");
        let opts = KVMap::new();
        assert_eq!(forward.logical_root(&opts), reverse.logical_root(&opts));

        // Different content ⇒ different root.
        let other = Environment::new()
            .add_decl(axiom("a"))
            .and_then(|e| e.add_decl(axiom("b")))
            .expect("builds");
        assert_ne!(forward.logical_root(&opts), other.logical_root(&opts));

        // Options are part of the logical root.
        let mut opts2 = KVMap::new();
        opts2.insert(n("maxHeartbeats"), DataValue::OfNat(400_000));
        assert_ne!(forward.logical_root(&opts), forward.logical_root(&opts2));
    }

    fn recomputed_root(env: &Environment, options: &KVMap) -> LogicalRoot {
        recomputed_root_merkle(env, options)
    }

    fn recomputed_root_v1(env: &Environment, options: &KVMap) -> LogicalRoot {
        let mut builder = LogicalRootBuilder::new();
        for (name, info) in env.constants() {
            builder.add_decl(name, Environment::decl_content_digest(info));
        }
        for (name, state) in env.extensions() {
            builder.add_extension_delta(name, state.content_digest());
        }
        builder.set_options(options);
        builder.finalize()
    }

    fn recomputed_root_merkle(env: &Environment, options: &KVMap) -> LogicalRoot {
        let mut fresh = DeclarationDigests::default();
        for (name, info) in env.constants() {
            fresh = fresh.insert(
                name.clone(),
                NamedDigest::new(Environment::decl_content_digest(info)),
            );
        }
        let mut extensions: Vec<(Vec<u8>, Digest)> = env
            .extensions()
            .map(|(name, state)| (name.to_canonical_bytes(), state.content_digest()))
            .collect();
        extensions.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        pmap_merkle_logical_root(
            fresh.len(),
            fresh.entries.recompute_root_digest_from_scratch(),
            extensions.len(),
            extensions.iter().map(|(n, d)| (n.as_slice(), d)),
            Some(options),
        )
    }

    /// The digest cache must never disagree with the constants it summarizes, on every
    /// path that builds an environment: plain insertion, budgeted insertion, a planned
    /// commit, and extension-only successors.
    #[test]
    fn cached_declaration_digests_match_a_full_recomputation_on_every_path() {
        let options = KVMap::new();
        let plain = Environment::new().add_decl(axiom("a")).expect("adds");
        let budgeted = match plain
            .try_add_decl_with_budget(axiom("b"), 1, CollisionBudget::UNBOUNDED)
            .into_complete()
            .expect("completes")
        {
            DeclAdmission::Admitted(env) => Some(env),
            DeclAdmission::Rejected(_) => None,
        }
        .expect("a fresh name is admitted");
        let committed = match prepared(&budgeted, axiom("c"), DeclarationBudget::UNBOUNDED)
            .commit(&budgeted, None)
            .into_complete()
            .expect("commits")
        {
            DeclarationCommitted::Published(publication) => Some(publication.environment),
            _ => None,
        }
        .expect("a fresh planned declaration publishes");
        let extended = committed
            .register_extension(descriptor("simpExt"))
            .expect("registers")
            .push_extension_entry(&n("simpExt"), &b"e1"[..])
            .expect("pushes");
        let imported = extended
            .with_entry(
                Environment::new()
                    .add_decl(axiom("d"))
                    .expect("adds")
                    .entry(&n("d"))
                    .expect("stored"),
            )
            .expect("imports");
        let provisional = ProvisionalEnvironment::from_admitted(imported.clone())
            .assume_constants(&[axiom("e")])
            .expect("assumes");
        for env in [
            &plain,
            &budgeted,
            &committed,
            &extended,
            &imported,
            provisional.as_check_environment(),
        ] {
            assert_eq!(
                env.logical_root(&options),
                recomputed_root_merkle(env, &options)
            );
            assert_eq!(
                env.logical_root_v1(&options),
                recomputed_root_v1(env, &options)
            );
            // From the names and digests alone, whatever their order.
            let mut names: Vec<_> = env.constants().map(|(name, _)| name).collect();
            for _ in 0..2 {
                names.reverse();
                let tree = names
                    .iter()
                    .fold(DeclarationMerkleAccumulator::new(), |tree, name| {
                        let digest = env.decl_digest(name).expect("a declaration");
                        tree.insert((*name).clone(), digest)
                    });
                assert_eq!(
                    (tree.merkle_root(), tree.to_blob()),
                    env.export_declaration_digests_blob()
                );
            }
        }
    }

    #[test]
    fn extension_root_entries_are_shared_only_by_unchanged_states() {
        let number = Name::num(n("ext"), 1);
        let text = Name::str(n("ext"), "1");
        assert_eq!(number.to_display_string(), text.to_display_string());
        let build = || {
            let mut env = Environment::new().add_decl(axiom("x")).expect("adds");
            for name in [&number, &text] {
                env = env
                    .register_extension(ExtensionDescriptor {
                        name: name.clone(),
                        ..descriptor("ext")
                    })
                    .expect("distinct structural names");
            }
            env.push_extension_entry(&number, vec![1]).expect("pushes")
        };
        let base = build();
        let snapshot = base.clone();
        let mut forward = KVMap::new();
        let mut reverse = KVMap::new();
        for key in ["a", "b"] {
            forward.insert(n(key), DataValue::OfBool(true));
        }
        for key in ["b", "a"] {
            reverse.insert(n(key), DataValue::OfBool(true));
        }
        let (first, second) = std::thread::scope(|scope| {
            let a = scope.spawn(|| base.logical_root(&forward));
            let b = scope.spawn(|| snapshot.logical_root(&reverse));
            (a.join().expect("base"), b.join().expect("snapshot"))
        });
        assert_eq!(first, recomputed_root(&base, &forward));
        assert_eq!(second, recomputed_root(&base, &reverse));
        assert_ne!(first, second);
        assert_eq!(base, build(), "cache state cannot affect equality");

        let fork = base
            .push_extension_entry(&number, vec![2])
            .expect("appends");
        let unchanged = base.extensions.get(&text).expect("registered");
        assert!(unchanged.root_entry.get().is_some());
        assert!(Arc::ptr_eq(
            unchanged,
            fork.extensions.get(&text).expect("shared")
        ));
        let changed = fork.extensions.get(&number).expect("changed");
        assert!(changed.root_entry.get().is_none());
        let appended = fork.logical_root(&forward);
        assert_eq!(appended, recomputed_root(&fork, &forward));
        assert_ne!(appended, first);
        let reset = fork.reset_extension_from(&base, &number).expect("reset");
        assert_eq!(reset.logical_root(&forward), first);
        let empty = fork
            .reset_extension_from(&Environment::new(), &number)
            .expect("empty reset");
        assert_eq!(
            empty.logical_root(&forward),
            recomputed_root(&empty, &forward)
        );
        assert_ne!(empty.logical_root(&forward), first);
        assert_eq!(base.logical_root(&forward), first);
        assert_eq!(fork.logical_root(&forward), appended);
    }

    #[test]
    fn concurrent_extension_forks_share_only_the_declaration_prefix() {
        let base = Environment::new()
            .add_decl(axiom("a"))
            .expect("adds")
            .register_extension(descriptor("simpExt"))
            .expect("registers");
        let fork = base
            .push_extension_entry(&n("simpExt"), &b"one"[..])
            .expect("pushes");
        let options = KVMap::new();
        let mut changed = KVMap::new();
        changed.insert(n("pp.all"), DataValue::OfBool(true));
        let (first, second) = std::thread::scope(|scope| {
            let a = scope.spawn(|| base.logical_root(&options));
            let b = scope.spawn(|| fork.logical_root(&changed));
            (a.join().expect("base"), b.join().expect("fork"))
        });
        assert!(std::ptr::eq(base.digests.prefix(), fork.digests.prefix()));
        assert_eq!(base.logical_root(&options), first);
        assert_eq!(fork.logical_root(&changed), second);
        let ext_only = fork.logical_root(&options);
        assert_ne!(ext_only, first);
        assert_ne!(ext_only, second);
        let successor = fork.add_decl(axiom("b")).expect("adds");
        assert_ne!(successor.logical_root(&options), ext_only);
        assert_eq!(fork.logical_root(&options), ext_only);
    }

    /// The canonical-name slot is a cache. An environment whose slots `logical_root` has
    /// filled equals one built the same way whose slots are still empty, a copy taken before
    /// the fill gives the same root, and a successor of the filled environment equals one
    /// built from scratch.
    #[test]
    fn filling_the_canonical_name_cache_changes_neither_equality_nor_the_root() {
        let options = KVMap::new();
        let build = |names: &[&str]| {
            names.iter().fold(Environment::new(), |env, name| {
                env.add_decl(axiom(name)).expect("a fresh name is admitted")
            })
        };
        let filled = build(&["a", "b"]);
        let copy_before_fill = filled.clone();
        let never_filled = build(&["a", "b"]);
        let root = filled.logical_root(&options);
        assert_eq!(
            filled, never_filled,
            "a filled cache must not make environments unequal"
        );
        assert_eq!(copy_before_fill.logical_root(&options), root);
        assert_eq!(never_filled.logical_root(&options), root);
        let successor = filled.add_decl(axiom("c")).expect("adds");
        let from_scratch = build(&["a", "b", "c"]);
        assert_eq!(successor, from_scratch);
        assert_eq!(
            successor.logical_root(&options),
            from_scratch.logical_root(&options)
        );
    }

    #[test]
    fn extension_entries_enter_the_logical_root_in_order() {
        let opts = KVMap::new();
        let env = Environment::new()
            .register_extension(descriptor("simpExt"))
            .expect("registers");
        let one = env
            .push_extension_entry(&n("simpExt"), &b"e1"[..])
            .expect("pushes");
        let two = one
            .push_extension_entry(&n("simpExt"), &b"e2"[..])
            .expect("pushes");
        assert_ne!(env.logical_root(&opts), one.logical_root(&opts));
        assert_ne!(one.logical_root(&opts), two.logical_root(&opts));
        // Replay order is preserved exactly.
        let entries: Vec<&[u8]> = two
            .extension(&n("simpExt"))
            .expect("registered")
            .entries()
            .map(|e| &*e.payload)
            .collect();
        assert_eq!(entries, vec![b"e1".as_slice(), b"e2"]);
        // Unknown extension is a typed refusal.
        assert_eq!(
            env.push_extension_entry(&n("ghost"), &b"x"[..]),
            Err(EnvError::UnknownExtension { name: n("ghost") })
        );
    }

    #[test]
    fn environment_checkpoint_apply_preserves_exact_roots_and_unrelated_state() {
        let limits = CheckpointLimits::new(100, 10_000);
        let base = Environment::new()
            .add_decl(axiom("a"))
            .and_then(|env| env.register_extension(descriptor("simpExt")))
            .and_then(|env| env.register_extension(descriptor("otherExt")))
            .and_then(|env| env.push_extension_entry(&n("simpExt"), &b"base"[..]))
            .and_then(|env| env.push_extension_entry(&n("otherExt"), &b"other"[..]))
            .expect("base environment builds");
        let options = KVMap::new();
        let original = base.logical_root(&options);
        let target = base
            .push_extension_entry(&n("simpExt"), &b"suffix-a"[..])
            .and_then(|env| env.push_extension_entry(&n("simpExt"), &b"suffix-b"[..]))
            .expect("target environment builds");
        let checkpoint = completed(target.checkpoint_extension(
            &n("simpExt"),
            Some(&base),
            limits,
            ProofBudget::UNBOUNDED,
            &crate::extensions::fixture_epoch(),
            None,
        ))
        .expect("environment suffix captures");
        let restored = completed(base.apply_extension_checkpoint(
            &checkpoint,
            limits,
            ProofBudget::UNBOUNDED,
            None,
        ))
        .expect("environment suffix applies");

        assert_eq!(restored, target);
        let root = restored.logical_root(&options);
        assert_ne!(root, original);
        assert_eq!(root, recomputed_root(&target, &options));
        assert_eq!(root, target.logical_root(&options));
        assert_eq!(restored.find(&n("a")), target.find(&n("a")));
        assert_eq!(
            restored.extension(&n("otherExt")),
            target.extension(&n("otherExt"))
        );

        let divergent = Environment::new()
            .add_decl(axiom("a"))
            .and_then(|env| env.register_extension(descriptor("simpExt")))
            .and_then(|env| env.register_extension(descriptor("otherExt")))
            .and_then(|env| env.push_extension_entry(&n("simpExt"), &b"wrong"[..]))
            .and_then(|env| env.push_extension_entry(&n("otherExt"), &b"other"[..]))
            .expect("same-length divergent branch builds");
        assert!(matches!(
            completed(divergent.apply_extension_checkpoint(
                &checkpoint,
                limits,
                ProofBudget::UNBOUNDED,
                None
            )),
            Err(EnvError::Checkpoint(
                CheckpointError::BaseHistoryMismatch { .. }
            ))
        ));
        assert_eq!(
            divergent
                .extension(&n("simpExt"))
                .expect("still registered")
                .entries()
                .last()
                .expect("one entry")
                .payload
                .as_ref(),
            b"wrong"
        );
    }

    #[test]
    fn environment_full_checkpoint_replaces_only_the_registered_journal() {
        let limits = CheckpointLimits::new(100, 10_000);
        let full_descriptor = ExtensionDescriptor {
            checkpoint: CheckpointSemantics::FullJournal,
            ..descriptor("fullExt")
        };
        let destination = Environment::new()
            .add_decl(axiom("a"))
            .and_then(|env| env.register_extension(full_descriptor))
            .expect("destination builds");
        let source = destination
            .push_extension_entry(&n("fullExt"), &b"one"[..])
            .and_then(|env| env.push_extension_entry(&n("fullExt"), &b"two"[..]))
            .expect("source builds");
        let checkpoint = completed(source.checkpoint_extension(
            &n("fullExt"),
            None,
            limits,
            ProofBudget::UNBOUNDED,
            &crate::extensions::fixture_epoch(),
            None,
        ))
        .expect("full environment checkpoint captures");
        let restored = completed(destination.apply_extension_checkpoint(
            &checkpoint,
            limits,
            ProofBudget::UNBOUNDED,
            None,
        ))
        .expect("full checkpoint applies without a semantic base");
        assert_eq!(restored, source);
        assert_eq!(
            restored.logical_root(&KVMap::new()),
            source.logical_root(&KVMap::new())
        );
        assert!(matches!(
            completed(source.checkpoint_extension(
                &n("ghost"),
                None,
                limits,
                ProofBudget::UNBOUNDED,
                &crate::extensions::fixture_epoch(),
                None
            )),
            Err(EnvError::UnknownExtension { .. })
        ));
    }

    #[test]
    fn extension_contracts_enter_the_logical_root() {
        let root = |merge, checkpoint, provenance| {
            let descriptor = ExtensionDescriptor {
                name: n("contractExt"),
                merge,
                checkpoint,
                provenance,
            };
            Environment::new()
                .register_extension(descriptor)
                .and_then(|env| env.push_extension_entry(&n("contractExt"), &b"entry"[..]))
                .expect("extension environment builds")
                .logical_root(&KVMap::new())
        };

        let append = root(
            MergeSemantics::AppendOrdered,
            CheckpointSemantics::JournalSuffix,
            PayloadProvenance::Understood,
        );
        let append_again = root(
            MergeSemantics::AppendOrdered,
            CheckpointSemantics::JournalSuffix,
            PayloadProvenance::Understood,
        );
        assert_eq!(
            append, append_again,
            "identical extension contracts and journals have stable identity"
        );

        let set_union = root(
            MergeSemantics::SetUnion,
            CheckpointSemantics::JournalSuffix,
            PayloadProvenance::Understood,
        );
        let review = root(
            MergeSemantics::ConflictsRequireReview,
            CheckpointSemantics::JournalSuffix,
            PayloadProvenance::Understood,
        );
        assert_ne!(append, set_union, "merge semantics enter the root");
        assert_ne!(append, review, "merge semantics enter the root");
        assert_ne!(
            set_union, review,
            "every merge variant has distinct identity"
        );

        let full_journal = root(
            MergeSemantics::AppendOrdered,
            CheckpointSemantics::FullJournal,
            PayloadProvenance::Understood,
        );
        assert_ne!(append, full_journal, "checkpoint semantics enter the root");

        let opaque = root(
            MergeSemantics::AppendOrdered,
            CheckpointSemantics::JournalSuffix,
            PayloadProvenance::Opaque,
        );
        assert_ne!(append, opaque, "payload provenance enters the root");
    }

    #[test]
    fn add_decl_preserves_extension_state() {
        // The mutant this kills: add_decl rebuilding the environment with empty
        // extensions (state silently dropped) — found surviving by the
        // env_snapshots E2E mutation lane, then pinned here forever.
        let env = Environment::new()
            .register_extension(descriptor("simpExt"))
            .expect("registers")
            .push_extension_entry(&n("simpExt"), &b"e1"[..])
            .expect("pushes");
        let with_decl = env.add_decl(axiom("a")).expect("adds");
        let state = with_decl
            .extension(&n("simpExt"))
            .expect("extension state survives add_decl");
        assert_eq!(state.len(), 1);
        // And the delta still reaches the logical root after the decl lands.
        let opts = KVMap::new();
        let bare = Environment::new()
            .add_decl(axiom("a"))
            .and_then(|e| e.register_extension(descriptor("simpExt")))
            .expect("builds");
        assert_ne!(with_decl.logical_root(&opts), bare.logical_root(&opts));
    }

    #[test]
    fn operational_metadata_never_touches_the_logical_root() {
        let env = Environment::new().add_decl(axiom("a")).expect("adds");
        let opts = KVMap::new();
        let root = env.logical_root(&opts);

        let mut host_a = KVMap::new();
        host_a.insert(n("host"), DataValue::OfString("machine-a".into()));
        let mut host_b = KVMap::new();
        host_b.insert(n("host"), DataValue::OfString("machine-b".into()));

        // Same trusted environment, different hosts: same logical root, different
        // operational roots.
        assert_eq!(root, env.logical_root(&opts));
        assert_ne!(
            Environment::operational_root(&host_a),
            Environment::operational_root(&host_b)
        );
    }

    #[test]
    fn declaration_identity_tag_policy_is_const_exhaustive_and_cast_free() {
        const DEFINITION_TAGS: [u8; 3] = [
            definition_safety_tag(DefinitionSafety::Unsafe),
            definition_safety_tag(DefinitionSafety::Safe),
            definition_safety_tag(DefinitionSafety::Partial),
        ];
        const QUOTIENT_TAGS: [u8; 4] = [
            quot_kind_tag(QuotKind::Type),
            quot_kind_tag(QuotKind::Ctor),
            quot_kind_tag(QuotKind::Lift),
            quot_kind_tag(QuotKind::Ind),
        ];
        assert_eq!(DEFINITION_TAGS, [0, 1, 2]);
        assert_eq!(QUOTIENT_TAGS, [0, 1, 2, 3]);

        // The exact seven-row tag table, asserted against the *derived* case list
        // rather than against a hand-written one. A new variant cannot reach a digest
        // without joining a successor chain, joining one grows `ALL`, and growing
        // `ALL` changes this array's length — so the row must be written here before
        // the crate compiles again.
        const EXPECTED_TAG_TABLE: [(&str, &str, u8); DeclarationTagCase::COUNT] = [
            ("definition_safety", "unsafe", 0),
            ("definition_safety", "safe", 1),
            ("definition_safety", "partial", 2),
            ("quot_kind", "type", 0),
            ("quot_kind", "ctor", 1),
            ("quot_kind", "lift", 2),
            ("quot_kind", "ind", 3),
        ];
        let observed_tag_table: Vec<(&str, &str, u8)> = DeclarationTagCase::ALL
            .iter()
            .map(|case| (case.family(), case.variant(), case.production_tag()))
            .collect();
        assert_eq!(
            observed_tag_table.as_slice(),
            EXPECTED_TAG_TABLE.as_slice(),
            "the derived declaration-tag table drifted from its frozen seven rows"
        );

        let definition_variant_count = DeclarationTagCase::ALL
            .iter()
            .filter(|case| matches!(case, DeclarationTagCase::Definition(_)))
            .count();
        let quotient_variant_count = DeclarationTagCase::ALL
            .iter()
            .filter(|case| matches!(case, DeclarationTagCase::Quotient(_)))
            .count();
        assert_eq!(definition_variant_count, DEFINITION_TAGS.len());
        assert_eq!(quotient_variant_count, QUOTIENT_TAGS.len());

        for case in DeclarationTagCase::ALL {
            assert_eq!(
                case.production_tag(),
                case.canonical_tag(),
                "production and independently frozen tag tables diverged for {}/{}",
                case.family(),
                case.variant()
            );
        }
        eprintln!(
            "{{\"schema\":\"fln.unit.declaration-tag-work\",\"version\":1,\
             \"bead\":\"fln-amv.12\",\"claim_type\":\"bounded_model\",\
             \"scenario\":\"closed-tag-projection-policy\",\
             \"claim_scope\":\"closed_enum_tag_projection_only\",\
             \"evidence\":\"const_exhaustive_match_plus_forbid_as_conversions\",\
             \"matrix_source\":\"generated_from_exhaustive_succ_chains\",\
             \"definition_variant_count\":{definition_variant_count},\
             \"quotient_variant_count\":{quotient_variant_count},\
             \"tag_helper_output_bytes\":1,\
             \"tag_helper_input_dependent_iterations\":0,\
             \"tag_helper_owned_allocations\":0,\
             \"tag_helper_independent_cancellation_points\":0,\
             \"tag_helper_separate_resource_limit_required\":false,\
             \"enclosing_decl_content_budget_claim\":\"not_made\",\
             \"enclosing_decl_content_budget_api\":\"absent\",\
             \"resource_followup\":\"franken_lean-j8h\",\
             \"status\":\"pass\"}}"
        );
    }

    /// The coverage half of the `fln-amv.12` guard.
    ///
    /// The tag matches force a new variant to be *tagged*; the successor chains force
    /// it to be *covered*, and this proves the chains actually generate the matrix the
    /// goldens, mutants and E2E producer iterate. The three-way expectation for every
    /// enum that reaches declaration identity: a source-order **reorder** must change
    /// nothing, because the tags bind variant names rather than positions and a test
    /// that went red on a reorder would be asserting the bug; an **added** variant must
    /// fail to compile; a **changed tag value** must fail a frozen golden.
    #[test]
    fn declaration_identity_tag_matrix_is_generated_by_exhaustive_succ_chains() {
        // Walk each family's chain independently of `ALL`, so the generated matrix is
        // checked against the chains rather than against itself.
        let mut definition_chain: Vec<DefinitionSafety> = Vec::new();
        let mut safety = Some(FIRST_DEFINITION_SAFETY);
        while let Some(current) = safety {
            assert!(
                !definition_chain.contains(&current),
                "the DefinitionSafety successor chain revisits {current:?}, which would \
                 silently drop every variant after the cycle"
            );
            definition_chain.push(current);
            safety = succ_definition_safety(current);
        }
        let mut quotient_chain: Vec<QuotKind> = Vec::new();
        let mut kind = Some(FIRST_QUOT_KIND);
        while let Some(current) = kind {
            assert!(
                !quotient_chain.contains(&current),
                "the QuotKind successor chain revisits {current:?}, which would silently \
                 drop every variant after the cycle"
            );
            quotient_chain.push(current);
            kind = succ_quot_kind(current);
        }
        assert_eq!(
            definition_chain.as_slice(),
            [
                DefinitionSafety::Unsafe,
                DefinitionSafety::Safe,
                DefinitionSafety::Partial,
            ]
            .as_slice(),
            "the DefinitionSafety chain no longer enumerates every variant"
        );
        assert_eq!(
            quotient_chain.as_slice(),
            [
                QuotKind::Type,
                QuotKind::Ctor,
                QuotKind::Lift,
                QuotKind::Ind,
            ]
            .as_slice(),
            "the QuotKind chain no longer enumerates every variant"
        );

        // Exact equality, which is the both-directions assertion: every chain member
        // reaches the matrix, and the matrix contains nothing that is not a chain
        // member. Either direction alone would accept a matrix that quietly dropped a
        // variant or invented one.
        let expected: Vec<DeclarationTagCase> = definition_chain
            .iter()
            .copied()
            .map(DeclarationTagCase::Definition)
            .chain(
                quotient_chain
                    .iter()
                    .copied()
                    .map(DeclarationTagCase::Quotient),
            )
            .collect();
        assert_eq!(
            DeclarationTagCase::ALL.as_slice(),
            expected.as_slice(),
            "the generated declaration-tag matrix diverged from the successor chains"
        );

        for (index, lhs) in DeclarationTagCase::ALL.iter().enumerate() {
            for rhs in &DeclarationTagCase::ALL[index + 1..] {
                assert_ne!(
                    lhs, rhs,
                    "the generated matrix repeats a case, so one variant carries two \
                     rows and another carries none"
                );
            }
        }

        // Tags must be pairwise distinct within a family, and deliberately *not*
        // dense: retiring a variant should retire its tag forever rather than force a
        // renumbering, and renumbering is precisely the silent identity rewrite this
        // bead exists to prevent.
        for family in [
            DeclarationTagCase::ALL
                .iter()
                .filter(|case| matches!(case, DeclarationTagCase::Definition(_)))
                .collect::<Vec<_>>(),
            DeclarationTagCase::ALL
                .iter()
                .filter(|case| matches!(case, DeclarationTagCase::Quotient(_)))
                .collect::<Vec<_>>(),
        ] {
            for (index, lhs) in family.iter().enumerate() {
                for rhs in &family[index + 1..] {
                    assert_ne!(
                        lhs.production_tag(),
                        rhs.production_tag(),
                        "{}/{} and {}/{} share a tag, so two declarations that differ \
                         collide on one identity",
                        lhs.family(),
                        lhs.variant(),
                        rhs.family(),
                        rhs.variant()
                    );
                }
            }
        }

        // Every frozen count in this file's declaration-tag coverage is pinned to
        // `COUNT`, so growing the matrix cannot leave a stale expectation quietly
        // passing on a subset. `scripts/evidence.py`'s strict validator pins the same
        // 7 for the `fln.e2e.declaration-tag-matrix` bundle.
        assert_eq!(DeclarationTagCase::COUNT, 7);
        assert_eq!(
            DeclarationTagCase::COUNT * (DeclarationTagCase::COUNT - 1) / 2,
            21,
            "the frozen 21 pairwise comparisons no longer match the matrix size"
        );
        assert_eq!(
            DeclarationTagCase::COUNT * 5,
            35,
            "the frozen 35 mutant discriminations no longer match the matrix size"
        );

        eprintln!(
            "{{\"schema\":\"fln.unit.declaration-tag-coverage\",\"version\":1,\
             \"bead\":\"fln-amv.12\",\"claim_type\":\"bounded_model\",\
             \"scenario\":\"generated-tag-case-matrix\",\
             \"claim_scope\":\"declaration_tag_case_coverage_only\",\
             \"matrix_source\":\"generated_from_exhaustive_succ_chains\",\
             \"guard_kind\":\"compile_time_and_const_eval\",\
             \"added_variant_outcome\":\"compile_error\",\
             \"source_reorder_outcome\":\"no_digest_change\",\
             \"retagged_variant_outcome\":\"frozen_golden_failure\",\
             \"shortened_chain_outcome\":\"const_eval_assert\",\
             \"definition_chain_length\":{},\"quotient_chain_length\":{},\
             \"generated_case_count\":{},\"frozen_case_count\":{},\
             \"tag_density_asserted\":false,\
             \"tag_pairwise_distinct_within_family\":true,\
             \"status\":\"pass\"}}",
            definition_chain.len(),
            quotient_chain.len(),
            DeclarationTagCase::ALL.len(),
            DeclarationTagCase::COUNT
        );
    }

    #[test]
    fn declaration_identity_tag_matrix_matches_independent_model_and_roots() {
        let options = KVMap::new();
        let mut rows = Vec::with_capacity(DeclarationTagCase::ALL.len());
        for case in DeclarationTagCase::ALL {
            let info = tagged_declaration(case, false);
            let canonical_bytes =
                modeled_tagged_declaration_bytes(case, &info, DeclarationTagDigestModel::Canonical);
            let expected_digest = hash(Domain::DeclContent, &canonical_bytes);
            let actual_digest = Environment::decl_content_digest(&info);
            assert_eq!(
                actual_digest,
                expected_digest,
                "production declaration identity diverged from the independent model for {}/{}",
                case.family(),
                case.variant()
            );
            let repeated_digest =
                Environment::decl_content_digest(&tagged_declaration(case, false));
            assert_eq!(
                actual_digest,
                repeated_digest,
                "declaration digest was not repeatable for {}/{}",
                case.family(),
                case.variant()
            );

            let environment = Environment::new()
                .add_decl(info.clone())
                .expect("single tagged declaration fixture builds");
            let actual_root = environment.logical_root(&options);
            let mut expected_root_builder = PmapMerkleRootBuilder::new();
            expected_root_builder.add_decl(info.name(), expected_digest);
            expected_root_builder.set_options(&options);
            let expected_root = expected_root_builder.finalize();
            assert_eq!(
                actual_root, expected_root,
                "tagged declaration digest did not propagate exactly into the logical root"
            );
            let repeated_root = Environment::new()
                .add_decl(tagged_declaration(case, false))
                .expect("repeated tagged declaration fixture builds")
                .logical_root(&options);
            assert_eq!(
                actual_root,
                repeated_root,
                "logical root was not repeatable for {}/{}",
                case.family(),
                case.variant()
            );

            let modeled_stream_hash = hash(Domain::Fixture, &canonical_bytes);
            assert_eq!(
                canonical_bytes.len(),
                case.golden_stream_bytes(),
                "complete modeled stream byte count drifted for {}/{}",
                case.family(),
                case.variant()
            );
            assert_eq!(
                modeled_stream_hash.to_hex(),
                case.golden_stream_hash(),
                "complete modeled stream hash drifted for {}/{}",
                case.family(),
                case.variant()
            );
            assert_eq!(
                actual_digest.to_hex(),
                case.golden_digest(),
                "declaration digest golden drifted for {}/{}",
                case.family(),
                case.variant()
            );
            let actual_root_v1 = environment.logical_root_v1(&options);
            assert_eq!(
                actual_root_v1.0.to_hex(),
                case.golden_root(),
                "legacy v1 logical root golden drifted for {}/{}",
                case.family(),
                case.variant()
            );
            assert_ne!(
                actual_root,
                actual_root_v1,
                "pmap-merkle/2 logical root must stay domain-separated from v1 for {}/{}",
                case.family(),
                case.variant()
            );
            eprintln!(
                "{{\"schema\":\"fln.unit.declaration-tag-identity\",\"version\":1,\
                 \"bead\":\"fln-amv.12\",\"claim_type\":\"bounded_model\",\
                 \"scenario\":\"rich-same-name-seven-row-matrix\",\
                 \"family\":\"{}\",\"variant\":\"{}\",\"canonical_tag\":{},\
                 \"fixture_id\":\"rich-same-name-v1\",\
                 \"modeled_canonical_stream_bytes\":{},\
                 \"modeled_canonical_stream_hash\":\"{modeled_stream_hash}\",\
                 \"expected_digest\":\"{expected_digest}\",\
                 \"actual_digest\":\"{actual_digest}\",\
                 \"repeated_digest\":\"{repeated_digest}\",\
                 \"expected_root\":\"{expected_root}\",\
                 \"actual_root\":\"{actual_root}\",\
                 \"repeated_root\":\"{repeated_root}\",\
                 \"frozen_stream_digest_root_goldens\":\"match\",\
                 \"root_propagation\":\"exact\",\"status\":\"pass\"}}",
                case.family(),
                case.variant(),
                case.canonical_tag(),
                canonical_bytes.len()
            );
            rows.push((case, actual_digest));
        }

        let unique_digests: HashSet<_> = rows.iter().map(|(_, digest)| *digest).collect();
        assert_eq!(
            unique_digests.len(),
            DeclarationTagCase::ALL.len(),
            "all seven declaration tag cases must have distinct content identity"
        );
        let mut pairwise_comparisons = 0usize;
        for (index, (lhs_case, lhs_digest)) in rows.iter().enumerate() {
            for (rhs_case, rhs_digest) in &rows[index + 1..] {
                assert_ne!(
                    lhs_digest,
                    rhs_digest,
                    "distinct tag cases aliased: {}/{} and {}/{}",
                    lhs_case.family(),
                    lhs_case.variant(),
                    rhs_case.family(),
                    rhs_case.variant()
                );
                pairwise_comparisons += 1;
            }
        }
        assert_eq!(pairwise_comparisons, 21);
        let case_count = DeclarationTagCase::COUNT;
        let unique_digest_count = unique_digests.len();
        eprintln!(
            "{{\"schema\":\"fln.unit.declaration-tag-identity-summary\",\"version\":1,\
             \"bead\":\"fln-amv.12\",\"claim_type\":\"bounded_model\",\
             \"scenario\":\"rich-same-name-seven-row-matrix\",\
             \"case_count\":{case_count},\"unique_digest_count\":{unique_digest_count},\
             \"pairwise_comparisons\":{pairwise_comparisons},\
             \"expected_pairwise_comparisons\":21,\
             \"model\":\"independent-complete-definition-quotient-stream-v1\",\
             \"root_propagation\":\"production-environment-exact\",\
             \"status\":\"pass\"}}"
        );
    }

    #[test]
    fn declaration_identity_tag_named_mutants_are_discriminated() {
        let options = KVMap::new();
        let mut digest_discriminations = 0usize;
        let mut root_propagation_discriminations = 0usize;
        for case in DeclarationTagCase::ALL {
            let info = tagged_declaration(case, false);
            let canonical_bytes =
                modeled_tagged_declaration_bytes(case, &info, DeclarationTagDigestModel::Canonical);
            let canonical_digest = Environment::decl_content_digest(&info);
            assert_eq!(
                canonical_digest,
                hash(Domain::DeclContent, &canonical_bytes),
                "production digest must equal the independent canonical stream model"
            );
            let canonical_stream_hash = hash(Domain::Fixture, &canonical_bytes);
            let canonical_environment = Environment::new()
                .add_decl(info.clone())
                .expect("single tagged declaration fixture builds");
            let canonical_root = canonical_environment.logical_root(&options);
            let mut canonical_model_root_builder = PmapMerkleRootBuilder::new();
            canonical_model_root_builder.add_decl(info.name(), canonical_digest);
            canonical_model_root_builder.set_options(&options);
            assert_eq!(
                canonical_root,
                canonical_model_root_builder.finalize(),
                "production logical root must propagate the canonical modeled digest exactly"
            );

            for (mutation, model) in [
                ("omit_tag", DeclarationTagDigestModel::OmitTag),
                ("debug_text", DeclarationTagDigestModel::DebugText),
                (
                    "cast_after_source_reorder",
                    DeclarationTagDigestModel::CastAfterSourceReorder,
                ),
                (
                    "move_tag_across_adjacent_field",
                    DeclarationTagDigestModel::MoveTagAcrossAdjacentField,
                ),
                ("wrong_domain", DeclarationTagDigestModel::WrongDomain),
            ] {
                let mutated_bytes = modeled_tagged_declaration_bytes(case, &info, model);
                let mutated_digest = modeled_tagged_declaration_digest(case, &info, model);
                assert_ne!(
                    canonical_digest,
                    mutated_digest,
                    "{mutation} mutant survived for {}/{}",
                    case.family(),
                    case.variant()
                );
                match model {
                    DeclarationTagDigestModel::OmitTag => {
                        assert_eq!(
                            canonical_bytes.len(),
                            mutated_bytes.len() + 1,
                            "omitting the fixed tag must remove exactly one byte"
                        );
                        assert_ne!(
                            mutated_bytes, canonical_bytes,
                            "omitting the fixed tag must change the modeled stream"
                        );
                    }
                    DeclarationTagDigestModel::DebugText => {
                        assert_eq!(
                            mutated_bytes.len(),
                            canonical_bytes.len() + 7 + case.variant().len(),
                            "debug text must replace one byte with a length-prefixed variant"
                        );
                        assert_ne!(
                            mutated_bytes, canonical_bytes,
                            "debug text must change the modeled stream"
                        );
                    }
                    DeclarationTagDigestModel::CastAfterSourceReorder
                    | DeclarationTagDigestModel::MoveTagAcrossAdjacentField => {
                        assert_eq!(
                            mutated_bytes.len(),
                            canonical_bytes.len(),
                            "{mutation} must isolate value/order rather than stream size"
                        );
                        assert_ne!(
                            mutated_bytes, canonical_bytes,
                            "{mutation} must change bytes while preserving stream size"
                        );
                    }
                    DeclarationTagDigestModel::WrongDomain => {
                        assert_eq!(
                            mutated_bytes, canonical_bytes,
                            "wrong-domain mutation must change only domain separation"
                        );
                    }
                    DeclarationTagDigestModel::Canonical => {
                        unreachable!("canonical is not a mutation")
                    }
                }

                let mutated_stream_hash = hash(Domain::Fixture, &mutated_bytes);
                let mut mutated_root_builder = PmapMerkleRootBuilder::new();
                mutated_root_builder.add_decl(info.name(), mutated_digest);
                mutated_root_builder.set_options(&options);
                let mutated_root = mutated_root_builder.finalize();
                assert_ne!(
                    canonical_root,
                    mutated_root,
                    "{mutation} root-propagation mutant survived for {}/{}",
                    case.family(),
                    case.variant()
                );
                digest_discriminations += 1;
                root_propagation_discriminations += 1;
                eprintln!(
                    "{{\"schema\":\"fln.unit.declaration-tag-mutant\",\"version\":1,\
                     \"bead\":\"fln-amv.12\",\"claim_type\":\"bounded_model\",\
                     \"scenario\":\"named-tag-identity-mutants\",\
                     \"family\":\"{}\",\"variant\":\"{}\",\
                     \"mutation\":\"{mutation}\",\"canonical_tag\":{},\
                     \"root_mutation\":\"failed_root_propagation\",\
                     \"modeled_canonical_stream_bytes\":{},\
                     \"modeled_mutated_stream_bytes\":{},\
                     \"modeled_canonical_stream_hash\":\"{canonical_stream_hash}\",\
                     \"modeled_mutated_stream_hash\":\"{mutated_stream_hash}\",\
                     \"canonical_digest\":\"{canonical_digest}\",\
                     \"mutated_digest\":\"{mutated_digest}\",\
                     \"production_canonical_root\":\"{canonical_root}\",\
                     \"modeled_mutated_root\":\"{mutated_root}\",\
                     \"expected_digest_relation\":\"different\",\
                     \"actual_digest_relation\":\"different\",\
                     \"expected_root_relation\":\"different\",\
                     \"actual_root_relation\":\"different\",\"status\":\"pass\"}}",
                    case.family(),
                    case.variant(),
                    case.canonical_tag(),
                    canonical_bytes.len(),
                    mutated_bytes.len()
                );
            }
        }
        assert_eq!(
            digest_discriminations, 35,
            "five digest mutants must be killed for all seven cases"
        );
        assert_eq!(
            root_propagation_discriminations, 35,
            "all five digest mutants must propagate to distinct roots for all seven cases"
        );
        let case_count = DeclarationTagCase::COUNT;
        eprintln!(
            "{{\"schema\":\"fln.unit.declaration-tag-mutants-summary\",\"version\":1,\
             \"bead\":\"fln-amv.12\",\"claim_type\":\"bounded_model\",\
             \"scenario\":\"named-tag-identity-mutants\",\
             \"case_count\":{case_count},\"digest_mutation_classes\":5,\
             \"root_mutation_class\":\"failed_root_propagation\",\
             \"root_propagation_input_classes\":5,\
             \"digest_discriminations\":{digest_discriminations},\
             \"root_propagation_discriminations\":{root_propagation_discriminations},\
             \"total_discriminations\":{},\"status\":\"pass\"}}",
            digest_discriminations + root_propagation_discriminations
        );
    }

    #[test]
    fn declaration_identity_tag_is_stable_across_1_8_32_concurrent_complete_builds() {
        let cases = DeclarationTagCase::ALL.to_vec();
        let options = KVMap::new();
        let canonical_environment = tagged_environment(cases.iter().copied());

        let mut expected_root_builder = PmapMerkleRootBuilder::new();
        for case in cases.iter().copied() {
            let info = tagged_declaration(case, true);
            let digest = modeled_tagged_declaration_digest(
                case,
                &info,
                DeclarationTagDigestModel::Canonical,
            );
            expected_root_builder.add_decl(info.name(), digest);
        }
        expected_root_builder.set_options(&options);
        let expected_root = expected_root_builder.finalize();
        assert_eq!(
            canonical_environment.logical_root(&options),
            expected_root,
            "canonical seven-declaration environment diverged from the aggregate model"
        );

        let omitted_root = tagged_environment(cases.iter().copied().skip(1)).logical_root(&options);
        assert_ne!(
            omitted_root, expected_root,
            "omitting one tagged declaration must change the aggregate root"
        );
        let mut source_order_root_builder = PmapMerkleRootBuilder::new();
        for (index, case) in cases.iter().copied().enumerate() {
            let info = tagged_declaration(case, true);
            let model = if index == 0 {
                DeclarationTagDigestModel::CastAfterSourceReorder
            } else {
                DeclarationTagDigestModel::Canonical
            };
            source_order_root_builder.add_decl(
                info.name(),
                modeled_tagged_declaration_digest(case, &info, model),
            );
        }
        source_order_root_builder.set_options(&options);
        let source_order_root = source_order_root_builder.finalize();
        assert_ne!(
            source_order_root, expected_root,
            "one source-order-dependent tag must change the aggregate root"
        );

        for worker_count in [1usize, 8, 32] {
            let results = std::thread::scope(|scope| {
                let handles: Vec<_> = (0..worker_count)
                    .map(|worker_index| {
                        let permutation = permuted_tag_cases(&cases, worker_index);
                        scope.spawn(move || {
                            let order_id = tag_case_order_id(&permutation);
                            let raw_order = permutation
                                .iter()
                                .map(|case| (case.family(), case.variant()))
                                .collect::<Vec<_>>();
                            let environment = tagged_environment(permutation.iter().copied());
                            let root = environment.logical_root(&KVMap::new());
                            (order_id, raw_order, environment, root)
                        })
                    })
                    .collect();
                handles
                    .into_iter()
                    .map(|handle| handle.join().expect("declaration tag worker joins"))
                    .collect::<Vec<_>>()
            });
            assert_eq!(results.len(), worker_count);
            let order_ids: HashSet<_> = results
                .iter()
                .map(|(order_id, _, _, _)| *order_id)
                .collect();
            let raw_orders: HashSet<_> = results
                .iter()
                .map(|(_, raw_order, _, _)| raw_order.clone())
                .collect();
            let distinct_full_permutations = raw_orders.len();
            assert_eq!(
                distinct_full_permutations, worker_count,
                "every worker must receive a distinct raw seven-case permutation"
            );
            assert_eq!(
                order_ids.len(),
                distinct_full_permutations,
                "hashed order ids must preserve the measured raw permutation cardinality"
            );

            let mut worker_roots = Vec::with_capacity(results.len());
            for (worker_index, (order_id, raw_order, environment, actual_root)) in
                results.iter().enumerate()
            {
                assert_eq!(
                    raw_order.len(),
                    DeclarationTagCase::ALL.len(),
                    "every worker order must contain all seven declaration-tag cases"
                );
                let raw_input_order_labels = raw_order
                    .iter()
                    .map(|(family, variant)| format!("{family}/{variant}"))
                    .collect::<Vec<_>>()
                    .join(">");
                assert_eq!(
                    environment, &canonical_environment,
                    "{worker_count}-worker environment diverged for order {order_id}"
                );
                assert_eq!(
                    *actual_root, expected_root,
                    "{worker_count}-worker root diverged for order {order_id}"
                );
                assert_eq!(
                    environment.logical_root(&options),
                    *actual_root,
                    "worker root was not repeatable"
                );
                for case in cases.iter().copied() {
                    let expected_info = tagged_declaration(case, true);
                    let actual_info = environment
                        .find(expected_info.name())
                        .expect("worker retains every tagged declaration");
                    assert_eq!(actual_info, &expected_info);
                    assert_eq!(
                        Environment::decl_content_digest(actual_info),
                        modeled_tagged_declaration_digest(
                            case,
                            &expected_info,
                            DeclarationTagDigestModel::Canonical,
                        ),
                        "worker declaration digest diverged for {}/{}",
                        case.family(),
                        case.variant()
                    );
                }
                worker_roots.push(*actual_root);
                let case_count = DeclarationTagCase::COUNT;
                eprintln!(
                    "{{\"schema\":\"fln.unit.declaration-tag-concurrent-build\",\
                     \"version\":1,\"bead\":\"fln-amv.12\",\
                     \"claim_type\":\"bounded_model\",\
                     \"scenario\":\"complete-environment-thread-matrix\",\
                     \"invariant_relation\":\"supports-local-environment-identity-slice\",\
                     \"gate_relation\":\"partial-component-evidence\",\
                     \"execution_model\":\"independent_complete_build_per_worker\",\
                     \"concurrent_worker_count\":{worker_count},\
                     \"worker_index\":{worker_index},\
                     \"input_order_id\":\"{order_id}\",\
                     \"raw_input_order_case_count\":{},\
                     \"raw_input_order_labels\":\"{raw_input_order_labels}\",\
                     \"declaration_cases\":{case_count},\"actual_root\":\"{actual_root}\",\
                     \"expected_root\":\"{expected_root}\",\
                     \"full_environment_equal\":true,\
                     \"per_name_digest_equal\":true,\"status\":\"pass\"}}",
                    raw_order.len()
                );
            }

            let mut sorted_order_ids: Vec<_> = order_ids.into_iter().collect();
            sorted_order_ids.sort_unstable();
            let mut order_set_writer = CanonWriter::new();
            order_set_writer.str("fln.test.declaration-tag-order-set");
            order_set_writer.u16(1);
            order_set_writer.u64(usize_to_u64(sorted_order_ids.len()));
            for order_id in sorted_order_ids {
                order_set_writer.bytes(&order_id.0);
            }
            let order_set_hash = hash(Domain::Fixture, &order_set_writer.into_bytes());

            worker_roots.sort_unstable();
            let mut root_set_writer = CanonWriter::new();
            root_set_writer.str("fln.test.declaration-tag-worker-roots");
            root_set_writer.u16(1);
            root_set_writer.u64(usize_to_u64(worker_roots.len()));
            for root in worker_roots {
                root_set_writer.bytes(&root.0.0);
            }
            let worker_roots_hash = hash(Domain::Fixture, &root_set_writer.into_bytes());
            let case_count = DeclarationTagCase::COUNT;
            eprintln!(
                "{{\"schema\":\"fln.unit.declaration-tag-concurrent-build-summary\",\
                 \"version\":1,\"bead\":\"fln-amv.12\",\
                 \"claim_type\":\"bounded_model\",\
                 \"scenario\":\"complete-environment-thread-matrix\",\
                 \"invariant_relation\":\"supports-local-environment-identity-slice\",\
                 \"gate_relation\":\"partial-component-evidence\",\
                 \"permutation_scheme\":\"affine-modulo-seven-v1\",\
                 \"concurrent_worker_count\":{worker_count},\
                 \"productive_workers\":{},\"distinct_full_permutations\":{},\
                 \"declaration_cases_per_worker\":{case_count},\
                 \"order_set_hash\":\"{order_set_hash}\",\
                 \"worker_roots_hash\":\"{worker_roots_hash}\",\
                 \"expected_root\":\"{expected_root}\",\
                 \"omitted_declaration_root\":\"{omitted_root}\",\
                 \"source_order_mutant_root\":\"{source_order_root}\",\
                 \"full_environment_equal\":true,\
                 \"per_name_digest_equal\":true,\
                 \"omission_negative_control\":\"pass\",\
                 \"source_order_negative_control\":\"pass\",\"status\":\"pass\"}}",
                results.len(),
                distinct_full_permutations
            );
        }
    }

    /// The `fln-amv.12` child matrix, as lane-consumable evidence.
    ///
    /// The unit coverage above already proves the substance; what it emits is
    /// `fln.unit.*` on stderr, which is a developer-facing summary rather than a
    /// record the shared env_snapshots lane can validate. This emits the same facts
    /// as `fln.e2e.declaration-tag-matrix/1` on stdout, one row per tag case plus a
    /// summary, so `fln-amv.14`'s authoritative bundle can carry a separately
    /// identifiable fln-amv.12 child instead of citing unit-only evidence.
    ///
    /// Every number here is produced by real work through the real API in this run.
    /// Nothing is restated from the unit test.
    #[test]
    fn declaration_tag_matrix_e2e_emits_detailed_real_path_evidence() {
        let run_id = std::env::var("FLN_ENV_E2E_RUN_ID")
            .unwrap_or_else(|_| "standalone-cargo-test".to_owned());
        assert!(
            run_id
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_')),
            "E2E run id must be JSON-safe ASCII"
        );
        let options = KVMap::new();
        let started = std::time::Instant::now();
        let mut digests = Vec::with_capacity(DeclarationTagCase::ALL.len());

        for case in DeclarationTagCase::ALL {
            let case_started = std::time::Instant::now();
            let info = tagged_declaration(case, false);
            let canonical_bytes =
                modeled_tagged_declaration_bytes(case, &info, DeclarationTagDigestModel::Canonical);
            let expected_digest = hash(Domain::DeclContent, &canonical_bytes);
            let actual_digest = Environment::decl_content_digest(&info);
            let repeated_digest =
                Environment::decl_content_digest(&tagged_declaration(case, false));
            let stream_hash = hash(Domain::Fixture, &canonical_bytes);
            let environment = Environment::new()
                .add_decl(info.clone())
                .expect("single tagged declaration fixture builds");
            let actual_root = environment.logical_root(&options);
            let mut expected_root_builder = PmapMerkleRootBuilder::new();
            expected_root_builder.add_decl(info.name(), expected_digest);
            expected_root_builder.set_options(&options);
            let expected_root = expected_root_builder.finalize();

            // The production tag must equal the frozen canonical tag: that identity is
            // the whole point of fln-amv.12, since `as u8` would silently track source
            // order instead.
            assert_eq!(
                case.production_tag(),
                case.canonical_tag(),
                "{}/{} production tag drifted from its frozen canonical tag",
                case.family(),
                case.variant()
            );
            assert_eq!(actual_digest, expected_digest);
            assert_eq!(actual_digest, repeated_digest);
            assert_eq!(actual_root, expected_root);
            assert_eq!(canonical_bytes.len(), case.golden_stream_bytes());
            assert_eq!(stream_hash.to_string(), case.golden_stream_hash());
            assert_eq!(actual_digest.to_string(), case.golden_digest());
            digests.push((case, actual_digest));

            println!(
                "{{\"schema\":\"fln.e2e.declaration-tag-matrix\",\"version\":1,\
                 \"run_id\":\"{run_id}\",\"beads\":[\"fln-amv.12\",\"fln-amv.14\"],\
                 \"scenario\":\"declaration-tag-matrix\",\"case\":\"{}/{}\",\
                 \"family\":\"{}\",\"variant\":\"{}\",\"kind\":\"{}\",\
                 \"canonical_tag\":{},\"production_tag\":{},\
                 \"tag_source\":\"explicit_exhaustive_match\",\
                 \"stream_bytes\":{},\"golden_stream_bytes\":{},\
                 \"stream_hash\":\"{stream_hash}\",\"golden_stream_hash\":\"{}\",\
                 \"expected_digest\":\"{expected_digest}\",\"actual_digest\":\"{actual_digest}\",\
                 \"golden_digest\":\"{}\",\"repeated_digest\":\"{repeated_digest}\",\
                 \"digest_relation\":\"equal\",\"repeat_relation\":\"equal\",\
                 \"expected_root\":\"{expected_root}\",\"actual_root\":\"{actual_root}\",\
                 \"root_relation\":\"equal\",\"model\":\"independent-complete-stream-v1\",\
                 \"status\":\"pass\",\"elapsed_us\":{},\"final_state\":\"verified\"}}",
                case.family(),
                case.variant(),
                case.family(),
                case.variant(),
                case.kind_name(),
                case.canonical_tag(),
                case.production_tag(),
                canonical_bytes.len(),
                case.golden_stream_bytes(),
                case.golden_stream_hash(),
                case.golden_digest(),
                case_started.elapsed().as_micros()
            );
        }

        // Pairwise distinctness, counted rather than asserted in bulk, so the record
        // states how much comparison actually happened.
        let mut pairwise_comparisons = 0usize;
        for (index, (_, lhs)) in digests.iter().enumerate() {
            for (_, rhs) in &digests[index + 1..] {
                assert_ne!(lhs, rhs, "two declaration tag cases aliased");
                pairwise_comparisons += 1;
            }
        }
        assert_eq!(pairwise_comparisons, 21);

        // The thread matrix, run for real: every worker builds the full seven-case
        // environment under its own permutation and must land on one root.
        let cases = DeclarationTagCase::ALL.to_vec();
        let canonical_environment = tagged_environment(cases.iter().copied());
        let canonical_root = canonical_environment.logical_root(&options);
        let mut thread_rows = Vec::new();
        for worker_count in [1usize, 8, 32] {
            let thread_started = std::time::Instant::now();
            let roots = std::thread::scope(|scope| {
                let handles: Vec<_> = (0..worker_count)
                    .map(|worker_index| {
                        let permutation = permuted_tag_cases(&cases, worker_index);
                        scope.spawn(move || {
                            tagged_environment(permutation.iter().copied())
                                .logical_root(&KVMap::new())
                        })
                    })
                    .collect();
                handles
                    .into_iter()
                    .map(|handle| handle.join().expect("tag matrix worker joins"))
                    .collect::<Vec<_>>()
            });
            assert_eq!(roots.len(), worker_count);
            let distinct: HashSet<_> = roots.iter().collect();
            assert_eq!(
                distinct.len(),
                1,
                "{worker_count} workers disagreed on the aggregate root"
            );
            assert_eq!(roots[0], canonical_root);
            thread_rows.push((worker_count, thread_started.elapsed().as_micros()));
            println!(
                "{{\"schema\":\"fln.e2e.declaration-tag-matrix\",\"version\":1,\
                 \"run_id\":\"{run_id}\",\"beads\":[\"fln-amv.12\",\"fln-amv.14\"],\
                 \"scenario\":\"declaration-tag-thread-matrix\",\
                 \"worker_count\":{worker_count},\"distinct_root_count\":1,\
                 \"expected_root\":\"{canonical_root}\",\"actual_root\":\"{}\",\
                 \"root_relation\":\"equal\",\"order_independence\":\"proven\",\
                 \"status\":\"pass\",\"elapsed_us\":{},\"final_state\":\"verified\"}}",
                roots[0],
                thread_started.elapsed().as_micros()
            );
        }

        // The named defect: one tag encoded by source-order cast instead of its frozen
        // value must move the aggregate root. Without this the matrix above would pass
        // just as happily against a cast-based encoder.
        let mut source_order_builder = PmapMerkleRootBuilder::new();
        for (index, case) in cases.iter().copied().enumerate() {
            let info = tagged_declaration(case, true);
            let model = if index == 0 {
                DeclarationTagDigestModel::CastAfterSourceReorder
            } else {
                DeclarationTagDigestModel::Canonical
            };
            source_order_builder.add_decl(
                info.name(),
                modeled_tagged_declaration_digest(case, &info, model),
            );
        }
        source_order_builder.set_options(&options);
        let source_order_root = source_order_builder.finalize();
        assert_ne!(source_order_root, canonical_root);

        let omitted_root = tagged_environment(cases.iter().copied().skip(1)).logical_root(&options);
        assert_ne!(omitted_root, canonical_root);

        println!(
            "{{\"schema\":\"fln.e2e.declaration-tag-matrix\",\"version\":1,\
             \"run_id\":\"{run_id}\",\"beads\":[\"fln-amv.12\",\"fln-amv.14\"],\
             \"scenario\":\"declaration-tag-summary\",\"case_count\":{},\
             \"unique_digest_count\":{},\"pairwise_comparisons\":{pairwise_comparisons},\
             \"expected_pairwise_comparisons\":21,\"thread_matrix\":[1,8,32],\
             \"thread_matrix_roots_distinct\":1,\
             \"canonical_root\":\"{canonical_root}\",\
             \"source_order_defect_root\":\"{source_order_root}\",\
             \"source_order_defect_relation\":\"differs\",\
             \"omitted_declaration_root\":\"{omitted_root}\",\
             \"omitted_declaration_relation\":\"differs\",\
             \"named_defects_discriminated\":[\"cast_after_source_reorder\",\
             \"omitted_declaration\"],\"claim_type\":\"bounded_model\",\
             \"status\":\"pass\",\"elapsed_us\":{},\"final_state\":\"verified\"}}",
            DeclarationTagCase::ALL.len(),
            digests
                .iter()
                .map(|(_, digest)| *digest)
                .collect::<HashSet<_>>()
                .len(),
            started.elapsed().as_micros()
        );
        assert_eq!(thread_rows.len(), 3);
    }

    /// The `fln-amv.1` child matrix, as lane-consumable evidence.
    ///
    /// Companion to `declaration_tag_matrix_e2e_emits_detailed_real_path_evidence`
    /// and the same division of labour: the unit test above proves the boundaries and
    /// keeps its `fln.unit.*` summary on stderr; this emits
    /// `fln.e2e.declaration-membership/1` on stdout so `fln-amv.14`'s bundle can carry
    /// a separately identifiable fln-amv.1 child.
    ///
    /// One row per (kind, membership boundary), one defect row per kind, one summary.
    #[test]
    fn declaration_membership_matrix_e2e_emits_detailed_real_path_evidence() {
        const LARGE_MEMBER_COUNT: usize = 4_096;
        let run_id = std::env::var("FLN_ENV_E2E_RUN_ID")
            .unwrap_or_else(|_| "standalone-cargo-test".to_owned());
        assert!(
            run_id
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_')),
            "E2E run id must be JSON-safe ASCII"
        );
        let options = KVMap::new();
        let started = std::time::Instant::now();
        let large_members: Vec<Name> = (0..LARGE_MEMBER_COUNT)
            .map(|index| Name::num(n("member"), usize_to_u64(index)))
            .collect();
        // The boundary set the bead names, in a fixed order so a validator can key on
        // it: empty, singleton, repeated, ordered, reordered, renamed, declared-large.
        let boundary_cases: Vec<(&str, Vec<Name>)> = vec![
            ("empty", Vec::new()),
            ("singleton", vec![n("d")]),
            ("repeated", vec![n("d"), n("d")]),
            ("ordered", vec![n("d"), n("e")]),
            ("reordered", vec![n("e"), n("d")]),
            ("renamed", vec![n("d"), n("f")]),
            ("declared_large", large_members),
        ];
        let mut total_rows = 0usize;

        for kind in AllBearingKind::ALL {
            let mut digests = Vec::with_capacity(boundary_cases.len());
            for (case, members) in &boundary_cases {
                let case_started = std::time::Instant::now();
                let info = all_bearing_decl(kind, members.clone());
                let actual_digest = Environment::decl_content_digest(&info);
                let expected_digest = modeled_all_bearing_digest(
                    &info,
                    MembershipModel::Canonical,
                    Domain::DeclContent,
                );
                let repeated_digest =
                    Environment::decl_content_digest(&all_bearing_decl(kind, members.clone()));
                assert_eq!(actual_digest, expected_digest);
                assert_eq!(actual_digest, repeated_digest);

                // Root propagation, proved rather than assumed: the environment's root
                // must equal a root built independently from this exact digest.
                let environment = Environment::new()
                    .add_decl(info.clone())
                    .expect("fixture declaration is valid");
                let actual_root = environment.logical_root(&options);
                let mut expected_root_builder = PmapMerkleRootBuilder::new();
                expected_root_builder.add_decl(info.name(), actual_digest);
                expected_root_builder.set_options(&options);
                let expected_root = expected_root_builder.finalize();
                assert_eq!(actual_root, expected_root);
                digests.push(actual_digest);
                total_rows += 1;

                println!(
                    "{{\"schema\":\"fln.e2e.declaration-membership\",\"version\":1,\
                     \"run_id\":\"{run_id}\",\"beads\":[\"fln-amv.1\",\"fln-amv.14\"],\
                     \"scenario\":\"declaration-membership-matrix\",\"kind\":\"{}\",\
                     \"membership_case\":\"{case}\",\"member_count\":{},\
                     \"expected_digest\":\"{expected_digest}\",\
                     \"actual_digest\":\"{actual_digest}\",\
                     \"repeated_digest\":\"{repeated_digest}\",\
                     \"digest_relation\":\"equal\",\"repeat_relation\":\"equal\",\
                     \"expected_root\":\"{expected_root}\",\"actual_root\":\"{actual_root}\",\
                     \"root_relation\":\"equal\",\"root_propagation\":\"exact\",\
                     \"model\":\"independent-canonical-membership-v1\",\
                     \"status\":\"pass\",\"elapsed_us\":{},\"final_state\":\"verified\"}}",
                    kind.label(),
                    members.len(),
                    case_started.elapsed().as_micros()
                );
            }

            // Every boundary distinction the bead names, counted so the record states
            // how much discrimination actually happened rather than asserting in bulk.
            let distinctions = [
                ("empty_vs_singleton", digests[0], digests[1]),
                ("singleton_vs_repeated", digests[1], digests[2]),
                ("solo_vs_grouped", digests[1], digests[3]),
                ("multiplicity_vs_identity", digests[2], digests[3]),
                ("membership_order", digests[3], digests[4]),
                ("member_names", digests[3], digests[5]),
                ("declared_large_boundary", digests[5], digests[6]),
            ];
            for (label, left, right) in distinctions {
                assert_ne!(left, right, "{} lost the {label} distinction", kind.label());
            }

            // The named defect models. Each must move the digest away from canonical;
            // a model that agreed would mean the defect is unobservable here, which is
            // precisely what fln-amv.1 was filed about for OpaqueVal.all.
            let grouped = all_bearing_decl(kind, vec![n("d"), n("e")]);
            let canonical = Environment::decl_content_digest(&grouped);
            let dropped = modeled_all_bearing_digest(
                &grouped,
                MembershipModel::DropList,
                Domain::DeclContent,
            );
            let omitted_count = modeled_all_bearing_digest(
                &grouped,
                MembershipModel::OmitCount,
                Domain::DeclContent,
            );
            let sorted = modeled_all_bearing_digest(
                &all_bearing_decl(kind, vec![n("e"), n("d")]),
                MembershipModel::SortMembers,
                Domain::DeclContent,
            );
            let wrong_domain =
                modeled_all_bearing_digest(&grouped, MembershipModel::Canonical, Domain::Fixture);
            assert_ne!(canonical, dropped, "{} dropped-list", kind.label());
            assert_ne!(canonical, omitted_count, "{} omitted-count", kind.label());
            assert_ne!(canonical, wrong_domain, "{} wrong-domain", kind.label());
            // Sorting members erases the ordered/reordered distinction. The defect is
            // the COLLAPSE, not a difference: the model maps [d,e] and [e,d] onto one
            // value while the real encoder keeps them apart. Comparing the model
            // against canonical([d,e]) finds them equal and proves nothing -- the
            // discriminating comparison is against the real encoder on the SAME
            // reordered input.
            let sorted_forward = modeled_all_bearing_digest(
                &grouped,
                MembershipModel::SortMembers,
                Domain::DeclContent,
            );
            let canonical_reordered =
                Environment::decl_content_digest(&all_bearing_decl(kind, vec![n("e"), n("d")]));
            assert_eq!(
                sorted,
                sorted_forward,
                "{} sort-members model must collapse the two orders",
                kind.label()
            );
            assert_ne!(
                sorted,
                canonical_reordered,
                "{} order-erasing model must differ from the real encoder on [e,d]",
                kind.label()
            );
            assert_ne!(
                canonical,
                canonical_reordered,
                "{} real encoder must keep the two orders distinct",
                kind.label()
            );

            // Failed root propagation: a root built from the dropped-list digest must
            // differ from the real one, so a stale digest cannot reach the same root.
            let mut stale_root_builder = PmapMerkleRootBuilder::new();
            stale_root_builder.add_decl(grouped.name(), dropped);
            stale_root_builder.set_options(&options);
            let stale_root = stale_root_builder.finalize();
            let real_root = Environment::new()
                .add_decl(grouped.clone())
                .expect("grouped fixture is valid")
                .logical_root(&options);
            assert_ne!(stale_root, real_root, "{} root propagation", kind.label());
            total_rows += 1;

            println!(
                "{{\"schema\":\"fln.e2e.declaration-membership\",\"version\":1,\
                 \"run_id\":\"{run_id}\",\"beads\":[\"fln-amv.1\",\"fln-amv.14\"],\
                 \"scenario\":\"declaration-membership-defects\",\"kind\":\"{}\",\
                 \"canonical_digest\":\"{canonical}\",\
                 \"dropped_list_digest\":\"{dropped}\",\"dropped_list_relation\":\"differs\",\
                 \"omitted_count_digest\":\"{omitted_count}\",\
                 \"omitted_count_relation\":\"differs\",\
                 \"sorted_members_digest\":\"{sorted}\",\"sorted_members_relation\":\"differs\",\
                 \"sorted_members_order_collapse\":true,\
                 \"wrong_domain_digest\":\"{wrong_domain}\",\"wrong_domain_relation\":\"differs\",\
                 \"real_root\":\"{real_root}\",\"stale_digest_root\":\"{stale_root}\",\
                 \"root_propagation_relation\":\"differs\",\
                 \"named_defects_discriminated\":[\"dropped_list\",\"omitted_count\",\
                 \"reordered_membership\",\"wrong_domain\",\"failed_root_propagation\"],\
                 \"boundary_distinctions\":{},\"status\":\"pass\",\"final_state\":\"verified\"}}",
                kind.label(),
                distinctions.len()
            );
        }

        // The original regression this bead was filed for, kept explicit: two opaque
        // declarations differing only in mutual-block membership must not alias.
        let opaque_solo = Environment::decl_content_digest(&all_bearing_decl(
            AllBearingKind::Opaque,
            vec![n("d")],
        ));
        let opaque_grouped = Environment::decl_content_digest(&all_bearing_decl(
            AllBearingKind::Opaque,
            vec![n("d"), n("e")],
        ));
        assert_ne!(opaque_solo, opaque_grouped);

        println!(
            "{{\"schema\":\"fln.e2e.declaration-membership\",\"version\":1,\
             \"run_id\":\"{run_id}\",\"beads\":[\"fln-amv.1\",\"fln-amv.14\"],\
             \"scenario\":\"declaration-membership-summary\",\"kind_count\":{},\
             \"membership_case_count\":{},\"matrix_rows\":{},\
             \"large_member_count\":{LARGE_MEMBER_COUNT},\
             \"opaque_solo_digest\":\"{opaque_solo}\",\
             \"opaque_grouped_digest\":\"{opaque_grouped}\",\
             \"opaque_regression_relation\":\"differs\",\
             \"root_propagation\":\"exact\",\"claim_type\":\"bounded_model\",\
             \"status\":\"pass\",\"elapsed_us\":{},\"final_state\":\"verified\"}}",
            AllBearingKind::ALL.len(),
            boundary_cases.len(),
            total_rows,
            started.elapsed().as_micros()
        );
        assert_eq!(
            total_rows,
            AllBearingKind::ALL.len() * (boundary_cases.len() + 1)
        );
    }

    #[test]
    fn mutual_block_membership_changes_the_content_digest() {
        const LARGE_MEMBER_COUNT: usize = 4_096;
        let large_members: Vec<Name> = (0..LARGE_MEMBER_COUNT)
            .map(|index| Name::num(n("member"), usize_to_u64(index)))
            .collect();
        let boundary_cases = vec![
            ("empty", Vec::new()),
            ("singleton", vec![n("d")]),
            ("repeated", vec![n("d"), n("d")]),
            ("ordered", vec![n("d"), n("e")]),
            ("reordered", vec![n("e"), n("d")]),
            ("renamed", vec![n("d"), n("f")]),
            ("declared_large", large_members),
        ];
        let options = KVMap::new();

        for kind in AllBearingKind::ALL {
            let mut digests = Vec::with_capacity(boundary_cases.len());
            for (case, members) in &boundary_cases {
                let info = all_bearing_decl(kind, members.clone());
                let actual = Environment::decl_content_digest(&info);
                let expected = modeled_all_bearing_digest(
                    &info,
                    MembershipModel::Canonical,
                    Domain::DeclContent,
                );
                assert_eq!(
                    actual,
                    expected,
                    "{} {case} membership diverged from the independent canonical model",
                    kind.label()
                );

                let rebuilt = all_bearing_decl(kind, members.clone());
                assert_eq!(
                    actual,
                    Environment::decl_content_digest(&rebuilt),
                    "{} {case} membership was not repeatable",
                    kind.label()
                );

                let environment = Environment::new()
                    .add_decl(info)
                    .expect("fixture declaration is valid");
                let actual_root = environment.logical_root(&options);
                let mut expected_root = PmapMerkleRootBuilder::new();
                expected_root.add_decl(rebuilt.name(), actual);
                expected_root.set_options(&options);
                assert_eq!(
                    actual_root,
                    expected_root.finalize(),
                    "{} {case} digest did not propagate exactly into the logical root",
                    kind.label()
                );
                let repeated_root = Environment::new()
                    .add_decl(rebuilt)
                    .expect("repeated fixture declaration is valid")
                    .logical_root(&options);
                assert_eq!(
                    actual_root,
                    repeated_root,
                    "{} {case} logical root was not repeatable",
                    kind.label()
                );
                digests.push(actual);
            }

            assert_ne!(
                digests[0],
                digests[1],
                "{} must distinguish empty and singleton membership",
                kind.label()
            );
            assert_ne!(
                digests[1],
                digests[2],
                "{} must preserve repeated membership",
                kind.label()
            );
            assert_ne!(
                digests[1],
                digests[3],
                "{} must distinguish solo and grouped membership",
                kind.label()
            );
            assert_ne!(
                digests[2],
                digests[3],
                "{} must distinguish multiplicity and member identity",
                kind.label()
            );
            assert_ne!(
                digests[3],
                digests[4],
                "{} must preserve membership order",
                kind.label()
            );
            assert_ne!(
                digests[3],
                digests[5],
                "{} must preserve member names",
                kind.label()
            );
            assert_ne!(
                digests[5],
                digests[6],
                "{} must cover the declared large-member boundary",
                kind.label()
            );
            eprintln!(
                "{{\"schema\":\"fln.unit.mutual-membership-boundaries\",\"version\":1,\
                 \"bead\":\"fln-amv.1\",\"claim_type\":\"bounded_model\",\
                 \"kind\":\"{}\",\"case_count\":7,\"large_member_count\":4096,\
                 \"empty_digest\":\"{}\",\"solo_digest\":\"{}\",\
                 \"grouped_digest\":\"{}\",\"reordered_digest\":\"{}\",\
                 \"large_digest\":\"{}\",\"root_propagation\":\"exact\",\
                 \"repeatability\":\"pass\",\"status\":\"pass\"}}",
                kind.label(),
                digests[0],
                digests[1],
                digests[3],
                digests[4],
                digests[6]
            );
        }

        let opaque_solo = Environment::decl_content_digest(&all_bearing_decl(
            AllBearingKind::Opaque,
            vec![n("d")],
        ));
        let opaque_grouped = Environment::decl_content_digest(&all_bearing_decl(
            AllBearingKind::Opaque,
            vec![n("d"), n("e")],
        ));
        assert_ne!(
            opaque_solo, opaque_grouped,
            "OpaqueVal.all must distinguish the original solo-versus-grouped regression"
        );
    }

    #[test]
    fn mutual_block_membership_named_mutants_are_discriminated() {
        let witness = vec![n("e"), n("d"), n("e"), n("f")];
        let options = KVMap::new();

        for kind in AllBearingKind::ALL {
            let info = all_bearing_decl(kind, witness.clone());
            let canonical = Environment::decl_content_digest(&info);
            for (mutation, model) in [
                ("drop_membership", MembershipModel::DropList),
                ("omit_member_count", MembershipModel::OmitCount),
                ("reorder_membership", MembershipModel::SortMembers),
            ] {
                let mutated = modeled_all_bearing_digest(&info, model, Domain::DeclContent);
                assert_ne!(
                    canonical,
                    mutated,
                    "{mutation} mutant survived for {}",
                    kind.label()
                );
            }

            let wrong_domain =
                modeled_all_bearing_digest(&info, MembershipModel::Canonical, Domain::LogicalRoot);
            assert_ne!(
                canonical,
                wrong_domain,
                "wrong_digest_domain mutant survived for {}",
                kind.label()
            );

            let actual_root = Environment::new()
                .add_decl(info.clone())
                .expect("fixture declaration is valid")
                .logical_root(&options);
            let dropped_digest =
                modeled_all_bearing_digest(&info, MembershipModel::DropList, Domain::DeclContent);
            let mut dropped_root = PmapMerkleRootBuilder::new();
            dropped_root.add_decl(info.name(), dropped_digest);
            dropped_root.set_options(&options);
            assert_ne!(
                actual_root,
                dropped_root.finalize(),
                "fail_to_propagate_membership mutant survived for {}",
                kind.label()
            );
            eprintln!(
                "{{\"schema\":\"fln.unit.mutual-membership-mutants\",\"version\":1,\
                 \"bead\":\"fln-amv.1\",\"claim_type\":\"bounded_model\",\
                 \"kind\":\"{}\",\"witness_member_count\":4,\
                 \"canonical_digest\":\"{canonical}\",\"logical_root\":\"{actual_root}\",\
                 \"mutations\":[\"drop_membership\",\"omit_member_count\",\
                 \"reorder_membership\",\"wrong_digest_domain\",\
                 \"fail_to_propagate_membership\"],\"killed\":5,\
                 \"status\":\"pass\"}}",
                kind.label()
            );
        }
    }

    #[test]
    fn mutual_block_membership_matches_model_for_generated_cases() {
        const GENERATED_CASES: usize = 96;
        const MAX_GENERATED_MEMBERS: usize = 48;
        let mut assertions = 0usize;

        for case_index in 0..GENERATED_CASES {
            let member_count = (case_index * 17) % (MAX_GENERATED_MEMBERS + 1);
            let mut members: Vec<Name> = (0..member_count)
                .map(|member_index| {
                    let root = if (case_index + member_index) % 2 == 0 {
                        n("left")
                    } else {
                        n("right")
                    };
                    let numbered = Name::num(
                        root,
                        usize_to_u64((case_index * 13 + member_index * 7) % 11),
                    );
                    if (case_index + member_index) % 3 == 0 {
                        Name::str(numbered, "leaf")
                    } else {
                        numbered
                    }
                })
                .collect();

            if members.len() > 1 && case_index % 3 == 0 {
                let repeated = members[0].clone();
                let last = members.len() - 1;
                members[last] = repeated;
            }
            if !members.is_empty() {
                match case_index % 4 {
                    1 => members.reverse(),
                    2 => {
                        let shift = case_index % members.len();
                        members.rotate_left(shift);
                    }
                    3 => {
                        let shift = (case_index * 3) % members.len();
                        members.rotate_right(shift);
                    }
                    _ => {}
                }
            }

            for kind in AllBearingKind::ALL {
                let info = all_bearing_decl(kind, members.clone());
                let actual = Environment::decl_content_digest(&info);
                let expected = modeled_all_bearing_digest(
                    &info,
                    MembershipModel::Canonical,
                    Domain::DeclContent,
                );
                assert_eq!(
                    actual,
                    expected,
                    "generated case {case_index} diverged for {}",
                    kind.label()
                );
                assert_eq!(
                    actual,
                    Environment::decl_content_digest(&all_bearing_decl(kind, members.clone())),
                    "generated case {case_index} was not repeatable for {}",
                    kind.label()
                );
                assertions += 2;
            }
        }

        eprintln!(
            "{{\"schema\":\"fln.unit.mutual-membership-generated\",\"version\":1,\
             \"bead\":\"fln-amv.1\",\"claim_type\":\"bounded_model\",\
             \"generated_cases\":{GENERATED_CASES},\"variant_count\":5,\
             \"max_member_count\":{MAX_GENERATED_MEMBERS},\
             \"assertions\":{assertions},\"name_depth_max\":3,\
             \"features\":[\"duplicates\",\"string_components\",\"numeric_components\",\
             \"reversal\",\"rotation\"],\"status\":\"pass\"}}"
        );
    }

    #[test]
    fn mutual_membership_writer_has_canonical_stream_shape() {
        for member_count in [0usize, 1, 32, 4_096] {
            let members: Vec<Name> = (0..member_count)
                .map(|index| Name::num(n("member"), usize_to_u64(index)))
                .collect();
            let canonical_member_bytes = canonical_name_body_bytes(&members);

            let mut actual = CanonWriter::new();
            write_mutual_membership(&mut actual, &members);
            let actual = actual.into_bytes();

            let mut expected = CanonWriter::new();
            write_membership_model(&mut expected, &members, MembershipModel::Canonical);
            let expected = expected.into_bytes();

            assert_eq!(
                actual, expected,
                "membership writer must be exactly count plus one ordered body per member"
            );
            assert_eq!(
                actual.len(),
                8 + canonical_member_bytes,
                "membership stream work must grow with count-prefix plus canonical member bytes"
            );
            eprintln!(
                "{{\"schema\":\"fln.unit.mutual-membership-work\",\"version\":1,\
                 \"bead\":\"fln-amv.1\",\"claim_type\":\"bounded_model\",\
                 \"evidence\":\"canonical_stream_shape\",\
                 \"member_count\":{member_count},\
                 \"canonical_member_bytes\":{canonical_member_bytes},\
                 \"expected_stream_bytes\":{},\"observed_stream_bytes\":{},\
                 \"status\":\"pass\"}}",
                8 + canonical_member_bytes,
                actual.len()
            );
        }
    }

    #[test]
    fn a_deferred_root_is_the_root_of_the_snapshot_it_was_asked_of() {
        let mut options = KVMap::new();
        options.insert(n("maxHeartbeats"), DataValue::OfNat(400_000));
        let env = Environment::new().add_decl(axiom("a")).expect("adds");
        let deferred = env.deferred_root(&options);
        let shared = deferred.clone();
        let later = env.add_decl(axiom("b")).expect("adds");
        assert_ne!(deferred, later.deferred_root(&options));
        assert_ne!(deferred, env.deferred_root(&KVMap::new()));
        assert_eq!(deferred, env.logical_root(&options));
        assert_eq!(shared, DeferredRoot::from(env.logical_root(&options)));
        assert_eq!(
            format!("{deferred:?}"),
            format!("{:?}", env.logical_root(&options))
        );
    }

    #[test]
    fn a_digest_tree_made_in_parts_is_the_same_tree() {
        type Tree = DeclarationMerkleAccumulator;
        for len in [0_usize, 1, 2, 3, 40, 1_500] {
            let entries: Vec<_> = (0..len)
                .map(|i| {
                    let name = Name::from_components([format!("decl{}", i / 3).as_str()]);
                    (Name::num(name, i as u64 % 3), Digest([i as u8; 32]))
                })
                .collect();
            let whole = (entries.iter()).fold(Tree::new(), |tree, (name, digest)| {
                tree.insert(name.clone(), *digest)
            });
            let part = |part| {
                (entries.iter())
                    .filter(|(name, _)| Tree::part_of(name) == part)
                    .fold(Tree::new(), |tree, (name, digest)| {
                        tree.insert(name.clone(), *digest)
                    })
            };
            let joined =
                Tree::join((0..Tree::PARTS).map(part)).expect("parts without a name of another");
            assert_eq!(joined.len(), len);
            assert_eq!(joined.merkle_root(), whole.merkle_root(), "{len} entries");
            assert_eq!(joined.to_blob(), whole.to_blob(), "{len} entries");
            // More can be put in as before.
            let more = |tree: &Tree| tree.insert(Name::from_components(["more"]), Digest([9; 32]));
            assert_eq!(more(&joined).merkle_root(), more(&whole).merkle_root());
            assert_eq!(more(&joined).to_blob(), more(&whole).to_blob());
            // Two parts with names that belong together are no parts.
            if len != 0 {
                assert!(Tree::join([whole.clone(), whole]).is_none());
            }
        }
    }

    #[test]
    fn logical_root_is_schedule_independent_across_threads() {
        let names: Vec<String> = (0..64).map(|i| format!("decl{i}")).collect();
        let sequential = {
            let mut env = Environment::new();
            for name in &names {
                env = env.add_decl(axiom(name)).expect("adds");
            }
            env.logical_root(&KVMap::new())
        };
        for threads in [2usize, 8] {
            let chunks: Vec<Vec<String>> = names
                .chunks(names.len().div_ceil(threads))
                .map(<[String]>::to_vec)
                .collect();
            let root = std::thread::scope(|scope| {
                let handles: Vec<_> = chunks
                    .iter()
                    .map(|chunk| scope.spawn(move || chunk.clone()))
                    .collect();
                let mut env = Environment::new();
                for handle in handles {
                    for name in handle.join().expect("worker") {
                        env = env.add_decl(axiom(&name)).expect("adds");
                    }
                }
                env.logical_root(&KVMap::new())
            });
            assert_eq!(root, sequential, "{threads}-thread interleaving diverged");
        }
    }

    /// The boundary an attacker actually reaches (bead `fln-amv.13`). The budget
    /// machinery living in `pmap` proves nothing if no admission path calls it, so
    /// this pins the wiring and the FL-INV-07 typing at `Environment`.
    ///
    /// A zero-entry budget is used to drive the refusal: real `Name` keys do not
    /// collide on demand — engineering one would be a hash collision — so the
    /// adversarial *family* is modelled in `pmap::tests` with keys that genuinely
    /// share a hash, while the boundary test drives the same refusal through the
    /// budget's zero case. Both exercise the identical production path.
    #[test]
    fn budgeted_admission_is_inconclusive_not_a_rejection_and_leaves_the_environment_intact() {
        let base = Environment::new()
            .add_decl(axiom("Held"))
            .expect("the baseline declaration admits");
        let before_root = base.logical_root(&KVMap::new());

        // Zero entries: no insertion can fit, so the envelope binds immediately.
        let zero = CollisionBudget {
            max_collision_entries: 0,
            ..CollisionBudget::UNBOUNDED
        };
        let outcome = base.try_add_decl_with_budget(axiom("Fresh"), 1, zero);

        assert!(
            matches!(outcome, Outcome::Inconclusive(_)),
            "expected inconclusive: {outcome:?}"
        );
        assert_eq!(
            DeclAdmission::outcome_label(&outcome),
            "inconclusive-collision-budget"
        );
        // FL-INV-07: never acceptance, never rejection, never cacheable.
        assert_eq!(
            outcome.cache_admission(),
            CacheAdmission::Refused {
                authority: Authority::NonAuthoritative
            }
        );
        assert_eq!(outcome.as_complete(), None);
        // Since the fold, "not a rejection" is not something a stop has to be CHECKED for
        // — a `DeclAdmission` is only reachable through `Outcome::Complete`, so an
        // inconclusive cannot name one. The assertion is kept because it is the bead's
        // whole claim, and it now reads as the tautology it should be.
        assert!(
            !matches!(outcome, Outcome::Complete(DeclAdmission::Rejected(_))),
            "resource exhaustion must never be reported as a rejection"
        );
        let Outcome::Inconclusive(exhausted) = &outcome else {
            unreachable!("asserted inconclusive above")
        };
        // The refusal's finer facts moved from typed fields onto the shared outcome when
        // the PMap stop folded onto the FL-INV-07 taxonomy: the numbers are in
        // `ResourceUsage`, and which collision resource tripped is in `progress`.
        let fln_core::outcome::InconclusiveCause::ResourceExhausted { usage } = &exhausted.cause
        else {
            unreachable!("a collision-budget stop is resource exhaustion")
        };
        assert_eq!(usage.allowed, 0);
        assert!(
            exhausted.progress.as_ref().is_some_and(|p| p
                .text()
                .contains(CollisionResource::Entries.as_str_for_test())),
            "the refused resource must remain identifiable: {:?}",
            exhausted.progress
        );

        // Atomic: the receiver is untouched, down to its logical root.
        assert!(!base.contains(&n("Fresh")));
        assert!(base.contains(&n("Held")));
        assert_eq!(base.logical_root(&KVMap::new()), before_root);

        // Recovery proves the refusal was about the envelope, not the declaration:
        // the very same declaration admits once the budget allows it.
        let admitted = base.try_add_decl_with_budget(axiom("Fresh"), 1, CollisionBudget::UNBOUNDED);
        assert_eq!(DeclAdmission::outcome_label(&admitted), "admitted");
        assert_eq!(admitted.cache_admission(), CacheAdmission::Admissible);
        let grown = admitted
            .as_complete()
            .and_then(DeclAdmission::environment)
            .expect("an admitted outcome carries the environment");
        assert!(grown.contains(&n("Fresh")));
        assert_ne!(grown.logical_root(&KVMap::new()), before_root);

        // A duplicate is a *rejection* — a complete determination that costs one
        // bounded lookup — and stays a rejection under a budget that would otherwise
        // bind. Exhaustion must not be able to mask or masquerade as the kernel's
        // one-name-one-constant law, in either direction.
        for budget in [CollisionBudget::UNBOUNDED, zero] {
            let duplicate = base.try_add_decl_with_budget(axiom("Held"), 1, budget);
            assert_eq!(DeclAdmission::outcome_label(&duplicate), "rejected");
            assert!(!matches!(duplicate, Outcome::Inconclusive(_)));
            // A DELIBERATE MEANING CHANGE, recorded here rather than discovered later. The
            // retired `is_cacheable` answered `false` here; `cache_admission` answers
            // `Admissible`, and that is correct — a duplicate-name rejection is an ANSWER,
            // a deterministic function of this environment, so it is authoritative and a
            // ledger may store it. What it is not is an ADMISSION, and that question is
            // `environment()`'s, one line down. The old single bit merged the two, which is
            // exactly the merge this bead removed one level up.
            assert_eq!(duplicate.cache_admission(), CacheAdmission::Admissible);
            assert_eq!(
                duplicate.as_complete().and_then(DeclAdmission::environment),
                None
            );
            assert!(matches!(
                duplicate,
                Outcome::Complete(DeclAdmission::Rejected(
                    EnvError::DuplicateDeclaration { .. }
                ))
            ));
        }

        // The unbudgeted semantic operation is unchanged: it never refuses for
        // resource reasons, which is why the budgeted path had to be a sibling
        // rather than a replacement.
        assert!(base.add_decl(axiom("Fresh")).is_ok());
    }

    fn constructor_decl() -> ConstantInfo {
        ConstantInfo::Ctor(ConstructorVal {
            base: ConstantVal {
                name: n("d"),
                level_params: vec![n("u")],
                type_: Expr::sort(Level::param(n("u"))),
            },
            induct: n("Parent"),
            cidx: 0,
            num_params: 2,
            num_fields: 3,
            is_unsafe: false,
        })
    }

    /// The resource facts and bound dimension of a preflight stop, or `None` if the
    /// outcome was not a resource stop at all. Returning an `Option` rather than
    /// destructuring at each site keeps one extraction path and lets callers use the
    /// crate's usual `expect`, instead of three hand-written panics that would each
    /// have to agree about what a stop looks like.
    /// Fold a checkpoint outcome to the `Result` these fixtures expect.
    ///
    /// Every fixture passes no cancellation probe, so a non-answer here is a test bug
    /// rather than a scenario — surfaced as one instead of silently becoming an `Err`,
    /// which is exactly the collapse the widened signature exists to prevent.
    fn completed<T: std::fmt::Debug, E: std::fmt::Debug>(
        outcome: Outcome<Result<T, E>>,
    ) -> Result<T, E> {
        assert!(
            matches!(outcome, Outcome::Complete(_)),
            "fixtures pass no probe, so a non-answer is a test bug: {outcome:?}"
        );
        match outcome {
            Outcome::Complete(result) => result,
            _ => unreachable!("asserted just above"),
        }
    }

    fn resource_stop(
        outcome: &Outcome<DeclarationUsage>,
    ) -> Option<(&ResourceUsage, Option<&str>)> {
        let Outcome::Inconclusive(inconclusive) = outcome else {
            return None;
        };
        let InconclusiveCause::ResourceExhausted { usage } = &inconclusive.cause else {
            return None;
        };
        Some((
            usage,
            inconclusive
                .progress
                .as_ref()
                .map(|progress| progress.text()),
        ))
    }

    fn row_usage(info: &ConstantInfo) -> DeclarationUsage {
        preflight_declaration_rows(info, DeclarationBudget::UNBOUNDED)
            .into_complete()
            .expect("an unbounded budget cannot refuse")
    }

    /// Exact row facts for every `ConstantInfo` variant, including the three that
    /// carry no mutual block. Zero is a reported fact here, not an absent one: a
    /// dimension that silently had no value would be a dimension a caller cannot
    /// budget.
    #[test]
    fn declaration_row_usage_is_exact_for_every_variant() {
        let members = vec![n("d"), n("peer"), n("third")];
        for kind in AllBearingKind::ALL {
            let info = all_bearing_decl(kind, members.clone());
            let usage = row_usage(&info);
            assert_eq!(usage.level_params, 1, "{}", kind.label());
            assert_eq!(usage.mutual_rows, 3, "{}", kind.label());
            assert_eq!(
                usage.constructor_rows,
                u64::from(matches!(kind, AllBearingKind::Inductive)) * 2,
                "only an inductive carries constructor rows ({})",
                kind.label()
            );
            assert_eq!(
                usage.recursor_rules,
                u64::from(matches!(kind, AllBearingKind::Recursor)) * 2,
                "only a recursor carries rule rows ({})",
                kind.label()
            );
        }

        // The three variants with no mutual block report zero rather than being
        // exempt from accounting.
        let axiom_usage = row_usage(&axiom("A"));
        assert_eq!(axiom_usage.mutual_rows, 0);
        assert_eq!(axiom_usage.level_params, 0);
        let quot_usage = row_usage(&tagged_declaration(
            DeclarationTagCase::Quotient(QuotKind::Lift),
            false,
        ));
        assert_eq!(quot_usage.mutual_rows, 0);
        assert_eq!(quot_usage.level_params, 2);
        let ctor_usage = row_usage(&constructor_decl());
        assert_eq!(ctor_usage.mutual_rows, 0);
        assert_eq!(ctor_usage.constructor_rows, 0);
        assert_eq!(ctor_usage.recursor_rules, 0);
    }

    /// The counted rows are the rows the encoder writes.
    ///
    /// Both directions, because a count that merely *looks* right is how a usage fact
    /// drifts from the work it claims to describe: the counted membership must equal
    /// the list the encoder is handed, and adding one row must move the content
    /// digest — proving the rows counted are content-bearing rather than incidental.
    #[test]
    fn declaration_row_usage_counts_exactly_what_the_encoder_writes() {
        for kind in AllBearingKind::ALL {
            for rows in 0..4usize {
                let members: Vec<Name> = (0..rows).map(|i| n(&format!("m{i}"))).collect();
                let info = all_bearing_decl(kind, members.clone());
                assert_eq!(
                    row_usage(&info).mutual_rows,
                    usize_to_u64(declaration_mutual_members(&info).len()),
                    "counted membership diverged from the encoder's list ({})",
                    kind.label()
                );
                assert_eq!(row_usage(&info).mutual_rows, usize_to_u64(rows));

                let mut grown = members;
                grown.push(n("extra"));
                assert_ne!(
                    Environment::decl_content_digest(&info),
                    Environment::decl_content_digest(&all_bearing_decl(kind, grown)),
                    "a counted row did not reach the content digest ({})",
                    kind.label()
                );
            }
        }
    }

    /// The canonical-byte fact is the length of the bytes the DIGEST is over.
    ///
    /// One encoder, so the fact and the identity cannot describe different streams. This
    /// asserts that directly against every all-bearing variant rather than trusting the
    /// refactor — a byte count taken from a second implementation would be a fact about
    /// the wrong bytes, which is the failure mode the shared encoder exists to remove.
    /// A heavily shared value: as a tree it is 2^20 leaves, as in the Std BVDecide
    /// circuit lemmas whose tree digests made 8-64 GiB allocations. As a DAG it is 21
    /// nodes, and both the digest and the byte fact are taken over those (bead
    /// fln-merkle-decl-digest-80ni).
    #[test]
    fn a_shared_value_is_digested_and_measured_per_distinct_node() {
        let mut value = Expr::const_(n("leaf"), vec![]);
        for _ in 0..20 {
            value = Expr::app(value.clone(), value);
        }
        let info = ConstantInfo::Defn(DefinitionVal {
            base: ConstantVal {
                name: n("shared"),
                level_params: vec![],
                type_: Expr::sort(Level::zero()),
            },
            value,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: vec![n("shared")],
        });
        let bytes = Environment::decl_content_bytes(&info);
        let measured = usize_to_u64(Environment::decl_content_len(&info));
        assert_eq!(measured, modeled_canonical_bytes(&info));
        // 21 value nodes and one type node, each record well under a hundred bytes:
        // the tree's 2^20 leaves are nowhere in it.
        assert!(
            measured < 4096,
            "a 22-node preimage measured {measured} bytes"
        );
        assert_eq!(
            Environment::decl_content_digest(&info),
            hash(Domain::DeclContent, &bytes)
        );
    }

    /// The planned admission takes the digest and the byte fact from one Merkle walk;
    /// they must be exactly what the two separate walks give.
    #[test]
    fn one_walk_gives_the_digest_and_the_byte_fact_the_separate_walks_give() {
        for kind in AllBearingKind::ALL {
            let info = all_bearing_decl(kind, vec![n("a"), n("b")]);
            assert_eq!(
                Environment::decl_content_digest_and_len(&info),
                (
                    Environment::decl_content_digest(&info),
                    Environment::decl_content_len(&info)
                ),
                "{}",
                kind.label()
            );
        }
        let plan = Environment::new()
            .plan_add_decl(
                all_bearing_decl(AllBearingKind::Definition, vec![n("a")]),
                DeclarationBudget::UNBOUNDED,
                CollisionBudget::default(),
                None,
            )
            .into_complete()
            .expect("an unbounded plan completes");
        let DeclarationPlan::Prepared(prepared) = plan else {
            unreachable!("a fresh name is always prepared; only an existing name is a duplicate");
        };
        assert_eq!(
            prepared.provisional_digest,
            Environment::decl_content_digest(&prepared.info)
        );
        assert_eq!(
            prepared.usage.canonical_bytes,
            usize_to_u64(Environment::decl_content_len(&prepared.info))
        );
    }

    #[test]
    fn the_canonical_byte_fact_measures_the_stream_the_digest_is_taken_over() {
        for kind in AllBearingKind::ALL {
            let info = all_bearing_decl(kind, vec![n("a"), n("b")]);
            let bytes = Environment::decl_content_bytes(&info);
            assert_eq!(
                row_usage(&info).canonical_bytes,
                modeled_canonical_bytes(&info),
                "the reported byte count must be the stream plus each distinct node record ({})",
                kind.label()
            );
            // And those bytes are the digest's preimage, not a parallel encoding.
            assert_eq!(
                hash(Domain::DeclContent, &bytes),
                Environment::decl_content_digest(&info),
                "the measured bytes must be the digest's preimage ({})",
                kind.label()
            );
        }

        // A larger declaration reports more bytes: the fact tracks the input rather than
        // being a constant that happens to match.
        let small = all_bearing_decl(AllBearingKind::Definition, vec![n("a")]);
        let large = all_bearing_decl(
            AllBearingKind::Definition,
            (0..16).map(|i| n(&format!("m{i}"))).collect(),
        );
        assert!(
            row_usage(&large).canonical_bytes > row_usage(&small).canonical_bytes,
            "more membership rows must encode to more bytes"
        );

        // The unit a byte refusal reports, pinned so the decision is visible in a test and
        // not only in a doc comment.
        assert_eq!(
            DeclarationDimension::CanonicalBytes.unit(),
            StructuralUnit::InputBytes
        );
        for dimension in [
            DeclarationDimension::LevelParams,
            DeclarationDimension::MutualRows,
            DeclarationDimension::ConstructorRows,
            DeclarationDimension::RecursorRules,
        ] {
            assert_eq!(
                dimension.unit(),
                StructuralUnit::ProducedNodes,
                "the row families stay on ProducedNodes ({})",
                dimension.as_str()
            );
        }

        eprintln!(
            "{{\"schema\":\"fln.unit.declaration-canonical-bytes\",\"version\":1,\
             \"bead\":\"franken_lean-j8h\",\"claim_type\":\"bounded_model\",\
             \"scenario\":\"canonical-bytes-exact-not-modelled\",\
             \"measurement\":\"length_of_the_digest_preimage\",\
             \"modelled\":false,\"shared_encoder\":true,\
             \"unit\":\"input_bytes\",\"new_structural_unit_added\":false,\
             \"decision\":\"no_fourth_d8_unit\",\
             \"decision_reason\":\"a caller reacts to a byte bound the same way it reacts \
             to a row bound, so the taxonomy's bar for a new unit is not met\",\
             \"finer_fact_home\":\"declaration_dimension_on_the_report\",\
             \"order_position\":\"last\",\"status\":\"pass\"}}"
        );
    }

    /// Exact admits, one-over refuses, per dimension.
    #[test]
    fn declaration_row_preflight_admits_at_exact_and_refuses_one_over() {
        let members = vec![n("d"), n("peer"), n("third")];
        // The canonical-bytes case takes its exact value from the encoder itself rather
        // than a literal, because a hardcoded byte count would pin the encoding here as
        // well as in the goldens and the two would drift apart independently.
        let bytes_fixture = all_bearing_decl(AllBearingKind::Theorem, members.clone());
        let exact_bytes = row_usage(&bytes_fixture).canonical_bytes;
        assert!(exact_bytes > 0, "the fixture must encode to something");
        let cases: [(DeclarationDimension, ConstantInfo, u64); 4] = [
            (
                DeclarationDimension::CanonicalBytes,
                bytes_fixture,
                exact_bytes,
            ),
            (
                DeclarationDimension::MutualRows,
                all_bearing_decl(AllBearingKind::Definition, members.clone()),
                3,
            ),
            (
                DeclarationDimension::ConstructorRows,
                all_bearing_decl(AllBearingKind::Inductive, members.clone()),
                2,
            ),
            (
                DeclarationDimension::RecursorRules,
                all_bearing_decl(AllBearingKind::Recursor, members.clone()),
                2,
            ),
        ];
        for (dimension, info, exact) in cases {
            let at_exact = match dimension {
                DeclarationDimension::MutualRows => DeclarationBudget {
                    max_mutual_rows: exact,
                    ..DeclarationBudget::UNBOUNDED
                },
                DeclarationDimension::ConstructorRows => DeclarationBudget {
                    max_constructor_rows: exact,
                    ..DeclarationBudget::UNBOUNDED
                },
                DeclarationDimension::RecursorRules => DeclarationBudget {
                    max_recursor_rules: exact,
                    ..DeclarationBudget::UNBOUNDED
                },
                DeclarationDimension::CanonicalBytes => DeclarationBudget {
                    max_canonical_bytes: exact,
                    ..DeclarationBudget::UNBOUNDED
                },
                DeclarationDimension::LevelParams => unreachable!(),
            };
            assert!(
                matches!(
                    preflight_declaration_rows(&info, at_exact),
                    Outcome::Complete(_)
                ),
                "an exact budget must admit ({})",
                dimension.as_str()
            );

            let one_under = match dimension {
                DeclarationDimension::MutualRows => DeclarationBudget {
                    max_mutual_rows: exact - 1,
                    ..DeclarationBudget::UNBOUNDED
                },
                DeclarationDimension::ConstructorRows => DeclarationBudget {
                    max_constructor_rows: exact - 1,
                    ..DeclarationBudget::UNBOUNDED
                },
                DeclarationDimension::RecursorRules => DeclarationBudget {
                    max_recursor_rules: exact - 1,
                    ..DeclarationBudget::UNBOUNDED
                },
                DeclarationDimension::CanonicalBytes => DeclarationBudget {
                    max_canonical_bytes: exact - 1,
                    ..DeclarationBudget::UNBOUNDED
                },
                DeclarationDimension::LevelParams => unreachable!(),
            };
            let refused = preflight_declaration_rows(&info, one_under);
            assert!(
                resource_stop(&refused).is_some(),
                "one over budget must refuse with a resource stop ({})",
                dimension.as_str()
            );
            let (usage, progress) = resource_stop(&refused).expect("asserted just above");
            assert_eq!(usage.allowed, exact - 1);
            assert!(
                usage.observed > usage.allowed,
                "a stop that did not report spending past its allowance is not a stop"
            );
            assert!(usage.is_genuine_exhaustion());
            // The reported unit is the DIMENSION's unit, so a byte refusal says
            // InputBytes and a row refusal says ProducedNodes. Asserting the dimension's
            // own answer rather than a constant is what makes this catch a hardcoded unit.
            assert_eq!(
                usage.reason,
                ResourceReason::StructuralBudget {
                    unit: dimension.unit()
                }
            );
            assert_eq!(
                progress,
                Some(dimension.as_str()),
                "a stop must name the dimension it bound"
            );
        }
    }

    /// A refusal is inconclusive, never a rejection, and is not cacheable.
    #[test]
    fn declaration_row_preflight_refusal_is_inconclusive_and_uncacheable() {
        let info = all_bearing_decl(AllBearingKind::Definition, vec![n("a"), n("b")]);
        let refused = preflight_declaration_rows(
            &info,
            DeclarationBudget {
                max_mutual_rows: 0,
                ..DeclarationBudget::UNBOUNDED
            },
        );
        assert_eq!(refused.authority(), Authority::NonAuthoritative);
        assert_eq!(
            refused.cache_admission(),
            CacheAdmission::Refused {
                authority: Authority::NonAuthoritative
            }
        );
        // The domain result is unreachable without handling the non-answer: there is
        // no partial-usage field to read while skipping the authority check.
        assert!(refused.into_complete().is_err());

        // And the declaration itself was not judged: the same declaration under an
        // adequate budget is admitted with the same facts, so the refusal said
        // nothing about admissibility.
        let retried = preflight_declaration_rows(&info, DeclarationBudget::UNBOUNDED);
        assert_eq!(
            retried.into_complete().expect("adequate budget admits"),
            row_usage(&info)
        );
    }

    /// Simultaneous breaches report the frozen primary dimension.
    #[test]
    fn declaration_row_preflight_primary_dimension_is_frozen_under_simultaneous_breach() {
        // A recursor breaching membership AND rules at once: `ORDER` puts membership
        // first, so that is the reported reason while the rule overage is equally real.
        let info = all_bearing_decl(AllBearingKind::Recursor, vec![n("a"), n("b"), n("c")]);
        let refused = preflight_declaration_rows(
            &info,
            DeclarationBudget {
                max_mutual_rows: 1,
                max_recursor_rules: 1,
                ..DeclarationBudget::UNBOUNDED
            },
        );
        assert!(
            resource_stop(&refused).is_some(),
            "a double breach must refuse"
        );
        let (_, progress) = resource_stop(&refused).expect("asserted just above");
        assert_eq!(
            progress,
            Some(DeclarationDimension::MutualRows.as_str()),
            "the frozen order must select the primary reason"
        );
        assert_eq!(
            DeclarationDimension::ORDER,
            [
                DeclarationDimension::LevelParams,
                DeclarationDimension::MutualRows,
                DeclarationDimension::ConstructorRows,
                DeclarationDimension::RecursorRules,
                DeclarationDimension::CanonicalBytes,
            ],
            "the reported-reason order is frozen; changing it changes which reason \
             callers see for the same declaration"
        );

        // Schedule independence: the scan is a fixed sequence over an immutable
        // value, so repeating it cannot select a different primary dimension.
        for _ in 0..8 {
            let again = preflight_declaration_rows(
                &info,
                DeclarationBudget {
                    max_mutual_rows: 1,
                    max_recursor_rules: 1,
                    ..DeclarationBudget::UNBOUNDED
                },
            );
            assert_eq!(again, refused);
        }
    }

    /// A probe that trips at a chosen sample rather than always the first, so a test
    /// can pin the exact checkpoint instead of only proving that cancellation happens.
    struct TripAt {
        trip_on: std::cell::Cell<u32>,
    }

    impl TripAt {
        fn new(sample: u32) -> TripAt {
            TripAt {
                trip_on: std::cell::Cell::new(sample),
            }
        }
    }

    impl CancellationProbe for TripAt {
        fn is_cancelled(&self) -> bool {
            let remaining = self.trip_on.get();
            if remaining == 0 {
                return true;
            }
            self.trip_on.set(remaining - 1);
            false
        }
    }

    /// Expression facts are exact, and the expression set is the frozen one.
    #[test]
    fn declaration_expression_usage_is_exact_and_covers_every_carried_expression() {
        // Signature type only.
        let axiom_usage = preflight_declaration(&axiom("A"), DeclarationBudget::UNBOUNDED, None)
            .into_complete()
            .expect("unbounded admits");
        assert_eq!(axiom_usage.expressions, 1);
        assert!(axiom_usage.expr_nodes >= 1);

        // Signature plus a body.
        let defn = all_bearing_decl(AllBearingKind::Definition, vec![n("a")]);
        let defn_usage = preflight_declaration(&defn, DeclarationBudget::UNBOUNDED, None)
            .into_complete()
            .expect("unbounded admits");
        assert_eq!(defn_usage.expressions, 2);

        // Signature plus one right-hand side per recursor rule: the fixture has two.
        let rec = all_bearing_decl(AllBearingKind::Recursor, vec![n("a")]);
        let rec_usage = preflight_declaration(&rec, DeclarationBudget::UNBOUNDED, None)
            .into_complete()
            .expect("unbounded admits");
        assert_eq!(rec_usage.expressions, 3);
        assert_eq!(
            rec_usage.expressions,
            usize_to_u64(declaration_expressions(&rec).len()),
            "the measured expression count must equal the frozen expression set"
        );

        // Repeatable: the same declaration measured twice reports identical facts, so
        // the facts are a property of the value rather than of the run.
        assert_eq!(
            rec_usage,
            preflight_declaration(&rec, DeclarationBudget::UNBOUNDED, None)
                .into_complete()
                .expect("unbounded admits")
        );
    }

    /// A recursor whose signature and every rule right-hand side is genuinely
    /// multi-node. The shared `all_bearing_decl` fixture uses single-node bodies, which
    /// cannot distinguish a shared budget from a per-expression one — with one node per
    /// expression the two agree.
    fn multi_node_recursor() -> ConstantInfo {
        let multi = |head: &str| {
            Expr::app(
                Expr::const_(n(head), vec![Level::param(n("u"))]),
                Expr::sort(Level::param(n("u"))),
            )
        };
        ConstantInfo::Rec(RecursorVal {
            base: ConstantVal {
                name: n("d"),
                level_params: vec![n("u")],
                type_: multi("carrier"),
            },
            all: vec![n("d")],
            num_params: 2,
            num_indices: 1,
            num_motives: 1,
            num_minors: 2,
            rules: vec![
                RecursorRule {
                    ctor: n("mk"),
                    nfields: 3,
                    rhs: multi("body"),
                },
                RecursorRule {
                    ctor: n("mkAlt"),
                    nfields: 4,
                    rhs: multi("bodyAlt"),
                },
            ],
            k: true,
            is_unsafe: true,
        })
    }

    /// The node budget is shared across the declaration, not granted per expression.
    #[test]
    fn declaration_expression_budget_is_shared_across_expressions() {
        let rec = multi_node_recursor();
        let total = preflight_declaration(&rec, DeclarationBudget::UNBOUNDED, None)
            .into_complete()
            .expect("unbounded admits");
        assert!(
            total.expressions > 1 && total.expr_nodes > total.expressions,
            "the fixture must carry several multi-node expressions for this to mean anything"
        );

        // Exactly enough for the whole declaration admits.
        assert!(
            matches!(
                preflight_declaration(
                    &rec,
                    DeclarationBudget {
                        max_expr_nodes: total.expr_nodes,
                        ..DeclarationBudget::UNBOUNDED
                    },
                    None,
                ),
                Outcome::Complete(_)
            ),
            "a budget equal to the exact total must admit"
        );

        // One short refuses, and it refuses as a non-answer rather than a rejection.
        let refused = preflight_declaration(
            &rec,
            DeclarationBudget {
                max_expr_nodes: total.expr_nodes - 1,
                ..DeclarationBudget::UNBOUNDED
            },
            None,
        );
        assert_eq!(refused.authority(), Authority::NonAuthoritative);
        assert_eq!(
            refused.cache_admission(),
            CacheAdmission::Refused {
                authority: Authority::NonAuthoritative
            }
        );
        let (usage, _) = resource_stop(&refused).expect("one short must be a resource stop");
        assert!(usage.is_genuine_exhaustion());

        // The shared-budget claim, stated as the thing a per-expression limit would
        // get wrong: the largest single expression fits well inside the total, so a
        // per-expression cap of that size would have admitted a declaration whose
        // aggregate exceeds it.
        let largest = declaration_expressions(&rec)
            .into_iter()
            .map(|expr| {
                crate::terms::expanded_weight(expr, &WeightBudget::new(u64::MAX, u64::MAX))
                    .into_complete()
                    .expect("unbounded admits")
                    .distinct_nodes
            })
            .max()
            .expect("the fixture carries expressions");
        assert!(
            largest < total.expr_nodes,
            "a per-expression budget would not have bound this declaration"
        );
    }

    /// Cancellation is a distinct non-answer at a frozen, numbered checkpoint.
    #[test]
    fn declaration_preflight_cancellation_is_typed_at_a_frozen_checkpoint() {
        let rec = all_bearing_decl(AllBearingKind::Recursor, vec![n("a")]);
        for sample in 0..3u32 {
            let probe = TripAt::new(sample);
            let cancelled = preflight_declaration(&rec, DeclarationBudget::UNBOUNDED, Some(&probe));
            let Outcome::Inconclusive(inconclusive) = &cancelled else {
                unreachable!("a tripped probe must stop preflight")
            };
            let InconclusiveCause::Cancelled { at } = &inconclusive.cause else {
                unreachable!("cancellation must not be reported as exhaustion")
            };
            assert_eq!(
                at.text(),
                DeclarationCheckpoint::BeforeExpression(sample as usize).to_string(),
                "the probe must stop at the checkpoint it was set for"
            );
            // Cancellation is not exhaustion, and the taxonomy enforces that rather
            // than leaving it to convention.
            assert!(resource_stop(&cancelled).is_none());
            assert_eq!(cancelled.authority(), Authority::NonAuthoritative);
        }

        // An untripped probe must not change the answer.
        let probe = TripAt::new(u32::MAX);
        assert_eq!(
            preflight_declaration(&rec, DeclarationBudget::UNBOUNDED, Some(&probe))
                .into_complete()
                .expect("an untripped probe admits"),
            preflight_declaration(&rec, DeclarationBudget::UNBOUNDED, None)
                .into_complete()
                .expect("no probe admits")
        );
    }

    /// A refused preflight leaves the environment value-, root- and sharing-identical,
    /// and an adequate-budget retry produces the same digest and root.
    #[test]
    fn refused_declaration_preflight_publishes_nothing_and_retries_identically() {
        let options = KVMap::new();
        let base = Environment::new()
            .add_decl(axiom("Existing"))
            .expect("base builds");
        let base_root = base.logical_root(&options);
        let info = all_bearing_decl(AllBearingKind::Recursor, vec![n("a"), n("b")]);

        let refused = preflight_declaration(
            &info,
            DeclarationBudget {
                max_expr_nodes: 1,
                ..DeclarationBudget::UNBOUNDED
            },
            None,
        );
        assert!(refused.into_complete().is_err(), "the budget must bind");

        // Untouched: same value, same logical root, and still sharing with the
        // snapshot taken before the refusal.
        let after = base.clone();
        assert_eq!(base_root, base.logical_root(&options));
        assert_eq!(base_root, after.logical_root(&options));
        assert!(base.find(&n("Existing")).is_some());
        assert!(
            base.find(info.name()).is_none(),
            "a refused declaration must not be reachable"
        );

        // The retry is identical, which is the claim that makes a refusal safe to
        // recover from rather than merely safe to observe.
        let admitted = preflight_declaration(&info, DeclarationBudget::UNBOUNDED, None)
            .into_complete()
            .expect("adequate budget admits");
        assert_eq!(admitted.expressions, 3);
        let published = base.add_decl(info.clone()).expect("admission succeeds");
        let published_again = base
            .add_decl(info.clone())
            .expect("admission succeeds again");
        assert_eq!(
            Environment::decl_content_digest(&info),
            Environment::decl_content_digest(&info)
        );
        assert_eq!(
            published.logical_root(&options),
            published_again.logical_root(&options),
            "an adequate-budget retry must reproduce the same logical root"
        );
        assert_ne!(base_root, published.logical_root(&options));
    }

    fn prepared(
        env: &Environment,
        info: ConstantInfo,
        budget: DeclarationBudget,
    ) -> PreparedDeclarationAdmission {
        match env
            .plan_add_decl(info, budget, CollisionBudget::UNBOUNDED, None)
            .into_complete()
            .expect("planning admits")
        {
            DeclarationPlan::Prepared(plan) => plan,
            DeclarationPlan::DuplicateName { name } => {
                unreachable!("fixture name {name:?} must be fresh")
            }
        }
    }

    /// One preflighted transaction: plan then commit, publishing exactly once.
    #[test]
    fn declaration_admission_is_one_preflighted_transaction() {
        let options = KVMap::new();
        let base = Environment::new()
            .add_decl(axiom("Existing"))
            .expect("base builds");
        let info = multi_node_recursor();

        let plan = prepared(&base, info.clone(), DeclarationBudget::UNBOUNDED);
        // A plan is material, not authority, and it is never cacheable.
        assert!(!plan.is_cacheable());
        assert_eq!(plan.declaration(), &info);
        assert!(plan.is_valid_for(&base));
        assert_eq!(plan.usage().expressions, 3);

        let committed = plan
            .commit(&base, None)
            .into_complete()
            .expect("commit publishes");
        let DeclarationCommitted::Published(publication) = committed else {
            unreachable!("a fresh name must publish")
        };
        // The digest becomes reachable only through publication, and it is the same
        // value the unbudgeted encoder produces — the transaction does not redefine
        // identity, it only bounds the work of establishing it.
        assert_eq!(publication.digest, Environment::decl_content_digest(&info));
        assert_eq!(publication.environment.len(), base.len() + 1);
        assert!(publication.environment.find(info.name()).is_some());
        assert_ne!(
            base.logical_root(&options),
            publication.environment.logical_root(&options)
        );
    }

    /// A forced failure leaves the base observably identical — proved by comparing
    /// roots, contents and sharing before and after, not by reading the code path.
    #[test]
    fn a_failed_declaration_admission_leaves_the_base_untouched() {
        let options = KVMap::new();
        let base = Environment::new()
            .add_decl(axiom("Existing"))
            .expect("base builds")
            .add_decl(axiom("Second"))
            .expect("base builds");
        let info = multi_node_recursor();

        let root_before = base.logical_root(&options);
        let operational_before = Environment::operational_root(&options);
        let len_before = base.len();
        // A snapshot taken before the failure: if a failure disturbed structural
        // sharing, this and `base` would stop agreeing.
        let snapshot = base.clone();

        // Three independent forced failures, each a different arm.
        let starved = base
            .plan_add_decl(
                info.clone(),
                DeclarationBudget {
                    max_expr_nodes: 1,
                    ..DeclarationBudget::UNBOUNDED
                },
                CollisionBudget::UNBOUNDED,
                None,
            )
            .into_complete();
        assert!(starved.is_err(), "the node budget must bind");

        let probe = TripAt::new(0);
        let cancelled = base
            .plan_add_decl(
                info.clone(),
                DeclarationBudget::UNBOUNDED,
                CollisionBudget::UNBOUNDED,
                Some(&probe),
            )
            .into_complete();
        assert!(cancelled.is_err(), "a tripped probe must stop planning");

        // A plan committed against a moved base: superseded, and inconclusive rather
        // than a rejection, because the base moving says nothing about admissibility.
        let plan = prepared(&base, info.clone(), DeclarationBudget::UNBOUNDED);
        let moved = base.add_decl(axiom("Interloper")).expect("base moves");
        assert!(!plan.is_valid_for(&moved));
        let superseded = plan.commit(&moved, None);
        let Outcome::Inconclusive(inconclusive) = &superseded else {
            unreachable!("a superseded plan must not publish")
        };
        assert!(
            matches!(
                inconclusive.cause,
                InconclusiveCause::AuthorityIncomplete { .. }
            ),
            "a base that changed underfoot is an authority failure, not exhaustion"
        );
        assert_eq!(superseded.authority(), Authority::NonAuthoritative);
        assert_eq!(
            superseded.cache_admission(),
            CacheAdmission::Refused {
                authority: Authority::NonAuthoritative
            }
        );

        // The base is untouched after all three: same value, same roots, same length,
        // same contents, and still sharing with the pre-failure snapshot.
        assert_eq!(root_before, base.logical_root(&options));
        assert_eq!(root_before, snapshot.logical_root(&options));
        assert_eq!(operational_before, Environment::operational_root(&options));
        assert_eq!(len_before, base.len());
        assert_eq!(base, snapshot);
        assert!(base.find(&n("Existing")).is_some());
        assert!(base.find(&n("Second")).is_some());
        assert!(
            base.find(info.name()).is_none(),
            "a refused declaration must be unreachable in the base"
        );
        assert!(
            base.find(&n("Interloper")).is_none(),
            "publishing onto a fork must not touch the fork's base"
        );
    }

    /// An adequate-budget retry yields the same digest and root as the unlimited model.
    #[test]
    fn an_adequate_budget_retry_matches_the_unlimited_model() {
        let options = KVMap::new();
        let base = Environment::new()
            .add_decl(axiom("Existing"))
            .expect("base builds");
        let info = multi_node_recursor();

        // The unlimited mathematical model: the unbudgeted path, which is what the
        // bounded transaction must agree with exactly.
        let unlimited = base.add_decl(info.clone()).expect("unbudgeted admits");
        let unlimited_root = unlimited.logical_root(&options);
        let unlimited_digest = Environment::decl_content_digest(&info);

        // Refuse first, so the retry is a genuine retry after a failure.
        assert!(
            base.plan_add_decl(
                info.clone(),
                DeclarationBudget {
                    max_expr_nodes: 1,
                    ..DeclarationBudget::UNBOUNDED
                },
                CollisionBudget::UNBOUNDED,
                None,
            )
            .into_complete()
            .is_err()
        );

        let publication = match prepared(&base, info.clone(), DeclarationBudget::UNBOUNDED)
            .commit(&base, None)
            .into_complete()
            .expect("the retry publishes")
        {
            DeclarationCommitted::Published(publication) => publication,
            DeclarationCommitted::DuplicateName { name } => {
                unreachable!("{name:?} was refused, not admitted")
            }
        };
        assert_eq!(publication.digest, unlimited_digest);
        assert_eq!(
            publication.environment.logical_root(&options),
            unlimited_root,
            "the bounded transaction must land on the unlimited model's root"
        );
        assert_eq!(publication.environment, unlimited);

        // And repeating the whole transaction reproduces it, so the agreement is a
        // property of the operation rather than of one run.
        let again = match prepared(&base, info.clone(), DeclarationBudget::UNBOUNDED)
            .commit(&base, None)
            .into_complete()
            .expect("publishes again")
        {
            DeclarationCommitted::Published(publication) => publication,
            DeclarationCommitted::DuplicateName { .. } => unreachable!("still fresh"),
        };
        assert_eq!(again.digest, publication.digest);
        assert_eq!(
            again.environment.logical_root(&options),
            publication.environment.logical_root(&options)
        );
    }

    /// A duplicate is a completed verdict at both stages, never a non-answer.
    #[test]
    fn a_duplicate_name_is_a_completed_verdict_not_a_non_answer() {
        let info = multi_node_recursor();
        let occupied = Environment::new()
            .add_decl(info.clone())
            .expect("first admission");

        // At planning time: complete, with the verdict inside.
        let planned = occupied
            .plan_add_decl(
                info.clone(),
                DeclarationBudget::UNBOUNDED,
                CollisionBudget::UNBOUNDED,
                None,
            )
            .into_complete()
            .expect("a duplicate is a completed determination, not a stop");
        assert!(matches!(planned, DeclarationPlan::DuplicateName { .. }));

        // And at commit time, for a name taken after the plan was made: the plan is
        // still valid for its base, so this is a verdict rather than a supersession.
        let base = Environment::new();
        let plan = prepared(&base, info.clone(), DeclarationBudget::UNBOUNDED);
        let committed = plan
            .commit(&occupied, None)
            .into_complete()
            .expect("a duplicate at commit is still a completed determination");
        assert!(matches!(
            committed,
            DeclarationCommitted::DuplicateName { .. }
        ));
    }

    /// Named single-defect models for the declaration admission transaction.
    ///
    /// Each is an independent model of a *wrong* implementation, and each is killed by
    /// an assertion on the specific typed signal that defect would corrupt. That
    /// requirement is the point: a mutant that dies from a generic "the two differ"
    /// assertion proves the suite is noisy, not that the check it targets exists.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum AdmissionMutant {
        /// Omits one budget dimension, so a declaration over only that dimension is
        /// admitted. Killed on **authority**.
        MissingCheck,
        /// Measures the expensive expression dimensions before the cheap row families,
        /// so a doubly-over declaration reports the wrong primary reason. Killed on the
        /// **reported dimension**, which is what makes the order observable at all.
        LateCheck,
        /// Publishes into the base and only then discovers the refusal. Killed on the
        /// **base logical root** across the refusal path.
        PartialInsert,
        /// Reports an `observed` that does not exceed `allowed`. Killed by
        /// **`is_genuine_exhaustion`**, the typed predicate that exists for this.
        WrongActual,
        /// Reports a stored-node limit as a different structural resource. Killed on the
        /// **structural-unit discriminant**, which determines a caller's retry policy.
        WrongResource,
        /// Replaces checked declaration-total accumulation with wrapping or saturating
        /// arithmetic. Killed on the **internal-fault invariant** before partial usage mutates.
        Overflow,
        /// Reports cancellation as resource exhaustion. Killed on the **inconclusive
        /// cause discriminant**.
        CancellationAsRejection,
        /// Publishes a digest that is not the canonical encoder's. Killed on **digest
        /// equality** against the independent unbudgeted path.
        DigestDrift,
    }

    impl AdmissionMutant {
        const ALL: [AdmissionMutant; 8] = [
            AdmissionMutant::MissingCheck,
            AdmissionMutant::LateCheck,
            AdmissionMutant::PartialInsert,
            AdmissionMutant::WrongActual,
            AdmissionMutant::WrongResource,
            AdmissionMutant::Overflow,
            AdmissionMutant::CancellationAsRejection,
            AdmissionMutant::DigestDrift,
        ];

        const fn label(self) -> &'static str {
            match self {
                AdmissionMutant::MissingCheck => "missing_check",
                AdmissionMutant::LateCheck => "late_check",
                AdmissionMutant::PartialInsert => "partial_insert",
                AdmissionMutant::WrongActual => "wrong_actual",
                AdmissionMutant::WrongResource => "wrong_resource",
                AdmissionMutant::Overflow => "overflow",
                AdmissionMutant::CancellationAsRejection => "cancellation_as_rejection",
                AdmissionMutant::DigestDrift => "digest_drift",
            }
        }

        /// The typed signal that kills this mutant, recorded so the evidence states
        /// *how* each died rather than only that it did.
        const fn kill_signal(self) -> &'static str {
            match self {
                AdmissionMutant::MissingCheck => "outcome_authority",
                AdmissionMutant::LateCheck => "reported_primary_dimension",
                AdmissionMutant::PartialInsert => "base_logical_root",
                AdmissionMutant::WrongActual => "is_genuine_exhaustion",
                AdmissionMutant::WrongResource => "structural_unit_discriminant",
                AdmissionMutant::Overflow => "checked_usage_total_internal_fault",
                AdmissionMutant::CancellationAsRejection => "inconclusive_cause_discriminant",
                AdmissionMutant::DigestDrift => "published_digest_vs_unbudgeted_encoder",
            }
        }
    }

    /// The mutant kinds `j8h`'s acceptance criteria name, each joined to the model that
    /// kills it.
    ///
    /// # Why a mapping and not a list
    ///
    /// The campaign below is complete **against its own enum**: it asserts every
    /// `AdmissionMutant::ALL` member is killed. That is a real property and it is not the
    /// obligation. The obligation is the bead's, which names *eight* mutants, and nothing
    /// joined the two — so a criterion with no model was **silently absent** rather than
    /// named, and the suite stayed green. `AGENTS.md`'s item 7 exactly: a claim and its
    /// evidence, each locally consistent, with the join unwatched. The table is total now:
    /// each named criterion must name exactly one killed model.
    ///
    /// Naming the criteria makes a missing model say its own name. `dt5` did the same one
    /// crate over and this goes one step further by carrying the mapping, so the answer to
    /// "which criterion is unmet" is a lookup rather than a re-derivation.
    ///
    /// `wrong-resource` and `overflow` were the two omissions this join exposed. The former
    /// now models a stored-node stop reported with the wrong structural unit; the latter
    /// exercises the production checked-total helper at overflow, where a wrapping or
    /// saturating replacement would silently understate usage. Implemented and modelled are
    /// different claims, so both stay explicitly mapped here.
    ///
    /// **Do not read the criteria spelling as the code's.** `partial-publication` is killed
    /// by `PartialInsert`: the criteria name the *effect*, the models name the *mechanism*.
    /// Three separate scans for `partial_publication` returned zero before the model was
    /// found by reading the enum, which is why this table exists rather than a grep.
    const CRITERIA_NAMED_MUTANTS: [(&str, AdmissionMutant); 8] = [
        ("missing-check", AdmissionMutant::MissingCheck),
        ("late-check", AdmissionMutant::LateCheck),
        ("wrong-resource", AdmissionMutant::WrongResource),
        ("wrong-actual", AdmissionMutant::WrongActual),
        ("overflow", AdmissionMutant::Overflow),
        ("partial-publication", AdmissionMutant::PartialInsert),
        (
            "cancellation-as-rejection",
            AdmissionMutant::CancellationAsRejection,
        ),
        ("digest-drift", AdmissionMutant::DigestDrift),
    ];

    /// The bead's named mutants are joined to the models, in both directions, with the
    /// table total by construction.
    /// Every way the criteria table and the models can disagree, as readable lines.
    ///
    /// Collected rather than asserted one at a time, and that is not a style choice: a
    /// campaign against the first version killed 3 of 4 mutants but **two died at a
    /// neighbour's assertion**, because an early `assert!` aborts before the check written
    /// for that defect is ever reached. An assertion no mutant can reach on its own is
    /// indistinguishable from one that works. Collecting makes each violation report
    /// itself, so every cell dies at its own site or the guard is not doing its job.
    fn criteria_join_findings() -> Vec<String> {
        let mut findings = Vec::new();

        // Direction 1: every mapped criterion names a model the campaign actually kills.
        for (criterion, model) in CRITERIA_NAMED_MUTANTS {
            if !AdmissionMutant::ALL.contains(&model) {
                findings.push(format!(
                    "criterion {criterion} maps to {} which is not in AdmissionMutant::ALL, \
                     so the campaign never kills it",
                    model.label()
                ));
            }
        }

        // Direction 2: injective, in both directions. Two criteria sharing one model would
        // let a single assertion stand in for two obligations; a model no criterion names
        // means the table has rotted away from the bead.
        for model in AdmissionMutant::ALL {
            let claims: Vec<&str> = CRITERIA_NAMED_MUTANTS
                .iter()
                .filter(|(_, mapped)| *mapped == model)
                .map(|(c, _)| *c)
                .collect();
            if claims.len() > 1 {
                findings.push(format!(
                    "{} is claimed by {claims:?}; one model cannot discharge two criteria",
                    model.label()
                ));
            } else if claims.is_empty() {
                findings.push(format!(
                    "{} is a model no criterion names — either it is unnecessary, or the \
                     criteria table has rotted away from the bead",
                    model.label()
                ));
            }
        }

        findings
    }

    /// The bead's named mutants are joined to the models, in both directions.
    #[test]
    fn every_criteria_named_admission_mutant_maps_to_a_killed_model() {
        let findings = criteria_join_findings();
        assert!(findings.is_empty(), "{}", findings.join("\n"));
    }

    /// Every named mutant dies for its own typed reason.
    #[test]
    fn declaration_admission_named_mutants_are_each_killed_by_their_own_typed_signal() {
        let options = KVMap::new();
        let base = Environment::new()
            .add_decl(axiom("Existing"))
            .expect("base builds");
        let mut killed = Vec::new();

        // ---- missing_check: killed on AUTHORITY -------------------------------------
        // A declaration over the membership dimension only. Canonical refuses; a
        // preflight that never consults that dimension admits.
        let over_rows = all_bearing_decl(
            AllBearingKind::Definition,
            (0..6).map(|i| n(&format!("m{i}"))).collect(),
        );
        let bound = DeclarationBudget {
            max_mutual_rows: 2,
            ..DeclarationBudget::UNBOUNDED
        };
        let canonical = preflight_declaration(&over_rows, bound, None);
        let mutant = preflight_declaration(
            &over_rows,
            DeclarationBudget {
                // The modelled defect: this dimension is simply not checked.
                max_mutual_rows: u64::MAX,
                ..bound
            },
            None,
        );
        assert_eq!(canonical.authority(), Authority::NonAuthoritative);
        assert_eq!(
            mutant.authority(),
            Authority::Authoritative,
            "the missing-check model must admit, or it is not modelling a missing check"
        );
        killed.push(AdmissionMutant::MissingCheck);

        // ---- late_check: killed on the REPORTED PRIMARY DIMENSION ------------------
        // Over BOTH rows and expressions. The frozen order puts rows first, so
        // canonical names a row dimension; a preflight that measured expressions first
        // names a structural unit instead. Same input, same refusal, different reason —
        // which is precisely what makes the ordering observable rather than a comment.
        let doubly_over = multi_node_recursor();
        let both_bound = DeclarationBudget {
            max_mutual_rows: 0,
            max_expr_nodes: 1,
            ..DeclarationBudget::UNBOUNDED
        };
        let canonical_reason = preflight_declaration(&doubly_over, both_bound, None);
        let (_, canonical_progress) =
            resource_stop(&canonical_reason).expect("a double breach must refuse");
        assert_eq!(
            canonical_progress,
            Some(DeclarationDimension::MutualRows.as_str()),
            "the cheap dimension must be the reported reason"
        );
        let mut late_usage = DeclarationUsage::default();
        let late =
            preflight_declaration_expressions(&doubly_over, both_bound, None, &mut late_usage)
                .expect("the expression budget also binds, which is why this input is doubly over");
        let (_, late_progress) = resource_stop(&late).expect("the late model refuses too");
        assert_ne!(
            late_progress, canonical_progress,
            "expression-first ordering must report a different primary reason"
        );
        killed.push(AdmissionMutant::LateCheck);

        // ---- partial_insert: killed on the BASE LOGICAL ROOT ----------------------
        let root_before = base.logical_root(&options);
        let refused = base
            .plan_add_decl(
                doubly_over.clone(),
                both_bound,
                CollisionBudget::UNBOUNDED,
                None,
            )
            .into_complete();
        assert!(refused.is_err(), "the budget must bind");
        assert_eq!(
            root_before,
            base.logical_root(&options),
            "the canonical refusal must leave the base root identical"
        );
        // The modelled defect: it inserted anyway. Its base root moves.
        let partially_inserted = base
            .add_decl(doubly_over.clone())
            .expect("the model inserts unconditionally");
        assert_ne!(
            root_before,
            partially_inserted.logical_root(&options),
            "the partial-insert model must move the root, or it is not modelling a partial insert"
        );
        killed.push(AdmissionMutant::PartialInsert);

        // ---- wrong_actual: killed by IS_GENUINE_EXHAUSTION -----------------------
        let (canonical_usage, _) =
            resource_stop(&canonical).expect("the membership stop is a resource stop");
        assert!(
            canonical_usage.is_genuine_exhaustion(),
            "a canonical stop must report spending past its allowance"
        );
        let wrong_actual = ResourceUsage {
            reason: canonical_usage.reason.clone(),
            allowed: canonical_usage.allowed,
            // The modelled defect: the actual is reported as the limit, so the stop
            // claims a breach it does not evidence.
            observed: canonical_usage.allowed,
        };
        assert!(
            !wrong_actual.is_genuine_exhaustion(),
            "the wrong-actual model must fail the typed exhaustion predicate"
        );
        killed.push(AdmissionMutant::WrongActual);

        // ---- wrong_resource: killed on the STRUCTURAL-UNIT DISCRIMINANT -----------
        // This reaches the term-measurement refusal rather than the declaration-row
        // refusal above, so the canonical unit is the stored-node unit selected by the
        // measured traversal itself.
        let nodes_only = DeclarationBudget {
            max_expr_nodes: 0,
            ..DeclarationBudget::UNBOUNDED
        };
        let node_limited = preflight_declaration(&doubly_over, nodes_only, None);
        let (canonical_usage, _) =
            resource_stop(&node_limited).expect("the node-only budget must bind");
        assert_eq!(
            canonical_usage.reason,
            ResourceReason::StructuralBudget {
                unit: StructuralUnit::ProducedNodes
            },
            "the traversal must report the resource it actually bounded"
        );
        let wrong_resource = ResourceUsage {
            reason: ResourceReason::StructuralBudget {
                // The modelled defect: a node stop is labelled as input bytes, sending a
                // caller toward the wrong retry/remediation path.
                unit: StructuralUnit::InputBytes,
            },
            allowed: canonical_usage.allowed,
            observed: canonical_usage.observed,
        };
        assert_ne!(
            wrong_resource.reason, canonical_usage.reason,
            "the wrong-resource model must change the structural-unit discriminant"
        );
        killed.push(AdmissionMutant::WrongResource);

        // ---- overflow: killed before a PARTIAL USAGE UPDATE ----------------------
        // One report exercises each declaration-wide total. A wrapping/saturating
        // replacement would instead return a plausible-looking usage fact, so the
        // invariant and unchanged input are both part of this kill.
        let one = crate::terms::WeightReport {
            expanded_weight: 1,
            distinct_nodes: 1,
            edges: 0,
            max_logical_depth: 1,
        };
        for (usage, invariant) in [
            (
                DeclarationUsage {
                    expressions: u64::MAX,
                    ..DeclarationUsage::default()
                },
                "fln-env.declaration-usage.expression-total-overflow",
            ),
            (
                DeclarationUsage {
                    expr_nodes: u64::MAX,
                    ..DeclarationUsage::default()
                },
                "fln-env.declaration-usage.node-total-overflow",
            ),
            (
                DeclarationUsage {
                    expanded_weight: u128::MAX,
                    ..DeclarationUsage::default()
                },
                "fln-env.declaration-usage.weight-total-overflow",
            ),
        ] {
            let before = usage;
            let mut checked = usage;
            let fault = add_expression_usage(&mut checked, one)
                .expect_err("checked declaration totals must refuse overflow");
            assert_eq!(fault.invariant, invariant);
            assert_eq!(
                checked, before,
                "overflow must not publish a partial declaration usage fact"
            );
        }
        killed.push(AdmissionMutant::Overflow);

        // ---- cancellation_as_rejection: killed on the CAUSE DISCRIMINANT ---------
        let probe = TripAt::new(0);
        let cancelled =
            preflight_declaration(&doubly_over, DeclarationBudget::UNBOUNDED, Some(&probe));
        let Outcome::Inconclusive(inconclusive) = &cancelled else {
            unreachable!("a tripped probe must stop preflight")
        };
        assert!(
            matches!(inconclusive.cause, InconclusiveCause::Cancelled { .. }),
            "cancellation must be reported as cancellation"
        );
        assert!(
            resource_stop(&cancelled).is_none(),
            "cancellation must not present as a resource stop"
        );
        // And the taxonomy refuses the conflation from the other side too: a
        // ResourceReason::Cancelled is not genuine exhaustion, so a model that dressed
        // a cancellation as a budget overrun fails its own predicate.
        let dressed_as_resource = ResourceUsage {
            reason: ResourceReason::Cancelled,
            allowed: 1,
            observed: 2,
        };
        assert!(
            !dressed_as_resource.is_genuine_exhaustion(),
            "a cancellation dressed as exhaustion must not pass as exhaustion"
        );
        killed.push(AdmissionMutant::CancellationAsRejection);

        // ---- digest_drift: killed on PUBLISHED DIGEST vs THE UNBUDGETED ENCODER --
        let fresh = multi_node_recursor();
        let published = match prepared(&base, fresh.clone(), DeclarationBudget::UNBOUNDED)
            .commit(&base, None)
            .into_complete()
            .expect("commit publishes")
        {
            DeclarationCommitted::Published(publication) => publication,
            DeclarationCommitted::DuplicateName { .. } => unreachable!("fresh name"),
        };
        let independent = Environment::decl_content_digest(&fresh);
        assert_eq!(
            published.digest, independent,
            "the transaction must publish the canonical encoder's digest"
        );
        // The modelled defect: any other declaration's digest. Distinct by construction.
        let drifted = Environment::decl_content_digest(&all_bearing_decl(
            AllBearingKind::Definition,
            vec![n("drift")],
        ));
        assert_ne!(
            published.digest, drifted,
            "the digest-drift model must differ, or it is not modelling drift"
        );
        killed.push(AdmissionMutant::DigestDrift);

        // Coverage: every named mutant, each with a distinct kill signal, so no two are
        // being killed by the same assertion wearing two names.
        assert_eq!(killed.len(), AdmissionMutant::ALL.len());
        for mutant in AdmissionMutant::ALL {
            assert!(
                killed.contains(&mutant),
                "{} was not killed",
                mutant.label()
            );
        }
        let signals: HashSet<&str> = AdmissionMutant::ALL
            .iter()
            .map(|mutant| mutant.kill_signal())
            .collect();
        assert_eq!(
            signals.len(),
            AdmissionMutant::ALL.len(),
            "two mutants share a kill signal, so one of them is not independently proved"
        );

        for mutant in AdmissionMutant::ALL {
            eprintln!(
                "{{\"schema\":\"fln.unit.declaration-admission-mutant\",\"version\":1,\
                 \"bead\":\"franken_lean-j8h\",\"claim_type\":\"bounded_model\",\
                 \"scenario\":\"named-admission-mutants\",\"mutant\":\"{}\",\
                 \"kill_signal\":\"{}\",\"generic_assertion_used\":false,\
                 \"status\":\"killed\"}}",
                mutant.label(),
                mutant.kill_signal()
            );
        }
        eprintln!(
            "{{\"schema\":\"fln.unit.declaration-admission-mutant-summary\",\"version\":1,\
             \"bead\":\"franken_lean-j8h\",\"claim_type\":\"bounded_model\",\
             \"scenario\":\"named-admission-mutants\",\"mutants\":{},\
             \"distinct_kill_signals\":{},\"status\":\"pass\"}}",
            AdmissionMutant::ALL.len(),
            signals.len()
        );
    }

    /// Fixed seed for the schedule matrix. A constant, not a clock or an RNG: a
    /// schedule proof whose input cannot be reproduced is a story about one run.
    const SCHEDULE_SEED: u64 = 0x9e37_79b9_7f4a_7c15;

    /// Declaration count for the schedule matrix. Chosen so that the widest schedule
    /// still gives every worker real work — 64 over 32 workers is two each, and the
    /// test asserts no partition is empty.
    const SCHEDULE_DECLARATIONS: usize = 64;

    /// A declaration derived deterministically from `(seed, index)`.
    ///
    /// Shape varies with the index as well as the name, so workers are not all
    /// measuring the same structure: a matrix where every item is identical cannot
    /// distinguish a shared aggregate from a repeated one.
    fn seeded_declaration(seed: u64, index: usize) -> ConstantInfo {
        let mixed = seed ^ (usize_to_u64(index).wrapping_mul(0x1000_0000_01b3));
        let members = (0..(mixed % 3) + 1)
            .map(|member| n(&format!("member.{index}.{member}")))
            .collect();
        let depth = (mixed >> 8) % 3;
        let mut value = Expr::const_(n(&format!("body.{index}")), vec![Level::param(n("u"))]);
        for _ in 0..depth {
            value = Expr::app(value, Expr::sort(Level::param(n("u"))));
        }
        ConstantInfo::Defn(DefinitionVal {
            base: ConstantVal {
                name: n(&format!("scheduled.{index}")),
                level_params: vec![n("u")],
                type_: Expr::sort(Level::param(n("u"))),
            },
            value,
            hints: ReducibilityHints::Regular(u32::try_from(mixed % 4096).unwrap_or(0)),
            safety: DefinitionSafety::Safe,
            all: members,
        })
    }

    /// Canonical, order-independent reduction over admitted declarations.
    fn schedule_reduction(mut admitted: Vec<(Vec<u8>, Digest)>) -> Digest {
        admitted.sort_unstable();
        let mut w = CanonWriter::new();
        w.str("fln.test.declaration-admission-schedule");
        w.u16(1);
        w.u64(usize_to_u64(admitted.len()));
        for (name_bytes, digest) in admitted {
            w.bytes(&name_bytes);
            w.bytes(&digest.0);
        }
        hash(Domain::Fixture, &w.into_bytes())
    }

    fn canonical_name_bytes(name: &Name) -> Vec<u8> {
        let mut w = CanonWriter::new();
        name.write_body(&mut w);
        w.into_bytes()
    }

    /// The 1/8/32 schedule matrix: productive partitions, real threads, one reduction.
    ///
    /// Productive is asserted, not asserted-by-labelling. Every partition must be
    /// nonempty and the number of *distinct thread ids that did work* must equal the
    /// worker count — so a step that quietly ran serially under a thread-count label
    /// fails here rather than filling the matrix. That relabelling is itself a named
    /// mutant elsewhere in this epic, which is why it gets an assertion and not a
    /// comment.
    ///
    /// Workers do not share mutable state: each takes an O(1) persistent snapshot of
    /// the base and grows its own fork, which is what makes concurrent admission
    /// meaningful for a structurally-shared environment rather than a lock benchmark.
    ///
    /// Honest scope: this is bounded component evidence for declaration admission under
    /// concurrency, not full closure for the bead.
    #[test]
    fn declaration_admission_is_stable_across_1_8_32_productive_schedules() {
        let base = Environment::new()
            .add_decl(axiom("Existing"))
            .expect("base builds");
        let declarations: Vec<ConstantInfo> = (0..SCHEDULE_DECLARATIONS)
            .map(|index| seeded_declaration(SCHEDULE_SEED, index))
            .collect();

        // The sequential model, built independently of any schedule.
        let sequential: Vec<(Vec<u8>, Digest)> = declarations
            .iter()
            .map(|info| {
                (
                    canonical_name_bytes(info.name()),
                    Environment::decl_content_digest(info),
                )
            })
            .collect();
        let expected_reduction = schedule_reduction(sequential.clone());

        let mut reductions = Vec::new();
        for worker_count in [1usize, 8, 32] {
            let (admitted, partition_sizes, thread_ids) = std::thread::scope(|scope| {
                let handles: Vec<_> = (0..worker_count)
                    .map(|worker| {
                        let base = base.clone();
                        let declarations = &declarations;
                        scope.spawn(move || {
                            let mut env = base;
                            let mut mine = Vec::new();
                            for (index, info) in declarations.iter().enumerate() {
                                if index % worker_count != worker {
                                    continue;
                                }
                                let plan = match env
                                    .plan_add_decl(
                                        info.clone(),
                                        DeclarationBudget::UNBOUNDED,
                                        CollisionBudget::UNBOUNDED,
                                        None,
                                    )
                                    .into_complete()
                                    .expect("unbounded planning admits")
                                {
                                    DeclarationPlan::Prepared(plan) => plan,
                                    DeclarationPlan::DuplicateName { name } => {
                                        unreachable!("seeded name {name:?} must be unique")
                                    }
                                };
                                let published = match plan
                                    .commit(&env, None)
                                    .into_complete()
                                    .expect("commit publishes")
                                {
                                    DeclarationCommitted::Published(publication) => publication,
                                    DeclarationCommitted::DuplicateName { .. } => {
                                        unreachable!("seeded names are unique")
                                    }
                                };
                                mine.push((canonical_name_bytes(info.name()), published.digest));
                                env = published.environment;
                            }
                            (mine, std::thread::current().id())
                        })
                    })
                    .collect();
                let mut admitted = Vec::new();
                let mut sizes = Vec::new();
                let mut ids = HashSet::new();
                for handle in handles {
                    let (mine, id) = handle.join().expect("worker completes");
                    sizes.push(mine.len());
                    ids.insert(id);
                    admitted.extend(mine);
                }
                (admitted, sizes, ids)
            });

            // Productive: no idle worker, and as many real threads as workers.
            assert_eq!(partition_sizes.len(), worker_count);
            assert!(
                partition_sizes.iter().all(|size| *size > 0),
                "an empty partition means this worker count is a label, not a schedule \
                 (sizes {partition_sizes:?})"
            );
            assert_eq!(
                partition_sizes.iter().sum::<usize>(),
                SCHEDULE_DECLARATIONS,
                "the partitions must cover every declaration exactly once"
            );
            assert_eq!(
                thread_ids.len(),
                worker_count,
                "work must be done by {worker_count} distinct threads, not relabelled serial work"
            );

            let reduction = schedule_reduction(admitted.clone());
            assert_eq!(
                reduction, expected_reduction,
                "schedule with {worker_count} workers diverged from the sequential model"
            );
            reductions.push((worker_count, reduction, partition_sizes, thread_ids.len()));
        }

        // One reduction across the whole matrix.
        let distinct: HashSet<Digest> = reductions
            .iter()
            .map(|(_, reduction, _, _)| *reduction)
            .collect();
        assert_eq!(
            distinct.len(),
            1,
            "the reduction must not depend on the worker count"
        );

        // `distinct_worker_threads` carries the MEASURED thread count, not the worker
        // count it was asserted equal to. Emitting the input where the row promises an
        // observation is how a matrix comes to describe work it did not do.
        for (worker_count, reduction, sizes, measured_threads) in &reductions {
            let min = sizes.iter().min().copied().unwrap_or_default();
            let max = sizes.iter().max().copied().unwrap_or_default();
            eprintln!(
                "{{\"schema\":\"fln.unit.declaration-admission-schedule\",\"version\":1,\
                 \"bead\":\"franken_lean-j8h\",\"claim_type\":\"bounded_model\",\
                 \"gate_relation\":\"partial-component-evidence\",\
                 \"scenario\":\"productive-1-8-32-admission-matrix\",\
                 \"seed\":\"{SCHEDULE_SEED:#018x}\",\
                 \"declarations\":{SCHEDULE_DECLARATIONS},\
                 \"worker_count\":{worker_count},\
                 \"distinct_worker_threads\":{measured_threads},\
                 \"partition_scheme\":\"index-modulo-worker-count-v1\",\
                 \"min_partition\":{min},\"max_partition\":{max},\
                 \"empty_partitions\":0,\
                 \"execution_model\":\"independent_persistent_fork_per_worker\",\
                 \"reduction\":\"canonical-sorted-name-digest-set-v1\",\
                 \"reduction_digest\":\"{reduction}\",\
                 \"matches_sequential_model\":true,\"status\":\"pass\"}}"
            );
        }
        eprintln!(
            "{{\"schema\":\"fln.unit.declaration-admission-schedule-summary\",\"version\":1,\
             \"bead\":\"franken_lean-j8h\",\"claim_type\":\"bounded_model\",\
             \"gate_relation\":\"partial-component-evidence\",\
             \"scenario\":\"productive-1-8-32-admission-matrix\",\
             \"seed\":\"{SCHEDULE_SEED:#018x}\",\"worker_counts\":[1,8,32],\
             \"declarations\":{SCHEDULE_DECLARATIONS},\
             \"distinct_reductions\":{},\"expected_distinct_reductions\":1,\
             \"reduction_digest\":\"{expected_reduction}\",\"status\":\"pass\"}}",
            distinct.len()
        );
    }

    /// An unset budget behaves exactly as the pre-budget code did, and preflight
    /// moves no identity.
    #[test]
    fn declaration_row_preflight_is_identity_neutral_at_the_default_budget() {
        assert_eq!(DeclarationBudget::default(), DeclarationBudget::UNBOUNDED);
        for kind in AllBearingKind::ALL {
            let info = all_bearing_decl(kind, vec![n("a"), n("b")]);
            let before = Environment::decl_content_digest(&info);
            let admitted = preflight_declaration_rows(&info, DeclarationBudget::default());
            assert!(matches!(admitted, Outcome::Complete(_)));
            assert_eq!(
                before,
                Environment::decl_content_digest(&info),
                "preflight must be a pure measurement ({})",
                kind.label()
            );
        }
    }

    // ---------------------------------------------------------------------------
    // The `fln.e2e.declaration-admission/1` producer (bead `franken_lean-j8h`).
    // ---------------------------------------------------------------------------

    /// Minimal JSON string escaping for the evidence envelope.
    ///
    /// Local rather than shared with `pmap`'s copy because that one is private to its
    /// own test module; the two are not a drift risk in the way a shared *encoding*
    /// would be, since each only quotes strings it is handed.
    fn admission_json_string(value: &str) -> String {
        let mut out = String::with_capacity(value.len() + 2);
        out.push('"');
        for ch in value.chars() {
            match ch {
                '"' => out.push_str("\\\""),
                '\\' => out.push_str("\\\\"),
                '\n' => out.push_str("\\n"),
                '\r' => out.push_str("\\r"),
                '\t' => out.push_str("\\t"),
                c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
                c => out.push(c),
            }
        }
        out.push('"');
        out
    }

    /// Which budget limit a refusal row is about.
    ///
    /// # The five-versus-seven question, answered rather than assumed
    ///
    /// [`DeclarationBudget`] bounds **seven** limits while [`DeclarationDimension`]
    /// names **five**. `max_expr_nodes` and `max_expanded_weight` are budgeted without
    /// being dimensions, because they are not measured here at all: they are delegated
    /// to [`crate::terms::expanded_weight`], which refuses in the term store's own
    /// vocabulary and therefore carries no `DeclarationDimension` in its `progress`.
    ///
    /// So "one refusal row for every frozen dimension" has two honest readings, and a
    /// row that does not say which it took is the join this program keeps finding
    /// unwatched. This producer emits **all seven** and labels each with the reading it
    /// belongs to, so a consumer counting five and a consumer counting seven can both
    /// be satisfied from the same evidence without either inferring the other's number.
    #[derive(Debug, Clone, Copy)]
    enum AdmissionLimit {
        /// Named by [`DeclarationDimension`]; refuses inside `preflight_declaration_rows`
        /// with the dimension's own name in `progress`.
        Dimension(DeclarationDimension),
        /// Budgeted but not a dimension; refuses inside the delegated term-weight
        /// preflight, in the term store's unit vocabulary.
        DelegatedToTermWeight(&'static str),
    }

    impl AdmissionLimit {
        const ALL: [AdmissionLimit; 7] = [
            AdmissionLimit::Dimension(DeclarationDimension::LevelParams),
            AdmissionLimit::Dimension(DeclarationDimension::MutualRows),
            AdmissionLimit::Dimension(DeclarationDimension::ConstructorRows),
            AdmissionLimit::Dimension(DeclarationDimension::RecursorRules),
            AdmissionLimit::Dimension(DeclarationDimension::CanonicalBytes),
            AdmissionLimit::DelegatedToTermWeight("expr_nodes"),
            AdmissionLimit::DelegatedToTermWeight("expanded_weight"),
        ];

        const fn wire_name(self) -> &'static str {
            match self {
                AdmissionLimit::Dimension(dimension) => dimension.as_str(),
                AdmissionLimit::DelegatedToTermWeight(name) => name,
            }
        }

        /// Whether this limit is one of the five `DeclarationDimension` names.
        const fn is_declaration_dimension(self) -> bool {
            matches!(self, AdmissionLimit::Dimension(_))
        }

        const fn measured_by(self) -> &'static str {
            match self {
                AdmissionLimit::Dimension(_) => "declaration-preflight",
                AdmissionLimit::DelegatedToTermWeight(_) => "term-weight-preflight",
            }
        }
    }

    /// A declaration carrying exactly `count` rows of the family `limit` bounds.
    ///
    /// Each fixture varies **one** family and leaves the others minimal, so a refusal
    /// names the dimension under test rather than whichever one the frozen `ORDER`
    /// happened to reach first. A fixture that breached two would still produce a
    /// green row while proving nothing about the second.
    fn admission_fixture(limit: AdmissionLimit, name: &str, count: usize) -> ConstantInfo {
        let base = |level_params: Vec<Name>| ConstantVal {
            name: n(name),
            level_params,
            type_: Expr::sort(Level::zero()),
        };
        let rows = |prefix: &str| -> Vec<Name> {
            (0..count).map(|i| n(&format!("{prefix}{i}"))).collect()
        };
        match limit {
            AdmissionLimit::Dimension(DeclarationDimension::LevelParams) => {
                ConstantInfo::Axiom(AxiomVal {
                    base: base(rows("u")),
                    is_unsafe: false,
                })
            }
            AdmissionLimit::Dimension(DeclarationDimension::MutualRows) => {
                ConstantInfo::Thm(TheoremVal {
                    base: base(vec![]),
                    value: Expr::sort(Level::zero()),
                    all: rows("m"),
                })
            }
            AdmissionLimit::Dimension(DeclarationDimension::ConstructorRows) => {
                ConstantInfo::Induct(InductiveVal {
                    base: base(vec![]),
                    num_params: 0,
                    num_indices: 0,
                    all: vec![],
                    ctors: rows("c"),
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                })
            }
            AdmissionLimit::Dimension(DeclarationDimension::RecursorRules) => {
                ConstantInfo::Rec(RecursorVal {
                    base: base(vec![]),
                    all: vec![],
                    num_params: 0,
                    num_indices: 0,
                    num_motives: 0,
                    num_minors: 0,
                    rules: rows("c")
                        .into_iter()
                        .map(|ctor| RecursorRule {
                            ctor,
                            nfields: 0,
                            rhs: Expr::sort(Level::zero()),
                        })
                        .collect(),
                    k: false,
                    is_unsafe: false,
                })
            }
            // Bytes and both delegated limits ride on an ordinary axiom: every
            // declaration emits canonical bytes and every declaration carries at least
            // its signature expression, so no special shape is needed to breach them.
            AdmissionLimit::Dimension(DeclarationDimension::CanonicalBytes)
            | AdmissionLimit::DelegatedToTermWeight(_) => ConstantInfo::Axiom(AxiomVal {
                base: base(vec![]),
                is_unsafe: false,
            }),
        }
    }

    /// A budget that is unbounded everywhere except the one limit under test.
    fn admission_budget_binding_only(limit: AdmissionLimit, allowed: u64) -> DeclarationBudget {
        let mut budget = DeclarationBudget::UNBOUNDED;
        match limit {
            AdmissionLimit::Dimension(DeclarationDimension::LevelParams) => {
                budget.max_level_params = allowed;
            }
            AdmissionLimit::Dimension(DeclarationDimension::MutualRows) => {
                budget.max_mutual_rows = allowed;
            }
            AdmissionLimit::Dimension(DeclarationDimension::ConstructorRows) => {
                budget.max_constructor_rows = allowed;
            }
            AdmissionLimit::Dimension(DeclarationDimension::RecursorRules) => {
                budget.max_recursor_rules = allowed;
            }
            AdmissionLimit::Dimension(DeclarationDimension::CanonicalBytes) => {
                budget.max_canonical_bytes = allowed;
            }
            AdmissionLimit::DelegatedToTermWeight("expr_nodes") => {
                budget.max_expr_nodes = allowed;
            }
            AdmissionLimit::DelegatedToTermWeight(_) => {
                budget.max_expanded_weight = allowed;
            }
        }
        budget
    }

    /// Every budget field, as one JSON object. All seven, always — a budget row that
    /// printed only the binding limit would leave a consumer unable to tell an
    /// unbounded dimension from an omitted one.
    fn admission_budget_json(budget: &DeclarationBudget) -> String {
        format!(
            "{{\"max_level_params\":{},\"max_mutual_rows\":{},\
             \"max_constructor_rows\":{},\"max_recursor_rules\":{},\
             \"max_canonical_bytes\":{},\"max_expr_nodes\":{},\
             \"max_expanded_weight\":{}}}",
            budget.max_level_params,
            budget.max_mutual_rows,
            budget.max_constructor_rows,
            budget.max_recursor_rules,
            budget.max_canonical_bytes,
            budget.max_expr_nodes,
            budget.max_expanded_weight
        )
    }

    /// Every measured usage fact, as one JSON object.
    ///
    /// `max_logical_depth` is included and is deliberately **not** presented as a
    /// budgeted dimension: it is an exact fact with no limit, for the reason
    /// [`DeclarationUsage`] records. A row that listed it beside the seven limits
    /// would imply a bound that does not exist.
    fn admission_usage_json(usage: &DeclarationUsage) -> String {
        format!(
            "{{\"level_params\":{},\"mutual_rows\":{},\"constructor_rows\":{},\
             \"recursor_rules\":{},\"canonical_bytes\":{},\"expressions\":{},\
             \"expr_nodes\":{},\"expanded_weight\":{},\"max_logical_depth\":{}}}",
            usage.level_params,
            usage.mutual_rows,
            usage.constructor_rows,
            usage.recursor_rules,
            usage.canonical_bytes,
            usage.expressions,
            usage.expr_nodes,
            usage.expanded_weight,
            usage.max_logical_depth
        )
    }

    /// The real-path declaration-admission evidence producer (bead `franken_lean-j8h`).
    ///
    /// # Why this lives in `fln-env` and not in the lane script
    ///
    /// cod_2 established the boundary on `franken_lean-j8h-admission-lane-seeds-vss4`
    /// and declined to synthesize these rows in shell: only this module holds the real
    /// fixture values and the private [`DeclarationDimension`] vocabulary, so a
    /// shell-side reconstruction would turn assertions about the production path into
    /// hand-authored evidence — a lying-green lane. Every number below is **read back
    /// from the production API**, never recomputed for the row: the digest comes from
    /// [`DeclarationPublication::digest`], which exists only because publication made
    /// it authoritative, and the usage facts come from the plan's own
    /// [`PreparedDeclarationAdmission::usage`].
    ///
    /// # Assertions first, printing second
    ///
    /// Each scenario asserts its property and only then prints what it asserted. A
    /// producer that printed unasserted values would be a log, and a lane validating a
    /// log validates the formatter.
    ///
    /// Output is **stdout**, matching cod_2's spec and the sibling
    /// `pmap::tests::environment_collision_e2e_emits_detailed_real_path_evidence`.
    #[test]
    fn declaration_admission_e2e_emits_detailed_real_path_evidence() {
        let mut run_id = std::env::var("FLN_ENV_E2E_RUN_ID")
            .unwrap_or_else(|_| "unit".to_string())
            .chars()
            .filter(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '-' | '_'))
            .collect::<String>();
        if run_id.is_empty() {
            run_id.push_str("unit");
        }
        let cwd = std::env::current_dir()
            .map(|path| path.to_string_lossy().into_owned())
            .unwrap_or_else(|_| "unknown".to_string());
        let artifact_fallback =
            std::env::var("FLN_ENV_E2E_ARTIFACT").unwrap_or_else(|_| "stdout".to_string());
        let stdout_artifact = std::env::var("FLN_ENV_E2E_STDOUT_ARTIFACT")
            .unwrap_or_else(|_| artifact_fallback.clone());
        let stderr_artifact =
            std::env::var("FLN_ENV_E2E_STDERR_ARTIFACT").unwrap_or(artifact_fallback);
        let argv = std::env::var("FLN_ENV_E2E_ARGV").unwrap_or_else(|_| {
            "cargo test -p fln-env environment::tests::declaration_admission_e2e_emits_detailed_real_path_evidence -- --exact --nocapture".to_string()
        });
        let cache_state =
            std::env::var("FLN_ENV_E2E_CACHE_STATE").unwrap_or_else(|_| "uncontrolled".to_string());

        // The governed input root binds the fixture set this run measured. It is taken
        // over the canonical declaration bytes of every fixture, so a fixture that
        // changed shape moves the root and the lane can see that the evidence is about
        // different inputs.
        let mut input_bytes = Vec::new();
        for (index, limit) in AdmissionLimit::ALL.iter().enumerate() {
            input_bytes.extend_from_slice(&Environment::decl_content_bytes(&admission_fixture(
                *limit,
                &format!("Fixture{index}"),
                3,
            )));
        }
        let canonical_input_root = hash(Domain::Fixture, &input_bytes);

        let envelope = format!(
            "\"run_id\":{},\"bead\":\"franken_lean-j8h\",\
             \"claim_id\":\"franken_lean-j8h-declaration-admission-resource-bounds\",\
             \"claim_type\":\"bounded_model\",\"invariant_id\":\"FL-INV-07\",\
             \"invariant_relation\":\"inconclusive-is-not-rejected\",\
             \"gate_id\":\"W2\",\"gate_relation\":\"partial-component-evidence\",\
             \"parity_ledger_row\":\"not_applicable_internal_declaration_admission\",\
             \"data_grade\":\"verified\",\"epoch\":\"lean-v4.32.0\",\"mode\":\"sound\",\
             \"profile\":\"e2e\",\"platform\":\"{}-{}\",\"cache_state\":{},\
             \"canonical_input_root\":\"{canonical_input_root}\",\"cwd\":{},\"argv\":[{}],\
             \"stdout_artifact\":{},\"stderr_artifact\":{},\"timing_used_as_gate\":false",
            admission_json_string(&run_id),
            std::env::consts::OS,
            std::env::consts::ARCH,
            admission_json_string(&cache_state),
            admission_json_string(&cwd),
            admission_json_string(&argv),
            admission_json_string(&stdout_artifact),
            admission_json_string(&stderr_artifact),
        );

        let options = KVMap::new();
        let mut steps = 0usize;

        // ---- Scenario 1: one admitted transaction ----------------------------------
        let base = Environment::new();
        let base_root = base.logical_root(&options);
        let admitted_info = admission_fixture(
            AdmissionLimit::Dimension(DeclarationDimension::LevelParams),
            "Admitted",
            2,
        );
        let admitted_budget = DeclarationBudget::UNBOUNDED;
        let Outcome::Complete(DeclarationPlan::Prepared(prepared)) = base.plan_add_decl(
            admitted_info.clone(),
            admitted_budget,
            CollisionBudget::UNBOUNDED,
            None,
        ) else {
            unreachable!("an unbounded budget must prepare a plan")
        };
        let admitted_usage = *prepared.usage();
        // A plan holds material, never authority.
        assert!(!prepared.is_cacheable());
        let committed = prepared.commit(&base, None);
        let Outcome::Complete(DeclarationCommitted::Published(publication)) = committed else {
            unreachable!("a valid plan against its own base must publish")
        };
        let published_root = publication.environment.logical_root(&options);
        assert!(publication.environment.contains(&n("Admitted")));
        assert_ne!(published_root, base_root, "publication must move the root");
        // The base is a persistent value: publishing cannot have touched it.
        assert!(!base.contains(&n("Admitted")));
        assert_eq!(base.logical_root(&options), base_root);
        // The authoritative digest is the published one, and it is the digest of the
        // declaration that was admitted.
        assert_eq!(
            publication.digest,
            Environment::decl_content_digest(&admitted_info)
        );
        println!(
            "{{\"schema\":\"fln.e2e.declaration-admission\",\"version\":1,{envelope},\
             \"scenario\":\"admitted-transaction\",\"step\":\"admitted\",\"step_index\":{steps},\
             \"declaration\":\"Admitted\",\"budget\":{},\"usage\":{},\
             \"canonical_digest\":\"{}\",\"base_root\":\"{base_root}\",\
             \"published_root\":\"{published_root}\",\"authoritative\":true,\"published\":true,\
             \"cacheable\":true,\"expected_outcome\":\"admitted\",\"actual_outcome\":\"admitted\",\
             \"limit_name\":null,\"allowed\":null,\"observed\":null,\"structural_unit\":null,\
             \"first_divergence\":null,\"status\":\"pass\",\"cleanup_status\":\"not_applicable\",\
             \"final_state\":\"declaration-published-and-base-unchanged\"}}",
            admission_budget_json(&admitted_budget),
            admission_usage_json(&admitted_usage),
            publication.digest,
        );
        steps += 1;

        // ---- Scenario 2: one typed refusal row per budgeted limit ------------------
        for (index, limit) in AdmissionLimit::ALL.into_iter().enumerate() {
            let info = admission_fixture(limit, &format!("Refused{index}"), 3);
            // Zero allowed, so the limit binds on any declaration carrying the family
            // at all — and the refusal cannot be an artifact of an off-by-one fixture.
            let budget = admission_budget_binding_only(limit, 0);
            let refused = base.plan_add_decl(info, budget, CollisionBudget::UNBOUNDED, None);

            let Outcome::Inconclusive(inconclusive) = &refused else {
                unreachable!(
                    "{} must refuse as inconclusive, got {refused:?}",
                    limit.wire_name()
                )
            };
            let InconclusiveCause::ResourceExhausted { usage } = &inconclusive.cause else {
                unreachable!(
                    "{} must refuse as resource exhaustion, not cancellation",
                    limit.wire_name()
                )
            };
            // FL-INV-07: not a rejection, not an acceptance, not cacheable, nothing
            // published, and the base is untouched.
            assert_eq!(
                refused.cache_admission(),
                CacheAdmission::Refused {
                    authority: Authority::NonAuthoritative
                }
            );
            assert!(refused.as_complete().is_none());
            assert_eq!(base.logical_root(&options), base_root);
            assert!(!base.contains(&n(&format!("Refused{index}"))));
            // A stop that did not report spending past its allowance is not a stop.
            assert!(
                usage.observed > usage.allowed,
                "{}: observed {} must exceed allowed {}",
                limit.wire_name(),
                usage.observed,
                usage.allowed
            );
            let ResourceReason::StructuralBudget { unit } = usage.reason else {
                unreachable!("a budget stop reports a structural unit")
            };
            // The dimension-named limits carry their own name in `progress`; the two
            // delegated ones do not, and this asserts that difference rather than
            // papering over it.
            if let AdmissionLimit::Dimension(dimension) = limit {
                assert!(
                    inconclusive
                        .progress
                        .as_ref()
                        .is_some_and(|progress| progress.text().contains(dimension.as_str())),
                    "{} must remain identifiable in progress: {:?}",
                    limit.wire_name(),
                    inconclusive.progress
                );
                assert_eq!(unit, dimension.unit(), "{}", limit.wire_name());
            }
            let progress = inconclusive
                .progress
                .as_ref()
                .map(|progress| admission_json_string(progress.text()))
                .unwrap_or_else(|| "null".to_string());
            println!(
                "{{\"schema\":\"fln.e2e.declaration-admission\",\"version\":1,{envelope},\
                 \"scenario\":\"limit-refusal\",\"step\":\"refusal-{}\",\"step_index\":{steps},\
                 \"declaration\":\"Refused{index}\",\"budget\":{},\"usage\":null,\
                 \"canonical_digest\":null,\"base_root\":\"{base_root}\",\
                 \"published_root\":null,\"authoritative\":false,\"published\":false,\
                 \"cacheable\":false,\"expected_outcome\":\"inconclusive-resource-exhausted\",\
                 \"actual_outcome\":\"inconclusive-resource-exhausted\",\
                 \"limit_name\":\"{}\",\"is_declaration_dimension\":{},\"measured_by\":\"{}\",\
                 \"allowed\":{},\"observed\":{},\"structural_unit\":\"{}\",\"progress\":{},\
                 \"first_divergence\":null,\"status\":\"pass\",\
                 \"cleanup_status\":\"not_applicable\",\
                 \"final_state\":\"nothing-published-and-base-unchanged\"}}",
                limit.wire_name(),
                admission_budget_json(&budget),
                limit.wire_name(),
                limit.is_declaration_dimension(),
                limit.measured_by(),
                usage.allowed,
                usage.observed,
                unit.as_str(),
                progress,
            );
            steps += 1;
        }

        // ---- Scenario 3: cancellation at each frozen checkpoint ---------------------
        // BeforeExpression(0): the probe trips before any expression is measured.
        let cancel_info = admission_fixture(
            AdmissionLimit::Dimension(DeclarationDimension::LevelParams),
            "Cancelled",
            1,
        );
        let probe = TripAt::new(0);
        let cancelled = base.plan_add_decl(
            cancel_info.clone(),
            DeclarationBudget::UNBOUNDED,
            CollisionBudget::UNBOUNDED,
            Some(&probe),
        );
        let Outcome::Inconclusive(inconclusive) = &cancelled else {
            unreachable!("a tripped probe must stop preflight")
        };
        let InconclusiveCause::Cancelled { at } = &inconclusive.cause else {
            unreachable!("cancellation must not be reported as exhaustion")
        };
        assert_eq!(
            at.text(),
            DeclarationCheckpoint::BeforeExpression(0).to_string()
        );
        assert!(cancelled.as_complete().is_none());
        assert_eq!(base.logical_root(&options), base_root);
        println!(
            "{{\"schema\":\"fln.e2e.declaration-admission\",\"version\":1,{envelope},\
             \"scenario\":\"cancellation\",\"step\":\"cancel-before-expression\",\
             \"step_index\":{steps},\"declaration\":\"Cancelled\",\
             \"checkpoint\":{},\"base_root\":\"{base_root}\",\"published_root\":null,\
             \"authoritative\":false,\"published\":false,\"cacheable\":false,\
             \"expected_outcome\":\"inconclusive-cancelled\",\
             \"actual_outcome\":\"inconclusive-cancelled\",\"first_divergence\":null,\
             \"status\":\"pass\",\"cleanup_status\":\"not_applicable\",\
             \"final_state\":\"nothing-published-and-base-unchanged\"}}",
            admission_json_string(at.text()),
        );
        steps += 1;

        // BeforePublication: preflight completes, then the caller gives up. This is the
        // last point at which a declaration can still be kept out of an environment on
        // the caller's behalf.
        let Outcome::Complete(DeclarationPlan::Prepared(late_plan)) = base.plan_add_decl(
            cancel_info,
            DeclarationBudget::UNBOUNDED,
            CollisionBudget::UNBOUNDED,
            None,
        ) else {
            unreachable!("an unbounded budget must prepare a plan")
        };
        let always = TripAt::new(0);
        let late = late_plan.commit(&base, Some(&always));
        let Outcome::Inconclusive(inconclusive) = &late else {
            unreachable!("a cancelled commit must not publish")
        };
        let InconclusiveCause::Cancelled { at } = &inconclusive.cause else {
            unreachable!("commit cancellation must be reported as cancellation")
        };
        assert_eq!(
            at.text(),
            DeclarationCheckpoint::BeforePublication.to_string()
        );
        assert!(!base.contains(&n("Cancelled")));
        assert_eq!(base.logical_root(&options), base_root);
        println!(
            "{{\"schema\":\"fln.e2e.declaration-admission\",\"version\":1,{envelope},\
             \"scenario\":\"cancellation\",\"step\":\"cancel-before-publication\",\
             \"step_index\":{steps},\"declaration\":\"Cancelled\",\
             \"checkpoint\":{},\"base_root\":\"{base_root}\",\"published_root\":null,\
             \"authoritative\":false,\"published\":false,\"cacheable\":false,\
             \"expected_outcome\":\"inconclusive-cancelled\",\
             \"actual_outcome\":\"inconclusive-cancelled\",\"first_divergence\":null,\
             \"status\":\"pass\",\"cleanup_status\":\"not_applicable\",\
             \"final_state\":\"nothing-published-and-base-unchanged\"}}",
            admission_json_string(at.text()),
        );
        steps += 1;

        // ---- Scenario 4: a superseded plan publishes nothing ------------------------
        // The plan is decided against `base`, then committed against an environment
        // that has moved. Its measured insertion weight was taken against a different
        // trie shape, so consuming it would publish a fact about the wrong structure.
        let stale_info = admission_fixture(
            AdmissionLimit::Dimension(DeclarationDimension::LevelParams),
            "Stale",
            1,
        );
        let Outcome::Complete(DeclarationPlan::Prepared(stale_plan)) = base.plan_add_decl(
            stale_info,
            DeclarationBudget::UNBOUNDED,
            CollisionBudget::UNBOUNDED,
            None,
        ) else {
            unreachable!("an unbounded budget must prepare a plan")
        };
        let moved = publication.environment.clone();
        let moved_root = moved.logical_root(&options);
        let superseded = stale_plan.commit(&moved, None);
        let Outcome::Inconclusive(inconclusive) = &superseded else {
            unreachable!("a superseded plan must not publish")
        };
        assert!(
            matches!(
                inconclusive.cause,
                InconclusiveCause::AuthorityIncomplete { .. }
            ),
            "a moved base says nothing about admissibility: {inconclusive:?}"
        );
        assert!(superseded.as_complete().is_none());
        assert!(!moved.contains(&n("Stale")));
        assert_eq!(moved.logical_root(&options), moved_root);
        println!(
            "{{\"schema\":\"fln.e2e.declaration-admission\",\"version\":1,{envelope},\
             \"scenario\":\"superseded-plan\",\"step\":\"superseded-nonpublication\",\
             \"step_index\":{steps},\"declaration\":\"Stale\",\
             \"plan_base_root\":\"{base_root}\",\"commit_target_root\":\"{moved_root}\",\
             \"base_root\":\"{moved_root}\",\"published_root\":null,\"authoritative\":false,\
             \"published\":false,\"cacheable\":false,\
             \"expected_outcome\":\"inconclusive-authority-incomplete\",\
             \"actual_outcome\":\"inconclusive-authority-incomplete\",\
             \"first_divergence\":\"plan-base-differs-from-commit-target\",\"status\":\"pass\",\
             \"cleanup_status\":\"not_applicable\",\
             \"final_state\":\"nothing-published-and-target-unchanged\"}}"
        );
        steps += 1;

        // ---- Scenario 5: adequate-budget recovery -----------------------------------
        // The same declaration that every limit refused now admits, which is what
        // proves the refusals were about the budget and not about the declaration.
        let mut recovered_steps = 0usize;
        for (index, limit) in AdmissionLimit::ALL.into_iter().enumerate() {
            let name = format!("Recovered{index}");
            let info = admission_fixture(limit, &name, 3);
            let refused = base.plan_add_decl(
                info.clone(),
                admission_budget_binding_only(limit, 0),
                CollisionBudget::UNBOUNDED,
                None,
            );
            assert!(
                matches!(refused, Outcome::Inconclusive(_)),
                "{} must refuse under a zero budget",
                limit.wire_name()
            );

            let Outcome::Complete(DeclarationPlan::Prepared(retry)) = base.plan_add_decl(
                info.clone(),
                DeclarationBudget::UNBOUNDED,
                CollisionBudget::UNBOUNDED,
                None,
            ) else {
                unreachable!("{}: an adequate budget must prepare", limit.wire_name())
            };
            let usage = *retry.usage();
            let Outcome::Complete(DeclarationCommitted::Published(recovered)) =
                retry.commit(&base, None)
            else {
                unreachable!("{}: the retry must publish", limit.wire_name())
            };
            let recovered_root = recovered.environment.logical_root(&options);
            assert!(recovered.environment.contains(&n(&name)));
            assert_ne!(recovered_root, base_root);
            assert_eq!(
                recovered.digest,
                Environment::decl_content_digest(&info),
                "{}: recovery must produce the declaration's own digest",
                limit.wire_name()
            );
            // The refusal left nothing behind for the retry to inherit.
            assert_eq!(base.logical_root(&options), base_root);
            println!(
                "{{\"schema\":\"fln.e2e.declaration-admission\",\"version\":1,{envelope},\
                 \"scenario\":\"adequate-budget-recovery\",\"step\":\"recovery-{}\",\
                 \"step_index\":{steps},\"declaration\":\"{name}\",\
                 \"limit_name\":\"{}\",\"budget\":{},\"usage\":{},\
                 \"canonical_digest\":\"{}\",\"base_root\":\"{base_root}\",\
                 \"published_root\":\"{recovered_root}\",\"authoritative\":true,\
                 \"published\":true,\"cacheable\":true,\
                 \"expected_outcome\":\"admitted-after-refusal\",\
                 \"actual_outcome\":\"admitted-after-refusal\",\"first_divergence\":null,\
                 \"status\":\"pass\",\"cleanup_status\":\"not_applicable\",\
                 \"final_state\":\"declaration-published-after-earlier-refusal\"}}",
                limit.wire_name(),
                limit.wire_name(),
                admission_budget_json(&DeclarationBudget::UNBOUNDED),
                admission_usage_json(&usage),
                recovered.digest,
            );
            steps += 1;
            recovered_steps += 1;
        }

        // ---- Summary ----------------------------------------------------------------
        // Counts are asserted, not merely printed: a validator that trusts a summary it
        // cannot cross-check against the rows is validating the summary.
        assert_eq!(recovered_steps, AdmissionLimit::ALL.len());
        assert_eq!(steps, 1 + AdmissionLimit::ALL.len() * 2 + 3);
        let dimension_rows = AdmissionLimit::ALL
            .iter()
            .filter(|limit| limit.is_declaration_dimension())
            .count();
        assert_eq!(
            dimension_rows,
            DeclarationDimension::ORDER.len(),
            "every DeclarationDimension must have a refusal row"
        );
        println!(
            "{{\"schema\":\"fln.e2e.declaration-admission-summary\",\"version\":1,{envelope},\
             \"scenario\":\"declaration-admission-real-path\",\"steps\":{steps},\
             \"admitted_rows\":1,\"refusal_rows\":{},\"cancellation_rows\":2,\
             \"superseded_rows\":1,\"recovery_rows\":{recovered_steps},\
             \"declaration_dimension_rows\":{dimension_rows},\
             \"delegated_limit_rows\":{},\"status\":\"pass\",\
             \"cleanup_status\":\"retained_by_policy\",\
             \"final_state\":\"every-budgeted-limit-refused-typed-and-recovered\"}}",
            AdmissionLimit::ALL.len(),
            AdmissionLimit::ALL.len() - dimension_rows,
        );
    }

    #[test]
    fn environment_debug_formatting_is_compact_o1_summary() {
        let mut env = Environment::new();
        for i in 0..500u64 {
            env = env
                .add_decl(axiom(&format!("DebugBench.ax_{i}")))
                .expect("admit axiom");
        }
        let rendered = format!("{env:?}");
        assert!(
            rendered.len() < 256,
            "Environment Debug must stay compact O(1), got {} bytes: {rendered}",
            rendered.len()
        );
        assert!(rendered.contains("constants: 500"), "{rendered}");
    }

    #[test]
    fn monotone_declaration_lineage_tracks_chains_and_rejects_sibling_forks() {
        let e0 = Environment::new();
        let e1 = e0.add_decl(axiom("Lineage.a")).unwrap();
        let e2 = e1.add_decl(axiom("Lineage.b")).unwrap();
        let e3 = e2.add_decl(axiom("Lineage.c")).unwrap();

        assert!(e1.is_declaration_extension_of(&e0));
        assert!(e2.is_declaration_extension_of(&e0));
        assert!(e3.is_declaration_extension_of(&e1));
        assert!(e3.preserves_journals_from(&e0));
        assert!(!e0.is_declaration_extension_of(&e1));

        // Sibling fork from e1: extends e0 and e1, NEVER extends e2 or e3!
        let fork_b = e1.add_decl(axiom("Lineage.other")).unwrap();
        assert!(fork_b.is_declaration_extension_of(&e0));
        assert!(fork_b.is_declaration_extension_of(&e1));
        assert!(fork_b.preserves_journals_from(&e1));
        assert!(!fork_b.is_declaration_extension_of(&e2));
        assert!(!e2.is_declaration_extension_of(&fork_b));
        assert!(!fork_b.preserves_journals_from(&e2));

        // Extension-only change invalidates preserves_journals_from while keeping lineage.
        let desc = ExtensionDescriptor {
            name: Name::from_components(["Lineage", "ext"]),
            merge: MergeSemantics::AppendOrdered,
            checkpoint: CheckpointSemantics::JournalSuffix,
            provenance: PayloadProvenance::Understood,
        };
        let e2_ext = e2.register_extension(desc).unwrap();
        assert!(e2_ext.is_declaration_extension_of(&e1));
        assert!(!e2_ext.preserves_journals_from(&e1));
        let e3_ext = e2_ext.add_decl(axiom("Lineage.d")).unwrap();
        assert!(e3_ext.preserves_journals_from(&e2_ext));

        // Independent rebuild from scratch does NOT compare as extension.
        let fresh = Environment::new().add_decl(axiom("Lineage.a")).unwrap();
        assert!(!fresh.is_declaration_extension_of(&e1));
        assert!(!e2.is_declaration_extension_of(&fresh));

        // Per-extension preservation ignores unrelated journals while rejecting
        // mutations to any watched journal.
        let watched = Name::from_components(["Lineage", "watched"]);
        let unrelated = Name::from_components(["Lineage", "unrelated"]);
        let watched_desc = ExtensionDescriptor {
            name: watched.clone(),
            merge: MergeSemantics::AppendOrdered,
            checkpoint: CheckpointSemantics::JournalSuffix,
            provenance: PayloadProvenance::Understood,
        };
        let unrelated_desc = ExtensionDescriptor {
            name: unrelated.clone(),
            merge: MergeSemantics::AppendOrdered,
            checkpoint: CheckpointSemantics::JournalSuffix,
            provenance: PayloadProvenance::Understood,
        };
        let base_ext = e2
            .register_extension(watched_desc)
            .unwrap()
            .register_extension(unrelated_desc)
            .unwrap();
        let with_unrelated = base_ext
            .push_extension_entry(&unrelated, b"noise".to_vec())
            .unwrap()
            .add_decl(axiom("Lineage.e"))
            .unwrap();
        assert!(!with_unrelated.preserves_journals_from(&base_ext));
        assert!(with_unrelated.preserves_extensions_from(&base_ext, &[&watched]));
        assert!(!with_unrelated.preserves_extensions_from(&base_ext, &[&unrelated]));
        let with_watched = with_unrelated
            .push_extension_entry(&watched, b"change".to_vec())
            .unwrap();
        assert!(!with_watched.preserves_extensions_from(&base_ext, &[&watched]));

        // Hidden-name absence check permits unrelated additions and trips when a
        // hidden name is later admitted or when lineage diverges.
        let hidden = BTreeSet::from([n("Lineage.secret")]);
        assert!(with_unrelated.hidden_names_still_absent(&base_ext, &hidden));
        let revealed = with_unrelated.add_decl(axiom("Lineage.secret")).unwrap();
        assert!(!revealed.hidden_names_still_absent(&base_ext, &hidden));
        assert!(!fork_b.hidden_names_still_absent(&base_ext, &hidden));
    }
}
