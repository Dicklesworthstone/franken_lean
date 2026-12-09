//! Resource-counted inference over checker-owned terms.
//!
//! This is the independent checker's typing dispatcher. It implements the
//! closed-term precondition, the leaf rules KR-100 through KR-105, iterative
//! KR-111 metadata transparency, worklist-driven KR-106 application inference,
//! stack-safe KR-107 lambda-telescope inference, and stack-safe KR-108 Forall
//! inference with checker-owned right-associated `imax`. Later rule families
//! are named by [`InferenceDeferred`] instead of being misreported as rejection.

mod proof_conversion;
pub(crate) use proof_conversion::{ProofConversionOutcome, proof_conversion_with};

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::defeq::{
    ArgumentMemo, DefEqBudget, DefEqDeferred, DefEqFault, DefEqMismatch, DefEqOutcome, DefEqSide,
    DefEqStop, QuickDefEqBudget, QuickDefEqStop, def_eq_before_typed_with,
    def_eq_before_typed_with_memo, def_eq_eager_with, untyped_preflight_budget,
};
use crate::environment::{ConstantEnvironment, ConstantKind, ConstantSafety, DefinitionSafety};
use crate::instantiate::{
    InstantiationFault, InstantiationOutcome, InstantiationRefusal,
    instantiate_term_parameters_from_level_roots_with,
};
use crate::term::{
    TermBudget, TermFacts, TermFault, TermInput, TermLimit, TermOutcome, TermStop,
    abstract_free_telescope_with, copy_compact_subterm_with,
    copy_compact_subterm_with_closed_origins, copy_subterm_with, inspect_nodes_with, inspect_with,
    instantiate_bound_telescope_with, open_bound_telescope_subterm_with_closed_origins,
    open_bound_telescope_with, substitute_bound_subterms_with,
    substitute_bound_telescope_subterms_with, substitute_free_with,
};
use crate::whnf::{
    FreeBinding, ProjectionRule, WhnfBudget, WhnfContext, WhnfFault, WhnfOutcome, WhnfRefusal,
    WhnfStop, whnf_with,
};
use crate::wire::{
    BinderStyle, ExprId, ExprNode, LevelId, LevelNode, MAX_BVAR_INDEX, NamePart, WireExpr,
    WireName, expression_owned_units, level_owned_units, name_owned_units, usize_units,
};

/// One checker-owned local declaration.
///
/// Assumptions have no value. Let declarations retain a value for the later
/// KR-109 and zeta paths, while KR-102 reads only the common type field.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocalDeclaration {
    name: WireName,
    type_: Arc<WireExpr>,
    value: Option<Arc<WireExpr>>,
}

impl LocalDeclaration {
    pub fn assumption(name: WireName, type_: WireExpr) -> LocalDeclaration {
        LocalDeclaration {
            name,
            type_: Arc::new(type_),
            value: None,
        }
    }

    pub(crate) fn assumption_shared(name: WireName, type_: Arc<WireExpr>) -> LocalDeclaration {
        LocalDeclaration {
            name,
            type_,
            value: None,
        }
    }

    pub fn definition(name: WireName, type_: WireExpr, value: WireExpr) -> LocalDeclaration {
        LocalDeclaration {
            name,
            type_: Arc::new(type_),
            value: Some(Arc::new(value)),
        }
    }

    pub(crate) fn definition_shared(
        name: WireName,
        type_: Arc<WireExpr>,
        value: Arc<WireExpr>,
    ) -> LocalDeclaration {
        LocalDeclaration {
            name,
            type_,
            value: Some(value),
        }
    }

    pub fn name(&self) -> &WireName {
        &self.name
    }

    pub fn type_(&self) -> &WireExpr {
        &self.type_
    }

    pub fn value(&self) -> Option<&WireExpr> {
        self.value.as_deref()
    }
}

/// Context construction is failure-atomic and never silently overwrites a row.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InferenceContextRefusal {
    DuplicateLocal {
        name: WireName,
        first: usize,
        second: usize,
    },
    DuplicateLevelParameter {
        name: WireName,
        first: usize,
        second: usize,
    },
    DuplicateProjectionRule {
        structure_name: WireName,
        first: usize,
        second: usize,
    },
}

/// Immutable local and constant lookup state for independent inference.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InferenceContext {
    locals: Arc<Vec<LocalDeclaration>>,
    local_indexes: Arc<BTreeMap<WireName, usize>>,
    /// Every local name and free variable occurring in any local's type or value,
    /// maintained incrementally so nested probes do not re-walk all local types.
    reserved_local_names: Arc<BTreeSet<WireName>>,
    level_parameters: Arc<Vec<WireName>>,
    level_parameter_set: Arc<BTreeSet<WireName>>,
    reduction: Arc<WhnfContext>,
}

fn collect_free_names_into(term: &WireExpr, set: &mut BTreeSet<WireName>) {
    for node in term.nodes() {
        if let ExprNode::Free { name } = node
            && !set.contains(name)
        {
            set.insert(name.clone());
        }
    }
}

fn collect_locals_reserved_names(locals: &[LocalDeclaration]) -> BTreeSet<WireName> {
    let mut names = BTreeSet::new();
    for local in locals {
        names.insert(local.name().clone());
        collect_free_names_into(local.type_(), &mut names);
        if let Some(value) = local.value() {
            collect_free_names_into(value, &mut names);
        }
    }
    names
}

impl InferenceContext {
    pub fn new(
        locals: Vec<LocalDeclaration>,
        level_parameters: Vec<WireName>,
        constants: ConstantEnvironment,
    ) -> Result<InferenceContext, InferenceContextRefusal> {
        Self::new_with_projection_rules(locals, level_parameters, Vec::new(), constants)
    }

    pub fn new_with_projection_rules(
        locals: Vec<LocalDeclaration>,
        level_parameters: Vec<WireName>,
        projection_rules: Vec<ProjectionRule>,
        constants: ConstantEnvironment,
    ) -> Result<InferenceContext, InferenceContextRefusal> {
        let mut local_indexes = BTreeMap::new();
        for (index, local) in locals.iter().enumerate() {
            if let Some(first) = local_indexes.insert(local.name().clone(), index) {
                return Err(InferenceContextRefusal::DuplicateLocal {
                    name: local.name().clone(),
                    first,
                    second: index,
                });
            }
        }

        let mut level_parameter_indexes = BTreeMap::new();
        let mut level_parameter_set = BTreeSet::new();
        for (index, parameter) in level_parameters.iter().enumerate() {
            if let Some(first) = level_parameter_indexes.insert(parameter.clone(), index) {
                return Err(InferenceContextRefusal::DuplicateLevelParameter {
                    name: parameter.clone(),
                    first,
                    second: index,
                });
            }
            level_parameter_set.insert(parameter.clone());
        }

        let mut projection_indexes = BTreeMap::new();
        for (index, rule) in projection_rules.iter().enumerate() {
            if let Some(first) = projection_indexes.insert(rule.structure_name().clone(), index) {
                return Err(InferenceContextRefusal::DuplicateProjectionRule {
                    structure_name: rule.structure_name().clone(),
                    first,
                    second: index,
                });
            }
        }

        let free_bindings = locals
            .iter()
            .filter_map(|local| {
                local
                    .value
                    .as_ref()
                    .map(|value| FreeBinding::from_shared(local.name().clone(), Arc::clone(value)))
            })
            .collect();
        let reduction = Arc::new(WhnfContext::new(free_bindings, projection_rules, constants));

        let reserved_local_names = Arc::new(collect_locals_reserved_names(&locals));
        Ok(InferenceContext {
            locals: Arc::new(locals),
            local_indexes: Arc::new(local_indexes),
            reserved_local_names,
            level_parameters: Arc::new(level_parameters),
            level_parameter_set: Arc::new(level_parameter_set),
            reduction,
        })
    }

    pub fn empty(constants: ConstantEnvironment) -> InferenceContext {
        InferenceContext {
            locals: Arc::new(Vec::new()),
            local_indexes: Arc::new(BTreeMap::new()),
            reserved_local_names: Arc::new(BTreeSet::new()),
            level_parameters: Arc::new(Vec::new()),
            level_parameter_set: Arc::new(BTreeSet::new()),
            reduction: Arc::new(WhnfContext::new(Vec::new(), Vec::new(), constants)),
        }
    }

    /// A context with no locals over `reduction`: exact for closed terms. For
    /// the KR-317 gate's typed conversion in WHNF, which has a reduction context
    /// but no local declarations. It declares no universe parameter: the typed
    /// conversion only infers, and universes are validated in checking mode.
    pub(crate) fn closed_over(reduction: &WhnfContext) -> InferenceContext {
        let mut reserved = BTreeSet::new();
        for binding in reduction.free_bindings() {
            reserved.insert(binding.name().clone());
            collect_free_names_into(binding.value(), &mut reserved);
        }
        InferenceContext {
            locals: Arc::new(Vec::new()),
            local_indexes: Arc::new(BTreeMap::new()),
            reserved_local_names: Arc::new(reserved),
            level_parameters: Arc::new(Vec::new()),
            level_parameter_set: Arc::new(BTreeSet::new()),
            reduction: Arc::new(reduction.clone()),
        }
    }

    #[inline]
    pub(crate) fn has_reserved_local_name(&self, name: &WireName) -> bool {
        self.reserved_local_names.contains(name)
    }

    /// This context for checking a declaration of safety `scope`; see
    /// [`WhnfContext::admitting`].
    pub fn admitting(mut self, scope: DefinitionSafety) -> InferenceContext {
        self.reduction = Arc::new(self.reduction.admitting(scope));
        self
    }

    pub fn scope(&self) -> DefinitionSafety {
        self.reduction.scope()
    }

    pub fn locals(&self) -> &[LocalDeclaration] {
        &self.locals
    }

    pub fn level_parameters(&self) -> &[WireName] {
        &self.level_parameters
    }

    pub fn constants(&self) -> &ConstantEnvironment {
        self.reduction.constants()
    }

    pub fn projection_rules(&self) -> &[ProjectionRule] {
        self.reduction.projection_rules()
    }

    fn local(&self, name: &WireName) -> Option<&LocalDeclaration> {
        self.local_indexes
            .get(name)
            .and_then(|index| self.locals.get(*index))
    }

    fn declares_level_parameter(&self, name: &WireName) -> bool {
        self.level_parameter_set.contains(name)
    }

    /// The reduction context this inference context reduces in.
    ///
    /// Public so that `admit`'s KR-972 sort check reduces in the **same** context
    /// the declared type was inferred in. The alternative — rebuilding a
    /// `WhnfContext` from the same inputs at the call site — is a second copy of
    /// this construction, free to drift from it the moment either grows a field.
    pub fn reduction(&self) -> &WhnfContext {
        &self.reduction
    }

    /// Extend this context with a fresh assumption (`value: None`) while
    /// sharing `self.reduction` (and therefore its `WhnfMemo`, `free_bindings`,
    /// `projection_rules`, `constants`, and `scope`) in `O(1)`, matching the
    /// pin's checker-lifetime `m_whnf` (`vendor/lean4-src/src/kernel/type_checker.cpp`)
    /// when opening binders in the typed conversion lane.
    pub(crate) fn push_assumption(
        &self,
        name: WireName,
        type_: WireExpr,
    ) -> Result<InferenceContext, InferenceContextRefusal> {
        if let Some(&first) = self.local_indexes.get(&name) {
            return Err(InferenceContextRefusal::DuplicateLocal {
                name,
                first,
                second: self.locals.len(),
            });
        }
        let second = self.locals.len();
        let mut reserved_local_names = Arc::clone(&self.reserved_local_names);
        if !reserved_local_names.contains(&name) {
            Arc::make_mut(&mut reserved_local_names).insert(name.clone());
        }
        for node in type_.nodes() {
            if let ExprNode::Free { name: free_name } = node
                && !reserved_local_names.contains(free_name)
            {
                Arc::make_mut(&mut reserved_local_names).insert(free_name.clone());
            }
        }
        let mut locals = (*self.locals).clone();
        locals.push(LocalDeclaration::assumption(name.clone(), type_));
        let mut local_indexes = (*self.local_indexes).clone();
        local_indexes.insert(name, second);
        Ok(InferenceContext {
            locals: Arc::new(locals),
            local_indexes: Arc::new(local_indexes),
            reserved_local_names,
            level_parameters: Arc::clone(&self.level_parameters),
            level_parameter_set: Arc::clone(&self.level_parameter_set),
            reduction: Arc::clone(&self.reduction),
        })
    }

    /// Build a scoped child context sharing an already-populated `WhnfContext`
    /// and incrementally maintained `reserved_local_names` so repeated
    /// `proof_conversion` calls do not re-walk all scoped `let` values.
    fn with_shared_reduction_and_reserved(
        &self,
        locals: Vec<LocalDeclaration>,
        reduction: Arc<WhnfContext>,
        reserved_local_names: Arc<BTreeSet<WireName>>,
    ) -> Result<InferenceContext, InferenceContextRefusal> {
        let mut local_indexes = BTreeMap::new();
        for (index, local) in locals.iter().enumerate() {
            if let Some(first) = local_indexes.insert(local.name().clone(), index) {
                return Err(InferenceContextRefusal::DuplicateLocal {
                    name: local.name().clone(),
                    first,
                    second: index,
                });
            }
        }
        Ok(InferenceContext {
            locals: Arc::new(locals),
            local_indexes: Arc::new(local_indexes),
            reserved_local_names,
            level_parameters: Arc::clone(&self.level_parameters),
            level_parameter_set: Arc::clone(&self.level_parameter_set),
            reduction,
        })
    }
}

/// `InferOnly` omits admission-only quarantine checks. Constant arity remains
/// exact in both modes.
///
/// `Checking` carries the safety the pin's type checker runs at
/// (`m_definition_safety`, vendored type_checker.cpp:120-127): a safe checker
/// refuses unsafe constants and partial definitions, a partial one refuses
/// unsafe constants only, and an unsafe one refuses neither.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InferenceMode {
    InferOnly,
    Checking {
        declaration_safety: DefinitionSafety,
    },
}

impl InferenceMode {
    const fn is_checking(self) -> bool {
        matches!(self, InferenceMode::Checking { .. })
    }

    const fn refuses_unsafe_references(self) -> bool {
        matches!(
            self,
            InferenceMode::Checking {
                declaration_safety: DefinitionSafety::Safe | DefinitionSafety::Partial
            }
        )
    }

    const fn refuses_partial_references(self) -> bool {
        matches!(
            self,
            InferenceMode::Checking {
                declaration_safety: DefinitionSafety::Safe
            }
        )
    }
}

/// Outer dispatcher bounds plus separately accounted term walks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InferenceBudget {
    pub max_steps: u64,
    pub max_level_nodes: u64,
    /// Node allowance for the memo of pending proof conversion obligations.
    pub max_proof_conversion_memo_nodes: usize,
    pub inspection: TermBudget,
    pub materialization: TermBudget,
    pub whnf: WhnfBudget,
    pub defeq: DefEqBudget,
}

impl InferenceBudget {
    pub const fn new(
        max_steps: u64,
        max_level_nodes: u64,
        inspection: TermBudget,
        materialization: TermBudget,
    ) -> InferenceBudget {
        let whnf = WhnfBudget::new(max_steps, max_steps, materialization);
        InferenceBudget {
            max_steps,
            max_level_nodes,
            max_proof_conversion_memo_nodes: 1 << 21,
            inspection,
            materialization,
            whnf,
            defeq: DefEqBudget::new(
                QuickDefEqBudget::new(max_steps, max_level_nodes),
                max_steps,
                max_steps,
                materialization.max_arena_nodes,
                materialization.max_output_units,
                whnf,
            ),
        }
    }

    pub const fn with_whnf(mut self, whnf: WhnfBudget) -> InferenceBudget {
        self.whnf = whnf;
        self
    }

    pub const fn with_defeq(mut self, defeq: DefEqBudget) -> InferenceBudget {
        self.defeq = defeq;
        self
    }

    pub const fn unlimited() -> InferenceBudget {
        InferenceBudget::new(
            u64::MAX,
            u64::MAX,
            TermBudget::unlimited(),
            TermBudget::unlimited(),
        )
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct InferenceProgress {
    pub steps: u64,
    pub level_nodes: u64,
    pub metadata_layers: u64,
    pub application_spine_nodes: u64,
    pub application_arguments: u64,
    pub whnf_queries: u64,
    pub defeq_queries: u64,
    pub eager_argument_checks: u64,
    pub reserved_free_names: u64,
    pub local_identity_candidates: u64,
    pub lambda_telescope_nodes: u64,
    pub lambda_binders: u64,
    pub lambda_domain_queries: u64,
    pub lambda_body_queries: u64,
    pub binder_sort_checks: u64,
    pub cheap_beta_steps: u64,
    pub forall_telescope_nodes: u64,
    pub forall_binders: u64,
    pub forall_domain_queries: u64,
    pub forall_body_queries: u64,
    pub forall_sort_checks: u64,
    pub forall_imax_nodes: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InferenceLimit {
    Steps,
    LevelNodes,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InferencePhase {
    Precondition,
    Metadata,
    Dispatch,
    UniverseValidation,
    LocalType,
    SortType,
    ConstantType,
    ApplicationTerm,
    ApplicationSpine,
    FunctionType,
    ApplicationDomain,
    ArgumentType,
    DomainComparison,
    Codomain,
    LocalIdentity,
    LambdaTelescope,
    LambdaDomain,
    BinderSort,
    LambdaBody,
    CheapBeta,
    PiAbstraction,
    ForallTelescope,
    ForallDomain,
    ForallDomainSort,
    ForallBody,
    ForallCodomainSort,
    ForallUniverse,
    LetTelescope,
    LetDeclaredType,
    LetDeclaredTypeSort,
    LetValue,
    LetValueComparison,
    LetBody,
    LetZeta,
    LiteralType,
    ProjectionScrutinee,
    ProjectionWhnf,
    ProjectionField,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InferenceSortSite {
    LambdaBinder { binder: usize },
    ForallBinder { binder: usize },
    ForallCodomain { binders: usize },
    LetBinder { binder: usize },
}

impl InferenceSortSite {
    const fn phase(self) -> InferencePhase {
        match self {
            InferenceSortSite::LambdaBinder { .. } => InferencePhase::BinderSort,
            InferenceSortSite::ForallBinder { .. } => InferencePhase::ForallDomainSort,
            InferenceSortSite::ForallCodomain { .. } => InferencePhase::ForallCodomainSort,
            InferenceSortSite::LetBinder { .. } => InferencePhase::LetDeclaredTypeSort,
        }
    }

    const fn at(self) -> usize {
        match self {
            InferenceSortSite::LambdaBinder { binder }
            | InferenceSortSite::ForallBinder { binder }
            | InferenceSortSite::LetBinder { binder } => binder,
            InferenceSortSite::ForallCodomain { binders } => binders,
        }
    }

    const fn is_forall(self) -> bool {
        matches!(
            self,
            InferenceSortSite::ForallBinder { .. } | InferenceSortSite::ForallCodomain { .. }
        )
    }

    const fn is_let(self) -> bool {
        matches!(self, InferenceSortSite::LetBinder { .. })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InferenceStop {
    Resource {
        limit: InferenceLimit,
        allowed: u64,
        observed: u64,
        phase: InferencePhase,
        at: usize,
        progress: InferenceProgress,
    },
    Cancelled {
        phase: InferencePhase,
        at: usize,
        polls: u64,
        progress: InferenceProgress,
    },
    Inspection {
        stop: TermStop,
        progress: InferenceProgress,
    },
    Materialization {
        phase: InferencePhase,
        stop: TermStop,
        progress: InferenceProgress,
    },
    Whnf {
        argument: usize,
        stop: Box<WhnfStop>,
        progress: InferenceProgress,
    },
    DefEq {
        argument: usize,
        stop: Box<DefEqStop>,
        progress: InferenceProgress,
    },
    SortWhnf {
        site: InferenceSortSite,
        stop: Box<WhnfStop>,
        progress: InferenceProgress,
    },
    /// KR-109: the let value / declared type conversion exhausted its budget or
    /// was cancelled. Separate from [`InferenceStop::DefEq`] because that one is
    /// keyed by an application argument ordinal, which a let has none of.
    LetValueDefEq {
        binder: usize,
        stop: Box<DefEqStop>,
        progress: InferenceProgress,
    },
}

impl InferenceStop {
    pub fn missing_theorem_body(&self) -> Option<&WireName> {
        match self {
            InferenceStop::Whnf { stop, .. } | InferenceStop::SortWhnf { stop, .. } => {
                stop.missing_theorem_body()
            }
            InferenceStop::DefEq { stop, .. } | InferenceStop::LetValueDefEq { stop, .. } => {
                stop.missing_theorem_body()
            }
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InferenceRefusal {
    ExpressionMetavariable,
    UnknownFreeVariable {
        name: WireName,
    },
    UnknownConstant {
        name: WireName,
    },
    ConstantUniverseArity {
        name: WireName,
        expected: usize,
        actual: usize,
    },
    UndeclaredUniverseParameter {
        name: WireName,
    },
    UniverseMetavariable {
        name: WireName,
    },
    UnsafeConstant {
        name: WireName,
    },
    PartialConstant {
        name: WireName,
    },
    FunctionExpected {
        argument: usize,
    },
    ApplicationTypeMismatch {
        argument: usize,
        mismatch: DefEqMismatch,
    },
    ReductionRefusal {
        argument: usize,
        refusal: WhnfRefusal,
    },
    ConversionRefusal {
        argument: usize,
        side: DefEqSide,
        refusal: WhnfRefusal,
    },
    SortExpected {
        site: InferenceSortSite,
    },
    SortReductionRefusal {
        site: InferenceSortSite,
        refusal: WhnfRefusal,
    },
    /// KR-112: no projection rule is registered for the named structure. The
    /// rules are CALLER-SUPPLIED through the reduction context, so their absence
    /// is untrusted input rather than an internal inconsistency.
    ProjectionRuleMissing {
        structure: WireName,
    },
    /// KR-112: the scrutinee's type did not reduce to an application of the
    /// structure the projection names.
    ProjectionStructureMismatch {
        expected: WireName,
    },
    /// KR-112: the projection rule names a constant that is not declared as a
    /// constructor. Caller-supplied metadata, so this is untrusted input.
    ProjectionConstructorKind {
        constructor: WireName,
    },
    /// KR-112: a projection from Prop would extract a non-propositional field.
    ProjectionFromProp {
        structure: WireName,
        field: usize,
    },
    /// A supplied rule named an existing constant that is not an inductive.
    ProjectionStructureKind {
        structure: WireName,
    },
    /// KR-112: the rule's parameter_count exceeds the arguments the scrutinee's
    /// type actually supplies, or the constructor telescope is shorter than the
    /// parameters plus the requested field.
    ProjectionArityExceeded {
        structure: WireName,
        needed: usize,
        available: usize,
    },
    /// KR-109: the let value's inferred type is not definitionally equal to the
    /// declared type. The binder ordinal is retained because a let telescope is
    /// flattened, so "which let" is not recoverable from the term root.
    LetValueTypeMismatch {
        binder: usize,
        mismatch: DefEqMismatch,
    },
    /// KR-109: reduction refused while comparing a let value against its
    /// declared type. Distinct from the mismatch above: nothing was decided.
    LetValueConversionRefusal {
        binder: usize,
        side: DefEqSide,
        refusal: WhnfRefusal,
    },
}

/// Rule families deliberately outside this child.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InferenceDeferred {
    ApplicationConversion {
        argument: usize,
        need: DefEqDeferred,
    },
    /// KR-109: the let value / declared type conversion could not be decided
    /// within the definitional-equality budget. Never a rejection.
    LetValueConversion { binder: usize, need: DefEqDeferred },
    // NatLiteral, StringLiteral and Projection were REMOVED here, not merely left
    // unconstructed. KR-110 and KR-112 implemented those rules and stopped
    // building the variants, but the enum went on advertising three rule families
    // as unimplemented -- a declared set that had quietly become a lie.
    // `no_rule_family_deferral_remains_reachable` matches this enum EXHAUSTIVELY,
    // so it failed to COMPILE until they were gone, and a future rule family
    // added as a deferral fails the same way rather than slipping in unnoticed.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InferenceFault {
    LooseBoundVariables {
        external_bound_span: u32,
    },
    MissingExpression {
        index: usize,
    },
    MissingLevel {
        index: usize,
    },
    ResidualMetadata {
        index: usize,
    },
    Inspection(TermFault),
    Materialization {
        phase: InferencePhase,
        fault: TermFault,
    },
    ConstantInstantiation {
        name: WireName,
        fault: InstantiationFault,
    },
    ConstantInstantiationRefusal {
        name: WireName,
        refusal: InstantiationRefusal,
    },
    Whnf {
        argument: usize,
        fault: WhnfFault,
    },
    /// KR-110: the one-node arena for a literal's type constant could not be
    /// allocated, or its root index did not construct. A unit variant so the
    /// fault costs no width in a type returned by value on the hot path.
    LiteralTypeAllocation,
    /// KR-109: an internal fault raised while comparing a let value against its
    /// declared type. Keyed by binder ordinal, not by argument ordinal.
    LetValueDefEq {
        binder: usize,
        fault: DefEqFault,
    },
    DefEq {
        argument: usize,
        fault: DefEqFault,
    },
    SortWhnf {
        site: InferenceSortSite,
        fault: WhnfFault,
    },
    FreshLocalIdentityExhausted,
    ScopedLocalCollision {
        name: WireName,
    },
    MissingScopedLocal {
        name: WireName,
    },
    MissingGeneratedArena {
        generation: usize,
    },
    RetainedSortExpected {
        position: usize,
    },
    ProjectionUniverse(crate::universe::UniverseError),
    EmptyWorklist,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InferenceResult {
    pub type_: WireExpr,
    pub progress: InferenceProgress,
}

/// A semantic refusal, a not-yet-implemented rule, and a resource stop are three
/// different outcomes. None is promoted to the other.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InferenceOutcome {
    Complete(InferenceResult),
    Refused {
        refusal: InferenceRefusal,
        progress: InferenceProgress,
    },
    Deferred {
        requirement: InferenceDeferred,
        progress: InferenceProgress,
    },
    Inconclusive(InferenceStop),
    InternalFault {
        fault: InferenceFault,
        progress: InferenceProgress,
    },
}

struct Control {
    budget: InferenceBudget,
    progress: InferenceProgress,
    polls: u64,
}

impl Control {
    fn new(budget: InferenceBudget) -> Control {
        Control {
            budget,
            progress: InferenceProgress::default(),
            polls: 0,
        }
    }

    fn poll(
        &mut self,
        cancelled: &mut dyn FnMut() -> bool,
        phase: InferencePhase,
        at: usize,
    ) -> Result<(), Box<InferenceStop>> {
        self.polls = self.polls.saturating_add(1);
        if cancelled() {
            return Err(Box::new(InferenceStop::Cancelled {
                phase,
                at,
                polls: self.polls,
                progress: self.progress,
            }));
        }
        Ok(())
    }

    fn step(
        &mut self,
        cancelled: &mut dyn FnMut() -> bool,
        phase: InferencePhase,
        at: usize,
    ) -> Result<(), Box<InferenceStop>> {
        self.poll(cancelled, phase, at)?;
        let observed = self.progress.steps.saturating_add(1);
        if observed > self.budget.max_steps {
            return Err(Box::new(InferenceStop::Resource {
                limit: InferenceLimit::Steps,
                allowed: self.budget.max_steps,
                observed,
                phase,
                at,
                progress: self.progress,
            }));
        }
        self.progress.steps = observed;
        Ok(())
    }

    fn level_node(&mut self, at: usize) -> Result<(), Box<InferenceStop>> {
        let observed = self.progress.level_nodes.saturating_add(1);
        if observed > self.budget.max_level_nodes {
            return Err(Box::new(InferenceStop::Resource {
                limit: InferenceLimit::LevelNodes,
                allowed: self.budget.max_level_nodes,
                observed,
                phase: InferencePhase::UniverseValidation,
                at,
                progress: self.progress,
            }));
        }
        self.progress.level_nodes = observed;
        Ok(())
    }
}

enum LeafHalt {
    Refused(InferenceRefusal),
    Deferred(InferenceDeferred),
    Stop(Box<InferenceStop>),
    Fault(InferenceFault),
}

impl LeafHalt {
    fn stop(stop: impl Into<Box<InferenceStop>>) -> LeafHalt {
        LeafHalt::Stop(stop.into())
    }
}

fn finish(result: Result<WireExpr, LeafHalt>, progress: InferenceProgress) -> InferenceOutcome {
    match result {
        Ok(type_) => InferenceOutcome::Complete(InferenceResult { type_, progress }),
        Err(LeafHalt::Refused(refusal)) => InferenceOutcome::Refused { refusal, progress },
        Err(LeafHalt::Deferred(requirement)) => InferenceOutcome::Deferred {
            requirement,
            progress,
        },
        Err(LeafHalt::Stop(stop)) => InferenceOutcome::Inconclusive(*stop),
        Err(LeafHalt::Fault(fault)) => InferenceOutcome::InternalFault { fault, progress },
    }
}

fn validate_level_roots(
    term: &WireExpr,
    roots: &[LevelId],
    context: &InferenceContext,
    control: &mut Control,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<(), LeafHalt> {
    let mut visited = BTreeSet::new();
    for root in roots {
        let mut stack = vec![*root];
        while let Some(id) = stack.pop() {
            if visited.contains(&id.index()) {
                continue;
            }
            control
                .step(cancelled, InferencePhase::UniverseValidation, id.index())
                .map_err(LeafHalt::stop)?;
            control.level_node(id.index()).map_err(LeafHalt::stop)?;
            visited.insert(id.index());
            let node = term
                .level(id)
                .ok_or(LeafHalt::Fault(InferenceFault::MissingLevel {
                    index: id.index(),
                }))?;
            match node {
                LevelNode::Zero => {}
                LevelNode::Succ(child) => stack.push(*child),
                LevelNode::Max(left, right) | LevelNode::IMax(left, right) => {
                    stack.push(*right);
                    stack.push(*left);
                }
                LevelNode::Parameter(name) => {
                    if !context.declares_level_parameter(name) {
                        return Err(LeafHalt::Refused(
                            InferenceRefusal::UndeclaredUniverseParameter { name: name.clone() },
                        ));
                    }
                }
                LevelNode::Meta(name) => {
                    return Err(LeafHalt::Refused(InferenceRefusal::UniverseMetavariable {
                        name: name.clone(),
                    }));
                }
            }
        }
    }
    Ok(())
}

enum MaterializeHalt {
    Stop(TermStop),
    Fault(TermFault),
}

struct MaterializationControl<'a> {
    budget: TermBudget,
    steps: u64,
    output_units: u64,
    polls: u64,
    cancelled: &'a mut dyn FnMut() -> bool,
}

impl<'a> MaterializationControl<'a> {
    fn new(
        budget: TermBudget,
        cancelled: &'a mut dyn FnMut() -> bool,
    ) -> MaterializationControl<'a> {
        MaterializationControl {
            budget,
            steps: 0,
            output_units: 0,
            polls: 0,
            cancelled,
        }
    }

    fn poll(&mut self, at: usize) -> Result<(), MaterializeHalt> {
        self.polls = self.polls.saturating_add(1);
        if (self.cancelled)() {
            return Err(MaterializeHalt::Stop(TermStop::Cancelled {
                at,
                polls: self.polls,
                completed_steps: self.steps,
            }));
        }
        Ok(())
    }

    fn step(&mut self, at: usize) -> Result<(), MaterializeHalt> {
        self.poll(at)?;
        let observed = self.steps.saturating_add(1);
        if observed > self.budget.max_steps {
            return Err(MaterializeHalt::Stop(TermStop::Resource {
                limit: TermLimit::Steps,
                allowed: self.budget.max_steps,
                observed,
                at,
                completed_steps: self.steps,
            }));
        }
        self.steps = observed;
        Ok(())
    }

    fn output(&mut self, units: u64, at: usize) -> Result<(), MaterializeHalt> {
        self.poll(at)?;
        let observed = self.output_units.saturating_add(units);
        if observed > self.budget.max_output_units {
            return Err(MaterializeHalt::Stop(TermStop::Resource {
                limit: TermLimit::OutputUnits,
                allowed: self.budget.max_output_units,
                observed,
                at,
                completed_steps: self.steps,
            }));
        }
        self.output_units = observed;
        Ok(())
    }

    fn arena_node(&self, observed: u64, at: usize) -> Result<(), MaterializeHalt> {
        let allowed = self.budget.max_arena_nodes.min(u64::from(u32::MAX));
        if observed > allowed {
            return Err(MaterializeHalt::Stop(TermStop::Resource {
                limit: TermLimit::ArenaNodes,
                allowed,
                observed,
                at,
                completed_steps: self.steps,
            }));
        }
        Ok(())
    }
}

fn validate_materialized_level_child(
    levels: &[LevelNode],
    parent: usize,
    child: LevelId,
) -> Result<(), MaterializeHalt> {
    if child.index() >= parent {
        return Err(MaterializeHalt::Fault(
            TermFault::NonBackwardLevelReference {
                input: TermInput::Subject,
                parent,
                child: child.index(),
            },
        ));
    }
    if levels.get(child.index()).is_none() {
        return Err(MaterializeHalt::Fault(TermFault::MissingLevel {
            input: TermInput::Subject,
            index: child.index(),
        }));
    }
    Ok(())
}

fn materialize_sort_successor(
    term: &WireExpr,
    source: LevelId,
    budget: TermBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> TermOutcome<WireExpr> {
    let mut control = MaterializationControl::new(budget, cancelled);
    if term.level(source).is_none() {
        return TermOutcome::InternalFault(TermFault::MissingLevel {
            input: TermInput::Subject,
            index: source.index(),
        });
    }

    let mut levels = Vec::new();
    for (index, node) in term.levels().iter().enumerate() {
        if let Err(halt) = control.step(index) {
            return materialize_halted(halt);
        }
        let children = match node {
            LevelNode::Succ(child) => [Some(*child), None],
            LevelNode::Max(left, right) | LevelNode::IMax(left, right) => {
                [Some(*left), Some(*right)]
            }
            LevelNode::Zero | LevelNode::Parameter(_) | LevelNode::Meta(_) => [None, None],
        };
        for child in children.into_iter().flatten() {
            if let Err(halt) = validate_materialized_level_child(term.levels(), index, child) {
                return materialize_halted(halt);
            }
        }
        if let Err(halt) = control.output(level_owned_units(node), index) {
            return materialize_halted(halt);
        }
        let observed = usize_units(levels.len()).saturating_add(1);
        if let Err(halt) = control.arena_node(observed, index) {
            return materialize_halted(halt);
        }
        levels.push(node.clone());
    }

    let successor_at = levels.len();
    if let Err(halt) = control.step(successor_at) {
        return materialize_halted(halt);
    }
    let successor_node = LevelNode::Succ(source);
    if let Err(halt) = control.output(level_owned_units(&successor_node), successor_at) {
        return materialize_halted(halt);
    }
    let level_observed = usize_units(levels.len()).saturating_add(1);
    if let Err(halt) = control.arena_node(level_observed, successor_at) {
        return materialize_halted(halt);
    }
    let Some(successor) = LevelId::from_index(levels.len()) else {
        return TermOutcome::Inconclusive(TermStop::Resource {
            limit: TermLimit::ArenaNodes,
            allowed: u64::from(u32::MAX),
            observed: level_observed,
            at: successor_at,
            completed_steps: control.steps,
        });
    };
    levels.push(successor_node);

    let expression_at = levels.len();
    if let Err(halt) = control.step(expression_at) {
        return materialize_halted(halt);
    }
    let root_node = ExprNode::Sort { level: successor };
    if let Err(halt) = control.output(expression_owned_units(&root_node), expression_at) {
        return materialize_halted(halt);
    }
    let expression_observed = usize_units(levels.len()).saturating_add(1);
    if let Err(halt) = control.arena_node(expression_observed, expression_at) {
        return materialize_halted(halt);
    }
    let Some(root) = ExprId::from_index(0) else {
        return TermOutcome::Inconclusive(TermStop::Resource {
            limit: TermLimit::ArenaNodes,
            allowed: u64::from(u32::MAX),
            observed: 1,
            at: expression_at,
            completed_steps: control.steps,
        });
    };
    TermOutcome::Complete(WireExpr::from_parts(vec![root_node], levels, root))
}

fn materialize_halted(halt: MaterializeHalt) -> TermOutcome<WireExpr> {
    match halt {
        MaterializeHalt::Stop(stop) => TermOutcome::Inconclusive(stop),
        MaterializeHalt::Fault(fault) => TermOutcome::InternalFault(fault),
    }
}

fn map_materialization<T>(
    outcome: TermOutcome<T>,
    phase: InferencePhase,
    progress: InferenceProgress,
) -> Result<T, LeafHalt> {
    match outcome {
        TermOutcome::Complete(value) => Ok(value),
        TermOutcome::Inconclusive(stop) => Err(LeafHalt::stop(InferenceStop::Materialization {
            phase,
            stop,
            progress,
        })),
        TermOutcome::InternalFault(fault) => {
            Err(LeafHalt::Fault(InferenceFault::Materialization {
                phase,
                fault,
            }))
        }
    }
}

fn map_assembly<T>(
    result: Result<T, MaterializeHalt>,
    phase: InferencePhase,
    progress: InferenceProgress,
) -> Result<T, LeafHalt> {
    match result {
        Ok(value) => Ok(value),
        Err(MaterializeHalt::Stop(stop)) => Err(LeafHalt::stop(InferenceStop::Materialization {
            phase,
            stop,
            progress,
        })),
        Err(MaterializeHalt::Fault(fault)) => {
            Err(LeafHalt::Fault(InferenceFault::Materialization {
                phase,
                fault,
            }))
        }
    }
}

fn materialize_free(
    name: &WireName,
    budget: TermBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> TermOutcome<WireExpr> {
    let mut control = MaterializationControl::new(budget, cancelled);
    if let Err(halt) = control.step(0) {
        return materialize_halted(halt);
    }
    let output_units = 1u64.saturating_add(name_owned_units(name));
    if let Err(halt) = control.output(output_units, 0) {
        return materialize_halted(halt);
    }
    if let Err(halt) = control.arena_node(1, 0) {
        return materialize_halted(halt);
    }
    let Some(root) = ExprId::from_index(0) else {
        return TermOutcome::Inconclusive(TermStop::Resource {
            limit: TermLimit::ArenaNodes,
            allowed: budget.max_arena_nodes.min(u64::from(u32::MAX)),
            observed: 1,
            at: 0,
            completed_steps: control.steps,
        });
    };
    TermOutcome::Complete(WireExpr::from_parts(
        vec![ExprNode::Free { name: name.clone() }],
        Vec::new(),
        root,
    ))
}

struct ArenaAssembler<'a> {
    control: MaterializationControl<'a>,
    nodes: Vec<ExprNode>,
    levels: Vec<LevelNode>,
}

impl<'a> ArenaAssembler<'a> {
    fn new(budget: TermBudget, cancelled: &'a mut dyn FnMut() -> bool) -> ArenaAssembler<'a> {
        ArenaAssembler {
            control: MaterializationControl::new(budget, cancelled),
            nodes: Vec::new(),
            levels: Vec::new(),
        }
    }

    fn total_nodes(&self, additional: u64) -> u64 {
        usize_units(self.levels.len())
            .saturating_add(usize_units(self.nodes.len()))
            .saturating_add(additional)
    }

    fn mapped_level(
        source: &WireExpr,
        parent: usize,
        child: LevelId,
        offset: usize,
        at: usize,
        control: &MaterializationControl<'_>,
    ) -> Result<LevelId, MaterializeHalt> {
        if child.index() >= parent {
            return Err(MaterializeHalt::Fault(
                TermFault::NonBackwardLevelReference {
                    input: TermInput::Subject,
                    parent,
                    child: child.index(),
                },
            ));
        }
        if source.level(child).is_none() {
            return Err(MaterializeHalt::Fault(TermFault::MissingLevel {
                input: TermInput::Subject,
                index: child.index(),
            }));
        }
        let mapped = offset.saturating_add(child.index());
        LevelId::from_index(mapped).ok_or_else(|| {
            MaterializeHalt::Stop(TermStop::Resource {
                limit: TermLimit::ArenaNodes,
                allowed: control.budget.max_arena_nodes.min(u64::from(u32::MAX)),
                observed: usize_units(mapped).saturating_add(1),
                at,
                completed_steps: control.steps,
            })
        })
    }

    fn mapped_level_root(
        source: &WireExpr,
        child: LevelId,
        offset: usize,
        at: usize,
        control: &MaterializationControl<'_>,
    ) -> Result<LevelId, MaterializeHalt> {
        if source.level(child).is_none() {
            return Err(MaterializeHalt::Fault(TermFault::MissingLevel {
                input: TermInput::Subject,
                index: child.index(),
            }));
        }
        let mapped = offset.saturating_add(child.index());
        LevelId::from_index(mapped).ok_or_else(|| {
            MaterializeHalt::Stop(TermStop::Resource {
                limit: TermLimit::ArenaNodes,
                allowed: control.budget.max_arena_nodes.min(u64::from(u32::MAX)),
                observed: usize_units(mapped).saturating_add(1),
                at,
                completed_steps: control.steps,
            })
        })
    }

    fn mapped_expression(
        source: &WireExpr,
        parent: usize,
        child: ExprId,
        offset: usize,
        at: usize,
        control: &MaterializationControl<'_>,
    ) -> Result<ExprId, MaterializeHalt> {
        if child.index() >= parent {
            return Err(MaterializeHalt::Fault(
                TermFault::NonBackwardExpressionReference {
                    input: TermInput::Subject,
                    parent,
                    child: child.index(),
                },
            ));
        }
        if source.node(child).is_none() {
            return Err(MaterializeHalt::Fault(TermFault::MissingExpression {
                input: TermInput::Subject,
                index: child.index(),
            }));
        }
        let mapped = offset.saturating_add(child.index());
        ExprId::from_index(mapped).ok_or_else(|| {
            MaterializeHalt::Stop(TermStop::Resource {
                limit: TermLimit::ArenaNodes,
                allowed: control.budget.max_arena_nodes.min(u64::from(u32::MAX)),
                observed: usize_units(mapped).saturating_add(1),
                at,
                completed_steps: control.steps,
            })
        })
    }

    fn append_levels(&mut self, source: &WireExpr) -> Result<usize, MaterializeHalt> {
        let level_offset = self.levels.len();
        for (index, node) in source.levels().iter().enumerate() {
            let at = self.levels.len();
            self.control.step(at)?;
            self.control.output(level_owned_units(node), at)?;
            let mapped = match node {
                LevelNode::Zero => LevelNode::Zero,
                LevelNode::Succ(child) => LevelNode::Succ(Self::mapped_level(
                    source,
                    index,
                    *child,
                    level_offset,
                    at,
                    &self.control,
                )?),
                LevelNode::Max(left, right) => LevelNode::Max(
                    Self::mapped_level(source, index, *left, level_offset, at, &self.control)?,
                    Self::mapped_level(source, index, *right, level_offset, at, &self.control)?,
                ),
                LevelNode::IMax(left, right) => LevelNode::IMax(
                    Self::mapped_level(source, index, *left, level_offset, at, &self.control)?,
                    Self::mapped_level(source, index, *right, level_offset, at, &self.control)?,
                ),
                LevelNode::Parameter(name) => LevelNode::Parameter(name.clone()),
                LevelNode::Meta(name) => LevelNode::Meta(name.clone()),
            };
            self.control.arena_node(self.total_nodes(1), at)?;
            if LevelId::from_index(self.levels.len()).is_none() {
                return Err(MaterializeHalt::Stop(TermStop::Resource {
                    limit: TermLimit::ArenaNodes,
                    allowed: self.control.budget.max_arena_nodes.min(u64::from(u32::MAX)),
                    observed: self.total_nodes(1),
                    at,
                    completed_steps: self.control.steps,
                }));
            }
            self.levels.push(mapped);
        }
        Ok(level_offset)
    }

    fn append_level_root(
        &mut self,
        source: &WireExpr,
        root: LevelId,
    ) -> Result<LevelId, MaterializeHalt> {
        let level_offset = self.append_levels(source)?;
        Self::mapped_level_root(source, root, level_offset, self.levels.len(), &self.control)
    }

    fn append(&mut self, source: &WireExpr) -> Result<ExprId, MaterializeHalt> {
        let level_offset = self.append_levels(source)?;
        let expression_offset = self.nodes.len();
        for (index, node) in source.nodes().iter().enumerate() {
            let at = self.nodes.len();
            self.control.step(at)?;
            self.control.output(expression_owned_units(node), at)?;
            let map_expression = |child| {
                Self::mapped_expression(source, index, child, expression_offset, at, &self.control)
            };
            let map_level =
                |level| Self::mapped_level_root(source, level, level_offset, at, &self.control);
            let mapped = match node {
                ExprNode::Bound { index } => ExprNode::Bound { index: *index },
                ExprNode::Free { name } => ExprNode::Free { name: name.clone() },
                ExprNode::Meta { name } => ExprNode::Meta { name: name.clone() },
                ExprNode::Sort { level } => ExprNode::Sort {
                    level: map_level(*level)?,
                },
                ExprNode::Constant { name, levels } => ExprNode::Constant {
                    name: name.clone(),
                    levels: levels
                        .iter()
                        .map(|level| map_level(*level))
                        .collect::<Result<crate::wire::SmallLevels, _>>()?,
                },
                ExprNode::Apply { function, argument } => ExprNode::Apply {
                    function: map_expression(*function)?,
                    argument: map_expression(*argument)?,
                },
                ExprNode::Lambda {
                    binder_name,
                    binder_type,
                    body,
                    style,
                } => ExprNode::Lambda {
                    binder_name: binder_name.clone(),
                    binder_type: map_expression(*binder_type)?,
                    body: map_expression(*body)?,
                    style: *style,
                },
                ExprNode::Forall {
                    binder_name,
                    binder_type,
                    body,
                    style,
                } => ExprNode::Forall {
                    binder_name: binder_name.clone(),
                    binder_type: map_expression(*binder_type)?,
                    body: map_expression(*body)?,
                    style: *style,
                },
                ExprNode::Let {
                    declaration_name,
                    type_,
                    value,
                    body,
                    non_dependent,
                } => ExprNode::Let {
                    declaration_name: declaration_name.clone(),
                    type_: map_expression(*type_)?,
                    value: map_expression(*value)?,
                    body: map_expression(*body)?,
                    non_dependent: *non_dependent,
                },
                ExprNode::NatLiteral { limbs_le } => ExprNode::NatLiteral {
                    limbs_le: limbs_le.clone(),
                },
                ExprNode::StringLiteral(text) => ExprNode::StringLiteral(text.clone()),
                ExprNode::Metadata {
                    entries,
                    expression,
                } => ExprNode::Metadata {
                    entries: entries.clone(),
                    expression: map_expression(*expression)?,
                },
                ExprNode::Projection {
                    structure_name,
                    index,
                    expression,
                } => ExprNode::Projection {
                    structure_name: structure_name.clone(),
                    index: *index,
                    expression: map_expression(*expression)?,
                },
            };
            self.control.arena_node(self.total_nodes(1), at)?;
            if ExprId::from_index(self.nodes.len()).is_none() {
                return Err(MaterializeHalt::Stop(TermStop::Resource {
                    limit: TermLimit::ArenaNodes,
                    allowed: self.control.budget.max_arena_nodes.min(u64::from(u32::MAX)),
                    observed: self.total_nodes(1),
                    at,
                    completed_steps: self.control.steps,
                }));
            }
            self.nodes.push(mapped);
        }

        if source.node(source.root()).is_none() {
            return Err(MaterializeHalt::Fault(TermFault::MissingExpression {
                input: TermInput::Subject,
                index: source.root().index(),
            }));
        }
        let mapped_root = expression_offset.saturating_add(source.root().index());
        ExprId::from_index(mapped_root).ok_or_else(|| {
            MaterializeHalt::Stop(TermStop::Resource {
                limit: TermLimit::ArenaNodes,
                allowed: self.control.budget.max_arena_nodes.min(u64::from(u32::MAX)),
                observed: usize_units(mapped_root).saturating_add(1),
                at: mapped_root,
                completed_steps: self.control.steps,
            })
        })
    }

    fn push_level(&mut self, node: LevelNode) -> Result<LevelId, MaterializeHalt> {
        let at = self.levels.len();
        self.control.step(at)?;
        self.control.output(level_owned_units(&node), at)?;
        let children = match &node {
            LevelNode::Succ(child) => [Some(*child), None],
            LevelNode::Max(left, right) | LevelNode::IMax(left, right) => {
                [Some(*left), Some(*right)]
            }
            LevelNode::Zero | LevelNode::Parameter(_) | LevelNode::Meta(_) => [None, None],
        };
        for child in children.into_iter().flatten() {
            validate_materialized_level_child(&self.levels, at, child)?;
        }
        self.control.arena_node(self.total_nodes(1), at)?;
        let id = LevelId::from_index(self.levels.len()).ok_or_else(|| {
            MaterializeHalt::Stop(TermStop::Resource {
                limit: TermLimit::ArenaNodes,
                allowed: self.control.budget.max_arena_nodes.min(u64::from(u32::MAX)),
                observed: self.total_nodes(1),
                at,
                completed_steps: self.control.steps,
            })
        })?;
        self.levels.push(node);
        Ok(id)
    }

    fn push_sort(&mut self, level: LevelId) -> Result<ExprId, MaterializeHalt> {
        if self.levels.get(level.index()).is_none() {
            return Err(MaterializeHalt::Fault(TermFault::MissingLevel {
                input: TermInput::Subject,
                index: level.index(),
            }));
        }
        let at = self.nodes.len();
        let node = ExprNode::Sort { level };
        self.control.step(at)?;
        self.control.output(expression_owned_units(&node), at)?;
        self.control.arena_node(self.total_nodes(1), at)?;
        let id = ExprId::from_index(self.nodes.len()).ok_or_else(|| {
            MaterializeHalt::Stop(TermStop::Resource {
                limit: TermLimit::ArenaNodes,
                allowed: self.control.budget.max_arena_nodes.min(u64::from(u32::MAX)),
                observed: self.total_nodes(1),
                at,
                completed_steps: self.control.steps,
            })
        })?;
        self.nodes.push(node);
        Ok(id)
    }

    fn push_apply(
        &mut self,
        function: ExprId,
        argument: ExprId,
    ) -> Result<ExprId, MaterializeHalt> {
        let at = self.nodes.len();
        self.control.step(at)?;
        self.control.output(1, at)?;
        self.control.arena_node(self.total_nodes(1), at)?;
        let id = ExprId::from_index(self.nodes.len()).ok_or_else(|| {
            MaterializeHalt::Stop(TermStop::Resource {
                limit: TermLimit::ArenaNodes,
                allowed: self.control.budget.max_arena_nodes.min(u64::from(u32::MAX)),
                observed: self.total_nodes(1),
                at,
                completed_steps: self.control.steps,
            })
        })?;
        self.nodes.push(ExprNode::Apply { function, argument });
        Ok(id)
    }

    /// KR-112: the assembler had no projection constructor; this is its only
    /// caller. Added rather than open-coding an arena, so the node-budget
    /// accounting stays in one place.
    fn push_projection(
        &mut self,
        structure_name: &WireName,
        index: u64,
        expression: ExprId,
    ) -> Result<ExprId, MaterializeHalt> {
        let at = self.nodes.len();
        self.control.step(at)?;
        self.control
            .output(1u64.saturating_add(name_owned_units(structure_name)), at)?;
        self.control.arena_node(self.total_nodes(1), at)?;
        let id = ExprId::from_index(self.nodes.len()).ok_or_else(|| {
            MaterializeHalt::Stop(TermStop::Resource {
                limit: TermLimit::ArenaNodes,
                allowed: self.control.budget.max_arena_nodes.min(u64::from(u32::MAX)),
                observed: self.total_nodes(1),
                at,
                completed_steps: self.control.steps,
            })
        })?;
        self.nodes.push(ExprNode::Projection {
            structure_name: structure_name.clone(),
            index,
            expression,
        });
        Ok(id)
    }

    fn push_forall(
        &mut self,
        binder_name: &WireName,
        style: BinderStyle,
        binder_type: ExprId,
        body: ExprId,
    ) -> Result<ExprId, MaterializeHalt> {
        let at = self.nodes.len();
        self.control.step(at)?;
        self.control
            .output(1u64.saturating_add(name_owned_units(binder_name)), at)?;
        self.control.arena_node(self.total_nodes(1), at)?;
        let id = ExprId::from_index(self.nodes.len()).ok_or_else(|| {
            MaterializeHalt::Stop(TermStop::Resource {
                limit: TermLimit::ArenaNodes,
                allowed: self.control.budget.max_arena_nodes.min(u64::from(u32::MAX)),
                observed: self.total_nodes(1),
                at,
                completed_steps: self.control.steps,
            })
        })?;
        self.nodes.push(ExprNode::Forall {
            binder_name: binder_name.clone(),
            binder_type,
            body,
            style,
        });
        Ok(id)
    }

    fn finish(self, root: ExprId) -> WireExpr {
        WireExpr::from_parts(self.nodes, self.levels, root)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum ArenaSource {
    Input,
    Generated(usize),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct TermReference {
    source: ArenaSource,
    root: ExprId,
}

struct TelescopeBinderSource {
    display_name: WireName,
    style: BinderStyle,
    domain: TermReference,
}

struct TelescopeBinder {
    display_name: WireName,
    style: BinderStyle,
    local_name: WireName,
    local_reference: TermReference,
    domain: Arc<WireExpr>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TelescopeKind {
    Lambda,
    Forall,
}

/// KR-109: one `let` binder as it appears in the source term.
///
/// The source's display name is deliberately NOT retained. A let is transparent
/// to typing, so the completed type mentions the VALUE and never a binder, and a
/// field nothing reads is a place for a future reader to assume a guarantee that
/// is not made.
struct LetBinderSource {
    declared_type: TermReference,
    value: TermReference,
}

/// KR-109: one `let` binder after its declared type and value have been
/// materialized under the binders to its left.
///
/// `value` is the zeta replacement: the completed body type has this term
/// substituted for `local_name`, which is what makes a let transparent to
/// typing rather than abstracted over like a lambda.
struct LetBinder {
    local_name: WireName,
    local_reference: TermReference,
    declared_type: Arc<WireExpr>,
    value: Arc<WireExpr>,
}

/// KR-109: the flattened let telescope.
///
/// **This rule deliberately adds NO `InferenceProgress` counters**, unlike
/// KR-107 and KR-108 which each carry several. `InferenceProgress` is returned
/// by value through the whole inference path, and eight KR-109 counters took it
/// from 176 to 240 bytes and overflowed the 64 KiB stack the deep-telescope
/// cells run on — in a *forall* test this rule does not touch. The KR-109 cells
/// assert the SEMANTICS instead (the value reaching the type, the internal local
/// not surviving, each nonanswer in its own class), which is what the rule
/// actually claims. `crates/fln-checker/tests/size_probe.rs` holds the ceiling
/// so the next counter fails there rather than in an unrelated rule.
///
/// Nested and sequential lets are collected onto the heap exactly as the lambda
/// and forall telescopes are, because let depth is attacker-controlled and a
/// recursive host traversal over it is the defect the covenant forbids.
struct LetState {
    sources: Vec<LetBinderSource>,
    body: TermReference,
    binders: Vec<LetBinder>,
    next: usize,
    gen_mark: usize,
    /// The binder currently being checked.
    ///
    /// This lives INSIDE the boxed state rather than in the continuation on
    /// purpose. Carrying it in the `Continuation` variants grew that enum enough
    /// to push `fifty_thousand_binder_forall_telescope_fits_a_64k_stack` — a rule
    /// this slice does not touch — into a stack overflow, because the covenant's
    /// 64 KiB budget leaves no headroom for a wider frame in the dispatch path.
    /// Measured: that test passes at HEAD and overflowed with the payload inline.
    pending: Option<LetPending>,
}

/// KR-112: a projection awaiting its scrutinee's inferred type.
///
/// Boxed in the continuation for the reason `LetState` records: `run` is one
/// frame on a 64 KiB budget shared by every rule.
struct ProjectionState {
    structure_name: WireName,
    index: u64,
    scrutinee: TermReference,
}

/// The checked structure and constructor telescope, ready to peel once the
/// scrutinee type's sort determines whether Prop elimination is restricted.
struct ProjectionTelescope {
    state: ProjectionState,
    constructor_type: WireExpr,
    parameters: usize,
    arguments: Vec<ExprId>,
    reduced_reference: TermReference,
}

/// Sort queries for the fields used by a projection from a proposition. The
/// requested field is last, after any earlier field needed by the telescope.
struct ProjectionChecks {
    structure: WireName,
    enclosing_mode: InferenceMode,
    domains: std::vec::IntoIter<(usize, TermReference)>,
    result: WireExpr,
}

/// KR-109: the in-flight binder's materialized parts.
struct LetPending {
    declared_type: Arc<WireExpr>,
    value: Arc<WireExpr>,
    value_origins: Vec<Option<TermReference>>,
    local_name: WireName,
    local_reference: TermReference,
}

struct TelescopeState {
    kind: TelescopeKind,
    sources: Vec<TelescopeBinderSource>,
    body: TermReference,
    binders: Vec<TelescopeBinder>,
    domain_sorts: Vec<WireExpr>,
    next: usize,
    gen_mark: usize,
}

enum Dispatch {
    Type(WireExpr),
    Application {
        head: TermReference,
        arguments: Vec<TermReference>,
    },
    Lambda {
        binders: Vec<TelescopeBinderSource>,
        body: TermReference,
    },
    Forall {
        binders: Vec<TelescopeBinderSource>,
        body: TermReference,
    },
    Let {
        binders: Vec<LetBinderSource>,
        body: TermReference,
    },
    Projection {
        state: Box<ProjectionState>,
    },
}

enum Continuation {
    /// The reference beneath has just been inferred: remember its type, so
    /// another occurrence of the same subterm is not inferred again.
    Record {
        reference: TermReference,
        steps_before: u64,
    },
    ApplicationHead {
        arguments: Vec<TermReference>,
    },
    ApplicationArgument {
        arguments: Vec<TermReference>,
        index: usize,
        function: FunctionState,
        domain: WireExpr,
        argument: TermReference,
        conversion: ConversionMode,
    },
    TelescopeDomain {
        state: Box<TelescopeState>,
        domain: Arc<WireExpr>,
        local_name: WireName,
        local_reference: TermReference,
    },
    TelescopeBody {
        state: Box<TelescopeState>,
    },
    /// KR-109: the declared type of `state.next` is being inferred; its own
    /// inferred type must reduce to a Sort. The materialized parts ride in
    /// `state.pending`, so this variant stays one pointer wide.
    LetDeclaredType {
        state: Box<LetState>,
    },
    /// KR-109: the value of `state.next` is being inferred; its inferred type
    /// must be definitionally equal to the declared type.
    LetValue {
        state: Box<LetState>,
    },
    /// KR-109: the let body is being inferred; the result is its type with every
    /// bound value zeta-substituted back in.
    LetBody {
        state: Box<LetState>,
    },
    /// KR-112: the projection's scrutinee is being inferred; its type decides the
    /// structure, its parameters, and therefore the field type.
    ProjectionScrutinee {
        state: Box<ProjectionState>,
    },
    ProjectionSort(Box<(ProjectionTelescope, InferenceMode)>),
    ProjectionFieldSort {
        checks: Box<ProjectionChecks>,
        field: usize,
    },
}

/// What one worklist step leaves for the next: a finished type, or a subterm
/// to infer first.
enum Advance {
    Inferred(Arc<WireExpr>),
    Query(TermReference),
}

struct FunctionState {
    term: Arc<WireExpr>,
    root: ExprId,
    instantiations: Vec<TermReference>,
}

impl FunctionState {
    fn new(term: Arc<WireExpr>) -> FunctionState {
        let root = term.root();
        FunctionState {
            term,
            root,
            instantiations: Vec::new(),
        }
    }
}

/// Bounded two-generation structural cache of inferred types for closed-under-bvar
/// compound subterms in one `InferenceEngine` run (mirroring the pin's structural
/// `m_infer_type_check` table).
///
/// Keyed by bottom-up structural hash; hits always verify exact structural
/// equality (including binder names/styles, `non_dependent`, `Metadata`, and
/// exact `LevelNode` syntax) and confirm that every reachable `Free` variable is
/// currently in scope, plus `remaining_steps >= steps_needed`.
/// Bounded two-generation cache of inferred types keyed by `TermReference`.
/// Keeps memory bounded on gigantic proofs while preserving full sharing inside
/// active working sets.
#[derive(Default)]
struct BoundedInferredTypes {
    // Projection sort queries use infer-only inside a checking run. A result
    // that skipped argument or safety checks cannot discharge a checking query.
    input: crate::whnf::memo::FastHashMap<(ExprId, bool), Arc<WireExpr>>,
    input_accounted: crate::whnf::memo::FastHashSet<usize>,
    input_nodes: usize,
    current: crate::whnf::memo::FastHashMap<(TermReference, bool), Arc<WireExpr>>,
    current_accounted: crate::whnf::memo::FastHashSet<usize>,
    previous: crate::whnf::memo::FastHashMap<(TermReference, bool), Arc<WireExpr>>,
    current_nodes: usize,
}

impl BoundedInferredTypes {
    const MAX_INPUT_NODES: usize = 8 << 20;
    const MAX_GENERATION_NODES: usize = 4 << 20;
    const MAX_GENERATION_ENTRIES: usize = 1 << 18;

    #[inline]
    fn get(&self, key: TermReference, checking: bool) -> Option<&Arc<WireExpr>> {
        match key.source {
            ArenaSource::Input => self.input.get(&(key.root, checking)),
            ArenaSource::Generated(_) => self
                .current
                .get(&(key, checking))
                .or_else(|| self.previous.get(&(key, checking))),
        }
    }

    fn insert(&mut self, key: TermReference, checking: bool, value: Arc<WireExpr>) {
        let addr = value.data_addr();
        match key.source {
            ArenaSource::Input => {
                if self.input.contains_key(&(key.root, checking)) {
                    return;
                }
                let nodes = if self.input_accounted.contains(&addr) {
                    1
                } else {
                    value.nodes().len().max(1)
                };
                if self.input_nodes.saturating_add(nodes) > Self::MAX_INPUT_NODES {
                    return;
                }
                self.input.insert((key.root, checking), value);
                self.input_accounted.insert(addr);
                self.input_nodes = self.input_nodes.saturating_add(nodes);
            }
            ArenaSource::Generated(_) => {
                if self.current.contains_key(&(key, checking)) {
                    return;
                }
                let nodes = if self.current_accounted.contains(&addr) {
                    1
                } else {
                    value.nodes().len().max(1)
                };
                if self.current.len() >= Self::MAX_GENERATION_ENTRIES
                    || self.current_nodes.saturating_add(nodes) > Self::MAX_GENERATION_NODES
                {
                    self.previous = std::mem::take(&mut self.current);
                    self.current_accounted.clear();
                    self.current_nodes = 0;
                }
                let nodes = value.nodes().len().max(1);
                if nodes > Self::MAX_GENERATION_NODES {
                    return;
                }
                let charged = if self.current_accounted.contains(&addr) {
                    1
                } else {
                    nodes
                };
                self.current.insert((key, checking), value);
                self.current_accounted.insert(addr);
                self.current_nodes = self.current_nodes.saturating_add(charged);
            }
        }
    }
}

/// Two-tier bounded structural inference cache:
/// - `heavy`: refuse-not-evict tier for binder nodes (`Lambda`/`Forall`/`Let`) and
///   expensive compound subterms (`steps_needed >= HEAVY_MIN_STEPS`), ensuring
///   high-cost outer subterms in deep DAGs are never evicted by cheap inner churn.
/// - `fast_current` / `fast_previous`: two-generation rotating tier for cheap
///   compound subterms.
#[derive(Default)]
struct StructuralInferredCache {
    heavy: StructuralInferredTable,
    fast_current: StructuralInferredTable,
    fast_previous: StructuralInferredTable,
}

type StructuralInferredEntry = (TermReference, bool, Arc<WireExpr>, u64);
type RetainedGeneratedArena = (usize, Arc<WireExpr>, Arc<Vec<u64>>);

#[derive(Default)]
struct StructuralInferredTable {
    buckets: crate::whnf::memo::PrehashedMap<StructuralBucket>,
    /// Retained `(arena, hashes)` for generated arenas referenced by entries in
    /// this table so `sweep_generated_scope` cannot invalidate cross-sibling hits.
    retained_arenas: crate::whnf::memo::FastHashMap<usize, (Arc<WireExpr>, Arc<Vec<u64>>)>,
    /// Distinct `WireExprData` `Arc` addresses already charged into `nodes`
    /// for cached inferred types in this table.
    accounted_types: crate::whnf::memo::FastHashSet<usize>,
    entries: usize,
    nodes: usize,
}

enum StructuralBucket {
    One(StructuralInferredEntry),
    Many(Vec<StructuralInferredEntry>),
}

impl StructuralBucket {
    #[inline]
    fn as_slice(&self) -> &[StructuralInferredEntry] {
        match self {
            Self::One(entry) => std::slice::from_ref(entry),
            Self::Many(entries) => entries.as_slice(),
        }
    }

    #[inline]
    fn len(&self) -> usize {
        match self {
            Self::One(_) => 1,
            Self::Many(entries) => entries.len(),
        }
    }

    fn push(&mut self, entry: StructuralInferredEntry) {
        match self {
            Self::Many(entries) => entries.push(entry),
            Self::One(_) => {
                let placeholder = Self::Many(Vec::new());
                let Self::One(first) = std::mem::replace(self, placeholder) else {
                    unreachable!();
                };
                *self = Self::Many(vec![first, entry]);
            }
        }
    }
}

impl StructuralInferredTable {
    fn incremental_nodes(
        &self,
        type_: &WireExpr,
        generated_arena: &Option<RetainedGeneratedArena>,
    ) -> usize {
        let ty_nodes = if self.accounted_types.contains(&type_.data_addr()) {
            1
        } else {
            type_.nodes().len().max(1)
        };
        let arena_nodes = match generated_arena {
            Some((generation, arena, _)) if !self.retained_arenas.contains_key(generation) => {
                arena.nodes().len()
            }
            _ => 0,
        };
        ty_nodes.saturating_add(arena_nodes)
    }

    #[allow(clippy::too_many_arguments)]
    fn try_insert(
        &mut self,
        hash: u64,
        reference: TermReference,
        checking: bool,
        type_: Arc<WireExpr>,
        steps_needed: u64,
        generated_arena: Option<RetainedGeneratedArena>,
        max_entries: usize,
        max_nodes: usize,
        max_bucket: usize,
    ) -> bool {
        let needed = self.incremental_nodes(&type_, &generated_arena);
        if self.entries >= max_entries || self.nodes.saturating_add(needed) > max_nodes {
            return false;
        }
        let type_addr = type_.data_addr();
        let inserted = match self.buckets.entry(hash) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(StructuralBucket::One((
                    reference,
                    checking,
                    type_,
                    steps_needed,
                )));
                true
            }
            std::collections::hash_map::Entry::Occupied(mut slot) => {
                let bucket = slot.get_mut();
                if bucket.len() < max_bucket
                    && !bucket
                        .as_slice()
                        .iter()
                        .any(|(existing, c, _, _)| *existing == reference && *c == checking)
                {
                    bucket.push((reference, checking, type_, steps_needed));
                    true
                } else {
                    false
                }
            }
        };
        if inserted {
            self.entries += 1;
            self.nodes = self.nodes.saturating_add(needed);
            self.accounted_types.insert(type_addr);
            if let Some((generation, arena, hashes)) = generated_arena {
                self.retained_arenas
                    .entry(generation)
                    .or_insert((arena, hashes));
            }
        }
        true
    }
}

impl StructuralInferredCache {
    const HEAVY_MIN_STEPS: u64 = 32;
    const MAX_HEAVY_ENTRIES: usize = 1 << 17;
    const MAX_HEAVY_NODES: usize = 8 << 20;
    const MAX_FAST_ENTRIES: usize = 1 << 17;
    const MAX_FAST_NODES: usize = 4 << 20;
    const MAX_BUCKET: usize = 8;

    #[inline]
    fn is_empty(&self) -> bool {
        self.heavy.entries == 0 && self.fast_current.entries == 0 && self.fast_previous.entries == 0
    }

    #[allow(clippy::too_many_arguments)]
    fn insert(
        &mut self,
        hash: u64,
        reference: TermReference,
        checking: bool,
        type_: Arc<WireExpr>,
        steps_needed: u64,
        is_binder: bool,
        generated_arena: Option<RetainedGeneratedArena>,
    ) {
        if is_binder || steps_needed >= Self::HEAVY_MIN_STEPS {
            let needed = self.heavy.incremental_nodes(&type_, &generated_arena);
            if self.heavy.entries < Self::MAX_HEAVY_ENTRIES
                && self.heavy.nodes.saturating_add(needed) <= Self::MAX_HEAVY_NODES
            {
                let _ = self.heavy.try_insert(
                    hash,
                    reference,
                    checking,
                    type_,
                    steps_needed,
                    generated_arena,
                    Self::MAX_HEAVY_ENTRIES,
                    Self::MAX_HEAVY_NODES,
                    Self::MAX_BUCKET,
                );
                return;
            }
        }
        let needed_before = self
            .fast_current
            .incremental_nodes(&type_, &generated_arena);
        if self.fast_current.entries >= Self::MAX_FAST_ENTRIES
            || self.fast_current.nodes.saturating_add(needed_before) > Self::MAX_FAST_NODES
        {
            self.fast_previous = std::mem::take(&mut self.fast_current);
        }
        let _ = self.fast_current.try_insert(
            hash,
            reference,
            checking,
            type_,
            steps_needed,
            generated_arena,
            Self::MAX_FAST_ENTRIES,
            Self::MAX_FAST_NODES,
            Self::MAX_BUCKET,
        );
    }
}

/// Bounded pool of reusable assumption local names keyed by exact domain type.
///
/// Every pooled name is minted once via [`InferenceEngine::fresh_local_name`]
/// (disjoint from all constants, input free variables, outer context locals,
/// and `let` bindings) and is bound exclusively to one exact `domain` with
/// `value = None` for the entire `InferenceEngine` run. `let` binders never
/// enter this pool. A pooled name is reused only when it is neither currently
/// in `scoped_locals` nor in `in_flight_assumptions`.
#[derive(Default)]
struct AssumptionPool {
    buckets: crate::whnf::memo::PrehashedMap<Vec<(Arc<WireExpr>, Vec<WireName>)>>,
    domain_entries: usize,
    domain_nodes: usize,
}

impl AssumptionPool {
    const MAX_DOMAIN_ENTRIES: usize = 4096;
    const MAX_DOMAIN_NODES: usize = 2 << 20;
    const MAX_BUCKET: usize = 8;
    const MAX_NAMES_PER_DOMAIN: usize = 32;

    fn find_available(
        &self,
        hash: u64,
        domain: &WireExpr,
        scoped_locals: &BTreeMap<WireName, Arc<WireExpr>>,
        in_flight: &crate::whnf::memo::FastHashSet<WireName>,
    ) -> Option<WireName> {
        let bucket = self.buckets.get(&hash)?;
        let (_, names) = bucket.iter().find(|(stored, _)| **stored == *domain)?;
        names
            .iter()
            .find(|name| !scoped_locals.contains_key(*name) && !in_flight.contains(*name))
            .cloned()
    }

    fn record(&mut self, hash: u64, domain: &Arc<WireExpr>, name: WireName) {
        let nodes = domain.nodes().len().max(1);
        match self.buckets.entry(hash) {
            std::collections::hash_map::Entry::Occupied(mut slot) => {
                let bucket = slot.get_mut();
                if let Some((_, names)) = bucket.iter_mut().find(|(stored, _)| **stored == **domain)
                {
                    if names.len() < Self::MAX_NAMES_PER_DOMAIN && !names.contains(&name) {
                        names.push(name);
                    }
                    return;
                }
                if bucket.len() >= Self::MAX_BUCKET
                    || self.domain_entries >= Self::MAX_DOMAIN_ENTRIES
                    || self.domain_nodes.saturating_add(nodes) > Self::MAX_DOMAIN_NODES
                {
                    return;
                }
                bucket.push((Arc::clone(domain), vec![name]));
                self.domain_entries += 1;
                self.domain_nodes = self.domain_nodes.saturating_add(nodes);
            }
            std::collections::hash_map::Entry::Vacant(slot) => {
                if self.domain_entries >= Self::MAX_DOMAIN_ENTRIES
                    || self.domain_nodes.saturating_add(nodes) > Self::MAX_DOMAIN_NODES
                {
                    return;
                }
                slot.insert(vec![(Arc::clone(domain), vec![name])]);
                self.domain_entries += 1;
                self.domain_nodes = self.domain_nodes.saturating_add(nodes);
            }
        }
    }
}

#[inline]
fn is_compound_expr_node(node: Option<&ExprNode>) -> bool {
    matches!(
        node,
        Some(
            ExprNode::Apply { .. }
                | ExprNode::Lambda { .. }
                | ExprNode::Forall { .. }
                | ExprNode::Let { .. }
                | ExprNode::Projection { .. }
                | ExprNode::Metadata { .. }
        )
    )
}

/// Bottom-up structural hash for every node in a validated backward-referencing
/// `WireExpr` arena (runs once per arena after `inspect_nodes_with`).
fn compute_arena_structural_hashes(arena: &WireExpr) -> Result<Vec<u64>, LeafHalt> {
    use std::hash::{Hash as _, Hasher as _};

    let levels = arena.levels();
    let mut level_hashes = Vec::with_capacity(levels.len());
    for (index, node) in levels.iter().enumerate() {
        let mut h = crate::whnf::memo::Fingerprinter::default();
        match node {
            LevelNode::Zero => h.write_u8(0),
            LevelNode::Succ(a) => {
                h.write_u8(1);
                let ah = *level_hashes
                    .get(a.index())
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression { index }))?;
                h.write_u64(ah);
            }
            LevelNode::Max(a, b) => {
                h.write_u8(2);
                let ah = *level_hashes
                    .get(a.index())
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression { index }))?;
                let bh = *level_hashes
                    .get(b.index())
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression { index }))?;
                h.write_u64(ah);
                h.write_u64(bh);
            }
            LevelNode::IMax(a, b) => {
                h.write_u8(3);
                let ah = *level_hashes
                    .get(a.index())
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression { index }))?;
                let bh = *level_hashes
                    .get(b.index())
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression { index }))?;
                h.write_u64(ah);
                h.write_u64(bh);
            }
            LevelNode::Parameter(name) => {
                h.write_u8(4);
                h.write_u64(name.cached_hash());
            }
            LevelNode::Meta(name) => {
                h.write_u8(5);
                h.write_u64(name.cached_hash());
            }
        }
        level_hashes.push(h.finish());
    }

    let nodes = arena.nodes();
    let mut expr_hashes = Vec::with_capacity(nodes.len());
    for (index, node) in nodes.iter().enumerate() {
        let mut h = crate::whnf::memo::Fingerprinter::default();
        match node {
            ExprNode::Bound { index: bvar } => {
                h.write_u8(0);
                h.write_u32(*bvar);
            }
            ExprNode::Free { name } => {
                h.write_u8(1);
                h.write_u64(name.cached_hash());
            }
            ExprNode::Meta { name } => {
                h.write_u8(2);
                h.write_u64(name.cached_hash());
            }
            ExprNode::Sort { level } => {
                h.write_u8(3);
                let lh = *level_hashes
                    .get(level.index())
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression { index }))?;
                h.write_u64(lh);
            }
            ExprNode::Constant { name, levels } => {
                h.write_u8(4);
                h.write_u64(name.cached_hash());
                h.write_usize(levels.len());
                for level in levels {
                    let lh = *level_hashes
                        .get(level.index())
                        .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression { index }))?;
                    h.write_u64(lh);
                }
            }
            ExprNode::Apply { function, argument } => {
                h.write_u8(5);
                let fh = *expr_hashes
                    .get(function.index())
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression { index }))?;
                let ah = *expr_hashes
                    .get(argument.index())
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression { index }))?;
                h.write_u64(fh);
                h.write_u64(ah);
            }
            ExprNode::Lambda {
                binder_name,
                binder_type,
                body,
                style,
            } => {
                h.write_u8(6);
                h.write_u64(binder_name.cached_hash());
                style.hash(&mut h);
                let th = *expr_hashes
                    .get(binder_type.index())
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression { index }))?;
                let bh = *expr_hashes
                    .get(body.index())
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression { index }))?;
                h.write_u64(th);
                h.write_u64(bh);
            }
            ExprNode::Forall {
                binder_name,
                binder_type,
                body,
                style,
            } => {
                h.write_u8(7);
                h.write_u64(binder_name.cached_hash());
                style.hash(&mut h);
                let th = *expr_hashes
                    .get(binder_type.index())
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression { index }))?;
                let bh = *expr_hashes
                    .get(body.index())
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression { index }))?;
                h.write_u64(th);
                h.write_u64(bh);
            }
            ExprNode::Let {
                declaration_name,
                type_,
                value,
                body,
                non_dependent,
            } => {
                h.write_u8(8);
                h.write_u64(declaration_name.cached_hash());
                h.write_u8(u8::from(*non_dependent));
                let th = *expr_hashes
                    .get(type_.index())
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression { index }))?;
                let vh = *expr_hashes
                    .get(value.index())
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression { index }))?;
                let bh = *expr_hashes
                    .get(body.index())
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression { index }))?;
                h.write_u64(th);
                h.write_u64(vh);
                h.write_u64(bh);
            }
            ExprNode::NatLiteral { limbs_le } => {
                h.write_u8(9);
                limbs_le.hash(&mut h);
            }
            ExprNode::StringLiteral(text) => {
                h.write_u8(10);
                text.hash(&mut h);
            }
            ExprNode::Metadata {
                entries,
                expression,
            } => {
                h.write_u8(11);
                entries.hash(&mut h);
                let eh = *expr_hashes
                    .get(expression.index())
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression { index }))?;
                h.write_u64(eh);
            }
            ExprNode::Projection {
                structure_name,
                index: field_index,
                expression,
            } => {
                h.write_u8(12);
                h.write_u64(structure_name.cached_hash());
                h.write_u64(*field_index);
                let eh = *expr_hashes
                    .get(expression.index())
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression { index }))?;
                h.write_u64(eh);
            }
        }
        expr_hashes.push(h.finish());
    }
    Ok(expr_hashes)
}

fn levels_syntactically_equal(
    levels_a: &[LevelNode],
    root_a: LevelId,
    levels_b: &[LevelNode],
    root_b: LevelId,
) -> bool {
    match (levels_a.get(root_a.index()), levels_b.get(root_b.index())) {
        (Some(LevelNode::Zero), Some(LevelNode::Zero)) => return true,
        (Some(LevelNode::Parameter(a)), Some(LevelNode::Parameter(b))) => return a == b,
        (Some(LevelNode::Meta(a)), Some(LevelNode::Meta(b))) => return a == b,
        (None, _) | (_, None) => return false,
        _ => {}
    }
    let mut stack = vec![(root_a, root_b)];
    let mut seen: Option<crate::whnf::memo::FastHashSet<(usize, usize)>> = None;
    let mut steps = 0usize;
    while let Some((la, lb)) = stack.pop() {
        if std::ptr::eq(levels_a.as_ptr(), levels_b.as_ptr()) && la == lb {
            continue;
        }
        steps += 1;
        if steps > 16 {
            let set = seen.get_or_insert_with(crate::whnf::memo::FastHashSet::default);
            if !set.insert((la.index(), lb.index())) {
                continue;
            }
        }
        match (levels_a.get(la.index()), levels_b.get(lb.index())) {
            (Some(LevelNode::Zero), Some(LevelNode::Zero)) => {}
            (Some(LevelNode::Succ(a)), Some(LevelNode::Succ(b))) => stack.push((*a, *b)),
            (Some(LevelNode::Max(a1, a2)), Some(LevelNode::Max(b1, b2)))
            | (Some(LevelNode::IMax(a1, a2)), Some(LevelNode::IMax(b1, b2))) => {
                stack.push((*a2, *b2));
                stack.push((*a1, *b1));
            }
            (Some(LevelNode::Parameter(a)), Some(LevelNode::Parameter(b)))
            | (Some(LevelNode::Meta(a)), Some(LevelNode::Meta(b))) => {
                if a != b {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn subterms_structurally_equal_and_in_scope(
    arena_a: &WireExpr,
    facts_a: &[TermFacts],
    hashes_a: &[u64],
    root_a: ExprId,
    arena_b: &WireExpr,
    hashes_b: &[u64],
    root_b: ExprId,
    scoped_locals: &BTreeMap<WireName, Arc<WireExpr>>,
    context: &InferenceContext,
    cancelled: &mut dyn FnMut() -> bool,
    progress: InferenceProgress,
) -> Result<bool, LeafHalt> {
    if hashes_a.get(root_a.index()) != hashes_b.get(root_b.index()) {
        return Ok(false);
    }
    let same_arena = std::ptr::eq(arena_a, arena_b);
    let mut stack = vec![(root_a, root_b)];
    let mut seen: Option<crate::whnf::memo::FastHashSet<(usize, usize)>> = None;
    let mut visited = 0usize;
    while let Some((id_a, id_b)) = stack.pop() {
        if visited & 63 == 0 && cancelled() {
            return Err(LeafHalt::stop(InferenceStop::Cancelled {
                phase: InferencePhase::Dispatch,
                at: id_a.index(),
                polls: 1,
                progress,
            }));
        }
        visited += 1;
        let idx_a = id_a.index();
        let idx_b = id_b.index();
        if same_arena && id_a == id_b && facts_a.get(idx_a).is_some_and(|fact| !fact.contains_free)
        {
            continue;
        }
        if hashes_a.get(idx_a) != hashes_b.get(idx_b) {
            return Ok(false);
        }
        if visited > 8 {
            let set = seen.get_or_insert_with(crate::whnf::memo::FastHashSet::default);
            if !set.insert((idx_a, idx_b)) {
                continue;
            }
        }
        match (arena_a.node(id_a), arena_b.node(id_b)) {
            (Some(ExprNode::Bound { index: a }), Some(ExprNode::Bound { index: b })) => {
                if a != b {
                    return Ok(false);
                }
            }
            (Some(ExprNode::Free { name: a }), Some(ExprNode::Free { name: b })) => {
                if a != b || (!scoped_locals.contains_key(a) && context.local(a).is_none()) {
                    return Ok(false);
                }
            }
            (Some(ExprNode::Meta { name: a }), Some(ExprNode::Meta { name: b })) => {
                if a != b {
                    return Ok(false);
                }
            }
            (Some(ExprNode::Sort { level: a }), Some(ExprNode::Sort { level: b })) => {
                if !levels_syntactically_equal(arena_a.levels(), *a, arena_b.levels(), *b) {
                    return Ok(false);
                }
            }
            (
                Some(ExprNode::Constant {
                    name: na,
                    levels: la,
                }),
                Some(ExprNode::Constant {
                    name: nb,
                    levels: lb,
                }),
            ) => {
                if na != nb || la.len() != lb.len() {
                    return Ok(false);
                }
                for (a, b) in la.iter().zip(lb) {
                    if !levels_syntactically_equal(arena_a.levels(), *a, arena_b.levels(), *b) {
                        return Ok(false);
                    }
                }
            }
            (
                Some(ExprNode::Apply {
                    function: fa,
                    argument: aa,
                }),
                Some(ExprNode::Apply {
                    function: fb,
                    argument: ab,
                }),
            ) => {
                stack.push((*aa, *ab));
                stack.push((*fa, *fb));
            }
            (
                Some(ExprNode::Lambda {
                    binder_name: na,
                    binder_type: ta,
                    body: ba,
                    style: sa,
                }),
                Some(ExprNode::Lambda {
                    binder_name: nb,
                    binder_type: tb,
                    body: bb,
                    style: sb,
                }),
            )
            | (
                Some(ExprNode::Forall {
                    binder_name: na,
                    binder_type: ta,
                    body: ba,
                    style: sa,
                }),
                Some(ExprNode::Forall {
                    binder_name: nb,
                    binder_type: tb,
                    body: bb,
                    style: sb,
                }),
            ) => {
                if na != nb || sa != sb {
                    return Ok(false);
                }
                stack.push((*ba, *bb));
                stack.push((*ta, *tb));
            }
            (
                Some(ExprNode::Let {
                    declaration_name: na,
                    type_: ta,
                    value: va,
                    body: ba,
                    non_dependent: nda,
                }),
                Some(ExprNode::Let {
                    declaration_name: nb,
                    type_: tb,
                    value: vb,
                    body: bb,
                    non_dependent: ndb,
                }),
            ) => {
                if na != nb || nda != ndb {
                    return Ok(false);
                }
                stack.push((*ba, *bb));
                stack.push((*va, *vb));
                stack.push((*ta, *tb));
            }
            (
                Some(ExprNode::NatLiteral { limbs_le: a }),
                Some(ExprNode::NatLiteral { limbs_le: b }),
            ) => {
                if a != b {
                    return Ok(false);
                }
            }
            (Some(ExprNode::StringLiteral(a)), Some(ExprNode::StringLiteral(b))) => {
                if a != b {
                    return Ok(false);
                }
            }
            (
                Some(ExprNode::Metadata {
                    entries: ea,
                    expression: xa,
                }),
                Some(ExprNode::Metadata {
                    entries: eb,
                    expression: xb,
                }),
            ) => {
                if ea != eb {
                    return Ok(false);
                }
                stack.push((*xa, *xb));
            }
            (
                Some(ExprNode::Projection {
                    structure_name: sa,
                    index: ia,
                    expression: xa,
                }),
                Some(ExprNode::Projection {
                    structure_name: sb,
                    index: ib,
                    expression: xb,
                }),
            ) => {
                if sa != sb || ia != ib {
                    return Ok(false);
                }
                stack.push((*xa, *xb));
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ConversionMode {
    Ordinary,
    EagerReduce,
}

fn inference_arena<'a>(
    input: &'a WireExpr,
    generated: &'a [Option<Arc<WireExpr>>],
    source: ArenaSource,
) -> Result<&'a WireExpr, LeafHalt> {
    match source {
        ArenaSource::Input => Ok(input),
        ArenaSource::Generated(generation) => generated
            .get(generation)
            .and_then(Option::as_deref)
            .ok_or(LeafHalt::Fault(InferenceFault::MissingGeneratedArena {
                generation,
            })),
    }
}

struct DispatchScope<'a> {
    context: &'a InferenceContext,
    scoped_locals: &'a BTreeMap<WireName, Arc<WireExpr>>,
    mode: InferenceMode,
}

impl TelescopeKind {
    const fn telescope_phase(self) -> InferencePhase {
        match self {
            TelescopeKind::Lambda => InferencePhase::LambdaTelescope,
            TelescopeKind::Forall => InferencePhase::ForallTelescope,
        }
    }

    fn record_binder(self, progress: &mut InferenceProgress) {
        match self {
            TelescopeKind::Lambda => {
                progress.lambda_telescope_nodes = progress.lambda_telescope_nodes.saturating_add(1);
                progress.lambda_binders = progress.lambda_binders.saturating_add(1);
            }
            TelescopeKind::Forall => {
                progress.forall_telescope_nodes = progress.forall_telescope_nodes.saturating_add(1);
                progress.forall_binders = progress.forall_binders.saturating_add(1);
            }
        }
    }

    const fn domain_phase(self) -> InferencePhase {
        match self {
            TelescopeKind::Lambda => InferencePhase::LambdaDomain,
            TelescopeKind::Forall => InferencePhase::ForallDomain,
        }
    }

    const fn body_phase(self) -> InferencePhase {
        match self {
            TelescopeKind::Lambda => InferencePhase::LambdaBody,
            TelescopeKind::Forall => InferencePhase::ForallBody,
        }
    }

    fn record_domain_query(self, progress: &mut InferenceProgress) {
        match self {
            TelescopeKind::Lambda => {
                progress.lambda_domain_queries = progress.lambda_domain_queries.saturating_add(1);
            }
            TelescopeKind::Forall => {
                progress.forall_domain_queries = progress.forall_domain_queries.saturating_add(1);
            }
        }
    }

    fn record_body_query(self, progress: &mut InferenceProgress) {
        match self {
            TelescopeKind::Lambda => {
                progress.lambda_body_queries = progress.lambda_body_queries.saturating_add(1);
            }
            TelescopeKind::Forall => {
                progress.forall_body_queries = progress.forall_body_queries.saturating_add(1);
            }
        }
    }
}

fn telescope_node(
    node: &ExprNode,
    kind: TelescopeKind,
) -> Option<(WireName, BinderStyle, ExprId, ExprId)> {
    match (kind, node) {
        (
            TelescopeKind::Lambda,
            ExprNode::Lambda {
                binder_name,
                binder_type,
                body,
                style,
            },
        )
        | (
            TelescopeKind::Forall,
            ExprNode::Forall {
                binder_name,
                binder_type,
                body,
                style,
            },
        ) => Some((binder_name.clone(), *style, *binder_type, *body)),
        _ => None,
    }
}

fn collect_telescope(
    term: &WireExpr,
    source: ArenaSource,
    root: ExprId,
    kind: TelescopeKind,
    control: &mut Control,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<(Vec<TelescopeBinderSource>, TermReference), LeafHalt> {
    let mut cursor = root;
    let mut binders = Vec::new();
    loop {
        let current =
            term.node(cursor)
                .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression {
                    index: cursor.index(),
                }))?;
        let Some((display_name, style, binder_type, body)) = telescope_node(current, kind) else {
            break;
        };
        control
            .step(cancelled, kind.telescope_phase(), cursor.index())
            .map_err(LeafHalt::stop)?;
        kind.record_binder(&mut control.progress);
        binders.push(TelescopeBinderSource {
            display_name,
            style,
            domain: TermReference {
                source,
                root: binder_type,
            },
        });
        cursor = body;
    }
    if binders.len() > MAX_BVAR_INDEX as usize + 1 {
        return Err(LeafHalt::stop(InferenceStop::Materialization {
            phase: kind.telescope_phase(),
            stop: TermStop::Resource {
                limit: TermLimit::BoundIndex,
                allowed: u64::from(MAX_BVAR_INDEX).saturating_add(1),
                observed: usize_units(binders.len()),
                at: cursor.index(),
                completed_steps: control.progress.steps,
            },
            progress: control.progress,
        }));
    }
    Ok((
        binders,
        TermReference {
            source,
            root: cursor,
        },
    ))
}

/// KR-109: flatten a chain of `let` binders onto the heap.
///
/// Mirrors [`collect_telescope`]; kept separate rather than folded into
/// [`TelescopeKind`] because a let binder carries a third component — the value —
/// that neither a lambda nor a forall binder has, and a shared shape would have
/// to carry a dead field for two of the three kinds.
fn collect_let_telescope(
    term: &WireExpr,
    source: ArenaSource,
    root: ExprId,
    control: &mut Control,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<(Vec<LetBinderSource>, TermReference), LeafHalt> {
    let mut cursor = root;
    let mut binders = Vec::new();
    loop {
        let current =
            term.node(cursor)
                .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression {
                    index: cursor.index(),
                }))?;
        let ExprNode::Let {
            type_, value, body, ..
        } = current
        else {
            break;
        };
        control
            .step(cancelled, InferencePhase::LetTelescope, cursor.index())
            .map_err(LeafHalt::stop)?;
        binders.push(LetBinderSource {
            declared_type: TermReference {
                source,
                root: *type_,
            },
            value: TermReference {
                source,
                root: *value,
            },
        });
        cursor = *body;
    }
    if binders.len() > MAX_BVAR_INDEX as usize + 1 {
        return Err(LeafHalt::stop(InferenceStop::Materialization {
            phase: InferencePhase::LetTelescope,
            stop: TermStop::Resource {
                limit: TermLimit::BoundIndex,
                allowed: u64::from(MAX_BVAR_INDEX).saturating_add(1),
                observed: usize_units(binders.len()),
                at: cursor.index(),
                completed_steps: control.progress.steps,
            },
            progress: control.progress,
        }));
    }
    Ok((
        binders,
        TermReference {
            source,
            root: cursor,
        },
    ))
}

/// KR-110: the constant a `Nat` literal is typed by.
const LITERAL_NAT: &str = "Nat";
/// KR-110: the constant a `String` literal is typed by.
const LITERAL_STRING: &str = "String";

/// KR-110: the type of a literal is a CONSTANT the term does not contain.
///
/// Every other leaf rule copies a type out of an arena it was handed; this one
/// has to build one, because a literal node carries no type subterm. Two things
/// about that are load-bearing.
///
/// The environment is consulted rather than trusted. A literal whose type
/// constant is not declared is a typed [`InferenceRefusal::UnknownConstant`] —
/// not a deferral, because the question is answered rather than open, and not a
/// panic. The universe arity is checked even though it is always zero here: an
/// environment declaring `Nat` with level parameters is malformed input and must
/// refuse rather than silently instantiate nothing.
///
/// The constant's own declared type is deliberately NOT re-checked. KR-105 does
/// not re-check a constant's type either; doing it here would smuggle KR-972's
/// preamble law into this rule.
///
/// `#[inline(never)]`, and the arms above call it rather than inlining their
/// bodies, for the reason `LetState` records: `run` and `dispatch_reference` sit
/// on a 64 KiB budget shared by every rule, and KR-109 overran it by growing one
/// frame with match-arm locals.
#[inline(never)]
fn literal_type(
    constant: &str,
    context: &InferenceContext,
    control: &mut Control,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<Dispatch, LeafHalt> {
    let name = WireName::from_parts(vec![NamePart::Text(constant.to_owned())]);
    control
        .step(cancelled, InferencePhase::LiteralType, 0)
        .map_err(LeafHalt::stop)?;
    let declaration = context.constants().find(&name).ok_or(LeafHalt::Refused(
        InferenceRefusal::UnknownConstant { name: name.clone() },
    ))?;
    let expected = declaration.level_parameters().len();
    if expected != 0 {
        return Err(LeafHalt::Refused(InferenceRefusal::ConstantUniverseArity {
            name,
            expected,
            actual: 0,
        }));
    }
    let mut nodes = Vec::new();
    nodes
        .try_reserve_exact(1)
        .map_err(|_| LeafHalt::Fault(InferenceFault::LiteralTypeAllocation))?;
    nodes.push(ExprNode::Constant {
        name,
        levels: crate::wire::SmallLevels::new(),
    });
    let root =
        ExprId::from_index(0).ok_or(LeafHalt::Fault(InferenceFault::LiteralTypeAllocation))?;
    Ok(Dispatch::Type(WireExpr::from_parts(
        nodes,
        Vec::new(),
        root,
    )))
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum SimpleLevel {
    Zero,
    One,
    Two,
    Param(WireName),
}

type ConstInstCache =
    crate::whnf::memo::FastHashMap<(WireName, u8, [Option<SimpleLevel>; 4]), WireExpr>;

fn simple_level_key(
    term_levels: &[LevelNode],
    roots: &[LevelId],
) -> Option<(u8, [Option<SimpleLevel>; 4])> {
    if roots.is_empty() || roots.len() > 4 {
        return None;
    }
    let mut key: [Option<SimpleLevel>; 4] = [None, None, None, None];
    for (slot, &root) in roots.iter().enumerate() {
        let simple = match term_levels.get(root.index())? {
            LevelNode::Zero => SimpleLevel::Zero,
            LevelNode::Parameter(name) => SimpleLevel::Param(name.clone()),
            LevelNode::Succ(child) => match term_levels.get(child.index())? {
                LevelNode::Zero => SimpleLevel::One,
                LevelNode::Succ(grandchild) => match term_levels.get(grandchild.index())? {
                    LevelNode::Zero => SimpleLevel::Two,
                    _ => return None,
                },
                _ => return None,
            },
            _ => return None,
        };
        key[slot] = Some(simple);
    }
    Some((roots.len() as u8, key))
}

fn try_leaf_wire_expr(
    term: &WireExpr,
    root: ExprId,
    budget: TermBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<Option<WireExpr>, TermStop> {
    if budget.max_steps < 2 || budget.max_arena_nodes < 1 {
        return Ok(None);
    }
    let Some(node) = term.node(root) else {
        return Ok(None);
    };
    let built = match node {
        ExprNode::Sort { level } => match term.level(*level) {
            Some(LevelNode::Zero) => {
                if budget.max_output_units < 2 {
                    return Ok(None);
                }
                static PROP_SORT: std::sync::OnceLock<WireExpr> = std::sync::OnceLock::new();
                PROP_SORT
                    .get_or_init(|| {
                        WireExpr::from_parts(
                            vec![ExprNode::Sort {
                                level: LevelId::ZERO,
                            }],
                            vec![LevelNode::Zero],
                            ExprId::ZERO,
                        )
                    })
                    .clone()
            }
            Some(LevelNode::Succ(child)) if matches!(term.level(*child), Some(LevelNode::Zero)) => {
                if budget.max_steps < 3 || budget.max_arena_nodes < 2 || budget.max_output_units < 3
                {
                    return Ok(None);
                }
                static TYPE0_SORT: std::sync::OnceLock<WireExpr> = std::sync::OnceLock::new();
                TYPE0_SORT
                    .get_or_init(|| {
                        WireExpr::from_parts(
                            vec![ExprNode::Sort {
                                level: LevelId::from_index(1).expect("index 1"),
                            }],
                            vec![LevelNode::Zero, LevelNode::Succ(LevelId::ZERO)],
                            ExprId::ZERO,
                        )
                    })
                    .clone()
            }
            _ => return Ok(None),
        },
        ExprNode::Free { .. } | ExprNode::NatLiteral { .. } | ExprNode::StringLiteral(_) => {
            if expression_owned_units(node) > budget.max_output_units {
                return Ok(None);
            }
            WireExpr::from_parts(vec![node.clone()], Vec::new(), ExprId::ZERO)
        }
        ExprNode::Constant { levels, .. } if levels.is_empty() => {
            if expression_owned_units(node) > budget.max_output_units {
                return Ok(None);
            }
            WireExpr::from_parts(vec![node.clone()], Vec::new(), ExprId::ZERO)
        }
        _ => return Ok(None),
    };
    if cancelled() {
        return Err(TermStop::Cancelled {
            at: root.index(),
            polls: 1,
            completed_steps: 0,
        });
    }
    Ok(Some(built))
}

fn wire_expr_fits_materialization(term: &WireExpr, budget: TermBudget) -> bool {
    let items = usize_units(term.nodes().len()).saturating_add(usize_units(term.levels().len()));
    if items > budget.max_steps || items > budget.max_arena_nodes.min(u64::from(u32::MAX)) {
        return false;
    }
    term.owned_units() <= budget.max_output_units
}

#[allow(clippy::too_many_arguments)]
fn dispatch_reference(
    input: &WireExpr,
    generated: &[Option<Arc<WireExpr>>],
    reference: TermReference,
    facts: &[TermFacts],
    scope: DispatchScope<'_>,
    const_cache: &mut ConstInstCache,
    constant_lookup: &mut crate::environment::ConstantLookupCache,
    control: &mut Control,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<Dispatch, LeafHalt> {
    let context = scope.context;
    let scoped_locals = scope.scoped_locals;
    let mode = scope.mode;
    let term = inference_arena(input, generated, reference.source)?;
    control
        .step(
            cancelled,
            InferencePhase::Precondition,
            reference.root.index(),
        )
        .map_err(LeafHalt::stop)?;

    // The facts of the referenced node itself: a subterm is dispatched in place,
    // so the arena's root says nothing about it.
    let facts = facts
        .get(reference.root.index())
        .copied()
        .ok_or(LeafHalt::Fault(InferenceFault::Inspection(
            TermFault::MissingExpression {
                input: TermInput::Subject,
                index: reference.root.index(),
            },
        )))?;
    if facts.external_bound_span != 0 {
        return Err(LeafHalt::Fault(InferenceFault::LooseBoundVariables {
            external_bound_span: facts.external_bound_span,
        }));
    }

    let mut root = reference.root;
    loop {
        let node = term
            .node(root)
            .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression {
                index: root.index(),
            }))?;
        let ExprNode::Metadata { expression, .. } = node else {
            break;
        };
        control
            .step(cancelled, InferencePhase::Metadata, root.index())
            .map_err(LeafHalt::stop)?;
        control.progress.metadata_layers = control.progress.metadata_layers.saturating_add(1);
        root = *expression;
    }

    control
        .step(cancelled, InferencePhase::Dispatch, root.index())
        .map_err(LeafHalt::stop)?;
    let node = term
        .node(root)
        .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression {
            index: root.index(),
        }))?;
    match node {
        ExprNode::Bound { index } => Err(LeafHalt::Fault(InferenceFault::LooseBoundVariables {
            external_bound_span: index.saturating_add(1),
        })),
        ExprNode::Free { name } => {
            let scoped = scoped_locals.get(name).map(Arc::as_ref);
            let local_type = scoped
                .or_else(|| context.local(name).map(LocalDeclaration::type_))
                .ok_or_else(|| {
                    LeafHalt::Refused(InferenceRefusal::UnknownFreeVariable { name: name.clone() })
                })?;
            if scoped.is_some()
                && wire_expr_fits_materialization(local_type, control.budget.materialization)
            {
                if cancelled() {
                    return Err(LeafHalt::stop(InferenceStop::Materialization {
                        phase: InferencePhase::LocalType,
                        stop: TermStop::Cancelled {
                            at: local_type.root().index(),
                            polls: 1,
                            completed_steps: 0,
                        },
                        progress: control.progress,
                    }));
                }
                Ok(Dispatch::Type(local_type.clone()))
            } else {
                map_materialization(
                    copy_subterm_with(
                        local_type,
                        local_type.root(),
                        control.budget.materialization,
                        cancelled,
                    ),
                    InferencePhase::LocalType,
                    control.progress,
                )
                .map(Dispatch::Type)
            }
        }
        ExprNode::Meta { .. } => Err(LeafHalt::Refused(InferenceRefusal::ExpressionMetavariable)),
        ExprNode::Sort { level } => {
            if mode.is_checking() {
                validate_level_roots(term, &[*level], context, control, cancelled)?;
            }
            map_materialization(
                materialize_sort_successor(term, *level, control.budget.materialization, cancelled),
                InferencePhase::SortType,
                control.progress,
            )
            .map(Dispatch::Type)
        }
        ExprNode::Constant { name, levels } => {
            let declaration = constant_lookup
                .find(context.constants(), name)
                .ok_or_else(|| {
                    LeafHalt::Refused(InferenceRefusal::UnknownConstant { name: name.clone() })
                })?;
            let expected = declaration.level_parameters().len();
            if levels.len() != expected {
                return Err(LeafHalt::Refused(InferenceRefusal::ConstantUniverseArity {
                    name: name.clone(),
                    expected,
                    actual: levels.len(),
                }));
            }
            if mode.is_checking() {
                validate_level_roots(term, levels, context, control, cancelled)?;
            }
            let definition_safety = declaration
                .definition_body()
                .map(|definition| definition.safety());
            if mode.refuses_unsafe_references()
                && (declaration.safety() == ConstantSafety::Unsafe
                    || definition_safety == Some(DefinitionSafety::Unsafe))
            {
                return Err(LeafHalt::Refused(InferenceRefusal::UnsafeConstant {
                    name: name.clone(),
                }));
            }
            if mode.refuses_partial_references()
                && definition_safety == Some(DefinitionSafety::Partial)
            {
                return Err(LeafHalt::Refused(InferenceRefusal::PartialConstant {
                    name: name.clone(),
                }));
            }

            if levels.is_empty()
                && declaration
                    .type_()
                    .spine_heads(declaration.type_().root())
                    .is_some()
                && wire_expr_fits_materialization(
                    declaration.type_(),
                    control.budget.materialization,
                )
            {
                if cancelled() {
                    return Err(LeafHalt::stop(InferenceStop::Materialization {
                        phase: InferencePhase::ConstantType,
                        stop: TermStop::Cancelled {
                            at: declaration.type_().root().index(),
                            polls: 1,
                            completed_steps: 0,
                        },
                        progress: control.progress,
                    }));
                }
                Ok(Dispatch::Type(declaration.type_().clone()))
            } else {
                let cache_key = simple_level_key(term.levels(), levels)
                    .map(|(len, arr)| (name.clone(), len, arr));
                if let Some(ref key) = cache_key
                    && let Some(cached) = const_cache.get(key)
                    && wire_expr_fits_materialization(cached, control.budget.materialization)
                {
                    if cancelled() {
                        return Err(LeafHalt::stop(InferenceStop::Materialization {
                            phase: InferencePhase::ConstantType,
                            stop: TermStop::Cancelled {
                                at: cached.root().index(),
                                polls: 1,
                                completed_steps: 0,
                            },
                            progress: control.progress,
                        }));
                    }
                    Ok(Dispatch::Type(cached.clone()))
                } else {
                    match instantiate_term_parameters_from_level_roots_with(
                        declaration.type_(),
                        declaration.level_parameters(),
                        term.levels(),
                        levels,
                        control.budget.materialization,
                        cancelled,
                    ) {
                        InstantiationOutcome::Complete(type_) => {
                            if let Some(key) = cache_key
                                && const_cache.len() < 4096
                            {
                                const_cache.insert(key, type_.clone());
                            }
                            Ok(Dispatch::Type(type_))
                        }
                        InstantiationOutcome::Refused(refusal) => Err(LeafHalt::Fault(
                            InferenceFault::ConstantInstantiationRefusal {
                                name: name.clone(),
                                refusal,
                            },
                        )),
                        InstantiationOutcome::Inconclusive(stop) => {
                            Err(LeafHalt::stop(InferenceStop::Materialization {
                                phase: InferencePhase::ConstantType,
                                stop,
                                progress: control.progress,
                            }))
                        }
                        InstantiationOutcome::InternalFault(fault) => {
                            Err(LeafHalt::Fault(InferenceFault::ConstantInstantiation {
                                name: name.clone(),
                                fault,
                            }))
                        }
                    }
                }
            }
        }
        ExprNode::Apply { .. } => {
            let mut cursor = root;
            let mut arguments = Vec::new();
            loop {
                let current = term.node(cursor).ok_or(LeafHalt::Fault(
                    InferenceFault::MissingExpression {
                        index: cursor.index(),
                    },
                ))?;
                let ExprNode::Apply { function, argument } = current else {
                    break;
                };
                control
                    .step(cancelled, InferencePhase::ApplicationSpine, cursor.index())
                    .map_err(LeafHalt::stop)?;
                control.progress.application_spine_nodes =
                    control.progress.application_spine_nodes.saturating_add(1);
                arguments.push(TermReference {
                    source: reference.source,
                    root: *argument,
                });
                cursor = *function;
            }
            arguments.reverse();
            Ok(Dispatch::Application {
                head: TermReference {
                    source: reference.source,
                    root: cursor,
                },
                arguments,
            })
        }
        ExprNode::Lambda { .. } => {
            let (binders, body) = collect_telescope(
                term,
                reference.source,
                root,
                TelescopeKind::Lambda,
                control,
                cancelled,
            )?;
            Ok(Dispatch::Lambda { binders, body })
        }
        ExprNode::Forall { .. } => {
            let (binders, body) = collect_telescope(
                term,
                reference.source,
                root,
                TelescopeKind::Forall,
                control,
                cancelled,
            )?;
            Ok(Dispatch::Forall { binders, body })
        }
        ExprNode::Let { .. } => {
            let (binders, body) =
                collect_let_telescope(term, reference.source, root, control, cancelled)?;
            Ok(Dispatch::Let { binders, body })
        }
        ExprNode::NatLiteral { .. } => literal_type(LITERAL_NAT, context, control, cancelled),
        ExprNode::StringLiteral(_) => literal_type(LITERAL_STRING, context, control, cancelled),
        ExprNode::Projection {
            structure_name,
            index,
            expression,
        } => Ok(Dispatch::Projection {
            state: Box::new(ProjectionState {
                structure_name: structure_name.clone(),
                index: *index,
                scrutinee: TermReference {
                    source: reference.source,
                    root: *expression,
                },
            }),
        }),
        ExprNode::Metadata { .. } => Err(LeafHalt::Fault(InferenceFault::ResidualMetadata {
            index: root.index(),
        })),
    }
}

struct InferenceEngine<'a> {
    allow_proof_conversion: bool,
    // The initial context stays borrowed. Only a scoped let needs a private
    // reduction overlay; push/pop are amortized O(1), not a context clone per binder.
    reduction: Cow<'a, WhnfContext>,
    input: &'a WireExpr,
    context: &'a InferenceContext,
    mode: InferenceMode,
    control: &'a mut Control,
    cancelled: &'a mut dyn FnMut() -> bool,
    generated: Vec<Option<Arc<WireExpr>>>,
    generated_origins: Vec<Option<Vec<Option<TermReference>>>>,
    live_generated_nodes: usize,
    scoped_locals: BTreeMap<WireName, Arc<WireExpr>>,
    in_flight_assumptions: crate::whnf::memo::FastHashSet<WireName>,
    assumption_pool: AssumptionPool,
    /// Compact materialized `WireExpr` cache for closed (`external_bound_span == 0`)
    /// telescope domains keyed by canonical origin, avoiding repeated full-subterm
    /// copies across sibling binders over the same domain.
    closed_domains: crate::whnf::memo::FastHashMap<TermReference, Arc<WireExpr>>,
    closed_domains_nodes: usize,
    reserved_names: Option<BTreeSet<WireName>>,
    next_local_identity: u64,
    continuations: Vec<Continuation>,
    /// Per-node facts of each arena, derived once per arena rather than once
    /// per subterm dispatched from it.
    arena_facts: crate::whnf::memo::FastHashMap<ArenaSource, Arc<Vec<TermFacts>>>,
    /// Bottom-up structural hashes for each arena, derived lazily once per arena.
    arena_hashes: crate::whnf::memo::FastHashMap<ArenaSource, Arc<Vec<u64>>>,
    /// The type of every reference already inferred in this run. Arenas are
    /// immutable and append-only, so a reference denotes one term for the whole
    /// run, and it is dispatched only inside the scope of the locals it names:
    /// a subterm shared in the input is inferred once, not once per occurrence.
    // Projection sort queries use infer-only inside a checking run. A result
    // that skipped argument or safety checks cannot discharge a checking query.
    inferred_types: BoundedInferredTypes,
    /// Bounded structural cache of inferred types for closed-under-bvar compound
    /// subterms (handles identical subterms opened from different de Bruijn depths).
    structural_inferred: StructuralInferredCache,
    /// Bounded positive conversion memo across `compare_domain` / `compare_let_value`
    /// queries of this run (eliminates repeated proof-conversion work on shared
    /// instance diamonds).
    domain_conversions: proof_conversion::DomainEqualityCache,
    /// Congruence- and transitivity-closed positive equivalence manager persisted
    /// across `def_eq` and `proof_conversion` calls of this run (mirroring the
    /// pin's `type_checker::m_eqv_manager`).
    proof_conv_equiv: proof_conversion::EquivManager,
    /// Monotonic fresh-local counter shared across all `proof_conversion` calls
    /// of this run so `_fln_proof_conversion.<N>` names are never reused with
    /// different binder types while `proof_conv_equiv` retains prior merges.
    proof_conv_next_local: u64,
    /// Persistent type-inference and WHNF caches shared across all
    /// `proof_conversion` calls of one inference run.
    proof_conv_caches: proof_conversion::ProofConvCaches,
    /// Shared argument comparison memo for `def_eq` calls, scoped to `argument_memo_bindings`.
    argument_memo: ArgumentMemo,
    argument_memo_bindings: Vec<FreeBinding>,
    /// Cached instantiated constant types for simple universe level arguments.
    const_type_cache: ConstInstCache,
    /// Direct-mapped constant lookup cache for this immutable environment.
    constant_lookup: crate::environment::ConstantLookupCache,
    /// Cached scoped `InferenceContext` for `proof_conversion`, invalidated when
    /// `scoped_locals` or `reduction.free_bindings()` changes.
    proof_conv_context: Option<InferenceContext>,
    /// Monotonic superset of reserved free names across `context.locals()` and
    /// every scoped local ever observed by `proof_conversion`.
    proof_conv_reserved: Option<Arc<BTreeSet<WireName>>>,
    /// Scoped local names whose `type_` and `let` value have already been scanned
    /// into `proof_conv_reserved` (each scoped local gets a unique fresh name).
    proof_conv_scanned_locals: crate::whnf::memo::FastHashSet<WireName>,
}

enum TelescopeSchedule {
    Query {
        continuation: Continuation,
        reference: TermReference,
    },
}

fn reserve_free_names_in_term(
    term: &WireExpr,
    names: &mut BTreeSet<WireName>,
    control: &mut Control,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<(), LeafHalt> {
    for (index, node) in term.nodes().iter().enumerate() {
        control
            .step(cancelled, InferencePhase::LocalIdentity, index)
            .map_err(LeafHalt::stop)?;
        let ExprNode::Free { name } = node else {
            continue;
        };
        if names.insert(name.clone()) {
            control.progress.reserved_free_names =
                control.progress.reserved_free_names.saturating_add(1);
        }
    }
    Ok(())
}

impl<'a> InferenceEngine<'a> {
    fn initialize_reserved_names(&mut self) -> Result<(), LeafHalt> {
        if self.reserved_names.is_some() {
            return Ok(());
        }

        let mut names = BTreeSet::new();
        reserve_free_names_in_term(self.input, &mut names, self.control, self.cancelled)?;
        self.reserved_names = Some(names);
        Ok(())
    }

    fn fresh_local_name(&mut self) -> Result<WireName, LeafHalt> {
        self.initialize_reserved_names()?;
        loop {
            self.control
                .step(
                    self.cancelled,
                    InferencePhase::LocalIdentity,
                    usize::try_from(self.next_local_identity).unwrap_or(usize::MAX),
                )
                .map_err(LeafHalt::stop)?;
            self.control.progress.local_identity_candidates = self
                .control
                .progress
                .local_identity_candidates
                .saturating_add(1);
            let candidate = WireName::from_parts(vec![
                NamePart::Text("_fln_checker_local".to_owned()),
                NamePart::Numeric {
                    value: self.next_local_identity,
                    overflowed: false,
                },
            ]);
            self.next_local_identity = self
                .next_local_identity
                .checked_add(1)
                .ok_or(LeafHalt::Fault(InferenceFault::FreshLocalIdentityExhausted))?;
            let constants = self.context.constants();
            if constants.find(&candidate).is_some()
                || constants.has_free_name(&candidate)
                || self.context.has_reserved_local_name(&candidate)
            {
                continue;
            }
            let names = self
                .reserved_names
                .as_mut()
                .ok_or(LeafHalt::Fault(InferenceFault::FreshLocalIdentityExhausted))?;
            if names.insert(candidate.clone()) {
                self.control.progress.reserved_free_names =
                    self.control.progress.reserved_free_names.saturating_add(1);
                return Ok(candidate);
            }
        }
    }

    #[inline(never)]
    fn acquire_assumption_local(&mut self, domain: &Arc<WireExpr>) -> Result<WireName, LeafHalt> {
        let hash = domain.cached_hash();
        if let Some(reused) = self.assumption_pool.find_available(
            hash,
            domain,
            &self.scoped_locals,
            &self.in_flight_assumptions,
        ) {
            self.control
                .step(
                    self.cancelled,
                    InferencePhase::LocalIdentity,
                    usize::try_from(self.next_local_identity).unwrap_or(usize::MAX),
                )
                .map_err(LeafHalt::stop)?;
            self.control.progress.local_identity_candidates = self
                .control
                .progress
                .local_identity_candidates
                .saturating_add(1);
            return Ok(reused);
        }
        let fresh = self.fresh_local_name()?;
        self.assumption_pool.record(hash, domain, fresh.clone());
        Ok(fresh)
    }

    fn store_generated(&mut self, term: Arc<WireExpr>) -> TermReference {
        let generation = self.generated.len();
        let root = term.root();
        self.live_generated_nodes = self.live_generated_nodes.saturating_add(term.nodes().len());
        self.generated.push(Some(term));
        self.generated_origins.push(None);
        TermReference {
            source: ArenaSource::Generated(generation),
            root,
        }
    }

    fn store_generated_with_origins(
        &mut self,
        term: Arc<WireExpr>,
        origins: Vec<Option<TermReference>>,
    ) -> TermReference {
        let generation = self.generated.len();
        let root = term.root();
        self.live_generated_nodes = self.live_generated_nodes.saturating_add(term.nodes().len());
        self.generated.push(Some(term));
        self.generated_origins.push(Some(origins));
        TermReference {
            source: ArenaSource::Generated(generation),
            root,
        }
    }

    /// Release closed-scope origin tables immediately, and when live generated
    /// arena nodes exceed 2M, also sweep closed-scope arenas/facts/hashes.
    /// No outer continuation can hold a `TermReference` into `gen_mark..`.
    fn sweep_generated_scope(&mut self, gen_mark: usize) {
        const SWEEP_THRESHOLD_NODES: usize = 2 << 20;
        let end = self.generated.len();
        if gen_mark >= end {
            return;
        }
        for slot in &mut self.generated_origins[gen_mark..end] {
            *slot = None;
        }
        if self.live_generated_nodes > SWEEP_THRESHOLD_NODES {
            for g in gen_mark..end {
                if let Some(arena) = self.generated[g].take() {
                    self.live_generated_nodes = self
                        .live_generated_nodes
                        .saturating_sub(arena.nodes().len());
                    let src = ArenaSource::Generated(g);
                    self.arena_facts.remove(&src);
                    self.arena_hashes.remove(&src);
                }
            }
        }
    }

    fn canonical_origin(&self, reference: TermReference) -> TermReference {
        if let ArenaSource::Generated(generation) = reference.source
            && let Some(Some(origins)) = self.generated_origins.get(generation)
            && let Some(Some(origin)) = origins.get(reference.root.index())
        {
            return *origin;
        }
        reference
    }

    fn materialize_free_reference(&mut self, name: &WireName) -> Result<TermReference, LeafHalt> {
        let term = map_materialization(
            materialize_free(name, self.control.budget.materialization, self.cancelled),
            InferencePhase::LocalIdentity,
            self.control.progress,
        )?;
        Ok(self.store_generated(Arc::new(term)))
    }

    fn materialize_telescope_subterm(
        &mut self,
        reference: TermReference,
        binders: &[TelescopeBinder],
        phase: InferencePhase,
    ) -> Result<(WireExpr, Vec<Option<TermReference>>), LeafHalt> {
        let facts = self.facts_of(reference.source)?;
        let external_bound_span = facts
            .get(reference.root.index())
            .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression {
                index: reference.root.index(),
            }))?
            .external_bound_span;
        let needed = usize::try_from(external_bound_span).map_err(|_| {
            LeafHalt::Fault(InferenceFault::LooseBoundVariables {
                external_bound_span,
            })
        })?;
        if needed > binders.len() {
            return Err(LeafHalt::Fault(InferenceFault::LooseBoundVariables {
                external_bound_span,
            }));
        }

        let source = inference_arena(self.input, &self.generated, reference.source)?;
        if needed == 0 {
            let (result, copy_origins) = map_materialization(
                copy_compact_subterm_with_closed_origins(
                    source,
                    reference.root,
                    self.control.budget.materialization,
                    self.cancelled,
                ),
                phase,
                self.control.progress,
            )?;
            let origins = copy_origins
                .into_iter()
                .map(|maybe_id| {
                    maybe_id.map(|orig_id| {
                        self.canonical_origin(TermReference {
                            source: reference.source,
                            root: orig_id,
                        })
                    })
                })
                .collect();
            return Ok((result, origins));
        }

        // These locals were materialized from exactly their local_name when
        // installed. Open the active suffix directly from `source` at
        // `reference.root` in one traversal, avoiding an intermediate copy and
        // inspection pass.
        let first = binders.len() - needed;
        let mut names = Vec::with_capacity(needed);
        for binder in &binders[first..] {
            self.control
                .poll(self.cancelled, phase, reference.root.index())
                .map_err(LeafHalt::stop)?;
            let replacement =
                inference_arena(self.input, &self.generated, binder.local_reference.source)?;
            let Some(ExprNode::Free { name }) = replacement.node(binder.local_reference.root)
            else {
                return Err(LeafHalt::Fault(InferenceFault::Materialization {
                    phase,
                    fault: TermFault::MissingExpression {
                        input: TermInput::Replacement,
                        index: binder.local_reference.root.index(),
                    },
                }));
            };
            debug_assert_eq!(name, &binder.local_name);
            names.push(name);
        }
        let (opened, open_origins) = map_materialization(
            open_bound_telescope_subterm_with_closed_origins(
                source,
                reference.root,
                &names,
                self.control.budget.materialization,
                self.cancelled,
            ),
            phase,
            self.control.progress,
        )?;
        let origins = open_origins
            .into_iter()
            .map(|maybe_orig| {
                maybe_orig.map(|orig_id| {
                    self.canonical_origin(TermReference {
                        source: reference.source,
                        root: orig_id,
                    })
                })
            })
            .collect();
        Ok((opened, origins))
    }

    fn install_telescope_binder(
        &mut self,
        state: &mut TelescopeState,
        domain: Arc<WireExpr>,
        local_name: WireName,
        local_reference: TermReference,
    ) -> Result<(), LeafHalt> {
        let source = state
            .sources
            .get(state.next)
            .ok_or(LeafHalt::Fault(InferenceFault::EmptyWorklist))?;
        // Resolve the materialized domain to its TYPE (via materialize_reference,
        // which already recursively resolves every Free local to its registered
        // type and walks App/Forall/Lambda subterms). Storing the raw Free
        // form made compare_domain compare concrete inferred types against Free
        // locals — the quick def-eq has no rule for that pair, and the
        // Init.Prelude item 15 [HEq] member preamble defers on exactly this
        // comparison. Storing the inferred TYPE gives every consumer of
        // scoped_locals a canonical concrete form.
        let stored_type = Arc::clone(&domain);
        if self
            .scoped_locals
            .insert(local_name.clone(), stored_type)
            .is_some()
        {
            return Err(LeafHalt::Fault(InferenceFault::ScopedLocalCollision {
                name: local_name,
            }));
        }
        self.proof_conv_context = None;
        state.binders.push(TelescopeBinder {
            display_name: source.display_name.clone(),
            style: source.style,
            local_name,
            local_reference,
            domain,
        });
        state.next = state.next.saturating_add(1);
        Ok(())
    }

    fn schedule_telescope(
        &mut self,
        mut state: Box<TelescopeState>,
    ) -> Result<TelescopeSchedule, LeafHalt> {
        const MAX_CLOSED_DOMAINS: usize = 4096;
        const MAX_CLOSED_DOMAIN_NODES: usize = 2 << 20;
        while state.next < state.sources.len() {
            let source_domain = state
                .sources
                .get(state.next)
                .ok_or(LeafHalt::Fault(InferenceFault::EmptyWorklist))?
                .domain;
            let phase = state.kind.domain_phase();
            self.control
                .step(self.cancelled, phase, source_domain.root.index())
                .map_err(LeafHalt::stop)?;
            let domain_facts = self.facts_of(source_domain.source)?;
            let domain_closed = domain_facts
                .get(source_domain.root.index())
                .is_some_and(|fact| fact.external_bound_span == 0);
            let (domain_is_sort_many_levels, source_fits) = {
                let domain_arena =
                    inference_arena(self.input, &self.generated, source_domain.source)?;
                let sort_many = matches!(
                    domain_arena.node(source_domain.root),
                    Some(ExprNode::Sort { .. })
                ) && domain_arena.levels().len() > 16;
                let fits = domain_closed
                    && wire_expr_fits_materialization(
                        domain_arena,
                        self.control.budget.materialization,
                    );
                (sort_many, fits)
            };
            let (domain, domain_reference) = if source_fits {
                let domain_key = self.canonical_origin(source_domain);
                let domain = if let Some(cached) = self.closed_domains.get(&domain_key) {
                    if (self.cancelled)() {
                        return Err(LeafHalt::stop(InferenceStop::Materialization {
                            phase,
                            stop: TermStop::Cancelled {
                                at: source_domain.root.index(),
                                polls: 1,
                                completed_steps: 0,
                            },
                            progress: self.control.progress,
                        }));
                    }
                    Arc::clone(cached)
                } else {
                    let source_arena =
                        inference_arena(self.input, &self.generated, source_domain.source)?;
                    let copied = map_materialization(
                        copy_compact_subterm_with(
                            source_arena,
                            source_domain.root,
                            self.control.budget.materialization,
                            self.cancelled,
                        ),
                        phase,
                        self.control.progress,
                    )?;
                    let domain = Arc::new(copied);
                    let nodes = domain.nodes().len().max(1);
                    if self.closed_domains.len() < MAX_CLOSED_DOMAINS
                        && self.closed_domains_nodes.saturating_add(nodes)
                            <= MAX_CLOSED_DOMAIN_NODES
                    {
                        self.closed_domains.insert(domain_key, Arc::clone(&domain));
                        self.closed_domains_nodes = self.closed_domains_nodes.saturating_add(nodes);
                    }
                    domain
                };
                let domain_reference = if domain_is_sort_many_levels {
                    self.store_generated(Arc::clone(&domain))
                } else {
                    source_domain
                };
                (domain, domain_reference)
            } else {
                let (domain, domain_origins) =
                    self.materialize_telescope_subterm(source_domain, &state.binders, phase)?;
                let domain = Arc::new(domain);
                let domain_reference =
                    self.store_generated_with_origins(Arc::clone(&domain), domain_origins);
                (domain, domain_reference)
            };
            let local_name = self.acquire_assumption_local(&domain)?;
            let local_reference = self.materialize_free_reference(&local_name)?;

            if state.kind == TelescopeKind::Forall || self.mode.is_checking() {
                self.in_flight_assumptions.insert(local_name.clone());
                state.kind.record_domain_query(&mut self.control.progress);
                return Ok(TelescopeSchedule::Query {
                    continuation: Continuation::TelescopeDomain {
                        state,
                        domain,
                        local_name,
                        local_reference,
                    },
                    reference: domain_reference,
                });
            }

            self.install_telescope_binder(&mut state, domain, local_name, local_reference)?;
        }

        let phase = state.kind.body_phase();
        self.control
            .step(self.cancelled, phase, state.body.root.index())
            .map_err(LeafHalt::stop)?;
        let body_facts = self.facts_of(state.body.source)?;
        let body_closed = body_facts
            .get(state.body.root.index())
            .is_some_and(|fact| fact.external_bound_span == 0);
        let body_fits = {
            let body_arena = inference_arena(self.input, &self.generated, state.body.source)?;
            body_closed
                && !(matches!(
                    body_arena.node(state.body.root),
                    Some(ExprNode::Sort { .. })
                ) && body_arena.levels().len() > 16)
                && wire_expr_fits_materialization(body_arena, self.control.budget.materialization)
        };
        let reference = if body_fits {
            if (self.cancelled)() {
                return Err(LeafHalt::stop(InferenceStop::Materialization {
                    phase,
                    stop: TermStop::Cancelled {
                        at: state.body.root.index(),
                        polls: 1,
                        completed_steps: 0,
                    },
                    progress: self.control.progress,
                }));
            }
            state.body
        } else {
            let (body, body_origins) =
                self.materialize_telescope_subterm(state.body, &state.binders, phase)?;
            self.store_generated_with_origins(Arc::new(body), body_origins)
        };
        state.kind.record_body_query(&mut self.control.progress);
        Ok(TelescopeSchedule::Query {
            continuation: Continuation::TelescopeBody { state },
            reference,
        })
    }

    /// KR-109: materialize the let subterm at `reference` under the locals
    /// already installed.
    ///
    /// A let binder's declared type and value are both open in the binders to
    /// their left, exactly as a telescope domain is, so the substitution walk is
    /// the same one — reused rather than re-implemented, since a second copy of
    /// the loose-bvar accounting is a place for the two to disagree.
    fn materialize_let_subterm(
        &mut self,
        reference: TermReference,
        binders: &[LetBinder],
        phase: InferencePhase,
    ) -> Result<(WireExpr, Vec<Option<TermReference>>), LeafHalt> {
        let carriers: Vec<TelescopeBinder> = binders
            .iter()
            .map(|binder| TelescopeBinder {
                display_name: binder.local_name.clone(),
                style: BinderStyle::Default,
                local_name: binder.local_name.clone(),
                local_reference: binder.local_reference,
                domain: Arc::clone(&binder.declared_type),
            })
            .collect();
        self.materialize_telescope_subterm(reference, &carriers, phase)
    }

    /// KR-109: bind the let local to its DECLARED type.
    ///
    /// The local carries the declared type and not the value's inferred type,
    /// because the two are only definitionally equal and KR-102 must read back
    /// the type the term declared.
    fn install_let_binder(&mut self, state: &mut LetState) -> Result<(), LeafHalt> {
        let pending = state
            .pending
            .take()
            .ok_or(LeafHalt::Fault(InferenceFault::EmptyWorklist))?;
        if self
            .scoped_locals
            .insert(
                pending.local_name.clone(),
                Arc::clone(&pending.declared_type),
            )
            .is_some()
        {
            return Err(LeafHalt::Fault(InferenceFault::ScopedLocalCollision {
                name: pending.local_name,
            }));
        }
        self.reduction
            .to_mut()
            .push_scoped_binding(FreeBinding::from_shared(
                pending.local_name.clone(),
                Arc::clone(&pending.value),
            ));
        self.proof_conv_context = None;
        state.binders.push(LetBinder {
            local_name: pending.local_name,
            local_reference: pending.local_reference,
            declared_type: pending.declared_type,
            value: pending.value,
        });
        state.next = state.next.saturating_add(1);
        Ok(())
    }

    /// KR-109: schedule the next outstanding query for a let telescope.
    ///
    /// Per binder this is two queries in order — the declared type, then the
    /// value — and after the last binder, the body.
    #[inline(never)]
    fn schedule_let(&mut self, mut state: Box<LetState>) -> Result<TelescopeSchedule, LeafHalt> {
        if state.next < state.sources.len() {
            let source = state
                .sources
                .get(state.next)
                .ok_or(LeafHalt::Fault(InferenceFault::EmptyWorklist))?;
            let declared_reference = source.declared_type;
            let value_reference = source.value;
            self.control
                .step(
                    self.cancelled,
                    InferencePhase::LetDeclaredType,
                    declared_reference.root.index(),
                )
                .map_err(LeafHalt::stop)?;
            let (declared_type, declared_origins) = self.materialize_let_subterm(
                declared_reference,
                &state.binders,
                InferencePhase::LetDeclaredType,
            )?;
            let declared_type = Arc::new(declared_type);
            let (value, value_origins) = self.materialize_let_subterm(
                value_reference,
                &state.binders,
                InferencePhase::LetValue,
            )?;
            let value = Arc::new(value);
            let query =
                self.store_generated_with_origins(Arc::clone(&declared_type), declared_origins);
            let local_name = self.fresh_local_name()?;
            let local_reference = self.materialize_free_reference(&local_name)?;
            if state.pending.is_some() {
                return Err(LeafHalt::Fault(InferenceFault::EmptyWorklist));
            }
            state.pending = Some(LetPending {
                declared_type,
                value,
                value_origins,
                local_name,
                local_reference,
            });
            return Ok(TelescopeSchedule::Query {
                continuation: Continuation::LetDeclaredType { state },
                reference: query,
            });
        }

        self.control
            .step(
                self.cancelled,
                InferencePhase::LetBody,
                state.body.root.index(),
            )
            .map_err(LeafHalt::stop)?;
        let (body, body_origins) =
            self.materialize_let_subterm(state.body, &state.binders, InferencePhase::LetBody)?;
        let reference = self.store_generated_with_origins(Arc::new(body), body_origins);
        Ok(TelescopeSchedule::Query {
            continuation: Continuation::LetBody { state },
            reference,
        })
    }

    /// KR-109: enter a let telescope.
    ///
    /// `#[inline(never)]` and split out of `run` deliberately. `run` is ONE
    /// frame on a 64 KiB budget shared with every rule, and inlining these arms
    /// grew that frame enough to overflow
    /// `fifty_thousand_binder_forall_telescope_fits_a_64k_stack` — a forall test
    /// this slice does not otherwise touch. Measured at HEAD and after.
    #[inline(never)]
    fn begin_let(
        &mut self,
        binders: Vec<LetBinderSource>,
        body: TermReference,
    ) -> Result<TermReference, LeafHalt> {
        let state = Box::new(LetState {
            sources: binders,
            body,
            binders: Vec::new(),
            next: 0,
            gen_mark: self.generated.len(),
            pending: None,
        });
        let TelescopeSchedule::Query {
            continuation,
            reference,
        } = self.schedule_let(state)?;
        self.continuations.push(continuation);
        Ok(reference)
    }

    /// KR-109: the declared type's own type must reduce to a Sort.
    ///
    /// Runs in BOTH modes: the value is substituted into the result, so an
    /// annotation that is not a type would put an ill-typed term into a type
    /// even when only inferring.
    #[inline(never)]
    fn after_let_declared_type(
        &mut self,
        mut state: Box<LetState>,
        declared_type_type: &WireExpr,
    ) -> Result<TermReference, LeafHalt> {
        self.ensure_sort(
            InferenceSortSite::LetBinder { binder: state.next },
            declared_type_type,
            false,
        )?;
        let (value, value_origins) = {
            let pending = state
                .pending
                .as_mut()
                .ok_or(LeafHalt::Fault(InferenceFault::EmptyWorklist))?;
            (
                Arc::clone(&pending.value),
                std::mem::take(&mut pending.value_origins),
            )
        };
        let query = self.store_generated_with_origins(value, value_origins);
        self.continuations.push(Continuation::LetValue { state });
        Ok(query)
    }

    /// KR-109: the value's inferred type must be defeq to the declared type;
    /// then the binder is installed and the next query scheduled.
    #[inline(never)]
    fn after_let_value(
        &mut self,
        mut state: Box<LetState>,
        value_type: &WireExpr,
    ) -> Result<TermReference, LeafHalt> {
        let declared = {
            let pending = state
                .pending
                .as_ref()
                .ok_or(LeafHalt::Fault(InferenceFault::EmptyWorklist))?;
            Arc::clone(&pending.declared_type)
        };
        self.compare_let_value(state.next, value_type, &declared)?;
        self.install_let_binder(&mut state)?;
        let TelescopeSchedule::Query {
            continuation,
            reference,
        } = self.schedule_let(state)?;
        self.continuations.push(continuation);
        Ok(reference)
    }

    /// KR-109: the value's inferred type must be definitionally equal to the
    /// declared type. Every outcome stays in its own class.
    #[inline(never)]
    fn compare_let_value(
        &mut self,
        binder: usize,
        actual: &WireExpr,
        declared: &WireExpr,
    ) -> Result<(), LeafHalt> {
        self.control
            .step(self.cancelled, InferencePhase::LetValueComparison, binder)
            .map_err(LeafHalt::stop)?;
        self.control.progress.defeq_queries = self.control.progress.defeq_queries.saturating_add(1);
        if actual.alpha_eq(declared)
            && u64::try_from(actual.nodes().len()).unwrap_or(u64::MAX)
                <= self.control.budget.defeq.quick.max_comparisons
            && u64::try_from(actual.levels().len())
                .unwrap_or(u64::MAX)
                .saturating_mul(2)
                <= self.control.budget.defeq.quick.max_level_arena_nodes
        {
            if (self.cancelled)() {
                return Err(LeafHalt::stop(InferenceStop::LetValueDefEq {
                    binder,
                    stop: Box::new(DefEqStop::Quick(QuickDefEqStop::Cancelled {
                        polls: 1,
                        completed_comparisons: 0,
                    })),
                    progress: self.control.progress,
                }));
            }
            return Ok(());
        }
        let cache_fp = proof_conversion::PairSet::fingerprint(actual, declared);
        let remaining_steps = self
            .control
            .budget
            .max_steps
            .saturating_sub(self.control.progress.steps);
        if self
            .domain_conversions
            .get(cache_fp, actual, declared)
            .is_some_and(|needed| remaining_steps >= needed)
        {
            return Ok(());
        }
        let (preflight_budget, preflight_capped) = if self.allow_proof_conversion {
            untyped_preflight_budget(self.control.budget.defeq)
        } else {
            (self.control.budget.defeq, false)
        };
        let mut saw_cancellation = false;
        let outcome = {
            let cancelled = &mut *self.cancelled;
            let mut observed = || {
                let stop = cancelled();
                saw_cancellation |= stop;
                stop
            };
            def_eq_before_typed_with(
                actual,
                declared,
                self.reduction.as_ref(),
                preflight_budget,
                &mut observed,
            )
        };
        let outcome = if preflight_capped
            && !saw_cancellation
            && let DefEqOutcome::Inconclusive(ref stop) = outcome
            && stop.missing_theorem_body().is_none()
        {
            let steps_before = self.control.progress.steps;
            if self.proof_conversion(actual, declared)? {
                let steps_needed = self.control.progress.steps.saturating_sub(steps_before);
                self.domain_conversions
                    .insert(cache_fp, actual, declared, steps_needed);
                return Ok(());
            }
            def_eq_before_typed_with(
                actual,
                declared,
                self.reduction.as_ref(),
                self.control.budget.defeq,
                &mut *self.cancelled,
            )
        } else {
            outcome
        };
        match outcome {
            DefEqOutcome::Equal(_) => {
                self.domain_conversions
                    .insert(cache_fp, actual, declared, 0);
                self.proof_conv_equiv
                    .add_equiv(actual, declared, &mut || (self.cancelled)());
                Ok(())
            }
            DefEqOutcome::NotEqual { mismatch, .. } => {
                Err(LeafHalt::Refused(InferenceRefusal::LetValueTypeMismatch {
                    binder,
                    mismatch,
                }))
            }
            DefEqOutcome::Deferred { need, .. } => {
                let steps_before = self.control.progress.steps;
                if self.proof_conversion(actual, declared)? {
                    let steps_needed = self.control.progress.steps.saturating_sub(steps_before);
                    self.domain_conversions
                        .insert(cache_fp, actual, declared, steps_needed);
                    return Ok(());
                }
                Err(LeafHalt::Deferred(InferenceDeferred::LetValueConversion {
                    binder,
                    need,
                }))
            }
            DefEqOutcome::Refused { side, refusal, .. } => Err(LeafHalt::Refused(
                InferenceRefusal::LetValueConversionRefusal {
                    binder,
                    side,
                    refusal,
                },
            )),
            DefEqOutcome::Inconclusive(stop) => {
                if stop.missing_theorem_body().is_some() {
                    let steps_before = self.control.progress.steps;
                    if self.proof_conversion(actual, declared)? {
                        let steps_needed = self.control.progress.steps.saturating_sub(steps_before);
                        self.domain_conversions
                            .insert(cache_fp, actual, declared, steps_needed);
                        return Ok(());
                    }
                }
                Err(LeafHalt::stop(InferenceStop::LetValueDefEq {
                    binder,
                    stop: Box::new(stop),
                    progress: self.control.progress,
                }))
            }
            DefEqOutcome::InternalFault(fault) => {
                Err(LeafHalt::Fault(InferenceFault::LetValueDefEq {
                    binder,
                    fault,
                }))
            }
        }
    }

    /// KR-109: complete the let by ZETA-SUBSTITUTING each bound value into the
    /// body's inferred type, innermost binder first.
    ///
    /// This is the whole difference between KR-109 and KR-107: a lambda
    /// ABSTRACTS its binder into a Pi, while a let is transparent to typing, so
    /// the value flows into the type and the internal local must not survive.
    #[inline(never)]
    fn complete_let(&mut self, state: LetState, body_type: WireExpr) -> Result<WireExpr, LeafHalt> {
        let mut result = self.cheap_beta_reduce(body_type)?;
        for binder in state.binders.iter().rev() {
            self.control
                .step(self.cancelled, InferencePhase::LetZeta, state.binders.len())
                .map_err(LeafHalt::stop)?;
            result = map_materialization(
                substitute_free_with(
                    &result,
                    &binder.local_name,
                    &binder.value,
                    self.control.budget.materialization,
                    &mut *self.cancelled,
                ),
                InferencePhase::LetZeta,
                self.control.progress,
            )?;
        }
        self.remove_let_locals(&state.binders)?;
        self.sweep_generated_scope(state.gen_mark);
        Ok(result)
    }

    /// KR-112: reduce the scrutinee's inferred type so the structure is visible.
    #[inline(never)]
    fn projection_whnf(&mut self, type_: &WireExpr) -> Result<WireExpr, LeafHalt> {
        self.control
            .step(self.cancelled, InferencePhase::ProjectionWhnf, 0)
            .map_err(LeafHalt::stop)?;
        self.control.progress.whnf_queries = self.control.progress.whnf_queries.saturating_add(1);
        match whnf_with(
            type_,
            self.reduction.as_ref(),
            self.control.budget.whnf,
            &mut *self.cancelled,
        ) {
            WhnfOutcome::Complete(result) => Ok(result.term),
            WhnfOutcome::Refused(refusal) => {
                Err(LeafHalt::Refused(InferenceRefusal::ReductionRefusal {
                    argument: 0,
                    refusal,
                }))
            }
            WhnfOutcome::Inconclusive(stop) => Err(LeafHalt::stop(InferenceStop::Whnf {
                argument: 0,
                stop: Box::new(stop),
                progress: self.control.progress,
            })),
            WhnfOutcome::InternalFault(fault) => {
                Err(LeafHalt::Fault(InferenceFault::Whnf { argument: 0, fault }))
            }
        }
    }

    /// KR-112: the field type of a projection.
    ///
    /// The structure metadata is CALLER-SUPPLIED through the reduction context's
    /// projection rules -- not derived from the environment and not validated by
    /// it -- so every field of a rule is untrusted input here, and each way it can
    /// be wrong gets its own typed outcome rather than a shared generic rejection.
    ///
    /// Reduce the scrutinee's type to an application of the named structure; take
    /// the rule's constructor and parameter count; instantiate the constructor's
    /// telescope with the structure's own arguments for the parameters, then with
    /// a projection of the SAME scrutinee for each earlier field, because a later
    /// field's type may mention an earlier one. The requested field's domain is
    /// the answer.
    ///
    /// The rule's constructor must be declared with `ConstantKind::Constructor`.
    ///
    /// **KR-112 originally disclosed this as unenforceable, and that disclosure was
    /// FALSE.** `ConstantDeclaration::kind` exists (`environment.rs:161`) and always
    /// did; the search that "established" its absence was `pub fn kind`, which
    /// cannot match a `pub const fn`. A scan that could not find the thing was read
    /// as proof the thing was missing, and the wrong conclusion travelled into a
    /// code comment, a bead, a coverage row and a routed message. The check is
    /// implemented below rather than merely un-disclosed: the honest repair for an
    /// excuse that was never true is the work it excused.
    #[inline(never)]
    fn complete_projection(
        &mut self,
        state: ProjectionState,
        scrutinee_type: &WireExpr,
    ) -> Result<Advance, LeafHalt> {
        let reduced = self.projection_whnf(scrutinee_type)?;

        let mut cursor = reduced.root();
        let mut arguments: Vec<ExprId> = Vec::new();
        while let Some(ExprNode::Apply { function, argument }) = reduced.node(cursor) {
            arguments.push(*argument);
            cursor = *function;
        }
        arguments.reverse();
        let levels: Vec<LevelId> = match reduced.node(cursor) {
            Some(ExprNode::Constant { name, levels }) if *name == state.structure_name => {
                levels.to_vec()
            }
            _ => {
                return Err(LeafHalt::Refused(
                    InferenceRefusal::ProjectionStructureMismatch {
                        expected: state.structure_name,
                    },
                ));
            }
        };

        // The caller's registry is the untrusted-input surface; when it lacks
        // the rule, KR-112's condition is derivable from the staged
        // environment itself: a single-constructor inductive names its own
        // constructor. `Init.Add.add` needs exactly this (fln-51y8 item 138).
        let derived_rule;
        let rule = match self
            .context
            .reduction()
            .projection_rules()
            .iter()
            .find(|candidate| *candidate.structure_name() == state.structure_name)
        {
            Some(rule) => rule,
            None => {
                derived_rule = crate::whnf::derive_projection_rule(
                    self.context.constants(),
                    &state.structure_name,
                )
                .ok_or(LeafHalt::Refused(
                    InferenceRefusal::ProjectionRuleMissing {
                        structure: state.structure_name.clone(),
                    },
                ))?;
                &derived_rule
            }
        };
        let parameters = rule.parameter_count();
        let constructor_name = rule.constructor_name().clone();
        if parameters > arguments.len() {
            return Err(LeafHalt::Refused(
                InferenceRefusal::ProjectionArityExceeded {
                    structure: state.structure_name,
                    needed: parameters,
                    available: arguments.len(),
                },
            ));
        }

        let declaration =
            self.context
                .constants()
                .find(&constructor_name)
                .ok_or(LeafHalt::Refused(InferenceRefusal::UnknownConstant {
                    name: constructor_name.clone(),
                }))?;
        // KR-112: the projection rule is CALLER-SUPPLIED, so a rule naming a
        // constant that is not a constructor is untrusted input rather than an
        // internal inconsistency. Refuse it in its own right.
        if declaration.kind() != ConstantKind::Constructor {
            return Err(LeafHalt::Refused(
                InferenceRefusal::ProjectionConstructorKind {
                    constructor: constructor_name,
                },
            ));
        }
        if declaration.level_parameters().len() != levels.len() {
            return Err(LeafHalt::Refused(InferenceRefusal::ConstantUniverseArity {
                name: constructor_name,
                expected: declaration.level_parameters().len(),
                actual: levels.len(),
            }));
        }
        let constructor_type = match instantiate_term_parameters_from_level_roots_with(
            declaration.type_(),
            declaration.level_parameters(),
            reduced.levels(),
            &levels,
            self.control.budget.materialization,
            self.cancelled,
        ) {
            InstantiationOutcome::Complete(type_) => type_,
            InstantiationOutcome::Refused(refusal) => {
                return Err(LeafHalt::Fault(
                    InferenceFault::ConstantInstantiationRefusal {
                        name: constructor_name,
                        refusal,
                    },
                ));
            }
            InstantiationOutcome::Inconclusive(stop) => {
                return Err(LeafHalt::stop(InferenceStop::Materialization {
                    phase: InferencePhase::ProjectionField,
                    stop,
                    progress: self.control.progress,
                }));
            }
            InstantiationOutcome::InternalFault(fault) => {
                return Err(LeafHalt::Fault(InferenceFault::ConstantInstantiation {
                    name: constructor_name,
                    fault,
                }));
            }
        };

        // The projection rule can be supplied by a low-level caller. It does
        // not establish that its structure exists or that the structure is data.
        let structure = self
            .context
            .constants()
            .find(&state.structure_name)
            .ok_or_else(|| {
                LeafHalt::Refused(InferenceRefusal::UnknownConstant {
                    name: state.structure_name.clone(),
                })
            })?;
        if structure.kind() != ConstantKind::Inductive {
            return Err(LeafHalt::Refused(
                InferenceRefusal::ProjectionStructureKind {
                    structure: state.structure_name,
                },
            ));
        }
        let always_data = structure.inductive_result_sort_is_nonzero();
        let reduced_reference = self.store_generated(Arc::new(reduced));
        let telescope = ProjectionTelescope {
            state,
            constructor_type,
            parameters,
            arguments,
            reduced_reference,
        };
        if always_data {
            return self.finish_projection(telescope, false);
        }
        let enclosing_mode = std::mem::replace(&mut self.mode, InferenceMode::InferOnly);
        self.continuations
            .push(Continuation::ProjectionSort(Box::new((
                telescope,
                enclosing_mode,
            ))));
        Ok(Advance::Query(reduced_reference))
    }

    #[inline(never)]
    fn finish_projection(
        &mut self,
        telescope: ProjectionTelescope,
        from_prop: bool,
    ) -> Result<Advance, LeafHalt> {
        let ProjectionTelescope {
            state,
            constructor_type,
            parameters,
            arguments,
            reduced_reference,
        } = telescope;
        let mut function = FunctionState::new(Arc::new(constructor_type));
        let requested = usize::try_from(state.index)
            .map_err(|_| LeafHalt::Fault(InferenceFault::EmptyWorklist))?;
        let mut domains = Vec::new();
        let total = parameters
            .checked_add(requested)
            .ok_or(LeafHalt::Fault(InferenceFault::EmptyWorklist))?;
        for step in 0..total {
            self.control
                .step(self.cancelled, InferencePhase::ProjectionField, step)
                .map_err(LeafHalt::stop)?;
            self.reduce_projection_telescope(&mut function)?;
            let rest = match Self::pi_parts(&function) {
                Ok((_, rest)) => rest,
                Err(_) => {
                    return Err(LeafHalt::Refused(
                        InferenceRefusal::ProjectionArityExceeded {
                            structure: state.structure_name,
                            needed: total.saturating_add(1),
                            available: step,
                        },
                    ));
                }
            };
            if from_prop && step >= parameters {
                // After opening the previous binders the remaining telescope is
                // closed. Its Pi body can now have exactly one external binder,
                // this field. Only a dependent body projects the earlier field.
                let telescope = self.materialize_function_subterm(
                    &function,
                    function.root,
                    InferencePhase::ProjectionField,
                )?;
                let Some(ExprNode::Forall {
                    binder_type, body, ..
                }) = telescope.node(telescope.root())
                else {
                    return Err(LeafHalt::Fault(InferenceFault::EmptyWorklist));
                };
                let (domain, body) = (*binder_type, *body);
                let reference = self.store_generated(Arc::new(telescope));
                let facts = self.facts_of(reference.source)?;
                let body_facts = facts.get(body.index()).ok_or(LeafHalt::Fault(
                    InferenceFault::MissingExpression {
                        index: body.index(),
                    },
                ))?;
                if body_facts.external_bound_span != 0 {
                    domains.push((
                        step - parameters,
                        TermReference {
                            root: domain,
                            ..reference
                        },
                    ));
                }
            }
            let instantiation = if step < parameters {
                // `.get` rather than `[step]`: the index is derived from a
                // CALLER-SUPPLIED parameter_count, so a direct index would be a
                // panic path on untrusted input even though the bound was checked
                // above. Clippy's needless_range_loop pointed here; the honest
                // repair removes the panic, not just the lint.
                let argument = *arguments.get(step).ok_or(LeafHalt::Refused(
                    InferenceRefusal::ProjectionArityExceeded {
                        structure: state.structure_name.clone(),
                        needed: parameters,
                        available: arguments.len(),
                    },
                ))?;
                TermReference {
                    source: reduced_reference.source,
                    root: argument,
                }
            } else {
                let earlier = u64::try_from(step - parameters)
                    .map_err(|_| LeafHalt::Fault(InferenceFault::EmptyWorklist))?;
                self.projection_of(&state.structure_name, earlier, state.scrutinee)?
            };
            function.root = rest;
            function.instantiations.push(instantiation);
        }

        self.reduce_projection_telescope(&mut function)?;
        let domain = match Self::pi_parts(&function) {
            Ok((domain, _)) => domain,
            Err(_) => {
                return Err(LeafHalt::Refused(
                    InferenceRefusal::ProjectionArityExceeded {
                        structure: state.structure_name,
                        needed: total.saturating_add(1),
                        available: total,
                    },
                ));
            }
        };
        let result =
            self.materialize_function_subterm(&function, domain, InferencePhase::ProjectionField)?;
        if !from_prop {
            return Ok(Advance::Inferred(Arc::new(result)));
        }
        domains.push((requested, self.store_generated(Arc::new(result.clone()))));
        let enclosing_mode = std::mem::replace(&mut self.mode, InferenceMode::InferOnly);
        Ok(self.next_projection_domain(Box::new(ProjectionChecks {
            structure: state.structure_name,
            enclosing_mode,
            domains: domains.into_iter(),
            result,
        })))
    }

    /// The remaining constructor type can be an abbreviation both before the
    /// first parameter and after a field has been applied (KR-112). Instantiate
    /// its pending arguments before WHNF; a directly visible Pi needs neither.
    fn reduce_projection_telescope(
        &mut self,
        function: &mut FunctionState,
    ) -> Result<(), LeafHalt> {
        if !matches!(
            function.term.node(function.root),
            Some(ExprNode::Forall { .. })
        ) {
            let instantiated = self.materialize_function_subterm(
                function,
                function.root,
                InferencePhase::ProjectionField,
            )?;
            *function = FunctionState::new(Arc::new(self.projection_whnf(&instantiated)?));
        }
        Ok(())
    }

    fn next_projection_domain(&mut self, mut checks: Box<ProjectionChecks>) -> Advance {
        if let Some((field, domain)) = checks.domains.next() {
            self.continuations
                .push(Continuation::ProjectionFieldSort { checks, field });
            Advance::Query(domain)
        } else {
            self.mode = checks.enclosing_mode;
            Advance::Inferred(Arc::new(checks.result))
        }
    }

    fn is_projection_prop_sort(&mut self, sort: &WireExpr) -> Result<bool, LeafHalt> {
        let sort = self.projection_whnf(sort)?;
        let Some(ExprNode::Sort { level }) = sort.node(sort.root()) else {
            return Ok(false);
        };
        crate::universe::level_roots_equal(sort.levels(), *level, &[LevelNode::Zero], LevelId::ZERO)
            .map_err(|error| LeafHalt::Fault(InferenceFault::ProjectionUniverse(error)))
    }

    /// KR-112: build `<scrutinee>.<field>`, the term substituted for an earlier
    /// field when a later field's type mentions it.
    #[inline(never)]
    fn projection_of(
        &mut self,
        structure_name: &WireName,
        index: u64,
        scrutinee: TermReference,
    ) -> Result<TermReference, LeafHalt> {
        let source = inference_arena(self.input, &self.generated, scrutinee.source)?;
        let inner = map_materialization(
            copy_compact_subterm_with(
                source,
                scrutinee.root,
                self.control.budget.materialization,
                self.cancelled,
            ),
            InferencePhase::ProjectionField,
            self.control.progress,
        )?;
        let progress = self.control.progress;
        let mut assembler =
            ArenaAssembler::new(self.control.budget.materialization, &mut *self.cancelled);
        let inner_root = map_assembly(
            assembler.append(&inner),
            InferencePhase::ProjectionField,
            progress,
        )?;
        let root = map_assembly(
            assembler.push_projection(structure_name, index, inner_root),
            InferencePhase::ProjectionField,
            progress,
        )?;
        let term = assembler.finish(root);
        Ok(self.store_generated(Arc::new(term)))
    }

    /// KR-109: drop the query-local let bindings.
    ///
    /// Separate from [`Self::remove_telescope_locals`] only because the binder
    /// shapes differ; the law it enforces is the same one — a local that was
    /// never installed, or was removed twice, is an internal fault rather than a
    /// silently tolerated state.
    fn remove_let_locals(&mut self, binders: &[LetBinder]) -> Result<(), LeafHalt> {
        if !binders.is_empty() {
            self.proof_conv_context = None;
        }
        for binder in binders.iter().rev() {
            if !self
                .reduction
                .to_mut()
                .pop_scoped_binding(&binder.local_name)
                || self.scoped_locals.remove(&binder.local_name).is_none()
            {
                return Err(LeafHalt::Fault(InferenceFault::MissingScopedLocal {
                    name: binder.local_name.clone(),
                }));
            }
        }
        Ok(())
    }

    fn ensure_sort(
        &mut self,
        site: InferenceSortSite,
        inferred_type: &WireExpr,
        retain_sort: bool,
    ) -> Result<Option<WireExpr>, LeafHalt> {
        let phase = site.phase();
        self.control
            .step(self.cancelled, phase, site.at())
            .map_err(LeafHalt::stop)?;
        if site.is_forall() {
            self.control.progress.forall_sort_checks =
                self.control.progress.forall_sort_checks.saturating_add(1);
        } else if site.is_let() {
        } else {
            self.control.progress.binder_sort_checks =
                self.control.progress.binder_sort_checks.saturating_add(1);
        }
        if self.control.budget.whnf.max_steps > 0
            && matches!(
                inferred_type.node(inferred_type.root()),
                Some(ExprNode::Sort { .. })
            )
        {
            self.control.progress.whnf_queries =
                self.control.progress.whnf_queries.saturating_add(1);
            if (self.cancelled)() {
                return Err(LeafHalt::stop(InferenceStop::SortWhnf {
                    site,
                    stop: Box::new(WhnfStop::Cancelled {
                        at: inferred_type.root().index(),
                        polls: 1,
                        completed_steps: 0,
                        completed_reductions: 0,
                    }),
                    progress: self.control.progress,
                }));
            }
            if !retain_sort {
                return Ok(None);
            }
            if inferred_type.nodes().len() == 1 {
                return Ok(Some(inferred_type.clone()));
            }
            return map_materialization(
                copy_compact_subterm_with(
                    inferred_type,
                    inferred_type.root(),
                    self.control.budget.materialization,
                    self.cancelled,
                ),
                phase,
                self.control.progress,
            )
            .map(Some);
        }
        self.control.progress.whnf_queries = self.control.progress.whnf_queries.saturating_add(1);
        let reduced = match whnf_with(
            inferred_type,
            self.reduction.as_ref(),
            self.control.budget.whnf,
            &mut *self.cancelled,
        ) {
            WhnfOutcome::Complete(result) => result.term,
            WhnfOutcome::Refused(refusal) => {
                return Err(LeafHalt::Refused(InferenceRefusal::SortReductionRefusal {
                    site,
                    refusal,
                }));
            }
            WhnfOutcome::Inconclusive(stop) => {
                return Err(LeafHalt::stop(InferenceStop::SortWhnf {
                    site,
                    stop: Box::new(stop),
                    progress: self.control.progress,
                }));
            }
            WhnfOutcome::InternalFault(fault) => {
                return Err(LeafHalt::Fault(InferenceFault::SortWhnf { site, fault }));
            }
        };
        match reduced.node(reduced.root()) {
            Some(ExprNode::Sort { .. }) => {}
            Some(_) => return Err(LeafHalt::Refused(InferenceRefusal::SortExpected { site })),
            None => {
                return Err(LeafHalt::Fault(InferenceFault::MissingExpression {
                    index: reduced.root().index(),
                }));
            }
        }
        if !retain_sort {
            return Ok(None);
        }
        map_materialization(
            copy_compact_subterm_with(
                &reduced,
                reduced.root(),
                self.control.budget.materialization,
                self.cancelled,
            ),
            phase,
            self.control.progress,
        )
        .map(Some)
    }

    fn copy_cheap_beta_subterm(
        &mut self,
        term: &WireExpr,
        root: ExprId,
    ) -> Result<WireExpr, LeafHalt> {
        map_materialization(
            copy_compact_subterm_with(
                term,
                root,
                self.control.budget.materialization,
                self.cancelled,
            ),
            InferencePhase::CheapBeta,
            self.control.progress,
        )
    }

    fn cheap_beta_reduce(&mut self, term: WireExpr) -> Result<WireExpr, LeafHalt> {
        if !matches!(term.node(term.root()), Some(ExprNode::Apply { .. })) {
            return Ok(term);
        }

        let mut head = term.root();
        let mut arguments = Vec::new();
        loop {
            let node =
                term.node(head)
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression {
                        index: head.index(),
                    }))?;
            let ExprNode::Apply { function, argument } = node else {
                break;
            };
            self.control
                .step(self.cancelled, InferencePhase::CheapBeta, head.index())
                .map_err(LeafHalt::stop)?;
            self.control.progress.cheap_beta_steps =
                self.control.progress.cheap_beta_steps.saturating_add(1);
            arguments.push(*argument);
            head = *function;
        }
        arguments.reverse();

        let mut consumed = 0usize;
        while consumed < arguments.len() {
            let node =
                term.node(head)
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression {
                        index: head.index(),
                    }))?;
            let ExprNode::Lambda { body, .. } = node else {
                break;
            };
            self.control
                .step(self.cancelled, InferencePhase::CheapBeta, head.index())
                .map_err(LeafHalt::stop)?;
            self.control.progress.cheap_beta_steps =
                self.control.progress.cheap_beta_steps.saturating_add(1);
            head = *body;
            consumed = consumed.saturating_add(1);
        }
        if consumed == 0 {
            return Ok(term);
        }

        let selected = match term.node(head) {
            Some(ExprNode::Bound { index })
                if usize::try_from(*index)
                    .ok()
                    .is_some_and(|index| index < consumed) =>
            {
                let index = usize::try_from(*index).map_err(|_| {
                    LeafHalt::Fault(InferenceFault::LooseBoundVariables {
                        external_bound_span: index.saturating_add(1),
                    })
                })?;
                let argument = consumed - 1 - index;
                self.copy_cheap_beta_subterm(
                    &term,
                    *arguments
                        .get(argument)
                        .ok_or(LeafHalt::Fault(InferenceFault::EmptyWorklist))?,
                )?
            }
            Some(ExprNode::Bound { .. }) => return Ok(term),
            Some(_) => {
                let candidate = self.copy_cheap_beta_subterm(&term, head)?;
                let facts = match inspect_with(
                    &candidate,
                    self.control.budget.inspection,
                    &mut *self.cancelled,
                ) {
                    TermOutcome::Complete(facts) => facts,
                    TermOutcome::Inconclusive(stop) => {
                        return Err(LeafHalt::stop(InferenceStop::Inspection {
                            stop,
                            progress: self.control.progress,
                        }));
                    }
                    TermOutcome::InternalFault(fault) => {
                        return Err(LeafHalt::Fault(InferenceFault::Inspection(fault)));
                    }
                };
                if facts.external_bound_span != 0 {
                    return Ok(term);
                }
                candidate
            }
            None => {
                return Err(LeafHalt::Fault(InferenceFault::MissingExpression {
                    index: head.index(),
                }));
            }
        };

        if consumed == arguments.len() {
            return Ok(selected);
        }
        let mut residual_arguments = Vec::with_capacity(arguments.len() - consumed);
        for argument in &arguments[consumed..] {
            residual_arguments.push(self.copy_cheap_beta_subterm(&term, *argument)?);
        }
        let progress = self.control.progress;
        let mut assembler =
            ArenaAssembler::new(self.control.budget.materialization, &mut *self.cancelled);
        let mut root = map_assembly(
            assembler.append(&selected),
            InferencePhase::CheapBeta,
            progress,
        )?;
        for compact in &residual_arguments {
            let argument_root = map_assembly(
                assembler.append(compact),
                InferencePhase::CheapBeta,
                progress,
            )?;
            root = map_assembly(
                assembler.push_apply(root, argument_root),
                InferencePhase::CheapBeta,
                progress,
            )?;
        }
        Ok(assembler.finish(root))
    }

    fn remove_telescope_locals(&mut self, binders: &[TelescopeBinder]) -> Result<(), LeafHalt> {
        if !binders.is_empty() {
            self.proof_conv_context = None;
        }
        for binder in binders.iter().rev() {
            if self.scoped_locals.remove(&binder.local_name).is_none() {
                return Err(LeafHalt::Fault(InferenceFault::MissingScopedLocal {
                    name: binder.local_name.clone(),
                }));
            }
        }
        Ok(())
    }

    fn complete_lambda(
        &mut self,
        state: TelescopeState,
        body_type: WireExpr,
    ) -> Result<WireExpr, LeafHalt> {
        let body_type = self.cheap_beta_reduce(body_type)?;
        self.remove_telescope_locals(&state.binders)?;

        let binder_count = u32::try_from(state.binders.len()).map_err(|_| {
            LeafHalt::stop(InferenceStop::Materialization {
                phase: InferencePhase::PiAbstraction,
                stop: TermStop::Resource {
                    limit: TermLimit::BoundIndex,
                    allowed: u64::from(MAX_BVAR_INDEX).saturating_add(1),
                    observed: usize_units(state.binders.len()),
                    at: state.binders.len(),
                    completed_steps: self.control.progress.steps,
                },
                progress: self.control.progress,
            })
        })?;
        let mut ordinals = BTreeMap::new();
        for (index, binder) in state.binders.iter().enumerate() {
            let ordinal = u32::try_from(index)
                .map_err(|_| LeafHalt::Fault(InferenceFault::FreshLocalIdentityExhausted))?;
            if ordinals
                .insert(binder.local_name.clone(), ordinal)
                .is_some()
            {
                return Err(LeafHalt::Fault(InferenceFault::ScopedLocalCollision {
                    name: binder.local_name.clone(),
                }));
            }
        }

        let body = map_materialization(
            abstract_free_telescope_with(
                &body_type,
                &ordinals,
                binder_count,
                self.control.budget.materialization,
                self.cancelled,
            ),
            InferencePhase::PiAbstraction,
            self.control.progress,
        )?;
        let mut domains = Vec::with_capacity(state.binders.len());
        for (index, binder) in state.binders.iter().enumerate() {
            let active = u32::try_from(index)
                .map_err(|_| LeafHalt::Fault(InferenceFault::FreshLocalIdentityExhausted))?;
            domains.push(map_materialization(
                abstract_free_telescope_with(
                    &binder.domain,
                    &ordinals,
                    active,
                    self.control.budget.materialization,
                    self.cancelled,
                ),
                InferencePhase::PiAbstraction,
                self.control.progress,
            )?);
        }

        let progress = self.control.progress;
        let mut assembler =
            ArenaAssembler::new(self.control.budget.materialization, &mut *self.cancelled);
        let mut domain_roots = Vec::with_capacity(domains.len());
        for domain in &domains {
            domain_roots.push(map_assembly(
                assembler.append(domain),
                InferencePhase::PiAbstraction,
                progress,
            )?);
        }
        let mut root = map_assembly(
            assembler.append(&body),
            InferencePhase::PiAbstraction,
            progress,
        )?;
        for (binder, domain_root) in state.binders.iter().zip(domain_roots).rev() {
            root = map_assembly(
                assembler.push_forall(&binder.display_name, binder.style, domain_root, root),
                InferencePhase::PiAbstraction,
                progress,
            )?;
        }
        let result = assembler.finish(root);
        self.sweep_generated_scope(state.gen_mark);
        Ok(result)
    }

    fn complete_forall(
        &mut self,
        mut state: TelescopeState,
        body_type: &WireExpr,
    ) -> Result<WireExpr, LeafHalt> {
        let codomain = self
            .ensure_sort(
                InferenceSortSite::ForallCodomain {
                    binders: state.binders.len(),
                },
                body_type,
                true,
            )?
            .ok_or(LeafHalt::Fault(InferenceFault::EmptyWorklist))?;
        state.domain_sorts.push(codomain);
        let expected = state.binders.len().saturating_add(1);
        if state.domain_sorts.len() != expected {
            return Err(LeafHalt::Fault(InferenceFault::EmptyWorklist));
        }
        self.remove_telescope_locals(&state.binders)?;

        for index in 0..state.binders.len() {
            self.control
                .step(self.cancelled, InferencePhase::ForallUniverse, index)
                .map_err(LeafHalt::stop)?;
            self.control.progress.forall_imax_nodes =
                self.control.progress.forall_imax_nodes.saturating_add(1);
        }

        let progress = self.control.progress;
        let mut assembler =
            ArenaAssembler::new(self.control.budget.materialization, &mut *self.cancelled);
        let mut levels = Vec::with_capacity(state.domain_sorts.len());
        for (position, sort) in state.domain_sorts.iter().enumerate() {
            let level = match sort.node(sort.root()) {
                Some(ExprNode::Sort { level }) => *level,
                Some(_) => {
                    return Err(LeafHalt::Fault(InferenceFault::RetainedSortExpected {
                        position,
                    }));
                }
                None => {
                    return Err(LeafHalt::Fault(InferenceFault::MissingExpression {
                        index: sort.root().index(),
                    }));
                }
            };
            levels.push(map_assembly(
                assembler.append_level_root(sort, level),
                InferencePhase::ForallUniverse,
                progress,
            )?);
        }
        let mut level = levels
            .pop()
            .ok_or(LeafHalt::Fault(InferenceFault::EmptyWorklist))?;
        for domain in levels.into_iter().rev() {
            level = map_assembly(
                assembler.push_level(LevelNode::IMax(domain, level)),
                InferencePhase::ForallUniverse,
                progress,
            )?;
        }
        let root = map_assembly(
            assembler.push_sort(level),
            InferencePhase::ForallUniverse,
            progress,
        )?;
        let result = assembler.finish(root);
        self.sweep_generated_scope(state.gen_mark);
        Ok(result)
    }

    fn materialize_function_subterm(
        &mut self,
        function: &FunctionState,
        root: ExprId,
        phase: InferencePhase,
    ) -> Result<WireExpr, LeafHalt> {
        if let Some(node) = function.term.node(root) {
            match node {
                ExprNode::Bound { index } => {
                    let idx = *index as usize;
                    if idx < function.instantiations.len() {
                        let repl = function.instantiations[function.instantiations.len() - 1 - idx];
                        let facts = self.facts_of(repl.source)?;
                        if facts
                            .get(repl.root.index())
                            .is_some_and(|fact| fact.external_bound_span == 0)
                        {
                            let repl_term =
                                inference_arena(self.input, &self.generated, repl.source)?;
                            if repl.root == repl_term.root()
                                && wire_expr_fits_materialization(
                                    repl_term,
                                    self.control.budget.materialization,
                                )
                            {
                                if (self.cancelled)() {
                                    return Err(LeafHalt::stop(InferenceStop::Materialization {
                                        phase,
                                        stop: TermStop::Cancelled {
                                            at: repl.root.index(),
                                            polls: 1,
                                            completed_steps: 0,
                                        },
                                        progress: self.control.progress,
                                    }));
                                }
                                return Ok(repl_term.clone());
                            }
                            match try_leaf_wire_expr(
                                repl_term,
                                repl.root,
                                self.control.budget.materialization,
                                self.cancelled,
                            ) {
                                Ok(Some(leaf)) => return Ok(leaf),
                                Ok(None) => {}
                                Err(stop) => {
                                    return Err(LeafHalt::stop(InferenceStop::Materialization {
                                        phase,
                                        stop,
                                        progress: self.control.progress,
                                    }));
                                }
                            }
                            return map_materialization(
                                copy_subterm_with(
                                    repl_term,
                                    repl.root,
                                    self.control.budget.materialization,
                                    self.cancelled,
                                ),
                                phase,
                                self.control.progress,
                            );
                        }
                    }
                }
                _ => {
                    match try_leaf_wire_expr(
                        &function.term,
                        root,
                        self.control.budget.materialization,
                        self.cancelled,
                    ) {
                        Ok(Some(leaf)) => return Ok(leaf),
                        Ok(None) => {}
                        Err(stop) => {
                            return Err(LeafHalt::stop(InferenceStop::Materialization {
                                phase,
                                stop,
                                progress: self.control.progress,
                            }));
                        }
                    }
                }
            }
        }
        let mut all_closed = true;
        for replacement in &function.instantiations {
            let facts = self.facts_of(replacement.source)?;
            if facts
                .get(replacement.root.index())
                .is_none_or(|fact| fact.external_bound_span != 0)
            {
                all_closed = false;
                break;
            }
        }
        if all_closed {
            let mut replacements = Vec::with_capacity(function.instantiations.len());
            for replacement in &function.instantiations {
                let term = inference_arena(self.input, &self.generated, replacement.source)?;
                replacements.push((term, replacement.root));
            }
            if let Ok(outcome) = substitute_bound_telescope_subterms_with(
                &function.term,
                root,
                &replacements,
                true,
                true,
                self.control.budget.materialization,
                self.cancelled,
            ) {
                return map_materialization(outcome, phase, self.control.progress);
            }
        }

        let mut result = map_materialization(
            copy_subterm_with(
                &function.term,
                root,
                self.control.budget.materialization,
                self.cancelled,
            ),
            phase,
            self.control.progress,
        )?;
        let external_bound_span = match inspect_with(
            &result,
            self.control.budget.inspection,
            &mut *self.cancelled,
        ) {
            TermOutcome::Complete(facts) => facts.external_bound_span,
            TermOutcome::Inconclusive(stop) => {
                return Err(LeafHalt::stop(InferenceStop::Inspection {
                    stop,
                    progress: self.control.progress,
                }));
            }
            TermOutcome::InternalFault(fault) => {
                return Err(LeafHalt::Fault(InferenceFault::Inspection(fault)));
            }
        };
        let needed = usize::try_from(external_bound_span).map_err(|_| {
            LeafHalt::Fault(InferenceFault::LooseBoundVariables {
                external_bound_span,
            })
        })?;
        if needed > function.instantiations.len() {
            return Err(LeafHalt::Fault(InferenceFault::LooseBoundVariables {
                external_bound_span,
            }));
        }

        let first = function.instantiations.len() - needed;
        if needed > 1 {
            let mut names = Vec::with_capacity(needed);
            for replacement in &function.instantiations[first..] {
                self.control
                    .poll(self.cancelled, phase, root.index())
                    .map_err(LeafHalt::stop)?;
                let term = inference_arena(self.input, &self.generated, replacement.source)?;
                let Some(ExprNode::Free { name }) = term.node(replacement.root) else {
                    break;
                };
                names.push(name);
            }
            if names.len() == needed {
                // Exactly the same outer-to-inner free locals as binder
                // materialization: open the active suffix in one traversal.
                return map_materialization(
                    open_bound_telescope_with(
                        &result,
                        &names,
                        self.control.budget.materialization,
                        self.cancelled,
                    ),
                    phase,
                    self.control.progress,
                );
            }
            let mut arguments = Vec::with_capacity(needed);
            for replacement in &function.instantiations[first..] {
                self.control
                    .poll(self.cancelled, phase, root.index())
                    .map_err(LeafHalt::stop)?;
                let term = inference_arena(self.input, &self.generated, replacement.source)?;
                arguments.push((term, replacement.root));
            }
            // Inference opens enclosing binders as free locals before reaching
            // an application. Its arguments are therefore in the caller's
            // context, outside this function's telescope. Substitute concrete
            // and mixed arguments together instead of recopying the growing
            // result once per consumed parameter.
            return map_materialization(
                instantiate_bound_telescope_with(
                    &result,
                    &arguments,
                    self.control.budget.materialization,
                    self.cancelled,
                ),
                phase,
                self.control.progress,
            );
        }
        for replacement in function.instantiations[first..].iter().rev() {
            let replacement_term =
                inference_arena(self.input, &self.generated, replacement.source)?;
            let result_root = result.root();
            result = map_materialization(
                substitute_bound_subterms_with(
                    &result,
                    result_root,
                    0,
                    replacement_term,
                    replacement.root,
                    self.control.budget.materialization,
                    self.cancelled,
                ),
                phase,
                self.control.progress,
            )?;
        }
        Ok(result)
    }

    fn ensure_pi(
        &mut self,
        mut function: FunctionState,
        argument: usize,
    ) -> Result<FunctionState, LeafHalt> {
        self.control
            .step(
                self.cancelled,
                InferencePhase::FunctionType,
                function.root.index(),
            )
            .map_err(LeafHalt::stop)?;
        if !matches!(
            function.term.node(function.root),
            Some(ExprNode::Forall { .. })
        ) {
            self.control.progress.whnf_queries =
                self.control.progress.whnf_queries.saturating_add(1);
            let instantiated = self.materialize_function_subterm(
                &function,
                function.root,
                InferencePhase::FunctionType,
            )?;
            let function_type = match whnf_with(
                &instantiated,
                self.reduction.as_ref(),
                self.control.budget.whnf,
                &mut *self.cancelled,
            ) {
                WhnfOutcome::Complete(result) => result.term,
                WhnfOutcome::Refused(refusal) => {
                    return Err(LeafHalt::Refused(InferenceRefusal::ReductionRefusal {
                        argument,
                        refusal,
                    }));
                }
                WhnfOutcome::Inconclusive(stop) => {
                    return Err(LeafHalt::stop(InferenceStop::Whnf {
                        argument,
                        stop: Box::new(stop),
                        progress: self.control.progress,
                    }));
                }
                WhnfOutcome::InternalFault(fault) => {
                    return Err(LeafHalt::Fault(InferenceFault::Whnf { argument, fault }));
                }
            };
            function = FunctionState::new(Arc::new(function_type));
        }
        if matches!(
            function.term.node(function.root),
            Some(ExprNode::Forall { .. })
        ) {
            Ok(function)
        } else {
            Err(LeafHalt::Refused(InferenceRefusal::FunctionExpected {
                argument,
            }))
        }
    }

    fn pi_parts(function: &FunctionState) -> Result<(ExprId, ExprId), LeafHalt> {
        match function.term.node(function.root) {
            Some(ExprNode::Forall {
                binder_type, body, ..
            }) => Ok((*binder_type, *body)),
            Some(_) => Err(LeafHalt::Fault(InferenceFault::EmptyWorklist)),
            None => Err(LeafHalt::Fault(InferenceFault::MissingExpression {
                index: function.root.index(),
            })),
        }
    }

    fn copy_domain(
        &mut self,
        function: &FunctionState,
        domain: ExprId,
    ) -> Result<WireExpr, LeafHalt> {
        self.materialize_function_subterm(function, domain, InferencePhase::ApplicationDomain)
    }

    fn conversion_mode(&mut self, argument: TermReference) -> Result<ConversionMode, LeafHalt> {
        let term = inference_arena(self.input, &self.generated, argument.source)?;
        let mut cursor = argument.root;
        let mut arity = 0usize;
        loop {
            let node =
                term.node(cursor)
                    .ok_or(LeafHalt::Fault(InferenceFault::MissingExpression {
                        index: cursor.index(),
                    }))?;
            let ExprNode::Apply { function, .. } = node else {
                break;
            };
            self.control
                .step(
                    self.cancelled,
                    InferencePhase::DomainComparison,
                    cursor.index(),
                )
                .map_err(LeafHalt::stop)?;
            arity = arity.saturating_add(1);
            if arity > 2 {
                return Ok(ConversionMode::Ordinary);
            }
            cursor = *function;
        }
        let eager = arity == 2
            && matches!(
                term.node(cursor),
                Some(ExprNode::Constant { name, .. })
                    if matches!(
                        name.parts(),
                        [NamePart::Text(component)] if component == "eagerReduce"
                    )
            );
        Ok(if eager {
            ConversionMode::EagerReduce
        } else {
            ConversionMode::Ordinary
        })
    }

    fn infer_only_application(
        &mut self,
        function_type: Arc<WireExpr>,
        arguments: &[TermReference],
    ) -> Result<WireExpr, LeafHalt> {
        let mut function = FunctionState::new(function_type);
        for (index, argument) in arguments.iter().copied().enumerate() {
            self.control
                .step(
                    self.cancelled,
                    InferencePhase::ApplicationSpine,
                    argument.root.index(),
                )
                .map_err(LeafHalt::stop)?;
            self.control.progress.application_arguments = self
                .control
                .progress
                .application_arguments
                .saturating_add(1);
            function = self.ensure_pi(function, index)?;
            let (_, body) = Self::pi_parts(&function)?;
            function.root = body;
            function.instantiations.push(argument);
        }
        self.materialize_function_subterm(&function, function.root, InferencePhase::Codomain)
    }

    fn schedule_checking_argument(
        &mut self,
        function: FunctionState,
        arguments: Vec<TermReference>,
        index: usize,
    ) -> Result<(Continuation, TermReference), LeafHalt> {
        let argument = arguments
            .get(index)
            .copied()
            .ok_or(LeafHalt::Fault(InferenceFault::EmptyWorklist))?;
        self.control
            .step(
                self.cancelled,
                InferencePhase::ArgumentType,
                argument.root.index(),
            )
            .map_err(LeafHalt::stop)?;
        self.control.progress.application_arguments = self
            .control
            .progress
            .application_arguments
            .saturating_add(1);
        let function = self.ensure_pi(function, index)?;
        let (domain_root, _) = Self::pi_parts(&function)?;
        let domain = self.copy_domain(&function, domain_root)?;
        let conversion = self.conversion_mode(argument)?;
        if conversion == ConversionMode::EagerReduce {
            self.control.progress.eager_argument_checks = self
                .control
                .progress
                .eager_argument_checks
                .saturating_add(1);
        }
        Ok((
            Continuation::ApplicationArgument {
                arguments,
                index,
                function,
                domain,
                argument,
                conversion,
            },
            argument,
        ))
    }

    #[inline(never)]
    fn proof_conversion(
        &mut self,
        actual: &WireExpr,
        expected: &WireExpr,
    ) -> Result<bool, LeafHalt> {
        if !self.allow_proof_conversion {
            return Ok(false);
        }
        if self.proof_conv_context.is_none() {
            let mut locals = self.context.locals().to_vec();
            let reserved = self
                .proof_conv_reserved
                .get_or_insert_with(|| Arc::clone(&self.context.reserved_local_names));
            for (name, type_) in &self.scoped_locals {
                self.control
                    .step(self.cancelled, InferencePhase::DomainComparison, 0)
                    .map_err(LeafHalt::stop)?;
                let binding = self
                    .reduction
                    .free_bindings()
                    .iter()
                    .find(|b| b.name() == name);
                if self.proof_conv_scanned_locals.insert(name.clone()) {
                    let set = Arc::make_mut(reserved);
                    set.insert(name.clone());
                    collect_free_names_into(type_, set);
                    if let Some(binding) = binding {
                        collect_free_names_into(binding.value(), set);
                    }
                }
                let local = if let Some(binding) = binding {
                    LocalDeclaration::definition_shared(
                        name.clone(),
                        Arc::clone(type_),
                        Arc::clone(binding.value_arc()),
                    )
                } else {
                    LocalDeclaration::assumption_shared(name.clone(), Arc::clone(type_))
                };
                locals.push(local);
            }
            let context = self
                .context
                .with_shared_reduction_and_reserved(
                    locals,
                    Arc::new(self.reduction.as_ref().clone()),
                    Arc::clone(reserved),
                )
                .map_err(|_| LeafHalt::Fault(InferenceFault::EmptyWorklist))?;
            self.proof_conv_context = Some(context);
        }
        let context = self
            .proof_conv_context
            .as_ref()
            .ok_or(LeafHalt::Fault(InferenceFault::EmptyWorklist))?;
        let mut budget = self.control.budget;
        budget.max_steps = budget.max_steps.saturating_sub(self.control.progress.steps);
        match proof_conversion::proof_conversion_with_caches(
            actual,
            expected,
            context,
            self.mode,
            budget,
            &mut self.proof_conv_equiv,
            &mut self.proof_conv_next_local,
            &mut self.proof_conv_caches,
            &mut self.constant_lookup,
            &mut *self.cancelled,
        ) {
            ProofConversionOutcome::Complete { equal, polls } => {
                self.control.progress.steps = self.control.progress.steps.saturating_add(polls);
                Ok(equal)
            }
            ProofConversionOutcome::Halted(outcome) => match *outcome {
                InferenceOutcome::Inconclusive(stop) => Err(LeafHalt::stop(stop)),
                InferenceOutcome::InternalFault { fault, .. } => Err(LeafHalt::Fault(fault)),
                _ => Ok(false),
            },
        }
    }

    fn compare_domain(
        &mut self,
        argument: usize,
        conversion: ConversionMode,
        actual: &WireExpr,
        expected: &WireExpr,
    ) -> Result<(), LeafHalt> {
        self.control
            .step(self.cancelled, InferencePhase::DomainComparison, argument)
            .map_err(LeafHalt::stop)?;
        self.control.progress.defeq_queries = self.control.progress.defeq_queries.saturating_add(1);
        if actual.alpha_eq(expected)
            && u64::try_from(actual.nodes().len()).unwrap_or(u64::MAX)
                <= self.control.budget.defeq.quick.max_comparisons
            && u64::try_from(actual.levels().len())
                .unwrap_or(u64::MAX)
                .saturating_mul(2)
                <= self.control.budget.defeq.quick.max_level_arena_nodes
        {
            if (self.cancelled)() {
                return Err(LeafHalt::stop(InferenceStop::DefEq {
                    argument,
                    stop: Box::new(DefEqStop::Quick(QuickDefEqStop::Cancelled {
                        polls: 1,
                        completed_comparisons: 0,
                    })),
                    progress: self.control.progress,
                }));
            }
            return Ok(());
        }
        let cache_fp = if conversion == ConversionMode::Ordinary {
            let fp = proof_conversion::PairSet::fingerprint(actual, expected);
            let remaining_steps = self
                .control
                .budget
                .max_steps
                .saturating_sub(self.control.progress.steps);
            if self
                .domain_conversions
                .get(fp, actual, expected)
                .is_some_and(|needed| remaining_steps >= needed)
            {
                return Ok(());
            }
            Some(fp)
        } else {
            None
        };
        let mut preflight_capped = false;
        let mut saw_cancellation = false;
        let outcome = match conversion {
            ConversionMode::Ordinary => {
                let current_bindings = self.reduction.free_bindings();
                if current_bindings != self.argument_memo_bindings.as_slice() {
                    self.argument_memo = ArgumentMemo::default();
                    self.argument_memo_bindings.clear();
                    self.argument_memo_bindings
                        .extend_from_slice(current_bindings);
                }
                let (preflight_budget, capped) = if self.allow_proof_conversion {
                    untyped_preflight_budget(self.control.budget.defeq)
                } else {
                    (self.control.budget.defeq, false)
                };
                preflight_capped = capped;
                let cancelled = &mut *self.cancelled;
                let mut observed = || {
                    let stop = cancelled();
                    saw_cancellation |= stop;
                    stop
                };
                def_eq_before_typed_with_memo(
                    actual,
                    expected,
                    self.reduction.as_ref(),
                    preflight_budget,
                    &mut self.argument_memo,
                    &mut observed,
                )
            }
            ConversionMode::EagerReduce => def_eq_eager_with(
                actual,
                expected,
                self.reduction.as_ref(),
                self.control.budget.defeq,
                &mut *self.cancelled,
            ),
        };
        let outcome = if preflight_capped
            && !saw_cancellation
            && let DefEqOutcome::Inconclusive(ref stop) = outcome
            && stop.missing_theorem_body().is_none()
        {
            let steps_before = self.control.progress.steps;
            if self.proof_conversion(actual, expected)? {
                if let Some(fp) = cache_fp {
                    let steps_needed = self.control.progress.steps.saturating_sub(steps_before);
                    self.domain_conversions
                        .insert(fp, actual, expected, steps_needed);
                }
                return Ok(());
            }
            def_eq_before_typed_with_memo(
                actual,
                expected,
                self.reduction.as_ref(),
                self.control.budget.defeq,
                &mut self.argument_memo,
                &mut *self.cancelled,
            )
        } else {
            outcome
        };
        match outcome {
            DefEqOutcome::Equal(_) => {
                if let Some(fp) = cache_fp {
                    self.domain_conversions.insert(fp, actual, expected, 0);
                    self.proof_conv_equiv
                        .add_equiv(actual, expected, &mut || (self.cancelled)());
                }
                Ok(())
            }
            DefEqOutcome::NotEqual { mismatch, .. } => Err(LeafHalt::Refused(
                InferenceRefusal::ApplicationTypeMismatch { argument, mismatch },
            )),
            DefEqOutcome::Deferred { need, .. } => {
                let steps_before = self.control.progress.steps;
                let eq = self.proof_conversion(actual, expected)?;
                if eq {
                    if let Some(fp) = cache_fp {
                        let steps_needed = self.control.progress.steps.saturating_sub(steps_before);
                        self.domain_conversions
                            .insert(fp, actual, expected, steps_needed);
                    }
                    return Ok(());
                }
                Err(LeafHalt::Deferred(
                    InferenceDeferred::ApplicationConversion { argument, need },
                ))
            }
            DefEqOutcome::Refused { side, refusal, .. } => {
                Err(LeafHalt::Refused(InferenceRefusal::ConversionRefusal {
                    argument,
                    side,
                    refusal,
                }))
            }
            DefEqOutcome::Inconclusive(stop) => {
                if stop.missing_theorem_body().is_some() {
                    let steps_before = self.control.progress.steps;
                    if self.proof_conversion(actual, expected)? {
                        if let Some(fp) = cache_fp {
                            let steps_needed =
                                self.control.progress.steps.saturating_sub(steps_before);
                            self.domain_conversions
                                .insert(fp, actual, expected, steps_needed);
                        }
                        return Ok(());
                    }
                }
                Err(LeafHalt::stop(InferenceStop::DefEq {
                    argument,
                    stop: Box::new(stop),
                    progress: self.control.progress,
                }))
            }
            DefEqOutcome::InternalFault(fault) => {
                Err(LeafHalt::Fault(InferenceFault::DefEq { argument, fault }))
            }
        }
    }

    fn facts_of(&mut self, source: ArenaSource) -> Result<Arc<Vec<TermFacts>>, LeafHalt> {
        if let Some(facts) = self.arena_facts.get(&source) {
            return Ok(Arc::clone(facts));
        }
        let arena = inference_arena(self.input, &self.generated, source)?;
        let facts =
            match inspect_nodes_with(arena, self.control.budget.inspection, &mut *self.cancelled) {
                TermOutcome::Complete(facts) => Arc::new(facts),
                TermOutcome::Inconclusive(stop) => {
                    return Err(LeafHalt::stop(InferenceStop::Inspection {
                        stop,
                        progress: self.control.progress,
                    }));
                }
                TermOutcome::InternalFault(fault) => {
                    return Err(LeafHalt::Fault(InferenceFault::Inspection(fault)));
                }
            };
        self.arena_facts.insert(source, Arc::clone(&facts));
        Ok(facts)
    }

    fn hashes_of(&mut self, source: ArenaSource) -> Result<Arc<Vec<u64>>, LeafHalt> {
        if let Some(hashes) = self.arena_hashes.get(&source) {
            return Ok(Arc::clone(hashes));
        }
        let _ = self.facts_of(source)?;
        let arena = inference_arena(self.input, &self.generated, source)?;
        let hashes = Arc::new(compute_arena_structural_hashes(arena)?);
        self.arena_hashes.insert(source, Arc::clone(&hashes));
        Ok(hashes)
    }

    #[inline(never)]
    fn lookup_structural_inferred(
        &mut self,
        reference: TermReference,
        facts: &[TermFacts],
    ) -> Result<Option<Arc<WireExpr>>, LeafHalt> {
        if self.structural_inferred.is_empty() {
            return Ok(None);
        }
        let root_idx = reference.root.index();
        if facts
            .get(root_idx)
            .is_none_or(|fact| fact.external_bound_span != 0)
        {
            return Ok(None);
        }
        let is_compound = {
            let arena = inference_arena(self.input, &self.generated, reference.source)?;
            is_compound_expr_node(arena.node(reference.root))
        };
        if !is_compound {
            return Ok(None);
        }
        let hashes = self.hashes_of(reference.source)?;
        let Some(&hash) = hashes.get(root_idx) else {
            return Ok(None);
        };
        let remaining_steps = self
            .control
            .budget
            .max_steps
            .saturating_sub(self.control.progress.steps);
        let checking = self.mode.is_checking();
        let progress = self.control.progress;
        let arena_a = inference_arena(self.input, &self.generated, reference.source)?;
        let tables = [
            &self.structural_inferred.heavy,
            &self.structural_inferred.fast_current,
            &self.structural_inferred.fast_previous,
        ];
        for table in tables {
            let Some(bucket) = table.buckets.get(&hash).map(StructuralBucket::as_slice) else {
                continue;
            };
            for &(cached_ref, cached_checking, ref cached_ty, steps_needed) in bucket {
                if cached_checking != checking || remaining_steps < steps_needed {
                    continue;
                }
                let (arena_b, hashes_b): (&WireExpr, &[u64]) = match cached_ref.source {
                    ArenaSource::Input => {
                        let Some(hashes_b) = self.arena_hashes.get(&ArenaSource::Input) else {
                            continue;
                        };
                        (self.input, hashes_b.as_slice())
                    }
                    ArenaSource::Generated(generation) => {
                        if let Some((arena, hashes)) = table.retained_arenas.get(&generation) {
                            (arena.as_ref(), hashes.as_slice())
                        } else {
                            let Some(Some(arena)) = self.generated.get(generation) else {
                                continue;
                            };
                            let Some(hashes_b) = self.arena_hashes.get(&cached_ref.source) else {
                                continue;
                            };
                            (arena.as_ref(), hashes_b.as_slice())
                        }
                    }
                };
                if subterms_structurally_equal_and_in_scope(
                    arena_a,
                    facts,
                    &hashes,
                    reference.root,
                    arena_b,
                    hashes_b,
                    cached_ref.root,
                    &self.scoped_locals,
                    self.context,
                    &mut *self.cancelled,
                    progress,
                )? {
                    return Ok(Some(Arc::clone(cached_ty)));
                }
            }
        }
        Ok(None)
    }

    #[inline(never)]
    fn record_structural_inferred(
        &mut self,
        reference: TermReference,
        value: &Arc<WireExpr>,
        steps_needed: u64,
    ) -> Result<(), LeafHalt> {
        let (is_compound, is_binder) = {
            let arena = inference_arena(self.input, &self.generated, reference.source)?;
            let node = arena.node(reference.root);
            (
                is_compound_expr_node(node),
                matches!(
                    node,
                    Some(ExprNode::Lambda { .. } | ExprNode::Forall { .. } | ExprNode::Let { .. })
                ),
            )
        };
        if !is_compound {
            return Ok(());
        }
        let facts = self.facts_of(reference.source)?;
        if facts
            .get(reference.root.index())
            .is_none_or(|fact| fact.external_bound_span != 0)
        {
            return Ok(());
        }
        let hashes = self.hashes_of(reference.source)?;
        if let Some(&hash) = hashes.get(reference.root.index()) {
            let generated_arena = match reference.source {
                ArenaSource::Input => None,
                ArenaSource::Generated(generation) => self
                    .generated
                    .get(generation)
                    .and_then(Option::as_ref)
                    .map(|arena| (generation, Arc::clone(arena), Arc::clone(&hashes))),
            };
            self.structural_inferred.insert(
                hash,
                reference,
                self.mode.is_checking(),
                Arc::clone(value),
                steps_needed,
                is_binder,
                generated_arena,
            );
        }
        Ok(())
    }

    fn run(&mut self) -> Result<WireExpr, LeafHalt> {
        let mut advance = Advance::Query(TermReference {
            source: ArenaSource::Input,
            root: self.input.root(),
        });
        // Each step runs out of line, so the frame live beneath a rule
        // (`complete_forall`, `ensure_sort`, ...) is that step's alone. As one
        // loop the worklist held about 19 KiB unoptimized, and the 64 KiB stack
        // tests reach whnf and materialization through it.
        loop {
            advance = match advance {
                Advance::Query(reference) => self.begin(reference)?,
                Advance::Inferred(value) => {
                    let Some(continuation) = self.continuations.pop() else {
                        return Ok(Arc::unwrap_or_clone(value));
                    };
                    self.resume(continuation, value)?
                }
            };
        }
    }

    /// Infer `reference` directly, or schedule the subterm it needs first.
    #[inline(never)]
    fn begin(&mut self, reference: TermReference) -> Result<Advance, LeafHalt> {
        let canonical = self.canonical_origin(reference);
        let checking = self.mode.is_checking();
        if let Some(type_) = self.inferred_types.get(canonical, checking) {
            return Ok(Advance::Inferred(Arc::clone(type_)));
        }
        let facts = self.facts_of(reference.source)?;
        if let Some(cached) = self.lookup_structural_inferred(reference, &facts)? {
            self.inferred_types
                .insert(canonical, checking, Arc::clone(&cached));
            return Ok(Advance::Inferred(cached));
        }
        self.continuations.push(Continuation::Record {
            reference: canonical,
            steps_before: self.control.progress.steps,
        });
        let dispatched = dispatch_reference(
            self.input,
            &self.generated,
            reference,
            &facts,
            DispatchScope {
                context: self.context,
                scoped_locals: &self.scoped_locals,
                mode: self.mode,
            },
            &mut self.const_type_cache,
            &mut self.constant_lookup,
            self.control,
            self.cancelled,
        )?;
        Ok(match dispatched {
            Dispatch::Type(type_) => Advance::Inferred(Arc::new(type_)),
            Dispatch::Application { head, arguments } => {
                self.continuations
                    .push(Continuation::ApplicationHead { arguments });
                Advance::Query(head)
            }
            Dispatch::Lambda { binders, body } => {
                let state = Box::new(TelescopeState {
                    kind: TelescopeKind::Lambda,
                    sources: binders,
                    body,
                    binders: Vec::new(),
                    domain_sorts: Vec::new(),
                    next: 0,
                    gen_mark: self.generated.len(),
                });
                let TelescopeSchedule::Query {
                    continuation,
                    reference,
                } = self.schedule_telescope(state)?;
                self.continuations.push(continuation);
                Advance::Query(reference)
            }
            Dispatch::Forall { binders, body } => {
                let state = Box::new(TelescopeState {
                    kind: TelescopeKind::Forall,
                    sources: binders,
                    body,
                    binders: Vec::new(),
                    domain_sorts: Vec::new(),
                    next: 0,
                    gen_mark: self.generated.len(),
                });
                let TelescopeSchedule::Query {
                    continuation,
                    reference,
                } = self.schedule_telescope(state)?;
                self.continuations.push(continuation);
                Advance::Query(reference)
            }
            Dispatch::Let { binders, body } => Advance::Query(self.begin_let(binders, body)?),
            Dispatch::Projection { state } => {
                let scrutinee = state.scrutinee;
                self.continuations
                    .push(Continuation::ProjectionScrutinee { state });
                Advance::Query(scrutinee)
            }
        })
    }

    /// Hand `value`, the type just inferred, to the continuation waiting on it.
    #[inline(never)]
    fn resume(
        &mut self,
        continuation: Continuation,
        value: Arc<WireExpr>,
    ) -> Result<Advance, LeafHalt> {
        Ok(match continuation {
            Continuation::Record {
                reference,
                steps_before,
            } => {
                let steps_needed = self.control.progress.steps.saturating_sub(steps_before);
                self.inferred_types
                    .insert(reference, self.mode.is_checking(), Arc::clone(&value));
                self.record_structural_inferred(reference, &value, steps_needed)?;
                Advance::Inferred(value)
            }
            Continuation::ApplicationHead { arguments } => {
                if self.mode == InferenceMode::InferOnly {
                    Advance::Inferred(Arc::new(self.infer_only_application(value, &arguments)?))
                } else {
                    let (continuation, argument) =
                        self.schedule_checking_argument(FunctionState::new(value), arguments, 0)?;
                    self.continuations.push(continuation);
                    Advance::Query(argument)
                }
            }
            Continuation::ApplicationArgument {
                arguments,
                index,
                mut function,
                domain,
                argument,
                conversion,
            } => {
                self.compare_domain(index, conversion, &value, &domain)?;
                let (_, body) = Self::pi_parts(&function)?;
                function.root = body;
                function.instantiations.push(argument);
                let next = index.saturating_add(1);
                if next == arguments.len() {
                    Advance::Inferred(Arc::new(self.materialize_function_subterm(
                        &function,
                        function.root,
                        InferencePhase::Codomain,
                    )?))
                } else {
                    let (continuation, argument) =
                        self.schedule_checking_argument(function, arguments, next)?;
                    self.continuations.push(continuation);
                    Advance::Query(argument)
                }
            }
            Continuation::TelescopeDomain {
                mut state,
                domain,
                local_name,
                local_reference,
            } => {
                self.in_flight_assumptions.remove(&local_name);
                match state.kind {
                    TelescopeKind::Lambda => {
                        self.ensure_sort(
                            InferenceSortSite::LambdaBinder { binder: state.next },
                            &value,
                            false,
                        )?;
                    }
                    TelescopeKind::Forall => {
                        let sort = self
                            .ensure_sort(
                                InferenceSortSite::ForallBinder { binder: state.next },
                                &value,
                                true,
                            )?
                            .ok_or(LeafHalt::Fault(InferenceFault::EmptyWorklist))?;
                        state.domain_sorts.push(sort);
                    }
                }
                self.install_telescope_binder(&mut state, domain, local_name, local_reference)?;
                let TelescopeSchedule::Query {
                    continuation,
                    reference,
                } = self.schedule_telescope(state)?;
                self.continuations.push(continuation);
                Advance::Query(reference)
            }
            Continuation::TelescopeBody { state } => {
                Advance::Inferred(Arc::new(match state.kind {
                    TelescopeKind::Lambda => {
                        self.complete_lambda(*state, Arc::unwrap_or_clone(value))?
                    }
                    TelescopeKind::Forall => self.complete_forall(*state, &value)?,
                }))
            }
            Continuation::LetDeclaredType { state } => {
                Advance::Query(self.after_let_declared_type(state, &value)?)
            }
            Continuation::LetValue { state } => {
                Advance::Query(self.after_let_value(state, &value)?)
            }
            Continuation::LetBody { state } => Advance::Inferred(Arc::new(
                self.complete_let(*state, Arc::unwrap_or_clone(value))?,
            )),
            Continuation::ProjectionScrutinee { state } => {
                self.complete_projection(*state, &value)?
            }
            Continuation::ProjectionSort(pending) => {
                let (telescope, enclosing_mode) = *pending;
                self.mode = enclosing_mode;
                let from_prop = self.is_projection_prop_sort(&value)?;
                self.finish_projection(telescope, from_prop)?
            }
            Continuation::ProjectionFieldSort { checks, field } => {
                if !self.is_projection_prop_sort(&value)? {
                    return Err(LeafHalt::Refused(InferenceRefusal::ProjectionFromProp {
                        structure: checks.structure,
                        field,
                    }));
                }
                self.next_projection_domain(checks)
            }
        })
    }
}

pub fn infer(
    term: &WireExpr,
    context: &InferenceContext,
    mode: InferenceMode,
    budget: InferenceBudget,
) -> InferenceOutcome {
    infer_with(term, context, mode, budget, || false)
}

pub fn infer_with(
    term: &WireExpr,
    context: &InferenceContext,
    mode: InferenceMode,
    budget: InferenceBudget,
    mut cancelled: impl FnMut() -> bool,
) -> InferenceOutcome {
    infer_policy(term, context, mode, budget, true, &mut cancelled)
}

pub(super) fn infer_without_proof_conversion(
    term: &WireExpr,
    context: &InferenceContext,
    mode: InferenceMode,
    budget: InferenceBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> InferenceOutcome {
    infer_policy(term, context, mode, budget, false, cancelled)
}

fn infer_policy(
    term: &WireExpr,
    context: &InferenceContext,
    mode: InferenceMode,
    budget: InferenceBudget,
    allow_proof_conversion: bool,
    cancelled: &mut dyn FnMut() -> bool,
) -> InferenceOutcome {
    let mut control = Control::new(budget);
    let max_equiv_nodes = control.budget.max_proof_conversion_memo_nodes;
    let mut engine = Box::new(InferenceEngine {
        allow_proof_conversion,
        reduction: Cow::Borrowed(context.reduction()),
        input: term,
        context,
        mode,
        control: &mut control,
        cancelled,
        generated: Vec::new(),
        generated_origins: Vec::new(),
        live_generated_nodes: 0,
        scoped_locals: BTreeMap::new(),
        in_flight_assumptions: crate::whnf::memo::FastHashSet::default(),
        assumption_pool: AssumptionPool::default(),
        closed_domains: crate::whnf::memo::FastHashMap::default(),
        closed_domains_nodes: 0,
        reserved_names: None,
        next_local_identity: 0,
        continuations: Vec::new(),
        arena_facts: crate::whnf::memo::FastHashMap::default(),
        arena_hashes: crate::whnf::memo::FastHashMap::default(),
        inferred_types: BoundedInferredTypes::default(),
        structural_inferred: StructuralInferredCache::default(),
        domain_conversions: proof_conversion::DomainEqualityCache::default(),
        proof_conv_equiv: proof_conversion::EquivManager::new(max_equiv_nodes),
        proof_conv_next_local: 0,
        proof_conv_caches: proof_conversion::ProofConvCaches::default(),
        argument_memo: ArgumentMemo::default(),
        argument_memo_bindings: Vec::new(),
        const_type_cache: ConstInstCache::default(),
        constant_lookup: crate::environment::ConstantLookupCache::default(),
        proof_conv_context: None,
        proof_conv_reserved: None,
        proof_conv_scanned_locals: crate::whnf::memo::FastHashSet::default(),
    });
    let result = engine.run();
    finish(result, control.progress)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn private_missing_root_is_an_internal_fault() {
        let root = ExprId::from_index(0).expect("zero expression index exists");
        let broken = WireExpr::from_parts(Vec::new(), Vec::new(), root);
        assert!(matches!(
            infer(
                &broken,
                &InferenceContext::empty(ConstantEnvironment::empty()),
                InferenceMode::InferOnly,
                InferenceBudget::unlimited(),
            ),
            InferenceOutcome::InternalFault {
                fault: InferenceFault::Inspection(TermFault::MissingExpression {
                    input: TermInput::Subject,
                    index: 0,
                }),
                ..
            }
        ));
    }

    #[test]
    fn private_malformed_lambda_child_is_an_internal_fault_and_recovery_is_clean() {
        let domain = ExprId::from_index(0).expect("zero expression index exists");
        let body = ExprId::from_index(7).expect("small expression index exists");
        let root = ExprId::from_index(1).expect("one expression index exists");
        let broken = WireExpr::from_parts(
            vec![
                ExprNode::NatLiteral {
                    limbs_le: crate::wire::SmallLimbs::new(),
                },
                ExprNode::Lambda {
                    binder_name: WireName::default(),
                    binder_type: domain,
                    body,
                    style: BinderStyle::Default,
                },
            ],
            Vec::new(),
            root,
        );
        let context = InferenceContext::empty(ConstantEnvironment::empty());
        assert!(matches!(
            infer(
                &broken,
                &context,
                InferenceMode::InferOnly,
                InferenceBudget::unlimited(),
            ),
            InferenceOutcome::InternalFault {
                fault: InferenceFault::Inspection(TermFault::NonBackwardExpressionReference {
                    input: TermInput::Subject,
                    parent: 1,
                    child: 7,
                }),
                ..
            }
        ));

        let zero = LevelId::from_index(0).expect("zero level index exists");
        let healthy_root = ExprId::from_index(0).expect("zero expression index exists");
        let healthy = WireExpr::from_parts(
            vec![ExprNode::Sort { level: zero }],
            vec![LevelNode::Zero],
            healthy_root,
        );
        assert!(matches!(
            infer(
                &healthy,
                &context,
                InferenceMode::InferOnly,
                InferenceBudget::unlimited(),
            ),
            InferenceOutcome::Complete(_)
        ));
    }

    #[test]
    fn private_malformed_forall_child_is_an_internal_fault_and_recovery_is_clean() {
        let zero = LevelId::from_index(0).expect("zero level index exists");
        let domain = ExprId::from_index(0).expect("zero expression index exists");
        let body = ExprId::from_index(7).expect("small expression index exists");
        let root = ExprId::from_index(1).expect("one expression index exists");
        let broken = WireExpr::from_parts(
            vec![
                ExprNode::Sort { level: zero },
                ExprNode::Forall {
                    binder_name: WireName::default(),
                    binder_type: domain,
                    body,
                    style: BinderStyle::Default,
                },
            ],
            vec![LevelNode::Zero],
            root,
        );
        let context = InferenceContext::empty(ConstantEnvironment::empty());
        assert!(matches!(
            infer(
                &broken,
                &context,
                InferenceMode::InferOnly,
                InferenceBudget::unlimited(),
            ),
            InferenceOutcome::InternalFault {
                fault: InferenceFault::Inspection(TermFault::NonBackwardExpressionReference {
                    input: TermInput::Subject,
                    parent: 1,
                    child: 7,
                }),
                ..
            }
        ));

        let healthy_root = ExprId::from_index(0).expect("zero expression index exists");
        let healthy = WireExpr::from_parts(
            vec![ExprNode::Sort { level: zero }],
            vec![LevelNode::Zero],
            healthy_root,
        );
        assert!(matches!(
            infer(
                &healthy,
                &context,
                InferenceMode::InferOnly,
                InferenceBudget::unlimited(),
            ),
            InferenceOutcome::Complete(_)
        ));
    }

    #[test]
    fn reserved_local_names_tracks_bindings_incrementally_without_rewalking_context() {
        let zero = LevelId::from_index(0).expect("zero level index");
        let sort0 = WireExpr::from_parts(
            vec![ExprNode::Sort { level: zero }],
            vec![LevelNode::Zero],
            ExprId::ZERO,
        );
        let mut locals = Vec::new();
        let mut expected = Vec::new();
        for i in 0..64u64 {
            let name = WireName::from_parts(vec![
                NamePart::Text("local".to_owned()),
                NamePart::Numeric {
                    value: i,
                    overflowed: false,
                },
            ]);
            expected.push(name.clone());
            locals.push(LocalDeclaration::assumption(name, sort0.clone()));
        }
        let context = InferenceContext::new(locals, Vec::new(), ConstantEnvironment::empty())
            .expect("valid local context");
        assert_eq!(context.reserved_local_names.len(), 64);
        for name in &expected {
            assert!(context.has_reserved_local_name(name));
        }
        // Inferring a small binder expression inside a large local context must
        // not re-walk all 64 prior local declarations to reserve names.
        let one = LevelId::from_index(1).expect("one level index");
        let domain = ExprId::from_index(0).expect("domain");
        let body = ExprId::from_index(1).expect("body");
        let root = ExprId::from_index(2).expect("root");
        let lam = WireExpr::from_parts(
            vec![
                ExprNode::Sort { level: zero },
                ExprNode::Bound { index: 0 },
                ExprNode::Lambda {
                    binder_name: WireName::default(),
                    binder_type: domain,
                    body,
                    style: BinderStyle::Default,
                },
            ],
            vec![LevelNode::Zero, LevelNode::Succ(zero)],
            root,
        );
        let _ = one;
        let mut budget = InferenceBudget::unlimited();
        budget.max_steps = 32;
        assert!(matches!(
            infer(&lam, &context, InferenceMode::InferOnly, budget),
            InferenceOutcome::Complete(_)
        ));
    }

    #[test]
    fn private_lambda_compacts_shared_level_dependencies_in_dependency_order() {
        let zero = LevelId::from_index(0).expect("zero level index exists");
        let one = LevelId::from_index(1).expect("one level index exists");
        let two = LevelId::from_index(2).expect("two level index exists");
        let maximum = LevelId::from_index(3).expect("three level index exists");
        let domain = ExprId::from_index(0).expect("zero expression index exists");
        let body = ExprId::from_index(1).expect("one expression index exists");
        let root = ExprId::from_index(2).expect("two expression index exists");
        let lambda = WireExpr::from_parts(
            vec![
                ExprNode::Sort { level: maximum },
                ExprNode::Bound { index: 0 },
                ExprNode::Lambda {
                    binder_name: WireName::default(),
                    binder_type: domain,
                    body,
                    style: BinderStyle::Default,
                },
            ],
            vec![
                LevelNode::Zero,
                LevelNode::Succ(zero),
                LevelNode::Succ(one),
                LevelNode::Max(two, one),
            ],
            root,
        );
        assert!(matches!(
            infer(
                &lambda,
                &InferenceContext::empty(ConstantEnvironment::empty()),
                InferenceMode::InferOnly,
                InferenceBudget::unlimited(),
            ),
            InferenceOutcome::Complete(InferenceResult {
                progress: InferenceProgress {
                    lambda_binders: 1,
                    ..
                },
                ..
            })
        ));
    }

    #[test]
    fn structural_inferred_cache_deduplicates_opened_subterms_across_depths() {
        use crate::environment::{
            ConstantDeclaration, ConstantEntry, EnvironmentBudget, EnvironmentOutcome,
        };
        let env_entries = vec![
            ConstantEntry::new(
                WireName::from_parts(vec![NamePart::Text("A".into())]),
                ConstantDeclaration::header(
                    Vec::new(),
                    WireExpr::from_parts(
                        vec![ExprNode::Sort {
                            level: LevelId::ZERO,
                        }],
                        vec![LevelNode::Zero],
                        ExprId::ZERO,
                    ),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                WireName::from_parts(vec![NamePart::Text("f".into())]),
                ConstantDeclaration::header(
                    Vec::new(),
                    WireExpr::from_parts(
                        vec![
                            ExprNode::Constant {
                                name: WireName::from_parts(vec![NamePart::Text("A".into())]),
                                levels: crate::wire::SmallLevels::new(),
                            },
                            ExprNode::Forall {
                                binder_name: WireName::from_parts(vec![NamePart::Text("x".into())]),
                                binder_type: ExprId::ZERO,
                                body: ExprId::ZERO,
                                style: BinderStyle::Default,
                            },
                        ],
                        Vec::new(),
                        ExprId::from_index(1).expect("id 1"),
                    ),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                WireName::from_parts(vec![NamePart::Text("pair".into())]),
                ConstantDeclaration::header(
                    Vec::new(),
                    WireExpr::from_parts(
                        vec![
                            ExprNode::Constant {
                                name: WireName::from_parts(vec![NamePart::Text("A".into())]),
                                levels: crate::wire::SmallLevels::new(),
                            },
                            ExprNode::Forall {
                                binder_name: WireName::from_parts(vec![NamePart::Text("y".into())]),
                                binder_type: ExprId::ZERO,
                                body: ExprId::ZERO,
                                style: BinderStyle::Default,
                            },
                            ExprNode::Forall {
                                binder_name: WireName::from_parts(vec![NamePart::Text("x".into())]),
                                binder_type: ExprId::ZERO,
                                body: ExprId::from_index(1).expect("id 1"),
                                style: BinderStyle::Default,
                            },
                        ],
                        Vec::new(),
                        ExprId::from_index(2).expect("id 2"),
                    ),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
        ];
        let EnvironmentOutcome::Complete { environment, .. } =
            ConstantEnvironment::build(env_entries, EnvironmentBudget::unlimited())
        else {
            panic!("test environment must build");
        };
        let context = InferenceContext::empty(environment);

        // `fun (x : A) => pair (f (f (f x))) ((fun (_ : A) => f (f (f x))) x)`
        // The two `f (f (f x))` subterms have different de Bruijn indices (`bvar 0`
        // vs `bvar 1`) in the input arena, so they cannot share a `TermReference`,
        // yet once opened to the same `_fln_checker_local.0` they are structurally
        // identical and must hit the structural cache.
        let id = |n: usize| ExprId::from_index(n).expect("small id");
        let a_name = WireName::from_parts(vec![NamePart::Text("A".into())]);
        let f_name = WireName::from_parts(vec![NamePart::Text("f".into())]);
        let pair_name = WireName::from_parts(vec![NamePart::Text("pair".into())]);
        let mut nodes = vec![
            ExprNode::Constant {
                name: a_name.clone(),
                levels: crate::wire::SmallLevels::new(),
            }, // 0: A
            ExprNode::Constant {
                name: f_name.clone(),
                levels: crate::wire::SmallLevels::new(),
            }, // 1: f
            ExprNode::Constant {
                name: pair_name,
                levels: crate::wire::SmallLevels::new(),
            }, // 2: pair
            ExprNode::Bound { index: 0 }, // 3: bvar 0
            ExprNode::Bound { index: 1 }, // 4: bvar 1
        ];
        // Build chain of 12 `f` applications around bvar 0 (depth 0)
        let mut cur0 = id(3);
        for _ in 0..12 {
            let next = nodes.len();
            nodes.push(ExprNode::Apply {
                function: id(1),
                argument: cur0,
            });
            cur0 = id(next);
        }
        // Build identical chain of 12 `f` applications around bvar 1 (depth 1)
        let mut cur1 = id(4);
        for _ in 0..12 {
            let next = nodes.len();
            nodes.push(ExprNode::Apply {
                function: id(1),
                argument: cur1,
            });
            cur1 = id(next);
        }
        let inner_lam = id(nodes.len());
        nodes.push(ExprNode::Lambda {
            binder_name: WireName::from_parts(vec![NamePart::Text("_".into())]),
            binder_type: id(0),
            body: cur1,
            style: BinderStyle::Default,
        });
        let inner_app = id(nodes.len());
        nodes.push(ExprNode::Apply {
            function: inner_lam,
            argument: id(3),
        });
        let p1 = id(nodes.len());
        nodes.push(ExprNode::Apply {
            function: id(2),
            argument: cur0,
        });
        let p2 = id(nodes.len());
        nodes.push(ExprNode::Apply {
            function: p1,
            argument: inner_app,
        });
        let root = id(nodes.len());
        nodes.push(ExprNode::Lambda {
            binder_name: WireName::from_parts(vec![NamePart::Text("x".into())]),
            binder_type: id(0),
            body: p2,
            style: BinderStyle::Default,
        });
        let term = WireExpr::from_parts(nodes, Vec::new(), root);
        let outcome = infer(
            &term,
            &context,
            InferenceMode::Checking {
                declaration_safety: DefinitionSafety::Safe,
            },
            InferenceBudget::unlimited(),
        );
        let InferenceOutcome::Complete(result) = outcome else {
            panic!("expected complete inference: {outcome:?}");
        };
        // Only the first 12-deep `f` chain plus the 3 outer applications (pair, pair _, inner_lam x)
        // should charge application arguments — the second 12-deep `f` chain hits structurally.
        assert!(
            result.progress.application_arguments < 20,
            "second opened f-chain should hit structural cache; observed {} application_arguments",
            result.progress.application_arguments
        );
    }

    #[test]
    fn structural_cache_respects_binder_metadata_and_tight_step_budgets() {
        use crate::environment::{
            ConstantDeclaration, ConstantEntry, EnvironmentBudget, EnvironmentOutcome,
        };
        let a_name = WireName::from_parts(vec![NamePart::Text("A".into())]);
        let env_entries = vec![ConstantEntry::new(
            a_name.clone(),
            ConstantDeclaration::header(
                Vec::new(),
                WireExpr::from_parts(
                    vec![ExprNode::Sort {
                        level: LevelId::ZERO,
                    }],
                    vec![LevelNode::Zero],
                    ExprId::ZERO,
                ),
                ConstantKind::Axiom,
                ConstantSafety::Safe,
            ),
        )];
        let EnvironmentOutcome::Complete { environment, .. } =
            ConstantEnvironment::build(env_entries, EnvironmentBudget::unlimited())
        else {
            panic!("test environment must build");
        };
        let context = InferenceContext::empty(environment);

        // Two lambdas with distinct binder names (`x` vs `y`) must infer distinct
        // `Forall` binder names and must not alias in the structural cache.
        let id = |n: usize| ExprId::from_index(n).expect("small id");
        let term_x = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: a_name.clone(),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Bound { index: 0 },
                ExprNode::Lambda {
                    binder_name: WireName::from_parts(vec![NamePart::Text("x".into())]),
                    binder_type: id(0),
                    body: id(1),
                    style: BinderStyle::Default,
                },
            ],
            Vec::new(),
            id(2),
        );
        let term_y = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: a_name,
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Bound { index: 0 },
                ExprNode::Lambda {
                    binder_name: WireName::from_parts(vec![NamePart::Text("y".into())]),
                    binder_type: id(0),
                    body: id(1),
                    style: BinderStyle::Default,
                },
            ],
            Vec::new(),
            id(2),
        );
        let Ok(hx) = compute_arena_structural_hashes(&term_x) else {
            panic!("hashes x failed");
        };
        let Ok(hy) = compute_arena_structural_hashes(&term_y) else {
            panic!("hashes y failed");
        };
        assert_ne!(hx[2], hy[2], "distinct binder names must hash differently");
        let fx = match inspect_nodes_with(&term_x, TermBudget::unlimited(), &mut || false) {
            TermOutcome::Complete(f) => f,
            other => panic!("inspect x: {other:?}"),
        };
        let Ok(eq) = subterms_structurally_equal_and_in_scope(
            &term_x,
            &fx,
            &hx,
            id(2),
            &term_y,
            &hy,
            id(2),
            &BTreeMap::new(),
            &context,
            &mut || false,
            InferenceProgress::default(),
        ) else {
            panic!("structural eq failed");
        };
        assert!(
            !eq,
            "distinct binder names must not compare structurally equal"
        );
    }

    #[test]
    fn assumption_pool_reuses_sibling_locals_and_isolates_nested_and_let_binders() {
        use crate::environment::{
            ConstantDeclaration, ConstantEntry, EnvironmentBudget, EnvironmentOutcome,
        };
        let a_name = WireName::from_parts(vec![NamePart::Text("A".into())]);
        let f_name = WireName::from_parts(vec![NamePart::Text("f".into())]);
        let pair_fn_name = WireName::from_parts(vec![NamePart::Text("pairFn".into())]);
        let pair_a_name = WireName::from_parts(vec![NamePart::Text("pairA".into())]);
        let a1_name = WireName::from_parts(vec![NamePart::Text("a1".into())]);
        let a2_name = WireName::from_parts(vec![NamePart::Text("a2".into())]);
        let id = |n: usize| ExprId::from_index(n).expect("small id");
        let sort0 = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: LevelId::ZERO,
            }],
            vec![LevelNode::Zero],
            ExprId::ZERO,
        );
        let a_const = WireExpr::from_parts(
            vec![ExprNode::Constant {
                name: a_name.clone(),
                levels: crate::wire::SmallLevels::new(),
            }],
            Vec::new(),
            ExprId::ZERO,
        );
        // A -> A
        let a_to_a = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: a_name.clone(),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Forall {
                    binder_name: WireName::from_parts(vec![NamePart::Text("x".into())]),
                    binder_type: id(0),
                    body: id(0),
                    style: BinderStyle::Default,
                },
            ],
            Vec::new(),
            id(1),
        );
        // (A -> A) -> (A -> A) -> A
        let pair_fn_ty = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: a_name.clone(),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Forall {
                    binder_name: WireName::from_parts(vec![NamePart::Text("x".into())]),
                    binder_type: id(0),
                    body: id(0),
                    style: BinderStyle::Default,
                },
                ExprNode::Forall {
                    binder_name: WireName::from_parts(vec![NamePart::Text("g".into())]),
                    binder_type: id(1),
                    body: id(0),
                    style: BinderStyle::Default,
                },
                ExprNode::Forall {
                    binder_name: WireName::from_parts(vec![NamePart::Text("h".into())]),
                    binder_type: id(1),
                    body: id(2),
                    style: BinderStyle::Default,
                },
            ],
            Vec::new(),
            id(3),
        );
        // A -> A -> A
        let pair_a_ty = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: a_name.clone(),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Forall {
                    binder_name: WireName::from_parts(vec![NamePart::Text("y".into())]),
                    binder_type: id(0),
                    body: id(0),
                    style: BinderStyle::Default,
                },
                ExprNode::Forall {
                    binder_name: WireName::from_parts(vec![NamePart::Text("x".into())]),
                    binder_type: id(0),
                    body: id(1),
                    style: BinderStyle::Default,
                },
            ],
            Vec::new(),
            id(2),
        );
        let env_entries = vec![
            ConstantEntry::new(
                a_name.clone(),
                ConstantDeclaration::header(
                    Vec::new(),
                    sort0,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                f_name.clone(),
                ConstantDeclaration::header(
                    Vec::new(),
                    a_to_a,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                pair_fn_name.clone(),
                ConstantDeclaration::header(
                    Vec::new(),
                    pair_fn_ty,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                pair_a_name.clone(),
                ConstantDeclaration::header(
                    Vec::new(),
                    pair_a_ty,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                a1_name.clone(),
                ConstantDeclaration::header(
                    Vec::new(),
                    a_const.clone(),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                a2_name.clone(),
                ConstantDeclaration::header(
                    Vec::new(),
                    a_const,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
        ];
        let EnvironmentOutcome::Complete { environment, .. } =
            ConstantEnvironment::build(env_entries, EnvironmentBudget::unlimited())
        else {
            panic!("test environment must build");
        };
        let context = InferenceContext::empty(environment);

        // 1. Sibling lambdas over the same domain `A`:
        //    `pairFn (fun (x : A) => f^15 x) (fun (y : A) => f^15 y)`
        //    The second sibling reuses the pooled assumption local name for `A`,
        //    so its opened 15-deep `f` chain hits `StructuralInferredCache` instead
        //    of paying another 15 application-argument checks.
        let mut nodes = vec![
            ExprNode::Constant {
                name: a_name.clone(),
                levels: crate::wire::SmallLevels::new(),
            }, // 0: A
            ExprNode::Constant {
                name: f_name.clone(),
                levels: crate::wire::SmallLevels::new(),
            }, // 1: f
            ExprNode::Constant {
                name: pair_fn_name,
                levels: crate::wire::SmallLevels::new(),
            }, // 2: pairFn
            ExprNode::Bound { index: 0 }, // 3: bvar 0
        ];
        let mut chain1 = id(3);
        for _ in 0..15 {
            let next = nodes.len();
            nodes.push(ExprNode::Apply {
                function: id(1),
                argument: chain1,
            });
            chain1 = id(next);
        }
        let mut chain2 = id(3);
        for _ in 0..15 {
            let next = nodes.len();
            nodes.push(ExprNode::Apply {
                function: id(1),
                argument: chain2,
            });
            chain2 = id(next);
        }
        let lam1 = id(nodes.len());
        nodes.push(ExprNode::Lambda {
            binder_name: WireName::from_parts(vec![NamePart::Text("x".into())]),
            binder_type: id(0),
            body: chain1,
            style: BinderStyle::Default,
        });
        let lam2 = id(nodes.len());
        nodes.push(ExprNode::Lambda {
            binder_name: WireName::from_parts(vec![NamePart::Text("y".into())]),
            binder_type: id(0),
            body: chain2,
            style: BinderStyle::Default,
        });
        let app1 = id(nodes.len());
        nodes.push(ExprNode::Apply {
            function: id(2),
            argument: lam1,
        });
        let root = id(nodes.len());
        nodes.push(ExprNode::Apply {
            function: app1,
            argument: lam2,
        });
        let sibling_term = WireExpr::from_parts(nodes, Vec::new(), root);
        let InferenceOutcome::Complete(res) = infer(
            &sibling_term,
            &context,
            InferenceMode::Checking {
                declaration_safety: DefinitionSafety::Safe,
            },
            InferenceBudget::unlimited(),
        ) else {
            panic!("sibling lambdas must infer cleanly");
        };
        assert!(
            res.progress.application_arguments < 20,
            "second sibling lambda must reuse pooled local and hit structural cache; observed {} args",
            res.progress.application_arguments
        );
        assert_eq!(
            res.progress.local_identity_candidates, 2,
            "both sibling binders must still charge local_identity_candidates"
        );

        // 2. Nested lambdas with the same domain `A` must NOT collide:
        //    `fun (x : A) => fun (y : A) => pairA x y`
        let nested_term = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: a_name.clone(),
                    levels: crate::wire::SmallLevels::new(),
                }, // 0: A
                ExprNode::Constant {
                    name: pair_a_name.clone(),
                    levels: crate::wire::SmallLevels::new(),
                }, // 1: pairA
                ExprNode::Bound { index: 1 }, // 2: x
                ExprNode::Bound { index: 0 }, // 3: y
                ExprNode::Apply {
                    function: id(1),
                    argument: id(2),
                }, // 4: pairA x
                ExprNode::Apply {
                    function: id(4),
                    argument: id(3),
                }, // 5: pairA x y
                ExprNode::Lambda {
                    binder_name: WireName::from_parts(vec![NamePart::Text("y".into())]),
                    binder_type: id(0),
                    body: id(5),
                    style: BinderStyle::Default,
                }, // 6
                ExprNode::Lambda {
                    binder_name: WireName::from_parts(vec![NamePart::Text("x".into())]),
                    binder_type: id(0),
                    body: id(6),
                    style: BinderStyle::Default,
                }, // 7
            ],
            Vec::new(),
            id(7),
        );
        assert!(matches!(
            infer(
                &nested_term,
                &context,
                InferenceMode::Checking {
                    declaration_safety: DefinitionSafety::Safe,
                },
                InferenceBudget::unlimited(),
            ),
            InferenceOutcome::Complete(_)
        ));

        // 3. Sequential sibling `let` binders with the same type `A` and distinct
        //    values (`a1` vs `a2`) must NOT pool or cross-contaminate:
        //    `pairA (let z : A := a1; z) (let z : A := a2; z)`
        let let_term = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: a_name,
                    levels: crate::wire::SmallLevels::new(),
                }, // 0: A
                ExprNode::Constant {
                    name: pair_a_name,
                    levels: crate::wire::SmallLevels::new(),
                }, // 1: pairA
                ExprNode::Constant {
                    name: a1_name,
                    levels: crate::wire::SmallLevels::new(),
                }, // 2: a1
                ExprNode::Constant {
                    name: a2_name,
                    levels: crate::wire::SmallLevels::new(),
                }, // 3: a2
                ExprNode::Bound { index: 0 }, // 4: z
                ExprNode::Let {
                    declaration_name: WireName::from_parts(vec![NamePart::Text("z".into())]),
                    type_: id(0),
                    value: id(2),
                    body: id(4),
                    non_dependent: false,
                }, // 5: let z : A := a1; z
                ExprNode::Let {
                    declaration_name: WireName::from_parts(vec![NamePart::Text("z".into())]),
                    type_: id(0),
                    value: id(3),
                    body: id(4),
                    non_dependent: false,
                }, // 6: let z : A := a2; z
                ExprNode::Apply {
                    function: id(1),
                    argument: id(5),
                }, // 7
                ExprNode::Apply {
                    function: id(7),
                    argument: id(6),
                }, // 8
            ],
            Vec::new(),
            id(8),
        );
        assert!(matches!(
            infer(
                &let_term,
                &context,
                InferenceMode::Checking {
                    declaration_safety: DefinitionSafety::Safe,
                },
                InferenceBudget::unlimited(),
            ),
            InferenceOutcome::Complete(_)
        ));
    }

    #[test]
    fn heavy_structural_tier_survives_fast_tier_rotations_and_closed_arrows_infer_cleanly() {
        let mut cache = StructuralInferredCache::default();
        let heavy_ty = Arc::new(WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: LevelId::ZERO,
            }],
            vec![LevelNode::Zero],
            ExprId::ZERO,
        ));
        let heavy_ref = TermReference {
            source: ArenaSource::Input,
            root: ExprId::ZERO,
        };
        cache.insert(
            0x1234_5678,
            heavy_ref,
            true,
            Arc::clone(&heavy_ty),
            128,
            true,
            None,
        );
        assert_eq!(cache.heavy.entries, 1);

        // Flood the fast tier past multiple rotations and verify `heavy` stays intact.
        let mut big_nodes = vec![ExprNode::Sort {
            level: LevelId::ZERO,
        }];
        for _ in 0..4095 {
            big_nodes.push(ExprNode::Bound { index: 0 });
        }
        for i in 0..3000u64 {
            let distinct_ty = Arc::new(WireExpr::from_parts(
                big_nodes.clone(),
                vec![LevelNode::Zero],
                ExprId::ZERO,
            ));
            cache.insert(
                i.wrapping_add(1),
                TermReference {
                    source: ArenaSource::Generated(i as usize),
                    root: ExprId::ZERO,
                },
                true,
                distinct_ty,
                4,
                false,
                None,
            );
        }
        assert_eq!(
            cache.heavy.entries, 1,
            "fast-tier rotations must never evict heavy binder entries"
        );
        assert!(cache.heavy.buckets.contains_key(&0x1234_5678));

        // Non-dependent chain of closed Forall arrows `Prop -> Prop -> ... -> Prop`
        // exercises the zero-copy closed domain & body path cleanly.
        let id = |n: usize| ExprId::from_index(n).expect("small id");
        let mut nodes = vec![ExprNode::Sort {
            level: LevelId::ZERO,
        }];
        let mut cur = id(0);
        for _ in 0..32 {
            let next = id(nodes.len());
            nodes.push(ExprNode::Forall {
                binder_name: WireName::default(),
                binder_type: id(0),
                body: cur,
                style: BinderStyle::Default,
            });
            cur = next;
        }
        let arrow = WireExpr::from_parts(nodes, vec![LevelNode::Zero], cur);
        let ctx = InferenceContext::empty(ConstantEnvironment::empty());
        assert!(matches!(
            infer(
                &arrow,
                &ctx,
                InferenceMode::Checking {
                    declaration_safety: DefinitionSafety::Safe,
                },
                InferenceBudget::unlimited(),
            ),
            InferenceOutcome::Complete(_)
        ));
    }
}
