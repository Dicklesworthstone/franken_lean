//! Eager weak-head reduction over checker-owned flat arenas.
//!
//! This module deliberately does not share the primary kernel normalizer. It
//! implements the eager checker portion of KR-200 through KR-204 with flat arena
//! cursors and explicit heap frames: safe-definition delta, metadata stripping,
//! beta, let-zeta, supplied let-bound free unfolding, and explicit-constructor
//! projection and registered quotient computation (KR-955) — plus recursor reduction: iota (KR-316) with the K-flagged
//! corner (KR-317, `to_cnstr_when_K`). Unsafe and partial definitions stay
//! stuck. Nat literal majors are exposed one constructor layer at a time;
//! String literal majors expand through the checker-owned KR-314 path before
//! their constructor rule is applied. Native extensions remain outside this layer.

mod free_bindings;
pub(crate) mod memo;
mod quotient;
mod sharing;

use std::cell::Cell;
use std::collections::{BTreeSet, VecDeque};
use std::fmt;
use std::sync::Arc;

use memo::{FastHashMap, RememberedKGate, WhnfMemo};

/// Work the KR-317 gate's conversion may spend (see
/// `Reducer::k_constructor_types_convert`): comparisons, normalizations, WHNF
/// steps and reductions each, ten times as many arena nodes and a hundred
/// times as many owned units.
const K_GATE_CONVERSION_WORK: u64 = 100_000;

/// Steps and reductions one side's normalization may spend in the KR-317 gate's
/// eager walk (`Reducer::k_constructor_types_equal`). Running out is a gate
/// miss, never a stop of the reduction that asked: normalizing an open index
/// such as `n - 57344` unfolds `Nat.sub` into 57,344 levels of recursion. The
/// bound is per side, so it does not bound a walk whose layers are each cheap;
/// that is why the walk runs only after the gate's conversion, which compares
/// the two sides lazily, as the pin's `is_def_eq` does, has not decided.
const K_GATE_NORMALIZATION_WORK: u64 = 10 * K_GATE_CONVERSION_WORK;

/// The conversion budget of the KR-317 gate: `K_GATE_CONVERSION_WORK` of each
/// kind of work (see `Reducer::k_constructor_types_convert`).
fn k_gate_conversion_budget(materialization: TermBudget) -> crate::defeq::DefEqBudget {
    let work = K_GATE_CONVERSION_WORK;
    crate::defeq::DefEqBudget::new(
        crate::defeq::QuickDefEqBudget::new(work, work),
        work,
        work,
        work.saturating_mul(10),
        work.saturating_mul(100),
        WhnfBudget::new(work, work, materialization),
    )
}

thread_local! {
    /// Whether a KR-317 gate's conversion is running on this thread. That
    /// conversion reduces through WHNF, which may meet another K recursor; the
    /// inner gate then uses the structural comparison alone, so conversions
    /// never nest inside WHNF on the host stack.
    static K_GATE_CONVERTING: Cell<bool> = const { Cell::new(false) };
}

use crate::environment::{
    ConstantDeclaration, ConstantEnvironment, DefinitionBody, DefinitionSafety, RecursorDeclaration,
};
use crate::instantiate::{
    InstantiationFault, InstantiationOutcome, InstantiationRefusal,
    instantiate_term_parameters_from_level_roots_with,
};
use crate::nat_reduce::{
    NatReductionBudget, NatReductionFault, NatReductionOutcome, NatReductionProgress,
    NatReductionQuery, NatReductionScope, NatReductionStop, is_potential_nat_reduction,
    reduce_nat_at_with,
};
use crate::numeric::NatBudget;
use crate::string_reduce::{
    StringExpansionBudget, StringExpansionFault, StringExpansionOutcome, StringExpansionProgress,
    StringExpansionStop, expand_string_literal_with,
};
use crate::term::{
    TermBudget, TermFault, TermLimit, TermOutcome, TermStop, copy_subterm_with, inspect_with,
};
use crate::universe::{UniverseError, level_roots_equal};
use crate::wire::{
    ExprId, ExprNode, LevelId, LevelNode, NamePart, SmallLevels, SmallLimbs, WireExpr, WireName,
    expression_owned_units, level_owned_units, usize_units,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FreeBinding {
    name: WireName,
    value: Arc<WireExpr>,
}

impl FreeBinding {
    pub fn new(name: WireName, value: WireExpr) -> FreeBinding {
        FreeBinding {
            name,
            value: Arc::new(value),
        }
    }

    pub(crate) fn from_shared(name: WireName, value: Arc<WireExpr>) -> FreeBinding {
        FreeBinding { name, value }
    }

    pub fn name(&self) -> &WireName {
        &self.name
    }

    pub fn value(&self) -> &WireExpr {
        &self.value
    }

    pub(crate) fn value_arc(&self) -> &Arc<WireExpr> {
        &self.value
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProjectionRule {
    structure_name: WireName,
    constructor_name: WireName,
    parameter_count: usize,
}

impl ProjectionRule {
    pub fn new(
        structure_name: WireName,
        constructor_name: WireName,
        parameter_count: usize,
    ) -> ProjectionRule {
        ProjectionRule {
            structure_name,
            constructor_name,
            parameter_count,
        }
    }

    pub fn structure_name(&self) -> &WireName {
        &self.structure_name
    }

    pub fn constructor_name(&self) -> &WireName {
        &self.constructor_name
    }

    pub const fn parameter_count(&self) -> usize {
        self.parameter_count
    }
}

#[derive(Default)]
struct CachedBindingsSlice(std::sync::OnceLock<Arc<[FreeBinding]>>);

impl Clone for CachedBindingsSlice {
    fn clone(&self) -> Self {
        let out = std::sync::OnceLock::new();
        if let Some(existing) = self.0.get() {
            let _ = out.set(Arc::clone(existing));
        }
        Self(out)
    }
}

#[inline]
fn bindings_fp_step(prev: u64, name: &WireName) -> u64 {
    (prev.rotate_left(5) ^ name.cached_hash()).wrapping_mul(0x517c_c1b7_2722_0a95)
}

#[derive(Clone, Default)]
pub struct WhnfContext {
    free_bindings: Vec<FreeBinding>,
    /// Incremental name -> first-occurrence index map for `free_bindings`,
    /// maintained across `new`, `push_scoped_binding`, and `pop_scoped_binding`
    /// so `PreparedContext::prepare` does zero `BTreeMap` allocation per WHNF call.
    free_binding_index: FastHashMap<WireName, usize>,
    duplicate_free_binding: Option<(usize, usize)>,
    indexed_free_bindings_len: usize,
    bindings_fp_stack: Vec<u64>,
    free_bindings_shared: CachedBindingsSlice,
    projection_rules: Vec<ProjectionRule>,
    projection_rule_index: FastHashMap<WireName, usize>,
    duplicate_projection_rule: Option<(usize, usize)>,
    constants: ConstantEnvironment,
    /// The safety of the declaration being checked, which decides which
    /// definitions delta may unfold (`ConstantDeclaration::delta_body_in`).
    scope: DefinitionSafety,
    /// Results already computed under this context; see `memo`.
    memo: WhnfMemo,
}

impl PartialEq for WhnfContext {
    fn eq(&self, other: &WhnfContext) -> bool {
        self.free_bindings == other.free_bindings
            && self.projection_rules == other.projection_rules
            && self.constants == other.constants
            && self.scope == other.scope
            && self.memo == other.memo
    }
}

impl Eq for WhnfContext {}

impl fmt::Debug for WhnfContext {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("WhnfContext")
            .field("free_bindings", &self.free_bindings)
            .field("projection_rules", &self.projection_rules)
            .field("constants", &self.constants)
            .field("scope", &self.scope)
            .finish()
    }
}

impl WhnfContext {
    pub fn new(
        free_bindings: Vec<FreeBinding>,
        projection_rules: Vec<ProjectionRule>,
        constants: ConstantEnvironment,
    ) -> WhnfContext {
        let mut free_binding_index = FastHashMap::default();
        let mut duplicate_free_binding = None;
        let mut bindings_fp_stack = Vec::with_capacity(free_bindings.len());
        let mut fp = 0u64;
        if !free_bindings.is_empty() {
            free_binding_index.reserve(free_bindings.len());
            for (index, binding) in free_bindings.iter().enumerate() {
                fp = bindings_fp_step(fp, &binding.name);
                bindings_fp_stack.push(fp);
                if let Some(&first) = free_binding_index.get(&binding.name) {
                    if duplicate_free_binding.is_none() {
                        duplicate_free_binding = Some((first, index));
                    }
                } else {
                    free_binding_index.insert(binding.name.clone(), index);
                }
            }
        }
        let mut projection_rule_index = FastHashMap::default();
        let mut duplicate_projection_rule = None;
        if !projection_rules.is_empty() {
            projection_rule_index.reserve(projection_rules.len());
            for (index, rule) in projection_rules.iter().enumerate() {
                if let Some(&first) = projection_rule_index.get(&rule.structure_name) {
                    if duplicate_projection_rule.is_none() {
                        duplicate_projection_rule = Some((first, index));
                    }
                } else {
                    projection_rule_index.insert(rule.structure_name.clone(), index);
                }
            }
        }
        let indexed_free_bindings_len = free_bindings.len();
        WhnfContext {
            free_bindings,
            free_binding_index,
            duplicate_free_binding,
            indexed_free_bindings_len,
            bindings_fp_stack,
            free_bindings_shared: CachedBindingsSlice::default(),
            projection_rules,
            projection_rule_index,
            duplicate_projection_rule,
            constants,
            scope: DefinitionSafety::Safe,
            memo: WhnfMemo::default(),
        }
    }

    /// This context for checking a declaration of safety `scope`. A different
    /// scope unfolds different definitions, so it starts its own memo.
    pub fn admitting(&self, scope: DefinitionSafety) -> WhnfContext {
        let mut context = self.clone();
        if scope != self.scope {
            context.scope = scope;
            context.memo = WhnfMemo::default();
        }
        context
    }

    pub fn scope(&self) -> DefinitionSafety {
        self.scope
    }

    /// The body lazy delta may unfold for `constant` in this context.
    pub(crate) fn delta_body<'a>(
        &self,
        constant: &'a ConstantDeclaration,
    ) -> Option<&'a DefinitionBody> {
        constant.delta_body_in(self.scope)
    }

    /// The value WHNF's delta step substitutes for `constant` in this context
    /// (`ConstantDeclaration::unfold_value_in`): a definition's or a theorem's.
    pub(crate) fn unfold_value<'a>(
        &self,
        constant: &'a ConstantDeclaration,
    ) -> Option<&'a WireExpr> {
        constant.unfold_value_in(self.scope)
    }

    pub fn free_bindings(&self) -> &[FreeBinding] {
        &self.free_bindings
    }

    #[inline]
    pub(crate) fn find_free_binding_index(&self, name: &WireName) -> Option<usize> {
        if self.free_bindings.len() != self.indexed_free_bindings_len {
            return self
                .free_bindings
                .iter()
                .position(|binding| binding.name == *name);
        }
        if self.free_bindings.len() <= SMALL_CONTEXT_INDEX_LIMIT {
            self.free_bindings
                .iter()
                .position(|binding| binding.name == *name)
        } else {
            self.free_binding_index.get(name).copied()
        }
    }

    #[inline]
    pub(crate) fn find_free_binding_ref(&self, name: &WireName) -> Option<&FreeBinding> {
        let index = self.find_free_binding_index(name)?;
        self.free_bindings.get(index)
    }

    #[inline]
    fn bindings_fp(&self) -> u64 {
        if self.free_bindings.len() != self.indexed_free_bindings_len {
            let mut fp = 0u64;
            for binding in &self.free_bindings {
                fp = bindings_fp_step(fp, &binding.name);
            }
            return fp;
        }
        self.bindings_fp_stack.last().copied().unwrap_or(0)
    }

    #[inline]
    pub(crate) fn shared_free_bindings(&self) -> Option<&Arc<[FreeBinding]>> {
        if self.free_bindings.is_empty()
            || self.free_bindings.len() != self.indexed_free_bindings_len
        {
            return None;
        }
        Some(
            self.free_bindings_shared
                .0
                .get_or_init(|| Arc::from(self.free_bindings.as_slice())),
        )
    }

    #[inline]
    pub(crate) fn existing_shared_free_bindings(&self) -> Option<&Arc<[FreeBinding]>> {
        if self.free_bindings.len() != self.indexed_free_bindings_len {
            return None;
        }
        self.free_bindings_shared.0.get()
    }

    /// Inference owns the private overlay and checks local-name freshness before
    /// installing a let. The reducer still validates the complete binding set.
    pub(crate) fn push_scoped_binding(&mut self, binding: FreeBinding) {
        let index = self.free_bindings.len();
        let next_fp = bindings_fp_step(self.bindings_fp(), &binding.name);
        if self.free_bindings.len() == self.indexed_free_bindings_len {
            if let Some(&first) = self.free_binding_index.get(&binding.name) {
                if self.duplicate_free_binding.is_none() {
                    self.duplicate_free_binding = Some((first, index));
                }
            } else {
                self.free_binding_index.insert(binding.name.clone(), index);
            }
            self.bindings_fp_stack.push(next_fp);
            self.indexed_free_bindings_len = index + 1;
        }
        self.free_bindings.push(binding);
        self.free_bindings_shared = CachedBindingsSlice::default();
    }

    /// Lexical scopes must close in reverse installation order. Never remove
    /// another binding, including an original caller-supplied local definition.
    pub(crate) fn pop_scoped_binding(&mut self, name: &WireName) -> bool {
        if self
            .free_bindings
            .last()
            .is_some_and(|binding| binding.name() == name)
        {
            let popped_index = self.free_bindings.len() - 1;
            let was_synced = self.free_bindings.len() == self.indexed_free_bindings_len;
            self.free_bindings.pop();
            self.free_bindings_shared = CachedBindingsSlice::default();
            if was_synced {
                self.bindings_fp_stack.pop();
                self.indexed_free_bindings_len = popped_index;
                if self.free_binding_index.get(name) == Some(&popped_index) {
                    self.free_binding_index.remove(name);
                }
                if self
                    .duplicate_free_binding
                    .is_some_and(|(_, second)| second >= popped_index)
                {
                    self.duplicate_free_binding = None;
                    let mut seen = FastHashMap::default();
                    for (idx, b) in self.free_bindings.iter().enumerate() {
                        if let Some(&first) = seen.get(&b.name) {
                            self.duplicate_free_binding = Some((first, idx));
                            break;
                        }
                        seen.insert(&b.name, idx);
                    }
                }
            }
            true
        } else {
            false
        }
    }

    pub fn projection_rules(&self) -> &[ProjectionRule] {
        &self.projection_rules
    }

    pub fn constants(&self) -> &ConstantEnvironment {
        &self.constants
    }

    /// The memo, while no let-bound local is in scope: only then does reduction
    /// read nothing a context can change. The KR-317 gate's outcomes are kept
    /// only here.
    fn memo(&self) -> Option<&WhnfMemo> {
        self.free_bindings.is_empty().then_some(&self.memo)
    }

    /// The memo for weak head normal forms, with the let-bound locals in scope.
    /// Reduction reads those locals' values, so a remembered result belongs to
    /// exactly this binding set (see the memo module).
    fn whnf_memo(&self) -> (&WhnfMemo, &[FreeBinding]) {
        (&self.memo, &self.free_bindings)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WhnfBudget {
    pub max_steps: u64,
    pub max_reductions: u64,
    pub materialization: TermBudget,
    pub string: StringExpansionBudget,
}

impl WhnfBudget {
    pub const fn new(
        max_steps: u64,
        max_reductions: u64,
        materialization: TermBudget,
    ) -> WhnfBudget {
        WhnfBudget {
            max_steps,
            max_reductions,
            materialization,
            string: StringExpansionBudget::new(
                max_steps,
                materialization.max_steps,
                materialization.max_arena_nodes,
                materialization.max_output_units,
            ),
        }
    }

    pub const fn with_string(mut self, string: StringExpansionBudget) -> WhnfBudget {
        self.string = string;
        self
    }

    pub const fn unlimited() -> WhnfBudget {
        WhnfBudget::new(u64::MAX, u64::MAX, TermBudget::unlimited())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WhnfLimit {
    Steps,
    Reductions,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WhnfPhase {
    Initial,
    FreeBinding { index: usize },
    Beta,
    Zeta,
    Iota,
    RebuildApplication,
    RebuildProjection,
    Final,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WhnfRefusal {
    DuplicateFreeBinding {
        first: usize,
        second: usize,
    },
    DuplicateProjectionRule {
        first: usize,
        second: usize,
    },
    FreeBindingCycle {
        binding: usize,
    },
    ProjectionIndexOverflow {
        rule: usize,
        parameter_count: usize,
        field_index: u64,
    },
    DefinitionInstantiation {
        at: usize,
        refusal: InstantiationRefusal,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WhnfStop {
    NatReduction {
        at: usize,
        stop: Box<NatReductionStop>,
        completed_steps: u64,
        completed_reductions: u64,
    },
    Resource {
        limit: WhnfLimit,
        allowed: u64,
        observed: u64,
        at: usize,
        completed_steps: u64,
        completed_reductions: u64,
    },
    Cancelled {
        at: usize,
        polls: u64,
        completed_steps: u64,
        completed_reductions: u64,
    },
    Materialization {
        phase: WhnfPhase,
        stop: TermStop,
        completed_steps: u64,
        completed_reductions: u64,
    },
    DefinitionInstantiation {
        at: usize,
        stop: TermStop,
        completed_steps: u64,
        completed_reductions: u64,
    },
    StringExpansion {
        at: usize,
        stop: StringExpansionStop,
        completed_steps: u64,
        completed_reductions: u64,
    },
    /// Eager WHNF demanded the body of a base theorem projected header-only.
    /// Callers can hydrate that single theorem on demand and retry without
    /// altering checker semantics or limits.
    MissingTheoremBody {
        name: WireName,
        completed_steps: u64,
        completed_reductions: u64,
    },
}

impl WhnfStop {
    pub(crate) fn is_cancelled(&self) -> bool {
        match self {
            WhnfStop::Cancelled { .. } => true,
            WhnfStop::NatReduction { stop, .. } => stop.is_cancelled(),
            WhnfStop::Materialization { stop, .. }
            | WhnfStop::DefinitionInstantiation { stop, .. } => stop.is_cancelled(),
            WhnfStop::StringExpansion { stop, .. } => stop.is_cancelled(),
            WhnfStop::Resource { .. } | WhnfStop::MissingTheoremBody { .. } => false,
        }
    }

    /// If this stop was caused by attempting to unfold a header-only theorem,
    /// returns that theorem's name so the admission host can hydrate it.
    pub fn missing_theorem_body(&self) -> Option<&WireName> {
        match self {
            WhnfStop::MissingTheoremBody { name, .. } => Some(name),
            WhnfStop::NatReduction { stop, .. } => stop.missing_theorem_body(),
            _ => None,
        }
    }

    /// The steps and reductions the stopped run had completed.
    pub(crate) const fn completed_work(&self) -> (u64, u64) {
        match self {
            WhnfStop::NatReduction {
                completed_steps,
                completed_reductions,
                ..
            }
            | WhnfStop::Resource {
                completed_steps,
                completed_reductions,
                ..
            }
            | WhnfStop::Cancelled {
                completed_steps,
                completed_reductions,
                ..
            }
            | WhnfStop::Materialization {
                completed_steps,
                completed_reductions,
                ..
            }
            | WhnfStop::DefinitionInstantiation {
                completed_steps,
                completed_reductions,
                ..
            }
            | WhnfStop::StringExpansion {
                completed_steps,
                completed_reductions,
                ..
            }
            | WhnfStop::MissingTheoremBody {
                completed_steps,
                completed_reductions,
                ..
            } => (*completed_steps, *completed_reductions),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WhnfFault {
    NatReduction {
        at: usize,
        fault: Box<NatReductionFault>,
    },
    Universe {
        at: usize,
        error: UniverseError,
    },
    Term {
        phase: WhnfPhase,
        fault: TermFault,
    },
    MissingLevel {
        input: usize,
        index: usize,
    },
    NonBackwardLevelReference {
        input: usize,
        parent: usize,
        child: usize,
    },
    MissingExpression {
        input: usize,
        index: usize,
    },
    NonBackwardExpressionReference {
        input: usize,
        parent: usize,
        child: usize,
    },
    DefinitionInstantiation {
        at: usize,
        fault: InstantiationFault,
    },
    StringExpansion {
        at: usize,
        fault: StringExpansionFault,
    },
    NonCanonicalNatLiteral {
        at: usize,
    },
    /// The KR-317 gate's conversion faulted (see
    /// `Reducer::k_constructor_types_convert`). A fault is never read as a
    /// gate miss.
    KGateConversion {
        at: usize,
        fault: Box<crate::defeq::DefEqFault>,
    },
    /// The KR-317 gate's typed conversion faulted (see
    /// `Reducer::k_constructor_types_proof_convert`). A fault is never read as
    /// a gate miss.
    KGateProofConversion {
        at: usize,
        fault: Box<crate::infer::InferenceFault>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WhnfResult {
    pub term: WireExpr,
    pub steps: u64,
    pub reductions: u64,
    pub delta_reductions: u64,
    /// Some reductions were spent checking a K gate rather than rewriting the
    /// returned term. A nonzero reduction count alone then need not mean change.
    pub has_auxiliary_work: bool,
    pub string_progress: StringExpansionProgress,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WhnfOutcome {
    Complete(WhnfResult),
    Refused(WhnfRefusal),
    Inconclusive(WhnfStop),
    InternalFault(WhnfFault),
}

/// Numeric arithmetic work performed inside eager WHNF (`NatFrame`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct WhnfNatProgress {
    pub steps: u64,
    pub materialized_limbs: u64,
    pub reductions: u64,
}

/// Outcome of an internal `whnf_core` step that avoids cloning or charging
/// materialization when no reduction occurred and no input copy was made.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum WhnfCoreOutcome {
    Unchanged {
        steps: u64,
        reductions: u64,
        delta_reductions: u64,
        has_auxiliary_work: bool,
        string_progress: StringExpansionProgress,
    },
    Complete {
        result: WhnfResult,
        copied: bool,
    },
    Refused(WhnfRefusal),
    Inconclusive(WhnfStop),
    InternalFault(WhnfFault),
}

/// Result of eager Nat-operand WHNF (`DeltaMode::EagerNat`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct WhnfEagerNatResult {
    pub result: WhnfResult,
    pub nat_progress: WhnfNatProgress,
}

/// Outcome of eager Nat-operand WHNF (`whnf_eager_nat_at_with`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum WhnfEagerNatOutcome {
    Complete(WhnfEagerNatResult),
    PowCap {
        cap: u64,
        steps: u64,
        reductions: u64,
        delta_reductions: u64,
        nat_progress: WhnfNatProgress,
    },
    Refused(WhnfRefusal),
    Inconclusive(WhnfStop),
    InternalFault(WhnfFault),
}

enum Halt {
    Refusal(WhnfRefusal),
    // Keep progress-rich stop payloads off the successful reduction stack:
    // every fallible arena operation otherwise reserves their full size.
    Stop(Box<WhnfStop>),
    Fault(WhnfFault),
}

fn outcome(result: Result<WhnfResult, Halt>) -> WhnfOutcome {
    match result {
        Ok(result) => WhnfOutcome::Complete(result),
        Err(Halt::Refusal(refusal)) => WhnfOutcome::Refused(refusal),
        Err(Halt::Stop(stop)) => WhnfOutcome::Inconclusive(*stop),
        Err(Halt::Fault(fault)) => WhnfOutcome::InternalFault(fault),
    }
}

struct Control {
    budget: WhnfBudget,
    steps: u64,
    reductions: u64,
    polls: u64,
}

impl Control {
    fn new(budget: WhnfBudget) -> Control {
        Control {
            budget,
            steps: 0,
            reductions: 0,
            polls: 0,
        }
    }

    fn poll(&mut self, at: usize, cancelled: &mut dyn FnMut() -> bool) -> Result<(), Halt> {
        self.polls = self.polls.saturating_add(1);
        if cancelled() {
            return Err(Halt::Stop(Box::new(WhnfStop::Cancelled {
                at,
                polls: self.polls,
                completed_steps: self.steps,
                completed_reductions: self.reductions,
            })));
        }
        Ok(())
    }

    fn step(&mut self, at: usize, cancelled: &mut dyn FnMut() -> bool) -> Result<(), Halt> {
        self.poll(at, cancelled)?;
        let observed = self.steps.saturating_add(1);
        if observed > self.budget.max_steps {
            return Err(Halt::Stop(Box::new(WhnfStop::Resource {
                limit: WhnfLimit::Steps,
                allowed: self.budget.max_steps,
                observed,
                at,
                completed_steps: self.steps,
                completed_reductions: self.reductions,
            })));
        }
        self.steps = observed;
        Ok(())
    }

    fn reduction(&mut self, at: usize, cancelled: &mut dyn FnMut() -> bool) -> Result<(), Halt> {
        self.poll(at, cancelled)?;
        let observed = self.reductions.saturating_add(1);
        if observed > self.budget.max_reductions {
            return Err(Halt::Stop(Box::new(WhnfStop::Resource {
                limit: WhnfLimit::Reductions,
                allowed: self.budget.max_reductions,
                observed,
                at,
                completed_steps: self.steps,
                completed_reductions: self.reductions,
            })));
        }
        self.reductions = observed;
        Ok(())
    }

    fn term_halt<T>(&self, phase: WhnfPhase, outcome: TermOutcome<T>) -> Result<T, Halt> {
        match outcome {
            TermOutcome::Complete(value) => Ok(value),
            TermOutcome::Inconclusive(stop) => {
                Err(Halt::Stop(Box::new(WhnfStop::Materialization {
                    phase,
                    stop,
                    completed_steps: self.steps,
                    completed_reductions: self.reductions,
                })))
            }
            TermOutcome::InternalFault(fault) => Err(Halt::Fault(WhnfFault::Term { phase, fault })),
        }
    }
}

const SMALL_CONTEXT_INDEX_LIMIT: usize = 8;

struct PreparedContext<'a> {
    source: &'a WhnfContext,
}

impl<'a> PreparedContext<'a> {
    fn prepare(
        source: &'a WhnfContext,
        control: &mut Control,
        cancelled: &mut dyn FnMut() -> bool,
    ) -> Result<PreparedContext<'a>, Halt> {
        let fb_len = source.free_bindings.len();
        if fb_len != source.indexed_free_bindings_len {
            let mut map = FastHashMap::default();
            for (index, binding) in source.free_bindings.iter().enumerate() {
                control.step(index, cancelled)?;
                if let Some(first) = map.insert(&binding.name, index) {
                    return Err(Halt::Refusal(WhnfRefusal::DuplicateFreeBinding {
                        first,
                        second: index,
                    }));
                }
            }
        } else if let Some((first, second)) = source.duplicate_free_binding {
            for index in 0..=second {
                control.step(index, cancelled)?;
            }
            return Err(Halt::Refusal(WhnfRefusal::DuplicateFreeBinding {
                first,
                second,
            }));
        } else if fb_len <= SMALL_CONTEXT_INDEX_LIMIT
            || control.steps.saturating_add(fb_len as u64) > control.budget.max_steps
        {
            for index in 0..fb_len {
                control.step(index, cancelled)?;
            }
        } else {
            control.poll(0, cancelled)?;
            control.steps = control.steps.saturating_add(fb_len as u64);
        }

        let pr_len = source.projection_rules.len();
        if let Some((first, second)) = source.duplicate_projection_rule {
            for index in 0..=second {
                control.step(index, cancelled)?;
            }
            return Err(Halt::Refusal(WhnfRefusal::DuplicateProjectionRule {
                first,
                second,
            }));
        } else if pr_len <= SMALL_CONTEXT_INDEX_LIMIT
            || control.steps.saturating_add(pr_len as u64) > control.budget.max_steps
        {
            for index in 0..pr_len {
                control.step(index, cancelled)?;
            }
        } else {
            control.poll(0, cancelled)?;
            control.steps = control.steps.saturating_add(pr_len as u64);
        }

        Ok(PreparedContext { source })
    }

    #[inline]
    fn find_free_binding(&self, name: &WireName) -> Option<usize> {
        self.source.find_free_binding_index(name)
    }

    #[inline]
    fn find_projection_rule(&self, structure_name: &WireName) -> Option<usize> {
        if self.source.projection_rules.len() <= SMALL_CONTEXT_INDEX_LIMIT {
            self.source
                .projection_rules
                .iter()
                .position(|rule| rule.structure_name == *structure_name)
        } else {
            self.source
                .projection_rule_index
                .get(structure_name)
                .copied()
        }
    }
}

/// A term under reduction: `root` in `arena`, whose loose bound variables
/// `0..env.len()` stand for the environment's values, innermost first; a loose
/// index at or past `env.len()` is the run's own loose variable `index -
/// env.len()`. Beta and zeta extend the environment instead of rewriting the
/// body, so a step costs what it changes, not the size of the term. A term is
/// rebuilt only where it leaves the reducer (`Composer::copy_cursor`).
///
/// Cursors are made resolved (`Cursor::resolved`): a root is never a bound
/// variable its own environment binds, so reading the root node is enough to
/// classify the term.
///
/// A cursor that is an argument or a bound value may carry a `Thunk`, shared by
/// every copy of it: the first eager evaluation records its weak head normal
/// form there and every later one resumes from it, as the pin's whnf cache
/// shares the result for a term that `instantiate` shared by pointer. Only the
/// evaluation reads it: a term is always rebuilt as written.
#[derive(Clone)]
struct Cursor {
    arena: Arc<WireExpr>,
    root: ExprId,
    env: Env,
    thunk: Option<Arc<Thunk>>,
}

impl Cursor {
    /// A term with no environment: every loose index is the run's own.
    fn closed(arena: Arc<WireExpr>, root: ExprId) -> Cursor {
        Cursor {
            arena,
            root,
            env: Env::default(),
            thunk: None,
        }
    }

    /// `root` in `arena` under `env`, with a root bound by `env` replaced by its
    /// value. Values are stored resolved, so one lookup suffices.
    #[inline]
    fn resolved(arena: Arc<WireExpr>, root: ExprId, env: Env) -> Cursor {
        if !env.is_empty()
            && let Some(ExprNode::Bound { index }) = arena.node(root)
            && let Some(value) = env.get(*index)
        {
            return value.clone();
        }
        Cursor {
            arena,
            root,
            env,
            thunk: None,
        }
    }

    /// A subterm of this cursor's term, in the same environment.
    #[inline]
    fn child(&self, root: ExprId) -> Cursor {
        Cursor::resolved(Arc::clone(&self.arena), root, self.env.clone())
    }

    /// Advance this cursor in place to a subterm without cloning/dropping `arena` or `env`.
    #[inline]
    fn into_child(mut self, root: ExprId) -> Cursor {
        if !self.env.is_empty()
            && let Some(ExprNode::Bound { index }) = self.arena.node(root)
            && let Some(value) = self.env.get(*index)
        {
            return value.clone();
        }
        self.root = root;
        self.thunk = None;
        self
    }

    /// This cursor, sharing one evaluation among its copies when it is a
    /// computation rather than already a head form.
    fn shared(mut self) -> Cursor {
        if self.thunk.is_none()
            && matches!(
                self.arena.node(self.root),
                Some(
                    ExprNode::Apply { .. }
                        | ExprNode::Let { .. }
                        | ExprNode::Projection { .. }
                        | ExprNode::Metadata { .. }
                        | ExprNode::Constant { .. }
                )
            )
        {
            self.thunk = Some(Arc::new(Thunk::default()));
        }
        self
    }
}

/// A term by pointer structure: a node of an arena, with the identity of each
/// environment value its loose indices refer to. Two cursors with one key denote
/// the same term, so they share one evaluation.
#[derive(Clone, PartialEq, Eq, Hash)]
struct WhnfKey {
    arena: usize,
    node: usize,
    values: Vec<ValueIdentity>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ValueIdentity {
    /// A shared value: its thunk.
    Thunk(usize),
    /// A value with no environment: its node.
    Closed(usize, usize),
}

/// A canonical spelling of universe values: equal levels spell the same.
/// `None` for a spelling too long to be worth a cache key.
fn level_key(nodes: &[LevelNode], roots: &[LevelId]) -> Option<String> {
    let mut key = String::new();
    for root in roots {
        let mut pending = vec![*root];
        while let Some(id) = pending.pop() {
            if key.len() > 1024 {
                return None;
            }
            match nodes.get(id.index())? {
                LevelNode::Zero => key.push('Z'),
                LevelNode::Succ(child) => {
                    key.push('S');
                    pending.push(*child);
                }
                LevelNode::Max(left, right) => {
                    key.push('M');
                    pending.push(*right);
                    pending.push(*left);
                }
                LevelNode::IMax(left, right) => {
                    key.push('I');
                    pending.push(*right);
                    pending.push(*left);
                }
                node @ (LevelNode::Parameter(name) | LevelNode::Meta(name)) => {
                    key.push(if matches!(node, LevelNode::Meta(_)) {
                        '?'
                    } else {
                        'P'
                    });
                    for part in name.parts() {
                        match part {
                            NamePart::Text(text) => {
                                key.push('"');
                                key.push_str(&text.len().to_string());
                                key.push(':');
                                key.push_str(text);
                            }
                            NamePart::Numeric { .. } => key.push_str(&format!("#{part:?}")),
                        }
                    }
                    key.push(';');
                }
            }
        }
        key.push('|');
    }
    Some(key)
}

/// The weak head normal form of a shared cursor, once evaluated eagerly.
#[derive(Default)]
struct Thunk {
    result: std::sync::OnceLock<Spine>,
}

impl Drop for Thunk {
    fn drop(&mut self) {
        if let Some(spine) = self.result.take() {
            let mut cells = Vec::new();
            let mut thunks = Vec::new();
            spine.release_into(&mut cells, &mut thunks);
            release(cells, thunks);
        }
    }
}

/// An application kept unbuilt: `head` applied to `args`. Reduction results
/// stay spines until something needs one term, so a constructor's fields are
/// never copied just to be taken apart again by the recursor that demanded it.
#[derive(Clone)]
struct Spine {
    head: Cursor,
    args: VecDeque<Cursor>,
}

impl Spine {
    /// Hand this spine's environments and thunks to an iterative release.
    fn release_into(self, cells: &mut Vec<Arc<EnvCell>>, thunks: &mut Vec<Arc<Thunk>>) {
        for mut cursor in std::iter::once(self.head).chain(self.args) {
            cells.extend(cursor.env.0.take());
            thunks.extend(cursor.thunk.take());
        }
    }
}

/// Release environments and thunks on a heap stack: they nest through each
/// other as deeply as a computation ran, too deep for the recursive default
/// drop.
fn release(mut cells: Vec<Arc<EnvCell>>, mut thunks: Vec<Arc<Thunk>>) {
    loop {
        if let Some(cell) = cells.pop() {
            if let Some(mut cell) = Arc::into_inner(cell) {
                cells.extend(cell.next.0.take());
                cells.extend(cell.value.env.0.take());
                thunks.extend(cell.value.thunk.take());
            }
        } else if let Some(thunk) = thunks.pop() {
            if let Some(mut thunk) = Arc::into_inner(thunk)
                && let Some(spine) = thunk.result.take()
            {
                spine.release_into(&mut cells, &mut thunks);
            }
        } else {
            return;
        }
    }
}

/// A persistent list of the values bound around a cursor's term.
#[derive(Clone, Default)]
struct Env(Option<Arc<EnvCell>>);

struct EnvCell {
    value: Cursor,
    next: Env,
    len: u32,
}

impl Env {
    fn len(&self) -> u32 {
        self.0.as_ref().map_or(0, |cell| cell.len)
    }

    fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    /// This environment with `value` bound as index 0.
    fn push(&self, value: Cursor) -> Env {
        Env(Some(Arc::new(EnvCell {
            value,
            next: self.clone(),
            len: self.len().saturating_add(1),
        })))
    }

    #[inline]
    fn push_owned(self, value: Cursor) -> Env {
        let len = self.len().saturating_add(1);
        Env(Some(Arc::new(EnvCell {
            value,
            next: self,
            len,
        })))
    }

    fn get(&self, index: u32) -> Option<&Cursor> {
        let mut cell = self.0.as_deref()?;
        for _ in 0..index {
            cell = cell.next.0.as_deref()?;
        }
        Some(&cell.value)
    }

    /// An identity for memo keys, valid while this environment is alive.
    fn identity(&self) -> usize {
        self.0.as_ref().map_or(0, |cell| Arc::as_ptr(cell).addr())
    }
}

#[cold]
#[inline(never)]
fn release_env_cell(mut cell: EnvCell) {
    let mut cells = Vec::new();
    let mut thunks = Vec::new();
    loop {
        if let Some(v_env) = cell.value.env.0.take() {
            cells.push(v_env);
        }
        if let Some(v_thunk) = cell.value.thunk.take() {
            thunks.push(v_thunk);
        }
        if let Some(next) = cell.next.0.take()
            && let Some(inner) = Arc::into_inner(next)
        {
            cell = inner;
            continue;
        }
        break;
    }
    if !cells.is_empty() || !thunks.is_empty() {
        release(cells, thunks);
    }
}

impl Drop for Env {
    #[inline]
    fn drop(&mut self) {
        if let Some(cell) = self.0.take()
            && let Some(inner) = Arc::into_inner(cell)
        {
            release_env_cell(inner);
        }
    }
}

enum ReductionFrame {
    Projection(ProjectionFrame),
    Quotient(quotient::QuotientFrame),
    Recursor(Box<RecursorFrame>),
    Nat(Box<NatFrame>),
    /// Record a shared cursor's weak head normal form. It was evaluated with no
    /// pending arguments, so the result is the whole term.
    Update {
        thunk: Arc<Thunk>,
        /// The evaluation registered under the same key, if another one.
        keyed: Option<Arc<Thunk>>,
    },
}

/// KR-313 at a WHNF head, evaluated in this loop: each operand is normalized
/// here in turn, as the pin's `reduce_nat` calls `whnf` on it, and the
/// operation computes once all are naturals. An operand that is not a natural
/// declines the operation, which then unfolds (`skip_nat`).
struct NatFrame {
    operation: crate::nat_reduce::NatReductionOperation,
    head: Cursor,
    /// Every argument the operation was applied to; the first `arity` are its
    /// operands.
    arguments: VecDeque<Cursor>,
    values: Vec<crate::numeric::NatValue>,
    delta_mode: DeltaMode,
    unfolded_bindings: BTreeSet<usize>,
    force_string_delta: bool,
}

/// Per-node facts of one arena, each computed at most once per run and only for
/// the subterms a check reaches: the loose bound-variable range, the loose
/// indices below 64 as a mask, and whether a free variable occurs.
struct ArenaFacts {
    arena: Arc<WireExpr>,
    known: Vec<bool>,
    loose: Vec<u32>,
    mask: Vec<u64>,
    free: Vec<bool>,
}

impl ArenaFacts {
    fn new(arena: Arc<WireExpr>) -> ArenaFacts {
        let len = arena.nodes().len();
        ArenaFacts {
            arena,
            known: vec![false; len],
            loose: vec![0; len],
            mask: vec![0; len],
            free: vec![false; len],
        }
    }

    /// The facts of `root`, computing those of its subterms not yet known; each
    /// node computed is one step.
    fn at(
        &mut self,
        root: ExprId,
        control: &mut Control,
        cancelled: &mut dyn FnMut() -> bool,
    ) -> Result<(u32, u64, bool), Halt> {
        let missing = |index| Halt::Fault(WhnfFault::MissingExpression { input: 0, index });
        let root_index = root.index();
        if *self
            .known
            .get(root_index)
            .ok_or_else(|| missing(root_index))?
        {
            return Ok((
                self.loose[root_index],
                self.mask[root_index],
                self.free[root_index],
            ));
        }
        let mut work = vec![(root_index, false)];
        while let Some((index, built)) = work.pop() {
            if *self.known.get(index).ok_or_else(|| missing(index))? {
                continue;
            }
            let node = self
                .arena
                .nodes()
                .get(index)
                .ok_or_else(|| missing(index))?;
            let children = expression_children(node);
            if !built {
                control.step(index, cancelled)?;
                work.push((index, true));
                for (child, _) in children.into_iter().flatten() {
                    if child.index() >= index {
                        return Err(Halt::Fault(WhnfFault::NonBackwardExpressionReference {
                            input: 0,
                            parent: index,
                            child: child.index(),
                        }));
                    }
                    work.push((child.index(), false));
                }
                continue;
            }
            let (mut loose, mut mask, mut free) = match node {
                ExprNode::Bound { index } => (
                    index.saturating_add(1),
                    1u64.checked_shl(*index).unwrap_or(0),
                    false,
                ),
                ExprNode::Free { .. } => (0, 0, true),
                _ => (0, 0, false),
            };
            for (child, binders) in children.into_iter().flatten() {
                let child = child.index();
                loose = loose.max(self.loose[child].saturating_sub(binders));
                mask |= self.mask[child].checked_shr(binders).unwrap_or(0);
                free |= self.free[child];
            }
            self.loose[index] = loose;
            self.mask[index] = mask;
            self.free[index] = free;
            self.known[index] = true;
        }
        let index = root.index();
        Ok((self.loose[index], self.mask[index], self.free[index]))
    }
}

struct RecursorFrame {
    head: Cursor,
    metadata: RecursorDeclaration,
    level_parameters: Vec<WireName>,
    recursor_type: WireExpr,
    levels: SmallLevels,
    arguments: VecDeque<Cursor>,
    major_index: usize,
    parameter_count: usize,
    prefix: usize,
    delta_mode: DeltaMode,
    unfolded_bindings: BTreeSet<usize>,
    force_string_delta: bool,
    expanded_string_major: bool,
    k_gate_checked: bool,
    progress: ProgressMark,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum KGateConversion {
    Decided(bool),
    Undecided,
    Reentrant,
}

enum RecursorStep {
    Reduced(Spine),
    NormalizeMajor {
        frame: Box<RecursorFrame>,
        major: Cursor,
    },
}

struct ProjCoreState {
    delta_mode: DeltaMode,
    unfolded_bindings: BTreeSet<usize>,
    force_string_delta: bool,
    progress: ProgressMark,
}

struct ProjectionFrame {
    projection: Cursor,
    outer_arguments: VecDeque<Cursor>,
    /// Saved state when `DeltaMode::ProjCore` switches to eager reduction of a
    /// projection's scrutinee (`whnf_core(e, false, false)` in `type_checker.cpp`),
    /// restoring the original projection unchanged if reduction stays stuck.
    proj_core: Option<Box<ProjCoreState>>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum DeltaMode {
    Eager,
    /// Eager reduction for `nat_reduce` operand evaluation: uses `keyed_thunks`
    /// and in-loop `NatFrame` evaluation under the caller's `NatReductionScope`,
    /// but stops immediately on `PowExponentAbovePinCap` instead of unfolding
    /// `Nat.pow` over the exponent.
    EagerNat(NatReductionScope),
    Disabled,
    /// Core reduction with eager projection scrutinees (`whnf_core(e, false, false)`
    /// / `try_unfold_proj_app` in `type_checker.cpp:420, 887, 1139`): never unfolds
    /// top-level constants, but eagerly normalizes projected structures in-place
    /// on zero-copy cursors and restores the original projection if stuck.
    ProjCore,
    Once,
    /// Unfold consecutive top-level `Abbrev` constants and reduce any exposed
    /// top-level `Projection` via eager scrutinee reduction (`ProjCore`) in one
    /// zero-copy `Cursor` pass, stopping before any `Regular` definition,
    /// mid-chain `Nat.*` head, or stuck projection.
    AbbrevAndProj,
    /// Unfold one top-level definition (typically `Regular`), then continue
    /// unfolding any immediately exposed `Abbrev` constants and reducible
    /// top-level `Projection`s in the same zero-copy `Cursor` pass.
    OnceAndProj,
}

const MAX_ABBREV_CHAIN_DELTAS: u64 = 16;

impl DeltaMode {
    const fn is_eager(self) -> bool {
        matches!(self, DeltaMode::Eager | DeltaMode::EagerNat(_))
    }

    const fn is_eager_nat(self) -> bool {
        matches!(self, DeltaMode::EagerNat(_))
    }

    const fn eager_child(self) -> DeltaMode {
        match self {
            DeltaMode::EagerNat(scope) => DeltaMode::EagerNat(scope),
            DeltaMode::Eager
            | DeltaMode::Disabled
            | DeltaMode::ProjCore
            | DeltaMode::Once
            | DeltaMode::AbbrevAndProj
            | DeltaMode::OnceAndProj => DeltaMode::Eager,
        }
    }
}

enum HeadAction {
    Metadata(ExprId),
    Let { value: ExprId, body: ExprId },
    Free(Option<usize>),
    Constant,
    Apply,
    Projection { expression: ExprId },
    Stuck,
}

struct Reducer<'a, 'c> {
    context: PreparedContext<'a>,
    control: Control,
    cancelled: &'c mut dyn FnMut() -> bool,
    unfolded_bindings: BTreeSet<usize>,
    /// Fully checked dependency subgraphs in this immutable context.
    acyclic_bindings: BTreeSet<usize>,
    delta_mode: DeltaMode,
    /// Which open operands a Nat operation at the head may normalize.
    head_nat: NatReductionScope,
    /// Optional explicit numeric budget when running under `DeltaMode::EagerNat`.
    numeric_budget: Option<NatBudget>,
    nat_progress: WhnfNatProgress,
    nat_pow_cap: Option<u64>,
    delta_reductions: u64,
    /// Top-level constant unfolds performed directly under `AbbrevAndProj` or
    /// `OnceAndProj` (`frames.is_empty()`), kept separate from `delta_reductions`
    /// so eager unfolds inside a projection scrutinee do not exhaust
    /// `MAX_ABBREV_CHAIN_DELTAS`.
    top_delta_unfolds: u64,
    /// Reductions spent normalizing the major of a recursor that then stayed
    /// stuck. Its application is returned with the major it had, so this work
    /// changed nothing in the result and is not reported as progress. The
    /// budget still counts it.
    discarded_reductions: u64,
    discarded_delta_reductions: u64,
    has_auxiliary_work: bool,
    string_progress: StringExpansionProgress,
    force_string_delta: bool,
    /// A Nat operation at the head just declined: unfold it this once instead
    /// of offering it again.
    skip_nat: bool,
    /// `ArenaFacts` by arena address; each entry holds its arena.
    facts: FastHashMap<usize, ArenaFacts>,
    /// Each String literal's shared expansion (`expand_string`).
    string_expansions: FastHashMap<String, Cursor>,
    /// Instantiated definition bodies and recursor rules by subject address and
    /// universe values (`Reducer::instantiated`).
    bodies: FastHashMap<(usize, String), Arc<WireExpr>>,
    /// Shared evaluations by pointer structure (`Reducer::keyed`). Each entry
    /// holds the cursor its key was taken from, which keeps every address in the
    /// key alive, so an address can never be reused for another term while it
    /// is a key.
    keyed_thunks: FastHashMap<WhnfKey, (Cursor, Arc<Thunk>)>,
    /// This run's materialized input, which a result that changed nothing
    /// reuses (`Reducer::unchanged_input`).
    entry: Option<Arc<WireExpr>>,
    /// Whether the result is this module's own copy of a term (`WhnfInput::Copied`).
    copied_result: bool,
    /// Direct-mapped constant lookup cache for this reducer's immutable environment.
    constant_lookup: crate::environment::ConstantLookupCache,
}

/// The reported-progress counters when a recursor frame starts normalizing
/// its major.
#[derive(Clone, Copy)]
struct ProgressMark {
    reductions: u64,
    delta_reductions: u64,
    discarded_reductions: u64,
    discarded_delta_reductions: u64,
}

impl<'a, 'c> Reducer<'a, 'c> {
    fn node<'t>(&self, cursor: &'t Cursor) -> Result<&'t ExprNode, Halt> {
        cursor
            .arena
            .node(cursor.root)
            .ok_or(Halt::Fault(WhnfFault::MissingExpression {
                input: 0,
                index: cursor.root.index(),
            }))
    }

    fn validate_child(parent: ExprId, child: ExprId) -> Result<(), Halt> {
        if child.index() >= parent.index() {
            return Err(Halt::Fault(WhnfFault::NonBackwardExpressionReference {
                input: 0,
                parent: parent.index(),
                child: child.index(),
            }));
        }
        Ok(())
    }

    fn remaining_string_budget(&self) -> StringExpansionBudget {
        let mut budget = self.control.budget.string;
        budget.max_steps = budget.max_steps.saturating_sub(self.string_progress.steps);
        budget.max_code_points = budget
            .max_code_points
            .saturating_sub(self.string_progress.code_points);
        budget.max_arena_nodes = budget
            .max_arena_nodes
            .saturating_sub(self.string_progress.arena_nodes);
        budget.max_owned_units = budget
            .max_owned_units
            .saturating_sub(self.string_progress.owned_units);
        budget
    }

    fn absorb_string(&mut self, progress: StringExpansionProgress) {
        self.string_progress.steps = self.string_progress.steps.saturating_add(progress.steps);
        self.string_progress.code_points = self
            .string_progress
            .code_points
            .saturating_add(progress.code_points);
        self.string_progress.generated_arenas = self
            .string_progress
            .generated_arenas
            .saturating_add(progress.generated_arenas);
        self.string_progress.arena_nodes = self
            .string_progress
            .arena_nodes
            .saturating_add(progress.arena_nodes);
        self.string_progress.owned_units = self
            .string_progress
            .owned_units
            .saturating_add(progress.owned_units);
    }

    /// The constructor form of a String literal. One shared expansion per
    /// literal and run: every projection of the literal then reads the same
    /// evaluated fields, where the pin's whnf cache finds the structurally equal
    /// expansion.
    fn expand_string(&mut self, value: &str, at: usize) -> Result<Cursor, Halt> {
        if let Some(expanded) = self.string_expansions.get(value) {
            return Ok(expanded.clone());
        }
        let budget = self.remaining_string_budget();
        match expand_string_literal_with(value, budget, &mut self.cancelled) {
            StringExpansionOutcome::Expanded(result) => {
                self.absorb_string(result.progress);
                let root = result.term.root();
                let expanded = Cursor::closed(Arc::new(result.term), root).shared();
                self.string_expansions
                    .insert(value.to_owned(), expanded.clone());
                Ok(expanded)
            }
            StringExpansionOutcome::Inconclusive(stop) => {
                self.absorb_string(stop.progress());
                Err(Halt::Stop(Box::new(WhnfStop::StringExpansion {
                    at,
                    stop,
                    completed_steps: self.control.steps,
                    completed_reductions: self.control.reductions,
                })))
            }
            StringExpansionOutcome::InternalFault { fault, progress } => {
                self.absorb_string(progress);
                Err(Halt::Fault(WhnfFault::StringExpansion { at, fault }))
            }
        }
    }

    fn projection_requests_string(&self, frame: &ProjectionFrame) -> Result<bool, Halt> {
        let ExprNode::Projection { structure_name, .. } = self.node(&frame.projection)? else {
            return Err(Halt::Fault(WhnfFault::MissingExpression {
                input: 0,
                index: frame.projection.root.index(),
            }));
        };
        Ok(matches!(
            structure_name.parts(),
            [NamePart::Text(name)] if name == "String"
        ))
    }

    fn materialize_wire(
        &mut self,
        term: &WireExpr,
        root: ExprId,
        phase: WhnfPhase,
    ) -> Result<WireExpr, Halt> {
        self.control.step(root.index(), self.cancelled)?;
        let result = copy_subterm_with(
            term,
            root,
            self.control.budget.materialization,
            self.cancelled,
        );
        self.control.term_halt(phase, result)
    }

    fn materialize_term(
        &mut self,
        term: &WireExpr,
        root: ExprId,
        phase: WhnfPhase,
    ) -> Result<Cursor, Halt> {
        let term = self.materialize_wire(term, root, phase)?;
        let root = term.root();
        Ok(Cursor::closed(Arc::new(term), root))
    }

    /// The head and arguments of an application spine. A function position
    /// bound by the environment continues the spine in its value, which may
    /// live in another arena.
    fn peel_application_into(
        &mut self,
        mut head: Cursor,
        arguments: &mut VecDeque<Cursor>,
    ) -> Result<Cursor, Halt> {
        loop {
            self.control.step(head.root.index(), self.cancelled)?;
            let node =
                head.arena
                    .node(head.root)
                    .ok_or(Halt::Fault(WhnfFault::MissingExpression {
                        input: 0,
                        index: head.root.index(),
                    }))?;
            let ExprNode::Apply { function, argument } = node else {
                break;
            };
            let (function, argument) = (*function, *argument);
            Self::validate_child(head.root, function)?;
            Self::validate_child(head.root, argument)?;
            let arg_cursor = if self.delta_mode.is_eager() {
                head.child(argument).shared()
            } else {
                head.child(argument)
            };
            arguments.push_front(arg_cursor);
            head = head.into_child(function);
        }
        Ok(head)
    }

    fn peel_application(&mut self, cursor: &Cursor) -> Result<(Cursor, VecDeque<Cursor>), Halt> {
        let mut arguments = VecDeque::new();
        let head = self.peel_application_into(cursor.clone(), &mut arguments)?;
        Ok((head, arguments))
    }

    fn compose_application(
        &mut self,
        function: &Cursor,
        arguments: &VecDeque<Cursor>,
    ) -> Result<Cursor, Halt> {
        self.control.step(function.root.index(), self.cancelled)?;
        // Cross-source sharing can only ever match nodes from two distinct
        // source arenas; skip the sharing table when every input lives in one
        // closed arena. For the overwhelmingly common 2-source closed case
        // (unfolded constant body + closed args all from one input arena),
        // the second source never needs to record into the sharing table.
        let (enable_sharing, skip_record_after_first) = if !function.env.is_empty() {
            (true, false)
        } else {
            let mut other_arena: Option<&Arc<WireExpr>> = None;
            let mut multi_or_open = false;
            for arg in arguments {
                if !arg.env.is_empty() {
                    multi_or_open = true;
                    break;
                }
                if Arc::ptr_eq(&arg.arena, &function.arena) {
                    continue;
                }
                match other_arena {
                    None => other_arena = Some(&arg.arena),
                    Some(prev) if Arc::ptr_eq(prev, &arg.arena) => {}
                    Some(_) => {
                        multi_or_open = true;
                        break;
                    }
                }
            }
            if multi_or_open {
                (true, false)
            } else {
                // Every cursor is closed and belongs to at most two arenas
                // (function + one shared argument arena), so per-source `SlotMap`
                // preserves all internal DAG sharing in O(N) without hashing.
                (false, false)
            }
        };
        let mut composer = Composer::new(
            self.control.budget.materialization,
            WhnfPhase::RebuildApplication,
            self.control.steps,
            self.control.reductions,
            self.cancelled,
        )
        .with_sharing(enable_sharing);
        let mut root = composer.copy_cursor(function, 0)?;
        if skip_record_after_first {
            composer.record_sharing = false;
        }
        for (index, argument) in arguments.iter().enumerate() {
            let argument = composer.copy_cursor(argument, index.saturating_add(1))?;
            root = composer.push_expression(
                ExprNode::Apply {
                    function: root,
                    argument,
                },
                1,
                index,
            )?;
        }
        Ok(composer.finish_cursor(root))
    }

    fn compose_projection(
        &mut self,
        projection: &Cursor,
        expression: &Cursor,
    ) -> Result<Cursor, Halt> {
        self.control.step(projection.root.index(), self.cancelled)?;
        let projection_node = self.node(projection)?;
        let ExprNode::Projection {
            structure_name,
            index,
            ..
        } = projection_node
        else {
            return Err(Halt::Fault(WhnfFault::MissingExpression {
                input: 0,
                index: projection.root.index(),
            }));
        };
        let units = expression_owned_units(projection_node);
        let mut composer = Composer::new(
            self.control.budget.materialization,
            WhnfPhase::RebuildProjection,
            self.control.steps,
            self.control.reductions,
            self.cancelled,
        )
        .with_sharing(!expression.env.is_empty());
        let expression = composer.copy_cursor(expression, 0)?;
        composer
            .control
            .output(units, projection.root.index())
            .map_err(|halt| composer.map_halt(halt))?;
        let root = composer.push_expression(
            ExprNode::Projection {
                structure_name: structure_name.clone(),
                index: *index,
                expression,
            },
            0,
            projection.root.index(),
        )?;
        Ok(composer.finish_cursor(root))
    }

    fn projection_field(
        &mut self,
        frame: &ProjectionFrame,
        scrutinee: &Spine,
    ) -> Result<Option<Cursor>, Halt> {
        let ExprNode::Constant {
            name: scrutinee_ctor_name,
            ..
        } = self.node(&scrutinee.head)?
        else {
            return Ok(None);
        };
        let (rule, rule_index, field_index) = {
            let node = self.node(&frame.projection)?;
            let ExprNode::Projection {
                structure_name,
                index,
                ..
            } = node
            else {
                return Err(Halt::Fault(WhnfFault::MissingExpression {
                    input: 0,
                    index: frame.projection.root.index(),
                }));
            };
            // The caller's registry stays the untrusted-input surface; on a
            // miss, KR-112's condition is derivable from the environment for
            // a single-constructor inductive (`derive_projection_rule`).
            let (rule, rule_index) =
                match self.context.find_projection_rule(structure_name) {
                    Some(rule_index) => {
                        let rule = self.context.source.projection_rules.get(rule_index).ok_or(
                            Halt::Fault(WhnfFault::MissingExpression {
                                input: 0,
                                index: rule_index,
                            }),
                        )?;
                        (rule.clone(), rule_index)
                    }
                    None => {
                        let Some(rule) =
                            derive_projection_rule(self.context.source.constants(), structure_name)
                        else {
                            return Ok(None);
                        };
                        // No registry row exists for a derived rule; the overflow
                        // refusal's row field reports usize::MAX there.
                        (rule, usize::MAX)
                    }
                };
            (rule, rule_index, *index)
        };

        let arguments = &scrutinee.args;
        if scrutinee_ctor_name != &rule.constructor_name {
            return Ok(None);
        }

        let field = usize::try_from(field_index).map_err(|_| {
            Halt::Refusal(WhnfRefusal::ProjectionIndexOverflow {
                rule: rule_index,
                parameter_count: rule.parameter_count,
                field_index,
            })
        })?;
        let target = rule.parameter_count.checked_add(field).ok_or({
            Halt::Refusal(WhnfRefusal::ProjectionIndexOverflow {
                rule: rule_index,
                parameter_count: rule.parameter_count,
                field_index,
            })
        })?;
        Ok(arguments.get(target).cloned())
    }

    /// Whether a stuck projection scrutinee `spine` has a K-like recursor
    /// (such as `Eq.rec`) at its head or beneath a chain of projections
    /// and recursor majors. When `DeltaMode::ProjCore` exposes such a stuck
    /// K-recursor inside a projection (e.g. `(eqToHom h).hom.right` in
    /// `OpensLeCover`), preserving the unfolded scrutinee lets the typed
    /// conversion lane discharge the KR-317 gate with proof irrelevance.
    fn stuck_reaches_k_recursor(&mut self, spine: &Spine) -> Result<bool, Halt> {
        let mut head = spine.head.clone();
        let mut args = spine.args.clone();
        loop {
            self.control.step(head.root.index(), self.cancelled)?;
            match self.node(&head)? {
                ExprNode::Projection { expression, .. } => {
                    let inner = head.child(*expression);
                    let (next_head, next_args) = self.peel_application(&inner)?;
                    head = next_head;
                    args = next_args;
                }
                ExprNode::Constant { name, .. } => {
                    let Some(recursor) = self
                        .constant_lookup
                        .find(self.context.source.constants(), name)
                        .and_then(|d| d.recursor_metadata())
                    else {
                        return Ok(false);
                    };
                    if recursor.k() {
                        return Ok(true);
                    }
                    let major = usize::try_from(recursor.num_parameters())
                        .unwrap_or(usize::MAX)
                        .saturating_add(
                            usize::try_from(recursor.num_motives()).unwrap_or(usize::MAX),
                        )
                        .saturating_add(
                            usize::try_from(recursor.num_minors()).unwrap_or(usize::MAX),
                        )
                        .saturating_add(
                            usize::try_from(recursor.num_indices()).unwrap_or(usize::MAX),
                        );
                    let Some(next) = args.get(major).cloned() else {
                        return Ok(false);
                    };
                    let (next_head, next_args) = self.peel_application(&next)?;
                    head = next_head;
                    args = next_args;
                }
                _ => return Ok(false),
            }
        }
    }

    fn constant_is_abbrev(&mut self, current: &Cursor) -> Result<bool, Halt> {
        let name = match self.node(current)? {
            ExprNode::Constant { name, .. } => name,
            _ => return Ok(false),
        };
        if self.delta_reductions > 0
            && matches!(name.parts().first(), Some(NamePart::Text(root)) if root == "Nat")
        {
            return Ok(false);
        }
        let Some(constant) = self
            .constant_lookup
            .find(self.context.source.constants(), name)
        else {
            return Ok(false);
        };
        Ok(self
            .context
            .source
            .delta_body(constant)
            .is_some_and(|def| matches!(def.hint(), crate::environment::ReducibilityHint::Abbrev)))
    }

    fn unfold_definition(&mut self, current: &Cursor) -> Result<Option<Cursor>, Halt> {
        let (name, levels) = match self.node(current)? {
            ExprNode::Constant { name, levels } => (name, levels),
            _ => {
                return Err(Halt::Fault(WhnfFault::MissingExpression {
                    input: 0,
                    index: current.root.index(),
                }));
            }
        };
        let Some(constant) = self
            .constant_lookup
            .find_cloned(self.context.source.constants(), name)
        else {
            return Ok(None);
        };
        let Some(value) = self.context.source.unfold_value(&constant) else {
            if constant.has_elided_theorem_body() {
                return Err(Halt::Stop(Box::new(WhnfStop::MissingTheoremBody {
                    name: name.clone(),
                    completed_steps: self.control.steps,
                    completed_reductions: self.control.reductions,
                })));
            }
            return Ok(None);
        };
        if constant.level_parameters().len() != levels.len() {
            return Err(Halt::Refusal(WhnfRefusal::DefinitionInstantiation {
                at: current.root.index(),
                refusal: InstantiationRefusal::ArityMismatch {
                    parameters: constant.level_parameters().len(),
                    values: levels.len(),
                },
            }));
        }

        self.control
            .reduction(current.root.index(), self.cancelled)?;
        let body = self.instantiated(
            value,
            constant.level_parameters(),
            &current.arena,
            levels,
            current.root.index(),
            true,
        )?;
        let root = body.root();
        Ok(Some(Cursor::closed(body, root)))
    }

    /// `subject`, an environment-owned term, with its universe `parameters`
    /// instantiated to the level roots `levels` of `source`. One arena per
    /// subject and universe values in a run: a definition unfolded again
    /// yields the same arena, so the shared-evaluation keys (`Reducer::keyed`)
    /// recognize its subterms. Only a `cacheable` subject is shared: one the
    /// environment owns, which outlives the run, so its address stays its own.
    fn instantiated(
        &mut self,
        subject: &WireExpr,
        parameters: &[WireName],
        source: &WireExpr,
        levels: &[LevelId],
        at: usize,
        cacheable: bool,
    ) -> Result<Arc<WireExpr>, Halt> {
        let key = level_key(source.levels(), levels)
            .filter(|_| cacheable)
            .map(|spelled| (std::ptr::from_ref(subject).addr(), spelled));
        if let Some(key) = &key {
            if let Some(term) = self.bodies.get(key) {
                return Ok(Arc::clone(term));
            }
            let (memo, _) = self.context.source.whnf_memo();
            if let Some(term) =
                memo.recall_instantiated(key.0, &key.1, self.control.budget.materialization)
            {
                if self.bodies.len() < 1 << 16 {
                    self.bodies.insert(key.clone(), Arc::clone(&term));
                }
                return Ok(term);
            }
        }
        if cacheable
            && parameters.is_empty()
            && levels.is_empty()
            && subject.is_compact()
            && copy_cannot_stop(subject, self.control.budget.materialization)
        {
            if (self.cancelled)() {
                return Err(Halt::Stop(Box::new(WhnfStop::DefinitionInstantiation {
                    at,
                    stop: TermStop::Cancelled {
                        at: subject.root().index(),
                        polls: 1,
                        completed_steps: 0,
                    },
                    completed_steps: self.control.steps,
                    completed_reductions: self.control.reductions,
                })));
            }
            let term = Arc::new(subject.clone());
            if let Some(key) = key {
                let (memo, _) = self.context.source.whnf_memo();
                memo.remember_instantiated(
                    key.0,
                    key.1.clone(),
                    self.control.budget.materialization,
                    Arc::clone(&term),
                );
                if self.bodies.len() < 1 << 16 {
                    self.bodies.insert(key, Arc::clone(&term));
                }
            }
            return Ok(term);
        }
        match instantiate_term_parameters_from_level_roots_with(
            subject,
            parameters,
            source.levels(),
            levels,
            self.control.budget.materialization,
            &mut *self.cancelled,
        ) {
            InstantiationOutcome::Complete(term) => {
                let term = Arc::new(term);
                if let Some((addr, spelled)) = key {
                    let (memo, _) = self.context.source.whnf_memo();
                    memo.remember_instantiated(
                        addr,
                        spelled.clone(),
                        self.control.budget.materialization,
                        Arc::clone(&term),
                    );
                    if self.bodies.len() >= 1 << 16 {
                        self.bodies.clear();
                    }
                    self.bodies.insert((addr, spelled), Arc::clone(&term));
                }
                Ok(term)
            }
            InstantiationOutcome::Refused(refusal) => {
                Err(Halt::Refusal(WhnfRefusal::DefinitionInstantiation {
                    at,
                    refusal,
                }))
            }
            InstantiationOutcome::Inconclusive(stop) => {
                Err(Halt::Stop(Box::new(WhnfStop::DefinitionInstantiation {
                    at,
                    stop,
                    completed_steps: self.control.steps,
                    completed_reductions: self.control.reductions,
                })))
            }
            InstantiationOutcome::InternalFault(fault) => {
                Err(Halt::Fault(WhnfFault::DefinitionInstantiation {
                    at,
                    fault,
                }))
            }
        }
    }

    /// The shared evaluation for `cursor`'s key (`WhnfKey`), about to evaluate
    /// with `thunk`: a whnf cache by pointer structure, as the pin's whnf cache
    /// finds a term that `instantiate` shared by pointer. A new key registers
    /// `thunk`. `None` when an environment value the term refers to cannot be
    /// identified. Keys are taken only for terms being evaluated, so a spine's
    /// arguments that never are cost nothing here.
    fn keyed_thunk(
        &mut self,
        cursor: &Cursor,
        thunk: &Arc<Thunk>,
    ) -> Result<Option<Arc<Thunk>>, Halt> {
        let (loose, mask, _) = self.fact(&cursor.arena, cursor.root)?;
        let mut values = Vec::new();
        for slot in 0..loose {
            if slot < 64 && mask & (1 << slot) == 0 {
                continue;
            }
            let Some(value) = cursor.env.get(slot) else {
                return Ok(None);
            };
            values.push(match &value.thunk {
                Some(thunk) => ValueIdentity::Thunk(Arc::as_ptr(thunk).addr()),
                None if value.env.is_empty() => {
                    ValueIdentity::Closed(Arc::as_ptr(&value.arena).addr(), value.root.index())
                }
                None => return Ok(None),
            });
        }
        let key = WhnfKey {
            arena: Arc::as_ptr(&cursor.arena).addr(),
            node: cursor.root.index(),
            values,
        };
        if let Some((_, existing)) = self.keyed_thunks.get(&key) {
            return Ok(Some(Arc::clone(existing)));
        }
        if self.keyed_thunks.len() >= 1 << 20 {
            self.keyed_thunks.clear();
        }
        self.keyed_thunks
            .insert(key, (cursor.clone(), Arc::clone(thunk)));
        Ok(Some(Arc::clone(thunk)))
    }

    /// Whether the major premise already reduces to a constructor
    /// application — the shape the pin converts before the K corner
    /// (`inductive.h:91-95`), which the ordinary fire path owns. Literal
    /// majors are NOT constructor applications here: Nat/String
    /// literal-to-constructor conversion is outside this layer for now.
    fn major_is_constructor_application(&mut self, major: &Cursor) -> Result<bool, Halt> {
        let (head, _) = self.peel_application(major)?;
        match self.node(&head)? {
            ExprNode::Constant { name, .. } => {
                let name = name.clone();
                Ok(self
                    .context
                    .source
                    .constants()
                    .find(&name)
                    .is_some_and(|entry| entry.constructor_metadata().is_some()))
            }
            _ => Ok(false),
        }
    }

    /// Normalize one side of the KR-317 gate's structural comparison, including
    /// its definitions even when outer conversion delays delta reduction.
    /// Absorb the sub-run's work into the remaining budget. `None` when it runs
    /// out of `K_GATE_NORMALIZATION_WORK`: the caller takes that as a gate miss,
    /// and a cancellation still stops this reduction.
    fn whnf_recursor_major(&mut self, cursor: &Cursor) -> Result<Option<Cursor>, Halt> {
        if !cursor.env.is_empty() {
            let term = self.close(cursor, WhnfPhase::Iota)?;
            let root = term.root();
            return self.whnf_recursor_major(&Cursor::closed(Arc::new(term), root));
        }
        let context = self.context.source;
        let budget = WhnfBudget::new(
            self.control
                .budget
                .max_steps
                .saturating_sub(self.control.steps)
                .min(K_GATE_NORMALIZATION_WORK),
            self.control
                .budget
                .max_reductions
                .saturating_sub(self.control.reductions)
                .min(K_GATE_NORMALIZATION_WORK),
            self.control.budget.materialization,
        )
        .with_string(self.remaining_string_budget());
        // Its caller compares the result, as the pin's `to_cnstr_when_K`
        // compares types with `is_def_eq`: see `whnf_comparand_delta_step_with`.
        match whnf_at_mode_with(
            &cursor.arena,
            cursor.root,
            context,
            budget,
            DeltaMode::Eager,
            NatReductionScope::ClosedPair,
            &mut *self.cancelled,
        ) {
            WhnfOutcome::Complete(result) => {
                self.control.steps = self.control.steps.saturating_add(result.steps);
                self.control.reductions = self.control.reductions.saturating_add(result.reductions);
                self.delta_reductions = self
                    .delta_reductions
                    .saturating_add(result.delta_reductions);
                self.has_auxiliary_work |= result.has_auxiliary_work;
                self.absorb_string(result.string_progress);
                self.reduce_demanded_nat(result.term).map(Some)
            }
            WhnfOutcome::Refused(refusal) => Err(Halt::Refusal(refusal)),
            WhnfOutcome::Inconclusive(stop @ WhnfStop::Cancelled { .. }) => {
                Err(Halt::Stop(Box::new(stop)))
            }
            WhnfOutcome::Inconclusive(stop) if stop.missing_theorem_body().is_some() => {
                Err(Halt::Stop(Box::new(stop)))
            }
            WhnfOutcome::Inconclusive(stop) => {
                // The work is spent all the same; charging it here stops this
                // reduction when its own budget, not the gate's, ran out.
                let (steps, reductions) = stop.completed_work();
                self.control.steps = self.control.steps.saturating_add(steps);
                self.control.reductions = self.control.reductions.saturating_add(reductions);
                self.control.step(cursor.root.index(), self.cancelled)?;
                self.has_auxiliary_work = true;
                Ok(None)
            }
            WhnfOutcome::InternalFault(fault) => Err(Halt::Fault(fault)),
        }
    }

    /// KR-313 must also execute when a recursor demands a major such as
    /// Nat.beq (Nat.add 2 3) 5. Reuse the checker-owned arithmetic evaluator,
    /// never the primary kernel or an unchecked host Boolean decision. Ordinary
    /// core WHNF stays unchanged: this is the explicitly demanded-major lane.
    fn reduce_demanded_nat(&mut self, term: WireExpr) -> Result<Cursor, Halt> {
        let at = term.root().index();
        if !is_potential_nat_reduction(&term, term.root()) {
            let root = term.root();
            return Ok(Cursor::closed(Arc::new(term), root));
        }
        let steps = self
            .control
            .budget
            .max_steps
            .saturating_sub(self.control.steps);
        let reductions = self
            .control
            .budget
            .max_reductions
            .saturating_sub(self.control.reductions);
        let materialization = self.control.budget.materialization;
        let budget = NatReductionBudget::new(
            steps,
            steps,
            reductions,
            materialization.max_arena_nodes,
            materialization.max_output_units,
            materialization.max_output_units,
            WhnfBudget::new(steps, reductions, materialization)
                .with_string(self.remaining_string_budget()),
            NatBudget::new(steps, materialization.max_output_units),
        );
        let result = reduce_nat_at_with(
            NatReductionQuery::new(&term, term.root(), &term, term.root(), self.context.source),
            budget,
            NatReductionScope::DemandedMajor,
            &mut *self.cancelled,
        );
        match result {
            NatReductionOutcome::Reduced(result) => {
                self.absorb_demanded_nat(result.progress, at)?;
                let root = result.term.root();
                Ok(Cursor::closed(Arc::new(result.term), root))
            }
            NatReductionOutcome::NotReduced { progress, .. } => {
                // Work in a failed arithmetic demand is not a changed outer term.
                self.has_auxiliary_work = true;
                self.absorb_demanded_nat(progress, at)?;
                let root = term.root();
                Ok(Cursor::closed(Arc::new(term), root))
            }
            NatReductionOutcome::Refused {
                refusal: crate::nat_reduce::NatReductionRefusal::Whnf { refusal, .. },
                progress,
            } => {
                self.absorb_demanded_nat(progress, at)?;
                Err(Halt::Refusal(refusal))
            }
            NatReductionOutcome::Inconclusive(stop) => {
                // Preserve the complete nested reason, including cancellation.
                let progress = stop.progress();
                self.control.steps = self
                    .control
                    .steps
                    .saturating_add(progress.steps)
                    .saturating_add(progress.whnf_steps)
                    .saturating_add(progress.numeric_steps);
                self.control.reductions = self
                    .control
                    .reductions
                    .saturating_add(progress.whnf_reductions)
                    .saturating_add(progress.numeric_reductions);
                Err(Halt::Stop(Box::new(WhnfStop::NatReduction {
                    at,
                    stop: Box::new(stop),
                    completed_steps: self.control.steps,
                    completed_reductions: self.control.reductions,
                })))
            }
            NatReductionOutcome::InternalFault(fault) => {
                Err(Halt::Fault(WhnfFault::NatReduction {
                    at,
                    fault: Box::new(fault),
                }))
            }
        }
    }

    /// A demanded major that is an arithmetic form is computed by the demanded-major
    /// lane (`reduce_demanded_nat`); any other spine is returned as it is.
    fn reduce_demanded_nat_spine(&mut self, spine: Spine) -> Result<Spine, Halt> {
        let potential = match self.node(&spine.head)? {
            ExprNode::Constant { name, levels } => {
                levels.is_empty()
                    && crate::nat_reduce::operation_for_name(name)
                        .is_some_and(|operation| spine.args.len() == usize::from(operation.arity()))
            }
            _ => false,
        };
        if !potential {
            return Ok(spine);
        }
        let term = if !spine.args.is_empty() {
            let cursor = self.compose_application(&spine.head, &spine.args)?;
            self.control.step(cursor.root.index(), self.cancelled)?;
            WireExpr::clone(&cursor.arena)
        } else if spine.head.env.is_empty() {
            self.materialize_wire(&spine.head.arena, spine.head.root, WhnfPhase::Iota)?
        } else {
            self.close(&spine.head, WhnfPhase::Iota)?
        };
        let reduced = self.reduce_demanded_nat(term)?;
        let (head, args) = self.peel_application(&reduced)?;
        Ok(Spine { head, args })
    }

    /// The materialized input, when a stuck spine is that input exactly.
    /// Building such a spine and copying it out reproduces the input node for
    /// node, sharing included, so a weak head normal form that changed nothing
    /// is the input itself, not two fresh copies of it (bead
    /// `fln-checker-associator-time-y8wc`).
    fn unchanged_input(&self, stuck: &Spine) -> Result<Option<Arc<WireExpr>>, Halt> {
        let Some(input) = &self.entry else {
            return Ok(None);
        };
        Ok(Self::spine_is(stuck, input, input.root())?.then(|| Arc::clone(input)))
    }

    /// Whether `spine` is node `id` of `arena` exactly: that node's own head
    /// applied to its own arguments, each a position of `arena` under no
    /// environment. Building it would reproduce that node.
    fn spine_is(spine: &Spine, arena: &Arc<WireExpr>, id: ExprId) -> Result<bool, Halt> {
        let plain = |cursor: &Cursor| Arc::ptr_eq(&cursor.arena, arena) && cursor.env.is_empty();
        if !plain(&spine.head) || !spine.args.iter().all(plain) {
            return Ok(false);
        }
        // Peel the node's application spine, last argument first.
        let mut id = id;
        let mut args = spine.args.iter().rev();
        for _ in 0..spine.args.len() {
            let Some(ExprNode::Apply { function, argument }) = arena.node(id) else {
                return Ok(false);
            };
            if args.next().map(|cursor| cursor.root) != Some(*argument) {
                return Ok(false);
            }
            Self::validate_child(id, *function)?;
            id = *function;
        }
        Ok(id == spine.head.root)
    }

    /// One term for a spine: its head, or the head applied to its arguments.
    fn build_spine(&mut self, spine: Spine) -> Result<Cursor, Halt> {
        if spine.args.is_empty() {
            return Ok(spine.head);
        }
        self.compose_application(&spine.head, &spine.args)
    }

    /// A cursor's term with its environment substituted, as one arena.
    fn close(&mut self, cursor: &Cursor, phase: WhnfPhase) -> Result<WireExpr, Halt> {
        self.control.step(cursor.root.index(), self.cancelled)?;
        let budget = self.control.budget.materialization;
        let nodes = u64::try_from(cursor.arena.nodes().len()).unwrap_or(u64::MAX);
        if cursor.env.is_empty()
            && cursor.root == cursor.arena.root()
            && cursor.arena.is_compact()
            && nodes <= budget.max_steps
            && nodes <= budget.max_arena_nodes
            && cursor.arena.owned_units() <= budget.max_output_units
        {
            return Ok((*cursor.arena).clone());
        }
        let mut composer = Composer::new(
            budget,
            phase,
            self.control.steps,
            self.control.reductions,
            self.cancelled,
        )
        .with_sharing(!cursor.env.is_empty());
        let root = composer.copy_cursor(cursor, 0)?;
        Ok(composer.finish(root))
    }

    fn absorb_demanded_nat(
        &mut self,
        progress: NatReductionProgress,
        at: usize,
    ) -> Result<(), Halt> {
        self.control.steps = self
            .control
            .steps
            .saturating_add(progress.steps)
            .saturating_add(progress.whnf_steps)
            .saturating_add(progress.numeric_steps);
        self.control.reductions = self
            .control
            .reductions
            .saturating_add(progress.whnf_reductions)
            .saturating_add(progress.numeric_reductions);
        self.delta_reductions = self.delta_reductions.saturating_add(progress.delta_unfolds);
        self.control.poll(at, self.cancelled)?;
        for (limit, observed, allowed) in [
            (
                WhnfLimit::Steps,
                self.control.steps,
                self.control.budget.max_steps,
            ),
            (
                WhnfLimit::Reductions,
                self.control.reductions,
                self.control.budget.max_reductions,
            ),
        ] {
            if observed > allowed {
                return Err(Halt::Stop(Box::new(WhnfStop::Resource {
                    limit,
                    allowed,
                    observed,
                    at,
                    completed_steps: self.control.steps,
                    completed_reductions: self.control.reductions,
                })));
            }
        }
        Ok(())
    }

    /// Structural equality of two cursor roots across arenas, budgeted by the
    /// control: the checker-local equivalent of the gate the pin runs with
    /// `is_def_eq` in `to_cnstr_when_K`. Arenas are acyclic with
    /// backward-only references, so the walk terminates.
    fn structural_cursors_equal(&mut self, left: &Cursor, right: &Cursor) -> Result<bool, Halt> {
        // The walk reads bound indices as written, so it compares closed terms.
        if !left.env.is_empty() || !right.env.is_empty() {
            let mut closed = [left, right].map(|cursor| (cursor.env.is_empty(), cursor.clone()));
            for (is_closed, cursor) in &mut closed {
                if !*is_closed {
                    let term = self.close(cursor, WhnfPhase::Iota)?;
                    let root = term.root();
                    *cursor = Cursor::closed(Arc::new(term), root);
                }
            }
            let [(_, left), (_, right)] = closed;
            return self.structural_cursors_equal(&left, &right);
        }
        let mut pending = vec![(left.root, right.root)];
        let mut seen = BTreeSet::new();
        while let Some((left_id, right_id)) = pending.pop() {
            if !seen.insert((left_id, right_id)) {
                continue;
            }
            self.control
                .step(left_id.index().max(right_id.index()), self.cancelled)?;
            let left_node =
                left.arena
                    .node(left_id)
                    .ok_or(Halt::Fault(WhnfFault::MissingExpression {
                        input: 0,
                        index: left_id.index(),
                    }))?;
            let right_node =
                right
                    .arena
                    .node(right_id)
                    .ok_or(Halt::Fault(WhnfFault::MissingExpression {
                        input: 0,
                        index: right_id.index(),
                    }))?;
            let mut push = |left_child: ExprId, right_child: ExprId| -> Result<(), Halt> {
                Self::validate_child(left_id, left_child)?;
                Self::validate_child(right_id, right_child)?;
                pending.push((left_child, right_child));
                Ok(())
            };
            match (left_node, right_node) {
                (ExprNode::NatLiteral { limbs_le: a }, ExprNode::NatLiteral { limbs_le: b }) => {
                    if a.last() == Some(&0) || b.last() == Some(&0) {
                        return Err(Halt::Fault(WhnfFault::NonCanonicalNatLiteral {
                            at: left_id.index(),
                        }));
                    }
                    if a.len() != b.len() {
                        return Ok(false);
                    }
                    for (a, b) in a.iter().zip(b) {
                        self.control.step(left_id.index(), self.cancelled)?;
                        if a != b {
                            return Ok(false);
                        }
                    }
                }
                (ExprNode::Bound { index: left }, ExprNode::Bound { index: right })
                    if left == right => {}
                (ExprNode::Free { name: left }, ExprNode::Free { name: right })
                    if left == right => {}
                (ExprNode::Sort { level: left_level }, ExprNode::Sort { level: right_level }) => {
                    if !level_roots_equal(
                        left.arena.levels(),
                        *left_level,
                        right.arena.levels(),
                        *right_level,
                    )
                    .map_err(|error| {
                        Halt::Fault(WhnfFault::Universe {
                            at: left_id.index(),
                            error,
                        })
                    })? {
                        return Ok(false);
                    }
                }
                (
                    ExprNode::Constant {
                        name: left_name,
                        levels: left_levels,
                    },
                    ExprNode::Constant {
                        name: right_name,
                        levels: right_levels,
                    },
                ) if left_name == right_name && left_levels.len() == right_levels.len() => {
                    for (left_level, right_level) in left_levels.iter().zip(right_levels) {
                        if !level_roots_equal(
                            left.arena.levels(),
                            *left_level,
                            right.arena.levels(),
                            *right_level,
                        )
                        .map_err(|error| {
                            Halt::Fault(WhnfFault::Universe {
                                at: left_id.index(),
                                error,
                            })
                        })? {
                            return Ok(false);
                        }
                    }
                }
                (
                    ExprNode::Apply {
                        function: left_function,
                        argument: left_argument,
                    },
                    ExprNode::Apply {
                        function: right_function,
                        argument: right_argument,
                    },
                ) => {
                    push(*left_argument, *right_argument)?;
                    push(*left_function, *right_function)?;
                }
                (
                    ExprNode::Lambda {
                        binder_type: left_type,
                        body: left_body,
                        style: left_style,
                        ..
                    },
                    ExprNode::Lambda {
                        binder_type: right_type,
                        body: right_body,
                        style: right_style,
                        ..
                    },
                )
                | (
                    ExprNode::Forall {
                        binder_type: left_type,
                        body: left_body,
                        style: left_style,
                        ..
                    },
                    ExprNode::Forall {
                        binder_type: right_type,
                        body: right_body,
                        style: right_style,
                        ..
                    },
                ) if left_style == right_style => {
                    push(*left_body, *right_body)?;
                    push(*left_type, *right_type)?;
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// The KR-317 gate by the checker's own conversion, for what the structural
    /// comparison cannot tell; it runs before the eager walk of
    /// `k_constructor_types_equal`. The pin gates K on full `is_def_eq`
    /// (`to_cnstr_when_K`, inductive.h:31). A cast along `hcast : w * (idx + 1)
    /// = w * idx + w` (Std.Tactic.BVDecide ... Operations.Cpop) has indices that
    /// are equal only by unfolding `Nat.mul` on a successor. Missing the gate
    /// there sent WHNF to normalize the proof `hcast` itself, which spent the
    /// whole budget of `blastExtractAndExtend.go._unary.eq_def`.
    ///
    /// Only `Equal` passes the gate, or, after a deferral, the typed conversion
    /// of `k_constructor_types_proof_convert`: any other outcome, including a
    /// stop within `K_GATE_CONVERSION_WORK`, leaves the major as it is, as a
    /// structural miss does. The work is charged to this reduction, and a
    /// cancellation observed during it stops this reduction too.
    fn k_constructor_types_convert(
        &mut self,
        domain: &Arc<WireExpr>,
        result: &Arc<WireExpr>,
        at: usize,
    ) -> Result<KGateConversion, Halt> {
        if K_GATE_CONVERTING.with(Cell::get) {
            return Ok(KGateConversion::Reentrant);
        }
        let materialization = self.control.budget.materialization;
        let memo = self.context.source.memo().cloned();
        if let Some(value) = memo
            .as_ref()
            .and_then(|memo| memo.recall_k_gate(domain, result, materialization))
        {
            self.control.steps = self.control.steps.saturating_add(value.steps);
            self.control.reductions = self.control.reductions.saturating_add(value.reductions);
            if value.reductions > 0 {
                self.has_auxiliary_work = true;
            }
            self.control.step(at, self.cancelled)?;
            return Ok(KGateConversion::Decided(value.equal));
        }
        let budget = k_gate_conversion_budget(materialization);
        let context = self.context.source;
        let cancelled = &mut *self.cancelled;
        K_GATE_CONVERTING.with(|converting| converting.set(true));
        let outcome = crate::defeq::def_eq_with(domain, result, context, budget, cancelled);
        K_GATE_CONVERTING.with(|converting| converting.set(false));
        let (mut decided, progress) = match &outcome {
            crate::defeq::DefEqOutcome::Equal(progress) => (Some(true), *progress),
            crate::defeq::DefEqOutcome::NotEqual { progress, .. } => (Some(false), *progress),
            crate::defeq::DefEqOutcome::Deferred { progress, .. }
            | crate::defeq::DefEqOutcome::Refused { progress, .. } => (None, *progress),
            crate::defeq::DefEqOutcome::Inconclusive(stop) => {
                if stop.is_cancelled() {
                    return Err(Halt::Stop(Box::new(WhnfStop::Cancelled {
                        at,
                        polls: self.control.polls,
                        completed_steps: self.control.steps,
                        completed_reductions: self.control.reductions,
                    })));
                }
                (None, crate::defeq::stop_progress(stop))
            }
            crate::defeq::DefEqOutcome::InternalFault(fault) => {
                return Err(Halt::Fault(WhnfFault::KGateConversion {
                    at,
                    fault: Box::new(fault.clone()),
                }));
            }
        };
        let mut steps = progress
            .whnf_steps
            .saturating_add(progress.slow_comparisons);
        self.control.steps = self.control.steps.saturating_add(steps);
        self.control.reductions = self
            .control
            .reductions
            .saturating_add(progress.whnf_reductions);
        if progress.whnf_reductions > 0 {
            self.has_auxiliary_work = true;
        }
        let missing_theorem = match &outcome {
            crate::defeq::DefEqOutcome::Inconclusive(stop) => stop.missing_theorem_body().cloned(),
            _ => None,
        };
        if (matches!(outcome, crate::defeq::DefEqOutcome::Deferred { .. })
            || missing_theorem.is_some())
            && let Some((typed_equal, polls)) =
                self.k_constructor_types_proof_convert(domain, result, at)?
        {
            decided = Some(typed_equal);
            steps = steps.saturating_add(polls);
            self.control.steps = self.control.steps.saturating_add(polls);
        } else if let Some(name) = missing_theorem {
            return Err(Halt::Stop(Box::new(WhnfStop::MissingTheoremBody {
                name,
                completed_steps: self.control.steps,
                completed_reductions: self.control.reductions,
            })));
        }
        if let Some(equal) = decided
            && let Some(memo) = memo
        {
            memo.remember_k_gate(
                Arc::clone(domain),
                Arc::clone(result),
                materialization,
                RememberedKGate {
                    equal,
                    steps,
                    reductions: progress.whnf_reductions,
                },
            );
        }
        self.control.step(at, self.cancelled)?;
        Ok(match decided {
            Some(equal) => KGateConversion::Decided(equal),
            None => KGateConversion::Undecided,
        })
    }

    /// The KR-317 gate's conversion, typed, for a pair the untyped conversion
    /// DEFERRED. The pin's gate is its typed `is_def_eq` (vendored
    /// inductive.h:48), which settles by proof irrelevance (`is_def_eq_core`,
    /// vendored type_checker.cpp:1117) what an untyped conversion must defer:
    /// whether two distinct proof terms are interchangeable depends on their
    /// types. In `SSet.horn₃₁.desc.multicofork._proof_8`
    /// (Mathlib.AlgebraicTopology.SimplicialSet.HornColimits) the gate of an
    /// `Eq.rec` cast compares two `Fin` values whose bounds are carried by
    /// different proofs; with no typed answer the cast stayed stuck, and the
    /// `decide` above it never reached `true`.
    ///
    /// Only closed sides are typed here. This layer carries no local
    /// declarations, so a side naming a local, a metavariable or a loose bound
    /// variable is left to the gate's other checks; for closed sides an empty
    /// local context is exact. Only `equal: true` passes. A stop is a miss, as
    /// for the untyped conversion; a fault is never one. Only a completed typed
    /// answer returns its poll charge for memoization; a skipped or halted
    /// comparison must not be remembered as a negative answer.
    fn k_constructor_types_proof_convert(
        &mut self,
        domain: &Arc<WireExpr>,
        result: &Arc<WireExpr>,
        at: usize,
    ) -> Result<Option<(bool, u64)>, Halt> {
        let materialization = self.control.budget.materialization;
        for side in [domain, result] {
            let facts = self.control.term_halt(
                WhnfPhase::Iota,
                inspect_with(side, materialization, &mut *self.cancelled),
            )?;
            if facts.external_bound_span != 0
                || facts.contains_free
                || facts.contains_expression_meta
                || facts.contains_universe_meta
            {
                return Ok(None);
            }
        }
        let work = K_GATE_CONVERSION_WORK;
        let budget =
            crate::infer::InferenceBudget::new(work, work, materialization, materialization)
                .with_whnf(WhnfBudget::new(work, work, materialization))
                .with_defeq(k_gate_conversion_budget(materialization));
        let context = crate::infer::InferenceContext::closed_over(self.context.source);
        let mode = crate::infer::InferenceMode::Checking {
            declaration_safety: self.context.source.scope(),
        };
        let cancelled = &mut *self.cancelled;
        let mut saw_cancellation = false;
        K_GATE_CONVERTING.with(|converting| converting.set(true));
        let outcome = crate::infer::proof_conversion_with(
            domain,
            result,
            &context,
            mode,
            budget,
            &mut || {
                let stop = cancelled();
                saw_cancellation |= stop;
                stop
            },
        );
        K_GATE_CONVERTING.with(|converting| converting.set(false));
        if saw_cancellation {
            return Err(Halt::Stop(Box::new(WhnfStop::Cancelled {
                at,
                polls: self.control.polls,
                completed_steps: self.control.steps,
                completed_reductions: self.control.reductions,
            })));
        }
        match outcome {
            crate::infer::ProofConversionOutcome::Complete { equal, polls } => {
                Ok(Some((equal, polls)))
            }
            crate::infer::ProofConversionOutcome::Halted(outcome) => match *outcome {
                crate::infer::InferenceOutcome::Inconclusive(stop)
                    if stop.missing_theorem_body().is_some() =>
                {
                    let name = stop
                        .missing_theorem_body()
                        .expect("checked Some above")
                        .clone();
                    Err(Halt::Stop(Box::new(WhnfStop::MissingTheoremBody {
                        name,
                        completed_steps: self.control.steps,
                        completed_reductions: self.control.reductions,
                    })))
                }
                crate::infer::InferenceOutcome::InternalFault { fault, .. } => {
                    Err(Halt::Fault(WhnfFault::KGateProofConversion {
                        at,
                        fault: Box::new(fault),
                    }))
                }
                _ => Ok(None),
            },
        }
    }

    /// A sufficient conversion gate for KR-317, tried last: only when the lazy
    /// conversion of `k_constructor_types_convert` has not decided. Compare
    /// demanded application arguments after checker-owned WHNF instead of
    /// requiring identical syntax.
    /// This permits equal types computed by recursors/projections without making
    /// a cast across distinct types disappear. No proof irrelevance is assumed.
    /// Binder bodies stay on the structural path: reducing them here would need
    /// a shifted local context which this cursor-only reducer does not carry.
    fn k_constructor_types_equal(&mut self, left: &Cursor, right: &Cursor) -> Result<bool, Halt> {
        let mut pending = vec![(left.clone(), right.clone())];
        let mut seen = BTreeSet::new();
        // Keep arenas behind request-local address keys alive until the walk ends.
        let mut roots = Vec::new();
        while let Some((left, right)) = pending.pop() {
            let key = (
                Arc::as_ptr(&left.arena),
                left.root,
                Arc::as_ptr(&right.arena),
                right.root,
            );
            if !seen.insert(key) {
                continue;
            }
            roots.push((left.arena.clone(), right.arena.clone()));
            if self.structural_cursors_equal(&left, &right)? {
                continue;
            }
            self.has_auxiliary_work = true;
            let Some(left) = self.whnf_recursor_major(&left)? else {
                return Ok(false);
            };
            let Some(right) = self.whnf_recursor_major(&right)? else {
                return Ok(false);
            };
            if self.structural_cursors_equal(&left, &right)? {
                continue;
            }
            let literal_fields = match self.k_literal_constructor_pair(&left, &right)? {
                Some(fields) => Some(fields),
                None => self.k_literal_constructor_pair(&right, &left)?,
            };
            if let Some(fields) = literal_fields {
                pending.extend(fields);
                continue;
            }
            if !matches!(
                (self.node(&left)?, self.node(&right)?),
                (ExprNode::Apply { .. }, ExprNode::Apply { .. })
            ) {
                return Ok(false);
            }
            let (left_head, left_args) = self.peel_application(&left)?;
            let (right_head, right_args) = self.peel_application(&right)?;
            if left_args.is_empty()
                || left_args.len() != right_args.len()
                || !self.structural_cursors_equal(&left_head, &right_head)?
            {
                return Ok(false);
            }
            for (l, r) in left_args.into_iter().zip(right_args) {
                pending.push((l, r));
            }
        }
        Ok(true)
    }

    /// Compare one compact literal layer with an explicitly written Nat
    /// constructor. Reuse the ordinary admitted-family gate and predecessor
    /// builder; never unfold a numeral into a complete unary constructor tree.
    fn k_literal_constructor_pair(
        &mut self,
        literal: &Cursor,
        constructor: &Cursor,
    ) -> Result<Option<Vec<(Cursor, Cursor)>>, Halt> {
        if !matches!(self.node(literal)?, ExprNode::NatLiteral { .. }) {
            return Ok(None);
        }
        let (head, arguments) = self.peel_application(constructor)?;
        let ExprNode::Constant { name, levels } = self.node(&head)? else {
            return Ok(None);
        };
        if !levels.is_empty() {
            return Ok(None);
        }
        let name = name.clone();
        static NAT_REC_NAME: std::sync::OnceLock<WireName> = std::sync::OnceLock::new();
        let rec = NAT_REC_NAME.get_or_init(|| {
            WireName::from_parts(vec![
                NamePart::Text("Nat".into()),
                NamePart::Text("rec".into()),
            ])
        });
        let Some(entry) = self
            .constant_lookup
            .find(self.context.source.constants(), rec)
        else {
            return Ok(None);
        };
        if entry.safety() != crate::environment::ConstantSafety::Safe {
            return Ok(None);
        }
        let Some(metadata) = entry.recursor_metadata().cloned() else {
            return Ok(None);
        };
        let Some((expected, fields)) = self.nat_literal_constructor(&metadata, literal)? else {
            return Ok(None);
        };
        if name != expected || fields.len() != arguments.len() {
            return Ok(None);
        }
        Ok(Some(fields.into_iter().zip(arguments).collect()))
    }

    /// Bind a peeled telescope simultaneously. Each argument keeps its own
    /// environment, so outer variables in that argument cannot refer to other
    /// telescope slots. Closing the resulting cursor visits only the arguments
    /// actually used by the domain, including under nested binders.
    fn instantiate_k_slots(
        &mut self,
        term: WireExpr,
        arguments: &VecDeque<Cursor>,
        end: usize,
    ) -> Result<Option<WireExpr>, Halt> {
        let facts = self.control.term_halt(
            WhnfPhase::Iota,
            inspect_with(
                &term,
                self.control.budget.materialization,
                &mut *self.cancelled,
            ),
        )?;
        let needed = usize::try_from(facts.external_bound_span).unwrap_or(usize::MAX);
        if needed > end || end > arguments.len() {
            return Ok(None);
        }
        if needed == 0 {
            return Ok(Some(term));
        }
        let root = term.root();
        let mut env = Env::default();
        for argument in arguments.range(end - needed..end) {
            self.control.step(root.index(), self.cancelled)?;
            env = env.push(argument.clone());
        }
        let cursor = Cursor::resolved(Arc::new(term), root, env);
        self.close(&cursor, WhnfPhase::Iota).map(Some)
    }

    /// KR-317 (`to_cnstr_when_K`, inductive.h:31): a K-flagged recursor
    /// replaces a stuck major premise with the inductive's nullary
    /// constructor so the ordinary iota rule can fire. The pin gates the
    /// replacement on `is_def_eq` between the major's INFERRED type and the
    /// constructed constructor's type; this layer has no term inference, so
    /// the gate derives the major's domain from the recursor's own telescope
    /// instantiated by the spine (the same place K1's `recursor_major_induct`
    /// reads, tc.rs:3409) and requires the constructor's result type to match
    /// it by budgeted structural/applicative WHNF conversion. A gate miss leaves
    /// the major stuck, never produces a wrong reduction. This is what closes
    /// `cast h a ≡ a` with the proof h a variable (fln-51y8 item 126).
    #[allow(clippy::too_many_arguments)]
    fn recursor_major_to_nullary_constructor(
        &mut self,
        level_parameters: &[WireName],
        recursor_type: &WireExpr,
        current: &Cursor,
        levels: &[LevelId],
        arguments: &VecDeque<Cursor>,
        major_index: usize,
        parameter_count: usize,
    ) -> Result<Option<Cursor>, Halt> {
        if self.major_is_constructor_application(&arguments[major_index])? {
            return Ok(None);
        }
        // derived domain is concrete.
        let instantiated_type = match instantiate_term_parameters_from_level_roots_with(
            recursor_type,
            level_parameters,
            current.arena.levels(),
            levels,
            self.control.budget.materialization,
            &mut *self.cancelled,
        ) {
            InstantiationOutcome::Complete(term) => term,
            InstantiationOutcome::Refused(refusal) => {
                return Err(Halt::Refusal(WhnfRefusal::DefinitionInstantiation {
                    at: current.root.index(),
                    refusal,
                }));
            }
            InstantiationOutcome::Inconclusive(stop) => {
                return Err(Halt::Stop(Box::new(WhnfStop::DefinitionInstantiation {
                    at: current.root.index(),
                    stop,
                    completed_steps: self.control.steps,
                    completed_reductions: self.control.reductions,
                })));
            }
            InstantiationOutcome::InternalFault(fault) => {
                return Err(Halt::Fault(WhnfFault::DefinitionInstantiation {
                    at: current.root.index(),
                    fault,
                }));
            }
        };
        // Walk `major_index` binders of the recursor's type; the next binder's
        // domain is the major premise's expected type.
        let mut root = instantiated_type.root();
        for _ in 0..major_index {
            self.control.step(root.index(), self.cancelled)?;
            let Some(ExprNode::Forall { body, .. }) = instantiated_type.node(root) else {
                return Ok(None);
            };
            Self::validate_child(root, *body)?;
            root = *body;
        }
        self.control.step(root.index(), self.cancelled)?;
        let Some(ExprNode::Forall { binder_type, .. }) = instantiated_type.node(root) else {
            return Ok(None);
        };
        Self::validate_child(root, *binder_type)?;
        let domain = self.materialize_wire(&instantiated_type, *binder_type, WhnfPhase::Iota)?;
        let Some(domain) = self.instantiate_k_slots(domain, arguments, major_index)? else {
            return Ok(None);
        };
        let domain = Arc::new(domain);
        let domain_cursor = Cursor::closed(Arc::clone(&domain), domain.root());
        let (domain_head, domain_args) = self.peel_application(&domain_cursor)?;
        let (inductive_name, inductive_levels) = match self.node(&domain_head)? {
            ExprNode::Constant { name, levels } => (name.clone(), levels.clone()),
            _ => return Ok(None),
        };
        let Some(inductive_entry) = self
            .constant_lookup
            .find(self.context.source.constants(), &inductive_name)
        else {
            return Ok(None);
        };
        let Some(inductive_metadata) = inductive_entry.inductive_metadata() else {
            return Ok(None);
        };
        let Some(constructor_name) = inductive_metadata.constructors().first().cloned() else {
            return Ok(None);
        };
        let Some(constructor_entry) = self
            .constant_lookup
            .find(self.context.source.constants(), &constructor_name)
        else {
            return Ok(None);
        };
        let constructor_type = constructor_entry.type_().clone();
        let constructor_levels = constructor_entry.level_parameters().to_vec();
        // The constructor's result type with the domain's parameters applied:
        // peel the parameter binders and substitute the domain's parameter
        // arguments. K-flagged families are nullary, so no field binders
        // remain at that point by construction.
        let mut constructor_result = match instantiate_term_parameters_from_level_roots_with(
            &constructor_type,
            &constructor_levels,
            domain.levels(),
            &inductive_levels,
            self.control.budget.materialization,
            &mut *self.cancelled,
        ) {
            InstantiationOutcome::Complete(term) => term,
            InstantiationOutcome::Refused(refusal) => {
                return Err(Halt::Refusal(WhnfRefusal::DefinitionInstantiation {
                    at: current.root.index(),
                    refusal,
                }));
            }
            InstantiationOutcome::Inconclusive(stop) => {
                return Err(Halt::Stop(Box::new(WhnfStop::DefinitionInstantiation {
                    at: current.root.index(),
                    stop,
                    completed_steps: self.control.steps,
                    completed_reductions: self.control.reductions,
                })));
            }
            InstantiationOutcome::InternalFault(fault) => {
                return Err(Halt::Fault(WhnfFault::DefinitionInstantiation {
                    at: current.root.index(),
                    fault,
                }));
            }
        };
        let mut result_root = constructor_result.root();
        for _ in 0..parameter_count {
            self.control.step(result_root.index(), self.cancelled)?;
            let Some(ExprNode::Forall { body, .. }) = constructor_result.node(result_root) else {
                return Ok(None);
            };
            Self::validate_child(result_root, *body)?;
            result_root = *body;
        }
        constructor_result =
            self.materialize_wire(&constructor_result, result_root, WhnfPhase::Iota)?;
        let Some(constructor_result) =
            self.instantiate_k_slots(constructor_result, &domain_args, parameter_count)?
        else {
            return Ok(None);
        };
        let result_root = constructor_result.root();
        let result_cursor = Cursor::closed(Arc::new(constructor_result), result_root);
        // The pin's gate: the constructed constructor's type must be defeq to
        // the major's type (`if (!is_def_eq(app_type, new_type)) return e;`,
        // vendored inductive.h:48). Here: the reconstructed result type must
        // match the spine-derived domain, structurally first; then by this
        // checker's conversion, which is lazy as the pin's `is_def_eq` is: it
        // unfolds by definitional height and, at a shared regular head, compares
        // the arguments before unfolding it (`lazy_delta_reduction_step`,
        // vendored type_checker.cpp:930-951); and only when that cannot tell, by
        // the eager walk of `k_constructor_types_equal`, a sufficient check of
        // this checker's own for what its untyped conversion defers.
        //
        // The eager walk must not come first. It normalizes both sides with
        // full delta and splits the weak heads it reaches, so on
        // `Nat.add (f x) N` against `Nat.add x N` it peels one successor of the
        // literal per layer and meets `f x` against `x` only after N layers;
        // each layer is cheap, so no per-side bound stops it. In
        // `Char.toUpper_eq_of_isLower` the major's type compares
        // `c.val + ('A'.val - 'a'.val)` with `c.val + 4294967264`: the walk spent
        // the whole 100,000,000-step budget, where the conversion passes the gate
        // in about 4,000 steps.
        let gate_passes = if self.structural_cursors_equal(&domain_cursor, &result_cursor)? {
            true
        } else {
            match self.k_constructor_types_convert(
                &domain_cursor.arena,
                &result_cursor.arena,
                current.root.index(),
            )? {
                KGateConversion::Decided(equal) => equal,
                KGateConversion::Reentrant => false,
                KGateConversion::Undecided => {
                    self.k_constructor_types_equal(&domain_cursor, &result_cursor)?
                }
            }
        };
        if !gate_passes {
            return Ok(None);
        }
        // Build the nullary constructor applied to the domain's parameters.
        let mut composer = Composer::new(
            self.control.budget.materialization,
            WhnfPhase::Iota,
            self.control.steps,
            self.control.reductions,
            &mut *self.cancelled,
        );
        let domain_source = composer.source_index(&domain);
        let mut level_ids = SmallLevels::with_capacity(inductive_levels.len());
        for level in &inductive_levels {
            level_ids.push(composer.copy_level_root(domain_source, *level, 0)?);
        }
        let mut root = composer.push_expression(
            ExprNode::Constant {
                name: constructor_name,
                levels: level_ids,
            },
            1,
            0,
        )?;
        for (index, argument) in domain_args.iter().take(parameter_count).enumerate() {
            let argument = composer.copy_cursor(argument, index.saturating_add(1))?;
            root = composer.push_expression(
                ExprNode::Apply {
                    function: root,
                    argument,
                },
                1,
                index,
            )?;
        }
        Ok(Some(composer.finish_cursor(root)))
    }

    /// KR-316 structure-eta coercion (`to_cnstr_when_structure`): a major of a
    /// one-constructor, index-free, non-recursive, non-Prop structure type that
    /// is not already a constructor application becomes
    /// `mk params (proj 0 major) … (proj n-1 major)`. When the structure has zero
    /// fields (like PUnit), it simplifies directly to `mk params`. Any gate
    /// failure returns `Ok(None)` leaving the recursor major unchanged.
    #[allow(clippy::too_many_arguments)]
    /// Fast O(spine) pre-check for `recursor_major_to_structure_constructor` without
    /// building the reduced major spine or instantiating the recursor type's universes.
    /// Returns `false` only when structure-eta is provably inapplicable.
    fn recursor_major_may_be_structure(
        &mut self,
        recursor_type: &WireExpr,
        major_index: usize,
    ) -> bool {
        let mut root = recursor_type.root();
        for _ in 0..major_index {
            let Some(ExprNode::Forall { body, .. }) = recursor_type.node(root) else {
                return false;
            };
            if body.index() >= root.index() {
                return true;
            }
            root = *body;
        }
        let Some(ExprNode::Forall { binder_type, .. }) = recursor_type.node(root) else {
            return false;
        };
        if binder_type.index() >= root.index() {
            return true;
        }
        let mut head = *binder_type;
        loop {
            match recursor_type.node(head) {
                Some(ExprNode::Apply { function, .. }) if function.index() < head.index() => {
                    head = *function;
                }
                Some(ExprNode::Metadata { expression, .. })
                    if expression.index() < head.index() =>
                {
                    head = *expression;
                }
                Some(ExprNode::Constant { name, .. }) => {
                    let Some(inductive_entry) = self
                        .constant_lookup
                        .find(self.context.source.constants(), name)
                    else {
                        return false;
                    };
                    let Some(inductive_metadata) = inductive_entry.inductive_metadata() else {
                        return false;
                    };
                    if inductive_metadata.constructors().len() != 1
                        || inductive_metadata.num_indices() != 0
                        || inductive_metadata.is_recursive()
                    {
                        return false;
                    }
                    let mut ind_type_root = inductive_entry.type_().root();
                    for _ in 0..inductive_metadata.num_parameters() {
                        let Some(ExprNode::Forall { body, .. }) =
                            inductive_entry.type_().node(ind_type_root)
                        else {
                            break;
                        };
                        ind_type_root = *body;
                    }
                    if let Some(ExprNode::Sort { level }) =
                        inductive_entry.type_().node(ind_type_root)
                        && matches!(inductive_entry.type_().level(*level), Some(LevelNode::Zero))
                    {
                        return false;
                    }
                    return true;
                }
                // A bound variable or other term could substitute to a structure after
                // `instantiate_k_slots` — stay conservative and run the full path.
                Some(ExprNode::Bound { .. }) => return true,
                _ => return false,
            }
        }
    }

    fn recursor_major_to_structure_constructor(
        &mut self,
        level_parameters: &[WireName],
        recursor_type: &WireExpr,
        current: &Cursor,
        levels: &[LevelId],
        arguments: &VecDeque<Cursor>,
        major_index: usize,
    ) -> Result<Option<Cursor>, Halt> {
        if self.major_is_constructor_application(&arguments[major_index])? {
            return Ok(None);
        }
        let instantiated_type = match instantiate_term_parameters_from_level_roots_with(
            recursor_type,
            level_parameters,
            current.arena.levels(),
            levels,
            self.control.budget.materialization,
            &mut *self.cancelled,
        ) {
            InstantiationOutcome::Complete(term) => term,
            InstantiationOutcome::Refused(refusal) => {
                return Err(Halt::Refusal(WhnfRefusal::DefinitionInstantiation {
                    at: current.root.index(),
                    refusal,
                }));
            }
            InstantiationOutcome::Inconclusive(stop) => {
                return Err(Halt::Stop(Box::new(WhnfStop::DefinitionInstantiation {
                    at: current.root.index(),
                    stop,
                    completed_steps: self.control.steps,
                    completed_reductions: self.control.reductions,
                })));
            }
            InstantiationOutcome::InternalFault(fault) => {
                return Err(Halt::Fault(WhnfFault::DefinitionInstantiation {
                    at: current.root.index(),
                    fault,
                }));
            }
        };
        let mut root = instantiated_type.root();
        for _ in 0..major_index {
            self.control.step(root.index(), self.cancelled)?;
            let Some(ExprNode::Forall { body, .. }) = instantiated_type.node(root) else {
                return Ok(None);
            };
            Self::validate_child(root, *body)?;
            root = *body;
        }
        self.control.step(root.index(), self.cancelled)?;
        let Some(ExprNode::Forall { binder_type, .. }) = instantiated_type.node(root) else {
            return Ok(None);
        };
        Self::validate_child(root, *binder_type)?;
        let domain = self.materialize_wire(&instantiated_type, *binder_type, WhnfPhase::Iota)?;
        let Some(domain) = self.instantiate_k_slots(domain, arguments, major_index)? else {
            return Ok(None);
        };
        let domain = Arc::new(domain);
        let domain_cursor = Cursor::closed(Arc::clone(&domain), domain.root());
        let (domain_head, domain_args) = self.peel_application(&domain_cursor)?;
        let (inductive_name, inductive_levels) = match self.node(&domain_head)? {
            ExprNode::Constant { name, levels } => (name.clone(), levels.clone()),
            _ => return Ok(None),
        };
        let Some(inductive_entry) = self
            .constant_lookup
            .find_cloned(self.context.source.constants(), &inductive_name)
        else {
            return Ok(None);
        };
        let Some(inductive_metadata) = inductive_entry.inductive_metadata() else {
            return Ok(None);
        };
        // Must be a non-recursive, index-free structure with exactly 1 constructor.
        if inductive_metadata.constructors().len() != 1
            || inductive_metadata.num_indices() != 0
            || inductive_metadata.is_recursive()
        {
            return Ok(None);
        }
        let Some(constructor_name) = inductive_metadata.constructors().first().cloned() else {
            return Ok(None);
        };
        let Some(constructor_entry) = self
            .constant_lookup
            .find(self.context.source.constants(), &constructor_name)
        else {
            return Ok(None);
        };
        let Some(constructor_meta) = constructor_entry.constructor_metadata() else {
            return Ok(None);
        };
        let num_fields = usize::try_from(constructor_meta.num_fields()).unwrap_or(usize::MAX);
        let ctor_params = usize::try_from(constructor_meta.num_parameters()).unwrap_or(usize::MAX);

        // Prop-valued structures are excluded (proof irrelevance covers them).
        let mut ind_type_root = inductive_entry.type_().root();
        for _ in 0..inductive_metadata.num_parameters() {
            let Some(ExprNode::Forall { body, .. }) = inductive_entry.type_().node(ind_type_root)
            else {
                break;
            };
            ind_type_root = *body;
        }
        if let Some(ExprNode::Sort { level }) = inductive_entry.type_().node(ind_type_root)
            && matches!(inductive_entry.type_().level(*level), Some(LevelNode::Zero))
        {
            return Ok(None);
        }

        // Build the constructor application:
        // Ctor.{inductive_levels} domain_args[0..ctor_params] (proj 0 major) … (proj (n-1) major)
        let mut composer = Composer::new(
            self.control.budget.materialization,
            WhnfPhase::Iota,
            self.control.steps,
            self.control.reductions,
            &mut *self.cancelled,
        );
        let domain_source = composer.source_index(&domain);
        let mut level_ids = SmallLevels::with_capacity(inductive_levels.len());
        for level in &inductive_levels {
            level_ids.push(composer.copy_level_root(domain_source, *level, 0)?);
        }
        let mut root = composer.push_expression(
            ExprNode::Constant {
                name: constructor_name,
                levels: level_ids,
            },
            1,
            0,
        )?;
        for (index, argument) in domain_args.iter().take(ctor_params).enumerate() {
            let argument = composer.copy_cursor(argument, index.saturating_add(1))?;
            root = composer.push_expression(
                ExprNode::Apply {
                    function: root,
                    argument,
                },
                1,
                index,
            )?;
        }
        if num_fields > 0 {
            let major_cursor =
                composer.copy_cursor(&arguments[major_index], ctor_params.saturating_add(1))?;
            for i in 0..num_fields {
                let proj = composer.push_expression(
                    ExprNode::Projection {
                        structure_name: inductive_name.clone(),
                        index: i as u64,
                        expression: major_cursor,
                    },
                    1,
                    ctor_params.saturating_add(i),
                )?;
                root = composer.push_expression(
                    ExprNode::Apply {
                        function: root,
                        argument: proj,
                    },
                    1,
                    ctor_params.saturating_add(i),
                )?;
            }
        }
        Ok(Some(composer.finish_cursor(root)))
    }

    /// Expose one layer of an admitted Nat constructor for a literal major.
    /// Never build a unary numeral: successor fields remain compact literals.
    /// The family and constructors must be present with the expected metadata;
    /// a same-shaped recursor for another family cannot consume a Nat literal.
    fn nat_literal_constructor(
        &mut self,
        metadata: &RecursorDeclaration,
        major: &Cursor,
    ) -> Result<Option<(WireName, VecDeque<Cursor>)>, Halt> {
        let ExprNode::NatLiteral { limbs_le } = self.node(major)? else {
            return Ok(None);
        };
        let nat = WireName::from_parts(vec![NamePart::Text("Nat".to_owned())]);
        let zero = WireName::from_parts(vec![
            NamePart::Text("Nat".to_owned()),
            NamePart::Text("zero".to_owned()),
        ]);
        let succ = WireName::from_parts(vec![
            NamePart::Text("Nat".to_owned()),
            NamePart::Text("succ".to_owned()),
        ]);
        if metadata.mutual() != std::slice::from_ref(&nat)
            || metadata.num_parameters() != 0
            || metadata.num_indices() != 0
            || metadata.num_motives() != 1
            || metadata.num_minors() != 2
            || metadata.k()
        {
            return Ok(None);
        }
        let constants = self.context.source.constants();
        let Some(entry) = constants.find(&nat) else {
            return Ok(None);
        };
        let Some(family) = entry.inductive_metadata() else {
            return Ok(None);
        };
        if entry.safety() != crate::environment::ConstantSafety::Safe
            || !entry.level_parameters().is_empty()
            || family.num_parameters() != 0
            || family.num_indices() != 0
            || family.constructors() != [zero.clone(), succ.clone()]
            || family.mutual() != std::slice::from_ref(&nat)
        {
            return Ok(None);
        }
        for (index, name) in [&zero, &succ].into_iter().enumerate() {
            let Some(entry) = constants.find(name) else {
                return Ok(None);
            };
            let Some(constructor) = entry.constructor_metadata() else {
                return Ok(None);
            };
            if entry.safety() != crate::environment::ConstantSafety::Safe
                || !entry.level_parameters().is_empty()
                || constructor.inductive() != &nat
                || constructor.index() != index as u32
                || constructor.num_parameters() != 0
                || constructor.num_fields() != index as u32
            {
                return Ok(None);
            }
        }
        if limbs_le.last() == Some(&0) {
            return Err(Halt::Fault(WhnfFault::NonCanonicalNatLiteral {
                at: major.root.index(),
            }));
        }
        if limbs_le.is_empty() {
            return Ok(Some((zero, VecDeque::new())));
        }
        let mut composer = Composer::new(
            self.control.budget.materialization,
            WhnfPhase::Iota,
            self.control.steps,
            self.control.reductions,
            &mut *self.cancelled,
        )
        .with_sharing(false);
        // Admit the largest output before allocating its limb storage.
        composer
            .control
            .output(
                1_u64.saturating_add(usize_units(limbs_le.len())),
                major.root.index(),
            )
            .map_err(|halt| composer.map_halt(halt))?;
        composer
            .control
            .admit_arena_node(1, major.root.index())
            .map_err(|halt| composer.map_halt(halt))?;
        let mut predecessor = SmallLimbs::with_capacity(limbs_le.len());
        let mut borrow = true;
        for limb in limbs_le {
            composer
                .control
                .step(major.root.index())
                .map_err(|halt| composer.map_halt(halt))?;
            let (value, next) = limb.overflowing_sub(u64::from(borrow));
            predecessor.push(value);
            borrow = next;
        }
        if predecessor.last() == Some(&0) {
            predecessor.pop();
        }
        let nat_node = ExprNode::NatLiteral {
            limbs_le: predecessor,
        };
        let nat_units = expression_owned_units(&nat_node);
        let root = composer
            .push_expression_charged(nat_node, nat_units, major.root.index(), None)
            .map_err(|halt| composer.map_halt(halt))?;
        let term = composer.finish(root);
        Ok(Some((
            succ,
            VecDeque::from([Cursor::closed(Arc::new(term), root)]),
        )))
    }

    /// KR-316 (`inductive_reduce_rec`, inductive.h:76): a recursor application
    /// fires when its major premise reduces to a constructor of the recursor's
    /// inductive. The matching rule's right-hand side is instantiated with the
    /// recursor's levels and applied to the spine's parameters, motives, and
    /// minor premises (the indices are consumed by the motive, never applied
    /// to the rule), then the constructor's fields, then the trailing
    /// arguments. Nat literal majors expose one compact constructor layer;
    /// structure-eta coercion reduces non-Prop structures; the recursor frame
    /// expands String literal majors and normalizes `String.ofList` first.
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn apply_recursor_rule(
        &mut self,
        metadata: &RecursorDeclaration,
        level_parameters: &[WireName],
        head: &Cursor,
        levels: &[LevelId],
        arguments: &VecDeque<Cursor>,
        major_index: usize,
        major: &Spine,
        prefix: usize,
    ) -> Result<Option<Spine>, Halt> {
        let literal = if major.args.is_empty() {
            self.nat_literal_constructor(metadata, &major.head)?
        } else {
            None
        };
        let (constructor_name, major_args) = if let Some(parts) = literal {
            parts
        } else {
            let ExprNode::Constant { name, .. } = self.node(&major.head)? else {
                return Ok(None);
            };
            (name.clone(), major.args.clone())
        };
        let Some(rule) = metadata
            .rules()
            .iter()
            .find(|rule| rule.constructor() == &constructor_name)
        else {
            return Ok(None);
        };
        let field_count = usize::try_from(rule.num_fields()).unwrap_or(usize::MAX);
        if field_count > major_args.len() {
            return Ok(None);
        }
        if levels.len() != level_parameters.len() {
            return Ok(None);
        }
        self.control.reduction(head.root.index(), self.cancelled)?;
        // The environment's own rule, whose address is stable for the run, so
        // its instantiation is shared (`Reducer::instantiated`). `metadata` may
        // be a frame's copy of it.
        let source = self.context.source;
        let stable = match self.node(head)? {
            ExprNode::Constant { name, .. } => source
                .constants()
                .find(name)
                .and_then(|entry| entry.recursor_metadata())
                .and_then(|metadata| {
                    metadata
                        .rules()
                        .iter()
                        .find(|stable| stable.constructor() == &constructor_name)
                })
                .map(|stable| stable.rhs()),
            _ => None,
        };
        let instantiated_rhs = self.instantiated(
            stable.unwrap_or(rule.rhs()),
            level_parameters,
            &head.arena,
            levels,
            head.root.index(),
            stable.is_some(),
        )?;
        let rhs_root = instantiated_rhs.root();
        // The rule's right-hand side is applied to the spine's parameters,
        // motives and minors, the constructor's fields and the trailing
        // arguments, as pending arguments of the reduction: nothing is copied.
        let mut pending = VecDeque::new();
        let spine_arguments = arguments
            .iter()
            .take(prefix)
            .chain(major_args.iter().skip(major_args.len() - field_count))
            .chain(arguments.iter().skip(major_index.saturating_add(1)));
        for argument in spine_arguments {
            self.control.step(argument.root.index(), self.cancelled)?;
            pending.push_back(argument.clone());
        }
        Ok(Some(Spine {
            head: Cursor::closed(instantiated_rhs, rhs_root),
            args: pending,
        }))
    }

    /// Step recursor reduction: if the major premise is already a constructor,
    /// fire the rule immediately. Otherwise, package the state into a heap-allocated
    /// `RecursorFrame` to evaluate the major premise without native Rust recursion.
    #[inline(never)]
    fn step_recursor_reduction(
        &mut self,
        current: &Cursor,
        arguments: &mut VecDeque<Cursor>,
    ) -> Result<Option<RecursorStep>, Halt> {
        let (entry, levels) = {
            let ExprNode::Constant { name, levels } = self.node(current)? else {
                return Ok(None);
            };
            let Some(entry) = self
                .constant_lookup
                .find(self.context.source.constants(), name)
            else {
                return Ok(None);
            };
            let Some(metadata) = entry.recursor_metadata() else {
                return Ok(None);
            };
            let parameter_count = usize::try_from(metadata.num_parameters()).unwrap_or(usize::MAX);
            let Some(major_index) = parameter_count
                .checked_add(usize::try_from(metadata.num_motives()).unwrap_or(usize::MAX))
                .and_then(|value| {
                    value.checked_add(usize::try_from(metadata.num_minors()).unwrap_or(usize::MAX))
                })
                .and_then(|value| {
                    value.checked_add(usize::try_from(metadata.num_indices()).unwrap_or(usize::MAX))
                })
            else {
                return Ok(None);
            };
            if arguments.len() <= major_index {
                return Ok(None);
            }
            (entry, levels.clone())
        };
        let Some(metadata) = entry.recursor_metadata().cloned() else {
            return Ok(None);
        };
        let level_parameters = entry.level_parameters().to_vec();
        let recursor_type = entry.type_().clone();
        let parameter_count = usize::try_from(metadata.num_parameters()).unwrap_or(usize::MAX);
        let major_index = parameter_count
            .saturating_add(usize::try_from(metadata.num_motives()).unwrap_or(usize::MAX))
            .saturating_add(usize::try_from(metadata.num_minors()).unwrap_or(usize::MAX))
            .saturating_add(usize::try_from(metadata.num_indices()).unwrap_or(usize::MAX));
        let mut major = arguments[major_index].clone();
        let mut k_gate_checked = false;
        if metadata.k() && !self.major_is_constructor_application(&arguments[major_index])? {
            k_gate_checked = true;
            if let Some(replacement) = self.recursor_major_to_nullary_constructor(
                &level_parameters,
                &recursor_type,
                current,
                &levels,
                arguments,
                major_index,
                parameter_count,
            )? {
                major = replacement;
            }
        }
        // Structure eta follows major normalization at the pin. In particular,
        // a let, beta redex, or definition may expose a String literal whose
        // constructor fields must come from KR-314, not projections of the
        // unnormalized major. The resumed frame handles eta if no literal or
        // constructor rule applies.
        let prefix = parameter_count
            .saturating_add(usize::try_from(metadata.num_motives()).unwrap_or(usize::MAX))
            .saturating_add(usize::try_from(metadata.num_minors()).unwrap_or(usize::MAX));

        let (major_head, major_args) = self.peel_application(&major)?;
        let major_spine = Spine {
            head: major_head,
            args: major_args,
        };
        if let Some(reduced) = self.apply_recursor_rule(
            &metadata,
            &level_parameters,
            current,
            &levels,
            arguments,
            major_index,
            &major_spine,
            prefix,
        )? {
            arguments.clear();
            return Ok(Some(RecursorStep::Reduced(reduced)));
        }

        let frame = Box::new(RecursorFrame {
            head: current.clone(),
            metadata,
            level_parameters,
            recursor_type,
            levels,
            arguments: std::mem::take(arguments),
            major_index,
            parameter_count,
            prefix,
            delta_mode: self.delta_mode,
            unfolded_bindings: self.unfolded_bindings.clone(),
            force_string_delta: self.force_string_delta,
            expanded_string_major: false,
            k_gate_checked,
            progress: ProgressMark {
                reductions: self.control.reductions,
                delta_reductions: self.delta_reductions,
                discarded_reductions: self.discarded_reductions,
                discarded_delta_reductions: self.discarded_delta_reductions,
            },
        });
        Ok(Some(RecursorStep::NormalizeMajor { frame, major }))
    }

    /// KR-313 natural literal acceleration in the WHNF loop (type_checker.cpp:689).
    /// If the head constant is in the pinned Nat operation table, enough
    /// pending arguments are present and the scope admits the form, its
    /// operands are normalized in this loop (`NatFrame`) before any delta
    /// unfolding; the first operand to normalize is returned. Every operation is
    /// offered, as the pin's `whnf` offers it to `reduce_nat`; `self.head_nat`
    /// decides which open forms may be. Declined, an operation unfolds into its
    /// definition's recursion.
    fn begin_nat(
        &mut self,
        current: &Cursor,
        pending_arguments: &mut VecDeque<Cursor>,
        frames: &mut Vec<ReductionFrame>,
    ) -> Result<Option<Cursor>, Halt> {
        let (name, levels) = match self.node(current)? {
            ExprNode::Constant { name, levels } => (name, levels),
            _ => return Ok(None),
        };
        if !levels.is_empty() {
            return Ok(None);
        }
        let Some(operation) = crate::nat_reduce::operation_for_name(name) else {
            return Ok(None);
        };
        let arity = usize::from(operation.arity());
        if pending_arguments.len() < arity {
            return Ok(None);
        }
        if !self.nat_form_closed(current, pending_arguments, arity)? {
            self.has_auxiliary_work = true;
            return Ok(None);
        }
        let arguments = std::mem::take(pending_arguments);
        let first = arguments[0].clone();
        frames.push(ReductionFrame::Nat(Box::new(NatFrame {
            operation,
            head: current.clone(),
            arguments,
            values: Vec::new(),
            delta_mode: self.delta_mode,
            unfolded_bindings: self.unfolded_bindings.clone(),
            force_string_delta: self.force_string_delta,
        })));
        self.delta_mode = self.delta_mode.eager_child();
        self.force_string_delta = false;
        Ok(Some(first))
    }

    /// Whether the operation with its first `arity` arguments may be reduced in
    /// `self.head_nat`'s scope: no loose bound variable, and no free variable,
    /// or for `WhnfHead` only free variables let-bound to closed values
    /// (nat_reduce's `is_closed_in`). Each subterm is checked once, from cached
    /// per-arena facts, through the environment values it refers to.
    fn nat_form_closed(
        &mut self,
        head: &Cursor,
        arguments: &VecDeque<Cursor>,
        arity: usize,
    ) -> Result<bool, Halt> {
        let lets_allowed = match self.head_nat {
            NatReductionScope::EagerOpenPair => return Ok(true),
            NatReductionScope::WhnfHead => true,
            NatReductionScope::ClosedPair | NatReductionScope::DemandedMajor => false,
        };
        let mut pending: Vec<Cursor> = std::iter::once(head.clone())
            .chain(arguments.iter().take(arity).cloned())
            .collect();
        let mut seen = std::collections::HashSet::new();
        // Environments stay alive while their identities key `seen`.
        let mut held = Vec::new();
        while let Some(cursor) = pending.pop() {
            let key = (
                Arc::as_ptr(&cursor.arena).addr(),
                cursor.root.index(),
                cursor.env.identity(),
            );
            if !seen.insert(key) {
                continue;
            }
            self.control.step(cursor.root.index(), self.cancelled)?;
            let (loose, mask, free) = self.fact(&cursor.arena, cursor.root)?;
            if loose > cursor.env.len() {
                return Ok(false);
            }
            if free && !(lets_allowed && self.frees_let_bound_closed(&cursor)?) {
                return Ok(false);
            }
            for slot in 0..loose {
                if slot < 64 && mask & (1 << slot) == 0 {
                    continue;
                }
                if let Some(value) = cursor.env.get(slot) {
                    pending.push(value.clone());
                }
            }
            held.push(cursor);
        }
        Ok(true)
    }

    /// Whether every free variable of a cursor's own arena subterm is let-bound
    /// in the context to a closed value. Each binding is followed once.
    fn frees_let_bound_closed(&mut self, cursor: &Cursor) -> Result<bool, Halt> {
        let mut followed = BTreeSet::new();
        let mut seen = std::collections::HashSet::new();
        let mut pending = vec![(Arc::clone(&cursor.arena), cursor.root)];
        while let Some((arena, root)) = pending.pop() {
            if !self.fact(&arena, root)?.2 {
                continue;
            }
            if !seen.insert((Arc::as_ptr(&arena).addr(), root.index())) {
                continue;
            }
            self.control.step(root.index(), self.cancelled)?;
            let node = arena
                .node(root)
                .ok_or(Halt::Fault(WhnfFault::MissingExpression {
                    input: 0,
                    index: root.index(),
                }))?;
            if let ExprNode::Free { name } = node {
                let Some(binding) = self.context.find_free_binding(name) else {
                    return Ok(false);
                };
                if followed.insert(binding) {
                    let value = self
                        .context
                        .source
                        .free_bindings
                        .get(binding)
                        .map(|binding| Arc::clone(&binding.value))
                        .ok_or(Halt::Fault(WhnfFault::MissingExpression {
                            input: 0,
                            index: binding,
                        }))?;
                    let value_root = value.root();
                    if self.fact(&value, value_root)?.0 != 0 {
                        return Ok(false);
                    }
                    pending.push((value, value_root));
                }
                continue;
            }
            for (child, _) in expression_children(node).into_iter().flatten() {
                pending.push((Arc::clone(&arena), child));
            }
        }
        Ok(true)
    }

    /// The loose range, loose mask and free-variable flag of `root` in `arena`.
    fn fact(&mut self, arena: &Arc<WireExpr>, root: ExprId) -> Result<(u32, u64, bool), Halt> {
        // A pure cache that keeps its arenas alive: bounded, so a long run does
        // not retain every arena it ever checked.
        if self.facts.len() >= 4096 && !self.facts.contains_key(&Arc::as_ptr(arena).addr()) {
            self.facts.clear();
        }
        let facts = self
            .facts
            .entry(Arc::as_ptr(arena).addr())
            .or_insert_with(|| ArenaFacts::new(Arc::clone(arena)));
        facts.at(root, &mut self.control, &mut *self.cancelled)
    }

    /// Compute a Nat frame's operation on its natural operands: the result, or
    /// `None` when the operation declines (`Nat.pow` above the pin's cap).
    fn execute_nat(&mut self, frame: &NatFrame) -> Result<Option<Cursor>, Halt> {
        let at = frame.head.root.index();
        let steps = self
            .control
            .budget
            .max_steps
            .saturating_sub(self.control.steps);
        let reductions = self
            .control
            .budget
            .max_reductions
            .saturating_sub(self.control.reductions);
        let materialization = self.control.budget.materialization;
        let numeric = match self.numeric_budget {
            Some(limit) => NatBudget::new(
                limit.max_steps.saturating_sub(self.nat_progress.steps),
                limit
                    .max_materialized_limbs
                    .saturating_sub(self.nat_progress.materialized_limbs),
            ),
            None => NatBudget::new(steps, materialization.max_output_units),
        };
        let budget = NatReductionBudget::new(
            steps,
            steps,
            reductions,
            materialization.max_arena_nodes,
            materialization.max_output_units,
            materialization.max_output_units,
            WhnfBudget::new(steps, reductions, materialization)
                .with_string(self.remaining_string_budget()),
            numeric,
        );
        let result = crate::nat_reduce::execute_operation(
            frame.operation,
            &frame.values,
            budget,
            &mut *self.cancelled,
        );
        match result {
            NatReductionOutcome::Reduced(result) => {
                self.nat_progress.steps = self
                    .nat_progress
                    .steps
                    .saturating_add(result.progress.numeric_steps);
                self.nat_progress.materialized_limbs = self
                    .nat_progress
                    .materialized_limbs
                    .saturating_add(result.progress.numeric_materialized_limbs);
                self.nat_progress.reductions = self
                    .nat_progress
                    .reductions
                    .saturating_add(result.progress.numeric_reductions);
                self.absorb_demanded_nat(result.progress, at)?;
                self.control.reduction(at, self.cancelled)?;
                let root = result.term.root();
                Ok(Some(Cursor::closed(Arc::new(result.term), root)))
            }
            NatReductionOutcome::NotReduced { reason, progress } => {
                self.nat_progress.steps = self
                    .nat_progress
                    .steps
                    .saturating_add(progress.numeric_steps);
                self.nat_progress.materialized_limbs = self
                    .nat_progress
                    .materialized_limbs
                    .saturating_add(progress.numeric_materialized_limbs);
                self.nat_progress.reductions = self
                    .nat_progress
                    .reductions
                    .saturating_add(progress.numeric_reductions);
                self.absorb_demanded_nat(progress, at)?;
                if self.delta_mode.is_eager_nat()
                    && let crate::nat_reduce::NatNotReduced::PowExponentAbovePinCap { cap } = reason
                {
                    self.nat_pow_cap = Some(cap);
                }
                Ok(None)
            }
            NatReductionOutcome::Refused {
                refusal: crate::nat_reduce::NatReductionRefusal::Whnf { refusal, .. },
                progress,
            } => {
                self.absorb_demanded_nat(progress, at)?;
                Err(Halt::Refusal(refusal))
            }
            NatReductionOutcome::Inconclusive(stop) => {
                let progress = stop.progress();
                self.control.steps = self
                    .control
                    .steps
                    .saturating_add(progress.steps)
                    .saturating_add(progress.whnf_steps)
                    .saturating_add(progress.numeric_steps);
                self.control.reductions = self
                    .control
                    .reductions
                    .saturating_add(progress.whnf_reductions)
                    .saturating_add(progress.numeric_reductions);
                Err(Halt::Stop(Box::new(WhnfStop::NatReduction {
                    at,
                    stop: Box::new(stop),
                    completed_steps: self.control.steps,
                    completed_reductions: self.control.reductions,
                })))
            }
            NatReductionOutcome::InternalFault(fault) => {
                Err(Halt::Fault(WhnfFault::NatReduction {
                    at,
                    fault: Box::new(fault),
                }))
            }
        }
    }

    fn head_action(&self, current: &Cursor) -> Result<HeadAction, Halt> {
        let node = self.node(current)?;
        match node {
            ExprNode::Metadata { expression, .. } => {
                Self::validate_child(current.root, *expression)?;
                Ok(HeadAction::Metadata(*expression))
            }
            ExprNode::Let { value, body, .. } => {
                Self::validate_child(current.root, *value)?;
                Self::validate_child(current.root, *body)?;
                Ok(HeadAction::Let {
                    value: *value,
                    body: *body,
                })
            }
            ExprNode::Free { name } => Ok(HeadAction::Free(self.context.find_free_binding(name))),
            ExprNode::Constant { .. } => Ok(HeadAction::Constant),
            ExprNode::Apply { .. } => Ok(HeadAction::Apply),
            ExprNode::Projection { expression, .. } => {
                Self::validate_child(current.root, *expression)?;
                Ok(HeadAction::Projection {
                    expression: *expression,
                })
            }
            ExprNode::Bound { .. }
            | ExprNode::Meta { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Lambda { .. }
            | ExprNode::Forall { .. }
            | ExprNode::NatLiteral { .. }
            | ExprNode::StringLiteral(_) => Ok(HeadAction::Stuck),
        }
    }

    /// The result, and whether its term is this module's own copy of a term.
    fn run(mut self, input: WhnfInput<'_>, root: ExprId) -> Result<(WhnfResult, bool), Halt> {
        let prepare_steps = self.control.steps;
        let current = match input {
            // The copy would reproduce this arena node for node (the copy is
            // idempotent: `tests::the_input_copy_reproduces_its_own_output`),
            // and could not stop on its budget, so it is taken as is (bead
            // `fln-checker-associator-time-y8wc`, comment 3170). The step the
            // copy charges first is still charged.
            WhnfInput::CopiedWithinBudget(arena) if root == arena.root() => {
                self.control.step(root.index(), self.cancelled)?;
                Cursor::closed(Arc::clone(arena), root)
            }
            WhnfInput::Copied(arena)
                if root == arena.root()
                    && copy_cannot_stop(arena, self.control.budget.materialization) =>
            {
                self.control.step(root.index(), self.cancelled)?;
                Cursor::closed(Arc::clone(arena), root)
            }
            WhnfInput::CopiedWithinBudget(arena) | WhnfInput::Copied(arena) => {
                self.materialize_term(arena, root, WhnfPhase::Initial)?
            }
            WhnfInput::Compact(term)
                if root == term.root()
                    && term.is_compact()
                    && copy_cannot_stop(term, self.control.budget.materialization) =>
            {
                self.control.step(root.index(), self.cancelled)?;
                Cursor::closed(Arc::new(term.clone()), root)
            }
            WhnfInput::Compact(term) | WhnfInput::Borrowed(term) => {
                self.materialize_term(term, root, WhnfPhase::Initial)?
            }
        };
        self.entry = Some(Arc::clone(&current.arena));
        let (memo, all_bindings) = self.context.source.whnf_memo();
        let use_bindings = !all_bindings.is_empty()
            && (current.arena.contains_free()
                || self.context.source.constants.has_any_free_names());
        let (bindings, bindings_fp, bindings_arc) = if use_bindings {
            (
                all_bindings,
                self.context.source.bindings_fp(),
                self.context.source.existing_shared_free_bindings(),
            )
        } else {
            (&[][..], 0u64, None)
        };
        let (delta_mode, head_nat, budget) = (self.delta_mode, self.head_nat, self.control.budget);
        if let Some(remembered) = memo.recall(
            &current.arena,
            delta_mode,
            head_nat,
            &budget,
            prepare_steps,
            bindings,
            bindings_fp,
            bindings_arc,
        ) {
            return Ok(remembered);
        }
        let input = Arc::clone(&current.arena);
        let source_ctx = self.context.source;
        let (result, nat_progress, copied) = self.normalize(current)?;
        memo.remember(
            input,
            delta_mode,
            head_nat,
            budget.materialization,
            prepare_steps,
            bindings,
            bindings_fp,
            use_bindings.then_some(source_ctx),
            memo::RememberedWhnf {
                result: &result,
                nat_progress,
                copied,
            },
        );
        Ok((result, copied))
    }

    /// Core normalization that avoids cloning or charging materialization when
    /// no input copy was made and the spine stayed unchanged.
    fn run_core_step(
        mut self,
        input: WhnfInput<'_>,
        root: ExprId,
    ) -> Result<WhnfCoreOutcome, Halt> {
        let prepare_steps = self.control.steps;
        let (current, skipped_initial_copy) = match input {
            WhnfInput::CopiedWithinBudget(arena) if root == arena.root() => {
                self.control.step(root.index(), self.cancelled)?;
                (Cursor::closed(Arc::clone(arena), root), true)
            }
            WhnfInput::Copied(arena)
                if root == arena.root()
                    && copy_cannot_stop(arena, self.control.budget.materialization) =>
            {
                self.control.step(root.index(), self.cancelled)?;
                (Cursor::closed(Arc::clone(arena), root), true)
            }
            WhnfInput::CopiedWithinBudget(arena) | WhnfInput::Copied(arena) => (
                self.materialize_term(arena, root, WhnfPhase::Initial)?,
                false,
            ),
            WhnfInput::Compact(term)
                if root == term.root()
                    && term.is_compact()
                    && copy_cannot_stop(term, self.control.budget.materialization) =>
            {
                self.control.step(root.index(), self.cancelled)?;
                (Cursor::closed(Arc::new(term.clone()), root), true)
            }
            WhnfInput::Compact(term) | WhnfInput::Borrowed(term) => (
                self.materialize_term(term, root, WhnfPhase::Initial)?,
                false,
            ),
        };
        self.entry = Some(Arc::clone(&current.arena));
        let (memo, all_bindings) = self.context.source.whnf_memo();
        let use_bindings = !all_bindings.is_empty()
            && (current.arena.contains_free()
                || self.context.source.constants.has_any_free_names());
        let (bindings, bindings_fp, bindings_arc) = if use_bindings {
            (
                all_bindings,
                self.context.source.bindings_fp(),
                self.context.source.existing_shared_free_bindings(),
            )
        } else {
            (&[][..], 0u64, None)
        };
        let (delta_mode, head_nat, budget) = (self.delta_mode, self.head_nat, self.control.budget);
        if let Some((result, copied)) = memo.recall(
            &current.arena,
            delta_mode,
            head_nat,
            &budget,
            prepare_steps,
            bindings,
            bindings_fp,
            bindings_arc,
        ) {
            if skipped_initial_copy && result.reductions == 0 && !result.has_auxiliary_work {
                return Ok(WhnfCoreOutcome::Unchanged {
                    steps: self.control.steps.saturating_add(result.steps),
                    reductions: 0,
                    delta_reductions: 0,
                    has_auxiliary_work: false,
                    string_progress: result.string_progress,
                });
            }
            return Ok(WhnfCoreOutcome::Complete { result, copied });
        }
        let input = Arc::clone(&current.arena);
        let source_ctx = self.context.source;
        let stuck = self.normalize_to_stuck(current)?;
        if skipped_initial_copy && let Some(unchanged) = self.unchanged_input(&stuck)? {
            if !stuck.args.is_empty() {
                self.control.step(stuck.head.root.index(), self.cancelled)?;
            }
            self.control
                .step(unchanged.root().index(), self.cancelled)?;
            return Ok(WhnfCoreOutcome::Unchanged {
                steps: self.control.steps,
                reductions: self
                    .control
                    .reductions
                    .saturating_sub(self.discarded_reductions),
                delta_reductions: self
                    .delta_reductions
                    .saturating_sub(self.discarded_delta_reductions),
                has_auxiliary_work: self.has_auxiliary_work,
                string_progress: self.string_progress,
            });
        }
        let result = self.finish(stuck)?;
        let nat_progress = self.nat_progress;
        let copied = self.copied_result;
        memo.remember(
            input,
            delta_mode,
            head_nat,
            budget.materialization,
            prepare_steps,
            bindings,
            bindings_fp,
            use_bindings.then_some(source_ctx),
            memo::RememberedWhnf {
                result: &result,
                nat_progress,
                copied,
            },
        );
        Ok(WhnfCoreOutcome::Complete { result, copied })
    }

    /// Eager Nat-operand normalization (`DeltaMode::EagerNat`): evaluates
    /// operands in-loop with shared thunks and `NatFrame` arithmetic while
    /// stopping cleanly on `PowExponentAbovePinCap`.
    fn run_eager_nat(
        mut self,
        input: WhnfInput<'_>,
        root: ExprId,
        numeric_budget: NatBudget,
    ) -> Result<WhnfEagerNatOutcome, Halt> {
        let prepare_steps = self.control.steps;
        let current = match input {
            WhnfInput::CopiedWithinBudget(arena) if root == arena.root() => {
                self.control.step(root.index(), self.cancelled)?;
                Cursor::closed(Arc::clone(arena), root)
            }
            WhnfInput::Copied(arena)
                if root == arena.root()
                    && copy_cannot_stop(arena, self.control.budget.materialization) =>
            {
                self.control.step(root.index(), self.cancelled)?;
                Cursor::closed(Arc::clone(arena), root)
            }
            WhnfInput::CopiedWithinBudget(arena) | WhnfInput::Copied(arena) => {
                self.materialize_term(arena, root, WhnfPhase::Initial)?
            }
            WhnfInput::Compact(term)
                if root == term.root()
                    && term.is_compact()
                    && copy_cannot_stop(term, self.control.budget.materialization) =>
            {
                self.control.step(root.index(), self.cancelled)?;
                Cursor::closed(Arc::new(term.clone()), root)
            }
            WhnfInput::Compact(term) | WhnfInput::Borrowed(term) => {
                self.materialize_term(term, root, WhnfPhase::Initial)?
            }
        };
        self.entry = Some(Arc::clone(&current.arena));
        let (memo, all_bindings) = self.context.source.whnf_memo();
        let use_bindings = !all_bindings.is_empty()
            && (current.arena.contains_free()
                || self.context.source.constants.has_any_free_names());
        let (bindings, bindings_fp, bindings_arc) = if use_bindings {
            (
                all_bindings,
                self.context.source.bindings_fp(),
                self.context.source.existing_shared_free_bindings(),
            )
        } else {
            (&[][..], 0u64, None)
        };
        let (delta_mode, head_nat, budget) = (self.delta_mode, self.head_nat, self.control.budget);
        if let Some((result, nat_progress, _)) = memo.recall_eager_nat(
            &current.arena,
            delta_mode,
            head_nat,
            &budget,
            prepare_steps,
            numeric_budget,
            bindings,
            bindings_fp,
            bindings_arc,
        ) {
            return Ok(WhnfEagerNatOutcome::Complete(WhnfEagerNatResult {
                result,
                nat_progress,
            }));
        }
        let input = Arc::clone(&current.arena);
        let source_ctx = self.context.source;
        let stuck = self.normalize_to_stuck(current)?;
        if let Some(cap) = self.nat_pow_cap {
            return Ok(WhnfEagerNatOutcome::PowCap {
                cap,
                steps: self.control.steps,
                reductions: self
                    .control
                    .reductions
                    .saturating_sub(self.discarded_reductions),
                delta_reductions: self
                    .delta_reductions
                    .saturating_sub(self.discarded_delta_reductions),
                nat_progress: self.nat_progress,
            });
        }
        let result = self.finish(stuck)?;
        let nat_progress = self.nat_progress;
        let copied = self.copied_result;
        memo.remember(
            input,
            delta_mode,
            head_nat,
            budget.materialization,
            prepare_steps,
            bindings,
            bindings_fp,
            use_bindings.then_some(source_ctx),
            memo::RememberedWhnf {
                result: &result,
                nat_progress,
                copied,
            },
        );
        Ok(WhnfEagerNatOutcome::Complete(WhnfEagerNatResult {
            result,
            nat_progress,
        }))
    }

    fn normalize(mut self, current: Cursor) -> Result<(WhnfResult, WhnfNatProgress, bool), Halt> {
        let stuck = self.normalize_to_stuck(current)?;
        let result = self.finish(stuck)?;
        Ok((result, self.nat_progress, self.copied_result))
    }

    /// The reduction loop. Out of line so the initial materialization in `run`
    /// executes on a small frame: unoptimized, this loop's frame is about 11 KiB,
    /// and the 64 KiB stack tests reach materialization from inside inference.
    #[inline(never)]
    fn normalize_to_stuck(&mut self, mut current: Cursor) -> Result<Spine, Halt> {
        let mut pending_arguments = VecDeque::<Cursor>::new();
        let mut frames = Vec::new();

        'normalize: loop {
            self.control.step(current.root.index(), self.cancelled)?;
            // A shared cursor evaluated eagerly before resumes from its result;
            // evaluated now, its result is recorded (`ReductionFrame::Update`).
            // Other modes stop short of a weak head normal form, so they
            // neither read nor record one. An eager run unfolds whether or not
            // a String expansion forced it, so a recorded result also discharges
            // that force. Only a term with no pending arguments is evaluated
            // on its own: a function position is reduced within its
            // application, as the pin's `whnf_core` reduces a head without
            // delta. Evaluated alone, `Nat.mod` unfolds to its recursion, and
            // `Nat.mod a b` then never reaches the arithmetic its application
            // is offered.
            if let Some(thunk) = current.thunk.take()
                && self.delta_mode.is_eager()
                && pending_arguments.is_empty()
            {
                // Another term of the same key may already have been evaluated.
                let keyed = match thunk.result.get() {
                    Some(_) => None,
                    None => self
                        .keyed_thunk(&current, &thunk)?
                        .filter(|keyed| !Arc::ptr_eq(keyed, &thunk)),
                };
                let evaluated = thunk
                    .result
                    .get()
                    .or_else(|| keyed.as_ref().and_then(|keyed| keyed.result.get()))
                    .cloned();
                if let Some(value) = evaluated {
                    let _ = thunk.result.set(value.clone());
                    self.force_string_delta = false;
                    let mut arguments = value.args;
                    arguments.append(&mut pending_arguments);
                    pending_arguments = arguments;
                    current = value.head;
                    continue;
                }
                frames.push(ReductionFrame::Update { thunk, keyed });
            }
            match self.head_action(&current)? {
                HeadAction::Metadata(expression) => {
                    self.control
                        .reduction(current.root.index(), self.cancelled)?;
                    current = current.into_child(expression);
                    continue;
                }
                HeadAction::Let { value, body } => {
                    self.control
                        .reduction(current.root.index(), self.cancelled)?;
                    self.control.step(body.index(), self.cancelled)?;
                    let val_cursor = current.child(value).shared();
                    let env = current.env.push_owned(val_cursor);
                    current = Cursor::resolved(current.arena, body, env);
                    continue;
                }
                HeadAction::Free(Some(binding)) => {
                    if !self.unfolded_bindings.insert(binding) {
                        // Reuse after beta or projection is not itself a cycle.
                        self.validate_free_binding_dependencies(binding)?;
                    }
                    self.control
                        .reduction(current.root.index(), self.cancelled)?;
                    let value =
                        self.context
                            .source
                            .free_bindings
                            .get(binding)
                            .ok_or(Halt::Fault(WhnfFault::MissingExpression {
                                input: 0,
                                index: binding,
                            }))?;
                    self.control
                        .step(value.value.root().index(), self.cancelled)?;
                    let result = copy_subterm_with(
                        &value.value,
                        value.value.root(),
                        self.control.budget.materialization,
                        self.cancelled,
                    );
                    let term = self
                        .control
                        .term_halt(WhnfPhase::FreeBinding { index: binding }, result)?;
                    let root = term.root();
                    current = Cursor::closed(Arc::new(term), root);
                    continue;
                }
                HeadAction::Constant => {
                    let forced = self.force_string_delta;
                    let may_unfold = forced
                        || match self.delta_mode {
                            DeltaMode::Eager | DeltaMode::EagerNat(_) => true,
                            DeltaMode::Disabled | DeltaMode::ProjCore => false,
                            DeltaMode::Once => self.delta_reductions == 0,
                            DeltaMode::AbbrevAndProj => {
                                frames.is_empty()
                                    && self.top_delta_unfolds < MAX_ABBREV_CHAIN_DELTAS
                                    && self.constant_is_abbrev(&current)?
                            }
                            DeltaMode::OnceAndProj => {
                                frames.is_empty()
                                    && (self.top_delta_unfolds == 0
                                        || (self.top_delta_unfolds < MAX_ABBREV_CHAIN_DELTAS
                                            && self.constant_is_abbrev(&current)?))
                            }
                        };
                    if self.delta_mode.is_eager()
                        && !std::mem::take(&mut self.skip_nat)
                        && let Some(first) =
                            self.begin_nat(&current, &mut pending_arguments, &mut frames)?
                    {
                        current = first;
                        continue;
                    }
                    if may_unfold {
                        let unfolded = self.unfold_definition(&current)?;
                        if let Some(unfolded) = unfolded {
                            if forced {
                                self.force_string_delta = false;
                            }
                            self.delta_reductions = self.delta_reductions.saturating_add(1);
                            if !forced
                                && frames.is_empty()
                                && matches!(
                                    self.delta_mode,
                                    DeltaMode::AbbrevAndProj | DeltaMode::OnceAndProj
                                )
                            {
                                self.top_delta_unfolds = self.top_delta_unfolds.saturating_add(1);
                            }
                            current = unfolded;
                            continue;
                        }
                    }
                    // A constant with a collected spine that did not delta-unfold
                    // may be a recursor: iota (KR-316) and the K corner
                    // (KR-317) fire regardless of delta mode — a recursor has
                    // no definition body.
                    if let Some(major) = self.quotient_major(&current, pending_arguments.len())? {
                        let next = pending_arguments[major].clone();
                        frames.push(ReductionFrame::Quotient(quotient::QuotientFrame {
                            head: current,
                            arguments: std::mem::take(&mut pending_arguments),
                            major,
                            delta_mode: self.delta_mode,
                            unfolded_bindings: self.unfolded_bindings.clone(),
                            force_string_delta: self.force_string_delta,
                        }));
                        self.delta_mode = self.delta_mode.eager_child();
                        self.force_string_delta = false;
                        current = next;
                        continue;
                    }
                    if !pending_arguments.is_empty() {
                        let step =
                            self.step_recursor_reduction(&current, &mut pending_arguments)?;
                        if let Some(step) = step {
                            match step {
                                RecursorStep::Reduced(reduced) => {
                                    current = reduced.head;
                                    pending_arguments = reduced.args;
                                    continue;
                                }
                                RecursorStep::NormalizeMajor { frame, major } => {
                                    frames.push(ReductionFrame::Recursor(frame));
                                    self.delta_mode = self.delta_mode.eager_child();
                                    self.force_string_delta = false;
                                    current = major;
                                    continue;
                                }
                            }
                        }
                    }
                }
                HeadAction::Apply => {
                    current = self.peel_application_into(current, &mut pending_arguments)?;
                    continue;
                }
                HeadAction::Projection { expression } => {
                    let proj_core = if matches!(
                        self.delta_mode,
                        DeltaMode::ProjCore | DeltaMode::AbbrevAndProj | DeltaMode::OnceAndProj
                    ) {
                        let saved = Box::new(ProjCoreState {
                            delta_mode: self.delta_mode,
                            unfolded_bindings: self.unfolded_bindings.clone(),
                            force_string_delta: self.force_string_delta,
                            progress: ProgressMark {
                                reductions: self.control.reductions,
                                delta_reductions: self.delta_reductions,
                                discarded_reductions: self.discarded_reductions,
                                discarded_delta_reductions: self.discarded_delta_reductions,
                            },
                        });
                        self.delta_mode = DeltaMode::Eager;
                        self.force_string_delta = false;
                        Some(saved)
                    } else {
                        None
                    };
                    frames.push(ReductionFrame::Projection(ProjectionFrame {
                        projection: current.clone(),
                        outer_arguments: std::mem::take(&mut pending_arguments),
                        proj_core,
                    }));
                    current = current.child(expression).shared();
                    continue;
                }
                HeadAction::Stuck => {
                    let expanded = {
                        let value = match self.node(&current)? {
                            ExprNode::StringLiteral(value) => Some(value.as_str()),
                            _ => None,
                        };
                        match (value, frames.last()) {
                            (Some(value), Some(ReductionFrame::Projection(frame)))
                                if self.projection_requests_string(frame)? =>
                            {
                                Some(self.expand_string(value, current.root.index())?)
                            }
                            _ => None,
                        }
                    };
                    if let Some(expanded) = expanded {
                        current = expanded;
                        self.force_string_delta = true;
                        continue;
                    }
                }
                HeadAction::Free(None) => {}
            }

            if !pending_arguments.is_empty()
                && matches!(self.node(&current)?, ExprNode::Lambda { .. })
            {
                self.control
                    .reduction(current.root.index(), self.cancelled)?;
                while let Some(argument) = pending_arguments.pop_front() {
                    let body = match self.node(&current)? {
                        ExprNode::Lambda { body, .. } => *body,
                        _ => {
                            pending_arguments.push_front(argument);
                            break;
                        }
                    };
                    Self::validate_child(current.root, body)?;
                    self.control.step(body.index(), self.cancelled)?;
                    let env = current.env.push_owned(argument);
                    current = Cursor::resolved(current.arena, body, env);
                }
                continue 'normalize;
            }

            // `current` applied to the pending arguments is stuck. It stays a
            // spine for the frame that demanded it; only a term that cannot be
            // taken apart is built.
            let stuck = Spine {
                head: current,
                args: std::mem::take(&mut pending_arguments),
            };
            let resumed = self.resume(stuck, &mut frames)?;
            match resumed {
                Resumed::Continue(next) => {
                    current = next.head;
                    pending_arguments = next.args;
                }
                Resumed::Stuck(stuck) => {
                    return Ok(stuck);
                }
            }
        }
    }

    /// Hand a stuck term to the frames that demanded it, innermost first. A
    /// frame that reduces continues normalization; otherwise the term is stuck
    /// for good. Out of line, as `normalize` is, to keep that loop's frame small.
    #[inline(never)]
    fn resume(
        &mut self,
        mut stuck: Spine,
        frames: &mut Vec<ReductionFrame>,
    ) -> Result<Resumed, Halt> {
        while let Some(frame) = frames.pop() {
            let mut frame = match frame {
                ReductionFrame::Update { thunk, keyed } => {
                    let _ = thunk.result.set(stuck.clone());
                    if let Some(keyed) = keyed {
                        let _ = keyed.result.set(stuck.clone());
                    }
                    continue;
                }
                ReductionFrame::Nat(mut frame) => {
                    self.delta_mode = frame.delta_mode;
                    self.unfolded_bindings = frame.unfolded_bindings.clone();
                    self.force_string_delta = frame.force_string_delta;
                    let value = if stuck.args.is_empty() {
                        crate::nat_reduce::natural_of(self.node(&stuck.head)?).map_err(|()| {
                            Halt::Fault(WhnfFault::NonCanonicalNatLiteral {
                                at: stuck.head.root.index(),
                            })
                        })?
                    } else {
                        None
                    };
                    if let Some(value) = value {
                        frame.values.push(value);
                        let arity = usize::from(frame.operation.arity());
                        if frame.values.len() < arity {
                            let next = frame.arguments[frame.values.len()].clone();
                            self.delta_mode = self.delta_mode.eager_child();
                            self.force_string_delta = false;
                            frames.push(ReductionFrame::Nat(frame));
                            return Ok(Resumed::Continue(Spine {
                                head: next,
                                args: VecDeque::new(),
                            }));
                        }
                        if let Some(result) = self.execute_nat(&frame)? {
                            self.force_string_delta = false;
                            self.delta_reductions = self.delta_reductions.saturating_add(1);
                            let args = frame.arguments.split_off(arity);
                            return Ok(Resumed::Continue(Spine { head: result, args }));
                        }
                        if self.nat_pow_cap.is_some() {
                            frames.clear();
                            return Ok(Resumed::Stuck(Spine {
                                head: frame.head,
                                args: frame.arguments,
                            }));
                        }
                    }
                    // Declined, as when the pin's `reduce_nat` returns none:
                    // the operation unfolds, on the arguments it was given.
                    self.skip_nat = true;
                    self.has_auxiliary_work = true;
                    return Ok(Resumed::Continue(Spine {
                        head: frame.head,
                        args: frame.arguments,
                    }));
                }
                ReductionFrame::Projection(frame) => frame,
                ReductionFrame::Quotient(mut frame) => {
                    self.delta_mode = frame.delta_mode;
                    self.unfolded_bindings = frame.unfolded_bindings;
                    self.force_string_delta = frame.force_string_delta;
                    // Inspect `stuck` directly before ever materializing a spine:
                    // when a quotient major reduces to `Quot.mk α r rep`, extracting
                    // `stuck.args[2]` directly avoids copying the entire `rep`
                    // arena AND preserves every `Thunk` inside `rep` for sharing
                    // across repeated `Quot.lift` evaluations (e.g. `Finset`/`Multiset`
                    // under `decide +kernel`).
                    if let Some(representative) =
                        self.quotient_representative_spine(&frame.head, &stuck)?
                    {
                        self.control
                            .reduction(frame.head.root.index(), self.cancelled)?;
                        let function = frame.arguments[3].clone();
                        let mut args = frame.arguments.split_off(frame.major + 1);
                        args.push_front(representative);
                        return Ok(Resumed::Continue(Spine {
                            head: function,
                            args,
                        }));
                    }
                    // A major whose normal form is the major exactly is that
                    // cursor: reuse it instead of rebuilding it, charging the
                    // step the rebuild would (one to compose its spine, if it has
                    // arguments), as a projection's unchanged structure is
                    // reused below. Rebuilt, it put a fresh arena into the
                    // eliminator's arguments, so even a quotient that reduced
                    // nothing was copied twice, the major and then the whole
                    // application: 224.7 s of the checker's time on
                    // `LinearMap.rTensor_tensor` (bead
                    // `fln-checker-associator-time-y8wc`, comment 3156).
                    let original = &frame.arguments[frame.major];
                    let major = if original.env.is_empty()
                        && Self::spine_is(&stuck, &original.arena, original.root)?
                    {
                        if !stuck.args.is_empty() {
                            self.control.step(stuck.head.root.index(), self.cancelled)?;
                        }
                        original.clone()
                    } else {
                        self.build_spine(stuck)?
                    };
                    // Preserve progress within a blocked major, but do not
                    // re-enter the same unchanged eliminator in a loop.
                    frame.arguments[frame.major] = major;
                    stuck = Spine {
                        head: frame.head,
                        args: frame.arguments,
                    };
                    continue;
                }
                ReductionFrame::Recursor(mut frame) => {
                    if !frame.expanded_string_major
                        && stuck.args.is_empty()
                        && let ExprNode::StringLiteral(value) = self.node(&stuck.head)?
                    {
                        // KR-314 (inductive.h): normalize the constructor
                        // expansion before ordinary iota. Resuming this frame
                        // also covers literals exposed by beta, zeta, or a
                        // shared thunk, without recursing on the host stack.
                        let major = self.expand_string(value, stuck.head.root.index())?;
                        frame.expanded_string_major = true;
                        frames.push(ReductionFrame::Recursor(frame));
                        self.delta_mode = self.delta_mode.eager_child();
                        self.force_string_delta = false;
                        return Ok(Resumed::Continue(Spine {
                            head: major,
                            args: VecDeque::new(),
                        }));
                    }
                    self.delta_mode = frame.delta_mode;
                    self.unfolded_bindings = frame.unfolded_bindings;
                    self.force_string_delta = frame.force_string_delta;

                    let reduced_major = self.reduce_demanded_nat_spine(stuck)?;
                    if let Some(reduced) = self.apply_recursor_rule(
                        &frame.metadata,
                        &frame.level_parameters,
                        &frame.head,
                        &frame.levels,
                        &frame.arguments,
                        frame.major_index,
                        &reduced_major,
                        frame.prefix,
                    )? {
                        return Ok(Resumed::Continue(reduced));
                    }
                    let want_k_gate =
                        !frame.expanded_string_major && frame.metadata.k() && !frame.k_gate_checked;
                    let want_struct_eta = !want_k_gate
                        && !frame.expanded_string_major
                        && self.recursor_major_may_be_structure(
                            &frame.recursor_type,
                            frame.major_index,
                        );
                    if want_k_gate || want_struct_eta {
                        // The K and structure-eta conversions read the major as
                        // one term, from the spine. Reuse the original cursor when
                        // the normalized major stayed syntactically identical.
                        let original = &frame.arguments[frame.major_index];
                        let reduced_major_cursor = if original.env.is_empty()
                            && Self::spine_is(&reduced_major, &original.arena, original.root)?
                        {
                            if !reduced_major.args.is_empty() {
                                self.control
                                    .step(reduced_major.head.root.index(), self.cancelled)?;
                            }
                            original.clone()
                        } else {
                            self.build_spine(reduced_major)?
                        };
                        let original_major = std::mem::replace(
                            &mut frame.arguments[frame.major_index],
                            reduced_major_cursor,
                        );

                        let alt_major = if want_k_gate {
                            self.recursor_major_to_nullary_constructor(
                                &frame.level_parameters,
                                &frame.recursor_type,
                                &frame.head,
                                &frame.levels,
                                &frame.arguments,
                                frame.major_index,
                                frame.parameter_count,
                            )?
                        } else {
                            self.recursor_major_to_structure_constructor(
                                &frame.level_parameters,
                                &frame.recursor_type,
                                &frame.head,
                                &frame.levels,
                                &frame.arguments,
                                frame.major_index,
                            )?
                        };

                        if let Some(alt_major) = alt_major {
                            let (head, args) = self.peel_application(&alt_major)?;
                            if let Some(reduced) = self.apply_recursor_rule(
                                &frame.metadata,
                                &frame.level_parameters,
                                &frame.head,
                                &frame.levels,
                                &frame.arguments,
                                frame.major_index,
                                &Spine { head, args },
                                frame.prefix,
                            )? {
                                return Ok(Resumed::Continue(reduced));
                            }
                        }

                        frame.arguments[frame.major_index] = original_major;
                    }

                    // No rule fires: the application is stuck, and it is
                    // returned with the major it had, as the pin's
                    // `whnf_core` returns `e` when `reduce_recursor`
                    // fails. The normalized major is not kept in the
                    // result: it can be far larger than the major it came
                    // from (`Int32.toBitVec_div` grew 179 nodes into
                    // 74,901 in one whnf), and every later comparison paid
                    // for it. Work that needs the major normalizes it
                    // again, as at the pin. The reductions spent on the
                    // major changed nothing in the result, so they are not
                    // reported as progress (the budget still counts them):
                    // callers read a nonzero count as change, and would
                    // resubmit the same term forever.
                    let mark = frame.progress;
                    self.discarded_reductions = mark
                        .discarded_reductions
                        .saturating_add(self.control.reductions.saturating_sub(mark.reductions));
                    self.discarded_delta_reductions =
                        mark.discarded_delta_reductions.saturating_add(
                            self.delta_reductions.saturating_sub(mark.delta_reductions),
                        );
                    stuck = Spine {
                        head: frame.head,
                        args: frame.arguments,
                    };
                    continue;
                }
            };
            let proj_core = frame.proj_core.take();
            if let Some(ref saved) = proj_core {
                self.delta_mode = saved.delta_mode;
                self.unfolded_bindings = saved.unfolded_bindings.clone();
                self.force_string_delta = saved.force_string_delta;
            }
            if let Some(field) = self.projection_field(&frame, &stuck)? {
                self.control
                    .reduction(frame.projection.root.index(), self.cancelled)?;
                return Ok(Resumed::Continue(Spine {
                    head: field,
                    args: frame.outer_arguments,
                }));
            }
            if let Some(saved) = proj_core
                && !self.stuck_reaches_k_recursor(&stuck)?
            {
                // Pin `whnf_core(e, false, false)` (`type_checker.cpp:459`):
                // a projection whose eagerly normalized scrutinee did not
                // reach a constructor returns the original projection
                // unchanged and discards the fruitless reductions from progress
                // (except when it exposed a stuck K-recursor whose KR-317 gate
                // requires typed proof irrelevance in `Probe::run`).
                let mark = saved.progress;
                self.discarded_reductions = mark
                    .discarded_reductions
                    .saturating_add(self.control.reductions.saturating_sub(mark.reductions));
                self.discarded_delta_reductions = mark
                    .discarded_delta_reductions
                    .saturating_add(self.delta_reductions.saturating_sub(mark.delta_reductions));
                stuck = Spine {
                    head: frame.projection,
                    args: frame.outer_arguments,
                };
                continue;
            }
            // A projection whose structure stayed exactly as written is that
            // projection: reuse its node instead of rebuilding it, charging the
            // steps the rebuild would (one to compose the structure's spine, if
            // it has arguments, and one to compose the projection).
            if frame.projection.env.is_empty()
                && let Some(ExprNode::Projection { expression, .. }) =
                    frame.projection.arena.node(frame.projection.root)
                && Self::spine_is(&stuck, &frame.projection.arena, *expression)?
            {
                if !stuck.args.is_empty() {
                    self.control.step(stuck.head.root.index(), self.cancelled)?;
                }
                self.control
                    .step(frame.projection.root.index(), self.cancelled)?;
                stuck = Spine {
                    head: frame.projection,
                    args: frame.outer_arguments,
                };
                continue;
            }
            let expression = self.build_spine(stuck)?;
            stuck = Spine {
                head: self.compose_projection(&frame.projection, &expression)?,
                args: frame.outer_arguments,
            };
        }
        Ok(Resumed::Stuck(stuck))
    }

    /// The weak head normal form, built as one arena.
    #[inline(never)]
    fn finish(&mut self, stuck: Spine) -> Result<WhnfResult, Halt> {
        let term = match self.unchanged_input(&stuck)? {
            Some(input) => {
                // The rebuild would charge one step to compose the spine, if it
                // has arguments, and one to copy it out.
                if !stuck.args.is_empty() {
                    self.control.step(stuck.head.root.index(), self.cancelled)?;
                }
                self.control.step(input.root().index(), self.cancelled)?;
                // The input is the input copy's output, or a copied term taken
                // as is because it is one.
                self.copied_result = true;
                WireExpr::clone(&input)
            }
            None => {
                if !stuck.args.is_empty() {
                    // `compose_application` already constructs a compact, closed,
                    // materialization-budgeted arena with `current.root == current.arena.root()`;
                    // skip the redundant `copy_subterm_with` pass while keeping the
                    // exact step charge.
                    let current = self.compose_application(&stuck.head, &stuck.args)?;
                    self.control.step(current.root.index(), self.cancelled)?;
                    self.copied_result = true;
                    WireExpr::clone(&current.arena)
                } else if stuck.head.env.is_empty() {
                    self.copied_result = true;
                    self.materialize_wire(&stuck.head.arena, stuck.head.root, WhnfPhase::Final)?
                } else {
                    self.close(&stuck.head, WhnfPhase::Final)?
                }
            }
        };
        Ok(WhnfResult {
            term,
            steps: self.control.steps,
            reductions: self
                .control
                .reductions
                .saturating_sub(self.discarded_reductions),
            delta_reductions: self
                .delta_reductions
                .saturating_sub(self.discarded_delta_reductions),
            has_auxiliary_work: self.has_auxiliary_work,
            string_progress: self.string_progress,
        })
    }
}

/// What the frames make of a stuck term.
enum Resumed {
    /// A frame reduced: normalize this next.
    Continue(Spine),
    /// Every frame is done and the term is stuck.
    Stuck(Spine),
}

enum ComposeHalt {
    Stop(TermStop),
    Fault(WhnfFault),
}

struct Materialization<'c> {
    budget: TermBudget,
    steps: u64,
    output_units: u64,
    polls: u64,
    cancelled: &'c mut dyn FnMut() -> bool,
}

impl<'c> Materialization<'c> {
    fn new(budget: TermBudget, cancelled: &'c mut dyn FnMut() -> bool) -> Materialization<'c> {
        Materialization {
            budget,
            steps: 0,
            output_units: 0,
            polls: 0,
            cancelled,
        }
    }

    fn poll(&mut self, at: usize) -> Result<(), ComposeHalt> {
        self.polls = self.polls.saturating_add(1);
        if (self.cancelled)() {
            return Err(ComposeHalt::Stop(TermStop::Cancelled {
                at,
                polls: self.polls,
                completed_steps: self.steps,
            }));
        }
        Ok(())
    }

    fn step(&mut self, at: usize) -> Result<(), ComposeHalt> {
        self.poll(at)?;
        let observed = self.steps.saturating_add(1);
        if observed > self.budget.max_steps {
            return Err(ComposeHalt::Stop(TermStop::Resource {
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

    fn output(&mut self, units: u64, at: usize) -> Result<(), ComposeHalt> {
        self.poll(at)?;
        let observed = self.output_units.saturating_add(units);
        if observed > self.budget.max_output_units {
            return Err(ComposeHalt::Stop(TermStop::Resource {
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

    fn admit_arena_node(&self, observed: u64, at: usize) -> Result<(), ComposeHalt> {
        let allowed = self.budget.max_arena_nodes.min(u64::from(u32::MAX));
        if observed > allowed {
            return Err(ComposeHalt::Stop(TermStop::Resource {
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

const DENSE_SOURCE_MAX_NODES: usize = 512;

/// Per-source node/level translation table: dense `Vec` for small arenas,
/// sparse `FastHashMap` for large arenas so copying a small subterm from a
/// large proof arena never allocates and zeroes hundreds of kilobytes.
trait CompactSlot: Copy {
    fn to_raw(self) -> Option<u32>;
    fn from_raw(raw: u32) -> Option<Self>;
}

impl CompactSlot for ExprId {
    #[inline]
    fn to_raw(self) -> Option<u32> {
        let idx = self.index();
        (idx < u32::MAX as usize).then_some(idx as u32)
    }

    #[inline]
    fn from_raw(raw: u32) -> Option<Self> {
        (raw != u32::MAX)
            .then(|| ExprId::from_index(raw as usize))
            .flatten()
    }
}

impl CompactSlot for LevelId {
    #[inline]
    fn to_raw(self) -> Option<u32> {
        let idx = self.index();
        (idx < u32::MAX as usize).then_some(idx as u32)
    }

    #[inline]
    fn from_raw(raw: u32) -> Option<Self> {
        (raw != u32::MAX)
            .then(|| LevelId::from_index(raw as usize))
            .flatten()
    }
}

impl CompactSlot for u32 {
    #[inline]
    fn to_raw(self) -> Option<u32> {
        (self != u32::MAX).then_some(self)
    }

    #[inline]
    fn from_raw(raw: u32) -> Option<Self> {
        (raw != u32::MAX).then_some(raw)
    }
}

enum SlotMap<T: CompactSlot> {
    Dense(Vec<u32>),
    Sparse(FastHashMap<usize, T>),
}

impl<T: CompactSlot> SlotMap<T> {
    fn for_len(len: usize) -> Self {
        if len <= DENSE_SOURCE_MAX_NODES {
            Self::Dense(Vec::new())
        } else {
            Self::Sparse(FastHashMap::default())
        }
    }

    #[inline]
    fn ensure_dense(&mut self, max_index: usize) {
        if let Self::Dense(slots) = self {
            let needed = max_index.saturating_add(1);
            if slots.len() < needed {
                slots.resize(needed, u32::MAX);
            }
        }
    }

    #[inline]
    fn get(&self, index: usize) -> Option<T> {
        match self {
            Self::Dense(slots) => slots.get(index).copied().and_then(T::from_raw),
            Self::Sparse(map) => map.get(&index).copied(),
        }
    }

    #[inline]
    fn insert(&mut self, index: usize, value: T) {
        match self {
            Self::Dense(slots) => {
                if let Some(raw) = value.to_raw() {
                    if index >= slots.len() {
                        slots.resize(index.saturating_add(1), u32::MAX);
                    }
                    slots[index] = raw;
                } else {
                    let mut map = FastHashMap::default();
                    for (i, &r) in slots.iter().enumerate() {
                        if let Some(v) = T::from_raw(r) {
                            map.insert(i, v);
                        }
                    }
                    map.insert(index, value);
                    *self = Self::Sparse(map);
                }
            }
            Self::Sparse(map) => {
                map.insert(index, value);
            }
        }
    }
}

struct Composer<'c> {
    control: Materialization<'c>,
    phase: WhnfPhase,
    outer_steps: u64,
    outer_reductions: u64,
    levels: Vec<LevelNode>,
    expressions: Vec<ExprNode>,
    emitted_owned_units: u64,
    sources: Vec<SourceCopy>,
    /// `sources` by arena address.
    source_lookup: FastHashMap<usize, usize>,
    /// Environment copies, shared by every cursor this composer copies: one
    /// closure reached from two arguments is copied once.
    open_contexts: OpenContexts,
    open_memo: FastHashMap<OpenKey, ExprId>,
    open_work: Vec<OpenWork>,
    plain_work: Vec<(ExprId, bool)>,
    level_work: Vec<(LevelId, bool)>,
    loose_work: Vec<(ExprId, bool)>,
    enable_sharing: bool,
    record_sharing: bool,
    shared_levels: sharing::Interned,
    shared_expressions: sharing::Interned,
}

struct SourceCopy {
    arena: Arc<WireExpr>,
    levels: SlotMap<LevelId>,
    expressions: SlotMap<ExprId>,
    /// Loose bound-variable range of each node reached by an environment copy:
    /// a node below that many binders is closed there, so its copy is the plain
    /// one whatever the environment. Lazily allocated only when an open closure
    /// queries this source.
    loose: Option<SlotMap<u32>>,
}

/// One node of an environment copy: `node` of `context`'s arena, at `depth`
/// binders inside the copied term, which sits under `shift` further binders.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct OpenKey {
    context: usize,
    node: usize,
    depth: u32,
    shift: u32,
}

enum OpenWork {
    Visit(OpenKey),
    Build(OpenKey),
    /// `key` is a bound variable whose value's copy is `value`.
    Alias {
        key: OpenKey,
        value: OpenKey,
    },
}

/// The (source, environment) pairs an environment copy has met. Each entry
/// holds its environment, so an environment's identity stays unique while the
/// copy runs.
#[derive(Default)]
struct OpenContexts {
    list: Vec<(usize, Env)>,
    lookup: FastHashMap<(usize, usize), usize>,
}

impl OpenContexts {
    fn of(&mut self, source: usize, env: &Env) -> usize {
        let list = &mut self.list;
        *self
            .lookup
            .entry((source, env.identity()))
            .or_insert_with(|| {
                list.push((source, env.clone()));
                list.len() - 1
            })
    }
}

/// The children of a node, each with the binders it sits under.
fn expression_children(node: &ExprNode) -> [Option<(ExprId, u32)>; 3] {
    match node {
        ExprNode::Apply { function, argument } => {
            [Some((*function, 0)), Some((*argument, 0)), None]
        }
        ExprNode::Lambda {
            binder_type, body, ..
        }
        | ExprNode::Forall {
            binder_type, body, ..
        } => [Some((*binder_type, 0)), Some((*body, 1)), None],
        ExprNode::Let {
            type_, value, body, ..
        } => [Some((*type_, 0)), Some((*value, 0)), Some((*body, 1))],
        ExprNode::Metadata { expression, .. } | ExprNode::Projection { expression, .. } => {
            [Some((*expression, 0)), None, None]
        }
        ExprNode::Bound { .. }
        | ExprNode::Free { .. }
        | ExprNode::Meta { .. }
        | ExprNode::Sort { .. }
        | ExprNode::Constant { .. }
        | ExprNode::NatLiteral { .. }
        | ExprNode::StringLiteral(_) => [None, None, None],
    }
}

impl<'c> Composer<'c> {
    fn new(
        budget: TermBudget,
        phase: WhnfPhase,
        outer_steps: u64,
        outer_reductions: u64,
        cancelled: &'c mut dyn FnMut() -> bool,
    ) -> Composer<'c> {
        Composer {
            control: Materialization::new(budget, cancelled),
            phase,
            outer_steps,
            outer_reductions,
            levels: Vec::new(),
            expressions: Vec::new(),
            emitted_owned_units: 0,
            sources: Vec::new(),
            source_lookup: FastHashMap::default(),
            open_contexts: OpenContexts::default(),
            open_memo: FastHashMap::default(),
            open_work: Vec::new(),
            plain_work: Vec::new(),
            level_work: Vec::new(),
            loose_work: Vec::new(),
            enable_sharing: true,
            record_sharing: true,
            shared_levels: sharing::Interned::default(),
            shared_expressions: sharing::Interned::default(),
        }
    }

    fn with_sharing(mut self, enable_sharing: bool) -> Self {
        self.enable_sharing = enable_sharing;
        self.record_sharing = enable_sharing;
        self
    }

    fn prior_level(
        mapping: &SlotMap<LevelId>,
        input: usize,
        parent: usize,
        child: LevelId,
    ) -> Result<LevelId, ComposeHalt> {
        if child.index() >= parent {
            return Err(ComposeHalt::Fault(WhnfFault::NonBackwardLevelReference {
                input,
                parent,
                child: child.index(),
            }));
        }
        mapping
            .get(child.index())
            .ok_or(ComposeHalt::Fault(WhnfFault::MissingLevel {
                input,
                index: child.index(),
            }))
    }

    fn prior_expression(
        mapping: &SlotMap<ExprId>,
        input: usize,
        parent: usize,
        child: ExprId,
    ) -> Result<ExprId, ComposeHalt> {
        if child.index() >= parent {
            return Err(ComposeHalt::Fault(
                WhnfFault::NonBackwardExpressionReference {
                    input,
                    parent,
                    child: child.index(),
                },
            ));
        }
        mapping
            .get(child.index())
            .ok_or(ComposeHalt::Fault(WhnfFault::MissingExpression {
                input,
                index: child.index(),
            }))
    }

    fn push_level(
        &mut self,
        node: LevelNode,
        at: usize,
        source: usize,
    ) -> Result<LevelId, ComposeHalt> {
        let hash = if self.enable_sharing {
            let can_find = !self.shared_levels.is_empty();
            if can_find || self.record_sharing {
                let hash = sharing::fingerprint(&node);
                if can_find
                    && let Some(id) = self
                        .shared_levels
                        .find(hash, &node, &self.levels, source)
                        .and_then(LevelId::from_index)
                {
                    return Ok(id);
                }
                self.record_sharing.then_some(hash)
            } else {
                None
            }
        } else {
            None
        };
        let observed = usize_units(self.levels.len()).saturating_add(1);
        self.control.admit_arena_node(observed, at)?;
        let id = LevelId::from_index(self.levels.len()).ok_or(ComposeHalt::Stop(
            TermStop::Resource {
                limit: TermLimit::ArenaNodes,
                allowed: u64::from(u32::MAX),
                observed,
                at,
                completed_steps: self.control.steps,
            },
        ))?;
        self.emitted_owned_units = self
            .emitted_owned_units
            .saturating_add(level_owned_units(&node));
        self.levels.push(node);
        if let Some(hash) = hash {
            self.shared_levels.record(hash, id.index(), source);
        }
        Ok(id)
    }

    fn push_expression(&mut self, node: ExprNode, units: u64, at: usize) -> Result<ExprId, Halt> {
        self.control.step(at).map_err(|halt| self.map_halt(halt))?;
        self.control
            .output(units, at)
            .map_err(|halt| self.map_halt(halt))?;
        self.push_expression_charged(node, units, at, None)
            .map_err(|halt| self.map_halt(halt))
    }

    fn push_expression_charged(
        &mut self,
        node: ExprNode,
        units: u64,
        at: usize,
        source: Option<usize>,
    ) -> Result<ExprId, ComposeHalt> {
        // Child IDs and universe IDs have already been mapped into this output
        // arena. Equality here is exact syntax equality, including every name,
        // binder style and metadata value; it is not a conversion judgment.
        // The payload was charged before cloning, even on a sharing hit.
        let hash = if self.enable_sharing {
            if let Some(source_id) = source {
                let can_find = !self.shared_expressions.is_empty();
                if can_find || self.record_sharing {
                    let hash = sharing::fingerprint(&node);
                    if can_find
                        && let Some(id) = self
                            .shared_expressions
                            .find(hash, &node, &self.expressions, source_id)
                            .and_then(ExprId::from_index)
                    {
                        return Ok(id);
                    }
                    self.record_sharing.then_some((hash, source_id))
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        };
        let observed = usize_units(self.expressions.len()).saturating_add(1);
        self.control.admit_arena_node(observed, at)?;
        let id = ExprId::from_index(self.expressions.len()).ok_or(ComposeHalt::Stop(
            TermStop::Resource {
                limit: TermLimit::ArenaNodes,
                allowed: u64::from(u32::MAX),
                observed,
                at,
                completed_steps: self.control.steps,
            },
        ))?;
        self.emitted_owned_units = self.emitted_owned_units.saturating_add(units);
        self.expressions.push(node);
        if let Some((hash, source_id)) = hash {
            self.shared_expressions.record(hash, id.index(), source_id);
        }
        Ok(id)
    }

    fn source_index(&mut self, arena: &Arc<WireExpr>) -> usize {
        // Every source is held in `sources`, so its address stays unique here.
        let address = Arc::as_ptr(arena).addr();
        if self.sources.len() <= 8 {
            for (index, existing) in self.sources.iter().enumerate() {
                if Arc::as_ptr(&existing.arena).addr() == address {
                    return index;
                }
            }
            let index = self.sources.len();
            self.sources.push(SourceCopy {
                arena: Arc::clone(arena),
                levels: SlotMap::for_len(arena.levels().len()),
                expressions: SlotMap::for_len(arena.nodes().len()),
                loose: None,
            });
            if self.sources.len() > 8 {
                for (i, existing) in self.sources.iter().enumerate() {
                    self.source_lookup
                        .insert(Arc::as_ptr(&existing.arena).addr(), i);
                }
            }
            return index;
        }
        if let Some(index) = self.source_lookup.get(&address) {
            return *index;
        }
        let index = self.sources.len();
        self.sources.push(SourceCopy {
            arena: Arc::clone(arena),
            levels: SlotMap::for_len(arena.levels().len()),
            expressions: SlotMap::for_len(arena.nodes().len()),
            loose: None,
        });
        self.source_lookup.insert(address, index);
        index
    }

    /// The loose bound-variable range of `root` in `source`: the least number
    /// of binders under which it is closed.
    fn loose_range(&mut self, source: usize, root: ExprId, input: usize) -> Result<u32, Halt> {
        if let Some(range) = self.sources[source]
            .loose
            .as_ref()
            .and_then(|loose| loose.get(root.index()))
        {
            return Ok(range);
        }
        let arena = Arc::clone(&self.sources[source].arena);
        if self.sources[source].loose.is_none() {
            self.sources[source].loose = Some(SlotMap::for_len(arena.nodes().len()));
        }
        let mut work = std::mem::take(&mut self.loose_work);
        work.clear();
        work.push((root, false));
        let loop_res: Result<(), Halt> = (|| {
            while let Some((id, built)) = work.pop() {
                let index = id.index();
                if self.sources[source]
                    .loose
                    .as_ref()
                    .is_some_and(|loose| loose.get(index).is_some())
                {
                    continue;
                }
                let node = arena
                    .node(id)
                    .ok_or(Halt::Fault(WhnfFault::MissingExpression { input, index }))?;
                let children = expression_children(node);
                if !built {
                    self.control
                        .step(index)
                        .map_err(|halt| self.map_halt(halt))?;
                    work.push((id, true));
                    for (child, _) in children.into_iter().flatten() {
                        if child.index() >= index {
                            return Err(Halt::Fault(WhnfFault::NonBackwardExpressionReference {
                                input,
                                parent: index,
                                child: child.index(),
                            }));
                        }
                        work.push((child, false));
                    }
                    continue;
                }
                let mut range = match node {
                    ExprNode::Bound { index } => index.saturating_add(1),
                    _ => 0,
                };
                if let Some(loose) = self.sources[source].loose.as_ref() {
                    for (child, binders) in children.into_iter().flatten() {
                        let child_range = loose.get(child.index()).unwrap_or(0);
                        range = range.max(child_range.saturating_sub(binders));
                    }
                }
                if let Some(loose) = self.sources[source].loose.as_mut() {
                    loose.insert(index, range);
                }
            }
            Ok(())
        })();
        work.clear();
        self.loose_work = work;
        loop_res?;
        Ok(self.sources[source]
            .loose
            .as_ref()
            .and_then(|loose| loose.get(root.index()))
            .unwrap_or(0))
    }

    /// Copy a cursor's term with its environment substituted. A loose index
    /// bound by the environment becomes a copy of its value, lifted over the
    /// binders it now sits under; a loose index past the environment becomes
    /// the run's own index, below the environment. Work is iterative: values
    /// nest through their own environments as deeply as a computation ran.
    fn copy_open(&mut self, cursor: &Cursor, input: usize) -> Result<ExprId, Halt> {
        let mut contexts = std::mem::take(&mut self.open_contexts);
        let mut memo = std::mem::take(&mut self.open_memo);
        let mut work = std::mem::take(&mut self.open_work);
        work.clear();
        let copied = self.copy_open_with(cursor, input, &mut contexts, &mut memo, &mut work);
        work.clear();
        self.open_work = work;
        self.open_contexts = contexts;
        self.open_memo = memo;
        copied
    }

    fn copy_open_with(
        &mut self,
        cursor: &Cursor,
        input: usize,
        contexts: &mut OpenContexts,
        memo: &mut FastHashMap<OpenKey, ExprId>,
        work: &mut Vec<OpenWork>,
    ) -> Result<ExprId, Halt> {
        let root = OpenKey {
            context: contexts.of(self.source_index(&cursor.arena), &cursor.env),
            node: cursor.root.index(),
            depth: 0,
            shift: 0,
        };
        work.push(OpenWork::Visit(root));
        while let Some(item) = work.pop() {
            match item {
                OpenWork::Visit(key) => {
                    if memo.contains_key(&key) {
                        continue;
                    }
                    let source = contexts.list[key.context].0;
                    let id = ExprId::from_index(key.node).ok_or(Halt::Fault(
                        WhnfFault::MissingExpression {
                            input,
                            index: key.node,
                        },
                    ))?;
                    if self.loose_range(source, id, input)? <= key.depth {
                        // Closed where it sits: the plain copy, shared by every
                        // environment and depth that reaches it.
                        let copied = self.copy_plain_indexed(source, id, input)?;
                        memo.insert(key, copied);
                        continue;
                    }
                    self.control
                        .step(key.node)
                        .map_err(|halt| self.map_halt(halt))?;
                    let node = self.sources[source].arena.node(id).ok_or(Halt::Fault(
                        WhnfFault::MissingExpression {
                            input,
                            index: key.node,
                        },
                    ))?;
                    if let ExprNode::Bound { index } = node {
                        let index = *index;
                        // Not closed here, so the index reaches past `depth`.
                        let outer = index.saturating_sub(key.depth);
                        let env_len = contexts.list[key.context].1.len();
                        let bound_value = contexts.list[key.context]
                            .1
                            .get(outer)
                            .map(|value| (Arc::clone(&value.arena), value.root, value.env.clone()));
                        if let Some((val_arena, val_root, val_env)) = bound_value {
                            let value = OpenKey {
                                context: contexts.of(self.source_index(&val_arena), &val_env),
                                node: val_root.index(),
                                depth: 0,
                                shift: key.shift.saturating_add(key.depth),
                            };
                            work.push(OpenWork::Alias { key, value });
                            work.push(OpenWork::Visit(value));
                            continue;
                        }
                        let lowered = u64::from(outer) - u64::from(env_len)
                            + u64::from(key.depth)
                            + u64::from(key.shift);
                        let index = u32::try_from(lowered).map_err(|_| {
                            self.map_halt(ComposeHalt::Stop(TermStop::Resource {
                                limit: TermLimit::BoundIndex,
                                allowed: u64::from(u32::MAX),
                                observed: lowered,
                                at: key.node,
                                completed_steps: self.control.steps,
                            }))
                        })?;
                        self.control
                            .output(1, key.node)
                            .map_err(|halt| self.map_halt(halt))?;
                        let copied = self
                            .push_expression_charged(ExprNode::Bound { index }, 1, key.node, None)
                            .map_err(|halt| self.map_halt(halt))?;
                        memo.insert(key, copied);
                        continue;
                    }
                    let children = expression_children(node);
                    work.push(OpenWork::Build(key));
                    for (child, binders) in children.into_iter().flatten() {
                        if child.index() >= key.node {
                            return Err(Halt::Fault(WhnfFault::NonBackwardExpressionReference {
                                input,
                                parent: key.node,
                                child: child.index(),
                            }));
                        }
                        work.push(OpenWork::Visit(OpenKey {
                            node: child.index(),
                            depth: key.depth.saturating_add(binders),
                            ..key
                        }));
                    }
                }
                OpenWork::Alias { key, value } => {
                    let copied =
                        *memo
                            .get(&value)
                            .ok_or(Halt::Fault(WhnfFault::MissingExpression {
                                input,
                                index: value.node,
                            }))?;
                    memo.insert(key, copied);
                }
                OpenWork::Build(key) => {
                    let source = contexts.list[key.context].0;
                    let owned_units = {
                        let node = ExprId::from_index(key.node)
                            .and_then(|id| self.sources[source].arena.node(id))
                            .ok_or(Halt::Fault(WhnfFault::MissingExpression {
                                input,
                                index: key.node,
                            }))?;
                        expression_owned_units(node)
                    };
                    self.control
                        .output(owned_units, key.node)
                        .map_err(|halt| self.map_halt(halt))?;
                    let node = ExprId::from_index(key.node)
                        .and_then(|id| self.sources[source].arena.node(id))
                        .ok_or(Halt::Fault(WhnfFault::MissingExpression {
                            input,
                            index: key.node,
                        }))?;
                    let child = |child: &ExprId, binders: u32| -> Result<ExprId, Halt> {
                        memo.get(&OpenKey {
                            node: child.index(),
                            depth: key.depth.saturating_add(binders),
                            ..key
                        })
                        .copied()
                        .ok_or(Halt::Fault(
                            WhnfFault::MissingExpression {
                                input,
                                index: child.index(),
                            },
                        ))
                    };
                    let mapped = match node {
                        ExprNode::Apply { function, argument } => ExprNode::Apply {
                            function: child(function, 0)?,
                            argument: child(argument, 0)?,
                        },
                        ExprNode::Lambda {
                            binder_name,
                            binder_type,
                            body,
                            style,
                        } => ExprNode::Lambda {
                            binder_name: binder_name.clone(),
                            binder_type: child(binder_type, 0)?,
                            body: child(body, 1)?,
                            style: *style,
                        },
                        ExprNode::Forall {
                            binder_name,
                            binder_type,
                            body,
                            style,
                        } => ExprNode::Forall {
                            binder_name: binder_name.clone(),
                            binder_type: child(binder_type, 0)?,
                            body: child(body, 1)?,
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
                            type_: child(type_, 0)?,
                            value: child(value, 0)?,
                            body: child(body, 1)?,
                            non_dependent: *non_dependent,
                        },
                        ExprNode::Metadata {
                            entries,
                            expression,
                        } => ExprNode::Metadata {
                            entries: entries.clone(),
                            expression: child(expression, 0)?,
                        },
                        ExprNode::Projection {
                            structure_name,
                            index,
                            expression,
                        } => ExprNode::Projection {
                            structure_name: structure_name.clone(),
                            index: *index,
                            expression: child(expression, 0)?,
                        },
                        // Leaves have no loose index, so they took the plain copy.
                        _ => {
                            return Err(Halt::Fault(WhnfFault::MissingExpression {
                                input,
                                index: key.node,
                            }));
                        }
                    };
                    let mapped_units = expression_owned_units(&mapped);
                    let copied = self
                        .push_expression_charged(mapped, mapped_units, key.node, None)
                        .map_err(|halt| self.map_halt(halt))?;
                    memo.insert(key, copied);
                }
            }
        }
        memo.get(&root)
            .copied()
            .ok_or(Halt::Fault(WhnfFault::MissingExpression {
                input,
                index: cursor.root.index(),
            }))
    }

    fn copy_level_root(
        &mut self,
        source_index: usize,
        root: LevelId,
        input: usize,
    ) -> Result<LevelId, Halt> {
        if let Some(mapped) = self.sources[source_index].levels.get(root.index()) {
            return Ok(mapped);
        }
        self.sources[source_index].levels.ensure_dense(root.index());
        let mut work = std::mem::take(&mut self.level_work);
        work.clear();
        let result = self.copy_level_root_with(source_index, root, input, &mut work);
        work.clear();
        self.level_work = work;
        result
    }

    fn copy_level_root_with(
        &mut self,
        source_index: usize,
        root: LevelId,
        input: usize,
        work: &mut Vec<(LevelId, bool)>,
    ) -> Result<LevelId, Halt> {
        let source = Arc::clone(&self.sources[source_index].arena);
        work.push((root, false));
        while let Some((level_id, built)) = work.pop() {
            let index = level_id.index();
            if self.sources[source_index].levels.get(index).is_some() {
                continue;
            }
            let node = source
                .levels()
                .get(index)
                .ok_or(Halt::Fault(WhnfFault::MissingLevel { input, index }))?;
            if !built {
                self.control
                    .step(index)
                    .map_err(|halt| self.map_halt(halt))?;
                work.push((level_id, true));
                match node {
                    LevelNode::Succ(child) => {
                        if child.index() >= index {
                            return Err(Halt::Fault(WhnfFault::NonBackwardLevelReference {
                                input,
                                parent: index,
                                child: child.index(),
                            }));
                        }
                        if self.sources[source_index]
                            .levels
                            .get(child.index())
                            .is_none()
                        {
                            work.push((*child, false));
                        }
                    }
                    LevelNode::Max(left, right) | LevelNode::IMax(left, right) => {
                        for child in [right, left] {
                            if child.index() >= index {
                                return Err(Halt::Fault(WhnfFault::NonBackwardLevelReference {
                                    input,
                                    parent: index,
                                    child: child.index(),
                                }));
                            }
                            if self.sources[source_index]
                                .levels
                                .get(child.index())
                                .is_none()
                            {
                                work.push((*child, false));
                            }
                        }
                    }
                    LevelNode::Zero | LevelNode::Parameter(_) | LevelNode::Meta(_) => {}
                }
                continue;
            }
            self.control
                .output(level_owned_units(node), index)
                .map_err(|halt| self.map_halt(halt))?;
            let mapping = &self.sources[source_index].levels;
            let mapped = match node {
                LevelNode::Zero => LevelNode::Zero,
                LevelNode::Succ(child) => LevelNode::Succ(
                    Self::prior_level(mapping, input, index, *child)
                        .map_err(|halt| self.map_halt(halt))?,
                ),
                LevelNode::Max(left, right) => LevelNode::Max(
                    Self::prior_level(mapping, input, index, *left)
                        .map_err(|halt| self.map_halt(halt))?,
                    Self::prior_level(mapping, input, index, *right)
                        .map_err(|halt| self.map_halt(halt))?,
                ),
                LevelNode::IMax(left, right) => LevelNode::IMax(
                    Self::prior_level(mapping, input, index, *left)
                        .map_err(|halt| self.map_halt(halt))?,
                    Self::prior_level(mapping, input, index, *right)
                        .map_err(|halt| self.map_halt(halt))?,
                ),
                LevelNode::Parameter(name) => LevelNode::Parameter(name.clone()),
                LevelNode::Meta(name) => LevelNode::Meta(name.clone()),
            };
            let copied = self
                .push_level(mapped, index, source_index)
                .map_err(|halt| self.map_halt(halt))?;
            self.sources[source_index].levels.insert(index, copied);
        }
        self.sources[source_index]
            .levels
            .get(root.index())
            .ok_or(Halt::Fault(WhnfFault::MissingLevel {
                input,
                index: root.index(),
            }))
    }

    /// Copy a cursor's term into this arena with its environment substituted.
    fn copy_cursor(&mut self, cursor: &Cursor, input: usize) -> Result<ExprId, Halt> {
        if cursor.env.is_empty()
            || matches!(
                cursor.arena.node(cursor.root),
                Some(
                    ExprNode::Free { .. }
                        | ExprNode::Meta { .. }
                        | ExprNode::Sort { .. }
                        | ExprNode::Constant { .. }
                        | ExprNode::NatLiteral { .. }
                        | ExprNode::StringLiteral(_)
                )
            )
        {
            return self.copy_plain(cursor, input);
        }
        self.copy_open(cursor, input)
    }

    /// Copy a subterm as written: loose indices stay as they are.
    fn copy_plain(&mut self, cursor: &Cursor, input: usize) -> Result<ExprId, Halt> {
        let source_index = self.source_index(&cursor.arena);
        self.copy_plain_indexed(source_index, cursor.root, input)
    }

    fn copy_plain_indexed(
        &mut self,
        source_index: usize,
        root: ExprId,
        input: usize,
    ) -> Result<ExprId, Halt> {
        if let Some(mapped) = self.sources[source_index].expressions.get(root.index()) {
            return Ok(mapped);
        }
        if self.expressions.is_empty() {
            self.expressions
                .reserve(root.index().saturating_add(1).min(64));
        }
        self.sources[source_index]
            .expressions
            .ensure_dense(root.index());
        let mut work = std::mem::take(&mut self.plain_work);
        work.clear();
        let result = self.copy_plain_indexed_with(source_index, root, input, &mut work);
        work.clear();
        self.plain_work = work;
        result
    }

    fn copy_plain_indexed_with(
        &mut self,
        source_index: usize,
        root: ExprId,
        input: usize,
        work: &mut Vec<(ExprId, bool)>,
    ) -> Result<ExprId, Halt> {
        let source = Arc::clone(&self.sources[source_index].arena);
        work.push((root, false));
        while let Some((expression_id, built)) = work.pop() {
            let index = expression_id.index();
            if self.sources[source_index].expressions.get(index).is_some() {
                continue;
            }
            let node = source
                .node(expression_id)
                .ok_or(Halt::Fault(WhnfFault::MissingExpression { input, index }))?;
            if !built {
                self.control
                    .step(index)
                    .map_err(|halt| self.map_halt(halt))?;
                let is_leaf = matches!(
                    node,
                    ExprNode::Bound { .. }
                        | ExprNode::Free { .. }
                        | ExprNode::Meta { .. }
                        | ExprNode::Sort { .. }
                        | ExprNode::Constant { .. }
                        | ExprNode::NatLiteral { .. }
                        | ExprNode::StringLiteral(_)
                );
                if !is_leaf {
                    work.push((expression_id, true));
                    let expr_map = &self.sources[source_index].expressions;
                    let mut push_child = |child: ExprId| -> Result<(), Halt> {
                        if child.index() >= index {
                            return Err(Halt::Fault(WhnfFault::NonBackwardExpressionReference {
                                input,
                                parent: index,
                                child: child.index(),
                            }));
                        }
                        if expr_map.get(child.index()).is_none() {
                            work.push((child, false));
                        }
                        Ok(())
                    };
                    match node {
                        ExprNode::Apply { function, argument } => {
                            push_child(*argument)?;
                            push_child(*function)?;
                        }
                        ExprNode::Lambda {
                            binder_type, body, ..
                        }
                        | ExprNode::Forall {
                            binder_type, body, ..
                        } => {
                            push_child(*body)?;
                            push_child(*binder_type)?;
                        }
                        ExprNode::Let {
                            type_, value, body, ..
                        } => {
                            push_child(*body)?;
                            push_child(*value)?;
                            push_child(*type_)?;
                        }
                        ExprNode::Metadata { expression, .. }
                        | ExprNode::Projection { expression, .. } => {
                            push_child(*expression)?;
                        }
                        _ => {}
                    }
                    continue;
                }
            }
            let node_units = expression_owned_units(node);
            self.control
                .output(node_units, index)
                .map_err(|halt| self.map_halt(halt))?;
            let expression_mapping = &self.sources[source_index].expressions;
            let map_expr = |child| Self::prior_expression(expression_mapping, input, index, child);
            let mapped = match node {
                ExprNode::Bound { index } => ExprNode::Bound { index: *index },
                ExprNode::Free { name } => ExprNode::Free { name: name.clone() },
                ExprNode::Meta { name } => ExprNode::Meta { name: name.clone() },
                ExprNode::Sort { level } => ExprNode::Sort {
                    level: self.copy_level_root(source_index, *level, input)?,
                },
                ExprNode::Constant { name, levels } => {
                    let mut mapped_levels = SmallLevels::with_capacity(levels.len());
                    for level in levels {
                        mapped_levels.push(self.copy_level_root(source_index, *level, input)?);
                    }
                    ExprNode::Constant {
                        name: name.clone(),
                        levels: mapped_levels,
                    }
                }
                ExprNode::Apply { function, argument } => ExprNode::Apply {
                    function: map_expr(*function).map_err(|halt| self.map_halt(halt))?,
                    argument: map_expr(*argument).map_err(|halt| self.map_halt(halt))?,
                },
                ExprNode::Lambda {
                    binder_name,
                    binder_type,
                    body,
                    style,
                } => ExprNode::Lambda {
                    binder_name: binder_name.clone(),
                    binder_type: map_expr(*binder_type).map_err(|halt| self.map_halt(halt))?,
                    body: map_expr(*body).map_err(|halt| self.map_halt(halt))?,
                    style: *style,
                },
                ExprNode::Forall {
                    binder_name,
                    binder_type,
                    body,
                    style,
                } => ExprNode::Forall {
                    binder_name: binder_name.clone(),
                    binder_type: map_expr(*binder_type).map_err(|halt| self.map_halt(halt))?,
                    body: map_expr(*body).map_err(|halt| self.map_halt(halt))?,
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
                    type_: map_expr(*type_).map_err(|halt| self.map_halt(halt))?,
                    value: map_expr(*value).map_err(|halt| self.map_halt(halt))?,
                    body: map_expr(*body).map_err(|halt| self.map_halt(halt))?,
                    non_dependent: *non_dependent,
                },
                ExprNode::NatLiteral { limbs_le } => ExprNode::NatLiteral {
                    limbs_le: limbs_le.clone(),
                },
                ExprNode::StringLiteral(value) => ExprNode::StringLiteral(value.clone()),
                ExprNode::Metadata {
                    entries,
                    expression,
                } => ExprNode::Metadata {
                    entries: entries.clone(),
                    expression: map_expr(*expression).map_err(|halt| self.map_halt(halt))?,
                },
                ExprNode::Projection {
                    structure_name,
                    index,
                    expression,
                } => ExprNode::Projection {
                    structure_name: structure_name.clone(),
                    index: *index,
                    expression: map_expr(*expression).map_err(|halt| self.map_halt(halt))?,
                },
            };
            let id = self
                .push_expression_charged(mapped, node_units, index, Some(source_index))
                .map_err(|halt| self.map_halt(halt))?;
            self.sources[source_index].expressions.insert(index, id);
        }

        self.sources[source_index]
            .expressions
            .get(root.index())
            .ok_or(Halt::Fault(WhnfFault::MissingExpression {
                input,
                index: root.index(),
            }))
    }

    fn map_halt(&self, halt: ComposeHalt) -> Halt {
        match halt {
            ComposeHalt::Stop(stop) => Halt::Stop(Box::new(WhnfStop::Materialization {
                phase: self.phase,
                stop,
                completed_steps: self.outer_steps,
                completed_reductions: self.outer_reductions,
            })),
            ComposeHalt::Fault(fault) => Halt::Fault(fault),
        }
    }

    fn finish(self, root: ExprId) -> WireExpr {
        WireExpr::from_compact_parts_with_units(
            self.expressions,
            self.levels,
            root,
            self.emitted_owned_units,
        )
    }

    fn finish_cursor(self, root: ExprId) -> Cursor {
        let term = self.finish(root);
        let root = term.root();
        Cursor::closed(Arc::new(term), root)
    }
}

/// Derive a projection rule from the environment when the caller's registry
/// does not carry one. KR-112's condition: a single-constructor inductive —
/// the rule names the staged inductive's own constructor, so it is well-formed
/// by construction, unlike a caller-supplied rule (which stays the
/// untrusted-input surface and is still refused downstream when it names a
/// non-constructor). Indexed structures derive with the inductive's parameter
/// count: the arity walk treats the index arguments exactly as the pin's
/// `|As| = nparams + nindices` spine does.
pub fn derive_projection_rule(
    constants: &ConstantEnvironment,
    structure: &WireName,
) -> Option<ProjectionRule> {
    let entry = constants.find(structure)?;
    let metadata = entry.inductive_metadata()?;
    let [constructor] = metadata.constructors() else {
        return None;
    };
    Some(ProjectionRule::new(
        structure.clone(),
        constructor.clone(),
        usize::try_from(metadata.num_parameters()).ok()?,
    ))
}

pub fn whnf(term: &WireExpr, context: &WhnfContext, budget: WhnfBudget) -> WhnfOutcome {
    whnf_with(term, context, budget, || false)
}

pub fn whnf_with(
    term: &WireExpr,
    context: &WhnfContext,
    budget: WhnfBudget,
    mut cancelled: impl FnMut() -> bool,
) -> WhnfOutcome {
    whnf_at_with(term, term.root(), context, budget, &mut cancelled)
}

pub(crate) fn whnf_at_with(
    term: &WireExpr,
    root: ExprId,
    context: &WhnfContext,
    budget: WhnfBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> WhnfOutcome {
    whnf_at_mode_with(
        term,
        root,
        context,
        budget,
        DeltaMode::Eager,
        NatReductionScope::WhnfHead,
        cancelled,
    )
}

/// Core normalization (`DeltaMode::Disabled`) for a comparand in typed
/// conversion, keeping `NatReductionScope::ClosedPair` (the pin's conversion
/// reduces a Nat operation only in lazy delta when neither side has a free
/// variable, `type_checker.cpp:1007`) and using the zero-copy
/// `is_already_whnf_core` and `WhnfInput::Copied` fast paths.
pub(crate) fn whnf_comparand_core_of_with(
    input: WhnfInput<'_>,
    root: ExprId,
    context: &WhnfContext,
    budget: WhnfBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> WhnfCoreOutcome {
    whnf_core_step_scoped_with(
        input,
        root,
        context,
        budget,
        NatReductionScope::ClosedPair,
        cancelled,
    )
}

/// Core normalization with eager projection scrutinees (`DeltaMode::ProjCore`,
/// matching pinned `whnf_core(e, false, false)` / `try_unfold_proj_app` in
/// `type_checker.cpp:420, 887, 1139`): never unfolds top-level constants, but
/// normalizes projected structures eagerly in-place on zero-copy cursors and
/// returns `Unchanged` when the projection stays stuck.
pub(crate) fn whnf_comparand_proj_core_of_with(
    input: WhnfInput<'_>,
    root: ExprId,
    context: &WhnfContext,
    budget: WhnfBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> WhnfCoreOutcome {
    let mut control = Control::new(budget);
    let prepared = match PreparedContext::prepare(context, &mut control, cancelled) {
        Ok(prepared) => prepared,
        Err(Halt::Refusal(refusal)) => return WhnfCoreOutcome::Refused(refusal),
        Err(Halt::Stop(stop)) => return WhnfCoreOutcome::Inconclusive(*stop),
        Err(Halt::Fault(fault)) => return WhnfCoreOutcome::InternalFault(fault),
    };
    let arena: &WireExpr = match input {
        WhnfInput::Borrowed(term) | WhnfInput::Compact(term) => term,
        WhnfInput::Copied(term) | WhnfInput::CopiedWithinBudget(term) => term,
    };
    match projection_may_reduce(arena, root, &prepared, &mut control, cancelled) {
        Ok(false) => {
            return WhnfCoreOutcome::Unchanged {
                steps: control.steps,
                reductions: 0,
                delta_reductions: 0,
                has_auxiliary_work: false,
                string_progress: StringExpansionProgress::default(),
            };
        }
        Ok(true) => {}
        Err(Halt::Refusal(refusal)) => return WhnfCoreOutcome::Refused(refusal),
        Err(Halt::Stop(stop)) => return WhnfCoreOutcome::Inconclusive(*stop),
        Err(Halt::Fault(fault)) => return WhnfCoreOutcome::InternalFault(fault),
    }
    let reducer = Reducer {
        context: prepared,
        control,
        cancelled,
        unfolded_bindings: BTreeSet::new(),
        acyclic_bindings: BTreeSet::new(),
        delta_mode: DeltaMode::ProjCore,
        head_nat: NatReductionScope::ClosedPair,
        numeric_budget: None,
        nat_progress: WhnfNatProgress::default(),
        nat_pow_cap: None,
        delta_reductions: 0,
        top_delta_unfolds: 0,
        discarded_reductions: 0,
        discarded_delta_reductions: 0,
        has_auxiliary_work: false,
        string_progress: StringExpansionProgress::default(),
        force_string_delta: false,
        skip_nat: false,
        facts: FastHashMap::default(),
        string_expansions: FastHashMap::default(),
        bodies: FastHashMap::default(),
        keyed_thunks: FastHashMap::default(),
        entry: None,
        copied_result: false,
        constant_lookup: crate::environment::ConstantLookupCache::default(),
    };
    match reducer.run_core_step(input, root) {
        Ok(outcome) => outcome,
        Err(Halt::Refusal(refusal)) => WhnfCoreOutcome::Refused(refusal),
        Err(Halt::Stop(stop)) => WhnfCoreOutcome::Inconclusive(*stop),
        Err(Halt::Fault(fault)) => WhnfCoreOutcome::InternalFault(fault),
    }
}

/// One lazy delta step (`DeltaMode::Once`) for a comparand in typed conversion,
/// keeping `NatReductionScope::ClosedPair` so open Nat applications are never
/// reduced by comparand normalization, and returning whether the output arena
/// is this module's own copy (`WhnfInput::Copied`).
#[allow(dead_code)]
pub(crate) fn whnf_comparand_delta_step_of_with(
    input: WhnfInput<'_>,
    root: ExprId,
    context: &WhnfContext,
    budget: WhnfBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> (WhnfOutcome, bool) {
    whnf_input_at_mode_with(
        input,
        root,
        context,
        budget,
        DeltaMode::Once,
        NatReductionScope::ClosedPair,
        cancelled,
    )
}

/// Unfold consecutive top-level `Abbrev` constants and any exposed reducible
/// top-level `Projection`s in one zero-copy `Cursor` pass (`DeltaMode::AbbrevAndProj`).
pub(crate) fn whnf_comparand_delta_abbrev_of_with(
    input: WhnfInput<'_>,
    root: ExprId,
    context: &WhnfContext,
    budget: WhnfBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> (WhnfOutcome, bool) {
    whnf_input_at_mode_with(
        input,
        root,
        context,
        budget,
        DeltaMode::AbbrevAndProj,
        NatReductionScope::ClosedPair,
        cancelled,
    )
}

/// Unfold one top-level definition (e.g. `Regular`) and then collapse any
/// immediately exposed `Abbrev` + reducible `Projection` tail in one pass
/// (`DeltaMode::OnceAndProj`).
pub(crate) fn whnf_comparand_delta_once_and_proj_of_with(
    input: WhnfInput<'_>,
    root: ExprId,
    context: &WhnfContext,
    budget: WhnfBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> (WhnfOutcome, bool) {
    whnf_input_at_mode_with(
        input,
        root,
        context,
        budget,
        DeltaMode::OnceAndProj,
        NatReductionScope::ClosedPair,
        cancelled,
    )
}

pub(crate) fn whnf_core_at_with(
    term: &WireExpr,
    root: ExprId,
    context: &WhnfContext,
    budget: WhnfBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> WhnfOutcome {
    whnf_at_mode_with(
        term,
        root,
        context,
        budget,
        DeltaMode::Disabled,
        NatReductionScope::WhnfHead,
        cancelled,
    )
}

fn whnf_at_mode_with(
    term: &WireExpr,
    root: ExprId,
    context: &WhnfContext,
    budget: WhnfBudget,
    delta_mode: DeltaMode,
    head_nat: NatReductionScope,
    cancelled: &mut dyn FnMut() -> bool,
) -> WhnfOutcome {
    whnf_input_at_mode_with(
        WhnfInput::Borrowed(term),
        root,
        context,
        budget,
        delta_mode,
        head_nat,
        cancelled,
    )
    .0
}

/// A term to reduce. `Copied` is this module's own copy of a term: the input
/// copy's output or the final copy's, as a result flagged copied reports. Copying
/// such an arena from its root reproduces it node for node, so `Reducer::run`
/// takes it as is when the copy could not have stopped. `CopiedWithinBudget`
/// additionally asserts that the arena was produced under the caller's exact
/// `TermBudget`, skipping the O(N) `copy_cannot_stop` unit rescan. The copied
/// arena must be a result flagged by this module or a direct output of
/// `copy_subterm_with`, the same copier used for input materialization here.
#[derive(Clone, Copy)]
pub(crate) enum WhnfInput<'a> {
    Borrowed(&'a WireExpr),
    Compact(&'a WireExpr),
    #[cfg_attr(not(test), allow(dead_code))]
    Copied(&'a Arc<WireExpr>),
    CopiedWithinBudget(&'a Arc<WireExpr>),
}

impl<'a> WhnfInput<'a> {
    pub(crate) fn from_term(term: &'a WireExpr) -> Self {
        if term.is_compact() {
            Self::Compact(term)
        } else {
            Self::Borrowed(term)
        }
    }
}

/// Whether copying `arena` from its root is sure to complete under `budget`.
/// A pure copy visits each expression node and each level at most once, charging
/// one step and that node's owned units for each and adding at most one output
/// node, so these sums bound everything it can charge.
fn copy_cannot_stop(arena: &WireExpr, budget: TermBudget) -> bool {
    let items = u64::try_from(arena.nodes().len())
        .unwrap_or(u64::MAX)
        .saturating_add(u64::try_from(arena.levels().len()).unwrap_or(u64::MAX));
    if items > budget.max_steps || items > budget.max_arena_nodes.min(u64::from(u32::MAX)) {
        return false;
    }
    if budget.max_output_units == u64::MAX {
        return true;
    }
    arena.owned_units() <= budget.max_output_units
}

/// The weak head normal form without delta (`whnf_core_at_with`), and whether
/// its term is this module's own copy of a term.
#[cfg(test)]
pub(crate) fn whnf_core_of_with(
    input: WhnfInput<'_>,
    root: ExprId,
    context: &WhnfContext,
    budget: WhnfBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> (WhnfOutcome, bool) {
    whnf_input_at_mode_with(
        input,
        root,
        context,
        budget,
        DeltaMode::Disabled,
        NatReductionScope::WhnfHead,
        cancelled,
    )
}

/// One delta step, and whether its term is this module's own copy of a term.
pub(crate) fn whnf_delta_step_of_with(
    input: WhnfInput<'_>,
    root: ExprId,
    context: &WhnfContext,
    budget: WhnfBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> (WhnfOutcome, bool) {
    whnf_input_at_mode_with(
        input,
        root,
        context,
        budget,
        DeltaMode::Once,
        NatReductionScope::WhnfHead,
        cancelled,
    )
}

/// Check in place whether `(arena, root)` is already in `whnf_core` (i.e.
/// `DeltaMode::Disabled` cannot perform any reduction at the spine head).
/// Validates backward references along the application spine and meters every
/// visited node against `control`.
fn is_already_whnf_core(
    arena: &WireExpr,
    root: ExprId,
    prepared: &PreparedContext<'_>,
    control: &mut Control,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<bool, Halt> {
    let mut head = root;
    let mut arg_count = 0_usize;
    let mut inside_projection = false;
    loop {
        control.step(head.index(), cancelled)?;
        let node = arena
            .node(head)
            .ok_or(Halt::Fault(WhnfFault::MissingExpression {
                input: 0,
                index: head.index(),
            }))?;
        match node {
            ExprNode::Apply { function, .. } => {
                if function.index() >= head.index() {
                    return Err(Halt::Fault(WhnfFault::NonBackwardExpressionReference {
                        input: 0,
                        parent: head.index(),
                        child: function.index(),
                    }));
                }
                arg_count = arg_count.saturating_add(1);
                head = *function;
            }
            ExprNode::Projection { expression, .. } => {
                if expression.index() >= head.index() {
                    return Err(Halt::Fault(WhnfFault::NonBackwardExpressionReference {
                        input: 0,
                        parent: head.index(),
                        child: expression.index(),
                    }));
                }
                inside_projection = true;
                arg_count = 0;
                head = *expression;
            }
            ExprNode::Bound { .. }
            | ExprNode::Meta { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Forall { .. }
            | ExprNode::NatLiteral { .. } => return Ok(true),
            ExprNode::StringLiteral(_) => return Ok(!inside_projection),
            ExprNode::Lambda { .. } => return Ok(arg_count == 0),
            ExprNode::Free { name } => return Ok(prepared.find_free_binding(name).is_none()),
            ExprNode::Constant { name, .. } => {
                if !inside_projection && arg_count == 0 {
                    return Ok(true);
                }
                if inside_projection && !prepared.source.projection_rules.is_empty() {
                    return Ok(false);
                }
                let entry = prepared.source.constants().find(name);
                if inside_projection
                    && (entry.is_none()
                        || entry.is_some_and(|e| {
                            e.kind() == crate::environment::ConstantKind::Constructor
                        }))
                {
                    return Ok(false);
                }
                let Some(entry) = entry else {
                    return Ok(true);
                };
                if arg_count == 0 {
                    return Ok(true);
                }
                if let Some(kind) = entry.quotient_kind() {
                    let major = match kind {
                        crate::environment::QuotientKind::Lift => Some(5_usize),
                        crate::environment::QuotientKind::Induction => Some(4_usize),
                        _ => None,
                    };
                    if major.is_some_and(|m| arg_count > m) {
                        return Ok(false);
                    }
                }
                if let Some(metadata) = entry.recursor_metadata() {
                    let major_index = usize::try_from(metadata.num_parameters())
                        .unwrap_or(usize::MAX)
                        .saturating_add(
                            usize::try_from(metadata.num_motives()).unwrap_or(usize::MAX),
                        )
                        .saturating_add(
                            usize::try_from(metadata.num_minors()).unwrap_or(usize::MAX),
                        )
                        .saturating_add(
                            usize::try_from(metadata.num_indices()).unwrap_or(usize::MAX),
                        );
                    if arg_count > major_index {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            ExprNode::Metadata { .. } | ExprNode::Let { .. } => {
                return Ok(false);
            }
        }
    }
}

/// Conservative O(spine) check for whether a projection-headed term can
/// possibly reduce under `DeltaMode::ProjCore`. Returns `Ok(false)` only when
/// the innermost projected scrutinee head is definitively stuck (non-let Free,
/// Bound, Meta, Sort, Forall, NatLiteral, or a non-delta/non-constructor/
/// non-recursor/non-quotient Constant with no external projection rules).
fn projection_may_reduce(
    arena: &WireExpr,
    root: ExprId,
    prepared: &PreparedContext<'_>,
    control: &mut Control,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<bool, Halt> {
    let mut head = root;
    let mut arg_count = 0_usize;
    let mut inside_projection = false;
    loop {
        control.step(head.index(), cancelled)?;
        let node = arena
            .node(head)
            .ok_or(Halt::Fault(WhnfFault::MissingExpression {
                input: 0,
                index: head.index(),
            }))?;
        match node {
            ExprNode::Apply { function, .. } => {
                if function.index() >= head.index() {
                    return Err(Halt::Fault(WhnfFault::NonBackwardExpressionReference {
                        input: 0,
                        parent: head.index(),
                        child: function.index(),
                    }));
                }
                arg_count = arg_count.saturating_add(1);
                head = *function;
            }
            ExprNode::Projection { expression, .. } => {
                if expression.index() >= head.index() {
                    return Err(Halt::Fault(WhnfFault::NonBackwardExpressionReference {
                        input: 0,
                        parent: head.index(),
                        child: expression.index(),
                    }));
                }
                inside_projection = true;
                arg_count = 0;
                head = *expression;
            }
            ExprNode::Bound { .. }
            | ExprNode::Meta { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Forall { .. }
            | ExprNode::NatLiteral { .. } => return Ok(false),
            ExprNode::StringLiteral(_) => return Ok(inside_projection),
            ExprNode::Lambda { .. } => return Ok(arg_count > 0),
            ExprNode::Free { name } => return Ok(prepared.find_free_binding(name).is_some()),
            ExprNode::Metadata { .. } | ExprNode::Let { .. } => return Ok(true),
            ExprNode::Constant { name, .. } => {
                if !inside_projection {
                    return Ok(false);
                }
                if !prepared.source.projection_rules.is_empty() {
                    return Ok(true);
                }
                let Some(entry) = prepared.source.constants().find(name) else {
                    return Ok(true);
                };
                if entry.kind() == crate::environment::ConstantKind::Constructor
                    || prepared.source.delta_body(entry).is_some()
                    || (arg_count > 0
                        && (entry.quotient_kind().is_some() || entry.recursor_metadata().is_some()))
                {
                    return Ok(true);
                }
                return Ok(false);
            }
        }
    }
}

/// Core normalization (`DeltaMode::Disabled`) that skips copying and
/// materialization when the term is already in `whnf_core` or when a copied
/// input remained unchanged.
pub(crate) fn whnf_core_step_of_with(
    input: WhnfInput<'_>,
    root: ExprId,
    context: &WhnfContext,
    budget: WhnfBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> WhnfCoreOutcome {
    whnf_core_step_scoped_with(
        input,
        root,
        context,
        budget,
        NatReductionScope::WhnfHead,
        cancelled,
    )
}

fn whnf_core_step_scoped_with(
    input: WhnfInput<'_>,
    root: ExprId,
    context: &WhnfContext,
    budget: WhnfBudget,
    head_nat: NatReductionScope,
    cancelled: &mut dyn FnMut() -> bool,
) -> WhnfCoreOutcome {
    let mut control = Control::new(budget);
    let prepared = match PreparedContext::prepare(context, &mut control, cancelled) {
        Ok(prepared) => prepared,
        Err(Halt::Refusal(refusal)) => return WhnfCoreOutcome::Refused(refusal),
        Err(Halt::Stop(stop)) => return WhnfCoreOutcome::Inconclusive(*stop),
        Err(Halt::Fault(fault)) => return WhnfCoreOutcome::InternalFault(fault),
    };
    let arena: &WireExpr = match input {
        WhnfInput::Borrowed(term) | WhnfInput::Compact(term) => term,
        WhnfInput::Copied(term) | WhnfInput::CopiedWithinBudget(term) => term,
    };
    match is_already_whnf_core(arena, root, &prepared, &mut control, cancelled) {
        Ok(true) => {
            return WhnfCoreOutcome::Unchanged {
                steps: control.steps,
                reductions: 0,
                delta_reductions: 0,
                has_auxiliary_work: false,
                string_progress: StringExpansionProgress::default(),
            };
        }
        Ok(false) => {}
        Err(Halt::Refusal(refusal)) => return WhnfCoreOutcome::Refused(refusal),
        Err(Halt::Stop(stop)) => return WhnfCoreOutcome::Inconclusive(*stop),
        Err(Halt::Fault(fault)) => return WhnfCoreOutcome::InternalFault(fault),
    }
    let reducer = Reducer {
        context: prepared,
        control,
        cancelled,
        unfolded_bindings: BTreeSet::new(),
        acyclic_bindings: BTreeSet::new(),
        delta_mode: DeltaMode::Disabled,
        head_nat,
        numeric_budget: None,
        nat_progress: WhnfNatProgress::default(),
        nat_pow_cap: None,
        delta_reductions: 0,
        top_delta_unfolds: 0,
        discarded_reductions: 0,
        discarded_delta_reductions: 0,
        has_auxiliary_work: false,
        string_progress: StringExpansionProgress::default(),
        force_string_delta: false,
        skip_nat: false,
        facts: FastHashMap::default(),
        string_expansions: FastHashMap::default(),
        bodies: FastHashMap::default(),
        keyed_thunks: FastHashMap::default(),
        entry: None,
        copied_result: false,
        constant_lookup: crate::environment::ConstantLookupCache::default(),
    };
    match reducer.run_core_step(input, root) {
        Ok(outcome) => outcome,
        Err(Halt::Refusal(refusal)) => WhnfCoreOutcome::Refused(refusal),
        Err(Halt::Stop(stop)) => WhnfCoreOutcome::Inconclusive(*stop),
        Err(Halt::Fault(fault)) => WhnfCoreOutcome::InternalFault(fault),
    }
}

/// Eager Nat-operand normalization for `nat_reduce::EvalState::ForceDelta`:
/// evaluates definitions, recursors, projections, shared thunks, and nested
/// `NatFrame` arithmetic in one WHNF run without materializing an arena per
/// delta step, while stopping immediately on `PowExponentAbovePinCap`.
pub(crate) fn whnf_eager_nat_at_with(
    term: &WireExpr,
    root: ExprId,
    context: &WhnfContext,
    scope: NatReductionScope,
    budget: WhnfBudget,
    numeric_budget: NatBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> WhnfEagerNatOutcome {
    let mut control = Control::new(budget);
    let prepared = match PreparedContext::prepare(context, &mut control, cancelled) {
        Ok(prepared) => prepared,
        Err(Halt::Refusal(refusal)) => return WhnfEagerNatOutcome::Refused(refusal),
        Err(Halt::Stop(stop)) => return WhnfEagerNatOutcome::Inconclusive(*stop),
        Err(Halt::Fault(fault)) => return WhnfEagerNatOutcome::InternalFault(fault),
    };
    let reducer = Reducer {
        context: prepared,
        control,
        cancelled,
        unfolded_bindings: BTreeSet::new(),
        acyclic_bindings: BTreeSet::new(),
        delta_mode: DeltaMode::EagerNat(scope),
        head_nat: scope,
        numeric_budget: Some(numeric_budget),
        nat_progress: WhnfNatProgress::default(),
        nat_pow_cap: None,
        delta_reductions: 0,
        top_delta_unfolds: 0,
        discarded_reductions: 0,
        discarded_delta_reductions: 0,
        has_auxiliary_work: false,
        string_progress: StringExpansionProgress::default(),
        force_string_delta: false,
        skip_nat: false,
        facts: FastHashMap::default(),
        string_expansions: FastHashMap::default(),
        bodies: FastHashMap::default(),
        keyed_thunks: FastHashMap::default(),
        entry: None,
        copied_result: false,
        constant_lookup: crate::environment::ConstantLookupCache::default(),
    };
    match reducer.run_eager_nat(WhnfInput::from_term(term), root, numeric_budget) {
        Ok(outcome) => outcome,
        Err(Halt::Refusal(refusal)) => WhnfEagerNatOutcome::Refused(refusal),
        Err(Halt::Stop(stop)) => WhnfEagerNatOutcome::Inconclusive(*stop),
        Err(Halt::Fault(fault)) => WhnfEagerNatOutcome::InternalFault(fault),
    }
}

fn whnf_input_at_mode_with(
    input: WhnfInput<'_>,
    root: ExprId,
    context: &WhnfContext,
    budget: WhnfBudget,
    delta_mode: DeltaMode,
    head_nat: NatReductionScope,
    cancelled: &mut dyn FnMut() -> bool,
) -> (WhnfOutcome, bool) {
    let mut control = Control::new(budget);
    let prepared = match PreparedContext::prepare(context, &mut control, cancelled) {
        Ok(prepared) => prepared,
        Err(halt) => {
            return (outcome(Err(halt)), false);
        }
    };
    let reducer = Reducer {
        context: prepared,
        control,
        cancelled,
        unfolded_bindings: BTreeSet::new(),
        acyclic_bindings: BTreeSet::new(),
        delta_mode,
        head_nat,
        numeric_budget: None,
        nat_progress: WhnfNatProgress::default(),
        nat_pow_cap: None,
        delta_reductions: 0,
        top_delta_unfolds: 0,
        discarded_reductions: 0,
        discarded_delta_reductions: 0,
        has_auxiliary_work: false,
        string_progress: StringExpansionProgress::default(),
        force_string_delta: false,
        skip_nat: false,
        facts: FastHashMap::default(),
        string_expansions: FastHashMap::default(),
        bodies: FastHashMap::default(),
        keyed_thunks: FastHashMap::default(),
        entry: None,
        copied_result: false,
        constant_lookup: crate::environment::ConstantLookupCache::default(),
    };
    match reducer.run(input, root) {
        Ok((result, copied)) => (outcome(Ok(result)), copied),
        Err(halt) => (outcome(Err(halt)), false),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire::BinderStyle;

    fn text(name: &str) -> WireName {
        WireName::from_parts(vec![NamePart::Text(name.to_owned())])
    }

    /// Appends `node` and returns its id.
    fn push(nodes: &mut Vec<ExprNode>, node: ExprNode) -> ExprId {
        nodes.push(node);
        ExprId::from_index(nodes.len() - 1).expect("small arena")
    }

    /// `(fun y => y) (g (g ... (g x)))`, `depth` applications of free `g`.
    fn identity_over_tower(depth: usize) -> WireExpr {
        let mut nodes = Vec::new();
        let mut tower = push(&mut nodes, ExprNode::Free { name: text("x") });
        let g = push(&mut nodes, ExprNode::Free { name: text("g") });
        for _ in 0..depth {
            tower = push(
                &mut nodes,
                ExprNode::Apply {
                    function: g,
                    argument: tower,
                },
            );
        }
        let domain = push(&mut nodes, ExprNode::Free { name: text("A") });
        let body = push(&mut nodes, ExprNode::Bound { index: 0 });
        let identity = push(
            &mut nodes,
            ExprNode::Lambda {
                binder_name: text("y"),
                binder_type: domain,
                body,
                style: BinderStyle::Default,
            },
        );
        let root = push(
            &mut nodes,
            ExprNode::Apply {
                function: identity,
                argument: tower,
            },
        );
        WireExpr::from_parts(nodes, Vec::new(), root)
    }

    fn core_with_polls(
        input: WhnfInput<'_>,
        root: ExprId,
        budget: WhnfBudget,
    ) -> (WhnfOutcome, bool, u64) {
        let mut polls = 0_u64;
        let (outcome, copied) =
            whnf_core_of_with(input, root, &WhnfContext::default(), budget, &mut || {
                polls += 1;
                false
            });
        (outcome, copied, polls)
    }

    /// A result the module reports as its own copy is normalized again without
    /// the input copy, and nothing else changes: the same outcome, steps
    /// included (bead `fln-checker-associator-time-y8wc`, comment 3170).
    #[test]
    fn a_copied_result_is_normalized_again_without_the_input_copy() {
        let redex = identity_over_tower(2_000);
        let (outcome, copied, _) = core_with_polls(
            WhnfInput::Borrowed(&redex),
            redex.root(),
            WhnfBudget::unlimited(),
        );
        let WhnfOutcome::Complete(result) = outcome else {
            panic!("the redex reduces: {outcome:?}");
        };
        assert!(
            copied,
            "a result built by the final copy is the module's copy"
        );
        let tower = Arc::new(result.term);
        let nodes = u64::try_from(tower.nodes().len()).expect("small");

        let (borrowed, borrowed_copied, borrowed_polls) = core_with_polls(
            WhnfInput::Borrowed(&tower),
            tower.root(),
            WhnfBudget::unlimited(),
        );
        let (taken, taken_copied, taken_polls) = core_with_polls(
            WhnfInput::Copied(&tower),
            tower.root(),
            WhnfBudget::unlimited(),
        );
        assert_eq!(taken, borrowed, "the same outcome, steps included");
        assert_eq!(taken_copied, borrowed_copied);
        // Measured on 2,002 nodes: 4,011 polls copying the input, 7 without.
        assert!(
            taken_polls + nodes < borrowed_polls,
            "{taken_polls} polls taking a {nodes}-node copied term against {borrowed_polls} \
             copying it: the input copy was not skipped"
        );
    }

    /// The input copy is skipped only when it could not have stopped. Under a
    /// materialization budget it would exceed, a copied term is copied, and stops
    /// exactly as a borrowed one does.
    #[test]
    fn a_copied_term_is_still_copied_when_the_copy_could_stop() {
        let redex = identity_over_tower(50);
        let (outcome, _, _) = core_with_polls(
            WhnfInput::Borrowed(&redex),
            redex.root(),
            WhnfBudget::unlimited(),
        );
        let WhnfOutcome::Complete(result) = outcome else {
            panic!("the redex reduces: {outcome:?}");
        };
        let tower = Arc::new(result.term);
        let tight = WhnfBudget::new(u64::MAX, u64::MAX, TermBudget::new(10, u64::MAX));
        let (borrowed, _, _) = core_with_polls(WhnfInput::Borrowed(&tower), tower.root(), tight);
        let (taken, _, _) = core_with_polls(WhnfInput::Copied(&tower), tower.root(), tight);
        assert!(
            matches!(
                borrowed,
                WhnfOutcome::Inconclusive(WhnfStop::Materialization { .. })
            ),
            "the control: the input copy stops on this budget: {borrowed:?}"
        );
        assert_eq!(taken, borrowed);
    }

    /// The input copy reproduces its own output node for node, levels included,
    /// which is what lets `Reducer::run` take a copied term as is. The input
    /// here is not a copy: it carries an unreachable node, its levels are out of
    /// reference order, and a subterm and a level are shared.
    #[test]
    fn the_input_copy_reproduces_its_own_output() {
        let level = |index: usize| LevelId::from_index(index).expect("small");
        let levels = vec![
            LevelNode::Parameter(text("u")),
            LevelNode::Zero,
            LevelNode::Succ(level(1)),
            LevelNode::Max(level(2), level(0)),
        ];
        let mut nodes = Vec::new();
        let _unreachable = push(&mut nodes, ExprNode::Free { name: text("lost") });
        let sort = push(&mut nodes, ExprNode::Sort { level: level(3) });
        let head = push(
            &mut nodes,
            ExprNode::Constant {
                name: text("c"),
                levels: crate::wire::SmallLevels::from_slice(&[level(0), level(3)]),
            },
        );
        let shared = push(
            &mut nodes,
            ExprNode::Apply {
                function: head,
                argument: sort,
            },
        );
        let body = push(&mut nodes, ExprNode::Bound { index: 0 });
        let binder = push(
            &mut nodes,
            ExprNode::Lambda {
                binder_name: text("y"),
                binder_type: shared,
                body,
                style: BinderStyle::Implicit,
            },
        );
        let twice = push(
            &mut nodes,
            ExprNode::Apply {
                function: shared,
                argument: shared,
            },
        );
        let root = push(
            &mut nodes,
            ExprNode::Apply {
                function: binder,
                argument: twice,
            },
        );
        let input = WireExpr::from_parts(nodes, levels, root);
        let copy = |term: &WireExpr| match copy_subterm_with(
            term,
            term.root(),
            TermBudget::unlimited(),
            &mut || false,
        ) {
            TermOutcome::Complete(copy) => copy,
            other => panic!("the copy completes: {other:?}"),
        };
        let once = copy(&input);
        assert_ne!(once, input, "the control: the input is not already a copy");
        assert_eq!(copy(&once), once);
        // And for the outputs of the module's own reductions.
        let redex = identity_over_tower(30);
        let (outcome, copied, _) = core_with_polls(
            WhnfInput::Borrowed(&redex),
            redex.root(),
            WhnfBudget::unlimited(),
        );
        let WhnfOutcome::Complete(result) = outcome else {
            panic!("the redex reduces: {outcome:?}");
        };
        assert!(copied);
        assert_eq!(copy(&result.term), result.term);
    }

    /// Only the input copy's and the final copy's outputs are reported as the
    /// module's copy. A term built under an environment (`Reducer::close`) is
    /// not one, so it is never taken as is.
    #[test]
    fn a_result_built_under_an_environment_is_not_reported_as_a_copy() {
        // `(fun x => fun y => x) a` reduces to `fun y => a`, a lambda under the
        // environment that binds `x`.
        let mut nodes = Vec::new();
        let a = push(&mut nodes, ExprNode::Free { name: text("a") });
        let domain = push(&mut nodes, ExprNode::Free { name: text("A") });
        let x = push(&mut nodes, ExprNode::Bound { index: 1 });
        let inner = push(
            &mut nodes,
            ExprNode::Lambda {
                binder_name: text("y"),
                binder_type: domain,
                body: x,
                style: BinderStyle::Default,
            },
        );
        let outer = push(
            &mut nodes,
            ExprNode::Lambda {
                binder_name: text("x"),
                binder_type: domain,
                body: inner,
                style: BinderStyle::Default,
            },
        );
        let root = push(
            &mut nodes,
            ExprNode::Apply {
                function: outer,
                argument: a,
            },
        );
        let redex = WireExpr::from_parts(nodes, Vec::new(), root);
        let (outcome, copied, _) =
            core_with_polls(WhnfInput::Borrowed(&redex), root, WhnfBudget::unlimited());
        assert!(
            matches!(&outcome, WhnfOutcome::Complete(result) if matches!(
                result.term.node(result.term.root()),
                Some(ExprNode::Lambda { .. })
            )),
            "the redex reduces to a lambda: {outcome:?}"
        );
        assert!(
            !copied,
            "a term built under an environment is not the module's copy"
        );
    }

    #[test]
    fn private_arena_corruption_is_an_internal_fault() {
        let root = ExprId::from_index(0).expect("zero is a valid expression index");
        let term = WireExpr::from_parts(
            vec![ExprNode::Apply {
                function: root,
                argument: root,
            }],
            Vec::new(),
            root,
        );
        assert_eq!(
            whnf(&term, &WhnfContext::default(), WhnfBudget::unlimited()),
            WhnfOutcome::InternalFault(WhnfFault::Term {
                phase: WhnfPhase::Initial,
                fault: TermFault::NonBackwardExpressionReference {
                    input: crate::term::TermInput::Subject,
                    parent: 0,
                    child: 0,
                },
            })
        );
    }

    #[test]
    fn k_gate_conversion_distinguishes_decided_not_equal_from_undecided_and_reentrant() {
        let mut nodes_l = Vec::new();
        let zero = LevelId::from_index(0).expect("small level");
        let sort0 = push(&mut nodes_l, ExprNode::Sort { level: zero });
        let sort0_expr = Arc::new(WireExpr::from_parts(nodes_l, vec![LevelNode::Zero], sort0));

        let mut nodes_r = Vec::new();
        let one = LevelId::from_index(1).expect("small level");
        let sort1 = push(&mut nodes_r, ExprNode::Sort { level: one });
        let sort1_expr = Arc::new(WireExpr::from_parts(
            nodes_r,
            vec![LevelNode::Zero, LevelNode::Succ(zero)],
            sort1,
        ));

        let mut app_l_nodes = Vec::new();
        let f_l = push(&mut app_l_nodes, ExprNode::Free { name: text("f") });
        let a_l = push(&mut app_l_nodes, ExprNode::Free { name: text("a") });
        let fa = push(
            &mut app_l_nodes,
            ExprNode::Apply {
                function: f_l,
                argument: a_l,
            },
        );
        let fa_expr = Arc::new(WireExpr::from_parts(app_l_nodes, Vec::new(), fa));

        let mut app_r_nodes = Vec::new();
        let f_r = push(&mut app_r_nodes, ExprNode::Free { name: text("f") });
        let b_r = push(&mut app_r_nodes, ExprNode::Free { name: text("b") });
        let fb = push(
            &mut app_r_nodes,
            ExprNode::Apply {
                function: f_r,
                argument: b_r,
            },
        );
        let fb_expr = Arc::new(WireExpr::from_parts(app_r_nodes, Vec::new(), fb));

        let context = WhnfContext::default();
        let run_once = |left: &Arc<WireExpr>, right: &Arc<WireExpr>| {
            let mut cancelled = || false;
            let mut control = Control::new(WhnfBudget::unlimited());
            let prepared = match PreparedContext::prepare(&context, &mut control, &mut cancelled) {
                Ok(prepared) => prepared,
                Err(halt) => panic!("prepare halted: {:?}", outcome(Err(halt))),
            };
            let mut reducer = Reducer {
                context: prepared,
                control,
                cancelled: &mut cancelled,
                unfolded_bindings: BTreeSet::new(),
                acyclic_bindings: BTreeSet::new(),
                delta_mode: DeltaMode::Eager,
                head_nat: NatReductionScope::WhnfHead,
                numeric_budget: None,
                nat_progress: WhnfNatProgress::default(),
                nat_pow_cap: None,
                delta_reductions: 0,
                top_delta_unfolds: 0,
                discarded_reductions: 0,
                discarded_delta_reductions: 0,
                has_auxiliary_work: false,
                string_progress: StringExpansionProgress::default(),
                force_string_delta: false,
                skip_nat: false,
                facts: FastHashMap::default(),
                string_expansions: FastHashMap::default(),
                bodies: FastHashMap::default(),
                keyed_thunks: FastHashMap::default(),
                entry: None,
                copied_result: false,
                constant_lookup: crate::environment::ConstantLookupCache::default(),
            };
            match reducer.k_constructor_types_convert(left, right, 0) {
                Ok(verdict) => verdict,
                Err(halt) => panic!("gate conversion halted: {:?}", outcome(Err(halt))),
            }
        };

        // Cold and memoized NotEqual both return Decided(false), never falling
        // through to the eager walk.
        assert_eq!(
            run_once(&sort0_expr, &sort1_expr),
            KGateConversion::Decided(false)
        );
        assert_eq!(
            run_once(&sort0_expr, &sort1_expr),
            KGateConversion::Decided(false)
        );
        // Nested mismatch under a free head defers to Undecided.
        assert_eq!(run_once(&fa_expr, &fb_expr), KGateConversion::Undecided);
        // Re-entrant conversion reports Reentrant so nested gates stay structural.
        K_GATE_CONVERTING.with(|flag| flag.set(true));
        let reentrant = run_once(&fa_expr, &fb_expr);
        K_GATE_CONVERTING.with(|flag| flag.set(false));
        assert_eq!(reentrant, KGateConversion::Reentrant);
    }

    #[test]
    fn k_gate_decided_not_equal_with_reductions_marks_auxiliary_work() {
        // `(fun _ => Prop) a` vs `(fun _ => Type) a`: def_eq performs beta
        // reductions before deciding NotEqual. Both cold and memoized gate
        // calls must mark `has_auxiliary_work` when adding those reductions so
        // callers never mistake auxiliary gate work for real progress on a
        // stuck recursor.
        let make_beta_sort = |succ: bool| {
            let mut nodes = Vec::new();
            let levels = if succ {
                vec![
                    LevelNode::Zero,
                    LevelNode::Succ(LevelId::from_index(0).expect("lvl 0")),
                ]
            } else {
                vec![LevelNode::Zero]
            };
            let lvl = LevelId::from_index(usize::from(succ)).expect("small level");
            let body = push(&mut nodes, ExprNode::Sort { level: lvl });
            let domain = push(&mut nodes, ExprNode::Free { name: text("A") });
            let lam = push(
                &mut nodes,
                ExprNode::Lambda {
                    binder_name: text("x"),
                    binder_type: domain,
                    body,
                    style: BinderStyle::Default,
                },
            );
            let arg = push(&mut nodes, ExprNode::Free { name: text("a") });
            let app = push(
                &mut nodes,
                ExprNode::Apply {
                    function: lam,
                    argument: arg,
                },
            );
            Arc::new(WireExpr::from_parts(nodes, levels, app))
        };

        let left = make_beta_sort(false);
        let right = make_beta_sort(true);
        let context = WhnfContext::default();

        for pass in ["cold", "memoized"] {
            let mut cancelled = || false;
            let mut control = Control::new(WhnfBudget::unlimited());
            let prepared = match PreparedContext::prepare(&context, &mut control, &mut cancelled) {
                Ok(prepared) => prepared,
                Err(halt) => panic!("prepare halted ({pass}): {:?}", outcome(Err(halt))),
            };
            let mut reducer = Reducer {
                context: prepared,
                control,
                cancelled: &mut cancelled,
                unfolded_bindings: BTreeSet::new(),
                acyclic_bindings: BTreeSet::new(),
                delta_mode: DeltaMode::Eager,
                head_nat: NatReductionScope::WhnfHead,
                numeric_budget: None,
                nat_progress: WhnfNatProgress::default(),
                nat_pow_cap: None,
                delta_reductions: 0,
                top_delta_unfolds: 0,
                discarded_reductions: 0,
                discarded_delta_reductions: 0,
                has_auxiliary_work: false,
                string_progress: StringExpansionProgress::default(),
                force_string_delta: false,
                skip_nat: false,
                facts: FastHashMap::default(),
                string_expansions: FastHashMap::default(),
                bodies: FastHashMap::default(),
                keyed_thunks: FastHashMap::default(),
                entry: None,
                copied_result: false,
                constant_lookup: crate::environment::ConstantLookupCache::default(),
            };
            let verdict = match reducer.k_constructor_types_convert(&left, &right, 0) {
                Ok(verdict) => verdict,
                Err(halt) => panic!("gate conversion halted ({pass}): {:?}", outcome(Err(halt))),
            };
            assert_eq!(verdict, KGateConversion::Decided(false), "{pass}");
            assert!(
                reducer.control.reductions > 0,
                "expected beta reductions in K gate ({pass})"
            );
            assert!(
                reducer.has_auxiliary_work,
                "K gate reductions must mark has_auxiliary_work ({pass})"
            );
        }
    }

    #[test]
    fn nested_stuck_k_recursor_chain_and_spine_stay_bounded() {
        use crate::environment::{
            ConstantEntry, ConstantKind, ConstantSafety, ConstructorDeclaration, EnvironmentBudget,
            EnvironmentOutcome, InductiveDeclaration, RecursorRule, ReducibilityHint,
        };

        let eq_name = text("EqK");
        let refl_name = WireName::from_parts(vec![
            NamePart::Text("EqK".to_owned()),
            NamePart::Text("refl".to_owned()),
        ]);
        let rec_name = WireName::from_parts(vec![
            NamePart::Text("EqK".to_owned()),
            NamePart::Text("rec".to_owned()),
        ]);
        let wrap_name = text("wrapK");

        let sort_zero = || {
            let mut n = Vec::new();
            let root = push(
                &mut n,
                ExprNode::Sort {
                    level: LevelId::from_index(0).expect("lvl 0"),
                },
            );
            WireExpr::from_parts(n, vec![LevelNode::Zero], root)
        };
        let sort_one = || {
            let mut n = Vec::new();
            let root = push(
                &mut n,
                ExprNode::Sort {
                    level: LevelId::from_index(1).expect("lvl 1"),
                },
            );
            WireExpr::from_parts(
                n,
                vec![
                    LevelNode::Zero,
                    LevelNode::Succ(LevelId::from_index(0).expect("lvl 0")),
                ],
                root,
            )
        };

        // EqK : (A : Type) -> (a : A) -> (b : A) -> Prop
        // EqK.refl : (A : Type) -> (a : A) -> EqK A a a
        let refl_type = {
            let mut n = Vec::new();
            let levels = vec![
                LevelNode::Zero,
                LevelNode::Succ(LevelId::from_index(0).expect("lvl 0")),
            ];
            let s1 = push(
                &mut n,
                ExprNode::Sort {
                    level: LevelId::from_index(1).expect("lvl 1"),
                },
            );
            let b0 = push(&mut n, ExprNode::Bound { index: 0 });
            let b1 = push(&mut n, ExprNode::Bound { index: 1 });
            let eqc = push(
                &mut n,
                ExprNode::Constant {
                    name: eq_name.clone(),
                    levels: crate::wire::SmallLevels::new(),
                },
            );
            let e1 = push(
                &mut n,
                ExprNode::Apply {
                    function: eqc,
                    argument: b1,
                },
            );
            let e2 = push(
                &mut n,
                ExprNode::Apply {
                    function: e1,
                    argument: b0,
                },
            );
            let e3 = push(
                &mut n,
                ExprNode::Apply {
                    function: e2,
                    argument: b0,
                },
            );
            let f_a = push(
                &mut n,
                ExprNode::Forall {
                    binder_name: text("a"),
                    binder_type: b0,
                    body: e3,
                    style: BinderStyle::Default,
                },
            );
            let f_ty = push(
                &mut n,
                ExprNode::Forall {
                    binder_name: text("A"),
                    binder_type: s1,
                    body: f_a,
                    style: BinderStyle::Default,
                },
            );
            WireExpr::from_parts(n, levels, f_ty)
        };

        // EqK.rec : (A : Type) -> (a : A) -> (motive : Type) -> (minor : Type)
        //           -> (b : A) -> (h : EqK A a b) -> Type
        let rec_type = {
            let mut n = Vec::new();
            let levels = vec![
                LevelNode::Zero,
                LevelNode::Succ(LevelId::from_index(0).expect("lvl 0")),
            ];
            let s1 = push(
                &mut n,
                ExprNode::Sort {
                    level: LevelId::from_index(1).expect("lvl 1"),
                },
            );
            let b0 = push(&mut n, ExprNode::Bound { index: 0 });
            let b3 = push(&mut n, ExprNode::Bound { index: 3 });
            let b4 = push(&mut n, ExprNode::Bound { index: 4 });
            let eqc = push(
                &mut n,
                ExprNode::Constant {
                    name: eq_name.clone(),
                    levels: crate::wire::SmallLevels::new(),
                },
            );
            let e1 = push(
                &mut n,
                ExprNode::Apply {
                    function: eqc,
                    argument: b4,
                },
            );
            let e2 = push(
                &mut n,
                ExprNode::Apply {
                    function: e1,
                    argument: b3,
                },
            );
            let eq_a_b = push(
                &mut n,
                ExprNode::Apply {
                    function: e2,
                    argument: b0,
                },
            );
            let f_h = push(
                &mut n,
                ExprNode::Forall {
                    binder_name: text("h"),
                    binder_type: eq_a_b,
                    body: s1,
                    style: BinderStyle::Default,
                },
            );
            let f_b = push(
                &mut n,
                ExprNode::Forall {
                    binder_name: text("b"),
                    binder_type: b3,
                    body: f_h,
                    style: BinderStyle::Default,
                },
            );
            let f_min = push(
                &mut n,
                ExprNode::Forall {
                    binder_name: text("minor"),
                    binder_type: s1,
                    body: f_b,
                    style: BinderStyle::Default,
                },
            );
            let f_mot = push(
                &mut n,
                ExprNode::Forall {
                    binder_name: text("motive"),
                    binder_type: s1,
                    body: f_min,
                    style: BinderStyle::Default,
                },
            );
            let f_a = push(
                &mut n,
                ExprNode::Forall {
                    binder_name: text("a"),
                    binder_type: b0,
                    body: f_mot,
                    style: BinderStyle::Default,
                },
            );
            let f_ty = push(
                &mut n,
                ExprNode::Forall {
                    binder_name: text("A"),
                    binder_type: s1,
                    body: f_a,
                    style: BinderStyle::Default,
                },
            );
            WireExpr::from_parts(n, levels, f_ty)
        };

        // rhs of EqK.refl rule: fun A a motive minor => minor
        let rule_rhs = {
            let mut n = Vec::new();
            let levels = vec![
                LevelNode::Zero,
                LevelNode::Succ(LevelId::from_index(0).expect("lvl 0")),
            ];
            let s1 = push(
                &mut n,
                ExprNode::Sort {
                    level: LevelId::from_index(1).expect("lvl 1"),
                },
            );
            let b0 = push(&mut n, ExprNode::Bound { index: 0 });
            let l4 = push(
                &mut n,
                ExprNode::Lambda {
                    binder_name: text("minor"),
                    binder_type: s1,
                    body: b0,
                    style: BinderStyle::Default,
                },
            );
            let l3 = push(
                &mut n,
                ExprNode::Lambda {
                    binder_name: text("motive"),
                    binder_type: s1,
                    body: l4,
                    style: BinderStyle::Default,
                },
            );
            let l2 = push(
                &mut n,
                ExprNode::Lambda {
                    binder_name: text("a"),
                    binder_type: s1,
                    body: l3,
                    style: BinderStyle::Default,
                },
            );
            let l1 = push(
                &mut n,
                ExprNode::Lambda {
                    binder_name: text("A"),
                    binder_type: s1,
                    body: l2,
                    style: BinderStyle::Default,
                },
            );
            WireExpr::from_parts(n, levels, l1)
        };

        // wrapK := fun x => x
        let wrap_val = {
            let mut n = Vec::new();
            let s1 = push(
                &mut n,
                ExprNode::Sort {
                    level: LevelId::from_index(0).expect("lvl 0"),
                },
            );
            let b0 = push(&mut n, ExprNode::Bound { index: 0 });
            let lam = push(
                &mut n,
                ExprNode::Lambda {
                    binder_name: text("x"),
                    binder_type: s1,
                    body: b0,
                    style: BinderStyle::Default,
                },
            );
            WireExpr::from_parts(n, vec![LevelNode::Zero], lam)
        };

        let EnvironmentOutcome::Complete {
            environment: env, ..
        } = ConstantEnvironment::build(
            vec![
                ConstantEntry::new(
                    eq_name.clone(),
                    ConstantDeclaration::inductive(
                        Vec::new(),
                        sort_zero(),
                        ConstantSafety::Safe,
                        InductiveDeclaration::new(
                            2,
                            1,
                            vec![eq_name.clone()],
                            vec![refl_name.clone()],
                            0,
                            false,
                            false,
                        ),
                    ),
                ),
                ConstantEntry::new(
                    refl_name.clone(),
                    ConstantDeclaration::constructor(
                        Vec::new(),
                        refl_type,
                        ConstantSafety::Safe,
                        ConstructorDeclaration::new(eq_name.clone(), 0, 2, 0),
                    ),
                ),
                ConstantEntry::new(
                    rec_name.clone(),
                    ConstantDeclaration::recursor(
                        Vec::new(),
                        rec_type,
                        ConstantSafety::Safe,
                        RecursorDeclaration::new(
                            vec![eq_name],
                            2,
                            1,
                            1,
                            1,
                            vec![RecursorRule::new(refl_name, 0, rule_rhs)],
                            true,
                        ),
                    ),
                ),
                ConstantEntry::new(
                    wrap_name.clone(),
                    ConstantDeclaration::definition(
                        Vec::new(),
                        sort_one(),
                        ConstantSafety::Safe,
                        DefinitionBody::new(
                            wrap_val,
                            ReducibilityHint::Regular(1),
                            DefinitionSafety::Safe,
                            Vec::new(),
                        ),
                    ),
                ),
                ConstantEntry::new(
                    text("MinorOk"),
                    ConstantDeclaration::header(
                        Vec::new(),
                        sort_one(),
                        ConstantKind::Axiom,
                        ConstantSafety::Safe,
                    ),
                ),
            ],
            EnvironmentBudget::unlimited(),
        )
        else {
            panic!("valid test env");
        };

        // Build a depth-5 nested tower of stuck EqK.rec casts where each outer
        // cast's left endpoint is an application spine headed by the inner cast
        // (`inner_cast x0 .. x5` vs `wrapK g x0 .. x5`). Without spine peeling
        // and post-major K-gate deduplication, each level normalizes all 6
        // prefixes of the inner cast twice (before and after normalizing its
        // major), blowing up exponentially as ~(2 * 6)^depth.
        let build_cast_tower = |depth: usize, equal_endpoints: bool| {
            let mut n = Vec::new();
            let ty_a = push(&mut n, ExprNode::Free { name: text("A") });
            let motive = push(&mut n, ExprNode::Free { name: text("M") });
            let minor = push(
                &mut n,
                ExprNode::Constant {
                    name: text("MinorOk"),
                    levels: crate::wire::SmallLevels::new(),
                },
            );
            let rec_c = push(
                &mut n,
                ExprNode::Constant {
                    name: rec_name.clone(),
                    levels: crate::wire::SmallLevels::new(),
                },
            );
            let wrap_c = push(
                &mut n,
                ExprNode::Constant {
                    name: wrap_name.clone(),
                    levels: crate::wire::SmallLevels::new(),
                },
            );
            let head_f = push(&mut n, ExprNode::Free { name: text("f") });
            let head_g = push(&mut n, ExprNode::Free { name: text("g") });
            let mut args = Vec::new();
            for idx in 0..6 {
                args.push(push(
                    &mut n,
                    ExprNode::Free {
                        name: text(&format!("x{idx}")),
                    },
                ));
            }
            let mut cur_lhs_head = push(
                &mut n,
                ExprNode::Apply {
                    function: wrap_c,
                    argument: head_f,
                },
            );
            let mut cur_cast = cur_lhs_head;
            for level in 0..depth {
                let mut lhs = cur_lhs_head;
                let mut rhs = push(
                    &mut n,
                    ExprNode::Apply {
                        function: wrap_c,
                        argument: if equal_endpoints { head_f } else { head_g },
                    },
                );
                for &arg in &args {
                    lhs = push(
                        &mut n,
                        ExprNode::Apply {
                            function: lhs,
                            argument: arg,
                        },
                    );
                    rhs = push(
                        &mut n,
                        ExprNode::Apply {
                            function: rhs,
                            argument: arg,
                        },
                    );
                }
                let major = push(
                    &mut n,
                    ExprNode::Free {
                        name: text(&format!("h{level}")),
                    },
                );
                let mut cast = rec_c;
                for arg in [ty_a, lhs, motive, minor, rhs, major] {
                    cast = push(
                        &mut n,
                        ExprNode::Apply {
                            function: cast,
                            argument: arg,
                        },
                    );
                }
                cur_cast = cast;
                cur_lhs_head = cast;
            }
            WireExpr::from_parts(n, Vec::new(), cur_cast)
        };

        let stuck_tower = build_cast_tower(5, false);
        let context = WhnfContext::new(Vec::new(), Vec::new(), env);
        let budget = WhnfBudget::new(50_000, 50_000, TermBudget::unlimited());
        let WhnfOutcome::Complete(stuck_result) = whnf(&stuck_tower, &context, budget) else {
            panic!("nested stuck K-recursor tower must finish well inside 50,000 steps");
        };
        assert!(
            matches!(
                stuck_result.term.node(stuck_result.term.root()),
                Some(ExprNode::Apply { .. })
            ),
            "unequal endpoints must keep the tower stuck"
        );
        // Positive control: equal endpoints still pass the K gate and reduce to MinorOk.
        let valid_cast = build_cast_tower(1, true);
        let WhnfOutcome::Complete(valid_result) = whnf(&valid_cast, &context, budget) else {
            panic!("equal-endpoint K-recursor must reduce");
        };
        assert_eq!(
            valid_result.term.node(valid_result.term.root()),
            Some(&ExprNode::Constant {
                name: text("MinorOk"),
                levels: crate::wire::SmallLevels::new(),
            })
        );
    }

    #[test]
    fn header_only_theorem_returns_missing_theorem_body_and_reduces_after_hydration() {
        use crate::environment::{ConstantEntry, EnvironmentBudget, EnvironmentOutcome};

        let thm_name = text("HeaderThm");
        let target_name = text("TargetWitness");
        let prop = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: LevelId::ZERO,
            }],
            vec![LevelNode::Zero],
            ExprId::ZERO,
        );
        let witness = WireExpr::from_parts(
            vec![ExprNode::Constant {
                name: target_name.clone(),
                levels: crate::wire::SmallLevels::new(),
            }],
            Vec::new(),
            ExprId::ZERO,
        );
        let full_thm = ConstantEntry::new(
            thm_name.clone(),
            ConstantDeclaration::theorem(Vec::new(), prop.clone(), witness.clone(), Vec::new()),
        );
        let header_thm = full_thm.clone().into_header_if_non_definition_body();
        let target_axiom = ConstantEntry::new(
            target_name.clone(),
            ConstantDeclaration::header(
                Vec::new(),
                prop,
                crate::environment::ConstantKind::Axiom,
                crate::environment::ConstantSafety::Safe,
            ),
        );
        let EnvironmentOutcome::Complete {
            environment: header_env,
            ..
        } = ConstantEnvironment::build(
            vec![target_axiom, header_thm],
            EnvironmentBudget::unlimited(),
        )
        else {
            panic!("header environment must build");
        };

        let query = WireExpr::from_parts(
            vec![ExprNode::Constant {
                name: thm_name.clone(),
                levels: crate::wire::SmallLevels::new(),
            }],
            Vec::new(),
            ExprId::ZERO,
        );
        let budget = WhnfBudget::new(10_000, 10_000, TermBudget::unlimited());
        let header_ctx = WhnfContext::new(Vec::new(), Vec::new(), header_env.clone());
        match whnf(&query, &header_ctx, budget) {
            WhnfOutcome::Inconclusive(stop) => {
                assert_eq!(stop.missing_theorem_body(), Some(&thm_name));
            }
            other => panic!("expected MissingTheoremBody stop, got {other:?}"),
        }

        let EnvironmentOutcome::Complete {
            environment: hydrated_env,
            ..
        } = header_env.hydrate_theorem(full_thm, EnvironmentBudget::unlimited())
        else {
            panic!("hydration must succeed");
        };
        let hydrated_ctx = WhnfContext::new(Vec::new(), Vec::new(), hydrated_env);
        let WhnfOutcome::Complete(reduced) = whnf(&query, &hydrated_ctx, budget) else {
            panic!("hydrated theorem must reduce cleanly");
        };
        assert_eq!(reduced.term, witness);
    }

    #[test]
    fn abbrev_and_proj_chains_past_eager_projection_scrutinee_deltas() {
        use crate::environment::{
            ConstantEntry, ConstantKind, ConstantSafety, EnvironmentBudget, EnvironmentOutcome,
            ReducibilityHint,
        };

        let sort0 = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: LevelId::ZERO,
            }],
            vec![LevelNode::Zero],
            ExprId::ZERO,
        );
        let const_expr = |name: &str| {
            WireExpr::from_parts(
                vec![ExprNode::Constant {
                    name: text(name),
                    levels: crate::wire::SmallLevels::new(),
                }],
                Vec::new(),
                ExprId::ZERO,
            )
        };
        let mut entries = vec![
            ConstantEntry::new(
                text("Target"),
                ConstantDeclaration::header(
                    Vec::new(),
                    sort0.clone(),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                text("Box.mk"),
                ConstantDeclaration::header(
                    Vec::new(),
                    sort0.clone(),
                    ConstantKind::Constructor,
                    ConstantSafety::Safe,
                ),
            ),
            // Abbrev2 := Target
            ConstantEntry::new(
                text("Abbrev2"),
                ConstantDeclaration::definition(
                    Vec::new(),
                    sort0.clone(),
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        const_expr("Target"),
                        ReducibilityHint::Abbrev,
                        DefinitionSafety::Safe,
                        Vec::new(),
                    ),
                ),
            ),
        ];
        // Build a 20-step Regular chain for the scrutinee (> MAX_ABBREV_CHAIN_DELTAS = 16):
        // Scrut0 := Box.mk Abbrev2, Scrut{i+1} := Scrut{i}
        let mut mk_nodes = Vec::new();
        let mk_c = push(
            &mut mk_nodes,
            ExprNode::Constant {
                name: text("Box.mk"),
                levels: crate::wire::SmallLevels::new(),
            },
        );
        let a2_c = push(
            &mut mk_nodes,
            ExprNode::Constant {
                name: text("Abbrev2"),
                levels: crate::wire::SmallLevels::new(),
            },
        );
        let mk_app = push(
            &mut mk_nodes,
            ExprNode::Apply {
                function: mk_c,
                argument: a2_c,
            },
        );
        entries.push(ConstantEntry::new(
            text("Scrut0"),
            ConstantDeclaration::definition(
                Vec::new(),
                sort0.clone(),
                ConstantSafety::Safe,
                DefinitionBody::new(
                    WireExpr::from_parts(mk_nodes, Vec::new(), mk_app),
                    ReducibilityHint::Regular(1),
                    DefinitionSafety::Safe,
                    Vec::new(),
                ),
            ),
        ));
        for i in 1..=20u32 {
            entries.push(ConstantEntry::new(
                text(&format!("Scrut{i}")),
                ConstantDeclaration::definition(
                    Vec::new(),
                    sort0.clone(),
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        const_expr(&format!("Scrut{}", i - 1)),
                        ReducibilityHint::Regular(i + 1),
                        DefinitionSafety::Safe,
                        Vec::new(),
                    ),
                ),
            ));
        }
        // Abbrev1 := (Scrut20).0  (projection of Box, field 0)
        let mut proj_nodes = Vec::new();
        let s20 = push(
            &mut proj_nodes,
            ExprNode::Constant {
                name: text("Scrut20"),
                levels: crate::wire::SmallLevels::new(),
            },
        );
        let proj = push(
            &mut proj_nodes,
            ExprNode::Projection {
                structure_name: text("Box"),
                index: 0,
                expression: s20,
            },
        );
        entries.push(ConstantEntry::new(
            text("Abbrev1"),
            ConstantDeclaration::definition(
                Vec::new(),
                sort0,
                ConstantSafety::Safe,
                DefinitionBody::new(
                    WireExpr::from_parts(proj_nodes, Vec::new(), proj),
                    ReducibilityHint::Abbrev,
                    DefinitionSafety::Safe,
                    Vec::new(),
                ),
            ),
        ));

        let EnvironmentOutcome::Complete { environment, .. } =
            ConstantEnvironment::build(entries, EnvironmentBudget::unlimited())
        else {
            panic!("test environment must build");
        };
        let ctx = WhnfContext::new(
            Vec::new(),
            vec![ProjectionRule::new(text("Box"), text("Box.mk"), 0)],
            environment,
        );
        let query = const_expr("Abbrev1");
        let (outcome, _) = whnf_comparand_delta_abbrev_of_with(
            WhnfInput::Borrowed(&query),
            query.root(),
            &ctx,
            WhnfBudget::unlimited(),
            &mut || false,
        );
        let WhnfOutcome::Complete(reduced) = outcome else {
            panic!("AbbrevAndProj must complete: {outcome:?}");
        };
        // Must unfold Abbrev1 -> project Scrut20 (21 eager scrutinee deltas) ->
        // Abbrev2 -> Target in ONE AbbrevAndProj call without tripping MAX_ABBREV_CHAIN_DELTAS.
        assert_eq!(reduced.term, const_expr("Target"));
    }
}
