//! Resource-counted definitional equality over checker-owned arenas.
//!
//! The KR-300 through KR-303 quick front end proves structural congruence,
//! treats metadata as transparent, ignores binder presentation, and compares
//! `Sort` levels with this checker's independent universe relation. Deferred
//! pairs continue through a slow worklist that first takes a no-delta weak head,
//! checks KR-308 Nat successor offsets, and applies KR-313 Nat reduction. Ordinary
//! queries require a closed pair; the pin's exact eager query may first normalize
//! open operands. It then unfolds safe definition heads one step at a time in
//! descending definitional-height order. At the exact `String.ofList` comparison gate,
//! Unicode String literals expand through the checker-owned KR-314 reducer.
//! Once both heads are stable, the exact `fun x => f x` KR-312 subset contracts
//! through virtual binders, including leading telescopes and nested eta-expanded functions, when `f`
//! does not depend on any of the removed binders. Pi-driven eta,
//! typing, proof irrelevance, recursors, and native computation still produce
//! a typed deferral. A deferral is not a rejection and this module is not a
//! declaration-admission authority.

mod memo;
mod spine;

use std::collections::HashMap;
use std::hash::BuildHasherDefault;
use std::sync::Arc;

pub(crate) use memo::ArgumentMemo;
use memo::Remembered;

use crate::environment::ReducibilityHint;
use crate::term::{TermBudget, TermOutcome, TermStop, copy_compact_subterm_with};

use crate::nat_reduce::{
    NatReductionBudget, NatReductionFault, NatReductionOutcome, NatReductionProgress,
    NatReductionQuery, NatReductionRefusal, NatReductionScope, NatReductionStop,
    is_potential_nat_reduction, reduce_nat_at_with,
};
use crate::numeric::NatBudget;
use crate::string_reduce::{
    StringExpansionBudget, StringExpansionFault, StringExpansionOutcome, StringExpansionProgress,
    StringExpansionStop, expand_string_literal_with,
};
use crate::universe::{UniverseError, level_roots_equal};
use crate::whnf::{
    WhnfBudget, WhnfContext, WhnfCoreOutcome, WhnfFault, WhnfInput, WhnfOutcome, WhnfRefusal,
    WhnfStop, whnf_at_with, whnf_core_step_of_with, whnf_delta_step_of_with,
};
use crate::wire::{ExprId, ExprNode, MAX_BVAR_INDEX, NamePart, WireExpr, WireName, usize_units};
#[cfg(test)]
use crate::wire::{expression_owned_units, level_owned_units};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct QuickDefEqBudget {
    pub max_comparisons: u64,
    pub max_level_arena_nodes: u64,
}

impl QuickDefEqBudget {
    pub const fn new(max_comparisons: u64, max_level_arena_nodes: u64) -> QuickDefEqBudget {
        QuickDefEqBudget {
            max_comparisons,
            max_level_arena_nodes,
        }
    }

    pub const fn unlimited() -> QuickDefEqBudget {
        QuickDefEqBudget::new(u64::MAX, u64::MAX)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuickDefEqLimit {
    Comparisons,
    LevelArenaNodes,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuickDefEqStop {
    Resource {
        limit: QuickDefEqLimit,
        allowed: u64,
        observed: u64,
        completed_comparisons: u64,
    },
    Cancelled {
        polls: u64,
        completed_comparisons: u64,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuickDefEqSide {
    Left,
    Right,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuickDefEqFault {
    MissingExpression {
        side: QuickDefEqSide,
        index: usize,
    },
    NonBackwardExpressionReference {
        side: QuickDefEqSide,
        parent: usize,
        child: usize,
    },
    Universe {
        left: usize,
        right: usize,
        error: UniverseError,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExpressionClass {
    Bound,
    Free,
    Meta,
    Sort,
    Constant,
    Apply,
    Lambda,
    Forall,
    Let,
    NatLiteral,
    StringLiteral,
    Metadata,
    Projection,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct QuickDefEqDeferred {
    pub left: usize,
    pub right: usize,
    pub left_class: ExpressionClass,
    pub right_class: ExpressionClass,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuickDefEqMismatch {
    SortLevels { left: usize, right: usize },
    NatLiterals { left: usize, right: usize },
    StringLiterals { left: usize, right: usize },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct QuickDefEqResult {
    pub comparisons: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuickDefEqOutcome {
    Equal(QuickDefEqResult),
    NotEqual {
        mismatch: QuickDefEqMismatch,
        completed_comparisons: u64,
    },
    Deferred {
        need: QuickDefEqDeferred,
        completed_comparisons: u64,
    },
    Inconclusive(QuickDefEqStop),
    InternalFault(QuickDefEqFault),
}

/// Aggregate bounds for one conversion query.
///
/// The quick and WHNF budgets retain their own meanings. The slow bounds apply
/// across the entire query rather than resetting for each stuck subterm.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DefEqBudget {
    pub quick: QuickDefEqBudget,
    pub max_slow_comparisons: u64,
    pub max_normalizations: u64,
    pub max_materialized_arena_nodes: u64,
    pub max_materialized_owned_units: u64,
    pub whnf: WhnfBudget,
    pub nat: NatReductionBudget,
    pub string: StringExpansionBudget,
}

impl DefEqBudget {
    pub const fn new(
        quick: QuickDefEqBudget,
        max_slow_comparisons: u64,
        max_normalizations: u64,
        max_materialized_arena_nodes: u64,
        max_materialized_owned_units: u64,
        whnf: WhnfBudget,
    ) -> DefEqBudget {
        DefEqBudget {
            quick,
            max_slow_comparisons,
            max_normalizations,
            max_materialized_arena_nodes,
            max_materialized_owned_units,
            whnf,
            nat: NatReductionBudget::new(
                max_slow_comparisons,
                max_materialized_arena_nodes,
                max_normalizations,
                max_materialized_arena_nodes,
                max_materialized_owned_units,
                max_materialized_owned_units,
                whnf,
                NatBudget::new(max_slow_comparisons, max_materialized_owned_units),
            ),
            string: StringExpansionBudget::new(
                max_slow_comparisons,
                max_materialized_arena_nodes,
                max_materialized_arena_nodes,
                max_materialized_owned_units,
            ),
        }
    }

    pub const fn with_nat(mut self, nat: NatReductionBudget) -> DefEqBudget {
        self.nat = nat;
        self
    }

    pub const fn with_string(mut self, string: StringExpansionBudget) -> DefEqBudget {
        self.string = string;
        self
    }

    pub const fn unlimited() -> DefEqBudget {
        DefEqBudget::new(
            QuickDefEqBudget::unlimited(),
            u64::MAX,
            u64::MAX,
            u64::MAX,
            u64::MAX,
            WhnfBudget::unlimited(),
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DefEqLimit {
    SlowComparisons,
    BoundIndex,
    Normalizations,
    MaterializedArenaNodes,
    MaterializedOwnedUnits,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DefEqSide {
    Left,
    Right,
}

/// A diagnostic location in an original arena (`generation == 0`) or in a
/// materialized WHNF result (`generation > 0`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DefEqLocation {
    pub side: DefEqSide,
    pub generation: u64,
    pub index: usize,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct DefEqProgress {
    pub quick_comparisons: u64,
    pub slow_comparisons: u64,
    pub normalizations: u64,
    pub whnf_steps: u64,
    pub whnf_reductions: u64,
    pub delta_unfolds: u64,
    pub nat_offset_steps: u64,
    pub nat_offset_limb_steps: u64,
    pub nat_reduction_steps: u64,
    pub nat_work_items: u64,
    pub nat_generated_arenas: u64,
    pub nat_numeric_steps: u64,
    pub nat_numeric_materialized_limbs: u64,
    pub nat_reductions: u64,
    pub nat_output_units: u64,
    pub string_steps: u64,
    pub string_code_points: u64,
    pub string_generated_arenas: u64,
    pub string_arena_nodes: u64,
    pub string_owned_units: u64,
    pub materialized_arena_nodes: u64,
    pub materialized_owned_units: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DefEqDeferred {
    pub left: DefEqLocation,
    pub right: DefEqLocation,
    pub left_class: ExpressionClass,
    pub right_class: ExpressionClass,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DefEqMismatch {
    /// A dependent function type and a fully applied registered inductive type.
    ForallInductive {
        left: DefEqLocation,
        right: DefEqLocation,
    },
    /// Fully applied inductive types with distinct registered heads.
    InductiveHeads {
        left: DefEqLocation,
        right: DefEqLocation,
    },
    /// A universe and a fully applied, registered inductive family.
    SortInductive {
        left: DefEqLocation,
        right: DefEqLocation,
    },
    /// A universe and a dependent function type have distinct rigid heads.
    SortForall {
        left: DefEqLocation,
        right: DefEqLocation,
    },
    /// A rigid type former (`Sort`, `Forall`, or a saturated registered
    /// inductive family) and a neutral term headed by a non-let local variable.
    RigidTypeVar {
        left: DefEqLocation,
        right: DefEqLocation,
    },
    /// Distinct saturated constructors of statically non-`Prop`,
    /// multi-constructor inductive families (neither proof irrelevance nor
    /// structure/function eta can apply).
    DataConstructors {
        left: DefEqLocation,
        right: DefEqLocation,
    },
    /// A saturated constructor of a statically non-`Prop`, multi-constructor
    /// inductive family compared against a rigid non-let variable or type former.
    DataConstructorVar {
        left: DefEqLocation,
        right: DefEqLocation,
    },
    SortLevels {
        left: DefEqLocation,
        right: DefEqLocation,
    },
    NatLiterals {
        left: DefEqLocation,
        right: DefEqLocation,
    },
    StringLiterals {
        left: DefEqLocation,
        right: DefEqLocation,
    },
    NatOffsets {
        left: DefEqLocation,
        right: DefEqLocation,
    },
    StringExpansion {
        left: DefEqLocation,
        right: DefEqLocation,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DefEqStop {
    Quick(QuickDefEqStop),
    Resource {
        limit: DefEqLimit,
        allowed: u64,
        observed: u64,
        progress: DefEqProgress,
    },
    Cancelled {
        polls: u64,
        progress: DefEqProgress,
    },
    Whnf {
        side: DefEqSide,
        stop: WhnfStop,
        progress: DefEqProgress,
    },
    NatReduction {
        side: DefEqSide,
        stop: NatReductionStop,
        progress: DefEqProgress,
    },
    StringExpansion {
        side: DefEqSide,
        stop: StringExpansionStop,
        progress: DefEqProgress,
    },
}

impl DefEqStop {
    pub(crate) fn is_cancelled(&self) -> bool {
        match self {
            DefEqStop::Cancelled { .. } => true,
            DefEqStop::Quick(stop) => matches!(stop, QuickDefEqStop::Cancelled { .. }),
            DefEqStop::Whnf { stop, .. } => stop.is_cancelled(),
            DefEqStop::NatReduction { stop, .. } => stop.is_cancelled(),
            DefEqStop::StringExpansion { stop, .. } => stop.is_cancelled(),
            DefEqStop::Resource { .. } => false,
        }
    }

    pub fn missing_theorem_body(&self) -> Option<&WireName> {
        match self {
            DefEqStop::Whnf { stop, .. } => stop.missing_theorem_body(),
            DefEqStop::NatReduction { stop, .. } => stop.missing_theorem_body(),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DefEqFault {
    Quick(QuickDefEqFault),
    MissingGeneratedArena {
        side: DefEqSide,
        generation: u64,
    },
    MissingExpression {
        location: DefEqLocation,
    },
    NonBackwardExpressionReference {
        parent: DefEqLocation,
        child: usize,
    },
    Universe {
        left: DefEqLocation,
        right: DefEqLocation,
        error: UniverseError,
    },
    NonCanonicalNatLiteral {
        location: DefEqLocation,
    },
    Whnf {
        side: DefEqSide,
        fault: WhnfFault,
    },
    NatReduction {
        side: DefEqSide,
        fault: NatReductionFault,
    },
    StringExpansion {
        side: DefEqSide,
        fault: StringExpansionFault,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DefEqOutcome {
    Equal(DefEqProgress),
    NotEqual {
        mismatch: DefEqMismatch,
        progress: DefEqProgress,
    },
    Deferred {
        need: DefEqDeferred,
        progress: DefEqProgress,
    },
    Refused {
        side: DefEqSide,
        refusal: WhnfRefusal,
        progress: DefEqProgress,
    },
    Inconclusive(DefEqStop),
    InternalFault(DefEqFault),
}

enum Halt {
    Stop(QuickDefEqStop),
    Fault(QuickDefEqFault),
}

struct Control {
    budget: QuickDefEqBudget,
    comparisons: u64,
    polls: u64,
}

impl Control {
    fn new(budget: QuickDefEqBudget) -> Control {
        Control {
            budget,
            comparisons: 0,
            polls: 0,
        }
    }

    fn poll(&mut self, cancelled: &mut dyn FnMut() -> bool) -> Result<(), Halt> {
        self.polls = self.polls.saturating_add(1);
        if cancelled() {
            return Err(Halt::Stop(QuickDefEqStop::Cancelled {
                polls: self.polls,
                completed_comparisons: self.comparisons,
            }));
        }
        Ok(())
    }

    fn admit_levels(
        &mut self,
        left: &WireExpr,
        right: &WireExpr,
        cancelled: &mut dyn FnMut() -> bool,
    ) -> Result<(), Halt> {
        self.poll(cancelled)?;
        let observed =
            usize_units(left.levels().len()).saturating_add(usize_units(right.levels().len()));
        if observed > self.budget.max_level_arena_nodes {
            return Err(Halt::Stop(QuickDefEqStop::Resource {
                limit: QuickDefEqLimit::LevelArenaNodes,
                allowed: self.budget.max_level_arena_nodes,
                observed,
                completed_comparisons: self.comparisons,
            }));
        }
        Ok(())
    }

    fn comparison(&mut self, cancelled: &mut dyn FnMut() -> bool) -> Result<(), Halt> {
        self.poll(cancelled)?;
        let observed = self.comparisons.saturating_add(1);
        if observed > self.budget.max_comparisons {
            return Err(Halt::Stop(QuickDefEqStop::Resource {
                limit: QuickDefEqLimit::Comparisons,
                allowed: self.budget.max_comparisons,
                observed,
                completed_comparisons: self.comparisons,
            }));
        }
        self.comparisons = observed;
        Ok(())
    }
}

fn expression_class(node: &ExprNode) -> ExpressionClass {
    match node {
        ExprNode::Bound { .. } => ExpressionClass::Bound,
        ExprNode::Free { .. } => ExpressionClass::Free,
        ExprNode::Meta { .. } => ExpressionClass::Meta,
        ExprNode::Sort { .. } => ExpressionClass::Sort,
        ExprNode::Constant { .. } => ExpressionClass::Constant,
        ExprNode::Apply { .. } => ExpressionClass::Apply,
        ExprNode::Lambda { .. } => ExpressionClass::Lambda,
        ExprNode::Forall { .. } => ExpressionClass::Forall,
        ExprNode::Let { .. } => ExpressionClass::Let,
        ExprNode::NatLiteral { .. } => ExpressionClass::NatLiteral,
        ExprNode::StringLiteral(_) => ExpressionClass::StringLiteral,
        ExprNode::Metadata { .. } => ExpressionClass::Metadata,
        ExprNode::Projection { .. } => ExpressionClass::Projection,
    }
}

fn node(term: &WireExpr, id: ExprId, side: QuickDefEqSide) -> Result<&ExprNode, Halt> {
    term.node(id)
        .ok_or(Halt::Fault(QuickDefEqFault::MissingExpression {
            side,
            index: id.index(),
        }))
}

fn validate_child(side: QuickDefEqSide, parent: ExprId, child: ExprId) -> Result<(), Halt> {
    if child.index() >= parent.index() {
        return Err(Halt::Fault(
            QuickDefEqFault::NonBackwardExpressionReference {
                side,
                parent: parent.index(),
                child: child.index(),
            },
        ));
    }
    Ok(())
}

fn outcome(result: Result<QuickDefEqOutcome, Halt>) -> QuickDefEqOutcome {
    match result {
        Ok(outcome) => outcome,
        Err(Halt::Stop(stop)) => QuickDefEqOutcome::Inconclusive(stop),
        Err(Halt::Fault(fault)) => QuickDefEqOutcome::InternalFault(fault),
    }
}

fn run(
    left: &WireExpr,
    right: &WireExpr,
    budget: QuickDefEqBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<QuickDefEqOutcome, Halt> {
    run_at(left, left.root(), right, right.root(), budget, cancelled)
}

fn run_at(
    left: &WireExpr,
    left_root: ExprId,
    right: &WireExpr,
    right_root: ExprId,
    budget: QuickDefEqBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<QuickDefEqOutcome, Halt> {
    struct SmallQuickPending {
        inline: [(ExprId, ExprId); 16],
        len: usize,
        spill: Vec<(ExprId, ExprId)>,
    }
    impl SmallQuickPending {
        #[inline]
        fn new(first: (ExprId, ExprId)) -> Self {
            let mut inline = [(ExprId::ZERO, ExprId::ZERO); 16];
            inline[0] = first;
            Self {
                inline,
                len: 1,
                spill: Vec::new(),
            }
        }
        #[inline]
        fn push(&mut self, item: (ExprId, ExprId)) {
            if self.spill.is_empty() && self.len < self.inline.len() {
                self.inline[self.len] = item;
                self.len += 1;
            } else {
                self.spill.push(item);
            }
        }
        #[inline]
        fn pop(&mut self) -> Option<(ExprId, ExprId)> {
            if let Some(item) = self.spill.pop() {
                return Some(item);
            }
            if self.len > 0 {
                self.len -= 1;
                return Some(self.inline[self.len]);
            }
            None
        }
    }

    let mut control = Control::new(budget);
    control.admit_levels(left, right, cancelled)?;
    let mut pending = SmallQuickPending::new((left_root, right_root));
    let mut s_inline = [(ExprId::ZERO, ExprId::ZERO); 8];
    let mut s_len = 0usize;
    let mut seen: crate::whnf::memo::FastHashSet<(ExprId, ExprId)> =
        crate::whnf::memo::FastHashSet::default();

    while let Some((left_id, right_id)) = pending.pop() {
        if !seen.is_empty() {
            if !seen.insert((left_id, right_id)) {
                continue;
            }
        } else if s_inline[..s_len].contains(&(left_id, right_id)) {
            continue;
        } else if s_len < s_inline.len() {
            s_inline[s_len] = (left_id, right_id);
            s_len += 1;
        } else {
            seen.reserve(16);
            for &item in &s_inline {
                seen.insert(item);
            }
            seen.insert((left_id, right_id));
        }
        control.comparison(cancelled)?;
        let left_node = node(left, left_id, QuickDefEqSide::Left)?;
        let right_node = node(right, right_id, QuickDefEqSide::Right)?;

        let mut push_pair = |left_child: ExprId, right_child: ExprId| -> Result<(), Halt> {
            validate_child(QuickDefEqSide::Left, left_id, left_child)?;
            validate_child(QuickDefEqSide::Right, right_id, right_child)?;
            pending.push((left_child, right_child));
            Ok(())
        };

        match (left_node, right_node) {
            (
                ExprNode::Metadata {
                    expression: left_expression,
                    ..
                },
                ExprNode::Metadata {
                    expression: right_expression,
                    ..
                },
            ) => {
                push_pair(*left_expression, *right_expression)?;
                continue;
            }
            (
                ExprNode::Metadata {
                    expression: left_expression,
                    ..
                },
                _,
            ) => {
                validate_child(QuickDefEqSide::Left, left_id, *left_expression)?;
                pending.push((*left_expression, right_id));
                continue;
            }
            (
                _,
                ExprNode::Metadata {
                    expression: right_expression,
                    ..
                },
            ) => {
                validate_child(QuickDefEqSide::Right, right_id, *right_expression)?;
                pending.push((left_id, *right_expression));
                continue;
            }
            _ => {}
        }

        match (left_node, right_node) {
            (ExprNode::Bound { index: left }, ExprNode::Bound { index: right })
                if left == right => {}
            (ExprNode::Free { name: left }, ExprNode::Free { name: right }) if left == right => {}
            (ExprNode::Meta { name: left }, ExprNode::Meta { name: right }) if left == right => {}
            (ExprNode::Sort { level: left_level }, ExprNode::Sort { level: right_level }) => {
                let equal =
                    level_roots_equal(left.levels(), *left_level, right.levels(), *right_level)
                        .map_err(|error| {
                            Halt::Fault(QuickDefEqFault::Universe {
                                left: left_level.index(),
                                right: right_level.index(),
                                error,
                            })
                        })?;
                if !equal {
                    return Ok(QuickDefEqOutcome::NotEqual {
                        mismatch: QuickDefEqMismatch::SortLevels {
                            left: left_id.index(),
                            right: right_id.index(),
                        },
                        completed_comparisons: control.comparisons,
                    });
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
                    let equal =
                        level_roots_equal(left.levels(), *left_level, right.levels(), *right_level)
                            .map_err(|error| {
                                Halt::Fault(QuickDefEqFault::Universe {
                                    left: left_level.index(),
                                    right: right_level.index(),
                                    error,
                                })
                            })?;
                    if !equal {
                        return Ok(QuickDefEqOutcome::Deferred {
                            need: QuickDefEqDeferred {
                                left: left_id.index(),
                                right: right_id.index(),
                                left_class: ExpressionClass::Constant,
                                right_class: ExpressionClass::Constant,
                            },
                            completed_comparisons: control.comparisons,
                        });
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
                push_pair(*left_argument, *right_argument)?;
                push_pair(*left_function, *right_function)?;
            }
            (
                ExprNode::Lambda {
                    binder_type: left_type,
                    body: left_body,
                    ..
                },
                ExprNode::Lambda {
                    binder_type: right_type,
                    body: right_body,
                    ..
                },
            )
            | (
                ExprNode::Forall {
                    binder_type: left_type,
                    body: left_body,
                    ..
                },
                ExprNode::Forall {
                    binder_type: right_type,
                    body: right_body,
                    ..
                },
            ) => {
                push_pair(*left_body, *right_body)?;
                push_pair(*left_type, *right_type)?;
            }
            (
                ExprNode::Let {
                    type_: left_type,
                    value: left_value,
                    body: left_body,
                    ..
                },
                ExprNode::Let {
                    type_: right_type,
                    value: right_value,
                    body: right_body,
                    ..
                },
            ) => {
                push_pair(*left_body, *right_body)?;
                push_pair(*left_value, *right_value)?;
                push_pair(*left_type, *right_type)?;
            }
            (
                ExprNode::NatLiteral {
                    limbs_le: left_limbs,
                },
                ExprNode::NatLiteral {
                    limbs_le: right_limbs,
                },
            ) => {
                if left_limbs != right_limbs {
                    return Ok(QuickDefEqOutcome::NotEqual {
                        mismatch: QuickDefEqMismatch::NatLiterals {
                            left: left_id.index(),
                            right: right_id.index(),
                        },
                        completed_comparisons: control.comparisons,
                    });
                }
            }
            (ExprNode::StringLiteral(left_value), ExprNode::StringLiteral(right_value)) => {
                if left_value != right_value {
                    return Ok(QuickDefEqOutcome::NotEqual {
                        mismatch: QuickDefEqMismatch::StringLiterals {
                            left: left_id.index(),
                            right: right_id.index(),
                        },
                        completed_comparisons: control.comparisons,
                    });
                }
            }
            (
                ExprNode::Projection {
                    structure_name: left_structure,
                    index: left_index,
                    expression: left_expression,
                },
                ExprNode::Projection {
                    structure_name: right_structure,
                    index: right_index,
                    expression: right_expression,
                },
            ) if left_structure == right_structure && left_index == right_index => {
                push_pair(*left_expression, *right_expression)?;
            }
            _ => {
                return Ok(QuickDefEqOutcome::Deferred {
                    need: QuickDefEqDeferred {
                        left: left_id.index(),
                        right: right_id.index(),
                        left_class: expression_class(left_node),
                        right_class: expression_class(right_node),
                    },
                    completed_comparisons: control.comparisons,
                });
            }
        }
    }

    Ok(QuickDefEqOutcome::Equal(QuickDefEqResult {
        comparisons: control.comparisons,
    }))
}

/// Run the checker-owned KR-300 through KR-303 quick phase.
pub fn quick_def_eq(
    left: &WireExpr,
    right: &WireExpr,
    budget: QuickDefEqBudget,
) -> QuickDefEqOutcome {
    quick_def_eq_with(left, right, budget, || false)
}

/// Run the quick phase with cooperative cancellation.
pub fn quick_def_eq_with(
    left: &WireExpr,
    right: &WireExpr,
    budget: QuickDefEqBudget,
    mut cancelled: impl FnMut() -> bool,
) -> QuickDefEqOutcome {
    outcome(run(left, right, budget, &mut cancelled))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum DefEqSource {
    Original(DefEqSide),
    Generated { index: u32, side: DefEqSide },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct DefEqTerm {
    source: DefEqSource,
    root: ExprId,
}

impl DefEqTerm {
    const fn original(side: DefEqSide, root: ExprId) -> DefEqTerm {
        DefEqTerm {
            source: DefEqSource::Original(side),
            root,
        }
    }

    const fn side(self) -> DefEqSide {
        match self.source {
            DefEqSource::Original(side) | DefEqSource::Generated { side, .. } => side,
        }
    }

    fn location(self) -> DefEqLocation {
        let generation = match self.source {
            DefEqSource::Original(_) => 0,
            DefEqSource::Generated { index, .. } => u64::from(index).saturating_add(1),
        };
        DefEqLocation {
            side: self.side(),
            generation,
            index: self.root.index(),
        }
    }
}

enum SlowHalt {
    Stop(Box<DefEqStop>),
    Refusal {
        side: DefEqSide,
        refusal: Box<WhnfRefusal>,
        progress: Box<DefEqProgress>,
    },
    Fault(DefEqFault),
}

struct SlowControl {
    budget: DefEqBudget,
    progress: DefEqProgress,
    polls: u64,
    spines: HashMap<DefEqTerm, spine::Demand, BuildHasherDefault<crate::whnf::memo::Fingerprinter>>,
    constant_lookup: crate::environment::ConstantLookupCache,
}

struct OffsetMaterialization {
    arena_nodes: u64,
    owned_units: u64,
}

impl SlowControl {
    fn new(budget: DefEqBudget, quick_comparisons: u64) -> SlowControl {
        SlowControl {
            budget,
            progress: DefEqProgress {
                quick_comparisons,
                ..DefEqProgress::default()
            },
            polls: 0,
            spines: HashMap::default(),
            constant_lookup: crate::environment::ConstantLookupCache::default(),
        }
    }

    fn poll(&mut self, cancelled: &mut dyn FnMut() -> bool) -> Result<(), SlowHalt> {
        self.polls = self.polls.saturating_add(1);
        if cancelled() {
            return Err(SlowHalt::Stop(Box::new(DefEqStop::Cancelled {
                polls: self.polls,
                progress: self.progress,
            })));
        }
        Ok(())
    }

    fn comparison(&mut self, cancelled: &mut dyn FnMut() -> bool) -> Result<(), SlowHalt> {
        self.poll(cancelled)?;
        let observed = self.progress.slow_comparisons.saturating_add(1);
        if observed > self.budget.max_slow_comparisons {
            return Err(SlowHalt::Stop(Box::new(DefEqStop::Resource {
                limit: DefEqLimit::SlowComparisons,
                allowed: self.budget.max_slow_comparisons,
                observed,
                progress: self.progress,
            })));
        }
        self.progress.slow_comparisons = observed;
        Ok(())
    }

    fn bound_index(&self, observed: u64) -> SlowHalt {
        SlowHalt::Stop(Box::new(DefEqStop::Resource {
            limit: DefEqLimit::BoundIndex,
            allowed: u64::from(MAX_BVAR_INDEX),
            observed,
            progress: self.progress,
        }))
    }

    fn nat_offset_step(&mut self) {
        self.progress.nat_offset_steps = self.progress.nat_offset_steps.saturating_add(1);
    }

    fn nat_offset_limb(&mut self, cancelled: &mut dyn FnMut() -> bool) -> Result<(), SlowHalt> {
        self.comparison(cancelled)?;
        self.progress.nat_offset_limb_steps = self.progress.nat_offset_limb_steps.saturating_add(1);
        Ok(())
    }

    fn prepare_offset_materialization(
        &mut self,
        arena_nodes: u64,
        owned_units: u64,
        cancelled: &mut dyn FnMut() -> bool,
    ) -> Result<OffsetMaterialization, SlowHalt> {
        self.poll(cancelled)?;
        let observed_nodes = self
            .progress
            .materialized_arena_nodes
            .saturating_add(arena_nodes);
        if observed_nodes > self.budget.max_materialized_arena_nodes {
            return Err(SlowHalt::Stop(Box::new(DefEqStop::Resource {
                limit: DefEqLimit::MaterializedArenaNodes,
                allowed: self.budget.max_materialized_arena_nodes,
                observed: observed_nodes,
                progress: self.progress,
            })));
        }
        let observed_units = self
            .progress
            .materialized_owned_units
            .saturating_add(owned_units);
        if observed_units > self.budget.max_materialized_owned_units {
            return Err(SlowHalt::Stop(Box::new(DefEqStop::Resource {
                limit: DefEqLimit::MaterializedOwnedUnits,
                allowed: self.budget.max_materialized_owned_units,
                observed: observed_units,
                progress: self.progress,
            })));
        }
        Ok(OffsetMaterialization {
            arena_nodes: observed_nodes,
            owned_units: observed_units,
        })
    }

    fn commit_offset_materialization(&mut self, admission: OffsetMaterialization) {
        self.progress.materialized_arena_nodes = admission.arena_nodes;
        self.progress.materialized_owned_units = admission.owned_units;
    }

    fn remaining_string_budget(&self) -> StringExpansionBudget {
        let mut budget = self.budget.string;
        budget.max_steps = budget.max_steps.saturating_sub(self.progress.string_steps);
        budget.max_code_points = budget
            .max_code_points
            .saturating_sub(self.progress.string_code_points);
        budget.max_arena_nodes = budget
            .max_arena_nodes
            .saturating_sub(self.progress.string_arena_nodes)
            .min(
                self.budget
                    .max_materialized_arena_nodes
                    .saturating_sub(self.progress.materialized_arena_nodes),
            );
        budget.max_owned_units = budget
            .max_owned_units
            .saturating_sub(self.progress.string_owned_units)
            .min(
                self.budget
                    .max_materialized_owned_units
                    .saturating_sub(self.progress.materialized_owned_units),
            );
        budget
    }

    fn absorb_string(&mut self, progress: StringExpansionProgress) {
        self.progress.string_steps = self.progress.string_steps.saturating_add(progress.steps);
        self.progress.string_code_points = self
            .progress
            .string_code_points
            .saturating_add(progress.code_points);
        self.progress.string_generated_arenas = self
            .progress
            .string_generated_arenas
            .saturating_add(progress.generated_arenas);
        self.progress.string_arena_nodes = self
            .progress
            .string_arena_nodes
            .saturating_add(progress.arena_nodes);
        self.progress.string_owned_units = self
            .progress
            .string_owned_units
            .saturating_add(progress.owned_units);
        self.progress.materialized_arena_nodes = self
            .progress
            .materialized_arena_nodes
            .saturating_add(progress.arena_nodes);
        self.progress.materialized_owned_units = self
            .progress
            .materialized_owned_units
            .saturating_add(progress.owned_units);
    }

    fn begin_normalization(
        &mut self,
        cancelled: &mut dyn FnMut() -> bool,
    ) -> Result<WhnfBudget, SlowHalt> {
        self.poll(cancelled)?;
        let observed = self.progress.normalizations.saturating_add(1);
        if observed > self.budget.max_normalizations {
            return Err(SlowHalt::Stop(Box::new(DefEqStop::Resource {
                limit: DefEqLimit::Normalizations,
                allowed: self.budget.max_normalizations,
                observed,
                progress: self.progress,
            })));
        }
        self.progress.normalizations = observed;
        Ok(WhnfBudget::new(
            self.budget
                .whnf
                .max_steps
                .saturating_sub(self.progress.whnf_steps),
            self.budget
                .whnf
                .max_reductions
                .saturating_sub(self.progress.whnf_reductions),
            self.budget.whnf.materialization,
        )
        .with_string(self.remaining_string_budget()))
    }

    fn absorb_whnf(
        &mut self,
        result: &crate::whnf::WhnfResult,
        cancelled: &mut dyn FnMut() -> bool,
    ) -> Result<(), SlowHalt> {
        self.absorb_string(result.string_progress);
        self.progress.whnf_steps = self.progress.whnf_steps.saturating_add(result.steps);
        self.progress.whnf_reductions = self
            .progress
            .whnf_reductions
            .saturating_add(result.reductions);
        self.progress.delta_unfolds = self
            .progress
            .delta_unfolds
            .saturating_add(result.delta_reductions);
        self.poll(cancelled)?;
        self.charge_materialized(&result.term)
    }

    fn absorb_whnf_unchanged(
        &mut self,
        steps: u64,
        reductions: u64,
        delta_reductions: u64,
        string_progress: StringExpansionProgress,
        cancelled: &mut dyn FnMut() -> bool,
    ) -> Result<(), SlowHalt> {
        self.absorb_string(string_progress);
        self.progress.whnf_steps = self.progress.whnf_steps.saturating_add(steps);
        self.progress.whnf_reductions = self.progress.whnf_reductions.saturating_add(reductions);
        self.progress.delta_unfolds = self.progress.delta_unfolds.saturating_add(delta_reductions);
        self.poll(cancelled)
    }

    /// Charge a term this conversion materialized, in arena nodes and in owned
    /// units, each against its budget. Every materialization is charged: a copy
    /// that is not charged is work the budget cannot bound.
    fn charge_materialized(&mut self, term: &WireExpr) -> Result<(), SlowHalt> {
        let produced =
            usize_units(term.nodes().len()).saturating_add(usize_units(term.levels().len()));
        let observed = self
            .progress
            .materialized_arena_nodes
            .saturating_add(produced);
        if observed > self.budget.max_materialized_arena_nodes {
            return Err(SlowHalt::Stop(Box::new(DefEqStop::Resource {
                limit: DefEqLimit::MaterializedArenaNodes,
                allowed: self.budget.max_materialized_arena_nodes,
                observed,
                progress: self.progress,
            })));
        }
        self.progress.materialized_arena_nodes = observed;
        let produced_units = term.owned_units();
        let observed = self
            .progress
            .materialized_owned_units
            .saturating_add(produced_units);
        if observed > self.budget.max_materialized_owned_units {
            return Err(SlowHalt::Stop(Box::new(DefEqStop::Resource {
                limit: DefEqLimit::MaterializedOwnedUnits,
                allowed: self.budget.max_materialized_owned_units,
                observed,
                progress: self.progress,
            })));
        }
        self.progress.materialized_owned_units = observed;
        Ok(())
    }

    fn remaining_nat_budget(&self) -> NatReductionBudget {
        let mut budget = self.budget.nat;
        budget.max_steps = budget
            .max_steps
            .saturating_sub(self.progress.nat_reduction_steps);
        budget.max_work_items = budget
            .max_work_items
            .saturating_sub(self.progress.nat_work_items);
        budget.max_generated_arenas = budget
            .max_generated_arenas
            .saturating_sub(self.progress.nat_generated_arenas)
            .min(
                self.budget
                    .max_normalizations
                    .saturating_sub(self.progress.normalizations),
            );
        budget.max_materialized_arena_nodes = budget
            .max_materialized_arena_nodes
            .saturating_sub(self.progress.materialized_arena_nodes)
            .min(
                self.budget
                    .max_materialized_arena_nodes
                    .saturating_sub(self.progress.materialized_arena_nodes),
            );
        budget.max_materialized_owned_units = budget
            .max_materialized_owned_units
            .saturating_sub(self.progress.materialized_owned_units)
            .min(
                self.budget
                    .max_materialized_owned_units
                    .saturating_sub(self.progress.materialized_owned_units),
            );
        budget.max_output_units = budget
            .max_output_units
            .saturating_sub(self.progress.nat_output_units);
        budget.whnf.max_steps = budget
            .whnf
            .max_steps
            .saturating_sub(self.progress.whnf_steps);
        budget.whnf.max_reductions = budget
            .whnf
            .max_reductions
            .saturating_sub(self.progress.whnf_reductions);
        budget.numeric.max_steps = budget
            .numeric
            .max_steps
            .saturating_sub(self.progress.nat_numeric_steps);
        budget.numeric.max_materialized_limbs = budget
            .numeric
            .max_materialized_limbs
            .saturating_sub(self.progress.nat_numeric_materialized_limbs);
        budget
    }

    fn absorb_nat(&mut self, progress: NatReductionProgress) {
        self.progress.nat_reduction_steps = self
            .progress
            .nat_reduction_steps
            .saturating_add(progress.steps);
        self.progress.nat_work_items = self
            .progress
            .nat_work_items
            .saturating_add(progress.work_items);
        self.progress.nat_generated_arenas = self
            .progress
            .nat_generated_arenas
            .saturating_add(progress.generated_arenas);
        self.progress.normalizations = self
            .progress
            .normalizations
            .saturating_add(progress.generated_arenas);
        self.progress.whnf_steps = self.progress.whnf_steps.saturating_add(progress.whnf_steps);
        self.progress.whnf_reductions = self
            .progress
            .whnf_reductions
            .saturating_add(progress.whnf_reductions);
        self.progress.delta_unfolds = self
            .progress
            .delta_unfolds
            .saturating_add(progress.delta_unfolds);
        self.progress.nat_numeric_steps = self
            .progress
            .nat_numeric_steps
            .saturating_add(progress.numeric_steps);
        self.progress.nat_numeric_materialized_limbs = self
            .progress
            .nat_numeric_materialized_limbs
            .saturating_add(progress.numeric_materialized_limbs);
        self.progress.nat_reductions = self
            .progress
            .nat_reductions
            .saturating_add(progress.numeric_reductions);
        self.progress.materialized_arena_nodes = self
            .progress
            .materialized_arena_nodes
            .saturating_add(progress.materialized_arena_nodes);
        self.progress.materialized_owned_units = self
            .progress
            .materialized_owned_units
            .saturating_add(progress.materialized_owned_units);
        self.progress.nat_output_units = self
            .progress
            .nat_output_units
            .saturating_add(progress.output_units);
    }

    fn remaining_defeq_budget(&self) -> DefEqBudget {
        let mut budget = self.budget;
        budget.max_slow_comparisons = self
            .budget
            .max_slow_comparisons
            .saturating_sub(self.progress.slow_comparisons);
        budget.max_normalizations = self
            .budget
            .max_normalizations
            .saturating_sub(self.progress.normalizations);
        budget.max_materialized_arena_nodes = self
            .budget
            .max_materialized_arena_nodes
            .saturating_sub(self.progress.materialized_arena_nodes);
        budget.max_materialized_owned_units = self
            .budget
            .max_materialized_owned_units
            .saturating_sub(self.progress.materialized_owned_units);
        budget.quick.max_comparisons = self
            .budget
            .quick
            .max_comparisons
            .saturating_sub(self.progress.quick_comparisons);
        budget.whnf.max_steps = self
            .budget
            .whnf
            .max_steps
            .saturating_sub(self.progress.whnf_steps);
        budget.whnf.max_reductions = self
            .budget
            .whnf
            .max_reductions
            .saturating_sub(self.progress.whnf_reductions);
        budget
    }

    fn absorb_defeq_progress(&mut self, progress: &DefEqProgress) {
        self.progress.quick_comparisons = self
            .progress
            .quick_comparisons
            .saturating_add(progress.quick_comparisons);
        self.progress.slow_comparisons = self
            .progress
            .slow_comparisons
            .saturating_add(progress.slow_comparisons);
        self.progress.normalizations = self
            .progress
            .normalizations
            .saturating_add(progress.normalizations);
        self.progress.whnf_steps = self.progress.whnf_steps.saturating_add(progress.whnf_steps);
        self.progress.whnf_reductions = self
            .progress
            .whnf_reductions
            .saturating_add(progress.whnf_reductions);
        self.progress.delta_unfolds = self
            .progress
            .delta_unfolds
            .saturating_add(progress.delta_unfolds);
        self.progress.nat_offset_steps = self
            .progress
            .nat_offset_steps
            .saturating_add(progress.nat_offset_steps);
        self.progress.nat_offset_limb_steps = self
            .progress
            .nat_offset_limb_steps
            .saturating_add(progress.nat_offset_limb_steps);
        self.progress.nat_reduction_steps = self
            .progress
            .nat_reduction_steps
            .saturating_add(progress.nat_reduction_steps);
        self.progress.nat_work_items = self
            .progress
            .nat_work_items
            .saturating_add(progress.nat_work_items);
        self.progress.nat_generated_arenas = self
            .progress
            .nat_generated_arenas
            .saturating_add(progress.nat_generated_arenas);
        self.progress.nat_numeric_steps = self
            .progress
            .nat_numeric_steps
            .saturating_add(progress.nat_numeric_steps);
        self.progress.nat_numeric_materialized_limbs = self
            .progress
            .nat_numeric_materialized_limbs
            .saturating_add(progress.nat_numeric_materialized_limbs);
        self.progress.nat_reductions = self
            .progress
            .nat_reductions
            .saturating_add(progress.nat_reductions);
        self.progress.nat_output_units = self
            .progress
            .nat_output_units
            .saturating_add(progress.nat_output_units);
        self.progress.string_steps = self
            .progress
            .string_steps
            .saturating_add(progress.string_steps);
        self.progress.string_code_points = self
            .progress
            .string_code_points
            .saturating_add(progress.string_code_points);
        self.progress.string_generated_arenas = self
            .progress
            .string_generated_arenas
            .saturating_add(progress.string_generated_arenas);
        self.progress.string_arena_nodes = self
            .progress
            .string_arena_nodes
            .saturating_add(progress.string_arena_nodes);
        self.progress.string_owned_units = self
            .progress
            .string_owned_units
            .saturating_add(progress.string_owned_units);
        self.progress.materialized_arena_nodes = self
            .progress
            .materialized_arena_nodes
            .saturating_add(progress.materialized_arena_nodes);
        self.progress.materialized_owned_units = self
            .progress
            .materialized_owned_units
            .saturating_add(progress.materialized_owned_units);
    }
}

/// A term this comparison produced. `copied` marks the whnf module's own copy
/// of a term, as a normalization reported it (`WhnfInput::Copied`); normalizing
/// it again needs no input copy.
struct Generated {
    term: Arc<WireExpr>,
    copied: bool,
}

/// Live-node threshold above which `GeneratedPool::sweep_unreachable` drops
/// intermediate arenas no longer referenced by `run_slow`'s `pending` stack.
const COMPACT_GENERATED_NODES: usize = 1 << 19;

/// Monotonically-indexed arena pool for `run_slow`: indices never recycle (so
/// `seen` and `DefEqLocation` stay unique and deterministic), while unreachable
/// generations are dropped in place to keep peak memory proportional to the
/// live `pending` frontier rather than total normalizations.
#[derive(Default)]
struct GeneratedPool {
    entries: Vec<Option<Generated>>,
    live_nodes: usize,
}

impl GeneratedPool {
    fn push(&mut self, term: WireExpr, copied: bool) -> usize {
        let index = self.entries.len();
        self.live_nodes = self.live_nodes.saturating_add(term.nodes().len());
        self.entries.push(Some(Generated {
            term: Arc::new(term),
            copied,
        }));
        index
    }

    fn sweep_unreachable(&mut self, pending: &[PendingPair]) {
        if self.live_nodes <= COMPACT_GENERATED_NODES {
            return;
        }
        let mut live = vec![false; self.entries.len()];
        for &(left_ref, right_ref, ..) in pending {
            for term_ref in [left_ref, right_ref] {
                if let DefEqSource::Generated { index, .. } = term_ref.source
                    && let Some(slot) = live.get_mut(index as usize)
                {
                    *slot = true;
                }
            }
        }
        let mut remaining_nodes = 0_usize;
        for (slot, &keep) in self.entries.iter_mut().zip(&live) {
            if !keep {
                *slot = None;
            } else if let Some(entry) = slot.as_ref() {
                remaining_nodes = remaining_nodes.saturating_add(entry.term.nodes().len());
            }
        }
        self.live_nodes = remaining_nodes;
    }
}

impl std::ops::Deref for GeneratedPool {
    type Target = [Option<Generated>];

    fn deref(&self) -> &Self::Target {
        &self.entries
    }
}

fn generated_entry(
    generated: &[Option<Generated>],
    index: usize,
    side: DefEqSide,
) -> Result<&Generated, SlowHalt> {
    generated
        .get(index)
        .and_then(Option::as_ref)
        .ok_or(SlowHalt::Fault(DefEqFault::MissingGeneratedArena {
            side,
            generation: usize_units(index).saturating_add(1),
        }))
}

fn source_term<'a>(
    reference: DefEqTerm,
    left: &'a WireExpr,
    right: &'a WireExpr,
    generated: &'a [Option<Generated>],
) -> Result<&'a WireExpr, SlowHalt> {
    match reference.source {
        DefEqSource::Original(DefEqSide::Left) => Ok(left),
        DefEqSource::Original(DefEqSide::Right) => Ok(right),
        DefEqSource::Generated { index, side } => {
            Ok(&generated_entry(generated, index as usize, side)?.term)
        }
    }
}

#[derive(Clone, Copy)]
struct TermSources<'a> {
    left: &'a WireExpr,
    right: &'a WireExpr,
    generated: &'a [Option<Generated>],
}

impl<'a> TermSources<'a> {
    fn new(
        left: &'a WireExpr,
        right: &'a WireExpr,
        generated: &'a [Option<Generated>],
    ) -> TermSources<'a> {
        TermSources {
            left,
            right,
            generated,
        }
    }

    fn source(self, reference: DefEqTerm) -> Result<&'a WireExpr, SlowHalt> {
        source_term(reference, self.left, self.right, self.generated)
    }

    /// The term as a whnf input: a generated term a normalization reported as
    /// the whnf module's own copy is handed over as such.
    fn whnf_input(self, reference: DefEqTerm) -> Result<WhnfInput<'a>, SlowHalt> {
        if let DefEqSource::Generated { index, side } = reference.source {
            let entry = generated_entry(self.generated, index as usize, side)?;
            if entry.copied {
                return Ok(WhnfInput::CopiedWithinBudget(&entry.term));
            }
        }
        Ok(WhnfInput::from_term(self.source(reference)?))
    }
}

fn slow_node<'a>(
    reference: DefEqTerm,
    left: &'a WireExpr,
    right: &'a WireExpr,
    generated: &'a [Option<Generated>],
) -> Result<(&'a WireExpr, &'a ExprNode), SlowHalt> {
    let term = source_term(reference, left, right, generated)?;
    let node = term
        .node(reference.root)
        .ok_or(SlowHalt::Fault(DefEqFault::MissingExpression {
            location: reference.location(),
        }))?;
    Ok((term, node))
}

fn child(parent: DefEqTerm, child: ExprId) -> Result<DefEqTerm, SlowHalt> {
    if child.index() >= parent.root.index() {
        return Err(SlowHalt::Fault(
            DefEqFault::NonBackwardExpressionReference {
                parent: parent.location(),
                child: child.index(),
            },
        ));
    }
    Ok(DefEqTerm {
        source: parent.source,
        root: child,
    })
}

enum PairAction {
    Done,
    /// The same comparison with metadata stripped: not a decomposition.
    Strip((DefEqTerm, DefEqTerm)),
    Push1((DefEqTerm, DefEqTerm)),
    Push2 {
        first: (DefEqTerm, DefEqTerm),
        second: (DefEqTerm, DefEqTerm),
        injective: bool,
    },
    NotEqual(DefEqMismatch),
    Normalize(DefEqDeferred),
}

fn defer_pair(
    left: DefEqTerm,
    right: DefEqTerm,
    left_node: &ExprNode,
    right_node: &ExprNode,
) -> PairAction {
    PairAction::Normalize(DefEqDeferred {
        left: left.location(),
        right: right.location(),
        left_class: expression_class(left_node),
        right_class: expression_class(right_node),
    })
}

/// Dump the surviving pair of a typed deferral under FLN_CHECKER_TRACE. The
/// `DefEqDeferred` need references the GENERATED arenas, which are dropped
/// before any caller-side hook could print them, so an item-126-class
/// deferral is invisible at the surface without this dump.
fn trace_unresolved(
    need: &DefEqDeferred,
    left_reference: DefEqTerm,
    right_reference: DefEqTerm,
    left: &WireExpr,
    right: &WireExpr,
    generated: &[Option<Generated>],
) {
    if std::env::var_os("FLN_CHECKER_TRACE").is_none() {
        return;
    }
    let sources = TermSources::new(left, right, generated);
    eprintln!(
        "fln-checker: defeq unresolved need left={:?} right={:?}",
        need.left, need.right
    );
    if let Ok(term) = sources.source(left_reference) {
        eprintln!(
            "fln-checker: defeq unresolved LEFT root={} arena: {:?}",
            left_reference.root.index(),
            term.nodes()
        );
    }
    if let Ok(term) = sources.source(right_reference) {
        eprintln!(
            "fln-checker: defeq unresolved RIGHT root={} arena: {:?}",
            right_reference.root.index(),
            term.nodes()
        );
    }
}

fn compare_pair(
    left_reference: DefEqTerm,
    right_reference: DefEqTerm,
    sources: TermSources<'_>,
    context: &WhnfContext,
    after_core: bool,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<PairAction, SlowHalt> {
    let (left_term, left_node) = slow_node(
        left_reference,
        sources.left,
        sources.right,
        sources.generated,
    )?;
    let (right_term, right_node) = slow_node(
        right_reference,
        sources.left,
        sources.right,
        sources.generated,
    )?;

    match (left_node, right_node) {
        (
            ExprNode::Metadata {
                expression: left_expression,
                ..
            },
            ExprNode::Metadata {
                expression: right_expression,
                ..
            },
        ) => {
            return Ok(PairAction::Strip((
                child(left_reference, *left_expression)?,
                child(right_reference, *right_expression)?,
            )));
        }
        (
            ExprNode::Metadata {
                expression: left_expression,
                ..
            },
            _,
        ) => {
            return Ok(PairAction::Strip((
                child(left_reference, *left_expression)?,
                right_reference,
            )));
        }
        (
            _,
            ExprNode::Metadata {
                expression: right_expression,
                ..
            },
        ) => {
            return Ok(PairAction::Strip((
                left_reference,
                child(right_reference, *right_expression)?,
            )));
        }
        _ => {}
    }

    match (left_node, right_node) {
        (ExprNode::Bound { index: left }, ExprNode::Bound { index: right }) if left == right => {
            Ok(PairAction::Done)
        }
        (ExprNode::Free { name: left }, ExprNode::Free { name: right }) if left == right => {
            Ok(PairAction::Done)
        }
        (ExprNode::Meta { name: left }, ExprNode::Meta { name: right }) if left == right => {
            Ok(PairAction::Done)
        }
        (ExprNode::Sort { .. }, ExprNode::Forall { .. })
        | (ExprNode::Forall { .. }, ExprNode::Sort { .. }) => {
            // Neither head reduces, and a universe cannot be a proof. The
            // caller still defers a mismatch found by speculative congruence.
            Ok(PairAction::NotEqual(DefEqMismatch::SortForall {
                left: left_reference.location(),
                right: right_reference.location(),
            }))
        }
        (ExprNode::Sort { level: left_level }, ExprNode::Sort { level: right_level }) => {
            let equal = level_roots_equal(
                left_term.levels(),
                *left_level,
                right_term.levels(),
                *right_level,
            )
            .map_err(|error| {
                SlowHalt::Fault(DefEqFault::Universe {
                    left: left_reference.location(),
                    right: right_reference.location(),
                    error,
                })
            })?;
            if equal {
                Ok(PairAction::Done)
            } else {
                Ok(PairAction::NotEqual(DefEqMismatch::SortLevels {
                    left: left_reference.location(),
                    right: right_reference.location(),
                }))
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
                let equal = level_roots_equal(
                    left_term.levels(),
                    *left_level,
                    right_term.levels(),
                    *right_level,
                )
                .map_err(|error| {
                    SlowHalt::Fault(DefEqFault::Universe {
                        left: left_reference.location(),
                        right: right_reference.location(),
                        error,
                    })
                })?;
                if !equal {
                    return Ok(defer_pair(
                        left_reference,
                        right_reference,
                        left_node,
                        right_node,
                    ));
                }
            }
            Ok(PairAction::Done)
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
            if control.spine_head_reduces(
                left_reference,
                sources,
                context,
                !after_core,
                cancelled,
            )? || control.spine_head_reduces(
                right_reference,
                sources,
                context,
                !after_core,
                cancelled,
            )? {
                return Ok(defer_pair(
                    left_reference,
                    right_reference,
                    left_node,
                    right_node,
                ));
            }
            // An inductive type former is rigid and its result is a type,
            // including its partially applied prefixes. It cannot be equated
            // by proof irrelevance or discard a differing argument. The spine
            // scan already checked universe and term arity under this budget.
            let injective = matches!(
                control.spines.get(&left_reference),
                Some(spine::Demand::Inductive { .. })
            ) && matches!(
                control.spines.get(&right_reference),
                Some(spine::Demand::Inductive { .. })
            );
            if injective
                && let (Some(left_head), Some(right_head)) = (
                    saturated_inductive_head(left_reference, sources, context, control, cancelled)?,
                    saturated_inductive_head(
                        right_reference,
                        sources,
                        context,
                        control,
                        cancelled,
                    )?,
                )
                && left_head != right_head
            {
                return Ok(PairAction::NotEqual(DefEqMismatch::InductiveHeads {
                    left: left_reference.location(),
                    right: right_reference.location(),
                }));
            }
            if !injective {
                let left_sat_ind = matches!(
                    control.spines.get(&left_reference),
                    Some(spine::Demand::Inductive { remaining: 0, .. })
                );
                let right_sat_ind = matches!(
                    control.spines.get(&right_reference),
                    Some(spine::Demand::Inductive { remaining: 0, .. })
                );
                if (left_sat_ind
                    && has_rigid_var_head(right_reference, sources, context, control, cancelled)?)
                    || (right_sat_ind
                        && has_rigid_var_head(
                            left_reference,
                            sources,
                            context,
                            control,
                            cancelled,
                        )?)
                {
                    return Ok(PairAction::NotEqual(DefEqMismatch::RigidTypeVar {
                        left: left_reference.location(),
                        right: right_reference.location(),
                    }));
                }
                let left_ctor_demand = matches!(
                    control.spines.get(&left_reference),
                    Some(spine::Demand::Constructor)
                );
                let right_ctor_demand = matches!(
                    control.spines.get(&right_reference),
                    Some(spine::Demand::Constructor)
                );
                if left_ctor_demand || right_ctor_demand {
                    let left_ctor = if left_ctor_demand {
                        saturated_non_prop_multi_ctor(
                            left_reference,
                            sources,
                            context,
                            control,
                            cancelled,
                        )?
                    } else {
                        None
                    };
                    let right_ctor = if right_ctor_demand {
                        saturated_non_prop_multi_ctor(
                            right_reference,
                            sources,
                            context,
                            control,
                            cancelled,
                        )?
                    } else {
                        None
                    };
                    match (&left_ctor, &right_ctor) {
                        (Some(a), Some(b)) if a != b => {
                            return Ok(PairAction::NotEqual(DefEqMismatch::DataConstructors {
                                left: left_reference.location(),
                                right: right_reference.location(),
                            }));
                        }
                        (Some(_), None)
                            if right_sat_ind
                                || has_rigid_var_head(
                                    right_reference,
                                    sources,
                                    context,
                                    control,
                                    cancelled,
                                )? =>
                        {
                            return Ok(PairAction::NotEqual(DefEqMismatch::DataConstructorVar {
                                left: left_reference.location(),
                                right: right_reference.location(),
                            }));
                        }
                        (None, Some(_))
                            if left_sat_ind
                                || has_rigid_var_head(
                                    left_reference,
                                    sources,
                                    context,
                                    control,
                                    cancelled,
                                )? =>
                        {
                            return Ok(PairAction::NotEqual(DefEqMismatch::DataConstructorVar {
                                left: left_reference.location(),
                                right: right_reference.location(),
                            }));
                        }
                        _ => {}
                    }
                }
            }
            Ok(PairAction::Push2 {
                first: (
                    child(left_reference, *left_function)?,
                    child(right_reference, *right_function)?,
                ),
                second: (
                    child(left_reference, *left_argument)?,
                    child(right_reference, *right_argument)?,
                ),
                injective,
            })
        }
        (
            ExprNode::Lambda {
                binder_type: left_type,
                body: left_body,
                ..
            },
            ExprNode::Lambda {
                binder_type: right_type,
                body: right_body,
                ..
            },
        )
        | (
            ExprNode::Forall {
                binder_type: left_type,
                body: left_body,
                ..
            },
            ExprNode::Forall {
                binder_type: right_type,
                body: right_body,
                ..
            },
        ) => Ok(PairAction::Push2 {
            first: (
                child(left_reference, *left_type)?,
                child(right_reference, *right_type)?,
            ),
            second: (
                child(left_reference, *left_body)?,
                child(right_reference, *right_body)?,
            ),
            // Pi types are injective in their domains and opened bodies.
            // Lambdas may instead be proofs of a proposition.
            injective: matches!(left_node, ExprNode::Forall { .. }),
        }),
        (ExprNode::Let { .. }, ExprNode::Let { .. }) => Ok(defer_pair(
            left_reference,
            right_reference,
            left_node,
            right_node,
        )),
        (
            ExprNode::NatLiteral {
                limbs_le: left_limbs,
            },
            ExprNode::NatLiteral {
                limbs_le: right_limbs,
            },
        ) => {
            if left_limbs == right_limbs {
                Ok(PairAction::Done)
            } else {
                Ok(PairAction::NotEqual(DefEqMismatch::NatLiterals {
                    left: left_reference.location(),
                    right: right_reference.location(),
                }))
            }
        }
        (ExprNode::StringLiteral(left_value), ExprNode::StringLiteral(right_value)) => {
            if left_value == right_value {
                Ok(PairAction::Done)
            } else {
                Ok(PairAction::NotEqual(DefEqMismatch::StringLiterals {
                    left: left_reference.location(),
                    right: right_reference.location(),
                }))
            }
        }
        (
            ExprNode::Projection {
                structure_name: left_structure,
                index: left_index,
                expression: left_expression,
            },
            ExprNode::Projection {
                structure_name: right_structure,
                index: right_index,
                expression: right_expression,
            },
        ) if left_structure == right_structure && left_index == right_index => {
            if control.spine_head_reduces(
                left_reference,
                sources,
                context,
                !after_core,
                cancelled,
            )? || control.spine_head_reduces(
                right_reference,
                sources,
                context,
                !after_core,
                cancelled,
            )? {
                return Ok(defer_pair(
                    left_reference,
                    right_reference,
                    left_node,
                    right_node,
                ));
            }
            Ok(PairAction::Push1((
                child(left_reference, *left_expression)?,
                child(right_reference, *right_expression)?,
            )))
        }
        _ => Ok(defer_pair(
            left_reference,
            right_reference,
            left_node,
            right_node,
        )),
    }
}

fn wire_name_is_two(name: &WireName, namespace: &str, leaf: &str) -> bool {
    matches!(
        name.parts(),
        [NamePart::Text(actual_namespace), NamePart::Text(actual_leaf)]
            if actual_namespace == namespace && actual_leaf == leaf
    )
}

#[derive(Clone, Copy)]
enum NatOffsetShape {
    Zero,
    Successor(NatPredecessor),
    Other,
}

#[derive(Clone, Copy)]
enum NatPredecessor {
    Symbolic(DefEqTerm),
    Literal(DefEqTerm),
}

enum NatOffsetAction {
    NoMatch,
    Equal,
    NotEqual(DefEqMismatch),
    Peel(DefEqTerm, DefEqTerm),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum NatOffsetContext {
    Fresh,
    PairedPeel,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum StringComparisonContext {
    Ordinary,
    MatchedExpansion,
}

fn nat_offset_shape(
    reference: DefEqTerm,
    sources: TermSources<'_>,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<NatOffsetShape, SlowHalt> {
    control.comparison(cancelled)?;
    let term = sources.source(reference)?;
    let node = term
        .node(reference.root)
        .ok_or(SlowHalt::Fault(DefEqFault::MissingExpression {
            location: reference.location(),
        }))?;
    match node {
        ExprNode::NatLiteral { limbs_le } => {
            if limbs_le.is_empty() {
                Ok(NatOffsetShape::Zero)
            } else if limbs_le.last() == Some(&0) {
                Err(SlowHalt::Fault(DefEqFault::NonCanonicalNatLiteral {
                    location: reference.location(),
                }))
            } else {
                Ok(NatOffsetShape::Successor(NatPredecessor::Literal(
                    reference,
                )))
            }
        }
        ExprNode::Constant { name, levels }
            if levels.is_empty() && wire_name_is_two(name, "Nat", "zero") =>
        {
            Ok(NatOffsetShape::Zero)
        }
        ExprNode::Apply { function, argument } => {
            let function_reference = child(reference, *function)?;
            let function_node =
                term.node(*function)
                    .ok_or(SlowHalt::Fault(DefEqFault::MissingExpression {
                        location: function_reference.location(),
                    }))?;
            if matches!(
                function_node,
                ExprNode::Constant { name, levels }
                    if levels.is_empty() && wire_name_is_two(name, "Nat", "succ")
            ) {
                Ok(NatOffsetShape::Successor(NatPredecessor::Symbolic(child(
                    reference, *argument,
                )?)))
            } else {
                Ok(NatOffsetShape::Other)
            }
        }
        ExprNode::Bound { .. }
        | ExprNode::Free { .. }
        | ExprNode::Meta { .. }
        | ExprNode::Sort { .. }
        | ExprNode::Constant { .. }
        | ExprNode::Lambda { .. }
        | ExprNode::Forall { .. }
        | ExprNode::Let { .. }
        | ExprNode::StringLiteral(_)
        | ExprNode::Metadata { .. }
        | ExprNode::Projection { .. } => Ok(NatOffsetShape::Other),
    }
}

fn materialize_nat_literal_predecessor(
    reference: DefEqTerm,
    sources: TermSources<'_>,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<WireExpr, SlowHalt> {
    let term = sources.source(reference)?;
    let node = term
        .node(reference.root)
        .ok_or(SlowHalt::Fault(DefEqFault::MissingExpression {
            location: reference.location(),
        }))?;
    let ExprNode::NatLiteral { limbs_le } = node else {
        return Err(SlowHalt::Fault(DefEqFault::NonCanonicalNatLiteral {
            location: reference.location(),
        }));
    };
    if limbs_le.is_empty() || limbs_le.last() == Some(&0) {
        return Err(SlowHalt::Fault(DefEqFault::NonCanonicalNatLiteral {
            location: reference.location(),
        }));
    }

    let mut first_nonzero = None;
    for (index, limb) in limbs_le.iter().enumerate() {
        control.nat_offset_limb(cancelled)?;
        if *limb != 0 {
            first_nonzero = Some(index);
            break;
        }
    }
    let first_nonzero =
        first_nonzero.ok_or(SlowHalt::Fault(DefEqFault::NonCanonicalNatLiteral {
            location: reference.location(),
        }))?;
    let last = limbs_le.len() - 1;
    let output_len = if first_nonzero == last && limbs_le[last] == 1 {
        last
    } else {
        limbs_le.len()
    };
    let admission = control.prepare_offset_materialization(
        1,
        1_u64.saturating_add(usize_units(output_len)),
        cancelled,
    )?;

    let mut predecessor = Vec::with_capacity(output_len);
    for (index, limb) in limbs_le.iter().copied().take(output_len).enumerate() {
        control.nat_offset_limb(cancelled)?;
        predecessor.push(if index < first_nonzero {
            u64::MAX
        } else if index == first_nonzero {
            limb - 1
        } else {
            limb
        });
    }
    let root =
        ExprId::from_index(0).ok_or(SlowHalt::Fault(DefEqFault::NonCanonicalNatLiteral {
            location: reference.location(),
        }))?;
    control.commit_offset_materialization(admission);
    Ok(WireExpr::from_parts(
        vec![ExprNode::NatLiteral {
            limbs_le: predecessor.into(),
        }],
        Vec::new(),
        root,
    ))
}

fn resolve_nat_predecessor(
    predecessor: NatPredecessor,
    side: DefEqSide,
    left: &WireExpr,
    right: &WireExpr,
    generated: &mut GeneratedPool,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<DefEqTerm, SlowHalt> {
    match predecessor {
        NatPredecessor::Symbolic(reference) => Ok(reference),
        NatPredecessor::Literal(reference) => {
            let predecessor = materialize_nat_literal_predecessor(
                reference,
                TermSources::new(left, right, generated),
                control,
                cancelled,
            )?;
            Ok(retain_generated(generated, side, predecessor))
        }
    }
}

fn nat_offset_action(
    references: (DefEqTerm, DefEqTerm),
    left: &WireExpr,
    right: &WireExpr,
    generated: &mut GeneratedPool,
    offset_context: NatOffsetContext,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<NatOffsetAction, SlowHalt> {
    let (left_reference, right_reference) = references;
    let left_shape = nat_offset_shape(
        left_reference,
        TermSources::new(left, right, generated),
        control,
        cancelled,
    )?;
    let right_shape = nat_offset_shape(
        right_reference,
        TermSources::new(left, right, generated),
        control,
        cancelled,
    )?;
    match (left_shape, right_shape) {
        (NatOffsetShape::Zero, NatOffsetShape::Zero) => Ok(NatOffsetAction::Equal),
        (NatOffsetShape::Zero, NatOffsetShape::Successor(_))
        | (NatOffsetShape::Successor(_), NatOffsetShape::Zero)
            if offset_context == NatOffsetContext::PairedPeel =>
        {
            Ok(NatOffsetAction::NotEqual(DefEqMismatch::NatOffsets {
                left: left_reference.location(),
                right: right_reference.location(),
            }))
        }
        (
            NatOffsetShape::Successor(left_predecessor),
            NatOffsetShape::Successor(right_predecessor),
        ) => {
            control.nat_offset_step();
            let next_left = resolve_nat_predecessor(
                left_predecessor,
                DefEqSide::Left,
                left,
                right,
                generated,
                control,
                cancelled,
            )?;
            let next_right = resolve_nat_predecessor(
                right_predecessor,
                DefEqSide::Right,
                left,
                right,
                generated,
                control,
                cancelled,
            )?;
            Ok(NatOffsetAction::Peel(next_left, next_right))
        }
        _ => Ok(NatOffsetAction::NoMatch),
    }
}

fn definition_height(
    reference: DefEqTerm,
    sources: TermSources<'_>,
    context: &WhnfContext,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<Option<(u8, u32)>, SlowHalt> {
    Ok(definition_height_through(reference, sources, context, control, cancelled)?.0)
}

/// [`definition_height`], also reporting whether the application's head is a
/// projection (the height is then its structure's).
fn definition_height_through(
    reference: DefEqTerm,
    sources: TermSources<'_>,
    context: &WhnfContext,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<(Option<(u8, u32)>, bool), SlowHalt> {
    let term = sources.source(reference)?;
    let mut current = reference;
    let mut through_projection = false;
    loop {
        control.comparison(cancelled)?;
        let node =
            term.node(current.root)
                .ok_or(SlowHalt::Fault(DefEqFault::MissingExpression {
                    location: current.location(),
                }))?;
        match node {
            ExprNode::Apply { function, .. } => {
                current = child(current, *function)?;
            }
            ExprNode::Metadata { expression, .. } => {
                current = child(current, *expression)?;
            }
            ExprNode::Projection { expression, .. } => {
                // A stuck projection demands its major premise. Its next
                // delta step is the definition at that premise's head, not
                // the projection node itself. WHNF still checks the structure,
                // constructor and field before reducing the projection.
                through_projection = true;
                current = child(current, *expression)?;
            }
            ExprNode::Constant { name, .. } => {
                return Ok((
                    control
                        .constant_lookup
                        .find(context.constants(), name)
                        .and_then(|constant| context.delta_body(constant))
                        .map(|definition| definition.hint().delta_priority()),
                    through_projection,
                ));
            }
            ExprNode::Bound { .. }
            | ExprNode::Free { .. }
            | ExprNode::Meta { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Lambda { .. }
            | ExprNode::Forall { .. }
            | ExprNode::Let { .. }
            | ExprNode::NatLiteral { .. }
            | ExprNode::StringLiteral(_) => return Ok((None, through_projection)),
        }
    }
}

type PendingPair = (
    DefEqTerm,
    DefEqTerm,
    NatOffsetContext,
    StringComparisonContext,
    bool,
);

/// Each side's definition priority, `None` when it does not unfold.
type HeightPair = (Option<(u8, u32)>, Option<(u8, u32)>);

/// The heights for one lazy delta step, applying first the pin's rule for a
/// projection side (vendored `type_checker.cpp:903-928`): when exactly one side
/// is headed by an unfoldable constant and the other is a projection
/// application, the pin reduces the projection side, and unfolds the constant
/// side only if that makes no progress. [`definition_height`] gives a
/// projection its structure's height, so without the rule both sides unfold:
/// `Nat.add x 2048` against `instHAdd.1 y 2048` then walks `Nat.add`'s
/// structural recursion over 2048 (`Char.succ?_eq._proof_1_13`), where the pin
/// reaches `Nat.add y 2048` and compares arguments.
///
/// `None` means the reduced pair is pending; otherwise the heights select the
/// sides to unfold. Out of line so `run_slow`'s frame stays small for the
/// small-stack conversion rigs.
#[inline(never)]
fn lazy_delta_heights(
    (left_reference, right_reference): (DefEqTerm, DefEqTerm),
    (left, right): (&WireExpr, &WireExpr),
    generated: &mut GeneratedPool,
    (pending, offset_context, _string_context, decomposed): (
        &mut Vec<PendingPair>,
        NatOffsetContext,
        StringComparisonContext,
        bool,
    ),
    context: &WhnfContext,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<Option<HeightPair>, SlowHalt> {
    let (left_height, left_projection) = definition_height_through(
        left_reference,
        TermSources::new(left, right, generated),
        context,
        control,
        cancelled,
    )?;
    let (right_height, right_projection) = definition_height_through(
        right_reference,
        TermSources::new(left, right, generated),
        context,
        control,
        cancelled,
    )?;
    let left_delta = left_height.is_some() && !left_projection;
    let right_delta = right_height.is_some() && !right_projection;
    // Both sides unfold at the same height next. The pin's
    // `lazy_delta_reduction_step` asks `quick_is_def_eq` of the pair each step
    // leaves (vendored type_checker.cpp:954-958), and that first asks its
    // equivalence manager, which falls back to structural equality
    // (type_checker.cpp:759-761, equiv_manager.cpp:56-115): two identical terms
    // are equal and are not unfolded further. Without this, identical terms
    // unfold in lockstep through every layer of both copies whenever the
    // same-head argument comparison does not apply (a head that is not
    // regular). In `Equiv.isDomain` (Mathlib.Algebra.Ring.TransferInstance) the
    // instance diamond puts identical copies of `Equiv.mul e …`, `HMul.hMul …`
    // and the `Semiring` parent projections on both sides; unfolding them in
    // lockstep spent 14,168,443 comparisons and the whole materialization
    // budget. Metadata is transparent here as it is to conversion, and no index
    // is shifted, so this is reflexivity and nothing more: the pair is done,
    // and `None` with nothing pushed drops it.
    if left_height.is_some()
        && left_height == right_height
        && eta_structurally_equal(
            left_reference,
            right_reference,
            0,
            TermSources::new(left, right, generated),
            control,
            cancelled,
        )?
    {
        return Ok(None);
    }
    let projection_side = match (left_delta, right_delta) {
        (true, false) if right_projection => DefEqSide::Right,
        (false, true) if left_projection => DefEqSide::Left,
        _ => return Ok(Some((left_height, right_height))),
    };
    let projection_reference = match projection_side {
        DefEqSide::Left => left_reference,
        DefEqSide::Right => right_reference,
    };
    let (result, copied) = normalize(
        projection_reference,
        TermSources::new(left, right, generated),
        context,
        NormalizationMode::DeltaStep,
        control,
        cancelled,
    )?;
    if result.reductions == 0 {
        // Unproductive only when the structure has no unfoldable head, and then
        // its height is already `None`: the constant side alone unfolds, as in
        // the pin.
        return Ok(Some((left_height, right_height)));
    }
    let reduced = retain_normalized(generated, projection_side, result.term, copied);
    // The pin's `try_unfold_proj_app` compares the reduced term with its input
    // (`e_new != e`), not the work spent. Reductions can rebuild the same term:
    // a K gate over a stuck `Eq.rec` spends them and changes nothing. Pushing
    // that back as progress resubmits the pair until a budget runs out
    // (`Finset.choose_eq_iff`: 24.9M comparisons), so it counts as no progress
    // and the constant side alone unfolds.
    if eta_structurally_equal(
        reduced,
        projection_reference,
        0,
        TermSources::new(left, right, generated),
        control,
        cancelled,
    )? {
        return Ok(Some(match projection_side {
            DefEqSide::Left => (None, right_height),
            DefEqSide::Right => (left_height, None),
        }));
    }
    let (next_left, next_right) = match projection_side {
        DefEqSide::Left => (reduced, right_reference),
        DefEqSide::Right => (left_reference, reduced),
    };
    pending.push((
        next_left,
        next_right,
        offset_context,
        StringComparisonContext::Ordinary,
        decomposed,
    ));
    Ok(None)
}

#[derive(Clone, Copy)]
enum NormalizationMode {
    DeltaStep,
}

enum NormalizedCore {
    Unchanged,
    Complete {
        result: crate::whnf::WhnfResult,
        copied: bool,
    },
}

fn normalize_core(
    reference: DefEqTerm,
    sources: TermSources<'_>,
    context: &WhnfContext,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<NormalizedCore, SlowHalt> {
    let budget = control.begin_normalization(cancelled)?;
    let input = sources.whnf_input(reference)?;
    match whnf_core_step_of_with(input, reference.root, context, budget, cancelled) {
        WhnfCoreOutcome::Unchanged {
            steps,
            reductions,
            delta_reductions,
            string_progress,
            ..
        } => {
            control.absorb_whnf_unchanged(
                steps,
                reductions,
                delta_reductions,
                string_progress,
                cancelled,
            )?;
            Ok(NormalizedCore::Unchanged)
        }
        WhnfCoreOutcome::Complete { result, copied } => {
            control.absorb_whnf(&result, cancelled)?;
            Ok(NormalizedCore::Complete { result, copied })
        }
        WhnfCoreOutcome::Refused(refusal) => Err(SlowHalt::Refusal {
            side: reference.side(),
            refusal: Box::new(refusal),
            progress: Box::new(control.progress),
        }),
        WhnfCoreOutcome::Inconclusive(stop) => Err(SlowHalt::Stop(Box::new(DefEqStop::Whnf {
            side: reference.side(),
            stop,
            progress: control.progress,
        }))),
        WhnfCoreOutcome::InternalFault(fault) => Err(SlowHalt::Fault(DefEqFault::Whnf {
            side: reference.side(),
            fault,
        })),
    }
}

fn normalize(
    reference: DefEqTerm,
    sources: TermSources<'_>,
    context: &WhnfContext,
    mode: NormalizationMode,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<(crate::whnf::WhnfResult, bool), SlowHalt> {
    let budget = control.begin_normalization(cancelled)?;
    let input = sources.whnf_input(reference)?;
    let (outcome, copied) = match mode {
        NormalizationMode::DeltaStep => {
            whnf_delta_step_of_with(input, reference.root, context, budget, cancelled)
        }
    };
    match outcome {
        WhnfOutcome::Complete(result) => {
            control.absorb_whnf(&result, cancelled)?;
            Ok((result, copied))
        }
        WhnfOutcome::Refused(refusal) => Err(SlowHalt::Refusal {
            side: reference.side(),
            refusal: Box::new(refusal),
            progress: Box::new(control.progress),
        }),
        WhnfOutcome::Inconclusive(stop) => Err(SlowHalt::Stop(Box::new(DefEqStop::Whnf {
            side: reference.side(),
            stop,
            progress: control.progress,
        }))),
        WhnfOutcome::InternalFault(fault) => Err(SlowHalt::Fault(DefEqFault::Whnf {
            side: reference.side(),
            fault,
        })),
    }
}

fn reduce_nat_candidate(
    reference: DefEqTerm,
    companion_reference: DefEqTerm,
    sources: TermSources<'_>,
    context: &WhnfContext,
    scope: NatReductionScope,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<Option<WireExpr>, SlowHalt> {
    let candidate = sources.source(reference)?;
    if !is_potential_nat_reduction(candidate, reference.root) {
        return Ok(None);
    }
    let companion = sources.source(companion_reference)?;
    let budget = control.remaining_nat_budget();
    match reduce_nat_at_with(
        NatReductionQuery::new(
            candidate,
            reference.root,
            companion,
            companion_reference.root,
            context,
        ),
        budget,
        scope,
        cancelled,
    ) {
        NatReductionOutcome::Reduced(result) => {
            control.absorb_nat(result.progress);
            Ok(Some(result.term))
        }
        NatReductionOutcome::NotReduced { progress, .. } => {
            control.absorb_nat(progress);
            Ok(None)
        }
        NatReductionOutcome::Refused {
            refusal: NatReductionRefusal::Whnf { refusal, .. },
            progress,
        } => {
            control.absorb_nat(progress);
            Err(SlowHalt::Refusal {
                side: reference.side(),
                refusal: Box::new(refusal),
                progress: Box::new(control.progress),
            })
        }
        NatReductionOutcome::Inconclusive(stop) => {
            let progress = stop.progress();
            control.absorb_nat(progress);
            Err(SlowHalt::Stop(Box::new(DefEqStop::NatReduction {
                side: reference.side(),
                stop,
                progress: control.progress,
            })))
        }
        NatReductionOutcome::InternalFault(fault) => {
            Err(SlowHalt::Fault(DefEqFault::NatReduction {
                side: reference.side(),
                fault,
            }))
        }
    }
}

fn string_literal_value<'a>(
    reference: DefEqTerm,
    sources: TermSources<'a>,
) -> Result<Option<&'a str>, SlowHalt> {
    let term = sources.source(reference)?;
    let node = term
        .node(reference.root)
        .ok_or(SlowHalt::Fault(DefEqFault::MissingExpression {
            location: reference.location(),
        }))?;
    Ok(match node {
        ExprNode::StringLiteral(value) => Some(value.as_str()),
        _ => None,
    })
}

fn is_exact_string_of_list(
    reference: DefEqTerm,
    sources: TermSources<'_>,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<bool, SlowHalt> {
    control.comparison(cancelled)?;
    let term = sources.source(reference)?;
    let node = term
        .node(reference.root)
        .ok_or(SlowHalt::Fault(DefEqFault::MissingExpression {
            location: reference.location(),
        }))?;
    let ExprNode::Apply { function, argument } = node else {
        return Ok(false);
    };
    let function_reference = child(reference, *function)?;
    let _ = child(reference, *argument)?;
    control.comparison(cancelled)?;
    let function_node =
        term.node(*function)
            .ok_or(SlowHalt::Fault(DefEqFault::MissingExpression {
                location: function_reference.location(),
            }))?;
    Ok(matches!(
        function_node,
        ExprNode::Constant { name, levels }
            if levels.is_empty() && wire_name_is_two(name, "String", "ofList")
    ))
}

fn expand_string_candidate(
    reference: DefEqTerm,
    value: &str,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<WireExpr, SlowHalt> {
    let budget = control.remaining_string_budget();
    match expand_string_literal_with(value, budget, cancelled) {
        StringExpansionOutcome::Expanded(result) => {
            control.absorb_string(result.progress);
            Ok(result.term)
        }
        StringExpansionOutcome::Inconclusive(stop) => {
            control.absorb_string(stop.progress());
            Err(SlowHalt::Stop(Box::new(DefEqStop::StringExpansion {
                side: reference.side(),
                stop,
                progress: control.progress,
            })))
        }
        StringExpansionOutcome::InternalFault { fault, progress } => {
            control.absorb_string(progress);
            Err(SlowHalt::Fault(DefEqFault::StringExpansion {
                side: reference.side(),
                fault,
            }))
        }
    }
}

fn string_expansion(
    left_reference: DefEqTerm,
    right_reference: DefEqTerm,
    sources: TermSources<'_>,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<Option<(DefEqSide, WireExpr)>, SlowHalt> {
    if let Some(value) = string_literal_value(left_reference, sources)?
        && is_exact_string_of_list(right_reference, sources, control, cancelled)?
    {
        let term = expand_string_candidate(left_reference, value, control, cancelled)?;
        return Ok(Some((DefEqSide::Left, term)));
    }
    if let Some(value) = string_literal_value(right_reference, sources)?
        && is_exact_string_of_list(left_reference, sources, control, cancelled)?
    {
        let term = expand_string_candidate(right_reference, value, control, cancelled)?;
        return Ok(Some((DefEqSide::Right, term)));
    }
    Ok(None)
}

fn virtual_binder_bound_equal(
    inside_index: u32,
    outside_index: u32,
    cutoff: u64,
    removed: u64,
    control: &SlowControl,
) -> Result<bool, SlowHalt> {
    let outside = u64::from(outside_index);
    if outside < cutoff {
        return Ok(inside_index == outside_index);
    }
    let observed = outside.saturating_add(removed);
    if observed > u64::from(MAX_BVAR_INDEX) {
        return Err(control.bound_index(observed));
    }
    Ok(u64::from(inside_index) == observed)
}

fn eta_structurally_equal(
    inside: DefEqTerm,
    outside: DefEqTerm,
    removed: u64,
    sources: TermSources<'_>,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<bool, SlowHalt> {
    struct SmallEtaPending {
        inline: [(DefEqTerm, DefEqTerm, u64); 16],
        len: usize,
        spill: Vec<(DefEqTerm, DefEqTerm, u64)>,
    }
    impl SmallEtaPending {
        #[inline]
        fn new(first: (DefEqTerm, DefEqTerm, u64)) -> Self {
            let mut inline = [first; 16];
            inline[0] = first;
            Self {
                inline,
                len: 1,
                spill: Vec::new(),
            }
        }
        #[inline]
        fn push(&mut self, item: (DefEqTerm, DefEqTerm, u64)) {
            if self.spill.is_empty() && self.len < self.inline.len() {
                self.inline[self.len] = item;
                self.len += 1;
            } else {
                self.spill.push(item);
            }
        }
        #[inline]
        fn pop(&mut self) -> Option<(DefEqTerm, DefEqTerm, u64)> {
            if let Some(item) = self.spill.pop() {
                return Some(item);
            }
            if self.len > 0 {
                self.len -= 1;
                return Some(self.inline[self.len]);
            }
            None
        }
    }

    let first_item = (inside, outside, 0_u64);
    let mut pending = SmallEtaPending::new(first_item);
    let mut s_inline = [first_item; 8];
    let mut s_len = 0usize;
    let mut seen: crate::whnf::memo::FastHashSet<(DefEqTerm, DefEqTerm, u64)> =
        crate::whnf::memo::FastHashSet::default();

    while let Some((inside_reference, outside_reference, cutoff)) = pending.pop() {
        let key = (inside_reference, outside_reference, cutoff);
        if !seen.is_empty() {
            if !seen.insert(key) {
                continue;
            }
        } else if s_inline[..s_len].contains(&key) {
            continue;
        } else if s_len < s_inline.len() {
            s_inline[s_len] = key;
            s_len += 1;
        } else {
            seen.reserve(16);
            for &item in &s_inline {
                seen.insert(item);
            }
            seen.insert(key);
        }
        control.comparison(cancelled)?;
        let inside_term = sources.source(inside_reference)?;
        let inside_node = inside_term
            .node(inside_reference.root)
            .ok_or(SlowHalt::Fault(DefEqFault::MissingExpression {
                location: inside_reference.location(),
            }))?;
        let outside_term = sources.source(outside_reference)?;
        let outside_node = outside_term
            .node(outside_reference.root)
            .ok_or(SlowHalt::Fault(DefEqFault::MissingExpression {
                location: outside_reference.location(),
            }))?;

        match (inside_node, outside_node) {
            (
                ExprNode::Metadata {
                    expression: inside_expression,
                    ..
                },
                ExprNode::Metadata {
                    expression: outside_expression,
                    ..
                },
            ) => {
                pending.push((
                    child(inside_reference, *inside_expression)?,
                    child(outside_reference, *outside_expression)?,
                    cutoff,
                ));
                continue;
            }
            (
                ExprNode::Metadata {
                    expression: inside_expression,
                    ..
                },
                _,
            ) => {
                pending.push((
                    child(inside_reference, *inside_expression)?,
                    outside_reference,
                    cutoff,
                ));
                continue;
            }
            (
                _,
                ExprNode::Metadata {
                    expression: outside_expression,
                    ..
                },
            ) => {
                pending.push((
                    inside_reference,
                    child(outside_reference, *outside_expression)?,
                    cutoff,
                ));
                continue;
            }
            _ => {}
        }

        match (inside_node, outside_node) {
            (
                ExprNode::Bound {
                    index: inside_index,
                },
                ExprNode::Bound {
                    index: outside_index,
                },
            ) => {
                if !virtual_binder_bound_equal(
                    *inside_index,
                    *outside_index,
                    cutoff,
                    removed,
                    control,
                )? {
                    return Ok(false);
                }
            }
            (ExprNode::Free { name: inside }, ExprNode::Free { name: outside })
            | (ExprNode::Meta { name: inside }, ExprNode::Meta { name: outside }) => {
                if inside != outside {
                    return Ok(false);
                }
            }
            (
                ExprNode::Sort {
                    level: inside_level,
                },
                ExprNode::Sort {
                    level: outside_level,
                },
            ) => {
                if !level_roots_equal(
                    inside_term.levels(),
                    *inside_level,
                    outside_term.levels(),
                    *outside_level,
                )
                .map_err(|error| {
                    SlowHalt::Fault(DefEqFault::Universe {
                        left: inside_reference.location(),
                        right: outside_reference.location(),
                        error,
                    })
                })? {
                    return Ok(false);
                }
            }
            (
                ExprNode::Constant {
                    name: inside_name,
                    levels: inside_levels,
                },
                ExprNode::Constant {
                    name: outside_name,
                    levels: outside_levels,
                },
            ) => {
                if inside_name != outside_name || inside_levels.len() != outside_levels.len() {
                    return Ok(false);
                }
                for (inside_level, outside_level) in inside_levels.iter().zip(outside_levels) {
                    if !level_roots_equal(
                        inside_term.levels(),
                        *inside_level,
                        outside_term.levels(),
                        *outside_level,
                    )
                    .map_err(|error| {
                        SlowHalt::Fault(DefEqFault::Universe {
                            left: inside_reference.location(),
                            right: outside_reference.location(),
                            error,
                        })
                    })? {
                        return Ok(false);
                    }
                }
            }
            (
                ExprNode::Apply {
                    function: inside_function,
                    argument: inside_argument,
                },
                ExprNode::Apply {
                    function: outside_function,
                    argument: outside_argument,
                },
            ) => {
                pending.push((
                    child(inside_reference, *inside_argument)?,
                    child(outside_reference, *outside_argument)?,
                    cutoff,
                ));
                pending.push((
                    child(inside_reference, *inside_function)?,
                    child(outside_reference, *outside_function)?,
                    cutoff,
                ));
            }
            (
                ExprNode::Lambda {
                    binder_type: inside_type,
                    body: inside_body,
                    ..
                },
                ExprNode::Lambda {
                    binder_type: outside_type,
                    body: outside_body,
                    ..
                },
            )
            | (
                ExprNode::Forall {
                    binder_type: inside_type,
                    body: inside_body,
                    ..
                },
                ExprNode::Forall {
                    binder_type: outside_type,
                    body: outside_body,
                    ..
                },
            ) => {
                pending.push((
                    child(inside_reference, *inside_body)?,
                    child(outside_reference, *outside_body)?,
                    cutoff.saturating_add(1),
                ));
                pending.push((
                    child(inside_reference, *inside_type)?,
                    child(outside_reference, *outside_type)?,
                    cutoff,
                ));
            }
            (
                ExprNode::Let {
                    type_: inside_type,
                    value: inside_value,
                    body: inside_body,
                    ..
                },
                ExprNode::Let {
                    type_: outside_type,
                    value: outside_value,
                    body: outside_body,
                    ..
                },
            ) => {
                pending.push((
                    child(inside_reference, *inside_body)?,
                    child(outside_reference, *outside_body)?,
                    cutoff.saturating_add(1),
                ));
                pending.push((
                    child(inside_reference, *inside_value)?,
                    child(outside_reference, *outside_value)?,
                    cutoff,
                ));
                pending.push((
                    child(inside_reference, *inside_type)?,
                    child(outside_reference, *outside_type)?,
                    cutoff,
                ));
            }
            (
                ExprNode::NatLiteral {
                    limbs_le: inside_limbs,
                },
                ExprNode::NatLiteral {
                    limbs_le: outside_limbs,
                },
            ) => {
                if inside_limbs != outside_limbs {
                    return Ok(false);
                }
            }
            (ExprNode::StringLiteral(inside), ExprNode::StringLiteral(outside)) => {
                if inside != outside {
                    return Ok(false);
                }
            }
            (
                ExprNode::Projection {
                    structure_name: inside_structure,
                    index: inside_index,
                    expression: inside_expression,
                },
                ExprNode::Projection {
                    structure_name: outside_structure,
                    index: outside_index,
                    expression: outside_expression,
                },
            ) => {
                if inside_structure != outside_structure || inside_index != outside_index {
                    return Ok(false);
                }
                pending.push((
                    child(inside_reference, *inside_expression)?,
                    child(outside_reference, *outside_expression)?,
                    cutoff,
                ));
            }
            _ => return Ok(false),
        }
    }

    Ok(true)
}

/// Remove metadata while charging each examined node. This is used only by
/// exact eta recognition; it neither weak-head reduces nor invents a type.
fn eta_visible(
    mut term: DefEqTerm,
    sources: TermSources<'_>,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<DefEqTerm, SlowHalt> {
    loop {
        control.comparison(cancelled)?;
        let arena = sources.source(term)?;
        match arena
            .node(term.root)
            .ok_or(SlowHalt::Fault(DefEqFault::MissingExpression {
                location: term.location(),
            }))? {
            ExprNode::Metadata { expression, .. } => term = child(term, *expression)?,
            _ => return Ok(term),
        }
    }
}

fn eta_candidate(
    (mut lambda, mut body): (DefEqTerm, ExprId),
    outside: DefEqTerm,
    (left, right): (&WireExpr, &WireExpr),
    generated: &mut GeneratedPool,
    context: &WhnfContext,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<bool, SlowHalt> {
    let mut removed = 0u64;
    loop {
        let sources = TermSources::new(left, right, generated);
        let mut inside = eta_visible(child(lambda, body)?, sources, control, cancelled)?;

        let sources = TermSources::new(left, right, generated);
        let has_delta_head =
            definition_height(inside, sources, context, control, cancelled)?.is_some();
        if has_delta_head {
            let sources = TermSources::new(left, right, generated);
            let inside_term = sources.source(inside)?;
            let budget = control.begin_normalization(cancelled)?;
            match whnf_at_with(inside_term, inside.root, context, budget, cancelled) {
                WhnfOutcome::Complete(result) => {
                    control.absorb_whnf(&result, cancelled)?;
                    if result.reductions != 0 {
                        inside = retain_generated(generated, lambda.side(), result.term);
                    }
                }
                WhnfOutcome::Refused(refusal) => {
                    return Err(SlowHalt::Refusal {
                        side: inside.side(),
                        refusal: Box::new(refusal),
                        progress: Box::new(control.progress),
                    });
                }
                WhnfOutcome::Inconclusive(stop) => {
                    return Err(SlowHalt::Stop(Box::new(DefEqStop::Whnf {
                        side: inside.side(),
                        stop,
                        progress: control.progress,
                    })));
                }
                WhnfOutcome::InternalFault(fault) => {
                    return Err(SlowHalt::Fault(DefEqFault::Whnf {
                        side: inside.side(),
                        fault,
                    }));
                }
            }
        }

        let mut width = 1u64;
        let sources = TermSources::new(left, right, generated);
        let mut binder_types = Vec::new();
        if let Some(ExprNode::Lambda { binder_type, .. }) =
            sources.source(lambda)?.node(lambda.root)
        {
            binder_types.push(child(lambda, *binder_type)?);
        }
        while let Some(ExprNode::Lambda {
            binder_type, body, ..
        }) = sources.source(inside)?.node(inside.root)
        {
            binder_types.push(child(inside, *binder_type)?);
            width = width
                .checked_add(1)
                .ok_or_else(|| control.bound_index(u64::MAX))?;
            inside = eta_visible(child(inside, *body)?, sources, control, cancelled)?;
        }
        let sources = TermSources::new(left, right, generated);
        let has_delta_head =
            definition_height(inside, sources, context, control, cancelled)?.is_some();
        if has_delta_head {
            let sources = TermSources::new(left, right, generated);
            let inside_term = sources.source(inside)?;
            let budget = control.begin_normalization(cancelled)?;
            match whnf_at_with(inside_term, inside.root, context, budget, cancelled) {
                WhnfOutcome::Complete(result) => {
                    control.absorb_whnf(&result, cancelled)?;
                    if result.reductions != 0 {
                        inside = retain_generated(generated, lambda.side(), result.term);
                    }
                }
                WhnfOutcome::Refused(refusal) => {
                    return Err(SlowHalt::Refusal {
                        side: inside.side(),
                        refusal: Box::new(refusal),
                        progress: Box::new(control.progress),
                    });
                }
                WhnfOutcome::Inconclusive(stop) => {
                    return Err(SlowHalt::Stop(Box::new(DefEqStop::Whnf {
                        side: inside.side(),
                        stop,
                        progress: control.progress,
                    })));
                }
                WhnfOutcome::InternalFault(fault) => {
                    return Err(SlowHalt::Fault(DefEqFault::Whnf {
                        side: inside.side(),
                        fault,
                    }));
                }
            }
        }
        for index in 0..width {
            let sources = TermSources::new(left, right, generated);
            let term = sources.source(inside)?;
            let Some(ExprNode::Apply { function, argument }) = term.node(inside.root) else {
                return Ok(false);
            };
            let argument = eta_visible(child(inside, *argument)?, sources, control, cancelled)?;
            let sources = TermSources::new(left, right, generated);
            let argument_term = sources.source(argument)?;
            let is_matched = if let Some(ExprNode::Bound { index: actual }) =
                argument_term.node(argument.root)
            {
                u64::from(*actual) == index
            } else {
                let budget = control.begin_normalization(cancelled)?;
                match whnf_at_with(argument_term, argument.root, context, budget, cancelled) {
                    WhnfOutcome::Complete(result) => {
                        control.absorb_whnf(&result, cancelled)?;
                        let matched_bound = matches!(
                            result.term.node(result.term.root()),
                            Some(ExprNode::Bound { index: actual }) if u64::from(*actual) == index
                        );
                        if matched_bound {
                            true
                        } else {
                            let binder_idx = width as usize - 1 - index as usize;
                            if let Some(&domain) = binder_types.get(binder_idx) {
                                unit_like_argument_matches(
                                    domain,
                                    sources,
                                    (argument, &result.term),
                                    context,
                                    control,
                                    cancelled,
                                )?
                            } else {
                                false
                            }
                        }
                    }
                    WhnfOutcome::Refused(refusal) => {
                        return Err(SlowHalt::Refusal {
                            side: argument.side(),
                            refusal: Box::new(refusal),
                            progress: Box::new(control.progress),
                        });
                    }
                    WhnfOutcome::Inconclusive(stop) => {
                        return Err(SlowHalt::Stop(Box::new(DefEqStop::Whnf {
                            side: argument.side(),
                            stop,
                            progress: control.progress,
                        })));
                    }
                    WhnfOutcome::InternalFault(fault) => {
                        return Err(SlowHalt::Fault(DefEqFault::Whnf {
                            side: argument.side(),
                            fault,
                        }));
                    }
                }
            };
            if !is_matched {
                return Ok(false);
            }
            inside = eta_visible(child(inside, *function)?, sources, control, cancelled)?;
        }
        removed = removed
            .checked_add(width)
            .ok_or_else(|| control.bound_index(u64::MAX))?;
        let sources = TermSources::new(left, right, generated);
        if let Some(ExprNode::Lambda { body: inner, .. }) =
            sources.source(inside)?.node(inside.root)
        {
            lambda = inside;
            body = *inner;
            continue;
        }

        let sources = TermSources::new(left, right, generated);
        return eta_structurally_equal(inside, outside, removed, sources, control, cancelled);
    }
}

fn exact_function_eta(
    left_reference: DefEqTerm,
    right_reference: DefEqTerm,
    (left, right): (&WireExpr, &WireExpr),
    generated: &mut GeneratedPool,
    context: &WhnfContext,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<bool, SlowHalt> {
    control.comparison(cancelled)?;
    let sources = TermSources::new(left, right, generated);
    let left_term = sources.source(left_reference)?;
    let left_node = left_term.node(left_reference.root).ok_or(SlowHalt::Fault(
        DefEqFault::MissingExpression {
            location: left_reference.location(),
        },
    ))?;
    let right_term = sources.source(right_reference)?;
    let right_node = right_term
        .node(right_reference.root)
        .ok_or(SlowHalt::Fault(DefEqFault::MissingExpression {
            location: right_reference.location(),
        }))?;

    match (left_node, right_node) {
        (ExprNode::Lambda { body, .. }, node) if !matches!(node, ExprNode::Lambda { .. }) => {
            eta_candidate(
                (left_reference, *body),
                right_reference,
                (left, right),
                generated,
                context,
                control,
                cancelled,
            )
        }
        (node, ExprNode::Lambda { body, .. }) if !matches!(node, ExprNode::Lambda { .. }) => {
            eta_candidate(
                (right_reference, *body),
                left_reference,
                (left, right),
                generated,
                context,
                control,
                cancelled,
            )
        }
        _ => Ok(false),
    }
}

/// A zero-field constructor may stand for this binder only at the same
/// instantiated type (KR-315). The untyped shortcut handles nullary
/// constructors; term parameters can depend on outer binders, so their
/// comparison is left to typed conversion in the original local context.
fn unit_like_argument_matches(
    binder: DefEqTerm,
    sources: TermSources<'_>,
    (argument_ref, argument): (DefEqTerm, &WireExpr),
    context: &WhnfContext,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<bool, SlowHalt> {
    let Some(ExprNode::Constant {
        name: ctor_name,
        levels: ctor_levels,
    }) = argument.node(argument.root())
    else {
        return Ok(false);
    };
    let Some(ctor_decl) = context.constants().find(ctor_name) else {
        return Ok(false);
    };
    let Some(ctor) = ctor_decl.constructor_metadata() else {
        return Ok(false);
    };
    if ctor.num_parameters() != 0
        || ctor.num_fields() != 0
        || ctor_decl.level_parameters().len() != ctor_levels.len()
    {
        return Ok(false);
    }
    let budget = control.begin_normalization(cancelled)?;
    let term = sources.source(binder)?;
    let norm = match whnf_at_with(term, binder.root, context, budget, cancelled) {
        WhnfOutcome::Complete(result) => {
            control.absorb_whnf(&result, cancelled)?;
            result.term
        }
        WhnfOutcome::Refused(refusal) => {
            return Err(SlowHalt::Refusal {
                side: binder.side(),
                refusal: Box::new(refusal),
                progress: Box::new(control.progress),
            });
        }
        WhnfOutcome::Inconclusive(stop) => {
            return Err(SlowHalt::Stop(Box::new(DefEqStop::Whnf {
                side: binder.side(),
                stop,
                progress: control.progress,
            })));
        }
        WhnfOutcome::InternalFault(fault) => {
            return Err(SlowHalt::Fault(DefEqFault::Whnf {
                side: binder.side(),
                fault,
            }));
        }
    };
    let Some(ExprNode::Constant { name, levels }) = norm.node(norm.root()) else {
        return Ok(false);
    };
    if name != ctor.inductive() || levels.len() != ctor_levels.len() {
        return Ok(false);
    }
    let Some(decl) = context.constants().find(name) else {
        return Ok(false);
    };
    let Some(induct) = decl.inductive_metadata() else {
        return Ok(false);
    };
    if induct.constructors() != std::slice::from_ref(ctor_name)
        || induct.is_recursive()
        || induct.num_indices() != 0
        || induct.num_parameters() != 0
        || decl.level_parameters().len() != levels.len()
    {
        return Ok(false);
    }
    for (&domain_level, &ctor_level) in levels.iter().zip(ctor_levels) {
        control.comparison(cancelled)?;
        if !level_roots_equal(norm.levels(), domain_level, argument.levels(), ctor_level).map_err(
            |error| {
                SlowHalt::Fault(DefEqFault::Universe {
                    left: binder.location(),
                    right: argument_ref.location(),
                    error,
                })
            },
        )? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Recover a fully applied constructor of a statically non-`Prop` inductive
/// family with at least two constructors (e.g. `Nat`, `Bool`, `List`, `Option`).
///
/// Such a value cannot be a proof (nonzero result sort), cannot be a function
/// (saturated constructor has type `I ...`), and cannot undergo structure eta
/// (at least two constructors, so never a single-constructor structure).
fn saturated_non_prop_multi_ctor(
    reference: DefEqTerm,
    sources: TermSources<'_>,
    context: &WhnfContext,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<Option<WireName>, SlowHalt> {
    let mut current = reference;
    let mut applied: u64 = 0;
    loop {
        control.comparison(cancelled)?;
        let term = sources.source(current)?;
        let node =
            term.node(current.root)
                .ok_or(SlowHalt::Fault(DefEqFault::MissingExpression {
                    location: current.location(),
                }))?;
        match node {
            ExprNode::Apply { function, .. } => {
                applied = applied.saturating_add(1);
                current = child(current, *function)?;
            }
            ExprNode::Metadata { expression, .. } => {
                current = child(current, *expression)?;
            }
            ExprNode::Constant { name, levels } => {
                let Some(entry) = context.constants().find(name) else {
                    return Ok(None);
                };
                let Some(ctor) = entry.constructor_metadata() else {
                    return Ok(None);
                };
                if entry.level_parameters().len() != levels.len() {
                    return Ok(None);
                }
                let expected =
                    u64::from(ctor.num_parameters()).saturating_add(u64::from(ctor.num_fields()));
                if applied != expected {
                    return Ok(None);
                }
                let Some(ind) = context.constants().find(ctor.inductive()) else {
                    return Ok(None);
                };
                let Some(ind_meta) = ind.inductive_metadata() else {
                    return Ok(None);
                };
                if ind_meta.constructors().len() < 2 || !ind.inductive_result_sort_is_nonzero() {
                    return Ok(None);
                }
                return Ok(Some(name.clone()));
            }
            _ => return Ok(None),
        }
    }
}

fn has_rigid_var_head(
    reference: DefEqTerm,
    sources: TermSources<'_>,
    context: &WhnfContext,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<bool, SlowHalt> {
    let mut current = reference;
    loop {
        control.comparison(cancelled)?;
        let term = sources.source(current)?;
        let node =
            term.node(current.root)
                .ok_or(SlowHalt::Fault(DefEqFault::MissingExpression {
                    location: current.location(),
                }))?;
        match node {
            ExprNode::Apply { function, .. } => {
                current = child(current, *function)?;
            }
            ExprNode::Metadata { expression, .. } => {
                current = child(current, *expression)?;
            }
            ExprNode::Free { name } => {
                for binding in context.free_bindings() {
                    control.comparison(cancelled)?;
                    if binding.name() == name {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            ExprNode::Bound { .. } => return Ok(true),
            _ => return Ok(false),
        }
    }
}

/// Recover a fully applied inductive head from the metered spine classification.
/// Its cached constant node belongs to the same immutable arena as the spine.
fn saturated_inductive_head(
    reference: DefEqTerm,
    sources: TermSources<'_>,
    context: &WhnfContext,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<Option<WireName>, SlowHalt> {
    control.spine_head_reduces(reference, sources, context, true, cancelled)?;
    let Some(spine::Demand::Inductive { head, remaining: 0 }) =
        control.spines.get(&reference).copied()
    else {
        return Ok(None);
    };
    let (_, node) = slow_node(
        DefEqTerm {
            root: head,
            ..reference
        },
        sources.left,
        sources.right,
        sources.generated,
    )?;
    Ok(match node {
        ExprNode::Constant { name, .. } => Some(name.clone()),
        _ => None,
    })
}

fn collect_constructor_spine(
    term: DefEqTerm,
    sources: TermSources<'_>,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<(DefEqTerm, Vec<DefEqTerm>), SlowHalt> {
    let mut args = Vec::new();
    let mut cur = eta_visible(term, sources, control, cancelled)?;
    loop {
        control.comparison(cancelled)?;
        let arena = sources.source(cur)?;
        let node = arena
            .node(cur.root)
            .ok_or(SlowHalt::Fault(DefEqFault::MissingExpression {
                location: cur.location(),
            }))?;
        match node {
            ExprNode::Apply { function, argument } => {
                args.push(child(cur, *argument)?);
                cur = eta_visible(child(cur, *function)?, sources, control, cancelled)?;
            }
            ExprNode::Metadata { expression, .. } => {
                cur = child(cur, *expression)?;
            }
            _ => break,
        }
    }
    args.reverse();
    Ok((cur, args))
}

fn retain_generated(generated: &mut GeneratedPool, side: DefEqSide, term: WireExpr) -> DefEqTerm {
    retain_normalized(generated, side, term, false)
}

/// A normalization's result, with the copy flag it reported (`Generated`).
fn retain_normalized(
    generated: &mut GeneratedPool,
    side: DefEqSide,
    term: WireExpr,
    copied: bool,
) -> DefEqTerm {
    let root = term.root();
    let index = u32::try_from(generated.push(term, copied)).expect("generated arenas fit u32");
    DefEqTerm {
        source: DefEqSource::Generated { index, side },
        root,
    }
}

fn unresolved_pair(
    need: DefEqDeferred,
    left: DefEqTerm,
    right: DefEqTerm,
    string_context: StringComparisonContext,
    progress: DefEqProgress,
) -> DefEqOutcome {
    match string_context {
        StringComparisonContext::Ordinary => DefEqOutcome::Deferred { need, progress },
        StringComparisonContext::MatchedExpansion => DefEqOutcome::NotEqual {
            mismatch: DefEqMismatch::StringExpansion {
                left: left.location(),
                right: right.location(),
            },
            progress,
        },
    }
}

/// What a mismatch means where it was found: final at an undecomposed pair
/// or under a matched string expansion, a deferral below the root otherwise
/// (see `run_slow`). Out of line so `run_slow`'s frame does not grow: deep
/// conversion tests run it on a 64 KiB stack.
#[inline(never)]
fn mismatch_outcome(
    mismatch: DefEqMismatch,
    (left, right): (DefEqTerm, DefEqTerm),
    (decomposed, string_context): (bool, StringComparisonContext),
    sources: TermSources<'_>,
    progress: DefEqProgress,
) -> Result<DefEqOutcome, SlowHalt> {
    if decomposed && string_context == StringComparisonContext::Ordinary {
        return Ok(DefEqOutcome::Deferred {
            need: nested_mismatch(left, right, sources)?,
            progress,
        });
    }
    Ok(DefEqOutcome::NotEqual { mismatch, progress })
}

/// The deferral a mismatch below the root pair becomes (see `run_slow`).
fn nested_mismatch(
    left: DefEqTerm,
    right: DefEqTerm,
    sources: TermSources<'_>,
) -> Result<DefEqDeferred, SlowHalt> {
    let (_, left_node) = slow_node(left, sources.left, sources.right, sources.generated)?;
    let (_, right_node) = slow_node(right, sources.left, sources.right, sources.generated)?;
    Ok(DefEqDeferred {
        left: left.location(),
        right: right.location(),
        left_class: expression_class(left_node),
        right_class: expression_class(right_node),
    })
}

fn materialize_visible_wire(
    visible: DefEqTerm,
    original: DefEqTerm,
    sources: TermSources<'_>,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<WireExpr, SlowHalt> {
    let arena = sources.source(visible)?;
    match copy_compact_subterm_with(arena, visible.root, TermBudget::unlimited(), cancelled) {
        TermOutcome::Complete(wire) => {
            control.charge_materialized(&wire)?;
            Ok(wire)
        }
        TermOutcome::Inconclusive(stop) => Err(SlowHalt::Stop(Box::new(match stop {
            TermStop::Cancelled { polls, .. } => DefEqStop::Cancelled {
                polls: control.polls.saturating_add(polls),
                progress: control.progress,
            },
            TermStop::Resource {
                allowed, observed, ..
            } => DefEqStop::Resource {
                limit: DefEqLimit::MaterializedArenaNodes,
                allowed,
                observed,
                progress: control.progress,
            },
        }))),
        TermOutcome::InternalFault(_) => Err(SlowHalt::Fault(DefEqFault::MissingExpression {
            location: original.location(),
        })),
    }
}

#[cfg(test)]
fn materialize_subterm_wire(
    term: DefEqTerm,
    sources: TermSources<'_>,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<WireExpr, SlowHalt> {
    let visible = eta_visible(term, sources, control, cancelled)?;
    materialize_visible_wire(visible, term, sources, control, cancelled)
}

/// What conversion does with two applications of one regular definition whose
/// arguments it could not decide: an argument pair that deferred, as two proofs
/// of one proposition do when they differ, since only typed conversion knows
/// them for proofs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum UndecidedArguments {
    /// Unfold both heads and go on comparing, as lazy delta does after a failed
    /// congruence. For a caller with nothing to defer to.
    Unfold,
    /// Defer the pair. For a caller that decides deferred pairs with types,
    /// where congruence with proof irrelevance settles what unfolding could only
    /// approach through the definitions' bodies: comparing
    /// `List.get (String.utf8EncodeChar c) ⟨0, h₁⟩` with the same term at `h₂`
    /// that way materialized past its budget.
    Defer,
}

/// Work one argument pair of the same-head shortcut may spend under
/// [`UndecidedArguments::Defer`] before the pair is deferred to the typed
/// caller: comparisons, normalizations and WHNF steps each; ten times as many
/// arena nodes and a hundred times as many owned units.
///
/// The pin's shortcut compares arguments with its full conversion
/// (`is_def_eq_args`, vendored type_checker.cpp:943), which settles two proofs
/// of one proposition by proof irrelevance before any unfolding (lines 1117 and
/// 1121). Untyped, the same pair can only be approached by reduction: in
/// `Init.Data.String.Lemmas.Pattern.String.ForwardSearcher`,
/// `PartialMatch.isLongestMatchAt` compares `h.2` with a transport along an
/// `omega` equation, and reducing that transport evaluated the certificate until
/// the query's whole budget was gone (42.6 s, no answer; the pin needs 2 ms).
/// The shortcut only accelerates, so giving up on it decides nothing: the pair
/// defers exactly as an undecided one does, and typed conversion takes it.
const DEFERRED_SHORTCUT_ARGUMENT_WORK: u64 = 100_000;

/// Fast-path preflight cap for untyped conversion when the caller has a typed
/// `proof_conversion` lane ready immediately behind it. Cheap structural /
/// short-delta conversions finish in microseconds without constructing a typed
/// `Probe`; expensive proof/instance mismatches hand off to `proof_conversion`
/// (with `EquivManager`, `InferredTypes`, proof irrelevance, and failure caches)
/// instead of burning up to millions of untyped WHNF steps first.
const UNTYPED_PREFLIGHT_WORK: u64 = 512;

pub(crate) fn untyped_preflight_budget(full: DefEqBudget) -> (DefEqBudget, bool) {
    if full.quick.max_comparisons == 0
        || full.quick.max_level_arena_nodes == 0
        || full.max_slow_comparisons == 0
        || full.max_normalizations == 0
        || full.whnf.max_steps == 0
    {
        return (full, false);
    }
    let work = UNTYPED_PREFLIGHT_WORK;
    let mut budget = full;
    budget.max_slow_comparisons = full.max_slow_comparisons.min(work);
    budget.max_normalizations = full.max_normalizations.min(work);
    budget.max_materialized_arena_nodes = full
        .max_materialized_arena_nodes
        .min(work.saturating_mul(16));
    budget.max_materialized_owned_units = full
        .max_materialized_owned_units
        .min(work.saturating_mul(128));
    budget.whnf.max_steps = full.whnf.max_steps.min(work.saturating_mul(2));
    (budget, budget != full)
}

/// The query-wide choices of one conversion.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct ConversionScope {
    nat: NatReductionScope,
    arguments: UndecidedArguments,
}

/// The same-head shortcut's answer for one pair.
enum SameHeadArguments {
    /// Every argument pair is equal, so the applications are.
    Equal,
    /// The shortcut does not apply or an argument pair differs: unfold.
    Unfold,
    /// An argument pair deferred.
    Undecided,
}

/// Collect argument pairs to compare for two terms that share identical outer
/// `(Apply args)` / `(Projection structure_name, index)` wrappers down to the
/// same `Regular` definition at equal universe levels (Pin `is_def_eq_args`
/// `type_checker.cpp:786` and `lazy_delta_proj_reduction` `type_checker.cpp:1037`).
///
/// Pairs are returned in last-to-first order (outermost trailing arguments
/// first, then inner regular-application trailing arguments) so differing
/// value/index arguments fail fast before leading typeclass instances are
/// compared.
fn collect_matching_regular_spine_args(
    mut left: DefEqTerm,
    mut right: DefEqTerm,
    sources: TermSources<'_>,
    context: &WhnfContext,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<Option<Vec<(DefEqTerm, DefEqTerm)>>, SlowHalt> {
    let mut arg_pairs = Vec::new();
    let mut peeled_projection = false;
    loop {
        let (left_head, left_args) = collect_constructor_spine(left, sources, control, cancelled)?;
        let (right_head, right_args) =
            collect_constructor_spine(right, sources, control, cancelled)?;
        if left_args.len() != right_args.len() {
            return Ok(None);
        }
        for (&left_arg, &right_arg) in left_args.iter().zip(&right_args).rev() {
            arg_pairs.push((left_arg, right_arg));
        }
        let left_arena = sources.source(left_head)?;
        let right_arena = sources.source(right_head)?;
        match (
            left_arena.node(left_head.root),
            right_arena.node(right_head.root),
        ) {
            (
                Some(ExprNode::Projection {
                    structure_name: left_struct,
                    index: left_index,
                    expression: left_expr,
                }),
                Some(ExprNode::Projection {
                    structure_name: right_struct,
                    index: right_index,
                    expression: right_expr,
                }),
            ) if left_struct == right_struct && left_index == right_index => {
                peeled_projection = true;
                left = child(left_head, *left_expr)?;
                right = child(right_head, *right_expr)?;
            }
            (
                Some(ExprNode::Constant {
                    name: left_name,
                    levels: left_levels,
                }),
                Some(ExprNode::Constant {
                    name: right_name,
                    levels: right_levels,
                }),
            ) => {
                if left_name != right_name || left_levels.len() != right_levels.len() {
                    return Ok(None);
                }
                if arg_pairs.is_empty() && !peeled_projection {
                    return Ok(None);
                }
                for (left_level, right_level) in left_levels.iter().zip(right_levels) {
                    let equal = level_roots_equal(
                        left_arena.levels(),
                        *left_level,
                        right_arena.levels(),
                        *right_level,
                    )
                    .map_err(|error| {
                        SlowHalt::Fault(DefEqFault::Universe {
                            left: left_head.location(),
                            right: right_head.location(),
                            error,
                        })
                    })?;
                    if !equal {
                        return Ok(None);
                    }
                }
                let is_regular = control
                    .constant_lookup
                    .find(context.constants(), left_name)
                    .and_then(|constant| context.delta_body(constant))
                    .map(|definition| matches!(definition.hint(), ReducibilityHint::Regular(_)))
                    .unwrap_or(false);
                if !is_regular {
                    return Ok(None);
                }
                return Ok(Some(arg_pairs));
            }
            _ => return Ok(None),
        }
    }
}

/// Upstream Lean 4 / K1 equal-regular-definition shortcut:
/// Before unfolding two applications (or identical-field projections thereof)
/// of the SAME regular definition, check whether all arguments are
/// definitionally equal (last-to-first, matching `type_checker.cpp:786`).
/// If all arguments are defeq, congruence proves definitional equality
/// directly, skipping delta reduction. Otherwise lazy delta continues with
/// normal height ordering, unless an argument pair deferred and the scope
/// defers such pairs.
#[allow(clippy::too_many_arguments)]
fn regular_same_head_apps_def_eq(
    left_reference: DefEqTerm,
    right_reference: DefEqTerm,
    left: &WireExpr,
    right: &WireExpr,
    generated: &[Option<Generated>],
    context: &WhnfContext,
    scope: ConversionScope,
    control: &mut SlowControl,
    memo: &mut ArgumentMemo,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<SameHeadArguments, SlowHalt> {
    let sources = TermSources::new(left, right, generated);
    let Some(arg_pairs) = collect_matching_regular_spine_args(
        left_reference,
        right_reference,
        sources,
        context,
        control,
        cancelled,
    )?
    else {
        return Ok(SameHeadArguments::Unfold);
    };

    for (left_arg, right_arg) in arg_pairs {
        let sources = TermSources::new(left, right, generated);
        let left_visible = eta_visible(left_arg, sources, control, cancelled)?;
        let right_visible = eta_visible(right_arg, sources, control, cancelled)?;
        let left_arena = sources.source(left_visible)?;
        let right_arena = sources.source(right_visible)?;

        let remaining = control.remaining_defeq_budget();
        let (sub_budget, bounded) = match scope.arguments {
            UndecidedArguments::Defer => deferred_shortcut_budget(remaining),
            UndecidedArguments::Unfold => (remaining, false),
        };
        // Fast zero-copy structural/alpha check directly in the existing arenas:
        // identical type and instance arguments on polymorphic regular calls no
        // longer copy two compact `WireExpr` arenas only to discover quick equality.
        // Pass `cancelled` directly without wrapping in a per-recursion closure
        // (nested regular-head argument comparisons can recurse hundreds of levels
        // deep; per-level closure wrappers turn each poll into O(depth) indirect calls).
        let quick_comparisons = match run_at(
            left_arena,
            left_visible.root,
            right_arena,
            right_visible.root,
            sub_budget.quick,
            cancelled,
        ) {
            Ok(QuickDefEqOutcome::Equal(res)) => {
                control.progress.quick_comparisons = control
                    .progress
                    .quick_comparisons
                    .saturating_add(res.comparisons);
                continue;
            }
            Ok(QuickDefEqOutcome::NotEqual {
                completed_comparisons,
                ..
            }) => {
                if matches!(
                    (
                        left_arena.node(left_visible.root),
                        right_arena.node(right_visible.root)
                    ),
                    (Some(ExprNode::Sort { .. }), Some(ExprNode::Sort { .. }))
                        | (
                            Some(ExprNode::NatLiteral { .. }),
                            Some(ExprNode::NatLiteral { .. })
                        )
                        | (
                            Some(ExprNode::StringLiteral(_)),
                            Some(ExprNode::StringLiteral(_))
                        )
                ) {
                    control.progress.quick_comparisons = control
                        .progress
                        .quick_comparisons
                        .saturating_add(completed_comparisons);
                    return Ok(SameHeadArguments::Unfold);
                }
                completed_comparisons
            }
            Ok(QuickDefEqOutcome::Deferred {
                completed_comparisons,
                ..
            }) => completed_comparisons,
            Err(Halt::Stop(QuickDefEqStop::Cancelled {
                polls,
                completed_comparisons,
            })) => {
                control.progress.quick_comparisons = control
                    .progress
                    .quick_comparisons
                    .saturating_add(completed_comparisons);
                return Err(SlowHalt::Stop(Box::new(DefEqStop::Cancelled {
                    polls: control.polls.saturating_add(polls),
                    progress: control.progress,
                })));
            }
            Err(Halt::Fault(fault)) => {
                return Err(SlowHalt::Fault(DefEqFault::Quick(fault)));
            }
            _ => 0,
        };

        // If either non-equal argument is a Theorem application and we can defer
        // to the typed lane, hand off immediately: every Theorem (and any partial
        // or full application of one) inhabits `Prop`, so proof irrelevance in
        // typed conversion settles the pair without burning up to 100k untyped
        // steps unfolding the proof body.
        if scope.arguments == UndecidedArguments::Defer {
            let is_thm_head = |arena: &WireExpr, mut head: ExprId| -> bool {
                loop {
                    match arena.node(head) {
                        Some(ExprNode::Apply { function, .. })
                            if function.index() < head.index() =>
                        {
                            head = *function;
                        }
                        Some(ExprNode::Metadata { expression, .. })
                            if expression.index() < head.index() =>
                        {
                            head = *expression;
                        }
                        Some(ExprNode::Constant { name, .. }) => {
                            return context.constants().find(name).is_some_and(|decl| {
                                decl.kind() == crate::environment::ConstantKind::Theorem
                            });
                        }
                        _ => return false,
                    }
                }
            };
            if is_thm_head(left_arena, left_visible.root)
                || is_thm_head(right_arena, right_visible.root)
            {
                return Ok(SameHeadArguments::Undecided);
            }
        }

        let left_wire =
            materialize_visible_wire(left_visible, left_arg, sources, control, cancelled)?;
        let right_wire =
            materialize_visible_wire(right_visible, right_arg, sources, control, cancelled)?;

        // This conversion may have put exactly this pair to the shortcut
        // before, at an earlier unfolding step or deeper in a nested comparison.
        match memo.recall(&left_wire, &right_wire, scope.nat) {
            Some(Remembered::Equal) => continue,
            Some(Remembered::NotEqual) => return Ok(SameHeadArguments::Unfold),
            Some(Remembered::Deferred) => return Ok(SameHeadArguments::Undecided),
            None => {}
        }
        let remaining = control.remaining_defeq_budget();
        let (sub_budget, _bounded_recheck) = match scope.arguments {
            UndecidedArguments::Defer => deferred_shortcut_budget(remaining),
            UndecidedArguments::Unfold => (remaining, false),
        };
        // Pass `cancelled` directly without wrapping in a per-recursion closure,
        // and inspect `DefEqStop::is_cancelled()` across every nested stop kind.
        let outcome = def_eq_after_quick_scoped_with(
            &left_wire,
            &right_wire,
            context,
            sub_budget,
            quick_comparisons,
            scope,
            memo,
            cancelled,
        );
        // A stop the bound caused defers the pair, as an undecided one does. A
        // cancellation, or a stop of the query's own budget, remains its stop.
        if bounded
            && let DefEqOutcome::Inconclusive(stop) = &outcome
            && !stop.is_cancelled()
            && stop.missing_theorem_body().is_none()
        {
            control.absorb_defeq_progress(&stop_progress(stop));
            memo.remember(left_wire, right_wire, scope.nat, Remembered::Deferred);
            return Ok(SameHeadArguments::Undecided);
        }
        match outcome {
            DefEqOutcome::Equal(progress) => {
                control.absorb_defeq_progress(&progress);
                memo.remember(left_wire, right_wire, scope.nat, Remembered::Equal);
            }
            DefEqOutcome::NotEqual { progress, .. } => {
                control.absorb_defeq_progress(&progress);
                memo.remember(left_wire, right_wire, scope.nat, Remembered::NotEqual);
                return Ok(SameHeadArguments::Unfold);
            }
            DefEqOutcome::Deferred { progress, .. } => {
                control.absorb_defeq_progress(&progress);
                memo.remember(left_wire, right_wire, scope.nat, Remembered::Deferred);
                return Ok(SameHeadArguments::Undecided);
            }
            DefEqOutcome::Inconclusive(stop) => {
                return Err(SlowHalt::Stop(Box::new(stop)));
            }
            DefEqOutcome::Refused {
                side,
                refusal,
                progress,
            } => {
                return Err(SlowHalt::Refusal {
                    side,
                    refusal: Box::new(refusal),
                    progress: Box::new(progress),
                });
            }
            DefEqOutcome::InternalFault(fault) => {
                return Err(SlowHalt::Fault(fault));
            }
        }
    }

    Ok(SameHeadArguments::Equal)
}

/// `remaining`, bounded by [`DEFERRED_SHORTCUT_ARGUMENT_WORK`], and whether the
/// bound is below the query's own remaining budget in any dimension. When it is
/// not, a stop is the query's own and must not be deferred.
fn deferred_shortcut_budget(remaining: DefEqBudget) -> (DefEqBudget, bool) {
    let work = DEFERRED_SHORTCUT_ARGUMENT_WORK;
    let mut budget = remaining;
    budget.max_slow_comparisons = remaining.max_slow_comparisons.min(work);
    budget.max_normalizations = remaining.max_normalizations.min(work);
    budget.max_materialized_arena_nodes = remaining
        .max_materialized_arena_nodes
        .min(work.saturating_mul(10));
    budget.max_materialized_owned_units = remaining
        .max_materialized_owned_units
        .min(work.saturating_mul(100));
    budget.whnf.max_steps = remaining.whnf.max_steps.min(work);
    (budget, budget != remaining)
}

/// The work a stopped conversion had done, so a caller that recovers from the
/// stop still charges it.
pub(crate) fn stop_progress(stop: &DefEqStop) -> DefEqProgress {
    match stop {
        DefEqStop::Quick(_) => DefEqProgress::default(),
        DefEqStop::Resource { progress, .. }
        | DefEqStop::Cancelled { progress, .. }
        | DefEqStop::Whnf { progress, .. }
        | DefEqStop::NatReduction { progress, .. }
        | DefEqStop::StringExpansion { progress, .. } => *progress,
    }
}

#[allow(clippy::too_many_arguments)]
fn run_slow(
    left: &WireExpr,
    right: &WireExpr,
    context: &WhnfContext,
    budget: DefEqBudget,
    quick_comparisons: u64,
    scope: ConversionScope,
    memo: &mut ArgumentMemo,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<DefEqOutcome, SlowHalt> {
    let mut control = SlowControl::new(budget, quick_comparisons);
    let mut generated = GeneratedPool::default();
    let mut pending = Vec::with_capacity(16);
    pending.push((
        DefEqTerm::original(DefEqSide::Left, left.root()),
        DefEqTerm::original(DefEqSide::Right, right.root()),
        NatOffsetContext::Fresh,
        StringComparisonContext::Ordinary,
        false,
    ));
    let mut seen: crate::whnf::memo::FastHashSet<_> = crate::whnf::memo::FastHashSet::default();
    let mut first_seen = None;
    let mut core_normalized: crate::whnf::memo::FastHashSet<DefEqTerm> =
        crate::whnf::memo::FastHashSet::default();

    // `decomposed` marks a pair reached through a comparison whose injectivity
    // is unknown (ordinary applications, lambdas, projections, structure-eta
    // fields). A differing child may be erased or its parents may be proofs,
    // so its mismatch defers to conversion that has types. Pi types and
    // registered inductive type formers preserve decisive mismatches through
    // their children; they cannot turn an already speculative pair decisive. A
    // matched string expansion initially compares a canonical data spine.
    // Normalization or structure eta can expose proof fields (Char validity,
    // for example), so those steps discard the string-specific exception.
    loop {
        generated.sweep_unreachable(&pending);
        let Some((left_reference, right_reference, offset_context, string_context, decomposed)) =
            pending.pop()
        else {
            break;
        };
        let seen_key = (
            left_reference,
            right_reference,
            offset_context,
            string_context,
            decomposed,
        );
        if seen.is_empty() {
            if let Some(first) = first_seen {
                if first == seen_key {
                    continue;
                }
                seen.insert(first);
                seen.insert(seen_key);
            } else {
                first_seen = Some(seen_key);
            }
        } else if !seen.insert(seen_key) {
            continue;
        }
        control.comparison(cancelled)?;
        let pair_action = compare_pair(
            left_reference,
            right_reference,
            TermSources::new(left, right, &generated),
            context,
            false,
            &mut control,
            cancelled,
        )?;
        match pair_action {
            PairAction::Done => {}
            PairAction::Strip((next_left, next_right)) => {
                pending.push((
                    next_left,
                    next_right,
                    offset_context,
                    string_context,
                    decomposed,
                ));
            }
            PairAction::Push1((next_left, next_right)) => {
                pending.push((next_left, next_right, offset_context, string_context, true));
            }
            PairAction::Push2 {
                first,
                second,
                injective,
            } => {
                let decomposed = decomposed || !injective;
                pending.push((
                    second.0,
                    second.1,
                    offset_context,
                    string_context,
                    decomposed,
                ));
                pending.push((first.0, first.1, offset_context, string_context, decomposed));
            }
            PairAction::NotEqual(mismatch) => {
                return mismatch_outcome(
                    mismatch,
                    (left_reference, right_reference),
                    (decomposed, string_context),
                    TermSources::new(left, right, &generated),
                    control.progress,
                );
            }
            PairAction::Normalize(need) => {
                match run_slow_normalize_step(
                    left,
                    right,
                    left_reference,
                    right_reference,
                    offset_context,
                    string_context,
                    decomposed,
                    need,
                    context,
                    scope,
                    memo,
                    &mut generated,
                    &mut pending,
                    &mut core_normalized,
                    &mut control,
                    cancelled,
                )? {
                    SlowStep::Continue | SlowStep::Next => {}
                    SlowStep::Finish(outcome) => return Ok(*outcome),
                }
            }
        }
    }

    Ok(DefEqOutcome::Equal(control.progress))
}

enum SlowStep {
    Next,
    Continue,
    Finish(Box<DefEqOutcome>),
}

#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn run_slow_normalize_step(
    left: &WireExpr,
    right: &WireExpr,
    left_reference: DefEqTerm,
    right_reference: DefEqTerm,
    offset_context: NatOffsetContext,
    string_context: StringComparisonContext,
    decomposed: bool,
    need: DefEqDeferred,
    context: &WhnfContext,
    scope: ConversionScope,
    memo: &mut ArgumentMemo,
    generated: &mut GeneratedPool,
    pending: &mut Vec<(
        DefEqTerm,
        DefEqTerm,
        NatOffsetContext,
        StringComparisonContext,
        bool,
    )>,
    core_normalized: &mut crate::whnf::memo::FastHashSet<DefEqTerm>,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<SlowStep, SlowHalt> {
    match nat_offset_action(
        (left_reference, right_reference),
        left,
        right,
        generated,
        offset_context,
        control,
        cancelled,
    )? {
        NatOffsetAction::NoMatch => {}
        NatOffsetAction::Equal => return Ok(SlowStep::Continue),
        NatOffsetAction::NotEqual(mismatch) => {
            return Ok(SlowStep::Finish(Box::new(mismatch_outcome(
                mismatch,
                (left_reference, right_reference),
                (decomposed, string_context),
                TermSources::new(left, right, generated),
                control.progress,
            )?)));
        }
        NatOffsetAction::Peel(next_left, next_right) => {
            pending.push((
                next_left,
                next_right,
                NatOffsetContext::PairedPeel,
                string_context,
                decomposed,
            ));
            return Ok(SlowStep::Continue);
        }
    }

    let cache_core_normalized = scope.arguments == UndecidedArguments::Defer;
    match run_slow_core_phase(
        left,
        right,
        left_reference,
        right_reference,
        offset_context,
        string_context,
        decomposed,
        cache_core_normalized,
        context,
        generated,
        pending,
        core_normalized,
        control,
        cancelled,
    )? {
        SlowStep::Next => {}
        step => return Ok(step),
    }
    match run_slow_string_nat_phase(
        left,
        right,
        left_reference,
        right_reference,
        offset_context,
        string_context,
        decomposed,
        context,
        scope,
        generated,
        pending,
        control,
        cancelled,
    )? {
        SlowStep::Next => {}
        step => return Ok(step),
    }
    let Some((left_height, right_height)) = run_slow_heights_phase(
        (left_reference, right_reference),
        (left, right),
        generated,
        (pending, offset_context, string_context, decomposed),
        context,
        control,
        cancelled,
    )?
    else {
        return Ok(SlowStep::Continue);
    };
    if left_height.is_none() && right_height.is_none() {
        return run_slow_eta_inductive_phase(
            left,
            right,
            left_reference,
            right_reference,
            string_context,
            decomposed,
            need,
            context,
            generated,
            control,
            cancelled,
        );
    }
    run_slow_delta_phase(
        left,
        right,
        left_reference,
        right_reference,
        left_height,
        right_height,
        offset_context,
        string_context,
        decomposed,
        need,
        context,
        scope,
        memo,
        generated,
        pending,
        core_normalized,
        control,
        cancelled,
    )
}

#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn run_slow_core_phase(
    left: &WireExpr,
    right: &WireExpr,
    left_reference: DefEqTerm,
    right_reference: DefEqTerm,
    offset_context: NatOffsetContext,
    string_context: StringComparisonContext,
    decomposed: bool,
    cache_core_normalized: bool,
    context: &WhnfContext,
    generated: &mut GeneratedPool,
    pending: &mut Vec<(
        DefEqTerm,
        DefEqTerm,
        NatOffsetContext,
        StringComparisonContext,
        bool,
    )>,
    core_normalized: &mut crate::whnf::memo::FastHashSet<DefEqTerm>,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<SlowStep, SlowHalt> {
    let left_core = if cache_core_normalized && core_normalized.contains(&left_reference) {
        NormalizedCore::Unchanged
    } else {
        let core = normalize_core(
            left_reference,
            TermSources::new(left, right, generated),
            context,
            control,
            cancelled,
        )?;
        if cache_core_normalized && matches!(core, NormalizedCore::Unchanged) {
            core_normalized.insert(left_reference);
        }
        core
    };
    let right_core = if cache_core_normalized && core_normalized.contains(&right_reference) {
        NormalizedCore::Unchanged
    } else {
        let core = normalize_core(
            right_reference,
            TermSources::new(left, right, generated),
            context,
            control,
            cancelled,
        )?;
        if cache_core_normalized && matches!(core, NormalizedCore::Unchanged) {
            core_normalized.insert(right_reference);
        }
        core
    };
    // When both weak heads reduce to identical standalone expressions
    // (e.g. beta-redexes in generated noConfusion principles reducing
    // to identical noConfusionType applications), reflexivity decides
    // the pair immediately without redundant delta unfolding.
    if let (
        NormalizedCore::Complete {
            result: left_result,
            ..
        },
        NormalizedCore::Complete {
            result: right_result,
            ..
        },
    ) = (&left_core, &right_core)
        && left_result.reductions != 0
        && right_result.reductions != 0
        && left_result.term == right_result.term
    {
        return Ok(SlowStep::Continue);
    }
    // Auxiliary K-gate reductions count as work, but a failed gate
    // can leave the compared term unchanged. Do not resubmit that
    // same pair forever merely because the gate spent reductions.
    // The zero-shift structural comparison is metered by this query.
    let mut next_left = left_reference;
    let mut next_right = right_reference;
    for (reference, core, next) in [
        (left_reference, left_core, &mut next_left),
        (right_reference, right_core, &mut next_right),
    ] {
        if let NormalizedCore::Complete { result, copied } = core
            && result.reductions != 0
        {
            let candidate = retain_normalized(generated, reference.side(), result.term, copied);
            if !result.has_auxiliary_work
                || !eta_structurally_equal(
                    candidate,
                    reference,
                    0,
                    TermSources::new(left, right, generated),
                    control,
                    cancelled,
                )?
            {
                *next = candidate;
            }
        }
    }
    if next_left != left_reference || next_right != right_reference {
        pending.push((
            next_left,
            next_right,
            offset_context,
            StringComparisonContext::Ordinary,
            decomposed,
        ));
        return Ok(SlowStep::Continue);
    }

    // A saturated recursor must keep its major until iota has
    // had an opportunity to fire. If both weak heads stayed stuck,
    // congruence is still a valid sufficient proof; do not turn
    // equal arguments beneath a neutral recursor into a deferral.
    match compare_pair(
        left_reference,
        right_reference,
        TermSources::new(left, right, generated),
        context,
        true,
        control,
        cancelled,
    )? {
        PairAction::Push1((first, second)) => {
            pending.push((first, second, offset_context, string_context, true));
            return Ok(SlowStep::Continue);
        }
        PairAction::Push2 {
            first,
            second,
            injective,
        } => {
            let decomposed = decomposed || !injective;
            pending.push((
                second.0,
                second.1,
                offset_context,
                string_context,
                decomposed,
            ));
            pending.push((first.0, first.1, offset_context, string_context, decomposed));
            return Ok(SlowStep::Continue);
        }
        _ => {}
    }
    Ok(SlowStep::Next)
}

#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn run_slow_string_nat_phase(
    left: &WireExpr,
    right: &WireExpr,
    left_reference: DefEqTerm,
    right_reference: DefEqTerm,
    offset_context: NatOffsetContext,
    string_context: StringComparisonContext,
    decomposed: bool,
    context: &WhnfContext,
    scope: ConversionScope,
    generated: &mut GeneratedPool,
    pending: &mut Vec<(
        DefEqTerm,
        DefEqTerm,
        NatOffsetContext,
        StringComparisonContext,
        bool,
    )>,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<SlowStep, SlowHalt> {
    if let Some((side, term)) = string_expansion(
        left_reference,
        right_reference,
        TermSources::new(left, right, generated),
        control,
        cancelled,
    )? {
        // The enclosing function may erase this argument, or
        // return a proof whose value is irrelevant. Expanding a
        // string cannot restore negative authority lost above it.
        let next_string_context = if decomposed {
            string_context
        } else {
            StringComparisonContext::MatchedExpansion
        };
        match side {
            DefEqSide::Left => {
                let next_left = retain_generated(generated, DefEqSide::Left, term);
                pending.push((
                    next_left,
                    right_reference,
                    offset_context,
                    next_string_context,
                    decomposed,
                ));
            }
            DefEqSide::Right => {
                let next_right = retain_generated(generated, DefEqSide::Right, term);
                pending.push((
                    left_reference,
                    next_right,
                    offset_context,
                    next_string_context,
                    decomposed,
                ));
            }
        }
        return Ok(SlowStep::Continue);
    }

    let left_is_nat = {
        let term = TermSources::new(left, right, generated).source(left_reference)?;
        is_potential_nat_reduction(term, left_reference.root)
    };
    let right_is_nat = {
        let term = TermSources::new(left, right, generated).source(right_reference)?;
        is_potential_nat_reduction(term, right_reference.root)
    };
    // The pin's `lazy_delta_reduction` tries `reduce_nat` on the
    // left and then the right before *every* delta step, whatever
    // the other side's definition height. Deferring it while the
    // companion can still unfold lets height order delta-unfold a
    // closed `Nat.add`/`Nat.sub`/`Nat.pow` application itself, which
    // walks its structural recursion over the literal's magnitude
    // (`Char.toUpper._proof_1`, `2^32` fuel) instead of evaluating it.
    if left_is_nat
        && let Some(term) = reduce_nat_candidate(
            left_reference,
            right_reference,
            TermSources::new(left, right, generated),
            context,
            scope.nat,
            control,
            cancelled,
        )?
    {
        let next_left = retain_generated(generated, DefEqSide::Left, term);
        pending.push((
            next_left,
            right_reference,
            offset_context,
            string_context,
            decomposed,
        ));
        return Ok(SlowStep::Continue);
    }
    if right_is_nat
        && let Some(term) = reduce_nat_candidate(
            right_reference,
            left_reference,
            TermSources::new(left, right, generated),
            context,
            scope.nat,
            control,
            cancelled,
        )?
    {
        let next_right = retain_generated(generated, DefEqSide::Right, term);
        pending.push((
            left_reference,
            next_right,
            offset_context,
            string_context,
            decomposed,
        ));
        return Ok(SlowStep::Continue);
    }
    Ok(SlowStep::Next)
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
#[inline(never)]
fn run_slow_heights_phase(
    references: (DefEqTerm, DefEqTerm),
    originals: (&WireExpr, &WireExpr),
    generated: &mut GeneratedPool,
    work: (
        &mut Vec<(
            DefEqTerm,
            DefEqTerm,
            NatOffsetContext,
            StringComparisonContext,
            bool,
        )>,
        NatOffsetContext,
        StringComparisonContext,
        bool,
    ),
    context: &WhnfContext,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<Option<(Option<(u8, u32)>, Option<(u8, u32)>)>, SlowHalt> {
    lazy_delta_heights(
        references, originals, generated, work, context, control, cancelled,
    )
}

#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn run_slow_eta_inductive_phase(
    left: &WireExpr,
    right: &WireExpr,
    left_reference: DefEqTerm,
    right_reference: DefEqTerm,
    string_context: StringComparisonContext,
    decomposed: bool,
    need: DefEqDeferred,
    context: &WhnfContext,
    generated: &mut GeneratedPool,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<SlowStep, SlowHalt> {
    if exact_function_eta(
        left_reference,
        right_reference,
        (left, right),
        generated,
        context,
        control,
        cancelled,
    )? {
        return Ok(SlowStep::Continue);
    }
    // Structure eta (KR-312) first requires equal inferred
    // types (pin type_checker.cpp:820). Identical projections
    // do not establish that a record's parameters or universe
    // levels agree. Leave this rule to the typed converter.
    // A negative answer from a child compared by congruence does
    // not decide its parents: their function might erase it.
    if !decomposed {
        let sources = TermSources::new(left, right, generated);
        let left_head = match need.left_class {
            ExpressionClass::Apply | ExpressionClass::Constant => {
                saturated_inductive_head(left_reference, sources, context, control, cancelled)?
            }
            _ => None,
        };
        let right_head = match need.right_class {
            ExpressionClass::Apply | ExpressionClass::Constant => {
                saturated_inductive_head(right_reference, sources, context, control, cancelled)?
            }
            _ => None,
        };
        let left_rigid_type = matches!(
            need.left_class,
            ExpressionClass::Sort | ExpressionClass::Forall
        ) || left_head.is_some();
        let right_rigid_type = matches!(
            need.right_class,
            ExpressionClass::Sort | ExpressionClass::Forall
        ) || right_head.is_some();

        let left_ctor = match need.left_class {
            ExpressionClass::Apply | ExpressionClass::Constant
                if left_head.is_none()
                    && matches!(
                        control.spines.get(&left_reference),
                        Some(spine::Demand::Constructor)
                    ) =>
            {
                saturated_non_prop_multi_ctor(left_reference, sources, context, control, cancelled)?
            }
            _ => None,
        };
        let right_ctor = match need.right_class {
            ExpressionClass::Apply | ExpressionClass::Constant
                if right_head.is_none()
                    && matches!(
                        control.spines.get(&right_reference),
                        Some(spine::Demand::Constructor)
                    ) =>
            {
                saturated_non_prop_multi_ctor(
                    right_reference,
                    sources,
                    context,
                    control,
                    cancelled,
                )?
            }
            _ => None,
        };

        let mismatch = match (need.left_class, need.right_class) {
            (ExpressionClass::Forall, ExpressionClass::Apply | ExpressionClass::Constant)
                if right_head.is_some() =>
            {
                Some(DefEqMismatch::ForallInductive {
                    left: left_reference.location(),
                    right: right_reference.location(),
                })
            }
            (ExpressionClass::Apply | ExpressionClass::Constant, ExpressionClass::Forall)
                if left_head.is_some() =>
            {
                Some(DefEqMismatch::ForallInductive {
                    left: left_reference.location(),
                    right: right_reference.location(),
                })
            }
            (ExpressionClass::Sort, ExpressionClass::Apply | ExpressionClass::Constant)
                if right_head.is_some() =>
            {
                Some(DefEqMismatch::SortInductive {
                    left: left_reference.location(),
                    right: right_reference.location(),
                })
            }
            (ExpressionClass::Apply | ExpressionClass::Constant, ExpressionClass::Sort)
                if left_head.is_some() =>
            {
                Some(DefEqMismatch::SortInductive {
                    left: left_reference.location(),
                    right: right_reference.location(),
                })
            }
            (
                ExpressionClass::Apply | ExpressionClass::Constant,
                ExpressionClass::Apply | ExpressionClass::Constant,
            ) if matches!((&left_head, &right_head), (Some(a), Some(b)) if a != b) => {
                Some(DefEqMismatch::InductiveHeads {
                    left: left_reference.location(),
                    right: right_reference.location(),
                })
            }
            _ if matches!((&left_ctor, &right_ctor), (Some(a), Some(b)) if a != b) => {
                Some(DefEqMismatch::DataConstructors {
                    left: left_reference.location(),
                    right: right_reference.location(),
                })
            }
            _ if left_rigid_type
                && has_rigid_var_head(right_reference, sources, context, control, cancelled)? =>
            {
                Some(DefEqMismatch::RigidTypeVar {
                    left: left_reference.location(),
                    right: right_reference.location(),
                })
            }
            _ if right_rigid_type
                && has_rigid_var_head(left_reference, sources, context, control, cancelled)? =>
            {
                Some(DefEqMismatch::RigidTypeVar {
                    left: left_reference.location(),
                    right: right_reference.location(),
                })
            }
            _ if left_ctor.is_some()
                && (right_rigid_type
                    || has_rigid_var_head(
                        right_reference,
                        sources,
                        context,
                        control,
                        cancelled,
                    )?) =>
            {
                Some(DefEqMismatch::DataConstructorVar {
                    left: left_reference.location(),
                    right: right_reference.location(),
                })
            }
            _ if right_ctor.is_some()
                && (left_rigid_type
                    || has_rigid_var_head(
                        left_reference,
                        sources,
                        context,
                        control,
                        cancelled,
                    )?) =>
            {
                Some(DefEqMismatch::DataConstructorVar {
                    left: left_reference.location(),
                    right: right_reference.location(),
                })
            }
            _ => None,
        };
        if let Some(mismatch) = mismatch {
            return Ok(SlowStep::Finish(Box::new(DefEqOutcome::NotEqual {
                mismatch,
                progress: control.progress,
            })));
        }
    }
    trace_unresolved(
        &need,
        left_reference,
        right_reference,
        left,
        right,
        generated,
    );
    Ok(SlowStep::Finish(Box::new(unresolved_pair(
        need,
        left_reference,
        right_reference,
        string_context,
        control.progress,
    ))))
}

#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn run_slow_delta_phase(
    left: &WireExpr,
    right: &WireExpr,
    left_reference: DefEqTerm,
    right_reference: DefEqTerm,
    left_height: Option<(u8, u32)>,
    right_height: Option<(u8, u32)>,
    offset_context: NatOffsetContext,
    string_context: StringComparisonContext,
    decomposed: bool,
    need: DefEqDeferred,
    context: &WhnfContext,
    scope: ConversionScope,
    memo: &mut ArgumentMemo,
    generated: &mut GeneratedPool,
    pending: &mut Vec<(
        DefEqTerm,
        DefEqTerm,
        NatOffsetContext,
        StringComparisonContext,
        bool,
    )>,
    core_normalized: &mut crate::whnf::memo::FastHashSet<DefEqTerm>,
    control: &mut SlowControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<SlowStep, SlowHalt> {
    let (unfold_left, unfold_right) = match (left_height, right_height) {
        (None, None) => return Ok(SlowStep::Continue),
        (Some(_), None) => (Some(NormalizationMode::DeltaStep), None),
        (None, Some(_)) => (None, Some(NormalizationMode::DeltaStep)),
        (Some(left_height), Some(right_height)) => {
            if left_height == right_height {
                let same = regular_same_head_apps_def_eq(
                    left_reference,
                    right_reference,
                    left,
                    right,
                    generated,
                    context,
                    scope,
                    control,
                    memo,
                    cancelled,
                )?;
                match same {
                    SameHeadArguments::Equal => return Ok(SlowStep::Continue),
                    SameHeadArguments::Undecided
                        if scope.arguments == UndecidedArguments::Defer
                            && string_context == StringComparisonContext::Ordinary =>
                    {
                        trace_unresolved(
                            &need,
                            left_reference,
                            right_reference,
                            left,
                            right,
                            generated,
                        );
                        return Ok(SlowStep::Finish(Box::new(unresolved_pair(
                            need,
                            left_reference,
                            right_reference,
                            string_context,
                            control.progress,
                        ))));
                    }
                    SameHeadArguments::Undecided | SameHeadArguments::Unfold => {}
                }
                (
                    Some(NormalizationMode::DeltaStep),
                    Some(NormalizationMode::DeltaStep),
                )
            } else if left_height > right_height {
                (Some(NormalizationMode::DeltaStep), None)
            } else {
                (None, Some(NormalizationMode::DeltaStep))
            }
        }
    };

    let mut next_left = left_reference;
    let mut next_right = right_reference;
    if let Some(mode) = unfold_left {
        let (result, copied) = normalize(
            left_reference,
            TermSources::new(left, right, generated),
            context,
            mode,
            control,
            cancelled,
        )?;
        if result.delta_reductions == 0 {
            trace_unresolved(
                &need,
                left_reference,
                right_reference,
                left,
                right,
                generated,
            );
            return Ok(SlowStep::Finish(Box::new(unresolved_pair(
                need,
                left_reference,
                right_reference,
                string_context,
                control.progress,
            ))));
        }
        next_left = retain_normalized(generated, DefEqSide::Left, result.term, copied);
        if scope.arguments == UndecidedArguments::Defer {
            core_normalized.insert(next_left);
        }
    }
    if let Some(mode) = unfold_right {
        let (result, copied) = normalize(
            right_reference,
            TermSources::new(left, right, generated),
            context,
            mode,
            control,
            cancelled,
        )?;
        if result.delta_reductions == 0 {
            trace_unresolved(
                &need,
                left_reference,
                right_reference,
                left,
                right,
                generated,
            );
            return Ok(SlowStep::Finish(Box::new(unresolved_pair(
                need,
                left_reference,
                right_reference,
                string_context,
                control.progress,
            ))));
        }
        next_right = retain_normalized(generated, DefEqSide::Right, result.term, copied);
        if scope.arguments == UndecidedArguments::Defer {
            core_normalized.insert(next_right);
        }
    }
    pending.push((
        next_left,
        next_right,
        offset_context,
        StringComparisonContext::Ordinary,
        decomposed,
    ));
    Ok(SlowStep::Continue)
}

fn slow_outcome(result: Result<DefEqOutcome, SlowHalt>) -> DefEqOutcome {
    match result {
        Ok(outcome) => outcome,
        Err(SlowHalt::Stop(stop)) => DefEqOutcome::Inconclusive(*stop),
        Err(SlowHalt::Refusal {
            side,
            refusal,
            progress,
        }) => DefEqOutcome::Refused {
            side,
            refusal: *refusal,
            progress: *progress,
        },
        Err(SlowHalt::Fault(fault)) => DefEqOutcome::InternalFault(fault),
    }
}

fn original_location(side: DefEqSide, index: usize) -> DefEqLocation {
    DefEqLocation {
        side,
        generation: 0,
        index,
    }
}

fn map_quick_mismatch(mismatch: QuickDefEqMismatch) -> DefEqMismatch {
    match mismatch {
        QuickDefEqMismatch::SortLevels { left, right } => DefEqMismatch::SortLevels {
            left: original_location(DefEqSide::Left, left),
            right: original_location(DefEqSide::Right, right),
        },
        QuickDefEqMismatch::NatLiterals { left, right } => DefEqMismatch::NatLiterals {
            left: original_location(DefEqSide::Left, left),
            right: original_location(DefEqSide::Right, right),
        },
        QuickDefEqMismatch::StringLiterals { left, right } => DefEqMismatch::StringLiterals {
            left: original_location(DefEqSide::Left, left),
            right: original_location(DefEqSide::Right, right),
        },
    }
}

/// Run the counted quick phase followed by height-ordered slow conversion.
pub fn def_eq(
    left: &WireExpr,
    right: &WireExpr,
    context: &WhnfContext,
    budget: DefEqBudget,
) -> DefEqOutcome {
    def_eq_with(left, right, context, budget, || false)
}

/// Run conversion with cooperative cancellation shared by every phase.
pub fn def_eq_with(
    left: &WireExpr,
    right: &WireExpr,
    context: &WhnfContext,
    budget: DefEqBudget,
    mut cancelled: impl FnMut() -> bool,
) -> DefEqOutcome {
    def_eq_scoped_with(
        left,
        right,
        context,
        budget,
        ConversionScope {
            nat: NatReductionScope::ClosedPair,
            arguments: UndecidedArguments::Unfold,
        },
        &mut ArgumentMemo::default(),
        &mut cancelled,
    )
}

/// Ordinary conversion for a caller that decides a deferred pair with types:
/// see [`UndecidedArguments::Defer`].
pub(crate) fn def_eq_before_typed_with(
    left: &WireExpr,
    right: &WireExpr,
    context: &WhnfContext,
    budget: DefEqBudget,
    mut cancelled: impl FnMut() -> bool,
) -> DefEqOutcome {
    def_eq_scoped_with(
        left,
        right,
        context,
        budget,
        ConversionScope {
            nat: NatReductionScope::ClosedPair,
            arguments: UndecidedArguments::Defer,
        },
        &mut ArgumentMemo::default(),
        &mut cancelled,
    )
}

pub(crate) fn def_eq_before_typed_with_memo(
    left: &WireExpr,
    right: &WireExpr,
    context: &WhnfContext,
    budget: DefEqBudget,
    memo: &mut ArgumentMemo,
    mut cancelled: impl FnMut() -> bool,
) -> DefEqOutcome {
    def_eq_scoped_with(
        left,
        right,
        context,
        budget,
        ConversionScope {
            nat: NatReductionScope::ClosedPair,
            arguments: UndecidedArguments::Defer,
        },
        memo,
        &mut cancelled,
    )
}

/// The pin's query-local `m_eager_reduce` conversion. This differs from
/// ordinary conversion only by allowing KR-313 to try WHNF on open Nat
/// operands; unresolved free variables still leave the pair deferred.
pub(crate) fn def_eq_eager_with(
    left: &WireExpr,
    right: &WireExpr,
    context: &WhnfContext,
    budget: DefEqBudget,
    mut cancelled: impl FnMut() -> bool,
) -> DefEqOutcome {
    def_eq_scoped_with(
        left,
        right,
        context,
        budget,
        ConversionScope {
            nat: NatReductionScope::EagerOpenPair,
            arguments: UndecidedArguments::Unfold,
        },
        &mut ArgumentMemo::default(),
        &mut cancelled,
    )
}

/// Entry point for callers (`regular_same_head_apps_def_eq`) that already ran
/// zero-copy `quick::run_at` (which did not return `Equal`) and checked `memo.recall`.
/// Skips redundant quick comparison, redundant memo lookup, and duplicate memo insertion.
#[allow(clippy::too_many_arguments)]
fn def_eq_after_quick_scoped_with(
    left: &WireExpr,
    right: &WireExpr,
    context: &WhnfContext,
    budget: DefEqBudget,
    quick_comparisons: u64,
    scope: ConversionScope,
    memo: &mut ArgumentMemo,
    cancelled: &mut dyn FnMut() -> bool,
) -> DefEqOutcome {
    slow_outcome(run_slow(
        left,
        right,
        context,
        budget,
        quick_comparisons,
        scope,
        memo,
        cancelled,
    ))
}

#[inline(never)]
#[allow(clippy::result_large_err)]
fn run_quick_phase(
    left: &WireExpr,
    right: &WireExpr,
    budget: QuickDefEqBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<u64, DefEqOutcome> {
    match quick_def_eq_with(left, right, budget, cancelled) {
        QuickDefEqOutcome::Equal(result) => Err(DefEqOutcome::Equal(DefEqProgress {
            quick_comparisons: result.comparisons,
            ..DefEqProgress::default()
        })),
        QuickDefEqOutcome::NotEqual {
            mismatch,
            completed_comparisons,
        } => {
            // Quick congruence can discover different literal arguments under
            // a function that erases them. Only a root atomic mismatch is a
            // final negative verdict; nested mismatches need actual conversion.
            if matches!(
                (left.node(left.root()), right.node(right.root())),
                (Some(ExprNode::Sort { .. }), Some(ExprNode::Sort { .. }))
                    | (
                        Some(ExprNode::NatLiteral { .. }),
                        Some(ExprNode::NatLiteral { .. })
                    )
                    | (
                        Some(ExprNode::StringLiteral(_)),
                        Some(ExprNode::StringLiteral(_))
                    )
            ) {
                Err(DefEqOutcome::NotEqual {
                    mismatch: map_quick_mismatch(mismatch),
                    progress: DefEqProgress {
                        quick_comparisons: completed_comparisons,
                        ..DefEqProgress::default()
                    },
                })
            } else {
                Ok(completed_comparisons)
            }
        }
        QuickDefEqOutcome::Deferred {
            completed_comparisons,
            ..
        } => Ok(completed_comparisons),
        QuickDefEqOutcome::Inconclusive(stop) => {
            Err(DefEqOutcome::Inconclusive(DefEqStop::Quick(stop)))
        }
        QuickDefEqOutcome::InternalFault(fault) => {
            Err(DefEqOutcome::InternalFault(DefEqFault::Quick(fault)))
        }
    }
}

fn def_eq_scoped_with(
    left: &WireExpr,
    right: &WireExpr,
    context: &WhnfContext,
    budget: DefEqBudget,
    scope: ConversionScope,
    memo: &mut ArgumentMemo,
    cancelled: &mut dyn FnMut() -> bool,
) -> DefEqOutcome {
    let completed_comparisons = match run_quick_phase(left, right, budget.quick, &mut *cancelled) {
        Ok(comparisons) => comparisons,
        Err(outcome) => return outcome,
    };
    if matches!(memo.recall(left, right, scope.nat), Some(Remembered::Equal)) {
        return DefEqOutcome::Equal(DefEqProgress {
            quick_comparisons: completed_comparisons,
            ..DefEqProgress::default()
        });
    }
    let out = slow_outcome(run_slow(
        left,
        right,
        context,
        budget,
        completed_comparisons,
        scope,
        memo,
        cancelled,
    ));
    if matches!(out, DefEqOutcome::Equal(_)) {
        memo.remember(left.clone(), right.clone(), scope.nat, Remembered::Equal);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire::ExprId;

    #[test]
    fn private_arena_corruption_is_an_internal_fault() {
        let root = ExprId::from_index(0).expect("zero expression index");
        let term = WireExpr::from_parts(
            vec![ExprNode::Apply {
                function: root,
                argument: root,
            }],
            Vec::new(),
            root,
        );
        assert_eq!(
            quick_def_eq(&term, &term, QuickDefEqBudget::unlimited()),
            QuickDefEqOutcome::InternalFault(QuickDefEqFault::NonBackwardExpressionReference {
                side: QuickDefEqSide::Left,
                parent: 0,
                child: 0,
            })
        );
        assert_eq!(
            def_eq(
                &term,
                &term,
                &WhnfContext::default(),
                DefEqBudget::unlimited(),
            ),
            DefEqOutcome::InternalFault(DefEqFault::Quick(
                QuickDefEqFault::NonBackwardExpressionReference {
                    side: QuickDefEqSide::Left,
                    parent: 0,
                    child: 0,
                }
            ))
        );
    }

    /// The same-head shortcut copies each argument out of its arena before
    /// comparing it, and the copy is charged like every other materialization.
    /// Once the argument memo answers a repeated pair, the nested comparison that
    /// used to account for this work is skipped, so an uncharged copy would be
    /// work no budget bounds.
    #[test]
    fn a_shortcut_argument_copy_is_charged_to_the_conversion() {
        let id = |index: usize| ExprId::from_index(index).expect("small expression index");
        let name = |text: &str| WireName::from_parts(vec![NamePart::Text(text.into())]);
        // `f an_argument`, with the argument at index 1.
        let term = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("f"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("an_argument_with_a_long_name"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Apply {
                    function: id(0),
                    argument: id(1),
                },
            ],
            Vec::new(),
            id(2),
        );
        let generated = Vec::new();
        let argument = DefEqTerm::original(DefEqSide::Left, id(1));
        let copy_under = |budget: DefEqBudget| {
            let mut control = SlowControl::new(budget, 0);
            let copy = materialize_subterm_wire(
                argument,
                TermSources::new(&term, &term, &generated),
                &mut control,
                &mut || false,
            );
            (copy, control.progress)
        };

        let (copy, progress) = copy_under(DefEqBudget::unlimited());
        assert!(
            copy.is_ok(),
            "the argument copies under an unlimited budget"
        );
        let Ok(copy) = copy else { return };
        let units = copy
            .nodes()
            .iter()
            .map(expression_owned_units)
            .chain(copy.levels().iter().map(level_owned_units))
            .sum::<u64>();
        assert!(units > 0);
        assert_eq!(progress.materialized_owned_units, units);
        assert_eq!(
            progress.materialized_arena_nodes,
            usize_units(copy.nodes().len() + copy.levels().len())
        );

        let (short, _) = copy_under(DefEqBudget {
            max_materialized_owned_units: units - 1,
            ..DefEqBudget::unlimited()
        });
        assert!(
            matches!(
                &short,
                Err(SlowHalt::Stop(stop)) if matches!(
                    **stop,
                    DefEqStop::Resource { limit: DefEqLimit::MaterializedOwnedUnits, .. }
                )
            ),
            "a budget one unit short of the copy must stop the conversion, typed"
        );
    }

    #[test]
    fn a_noncanonical_private_nat_literal_faults_before_offset_materialization() {
        let root = ExprId::from_index(0).expect("zero expression index");
        let noncanonical = WireExpr::from_parts(
            vec![ExprNode::NatLiteral {
                limbs_le: crate::wire::SmallLimbs::one(0),
            }],
            Vec::new(),
            root,
        );
        let other = WireExpr::from_parts(
            vec![ExprNode::Constant {
                name: WireName::default(),
                levels: crate::wire::SmallLevels::new(),
            }],
            Vec::new(),
            root,
        );
        assert_eq!(
            def_eq(
                &noncanonical,
                &other,
                &WhnfContext::default(),
                DefEqBudget::unlimited(),
            ),
            DefEqOutcome::InternalFault(DefEqFault::NonCanonicalNatLiteral {
                location: DefEqLocation {
                    side: DefEqSide::Left,
                    generation: 0,
                    index: 0,
                },
            })
        );
    }

    #[test]
    fn generated_pool_sweeps_unreachable_generations_without_recycling_indices() {
        let root = ExprId::from_index(0).expect("zero expression index");
        let small = WireExpr::from_parts(
            vec![ExprNode::NatLiteral {
                limbs_le: crate::wire::SmallLimbs::one(1),
            }],
            Vec::new(),
            root,
        );
        let mut pool = GeneratedPool::default();
        let dead_idx = pool.push(small.clone(), false);
        let live_idx = pool.push(small.clone(), true);
        // Simulate exceeding the compaction threshold while only `live_idx`
        // remains referenced on `pending`.
        pool.live_nodes = COMPACT_GENERATED_NODES + 1;
        let pending = vec![(
            DefEqTerm {
                source: DefEqSource::Generated {
                    index: live_idx as u32,
                    side: DefEqSide::Left,
                },
                root,
            },
            DefEqTerm::original(DefEqSide::Right, root),
            NatOffsetContext::Fresh,
            StringComparisonContext::Ordinary,
            false,
        )];
        pool.sweep_unreachable(&pending);
        assert!(
            pool[dead_idx].is_none(),
            "unreachable generation must be dropped"
        );
        assert!(
            pool[live_idx].is_some(),
            "reachable generation must survive compaction"
        );
        assert_eq!(pool.live_nodes, 1);
        let next_idx = pool.push(small, false);
        assert_eq!(
            next_idx,
            live_idx + 1,
            "generation indices must stay strictly monotonic"
        );
    }
}
