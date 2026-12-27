//! Primitive structural recursion, compiled into the match recursor's hypotheses.
//!
//! A recursive name is a private local marker, never an environment declaration.
//! Only calls on an immediate recursive constructor field, fully applied when
//! function-valued, may replace that marker.
//! The recursor computes the entire body: binder-free contexts around a selected
//! match are distributed into its hygienic branches before motive construction.
//! An inner subexpression's hypothesis cannot stand for the whole function. Arguments retained
//! as fixed must be the original locals or their domain-checked eta expansions;
//! changed arguments are generalized without conversion erasing their contents.
use super::*;
use fln_env::constants::ConstantInfo;
mod constrained;
mod context;
mod course;
mod lambdas;
mod matrix;
mod mutual_structural;
mod obligation;
mod well_founded;
pub(super) use constrained::ConstrainedBranch;
pub(super) use course::{Build as CourseBuild, course_binder_name};
pub(in crate::source) use mutual_structural::{StructuralMember, StructuralPlan};
pub(super) use obligation::OriginalBody;
use std::collections::{HashMap, HashSet};
pub(super) use well_founded::Executable as WellFoundedExecutable;
pub(super) use well_founded::Hint as WellFoundedHint;
pub(super) use well_founded::State as WellFounded;
pub(in crate::source) use well_founded::decreasing_tactic_expansion;
pub(in crate::source) use well_founded::mutual::{
    MemberHint, MemberProbeSnapshot, MutualMember, Plan as WellFoundedPlan,
    Probe as MutualMeasureRequest, strongly_connected,
};

/// One checked entry of the mutual GuessLex call matrix. Unknown is a completed
/// failed comparison, distinct from an entry the lazy search has not inspected.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MutualMeasureRelation {
    Eq,
    Lt,
    Le,
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecursionError {
    ResultTypeRequired,
    RootMatchRequired,
    ExplicitParameterRequired,
    NotDecreasing,
    /// Every member of a recursive component forwards its arguments unchanged.
    UnchangedArgumentCycle,
    ChangedParameter,
    /// Internal request to rebuild this candidate's motive. The header local
    /// identifies its owner across nested local-function/proof checkpoints.
    GeneralizeParameter {
        owner: FVarId,
        positions: Vec<usize>,
    },
    ChangedIndex,
    PartialApplication,
    WellFoundedMeasureRequired,
    WellFoundedRelationUnsupported,
    WellFoundedMeasureDependsOnVaryingParameter,
    WellFoundedMeasureOrderUnsupported,
    WellFoundedArgumentRequired,
    FixedArgumentConversionUnsupported,
    WellFoundedMeasureSearchFailed,
    RecursionInDecreasingProof,
    StructuralMeasureNotParameter,
    StructuralParameterNotInductive,
    TerminationBinderCount {
        bound: usize,
        available: usize,
    },
    /// `checkCodomains` (Lean/Elab/PreDefinition/WF/Rel.lean): every member of a
    /// mutual well-founded group needs a measure of one common type.
    MutualMeasureTypeMismatch {
        first: Name,
        other: Name,
    },
    /// A mutual well-founded group outside the supported slice: Nat measures on
    /// every member, fixed parameters as one common unreordered prefix.
    MutualWellFoundedUnsupported(&'static str),
    /// Internal result of a discarded mutual GuessLex candidate. No declaration
    /// is produced until all calls in the component have selected one measure.
    MutualMeasureProbe {
        relations: Vec<(usize, MutualMeasureRelation)>,
        total: usize,
        complex: bool,
    },
    /// A structurally recursive SCC outside the admitted shared-family construction.
    MutualStructuralUnsupported(&'static str),
}

impl RecursionError {
    /// Whether the recursion backend lacks the machinery to judge this case.
    /// The source driver and tactic checkpoints must agree on these stops.
    pub fn is_capability_gap(&self) -> bool {
        match self {
            Self::MutualStructuralUnsupported(_)
            | Self::MutualWellFoundedUnsupported(_)
            | Self::WellFoundedMeasureRequired
            | Self::WellFoundedMeasureSearchFailed
            | Self::WellFoundedRelationUnsupported
            | Self::WellFoundedMeasureOrderUnsupported
            | Self::FixedArgumentConversionUnsupported => true,
            Self::ResultTypeRequired
            | Self::RootMatchRequired
            | Self::ExplicitParameterRequired
            | Self::NotDecreasing
            | Self::UnchangedArgumentCycle
            | Self::ChangedParameter
            | Self::GeneralizeParameter { .. }
            | Self::ChangedIndex
            | Self::PartialApplication
            | Self::WellFoundedMeasureDependsOnVaryingParameter
            | Self::WellFoundedArgumentRequired
            | Self::RecursionInDecreasingProof
            | Self::StructuralMeasureNotParameter
            | Self::StructuralParameterNotInductive
            | Self::TerminationBinderCount { .. }
            | Self::MutualMeasureTypeMismatch { .. }
            | Self::MutualMeasureProbe { .. } => false,
        }
    }
}

impl std::fmt::Display for RecursionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::TerminationBinderCount { bound, available } => {
                return write!(
                    f,
                    "{bound} parameters bound in `termination_by`, but the function body only binds {available} parameters"
                );
            }
            Self::MutualMeasureTypeMismatch { first, other } => {
                return write!(
                    f,
                    "The termination measures of mutually recursive functions must have the same return type, but the termination measures of {} and {} differ",
                    first.to_display_string(),
                    other.to_display_string()
                );
            }
            Self::MutualWellFoundedUnsupported(shape) => {
                return write!(f, "mutual well-founded recursion is not supported here: {shape}");
            }
            Self::MutualMeasureProbe { .. } => "internal mutual termination-measure probe",
            Self::MutualStructuralUnsupported(shape) => {
                return write!(f, "mutual structural recursion is not supported here: {shape}");
            }
            Self::ResultTypeRequired => "recursive definition requires an explicit result type",
            Self::RootMatchRequired => {
                "structural recursion requires a body matching a function parameter"
            }
            Self::ExplicitParameterRequired => {
                "structural recursion requires an explicit decreasing parameter"
            }
            Self::NotDecreasing => {
                "recursive call is not on an immediate recursive constructor field"
            }
            Self::UnchangedArgumentCycle => {
                "recursive calls form a cycle with unchanged arguments"
            }
            Self::ChangedParameter => "recursive call changes a fixed parameter",
            Self::GeneralizeParameter { .. } => "recursive parameter requires generalization",
            Self::ChangedIndex => "recursive call indices do not match its structural child's type",
            Self::PartialApplication => {
                "recursive function escapes without its decreasing argument"
            }
            Self::WellFoundedMeasureRequired => {
                "well-founded measure inference found no supported Nat-valued parameter; provide an explicit termination_by measure"
            }
            Self::WellFoundedRelationUnsupported => {
                "Nat-valued termination measures require the active WellFoundedRelation Nat instance to use Nat.lt"
            }
            Self::WellFoundedMeasureDependsOnVaryingParameter => {
                "the termination measure's type and well-founded relation must not depend on the function's varying parameters"
            }
            Self::WellFoundedMeasureOrderUnsupported => {
                "well-founded inference cannot skip earlier SizeOf or lexicographic measures; provide an explicit Nat-valued termination_by measure"
            }
            Self::WellFoundedArgumentRequired => {
                "well-founded recursion requires at least one varying argument"
            }
            Self::FixedArgumentConversionUnsupported => {
                "well-founded fixed-argument analysis does not yet support this proof-dependent conversion"
            }
            Self::WellFoundedMeasureSearchFailed => {
                "could not find a Nat parameter decreasing on every recursive call; provide termination_by or decreasing_by"
            }
            Self::RecursionInDecreasingProof => {
                "a decreasing_by proof cannot call the recursive function"
            }
            Self::StructuralMeasureNotParameter => {
                "the termination measure of a structurally recursive function must be one of its parameters"
            }
            Self::StructuralParameterNotInductive => {
                "cannot use specified measure for structural recursion: its type is not an inductive"
            }
        })
    }
}
fn error(reason: RecursionError) -> NatDefinitionElabError {
    failure(SourceInferenceError::Recursion(reason))
}

/// The pin's `TerminationBy`: aliases bind only parameters after the declaration
/// colon. The measure remains source syntax until a surviving recursive call
/// actually needs it; a nonrecursive declaration does not elaborate its hint.
#[derive(Clone)]
pub(super) struct StructuralHint<'a> {
    aliases: Vec<Option<Name>>,
    measure: &'a Syntax,
}

#[derive(Clone)]
pub(super) enum TerminationHint<'a> {
    Structural(StructuralHint<'a>),
    /// Only safe definitions enter the structural-then-well-founded fallback.
    Automatic,
    WellFounded {
        hint: well_founded::Hint<'a>,
        allowed: bool,
    },
}

pub(super) fn termination_hint(
    syntax: &Syntax,
    well_founded_allowed: bool,
) -> Result<Option<TerminationHint<'_>>, NatDefinitionElabError> {
    if let Some(hint) = well_founded::hint(syntax)? {
        return Ok(Some(TerminationHint::WellFounded {
            hint,
            allowed: well_founded_allowed,
        }));
    }
    Ok(match structural_hint(syntax)? {
        Some(hint) => Some(TerminationHint::Structural(hint)),
        None if well_founded_allowed => Some(TerminationHint::Automatic),
        None => None,
    })
}

/// The binder of a structural definition's original-body obligation (`recursion/obligation.rs`):
/// `_fln_structural.<h>`, where `h` counts the parameters bound directly above it (the header
/// and the written leading lambdas). The obligation is the body the pin's `_sunfold` companion
/// holds, recursive calls still naming the definition, and source reduction unfolds through it
/// as the pin does (`reduce.rs`, `smart_unfolding`). Source text cannot spell a numeric name
/// component, so no written `let` carries this name.
pub(super) fn structural_obligation_name(parameters: usize) -> Name {
    Name::num(
        Name::from_components(["_fln_structural"]),
        parameters as u64,
    )
}

/// The `h` of [`structural_obligation_name`], or `None` for any other binder name.
pub(crate) fn structural_obligation_parameters(name: &Name) -> Option<usize> {
    let fln_core::name::LeafView::Num(parameters) = name.leaf_view() else {
        return None;
    };
    (!name.component_overflowed() && name.parent() == Name::from_components(["_fln_structural"]))
        .then(|| usize::try_from(parameters).ok())
        .flatten()
}

/// The pin compiles a structural definition from its pre-definition, not from the `brecOn`
/// term the kernel checks: `addAndCompilePartialRec` (vendored
/// `Lean/Elab/PreDefinition/Basic.lean:280-295`, called from `Structural/Main.lean:198`)
/// admits `f._unsafe_rec`, a `partial` definition whose body is the original one with each
/// recursive call renamed to the companion. Here that body is the definition's original-body
/// obligation (`structural_obligation_name`), read as `reduce.rs`'s `smart_unfolding` reads
/// it: `self` is the companion applied to the parameters bound outside the header. The
/// runtime already selects a linked companion (`fln::runtime::partial`), as it does for the
/// pin's imported structural definitions. `None` when the value lacks that shape.
pub(super) fn structural_companion(definition: &DefinitionVal) -> Option<DefinitionVal> {
    let mut binders = Vec::new();
    let mut body = &definition.value;
    while let ExprNode::Lam {
        binder_name,
        binder_type,
        body: inner,
        binder_info,
    } = body.node()
    {
        binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
        body = inner;
    }
    let ExprNode::LetE {
        decl_name, value, ..
    } = body.node()
    else {
        return None;
    };
    let header = structural_obligation_parameters(decl_name)?;
    let ExprNode::Lam { body: checked, .. } = value.node() else {
        return None;
    };
    let ExprNode::LetE {
        value: original, ..
    } = checked.node()
    else {
        return None;
    };
    let lambdas = u32::try_from(binders.len()).ok()?;
    let outer = binders.len().checked_sub(header)?;
    let name = Name::str(definition.base.name.clone(), "_unsafe_rec");
    let levels = definition
        .base
        .level_params
        .iter()
        .cloned()
        .map(Level::param)
        .collect();
    // Under the definition's lambdas the first parameter is `#(lambdas - 1)`.
    let mut reference = Expr::const_(name.clone(), levels);
    for position in 0..u32::try_from(outer).ok()? {
        reference = Expr::app(reference, Expr::bvar(lambdas - 1 - position).ok()?);
    }
    let mut value = original.subst_loose(0, &[reference]).ok()?;
    for (binder_name, binder_type, binder_info) in binders.into_iter().rev() {
        value = Expr::lam(binder_name, binder_type, value, binder_info);
    }
    if value.has_loose_bvars() || value.has_fvar() {
        return None;
    }
    Some(DefinitionVal {
        base: ConstantVal {
            name: name.clone(),
            level_params: definition.base.level_params.clone(),
            type_: definition.base.type_.clone(),
        },
        value,
        hints: ReducibilityHints::Opaque,
        safety: fln_env::constants::DefinitionSafety::Partial,
        all: vec![name],
    })
}

const MAX_SUNFOLD_WORK: usize = 500_000;

fn sunfold_mdata(tag: &str, expr: Expr) -> Expr {
    let mut data = fln_core::options::KVMap::new();
    data.insert(
        Name::from_components([tag]),
        fln_core::options::DataValue::OfBool(true),
    );
    Expr::mdata(data, expr)
}

fn has_sunfold_match(expr: &Expr, budget: &mut usize) -> bool {
    let mut stack = vec![expr];
    let mut seen = HashSet::new();
    while let Some(cur) = stack.pop() {
        let Some(next) = budget.checked_sub(1) else {
            return false;
        };
        *budget = next;
        if !seen.insert(cur.allocation_identity()) {
            continue;
        }
        match cur.node() {
            ExprNode::MData { data, expr: inner } => {
                if data.get_bool(&Name::from_components(["sunfoldMatch"]), false) {
                    return true;
                }
                stack.push(inner);
            }
            ExprNode::App { f, a } => {
                stack.push(a);
                stack.push(f);
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                stack.push(body);
                stack.push(binder_type);
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                stack.push(body);
                stack.push(value);
                stack.push(type_);
            }
            ExprNode::Proj { expr: inner, .. } => stack.push(inner),
            _ => {}
        }
    }
    false
}

fn mentions_any_const(expr: &Expr, targets: &[Name], budget: &mut usize) -> bool {
    let mut stack = vec![expr];
    let mut seen = HashSet::new();
    while let Some(cur) = stack.pop() {
        let Some(next) = budget.checked_sub(1) else {
            return false;
        };
        *budget = next;
        if !seen.insert(cur.allocation_identity()) {
            continue;
        }
        match cur.node() {
            ExprNode::Const { name, .. } => {
                if targets.contains(name) {
                    return true;
                }
            }
            ExprNode::App { f, a } => {
                stack.push(a);
                stack.push(f);
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                stack.push(body);
                stack.push(binder_type);
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                stack.push(body);
                stack.push(value);
                stack.push(type_);
            }
            ExprNode::MData { expr: inner, .. } | ExprNode::Proj { expr: inner, .. } => {
                stack.push(inner);
            }
            _ => {}
        }
    }
    false
}

fn count_leading_foralls(mut expr: &Expr, budget: &mut usize) -> Option<usize> {
    let mut count = 0usize;
    loop {
        *budget = budget.checked_sub(1)?;
        match expr.node() {
            ExprNode::ForallE { body, .. } => {
                count += 1;
                expr = body;
            }
            ExprNode::MData { expr: inner, .. } => expr = inner,
            _ => return Some(count),
        }
    }
}

/// Locate the `(minor_start, minor_binder_counts)` of a safe recursor or
/// `<T>.casesOn` eliminator application, if `head` is one and `arity` supplies
/// all its arguments.
fn eliminator_minor_layout(
    env: &Environment,
    head: &Name,
    arity: usize,
    budget: &mut usize,
) -> Option<(usize, Vec<usize>)> {
    match env.find(head)? {
        ConstantInfo::Rec(rec) => {
            if rec.is_unsafe || rec.all.is_empty() || rec.num_motives as usize != rec.all.len() {
                return None;
            }
            let minor_start = (rec.num_params as usize).checked_add(rec.num_motives as usize)?;
            let num_minors = rec.num_minors as usize;
            let needed = minor_start
                .checked_add(num_minors)?
                .checked_add(rec.num_indices as usize)?
                .checked_add(1)?;
            if arity < needed {
                return None;
            }
            let mut cursor = &rec.base.type_;
            let mut binder_counts = Vec::with_capacity(num_minors);
            for idx in 0..minor_start + num_minors {
                *budget = budget.checked_sub(1)?;
                while let ExprNode::MData { expr: inner, .. } = cursor.node() {
                    *budget = budget.checked_sub(1)?;
                    cursor = inner;
                }
                let ExprNode::ForallE {
                    binder_type, body, ..
                } = cursor.node()
                else {
                    return None;
                };
                if idx >= minor_start {
                    binder_counts.push(count_leading_foralls(binder_type, budget)?);
                }
                cursor = body;
            }
            Some((minor_start, binder_counts))
        }
        ConstantInfo::Defn(defn) if defn.safety == DefinitionSafety::Safe => {
            if !matches!(head.leaf_view(), fln_core::name::LeafView::Str("casesOn")) {
                return None;
            }
            let ConstantInfo::Induct(ind) = env.find(&head.parent())? else {
                return None;
            };
            let minor_start = (ind.num_params as usize)
                .checked_add(1)?
                .checked_add(ind.num_indices as usize)?
                .checked_add(1)?;
            let needed = minor_start.checked_add(ind.ctors.len())?;
            if arity < needed {
                return None;
            }
            let mut binder_counts = Vec::with_capacity(ind.ctors.len());
            for ctor_name in &ind.ctors {
                let ConstantInfo::Ctor(ctor) = env.find(ctor_name)? else {
                    return None;
                };
                binder_counts.push(ctor.num_fields as usize);
            }
            Some((minor_start, binder_counts))
        }
        _ => None,
    }
}

/// Annotate recursive eliminator applications with `sunfoldMatch` and leaf
/// alternatives with `sunfoldMatchAlt`, mirroring
/// `Lean/Elab/PreDefinition/Structural/SmartUnfolding.lean:17-64`.
fn annotate_sunfold_expr(
    env: &Environment,
    expr: &Expr,
    targets: &[Name],
    budget: &mut usize,
) -> Option<Expr> {
    *budget = budget.checked_sub(1)?;
    match expr.node() {
        ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let body = annotate_sunfold_expr(env, body, targets, budget)?;
            Some(Expr::lam(
                binder_name.clone(),
                binder_type.clone(),
                body,
                *binder_info,
            ))
        }
        ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let binder_type = annotate_sunfold_expr(env, binder_type, targets, budget)?;
            let body = annotate_sunfold_expr(env, body, targets, budget)?;
            Some(Expr::forall_e(
                binder_name.clone(),
                binder_type,
                body,
                *binder_info,
            ))
        }
        ExprNode::LetE {
            decl_name,
            type_,
            value,
            body,
            non_dep,
        } => {
            let value = annotate_sunfold_expr(env, value, targets, budget)?;
            let body = annotate_sunfold_expr(env, body, targets, budget)?;
            Some(Expr::let_e(
                decl_name.clone(),
                type_.clone(),
                value,
                body,
                *non_dep,
            ))
        }
        ExprNode::MData { data, expr: inner } => {
            let inner = annotate_sunfold_expr(env, inner, targets, budget)?;
            Some(Expr::mdata(data.clone(), inner))
        }
        ExprNode::Proj {
            struct_name,
            idx,
            expr: inner,
        } => {
            let inner = annotate_sunfold_expr(env, inner, targets, budget)?;
            Some(Expr::proj(struct_name.clone(), *idx, inner))
        }
        ExprNode::App { .. } => {
            let mut head = expr;
            let mut rev_args = Vec::new();
            while let ExprNode::App { f, a } = head.node() {
                *budget = budget.checked_sub(1)?;
                rev_args.push(a.clone());
                head = f;
            }
            rev_args.reverse();
            if let ExprNode::Const { name, .. } = head.node()
                && let Some((minor_start, binder_counts)) =
                    eliminator_minor_layout(env, name, rev_args.len(), budget)
                && mentions_any_const(expr, targets, budget)
            {
                let mut new_args = rev_args;
                for (offset, num_binders) in binder_counts.into_iter().enumerate() {
                    let arg_idx = minor_start + offset;
                    let mut binders = Vec::with_capacity(num_binders);
                    let mut cursor = new_args[arg_idx].clone();
                    let mut peeled = 0usize;
                    while peeled < num_binders {
                        *budget = budget.checked_sub(1)?;
                        let ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } = cursor.node()
                        else {
                            break;
                        };
                        binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
                        cursor = body.clone();
                        peeled += 1;
                    }
                    let mut alt_body = annotate_sunfold_expr(env, &cursor, targets, budget)?;
                    if !has_sunfold_match(&alt_body, budget) {
                        alt_body = sunfold_mdata("sunfoldMatchAlt", alt_body);
                    }
                    for (bn, bt, bi) in binders.into_iter().rev() {
                        alt_body = Expr::lam(bn, bt, alt_body, bi);
                    }
                    new_args[arg_idx] = alt_body;
                }
                let rebuilt = new_args.into_iter().fold(head.clone(), Expr::app);
                return Some(sunfold_mdata("sunfoldMatch", rebuilt));
            }
            let new_head = annotate_sunfold_expr(env, head, targets, budget)?;
            let mut rebuilt = new_head;
            for arg in &rev_args {
                let new_arg = annotate_sunfold_expr(env, arg, targets, budget)?;
                rebuilt = Expr::app(rebuilt, new_arg);
            }
            Some(rebuilt)
        }
        _ => Some(expr.clone()),
    }
}

fn sunfold_regular_height(
    env: &Environment,
    expr: &Expr,
    targets: &[Name],
    target_height: u32,
) -> Option<ReducibilityHints> {
    let mut remaining = MAX_SUNFOLD_WORK;
    height::regular(
        env,
        expr,
        |name| targets.contains(name).then_some(target_height),
        || {
            remaining = remaining.checked_sub(1).ok_or(())?;
            Ok::<_, ()>(())
        },
    )
    .ok()
}

/// Construct `<f>._sunfold` (`Lean/Elab/PreDefinition/Structural/SmartUnfolding.lean`)
/// for a standalone safe structurally recursive definition whose type is not a `Prop`.
///
/// The resulting definition carries `DefinitionSafety::Safe`, calls `f` directly
/// (so it must be admitted after `f`), annotates recursive eliminators with
/// `sunfoldMatch`/`sunfoldMatchAlt`, and must pass both checking seats through
/// ordinary admission.
pub(super) fn structural_smart_unfolding(
    env: &Environment,
    definition: &DefinitionVal,
) -> Option<DefinitionVal> {
    if definition.safety != DefinitionSafety::Safe {
        return None;
    }
    let mut binders = Vec::new();
    let mut body = &definition.value;
    while let ExprNode::Lam {
        binder_name,
        binder_type,
        body: inner,
        binder_info,
    } = body.node()
    {
        binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
        body = inner;
    }
    let ExprNode::LetE {
        decl_name, value, ..
    } = body.node()
    else {
        return None;
    };
    let header = structural_obligation_parameters(decl_name)?;
    let ExprNode::Lam { body: checked, .. } = value.node() else {
        return None;
    };
    let ExprNode::LetE {
        value: original, ..
    } = checked.node()
    else {
        return None;
    };
    let lambdas = u32::try_from(binders.len()).ok()?;
    let outer = binders.len().checked_sub(header)?;
    let levels = definition
        .base
        .level_params
        .iter()
        .cloned()
        .map(Level::param)
        .collect();
    let mut reference = Expr::const_(definition.base.name.clone(), levels);
    for position in 0..u32::try_from(outer).ok()? {
        reference = Expr::app(reference, Expr::bvar(lambdas - 1 - position).ok()?);
    }
    let substituted = original.subst_loose(0, &[reference]).ok()?;
    let targets = std::slice::from_ref(&definition.base.name);
    let mut budget = MAX_SUNFOLD_WORK;
    let mut value = annotate_sunfold_expr(env, &substituted, targets, &mut budget)?;
    for (binder_name, binder_type, binder_info) in binders.into_iter().rev() {
        value = Expr::lam(binder_name, binder_type, value, binder_info);
    }
    if value.has_loose_bvars() || value.has_fvar() {
        return None;
    }
    let target_height = match definition.hints {
        ReducibilityHints::Regular(h) => h,
        ReducibilityHints::Opaque | ReducibilityHints::Abbrev => 0,
    };
    let hints = sunfold_regular_height(env, &value, targets, target_height)?;
    let name = Name::str(definition.base.name.clone(), "_sunfold");
    Some(DefinitionVal {
        base: ConstantVal {
            name: name.clone(),
            level_params: definition.base.level_params.clone(),
            type_: definition.base.type_.clone(),
        },
        value,
        hints,
        safety: DefinitionSafety::Safe,
        all: vec![name],
    })
}

/// Construct `<f>._sunfold` from a structurally recursive definition's matcher application
/// (`fun params => f.match_1 ...`), annotating the matcher application with `sunfoldMatch` and
/// each alternative's leaf body with `sunfoldMatchAlt`, matching Lean's `SmartUnfolding.lean`.
pub(super) fn structural_smart_unfolding_from_matcher(
    env: &Environment,
    definition: &DefinitionVal,
    matcher_value: &Expr,
    row: &crate::source::matcher::journal::Row,
) -> Option<DefinitionVal> {
    if definition.safety != DefinitionSafety::Safe {
        return None;
    }
    let mut binders = Vec::new();
    let mut body = matcher_value;
    while let ExprNode::Lam {
        binder_name,
        binder_type,
        body: inner,
        binder_info,
    } = body.node()
    {
        binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
        body = inner;
    }
    let mut head = body;
    let mut args = Vec::new();
    let mut budget = MAX_SUNFOLD_WORK;
    while let ExprNode::App { f, a } = head.node() {
        budget = budget.checked_sub(1)?;
        args.push(a.clone());
        head = f;
    }
    args.reverse();
    let ExprNode::Const {
        name: head_name, ..
    } = head.node()
    else {
        return None;
    };
    if *head_name != row.matcher || args.len() < row.arity() {
        return None;
    }
    let targets = std::slice::from_ref(&definition.base.name);
    if !mentions_any_const(body, targets, &mut budget) {
        return None;
    }
    let prefix = row.prefix();
    for (offset, &field_count) in row.alt_fields.iter().enumerate() {
        let arg_idx = prefix + offset;
        let num_binders = field_count.max(1);
        let mut alt_binders = Vec::with_capacity(num_binders);
        let mut cursor = args[arg_idx].clone();
        let mut peeled = 0usize;
        while peeled < num_binders {
            budget = budget.checked_sub(1)?;
            let ExprNode::Lam {
                binder_name,
                binder_type,
                body: inner,
                binder_info,
            } = cursor.node()
            else {
                break;
            };
            alt_binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
            cursor = inner.clone();
            peeled += 1;
        }
        let mut alt_body = annotate_sunfold_expr(env, &cursor, targets, &mut budget)?;
        if !has_sunfold_match(&alt_body, &mut budget) {
            alt_body = sunfold_mdata("sunfoldMatchAlt", alt_body);
        }
        for (bn, bt, bi) in alt_binders.into_iter().rev() {
            alt_body = Expr::lam(bn, bt, alt_body, bi);
        }
        args[arg_idx] = alt_body;
    }
    let rebuilt = args.into_iter().fold(head.clone(), Expr::app);
    let mut value = sunfold_mdata("sunfoldMatch", rebuilt);
    for (binder_name, binder_type, binder_info) in binders.into_iter().rev() {
        value = Expr::lam(binder_name, binder_type, value, binder_info);
    }
    if value.has_loose_bvars() || value.has_fvar() {
        return None;
    }
    let target_height = match definition.hints {
        ReducibilityHints::Regular(h) => h,
        ReducibilityHints::Opaque | ReducibilityHints::Abbrev => 0,
    };
    let hints = sunfold_regular_height(env, &value, targets, target_height)?;
    let name = Name::str(definition.base.name.clone(), "_sunfold");
    Some(DefinitionVal {
        base: ConstantVal {
            name: name.clone(),
            level_params: definition.base.level_params.clone(),
            type_: definition.base.type_.clone(),
        },
        value,
        hints,
        safety: DefinitionSafety::Safe,
        all: vec![name],
    })
}

/// Construct `<m>._sunfold` for one member of a mutual structurally recursive
/// block (`partial/group/ordinary.rs`), admitted after all mutual wrappers so
/// cross-member calls resolve against the admitted safe definitions.
pub(in crate::source) fn mutual_smart_unfolding(
    env: &Environment,
    original_body: &DefinitionVal,
    component_names: &[Name],
    target_height: u32,
    computed_field: bool,
) -> Option<DefinitionVal> {
    // Computed getters elaborate before the cached representation exists.
    // Their branches use ordinary recursors and have no registered matcher.
    // Lean.Meta.smartUnfoldingReduce? requires a matcher for every sunfoldMatch
    // annotation. Marking the recursor makes even closed constructor calls
    // stick. Keep the original, separately checked body for beta/iota reduction.
    let value = if computed_field {
        original_body.value.clone()
    } else {
        let mut budget = MAX_SUNFOLD_WORK;
        annotate_sunfold_expr(env, &original_body.value, component_names, &mut budget)?
    };
    if value.has_loose_bvars() || value.has_fvar() {
        return None;
    }
    let hints = sunfold_regular_height(env, &value, component_names, target_height)?;
    let name = Name::str(original_body.base.name.clone(), "_sunfold");
    Some(DefinitionVal {
        base: ConstantVal {
            name: name.clone(),
            level_params: original_body.base.level_params.clone(),
            type_: original_body.base.type_.clone(),
        },
        value,
        hints,
        safety: DefinitionSafety::Safe,
        all: vec![name],
    })
}

/// Read the supported structural clause, never silently discard a well-founded
/// measure or a `decreasing_by` proof. Shape checks match `elabTerminationHints`
/// in the pinned `Lean/Elab/PreDefinition/TerminationHint.lean`.
pub(super) fn structural_hint(
    syntax: &Syntax,
) -> Result<Option<StructuralHint<'_>>, NatDefinitionElabError> {
    let parts = expect_node(
        syntax,
        &parser_kind(&["Termination", "suffix"]),
        2,
        "termination suffix",
    )?;
    expect_empty_null(&parts[1], "absent decreasing_by clause")?;
    let clause = match expect_null_args(&parts[0], "termination clause")? {
        [] => return Ok(None),
        [clause] => clause,
        _ => return Err(failure(SourceInferenceError::Scope)),
    };
    let clause = expect_node(
        clause,
        &parser_kind(&["Termination", "terminationBy"]),
        4,
        "structural termination clause",
    )?;
    expect_atom(&clause[0], "termination_by", "termination keyword")?;
    let [structural] = expect_null_args(&clause[1], "structural termination marker")? else {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "termination_by structural parameter",
        });
    };
    expect_atom(structural, "structural", "structural termination marker")?;
    let mut aliases = Vec::new();
    match expect_null_args(&clause[2], "termination parameter aliases")? {
        [] => {}
        [binders, arrow] => {
            expect_atom(arrow, "=>", "termination parameter arrow")?;
            let binders = expect_null_args(binders, "termination parameters")?;
            if binders.is_empty() {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "termination parameter before =>",
                });
            }
            for binder in binders {
                match binder {
                    Syntax::Ident { val, .. } if !val.is_anonymous() => {
                        aliases.push(Some(val.clone()));
                    }
                    _ => {
                        let [hole] = expect_node(
                            binder,
                            &parser_kind(&["Term", "hole"]),
                            1,
                            "termination parameter or underscore",
                        )?
                        else {
                            return Err(failure(SourceInferenceError::Scope));
                        };
                        expect_atom(hole, "_", "termination parameter underscore")?;
                        aliases.push(None);
                    }
                }
            }
        }
        _ => return Err(failure(SourceInferenceError::Scope)),
    }
    Ok(Some(StructuralHint {
        aliases,
        measure: &clause[3],
    }))
}

/// An omitted recursive result type in its two forms (`Context::omitted_result_type`).
#[derive(Clone, Debug)]
pub(super) struct OmittedResult {
    /// The type hole the body is checked against, in the parameters' context.
    pub(super) body: Expr,
    /// The hole's type, `Sort ?u`.
    pub(super) sort: Expr,
    /// `?F x₁ … xₙ`, with `?F` outside the parameters: the recursive reference's result.
    pub(super) reference: Expr,
}

/// A header is private candidate data, never a temporary environment axiom.
/// The ordinary body uses an anonymous local. Equation replay also needs
/// the source spellings of the recursive function in its local context.
#[derive(Clone)]
pub(super) struct Predefinition {
    name: Name,
    reference: Typed,
}

enum InitialBody {
    Complete(Typed),
    Recursive { obligation: Option<Typed> },
}

#[derive(Clone)]
pub(super) struct Recursion {
    pub(super) name: Name,
    pub(super) reference: Typed,
    pub(super) marker: FVarId,
    pub(super) parameters: Vec<LocalDecl>,
    pub(super) decreasing: usize,
    /// Source matrix column chosen for the structural split; arguments keep
    /// their original function-telescope order.
    pub(super) column: usize,
    /// Other explicitly matched inputs may vary, even before the decreasing
    /// parameter. Actual uniform family parameters remain fixed.
    matched_parameters: HashSet<usize>,
    pub(super) generalized_parameters: HashSet<usize>,
    pub(super) pending: bool,
    pub(super) matrix: bool,
    matrix_hypotheses: Vec<(Name, Name)>,
    matrix_hidden: HashSet<Name>,
    /// Family-ordered index binders, each pointing into the source telescope.
    indices: Vec<usize>,
    /// Source-ordered arguments universally quantified in each hypothesis.
    varying: Vec<usize>,
    family: Option<(Name, usize)>,
    contextual_capture: Option<context::Capture>,
    course_name: Option<Name>,
    pub(super) equation_goals: HashMap<MVarId, ConstrainedBranch>,
}

impl Recursion {
    pub(super) fn uses_course_of_values(&self) -> bool {
        self.course_name.is_some()
    }

    pub(super) fn course_name(&self) -> Option<&Name> {
        self.course_name.as_ref()
    }

    /// Only a selected primitive split may postpone work beyond its private
    /// self binder. Ordinary candidates must still expose self to select a
    /// recursive retry; course-of-values candidates have a different closure.
    pub(super) fn selected_primitive(&self) -> bool {
        !self.pending && self.family.is_some() && self.course_name.is_none()
    }
}

/// Fast syntactic check whether `syntax` contains any identifier whose leaf
/// component matches `name`'s leaf (covering plain `f`, qualified `Ns.f`, and
/// dot-notation `x.f`). Used only as a sound hint to skip a redundant
/// non-recursive elaboration pass when an explicit `termination_by` is present.
pub(super) fn syntax_mentions_leaf(syntax: &Syntax, name: &Name) -> bool {
    let target = name.leaf_view();
    if matches!(target, fln_core::name::LeafView::Anonymous) {
        return false;
    }
    let mut stack = vec![syntax];
    while let Some(node) = stack.pop() {
        match node {
            Syntax::Ident { val, .. } if val.leaf_view() == target => return true,
            Syntax::Node { args, .. } => stack.extend(args.iter()),
            _ => {}
        }
    }
    false
}

impl Context {
    /// Restore a reusable checkpoint before another candidate. Keep the
    /// work spent by every earlier attempt. Cloning directly into the active
    /// context avoids a full-size temporary in each recursive driver frame.
    fn retry_recursion_from(&mut self, snapshot: &Self) {
        let spent = self.txn.budget.heartbeats_consumed;
        let cache = self.registry_cache.clone();
        let proof_cache = self.private_proof_cache.clone();
        let local_facts_cache = self.txn.local_facts_cache.clone();
        let nat_sub_model_cache = self.txn.nat_sub_model_cache.clone();
        self.clone_from(snapshot);
        self.txn.budget.heartbeats_consumed = spent;
        self.registry_cache = cache;
        self.txn.registry_cache = self.registry_cache.clone();
        self.private_proof_cache = proof_cache;
        self.txn.local_facts_cache = local_facts_cache;
        self.txn.nat_sub_model_cache = nat_sub_model_cache;
    }

    /// Consume the checkpoint on the last rollback, without another clone.
    fn restore_recursion_snapshot(&mut self, snapshot: &mut Self) {
        let spent = self.txn.budget.heartbeats_consumed;
        let cache = self.registry_cache.clone();
        let proof_cache = self.private_proof_cache.clone();
        let local_facts_cache = self.txn.local_facts_cache.clone();
        let nat_sub_model_cache = self.txn.nat_sub_model_cache.clone();
        std::mem::swap(self, snapshot);
        self.txn.budget.heartbeats_consumed = spent;
        self.registry_cache = cache;
        self.txn.registry_cache = self.registry_cache.clone();
        self.private_proof_cache = proof_cache;
        self.txn.local_facts_cache = local_facts_cache;
        self.txn.nat_sub_model_cache = nat_sub_model_cache;
    }

    /// Roll back a failed body without losing the editor's terminal observation.
    /// The observation owns its provisional terms and local context; it is not
    /// an elaboration success and never grants declaration admission.
    fn restore_recursion_error(&mut self, snapshot: &mut Self, problem: &NatDefinitionElabError) {
        let inspection = if matches!(
            problem,
            NatDefinitionElabError::Inference(SourceInferenceError::ObservationComplete)
        ) {
            self.inspection.take()
        } else {
            None
        };
        self.restore_recursion_snapshot(snapshot);
        if let Some(inspection) = inspection {
            self.inspection = Some(inspection);
        }
    }

    /// Elaborate the measure in the header-plus-alias scope, as the pin's
    /// `TerminationMeasure.elab` does. The result must be the actual free
    /// variable, not merely definitionally equal to one. Restore all speculative
    /// state and generated identities, retaining only the consumed work.
    pub(super) fn structural_hint_parameter(
        &mut self,
        hint: &StructuralHint<'_>,
        parameters: &[LocalDecl],
        header_parameters: usize,
    ) -> Result<usize, NatDefinitionElabError> {
        let extra = parameters
            .get(header_parameters..)
            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
        if hint.aliases.len() > extra.len() {
            return Err(error(RecursionError::TerminationBinderCount {
                bound: hint.aliases.len(),
                available: extra.len(),
            }));
        }
        let mut snapshot = self.clone();
        let result = (|| {
            let mut extra_names = HashMap::new();
            for (index, parameter) in extra.iter().enumerate() {
                self.tick()?;
                extra_names.insert(parameter.id.clone(), hint.aliases.get(index).cloned());
            }
            let mut locals = LocalContext::new();
            for local in snapshot.txn.lctx.decls() {
                self.tick()?;
                let mut local = local.clone();
                if let Some(alias) = extra_names.get(&local.id) {
                    let Some(alias) = alias else {
                        // Lambda-body names do not scope over a termination
                        // clause. Unaliased later parameters are not in its
                        // context at all, even for tactics such as assumption.
                        continue;
                    };
                    local.user_name = alias.clone().unwrap_or_else(Name::anonymous);
                }
                tactics::eliminate::add_local(&mut locals, &local);
            }
            self.txn.lctx = locals;
            self.recursion = None;
            self.defining = None;
            self.attempt_depth = self
                .attempt_depth
                .checked_add(1)
                .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
            let measure = self.term(hint.measure, None)?;
            // An auto-bound `α : Sort ?u` keeps its universe hole until the declaration
            // generalizes it. This whole query is rolled back, so the measure may be checked
            // with each open universe as a rigid parameter (`rigid_open_universes`).
            let measure = self.finish_open_universes(measure)?;
            let open = self.rigid_open_universes(&[&measure.value, &measure.type_])?;
            self.level_params.extend(open);
            let measure = Typed {
                value: self.instantiate(&measure.value)?,
                type_: self.instantiate(&measure.type_)?,
            };
            self.check_structural_measure(&measure)?;
            // The native source driver retains ascriptions as identity lets
            // so later reduction cannot erase an unchecked annotation. The
            // check above has now validated their original, unreduced terms.
            // Peel only that encoding, as the pin's elaborator emits its inner
            // expression directly. A source let or reducible application is
            // still not a structural parameter.
            let mut value = &measure.value;
            loop {
                self.tick()?;
                match value.node() {
                    ExprNode::MData { expr, .. } => value = expr,
                    ExprNode::LetE {
                        decl_name,
                        value: inner,
                        body,
                        ..
                    } if decl_name.is_anonymous()
                        && matches!(body.node(), ExprNode::BVar { idx: 0 }) =>
                    {
                        value = inner
                    }
                    _ => break,
                }
            }
            let ExprNode::FVar { id } = value.node() else {
                return Err(error(RecursionError::StructuralMeasureNotParameter));
            };
            for (position, parameter) in parameters
                .iter()
                .take(header_parameters + hint.aliases.len())
                .enumerate()
            {
                self.tick()?;
                if &parameter.id == id {
                    self.structural_parameter_domain(parameter)?;
                    return Ok(position);
                }
            }
            Err(error(RecursionError::StructuralMeasureNotParameter))
        })();
        if let Err(problem) = &result {
            self.restore_recursion_error(&mut snapshot, problem);
        } else {
            self.restore_recursion_snapshot(&mut snapshot);
        }
        result
    }

    /// Explicit structural recursion has the pin's `getRecArgInfo` domain
    /// restriction: an inductive application with distinct variable indices.
    /// In particular it must not enter native constrained-index recursion just
    /// because an automatically selected recursor could prove that program.
    fn structural_parameter_domain(
        &mut self,
        parameter: &LocalDecl,
    ) -> Result<(), NatDefinitionElabError> {
        let type_ = self.whnf(&parameter.type_)?;
        let mut head = &type_;
        let mut arguments = Vec::new();
        loop {
            self.tick()?;
            match head.node() {
                ExprNode::App { f, a } => {
                    arguments.push(a.clone());
                    head = f;
                }
                ExprNode::MData { expr, .. } => head = expr,
                _ => break,
            }
        }
        let ExprNode::Const { name, .. } = head.node() else {
            return Err(error(RecursionError::StructuralParameterNotInductive));
        };
        let Some(fln_env::constants::ConstantInfo::Induct(family)) = self.txn.env.find(name) else {
            return Err(error(RecursionError::StructuralParameterNotInductive));
        };
        let parameters = family.num_params as usize;
        if arguments.len() != parameters + family.num_indices as usize {
            return Err(error(RecursionError::StructuralParameterNotInductive));
        }
        arguments.reverse();
        self.elimination_index_locals(&arguments[parameters..])?;
        Ok(())
    }

    /// Check the original measure before its annotation encoding is inspected.
    /// The axiom's type contains an ordinary checked let initializer and is
    /// closed over the actual local telescope; nothing is admitted to the
    /// environment. Every kernel step is charged to the same source budget.
    fn check_structural_measure(&mut self, measure: &Typed) -> Result<(), NatDefinitionElabError> {
        let mut type_ = Expr::let_e(
            Name::anonymous(),
            measure.type_.clone(),
            measure.value.clone(),
            Expr::sort(Level::zero()),
            false,
        );
        for local in self.txn.lctx.clone().decls().iter().rev() {
            self.tick()?;
            let domain = self.instantiate(&local.type_)?;
            let body = type_
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            type_ = if let Some(value) = &local.value {
                Expr::let_e(
                    local.user_name.clone(),
                    domain,
                    self.instantiate(value)?,
                    body,
                    false,
                )
            } else {
                Expr::forall_e(local.user_name.clone(), domain, body, local.binder_info)
            };
        }
        let name = loop {
            let name = self.fresh_name()?;
            if !self.txn.env.contains(&name) {
                break name;
            }
        };
        let declaration = Declaration::Axiom(fln_env::constants::AxiomVal {
            base: ConstantVal {
                name,
                level_params: self.level_params.clone(),
                type_,
            },
            is_unsafe: false,
        });
        let remaining = if self.txn.budget.max_heartbeats == 0 {
            u64::MAX
        } else {
            self.txn
                .budget
                .max_heartbeats
                .saturating_sub(self.txn.budget.heartbeats_consumed)
        };
        let budget = self
            .kernel
            .narrowed(self.kernel.steps.min(remaining), self.kernel.depth);
        let outcome = check(&self.txn.env, &declaration, budget);
        if let Outcome::Complete(verdict) = &outcome {
            let consumed = match verdict {
                Verdict::Accepted { consumption } | Verdict::Rejected { consumption, .. } => {
                    consumption.steps_used
                }
            };
            self.txn.budget.heartbeats_consumed = self
                .txn
                .budget
                .heartbeats_consumed
                .checked_add(consumed)
                .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
        }
        match outcome {
            Outcome::Complete(Verdict::Accepted { .. }) => Ok(()),
            outcome => Err(failure(SourceInferenceError::TypeObligation(Box::new(
                outcome,
            )))),
        }
    }

    /// A synthetic argument's selected termination failure must reach the
    /// enclosing candidate driver after tactic alternatives finish. Earlier
    /// diagnostics belong to an outer body; explicit failure restores the
    /// existing diagnostic vector along with its argument/proof checkpoint.
    pub(super) fn require_no_postponed_recursion_since(
        &mut self,
        start: usize,
    ) -> Result<(), NatDefinitionElabError> {
        if start > self.postponed_application_errors.len() {
            return Err(failure(SourceInferenceError::Scope));
        }
        for index in start..self.postponed_application_errors.len() {
            self.tick()?;
            let problem = &self.postponed_application_errors[index];
            if matches!(
                problem,
                NatDefinitionElabError::Inference(SourceInferenceError::Recursion(_))
            ) {
                return Err(problem.clone());
            }
        }
        Ok(())
    }

    /// Implicit higher-order inference can produce `fun x => P x` for the fixed
    /// parameter `P`. Recognize only that exact eta shape, checking every domain
    /// against P's dependent function telescope. Unlike general conversion this
    /// cannot erase a let or an annotation.
    ///
    /// An expected type can also supply `(fun _ => P) x`. The pin compares with `isDefEq` at
    /// reducible transparency (`getFixedParamsInfo`), so a redex at the head is reduced first.
    fn fixed_recursive_argument(
        &mut self,
        argument: &Expr,
        parameter: &LocalDecl,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut head = argument;
        while let ExprNode::App { f, .. } = head.node() {
            self.tick()?;
            head = f;
        }
        let reduced;
        let mut body = argument;
        if !std::ptr::eq(head, argument) && matches!(head.node(), ExprNode::Lam { .. }) {
            reduced = self.head_beta(argument.clone())?;
            body = &reduced;
        }
        let type_ = self.instantiate(&parameter.type_)?;
        let mut domain = &type_;
        let mut arity = 0u32;
        while let ExprNode::Lam {
            binder_type,
            body: inner,
            ..
        } = body.node()
        {
            self.tick()?;
            let ExprNode::ForallE {
                binder_type: expected,
                body: result,
                ..
            } = domain.node()
            else {
                return Ok(false);
            };
            if binder_type != expected {
                return Ok(false);
            }
            arity = arity
                .checked_add(1)
                .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
            body = inner;
            domain = result;
        }
        for index in 0..arity {
            self.tick()?;
            let ExprNode::App { f, a } = body.node() else {
                return Ok(false);
            };
            if !matches!(a.node(), ExprNode::BVar { idx } if *idx == index) {
                return Ok(false);
            }
            body = f;
        }
        Ok(matches!(body.node(), ExprNode::FVar { id } if id == &parameter.id))
    }

    /// An omitted result type, as the pin elaborates one for a recursive definition: the body
    /// is checked against a fresh type hole in the parameters' context (`elabHeaders`), and the
    /// recursive reference's type abstracts the parameters out of it (`mkForallFVars`
    /// `elimMVarDeps`), as `?F x₁ … xₙ` with `?F : (x₁ : A₁) → … → Sort ?u` outside the
    /// parameters. A recursive call `pick α x k` then has the pattern type `?F α x k`, while a
    /// `match` alternative still sees the plain hole. The two are equated after the body; an
    /// unsolved one is the usual unresolved-hole refusal (the pin cannot infer it either).
    pub(super) fn omitted_result_type(
        &mut self,
        parameters: &[LocalDecl],
    ) -> Result<OmittedResult, NatDefinitionElabError> {
        let level = self.level()?;
        let sort = Expr::sort(level.clone());
        let body = self.hole(sort.clone())?;
        let first = self
            .txn
            .lctx
            .decls()
            .iter()
            .position(|local| parameters.iter().any(|p| p.id == local.id))
            .unwrap_or(self.txn.lctx.decls().len());
        let inner = self.txn.lctx.clone();
        let mut outer = inner.clone();
        outer.truncate(first);
        // A written binder's type can still be inferred by the body. Capture
        // its holes before closing the reference telescope: a later solution
        // may depend on an earlier parameter, including an auto-bound carrier.
        // Process domains in order so later captures see earlier abstractions.
        for parameter in parameters {
            self.tick()?;
            let mut local = Typed {
                value: Expr::fvar(parameter.id.clone()),
                type_: parameter.type_.clone(),
            };
            self.capture_bound_metavars(parameters, &outer, &mut local)?;
        }
        let mut type_ = Expr::sort(level);
        for parameter in parameters.iter().rev() {
            self.tick()?;
            type_ = Expr::forall_e(
                parameter.user_name.clone(),
                self.instantiate(&parameter.type_)?,
                type_
                    .abstract_fvar(&parameter.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                parameter.binder_info,
            );
        }
        // `?F` lives outside the parameters, as the pin's abstracted metavariable does: its
        // solution `fun α x n => α` may then mention them only through its own binders.
        self.txn.lctx = outer;
        let hole = self.hole(type_);
        self.txn.lctx = inner;
        let mut reference = hole?;
        // It abstracts exactly the parameters, so a call such as `steps (n - 99)` may solve
        // it by constant approximation, as the pin's `numScopeArgs` permits.
        if let ExprNode::MVar { id } = reference.node() {
            self.txn
                .mvars
                .set_scope_args(id, parameters.len())
                .map_err(|e| {
                    failure(SourceInferenceError::Unification(Box::new(
                        UnificationError::Metavariable(e),
                    )))
                })?;
        }
        for parameter in parameters {
            self.tick()?;
            reference = Expr::app(reference, Expr::fvar(parameter.id.clone()));
        }
        Ok(OmittedResult {
            body,
            sort,
            reference,
        })
    }

    /// The result type a recursive reference or motive uses for `expected`: the abstracted
    /// form when `expected` is an omitted result's body hole.
    pub(super) fn reference_result(&self, expected: &Expr) -> Expr {
        self.omitted_results
            .iter()
            .rev()
            .find(|omitted| &omitted.body == expected)
            .map_or_else(|| expected.clone(), |omitted| omitted.reference.clone())
    }

    /// Equate an omitted result's two forms once its body is elaborated, and retire it.
    pub(super) fn settle_omitted_result(
        &mut self,
        omitted: &OmittedResult,
    ) -> Result<(), NatDefinitionElabError> {
        self.omitted_results
            .retain(|candidate| candidate.body != omitted.body);
        self.constrain(&omitted.body, &omitted.reference)
    }

    pub(super) fn predefinition_reference(&self, name: &Name) -> Option<Typed> {
        self.predefinition
            .as_ref()
            .filter(|reference| &reference.name == name)
            // An elimination clears it where its type reads the eliminated variable.
            .filter(|reference| {
                matches!(reference.reference.value.node(), ExprNode::FVar { id }
                    if self.txn.lctx.contains(id))
            })
            .map(|reference| reference.reference.clone())
    }

    /// Elaborate the original body with the same typed self binding that the
    /// pin supplies before choosing tactic alternatives. Only a reference in
    /// the surviving term selects recursion: a failed or ill-typed alternative
    /// can discard it without turning the definition into a recursive one.
    pub(super) fn declared_binder_name(&self, local: &LocalDecl) -> Name {
        self.declared_binder_names
            .get(&local.id)
            .cloned()
            .unwrap_or_else(|| local.user_name.clone())
    }

    fn bind_predefinition(
        &mut self,
        name: &Name,
        parameters: &[LocalDecl],
        expected: &Expr,
    ) -> Result<FVarId, NatDefinitionElabError> {
        let mut type_ = self.instantiate(&self.reference_result(expected))?;
        for parameter in parameters.iter().rev() {
            self.tick()?;
            type_ = Expr::forall_e(
                self.declared_binder_name(parameter),
                self.instantiate(&parameter.type_)?,
                type_
                    .abstract_fvar(&parameter.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                parameter.binder_info,
            );
        }
        self.bind_typed_predefinition(name, Name::anonymous(), type_)
    }

    /// Field notation resolves the qualified name through this binding even
    /// before the definition is admitted. Keep self out of implicit search.
    pub(in crate::source) fn bind_typed_predefinition(
        &mut self,
        name: &Name,
        local_name: Name,
        type_: Expr,
    ) -> Result<FVarId, NatDefinitionElabError> {
        let marker = FVarId(self.fresh_name()?);
        self.txn.lctx.add_param(
            marker.clone(),
            local_name,
            type_.clone(),
            BinderInfo::Default,
        );
        self.predefinition = Some(Predefinition {
            name: name.clone(),
            reference: Typed {
                value: Expr::fvar(marker.clone()),
                type_,
            },
        });
        self.private_self_ids.insert(marker.clone());
        Ok(marker)
    }

    fn ordinary_definition_body(
        &mut self,
        name: &Name,
        parameters: &[LocalDecl],
        syntax: &Syntax,
        expected: Option<Expr>,
    ) -> Result<InitialBody, NatDefinitionElabError> {
        let locals = self.txn.lctx.clone();
        let previous = self.predefinition.clone();
        let prior_aux_len = self.auxiliary_declarations.len();
        let prior_matcher_len = self
            .matcher_state
            .as_ref()
            .map_or(0, |state| state.matchers.len());
        let prior_deferred_len = self.deferred_local_functions.len();
        let prior_lifting_len = self.local_function_lifting.roots().count();
        let prior_env_len = self.txn.env.len();
        let prior_level_params_len = self.level_params.len();
        let explicit_closed_header = expected
            .as_ref()
            .map(|expr| self.instantiate(expr))
            .transpose()?
            .is_some_and(|expr| !expr.has_expr_mvar() && !expr.has_level_mvar())
            && {
                let mut closed = true;
                for parameter in parameters {
                    let ty = self.instantiate(&parameter.type_)?;
                    if ty.has_expr_mvar() || ty.has_level_mvar() {
                        closed = false;
                        break;
                    }
                }
                closed
            };
        let mut omitted_result = None;
        let result = (|| {
            // Even written lambda domains see a typed auxiliary self. Its
            // result hole precedes that local, so inference cannot capture it.
            let omitted = if expected.is_none() {
                let omitted = self.omitted_result_type(parameters)?;
                self.omitted_results.push(omitted.clone());
                omitted_result = Some(omitted.body.clone());
                // Share the actual header's type with self before the body.
                // Written lambdas can then constrain its function shape before
                // an eagerly executed tactic calls the definition.
                self.constrain(&omitted.body, &omitted.reference)?;
                Some(omitted)
            } else {
                None
            };
            let expected = expected
                .or_else(|| omitted.as_ref().map(|omitted| omitted.body.clone()))
                .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
            let marker = self.bind_predefinition(name, parameters, &expected)?;
            // Keep the original root on the ordinary worklist: macro dispatch,
            // hygienic validation, pattern preparation and application typing
            // must all precede opening any written lambda.
            let body = self.term(syntax, Some(expected))?;
            if let Some(omitted) = omitted {
                self.settle_omitted_result(&omitted)?;
            }
            // Resolve all ordinary body constraints before inspecting use.
            // A deferred field can conservatively capture the outer self even
            // when its eventual value does not use it. Inspect the completed
            // local closures only in a temporary view: beta substitution drops
            // those unused captures while retaining actual recursive calls.
            // Source elaboration has already finished with let-rec opacity,
            // and the original closures remain opaque after this read.
            let body = self.finish_open_universes(body)?;
            let recursive = self.with_closed_local_function_header(|context| {
                Ok(context.elimination_reads(&body.value)?.contains(&marker)
                    || context.elimination_reads(&body.type_)?.contains(&marker))
            })?;
            if recursive {
                let obligation = if explicit_closed_header
                    && !self.traces.enabled()
                    && self.postponed_tactics.is_empty()
                    && self.auxiliary_declarations.len() == prior_aux_len
                    && self
                        .matcher_state
                        .as_ref()
                        .map_or(0, |state| state.matchers.len())
                        == prior_matcher_len
                    && self.deferred_local_functions.len() == prior_deferred_len
                    && self.local_function_lifting.roots().count() == prior_lifting_len
                    && self.txn.env.len() == prior_env_len
                    && self.level_params.len() == prior_level_params_len
                    && let Some(domain) = self
                        .predefinition
                        .as_ref()
                        .map(|pre| pre.reference.type_.clone())
                {
                    let domain = self.instantiate(&domain)?;
                    let value = self.instantiate(&body.value)?;
                    let type_ = self.instantiate(&body.type_)?;
                    if !domain.has_expr_mvar()
                        && !domain.has_level_mvar()
                        && !value.has_expr_mvar()
                        && !value.has_level_mvar()
                        && !type_.has_expr_mvar()
                        && !type_.has_level_mvar()
                    {
                        let value = value
                            .abstract_fvar(&marker, 0)
                            .map_err(|_| failure(SourceInferenceError::Scope))?;
                        let type_ = type_
                            .abstract_fvar(&marker, 0)
                            .map_err(|_| failure(SourceInferenceError::Scope))?;
                        Some(self.original_body_obligation(domain, value, type_)?)
                    } else {
                        None
                    }
                } else {
                    None
                };
                Ok(InitialBody::Recursive { obligation })
            } else {
                Ok(InitialBody::Complete(body))
            }
        })();
        self.predefinition = previous;
        self.txn.lctx = locals;
        // An unannotated lambda can leave its domain hole in a branch's context, so settling
        // the omitted result refuses that capture. The pin reports the definition's still-unknown
        // type first (`ensureNoUnassignedMVarsAtPreDef`: "Failed to infer type of definition"), as
        // the well-founded attempt does; a resolved type keeps the original error.
        if let (Err(problem), Some(result_type)) = (&result, &omitted_result)
            && matches!(problem,
                NatDefinitionElabError::Inference(SourceInferenceError::Unification(error))
                    if matches!(error.as_ref(), UnificationError::Deferred(
                        UnificationDeferred::EscapingLocal(_))))
        {
            let result_type = self.instantiate(result_type)?;
            self.require_resolved_terms(std::slice::from_ref(&result_type))?;
        }
        result
    }

    /// Retry only a surviving typed self-reference. Candidate selection is
    /// source-ordered and transactional. Failed candidates retain spent work,
    /// but no assignments, generated identities, local facts or matrix state.
    /// Changed earlier arguments expand a candidate's generalization mask;
    /// strict growth bounds these retries by the size of its header telescope.
    pub(super) fn definition_body(
        &mut self,
        name: &Name,
        parameters: &[LocalDecl],
        syntax: &Syntax,
        expected: Option<Expr>,
        hint: Option<&TerminationHint<'_>>,
        header_parameters: usize,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.defining = Some(name.clone());
        if self.mutual_structural_member.is_some() {
            return self.mutual_structural_body(
                name,
                parameters,
                syntax,
                expected,
                hint,
                header_parameters,
            );
        }
        if self.mutual_member.is_some() {
            // A member of a mutual well-founded group, after the group's pass
            // found its component and built the shared fixpoint plan.
            return self.mutual_well_founded_body(
                name,
                parameters,
                syntax,
                expected,
                hint,
                header_parameters,
            );
        }
        if self
            .partial
            .as_ref()
            .is_some_and(|state| state.ordinary && state.group.is_some())
        {
            // The ordinary group's body pass: record this member's hint before
            // its recursive references are known to form a component.
            self.record_mutual_member_hint(
                parameters,
                syntax,
                expected.clone(),
                hint,
                header_parameters,
            )?;
        }
        let mut snapshot = self.clone();
        if self
            .partial
            .as_ref()
            .is_some_and(|state| state.group.is_none())
        {
            // Partial self references must be in scope before tactics select
            // alternatives. An initial unknown-self trial can otherwise choose
            // a different successful branch and silently change the program.
            // Mutual groups already register all peer headers before bodies.
            let result = self.partial_definition_body(name, parameters, syntax, expected);
            if let Err(problem) = &result {
                self.restore_recursion_error(&mut snapshot, problem);
            }
            return result;
        }
        // When an explicit `termination_by <measure>` hint is supplied on a
        // typed singleton declaration whose body syntactically mentions its own
        // leaf name, go straight to `well_founded_body` instead of elaborating
        // the entire body once in `ordinary_definition_body` only to discard it.
        // (Which local functions it declares is known only from the latter. That
        // matters where one could have the name of an induction principle.)
        // If the leaf name turns out to be shadowed (zero recursive calls),
        // fall back cleanly to `ordinary_definition_body`.
        let skip_ordinary = self.partial.is_none()
            && expected.is_some()
            && matches!(
                hint,
                Some(TerminationHint::WellFounded {
                    hint,
                    allowed: true,
                }) if hint.has_explicit_measure()
            )
            && syntax_mentions_leaf(syntax, name)
            && !scope::INDUCTION_PRINCIPLES
                .iter()
                .any(|leaf| syntax_mentions_leaf(syntax, &Name::from_components([*leaf])));
        let initial_obligation = if skip_ordinary {
            None
        } else {
            // Mutual groups already installed their private peer references. A
            // singleton ordinary declaration needs the same header/body boundary.
            let initial = if self.partial.is_none() {
                self.ordinary_definition_body(name, parameters, syntax, expected.clone())
            } else {
                self.term(syntax, expected.clone())
                    .map(InitialBody::Complete)
            };
            let obligation = match initial {
                Ok(InitialBody::Complete(body)) => return Ok(body),
                Ok(InitialBody::Recursive { obligation }) => self
                    .ensure_own_induction_names_available()
                    .map(|()| obligation),
                Err(problem) => Err(problem),
            };
            let obligation = match obligation {
                Ok(obligation) => obligation,
                Err(problem) => {
                    self.restore_recursion_error(&mut snapshot, &problem);
                    return Err(problem);
                }
            };
            self.retry_recursion_from(&snapshot);
            obligation
        };
        // The body refers to the definition itself: whichever lowering follows,
        // this is a recursive definition.
        self.recursive_definition = true;
        let mut parameters_vec = parameters.to_vec();
        let result = (|| {
            let (body, expected_inner, lambdas) =
                self.open_recursive_lambdas(syntax, expected.clone(), &mut parameters_vec, None)?;
            let precomputed_obligation = lambdas
                .is_empty()
                .then_some(initial_obligation.as_ref())
                .flatten();
            let expected_inner = match expected_inner {
                Some(expected) => Some(expected),
                None => {
                    let omitted = self.omitted_result_type(&parameters_vec)?;
                    let body = omitted.body.clone();
                    self.omitted_results.push(omitted);
                    Some(body)
                }
            };
            let omitted = expected_inner.as_ref().and_then(|expected| {
                self.omitted_results
                    .iter()
                    .rev()
                    .find(|omitted| &omitted.body == expected)
                    .cloned()
            });
            let body = match hint {
                Some(TerminationHint::WellFounded {
                    hint,
                    allowed: true,
                }) => {
                    if skip_ordinary {
                        match self.well_founded_body_or_nonrecursive(
                            name,
                            &parameters_vec,
                            body,
                            expected_inner,
                            hint,
                            header_parameters,
                        )? {
                            Some(value) => {
                                self.ensure_own_induction_names_available()?;
                                value
                            }
                            None => {
                                self.retry_recursion_from(&snapshot);
                                return match self
                                    .ordinary_definition_body(name, parameters, syntax, expected)?
                                {
                                    InitialBody::Complete(body) => Ok(body),
                                    InitialBody::Recursive { .. } => {
                                        Err(error(RecursionError::WellFoundedArgumentRequired))
                                    }
                                };
                            }
                        }
                    } else {
                        self.well_founded_body(
                            name,
                            &parameters_vec,
                            body,
                            expected_inner,
                            hint,
                            header_parameters,
                        )?
                    }
                }
                Some(TerminationHint::WellFounded { allowed: false, .. }) => {
                    return Err(NatDefinitionElabError::UnexpectedSyntax {
                        expected: "well-founded recursion in a safe def declaration",
                    });
                }
                Some(TerminationHint::Automatic) => {
                    // The pin tries structural recursion first when neither
                    // hint was supplied. A rollback retains all consumed work;
                    // unrelated body errors and resource stops do not select
                    // the well-founded fallback.
                    let mut structural = self.clone();
                    match self.structural_definition_body(
                        name,
                        &parameters_vec,
                        body,
                        expected_inner.clone(),
                        None,
                        precomputed_obligation,
                    ) {
                        Ok(value) => value,
                        Err(
                            problem @ NatDefinitionElabError::Inference(
                                SourceInferenceError::Recursion(
                                    RecursionError::NotDecreasing
                                    | RecursionError::ChangedParameter
                                    | RecursionError::ChangedIndex
                                    | RecursionError::RootMatchRequired
                                    | RecursionError::ExplicitParameterRequired
                                    | RecursionError::PartialApplication,
                                ),
                            ),
                        ) => {
                            self.restore_recursion_snapshot(&mut structural);
                            // An environment without the imported fixpoint
                            // cannot attempt this lowering. Keep the original
                            // structural diagnostic in bounded source seeds.
                            if !self.txn.env.contains(&Name::from_components([
                                "WellFounded",
                                "Nat",
                                "fix",
                            ])) {
                                return Err(problem);
                            }
                            self.well_founded_body(
                                name,
                                &parameters_vec,
                                body,
                                expected_inner,
                                &well_founded::Hint::automatic(),
                                header_parameters,
                            )?
                        }
                        Err(problem) => return Err(problem),
                    }
                }
                _ => {
                    let selected = match hint {
                        Some(TerminationHint::Structural(hint)) => {
                            Some(self.structural_hint_parameter(
                                hint,
                                &parameters_vec,
                                header_parameters,
                            )?)
                        }
                        _ => None,
                    };
                    self.structural_definition_body(
                        name,
                        &parameters_vec,
                        body,
                        expected_inner,
                        selected,
                        precomputed_obligation,
                    )?
                }
            };
            let mut body = body;
            if let Some(omitted) = omitted {
                self.settle_omitted_result(&omitted)?;
                // The declared type is the hole itself, not a motive applied to the major:
                // the latter keeps `(fun _ => Nat) n` once `?F` is solved.
                body.type_ = omitted.body;
            }
            self.close_recursive_lambdas(&lambdas, body)
        })();
        if let Err(problem) = &result {
            self.restore_recursion_error(&mut snapshot, problem);
        }
        result
    }

    /// The body after the source's leading lambdas have introduced their real
    /// parameters. The original-body obligation and structural call checks are
    /// identical for header parameters and these written lambda binders.
    fn structural_definition_body(
        &mut self,
        name: &Name,
        parameters: &[LocalDecl],
        syntax: &Syntax,
        expected: Option<Expr>,
        hinted_parameter: Option<usize>,
        precomputed_obligation: Option<&Typed>,
    ) -> Result<Typed, NatDefinitionElabError> {
        let mut snapshot = self.clone();
        let matched_root = match self.contextual_recursive_match(parameters, syntax) {
            Ok(pair) => Some(pair),
            Err(NatDefinitionElabError::Inference(SourceInferenceError::Recursion(
                RecursionError::RootMatchRequired,
            ))) => None,
            Err(problem) => return Err(problem),
        };
        let mut first_error = None;
        let mut tried_any = false;
        let mut tried_course = HashSet::new();
        if let Some((selected, context)) = matched_root {
            let columns = self.recursion_columns(parameters, selected)?;
            let matched: Vec<_> = columns.iter().map(|(_, position)| *position).collect();
            for (column, decreasing) in columns {
                if hinted_parameter.is_some_and(|position| position != decreasing) {
                    continue;
                }
                tried_any = true;
                let mut generalized = HashSet::new();
                // Try course-of-values (`brecOn` + `<fn>._f`) first when available, matching
                // Lean's structural recursion lowering (`Structural/Main.lean`); fall back to
                // primitive `.rec` when `brecOn` is absent (prelude bootstrap, IndPred) or
                // when a contextual/fixed-index pattern requires primitive recursion.
                let mut course = true;
                loop {
                    if course {
                        tried_course.insert(decreasing);
                    }
                    self.retry_recursion_from(&snapshot);
                    let result = self
                        .prepare_recursion(
                            name,
                            parameters,
                            selected,
                            expected.as_ref(),
                            column,
                            &matched,
                        )
                        .and_then(|()| {
                            self.recursion
                                .as_mut()
                                .expect("prepared structural candidate")
                                .generalized_parameters = generalized.clone();
                            if course {
                                self.course_of_values_body(
                                    syntax,
                                    expected.clone(),
                                    precomputed_obligation,
                                )
                            } else if context.is_empty() {
                                let (obligation, mut value) =
                                    if let Some(obligation) = precomputed_obligation {
                                        let value = self.term(syntax, expected.clone())?;
                                        (obligation.clone(), value)
                                    } else if expected
                                        .as_ref()
                                        .map(|expr| self.instantiate(expr))
                                        .transpose()?
                                        .is_some_and(|expr| {
                                            !expr.has_expr_mvar() && !expr.has_level_mvar()
                                        })
                                    {
                                        let saved_recursion = self.recursion.clone();
                                        let saved_lctx = self.txn.lctx.clone();
                                        let value = self.term(syntax, expected.clone())?;
                                        let after_recursion = self.recursion.clone();
                                        let after_lctx = self.txn.lctx.clone();
                                        self.recursion = saved_recursion;
                                        self.txn.lctx = saved_lctx;
                                        let obligation = self.original_recursive_body_obligation(
                                            syntax,
                                            expected.clone(),
                                        )?;
                                        self.recursion = after_recursion;
                                        self.txn.lctx = after_lctx;
                                        (obligation, value)
                                    } else {
                                        let obligation = self.original_recursive_body_obligation(
                                            syntax,
                                            expected.clone(),
                                        )?;
                                        let value = self.term(syntax, expected.clone())?;
                                        (obligation, value)
                                    };
                                value.value = Expr::let_e(
                                    structural_obligation_name(parameters.len()),
                                    obligation.type_,
                                    obligation.value,
                                    value.value,
                                    false,
                                );
                                Ok(value)
                            } else {
                                let build = self.prepare_contextual_recursion(
                                    syntax,
                                    &context,
                                    expected.clone(),
                                )?;
                                let body =
                                    self.distribute_recursive_context(selected, column, &build)?;
                                let mut value = self.term(&body, expected.clone())?;
                                value.value = value
                                    .value
                                    .abstract_fvar(&build.helper.id, 0)
                                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                                value.value = Expr::let_e(
                                    Name::anonymous(),
                                    build.helper.type_,
                                    build.helper.value.expect("typed context helper"),
                                    value.value,
                                    false,
                                );
                                value.value = Expr::let_e(
                                    structural_obligation_name(parameters.len()),
                                    build.obligation.type_,
                                    build.obligation.value,
                                    value.value,
                                    false,
                                );
                                Ok(value)
                            }
                        })
                        .or_else(|problem| {
                            // A failed synthetic argument can leave holes whose later
                            // assignment reports a scope error. The selected body's
                            // earlier termination diagnostic still belongs to this
                            // candidate. Explicit tactic rollback restores that list;
                            // internal faults and resource stops keep their own outcome.
                            if tactics::backtrack::recoverable(&problem) {
                                self.require_no_postponed_recursion_since(
                                    snapshot.postponed_application_errors.len(),
                                )?;
                            }
                            Err(problem)
                        })
                        .and_then(|value| {
                            self.require_no_postponed_recursion_since(
                                snapshot.postponed_application_errors.len(),
                            )?;
                            Ok(value)
                        });
                    match result {
                        Ok(value) => return Ok(value),
                        Err(NatDefinitionElabError::Inference(
                            SourceInferenceError::Recursion(RecursionError::GeneralizeParameter {
                                owner,
                                positions,
                            }),
                        )) if owner == parameters[decreasing].id
                            && !positions.is_empty()
                            && positions.iter().all(|&position| {
                                if course {
                                    position != decreasing && position < parameters.len()
                                } else {
                                    position < decreasing
                                }
                            })
                            && positions
                                .iter()
                                .any(|position| !generalized.contains(position)) =>
                        {
                            generalized.extend(positions);
                        }
                        Err(
                            problem @ NatDefinitionElabError::Inference(
                                SourceInferenceError::Recursion(
                                    RecursionError::NotDecreasing
                                    | RecursionError::ChangedParameter
                                    | RecursionError::ChangedIndex
                                    | RecursionError::RootMatchRequired
                                    | RecursionError::ExplicitParameterRequired
                                    | RecursionError::PartialApplication,
                                ),
                            ),
                        ) => {
                            if course {
                                course = false;
                                generalized.clear();
                            } else {
                                first_error.get_or_insert(problem);
                                break;
                            }
                        }
                        Err(problem) => {
                            self.restore_recursion_error(&mut snapshot, &problem);
                            return Err(problem);
                        }
                    }
                }
            }
        }
        // A structural match may sit under a binder such as `dite`, `let`, or
        // an outer match on a non-decreasing parameter. Course-of-values
        // (`brecOn`) does not require a root-level match on the decreasing
        // parameter: `below` is generalized wherever `match` runs. Only scan
        // un-matched parameters when no root-match candidate ran or the user
        // explicitly hinted a structural parameter, so ordinary well-founded
        // definitions with a root match do not pay extra course attempts.
        if !tried_any || hinted_parameter.is_some() {
            self.retry_recursion_from(&snapshot);
            let candidates = self.course_candidate_parameters(parameters)?;
            for decreasing in candidates {
                if tried_course.contains(&decreasing)
                    || hinted_parameter.is_some_and(|position| position != decreasing)
                {
                    continue;
                }
                let mut generalized = HashSet::new();
                loop {
                    self.retry_recursion_from(&snapshot);
                    let result = expected
                        .as_ref()
                        .ok_or_else(|| error(RecursionError::ResultTypeRequired))
                        .and_then(|expected_expr| {
                            self.prepare_recursion_parameter(
                                name,
                                parameters,
                                expected_expr,
                                decreasing,
                            )
                        })
                        .and_then(|()| {
                            self.recursion
                                .as_mut()
                                .expect("prepared course candidate")
                                .generalized_parameters = generalized.clone();
                            self.course_of_values_body(
                                syntax,
                                expected.clone(),
                                precomputed_obligation,
                            )
                        })
                        .or_else(|problem| {
                            if tactics::backtrack::recoverable(&problem) {
                                self.require_no_postponed_recursion_since(
                                    snapshot.postponed_application_errors.len(),
                                )?;
                            }
                            Err(problem)
                        })
                        .and_then(|value| {
                            self.require_no_postponed_recursion_since(
                                snapshot.postponed_application_errors.len(),
                            )?;
                            Ok(value)
                        });
                    match result {
                        Ok(value) => return Ok(value),
                        Err(NatDefinitionElabError::Inference(
                            SourceInferenceError::Recursion(RecursionError::GeneralizeParameter {
                                owner,
                                positions,
                            }),
                        )) if owner == parameters[decreasing].id
                            && !positions.is_empty()
                            && positions.iter().all(|&position| {
                                position != decreasing && position < parameters.len()
                            })
                            && positions
                                .iter()
                                .any(|position| !generalized.contains(position)) =>
                        {
                            generalized.extend(positions);
                        }
                        Err(
                            problem @ NatDefinitionElabError::Inference(
                                SourceInferenceError::Recursion(
                                    RecursionError::NotDecreasing
                                    | RecursionError::ChangedParameter
                                    | RecursionError::ChangedIndex
                                    | RecursionError::RootMatchRequired
                                    | RecursionError::ExplicitParameterRequired
                                    | RecursionError::PartialApplication,
                                ),
                            ),
                        ) => {
                            first_error.get_or_insert(problem);
                            break;
                        }
                        Err(problem) => {
                            self.restore_recursion_error(&mut snapshot, &problem);
                            return Err(problem);
                        }
                    }
                }
            }
        }
        self.restore_recursion_snapshot(&mut snapshot);
        Err(first_error.unwrap_or_else(|| error(RecursionError::RootMatchRequired)))
    }

    /// A structural candidate must be an actual telescope parameter, not
    /// a computed expression. Implicit parameters retain their binder kinds
    /// in the recursive reference and are equally eligible. Each input
    /// identity is enumerated once; motive discovery can retry it with more
    /// generalized parameters. The pattern
    /// matrix still checks every source discriminant and every row.
    pub(super) fn recursion_columns(
        &mut self,
        parameters: &[LocalDecl],
        mut syntax: &Syntax,
    ) -> Result<Vec<(usize, usize)>, NatDefinitionElabError> {
        while let Some(inner) = parenthesized_inner(syntax)? {
            self.tick()?;
            syntax = inner;
        }
        if syntax.kind() != Some(&parser_kind(&["Term", "match"])) {
            return Err(error(RecursionError::RootMatchRequired));
        }
        let parts = expect_node(
            syntax,
            &parser_kind(&["Term", "match"]),
            6,
            "recursive root match",
        )?;
        let discriminants = expect_null_args(&parts[3], "recursive discriminants")?;
        if discriminants.is_empty() || discriminants.len() % 2 == 0 {
            return Err(error(RecursionError::RootMatchRequired));
        }
        let mut columns = Vec::new();
        let mut seen = HashSet::new();
        for (position, discriminant) in discriminants.iter().enumerate() {
            self.tick()?;
            if position % 2 != 0 {
                expect_atom(discriminant, ",", "recursive discriminant separator")?;
                continue;
            }
            let parts = expect_node(
                discriminant,
                &parser_kind(&["Term", "matchDiscr"]),
                2,
                "recursive discriminant",
            )?;
            let value = self.structural_discriminant(&parts[1])?;
            if let Syntax::Ident { val, .. } = value
                && let Some((position_in_header, parameter)) = parameters
                    .iter()
                    .enumerate()
                    .rev()
                    .find(|(_, p)| &p.user_name == val)
                && seen.insert(parameter.id.clone())
            {
                columns.push((position / 2, position_in_header));
            }
        }
        // Prioritize columns that actually split on a constructor/literal pattern
        // over bare-variable or all-wildcard columns (preserving source left-to-right
        // order within each tier). Avoids burning heartbeats attempting structural
        // recursion on wildcard columns like `| _, _, 0 => ... | _, _, _+1 => ...`.
        if columns.len() > 1
            && let Ok(alts) = expect_node(
                &parts[5],
                &parser_kind(&["Term", "matchAlts"]),
                1,
                "recursive match alternatives",
            )
            && let Ok(alts) = expect_null_args(&alts[0], "recursive match alternatives")
        {
            let mut tiers = vec![2u8; columns.len()];
            let hole_kind = parser_kind(&["Term", "hole"]);
            let alt_kind = parser_kind(&["Term", "matchAlt"]);
            for alt in alts {
                self.tick()?;
                let Ok(alt_parts) = expect_node(alt, &alt_kind, 4, "recursive match alt") else {
                    continue;
                };
                let Ok(groups) = expect_null_args(&alt_parts[1], "recursive pattern groups") else {
                    continue;
                };
                for group in groups.iter().step_by(2) {
                    let Ok(row) = expect_null_args(group, "recursive pattern row") else {
                        continue;
                    };
                    for (slot, (column, _)) in columns.iter().enumerate() {
                        let Some(pattern) = row.get(column * 2) else {
                            continue;
                        };
                        let tier = match pattern {
                            Syntax::Node { kind, .. } if kind == &hole_kind => 2u8,
                            Syntax::Ident { val, .. } => {
                                let rooted = scope::strip_root_prefix(val);
                                let lookup = rooted.as_ref().unwrap_or(val);
                                if matches!(self.txn.env.find(lookup), Some(ConstantInfo::Ctor(_)))
                                    || val == &Name::from_components(["true"])
                                    || val == &Name::from_components(["false"])
                                {
                                    0u8
                                } else {
                                    1u8
                                }
                            }
                            _ => 0u8,
                        };
                        if tier < tiers[slot] {
                            tiers[slot] = tier;
                        }
                    }
                }
            }
            let mut ranked: Vec<_> = columns.into_iter().zip(tiers).collect();
            ranked.sort_by_key(|&(_, tier)| tier);
            columns = ranked.into_iter().map(|(col, _)| col).collect();
        }
        Ok(columns)
    }

    pub(super) fn course_candidate_parameters(
        &mut self,
        parameters: &[LocalDecl],
    ) -> Result<Vec<usize>, NatDefinitionElabError> {
        let mut candidates = Vec::new();
        for (index, parameter) in parameters.iter().enumerate() {
            self.tick()?;
            let family_type = self.whnf(&parameter.type_)?;
            let (head, _) = self.course_spine(&family_type)?;
            let ExprNode::Const { name, .. } = head.node() else {
                continue;
            };
            let Some(ConstantInfo::Induct(family)) = self.txn.env.find(name) else {
                continue;
            };
            if family.all.len() != 1 {
                continue;
            }
            let brec = Name::str(name.clone(), "brecOn");
            if !self.is_auxiliary_recursor(&brec)? {
                continue;
            }
            if matches!(
                self.txn.env.find(&brec),
                Some(ConstantInfo::Defn(definition))
                    if definition.safety == fln_env::constants::DefinitionSafety::Safe
            ) {
                candidates.push(index);
            }
        }
        Ok(candidates)
    }

    pub(super) fn prepare_recursion(
        &mut self,
        name: &Name,
        parameters: &[LocalDecl],
        mut syntax: &Syntax,
        expected: Option<&Expr>,
        column: usize,
        matched: &[usize],
    ) -> Result<(), NatDefinitionElabError> {
        let expected = expected.ok_or_else(|| error(RecursionError::ResultTypeRequired))?;
        while let Some(inner) = parenthesized_inner(syntax)? {
            self.tick()?;
            syntax = inner;
        }
        if !matches!(syntax, Syntax::Node { kind, .. } if kind == &parser_kind(&["Term", "match"]))
        {
            return Err(error(RecursionError::RootMatchRequired));
        }
        let parts = expect_node(
            syntax,
            &parser_kind(&["Term", "match"]),
            6,
            "recursive root match",
        )?;
        let discriminants = expect_null_args(&parts[3], "recursive discriminants")?;
        let first = discriminants
            .get(column * 2)
            .ok_or_else(|| error(RecursionError::RootMatchRequired))?;
        let first = expect_node(
            first,
            &parser_kind(&["Term", "matchDiscr"]),
            2,
            "recursive discriminant",
        )?;
        let discriminant = self.structural_discriminant(&first[1])?;
        let Syntax::Ident { val, .. } = discriminant else {
            return Err(error(RecursionError::RootMatchRequired));
        };
        let decreasing = parameters
            .iter()
            .rposition(|local| &local.user_name == val)
            .ok_or_else(|| error(RecursionError::RootMatchRequired))?;
        self.prepare_recursion_parameter(name, parameters, expected, decreasing)?;
        let recursion = self
            .recursion
            .as_mut()
            .expect("prepared structural parameter");
        recursion.column = column;
        recursion.matched_parameters = matched.iter().copied().collect();
        Ok(())
    }

    /// Prepare a real telescope parameter without inventing a source match.
    /// Primitive candidates add their matrix column; course candidates use the
    /// same typed self and parameter identities with no pending root split.
    pub(super) fn prepare_recursion_parameter(
        &mut self,
        name: &Name,
        parameters: &[LocalDecl],
        expected: &Expr,
        decreasing: usize,
    ) -> Result<(), NatDefinitionElabError> {
        if decreasing >= parameters.len() {
            return Err(failure(SourceInferenceError::Scope));
        }
        let reference = self.reference_result(expected);
        let mut full_type = self.instantiate(&reference)?;
        for local in parameters.iter().rev() {
            self.tick()?;
            full_type = full_type
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            full_type = Expr::forall_e(
                self.declared_binder_name(local),
                self.instantiate(&local.type_)?,
                full_type,
                local.binder_info,
            );
        }
        let marker = FVarId(self.fresh_name()?);
        self.txn.lctx.add_param(
            marker.clone(),
            Name::anonymous(),
            full_type.clone(),
            BinderInfo::Default,
        );
        self.recursion = Some(Recursion {
            name: name.clone(),
            reference: Typed {
                value: Expr::fvar(marker.clone()),
                type_: full_type,
            },
            marker,
            parameters: parameters.to_vec(),
            decreasing,
            column: 0,
            matched_parameters: HashSet::new(),
            generalized_parameters: HashSet::new(),
            pending: true,
            matrix: false,
            matrix_hypotheses: Vec::new(),
            matrix_hidden: HashSet::new(),
            indices: Vec::new(),
            varying: (decreasing + 1..parameters.len()).collect(),
            family: None,
            contextual_capture: None,
            course_name: None,
            equation_goals: HashMap::new(),
        });
        Ok(())
    }

    /// Separate fixed family parameters from indices that change at each child.
    /// Earlier arguments depending on an index must vary too; capturing them
    /// would give a recursive hypothesis a value at the *outer* index. Index
    /// domains may depend on preceding indices, but never on a generalized
    /// ordinary argument or a later index.
    pub(super) fn recursive_indices(
        &mut self,
        family: &Name,
        parameters: &[Expr],
        indices: &[LocalDecl],
        allow_trailing_fixed: bool,
    ) -> Result<(), NatDefinitionElabError> {
        let recursion = self
            .recursion
            .clone()
            .expect("recursive match specification");
        let mut positions = Vec::new();
        let mut removed: HashSet<_> = indices.iter().map(|local| local.id.clone()).collect();
        for local in indices {
            self.tick()?;
            let position = recursion
                .parameters
                .iter()
                .position(|param| param.id == local.id)
                .filter(|position| *position < recursion.decreasing)
                .ok_or_else(|| {
                    failure(SourceInferenceError::Match(
                        matching::MatchError::UnrefinedIndices,
                    ))
                })?;
            positions.push(position);
        }
        removed.insert(recursion.parameters[recursion.decreasing].id.clone());
        let mut uniform = HashSet::new();
        for parameter in parameters {
            uniform.extend(self.elimination_reads(parameter)?);
        }
        // Telescope domains may depend on earlier parameters. Keep that entire
        // dependency closure fixed, not just the syntactically visible argument.
        for local in recursion.parameters.iter().rev() {
            self.tick()?;
            if uniform.contains(&local.id) {
                uniform.extend(self.elimination_reads(&local.type_)?);
            }
        }
        let mut varying = Vec::new();
        for (position, local) in recursion.parameters.iter().enumerate() {
            self.tick()?;
            if position != recursion.decreasing
                && !positions.contains(&position)
                && ((!allow_trailing_fixed && position > recursion.decreasing)
                    || recursion.generalized_parameters.contains(&position)
                    || (recursion.matched_parameters.contains(&position)
                        && !uniform.contains(&local.id))
                    || !self.elimination_reads(&local.type_)?.is_disjoint(&removed))
            {
                varying.push(position);
                removed.insert(local.id.clone());
            }
        }
        for parameter in parameters {
            if !self.elimination_reads(parameter)?.is_disjoint(&removed) {
                return Err(error(RecursionError::ChangedParameter));
            }
        }
        let mut preceding = HashSet::new();
        for index in indices {
            if self
                .elimination_reads(&index.type_)?
                .iter()
                .any(|id| removed.contains(id) && !preceding.contains(id))
            {
                return Err(failure(SourceInferenceError::Match(
                    matching::MatchError::UnrefinedIndices,
                )));
            }
            preceding.insert(index.id.clone());
        }
        let recursion = self
            .recursion
            .as_mut()
            .expect("recursive match specification");
        recursion.indices = positions;
        recursion.varying = varying;
        recursion.family = Some((family.clone(), parameters.len()));
        Ok(())
    }

    pub(super) fn is_recursive_match(&self, major: &Expr) -> bool {
        self.recursion.as_ref().is_some_and(|recursion| {
            recursion.pending
                && *major == Expr::fvar(recursion.parameters[recursion.decreasing].id.clone())
        })
    }

    pub(super) fn recursive_match(&mut self, major: &Expr) -> bool {
        if self.is_recursive_match(major) {
            self.recursion
                .as_mut()
                .expect("selected recursive match")
                .pending = false;
            true
        } else {
            false
        }
    }

    /// Abstract trailing arguments into the motive, so the induction hypothesis
    /// is a function of their *new* values, rather than a result at captured
    /// values from the original call. Domains may depend on the major and on
    /// preceding trailing arguments.
    pub(super) fn recursive_target(
        &mut self,
        target: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let recursion = self
            .recursion
            .clone()
            .expect("recursive target specification");
        self.recursive_target_for(target, &recursion)
    }

    fn recursive_target_for(
        &mut self,
        target: &Expr,
        recursion: &Recursion,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut target = self.instantiate(target)?;
        for position in recursion.varying.iter().rev() {
            let local = &recursion.parameters[*position];
            self.tick()?;
            target = target
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            target = Expr::forall_e(
                local.user_name.clone(),
                self.instantiate(&local.type_)?,
                target,
                local.binder_info,
            );
        }
        Ok(target)
    }

    pub(super) fn recursive_arguments(&self) -> Vec<Expr> {
        let recursion = self
            .recursion
            .as_ref()
            .expect("recursive result specification");
        recursion
            .varying
            .iter()
            .map(|position| Expr::fvar(recursion.parameters[*position].id.clone()))
            .collect()
    }

    pub(super) fn recursive_parameters(
        &mut self,
        locals: &mut Vec<LocalDecl>,
        specializations: &mut Vec<(FVarId, Expr)>,
        mut target: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let recursion = self
            .recursion
            .clone()
            .expect("recursive branch specification");
        for position in &recursion.varying {
            let parameter = &recursion.parameters[*position];
            self.tick()?;
            target = self.whnf(&target)?;
            let ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } = target.node()
            else {
                return Err(failure(SourceInferenceError::ExpectedFunction));
            };
            // A pattern binder shadows an equally named header parameter. The
            // generalized parameter still exists but is not name-resolvable.
            let name = if locals
                .iter()
                .any(|local| local.user_name == parameter.user_name)
            {
                Name::anonymous()
            } else {
                parameter.user_name.clone()
            };
            let id = FVarId(self.fresh_name()?);
            self.txn
                .lctx
                .add_param(id.clone(), name, binder_type.clone(), *binder_info);
            locals.push(
                self.txn
                    .lctx
                    .find(&id)
                    .expect("generalized argument")
                    .clone(),
            );
            let value = Expr::fvar(id);
            specializations.push((parameter.id.clone(), value.clone()));
            target = self.substitute(body, &value)?;
        }
        Ok(target)
    }

    /// Keep the original indices and major rigid while typing the written
    /// branch. Its completed value is specialized only after retaining a closed
    /// source typing obligation. Varying arguments still receive the motive's
    /// generalized binders, as they do in the reference elaborator.
    pub(super) fn recursive_branch_context(&mut self) -> Result<(), NatDefinitionElabError> {
        let recursion = self
            .recursion
            .clone()
            .expect("recursive match has a specification");
        let mut removed: HashSet<_> = recursion
            .varying
            .iter()
            .map(|position| recursion.parameters[*position].id.clone())
            .collect();
        if recursion.indices.is_empty() {
            // An unindexed major keeps the established constructor alias:
            // its fixed family type cannot acquire a different result index.
            removed.insert(recursion.parameters[recursion.decreasing].id.clone());
        }
        let previous = self.txn.lctx.clone();
        self.txn.lctx = LocalContext::new();
        for local in previous.decls() {
            self.tick()?;
            if !removed.contains(&local.id) {
                if let Some(value) = &local.value {
                    self.txn.lctx.add_let(
                        local.id.clone(),
                        local.user_name.clone(),
                        local.type_.clone(),
                        value.clone(),
                    );
                } else {
                    self.txn.lctx.add_param(
                        local.id.clone(),
                        local.user_name.clone(),
                        local.type_.clone(),
                        local.binder_info,
                    );
                }
            }
        }
        // Preserve a local recursive self binder's lexical position and name.
        // Replacing it by an anonymous marker would resolve a recursive call
        // to an outer binding with the same name. Its type is already closed
        // over the function parameters, so it does not capture the old major.
        if !self.txn.lctx.contains(&recursion.marker) {
            self.txn.lctx.add_param(
                recursion.marker.clone(),
                Name::anonymous(),
                recursion.reference.type_.clone(),
                BinderInfo::Default,
            );
        }
        Ok(())
    }

    /// The recursor executes a branch at its current indices and constructor.
    /// Record that lowering without changing the source context: prematurely
    /// rebinding `v : P a` to a field `vx : P x` would make rejected source terms
    /// typecheck. Actual pattern binders already have distinct core identities.
    pub(super) fn recursive_branch_specializations(
        &mut self,
        locals: &mut Vec<LocalDecl>,
        constructor: &Expr,
        constructor_type: &Expr,
    ) -> Result<Vec<(FVarId, Expr)>, NatDefinitionElabError> {
        let recursion = self
            .recursion
            .clone()
            .expect("recursive match specification");
        if recursion.indices.is_empty() {
            let name = recursion.parameters[recursion.decreasing].user_name.clone();
            if !locals.iter().any(|local| local.user_name == name) {
                let id = FVarId(self.fresh_name()?);
                self.txn.lctx.add_let(
                    id.clone(),
                    name,
                    constructor_type.clone(),
                    constructor.clone(),
                );
                locals.push(self.txn.lctx.find(&id).expect("major alias").clone());
            }
            return Ok(Vec::new());
        }
        let (family, parameters) = recursion
            .family
            .as_ref()
            .expect("recursive family classified");
        let values = self.elimination_result_indices(
            constructor_type,
            family,
            *parameters,
            recursion.indices.len(),
        )?;
        let mut replacements = Vec::new();
        for (position, value) in recursion.indices.iter().zip(values) {
            self.tick()?;
            let old = &recursion.parameters[*position];
            replacements.push((old.id.clone(), value));
        }
        replacements.push((
            recursion.parameters[recursion.decreasing].id.clone(),
            constructor.clone(),
        ));
        Ok(replacements)
    }

    /// Recognize a constructor child or a fully applied function-valued child.
    /// The field and its type come from an admitted constructor's recursive
    /// slots, never from merely finding a function with a similar result type.
    /// Only transparent variable aliases are followed. Every supplied argument
    /// is returned to the caller and retained in the real hypothesis application,
    /// including proof arguments, annotations and recursive calls inside them.
    fn recursive_child_arguments<'a>(
        &mut self,
        argument: &'a Expr,
        field: &Expr,
        field_type: &Expr,
    ) -> Result<Option<(Vec<&'a Expr>, Expr)>, NatDefinitionElabError> {
        let mut head = argument;
        let mut arguments = Vec::new();
        loop {
            self.tick()?;
            if self.recursive_alias_value(head)? == *field {
                break;
            }
            let ExprNode::App { f, a } = head.node() else {
                return Ok(None);
            };
            arguments.push(a);
            head = f;
        }
        arguments.reverse();
        let mut type_ = self.instantiate(field_type)?;
        for argument in &arguments {
            self.tick()?;
            let current = self.whnf(&type_)?;
            let ExprNode::ForallE { body, .. } = current.node() else {
                return Ok(None);
            };
            type_ = self.substitute(body, argument)?;
        }
        let type_ = self.whnf(&type_)?;
        if matches!(type_.node(), ExprNode::ForallE { .. }) {
            return Ok(None);
        }
        Ok(Some((arguments, type_)))
    }

    /// Transform every node, including unused values and annotations. Only the
    /// original fixed local arguments and a direct child are discarded; every
    /// other argument remains in the checked term. No beta reduction is used to
    /// hide an invalid self-call. Memoization preserves DAG sharing and depth.
    pub(super) fn lower_recursive_calls(
        &mut self,
        value: &Expr,
        hypotheses: &[(FVarId, FVarId)],
    ) -> Result<Expr, NatDefinitionElabError> {
        self.defer_selected_recursive_lowering(value, |context| {
            context.lower_recursive_calls_checked(value, hypotheses)
        })
    }

    /// Eligibility belongs to the completed predefinition, after source
    /// alternatives have selected their typed term. A later explicit `fail`
    /// may still discard that term and its diagnostic through normal rollback.
    /// Motive discovery and terminal outcomes remain immediate driver signals.
    fn defer_selected_recursive_lowering(
        &mut self,
        value: &Expr,
        lower: impl FnOnce(&mut Self) -> Result<Expr, NatDefinitionElabError>,
    ) -> Result<Expr, NatDefinitionElabError> {
        if self.attempt_depth == 0 {
            return lower(self);
        }
        let checkpoint = self.clone();
        match lower(self) {
            Err(
                problem @ NatDefinitionElabError::Inference(SourceInferenceError::Recursion(
                    RecursionError::NotDecreasing
                    | RecursionError::ChangedParameter
                    | RecursionError::ChangedIndex
                    | RecursionError::PartialApplication,
                )),
            ) => {
                let spent = self.txn.budget.heartbeats_consumed;
                *self = checkpoint;
                self.txn.budget.heartbeats_consumed = spent;
                self.postponed_application_errors.push(problem);
                Ok(value.clone())
            }
            result => result,
        }
    }

    fn lower_recursive_calls_checked(
        &mut self,
        value: &Expr,
        hypotheses: &[(FVarId, FVarId)],
    ) -> Result<Expr, NatDefinitionElabError> {
        enum Task<'a> {
            Visit(&'a Expr),
            Node(&'a Expr),
            Call(&'a Expr, Expr, Vec<&'a Expr>),
        }
        let recursion = self
            .recursion
            .clone()
            .expect("recursive branch specification");
        let mut done: HashMap<usize, Expr> = HashMap::new();
        let mut tasks = vec![Task::Visit(value)];
        while let Some(task) = tasks.pop() {
            self.tick()?;
            match task {
                Task::Visit(expr) => {
                    let key = expr.allocation_identity();
                    if done.contains_key(&key) {
                        continue;
                    }
                    if !expr.has_fvar() {
                        done.insert(key, expr.clone());
                        continue;
                    }
                    let mut head = expr;
                    let mut arguments = Vec::new();
                    while let ExprNode::App { f, a } = head.node() {
                        self.tick()?;
                        arguments.push(a);
                        head = f;
                    }
                    if matches!(head.node(), ExprNode::FVar { id } if id == &recursion.marker) {
                        arguments.reverse();
                        if arguments.len() <= recursion.decreasing {
                            return Err(error(RecursionError::PartialApplication));
                        }
                        let mut generalize = Vec::new();
                        for (position, (argument, parameter)) in arguments
                            .iter()
                            .zip(&recursion.parameters)
                            .take(recursion.decreasing)
                            .enumerate()
                        {
                            if !recursion.indices.contains(&position)
                                && !recursion.varying.contains(&position)
                                && !self.fixed_recursive_argument(argument, parameter)?
                            {
                                generalize.push(position);
                            }
                        }
                        if !generalize.is_empty() {
                            return Err(error(RecursionError::GeneralizeParameter {
                                owner: recursion.parameters[recursion.decreasing].id.clone(),
                                positions: generalize,
                            }));
                        }
                        let mut selected = None;
                        for (field, ih) in hypotheses {
                            self.tick()?;
                            let Some(local) = self.txn.lctx.find(field).cloned() else {
                                continue;
                            };
                            if let Some((child_arguments, child_type)) = self
                                .recursive_child_arguments(
                                    arguments[recursion.decreasing],
                                    &Expr::fvar(field.clone()),
                                    &local.type_,
                                )?
                            {
                                selected =
                                    Some((Expr::fvar(ih.clone()), child_arguments, child_type));
                                break;
                            }
                        }
                        let (hypothesis, mut extra, child_type) =
                            selected.ok_or_else(|| error(RecursionError::NotDecreasing))?;
                        if !recursion.indices.is_empty() {
                            let (family, parameters) = recursion
                                .family
                                .as_ref()
                                .expect("recursive family classified");
                            let indices = self.elimination_result_indices(
                                &child_type,
                                family,
                                *parameters,
                                recursion.indices.len(),
                            )?;
                            for (position, index) in recursion.indices.iter().zip(indices) {
                                // These arguments disappear into the recursor's
                                // own indices. Require the actual child index,
                                // not conversion which could erase a bad term.
                                if *arguments[*position] != index {
                                    return Err(error(RecursionError::ChangedIndex));
                                }
                            }
                        }
                        extra.extend(
                            recursion
                                .varying
                                .iter()
                                .filter_map(|position| arguments.get(*position).copied()),
                        );
                        extra.extend(arguments.iter().skip(recursion.parameters.len()).copied());
                        tasks.push(Task::Call(expr, hypothesis, extra.clone()));
                        tasks.extend(extra.into_iter().rev().map(Task::Visit));
                    } else {
                        tasks.push(Task::Node(expr));
                        tasks.extend(children(expr).into_iter().flatten().map(Task::Visit));
                    }
                }
                Task::Call(expr, mut result, extra) => {
                    for argument in extra {
                        self.tick()?;
                        result = Expr::app(result, done[&argument.allocation_identity()].clone());
                    }
                    done.insert(expr.allocation_identity(), result);
                }
                Task::Node(expr) => {
                    let child = |e: &Expr| done[&e.allocation_identity()].clone();
                    let result = match expr.node() {
                        ExprNode::App { f, a } => Expr::app(child(f), child(a)),
                        ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => Expr::lam(
                            binder_name.clone(),
                            child(binder_type),
                            child(body),
                            *binder_info,
                        ),
                        ExprNode::ForallE {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => Expr::forall_e(
                            binder_name.clone(),
                            child(binder_type),
                            child(body),
                            *binder_info,
                        ),
                        ExprNode::LetE {
                            decl_name,
                            type_,
                            value,
                            body,
                            non_dep,
                        } => Expr::let_e(
                            decl_name.clone(),
                            child(type_),
                            child(value),
                            child(body),
                            *non_dep,
                        ),
                        ExprNode::MData { data, expr } => Expr::mdata(data.clone(), child(expr)),
                        ExprNode::Proj {
                            struct_name,
                            idx,
                            expr,
                        } => Expr::proj(struct_name.clone(), *idx, child(expr)),
                        _ => expr.clone(),
                    };
                    done.insert(expr.allocation_identity(), result);
                }
            }
        }
        Ok(done
            .remove(&value.allocation_identity())
            .expect("recursive lowering finishes its root"))
    }
}
pub(super) fn children(expr: &Expr) -> [Option<&Expr>; 3] {
    match expr.node() {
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
        _ => [None, None, None],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixed_parameter_eta_checks_dependent_domains_and_variable_order() {
        let mut context = Context::new(&Environment::new(), Budget::DEFAULT);
        let f = FVarId(Name::from_components(["polymorphic_identity"]));
        let type_ = Expr::forall_e(
            Name::anonymous(),
            Expr::sort(Level::one()),
            Expr::forall_e(
                Name::anonymous(),
                Expr::bvar(0).unwrap(),
                Expr::bvar(1).unwrap(),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let parameter = LocalDecl {
            id: f.clone(),
            user_name: f.0.clone(),
            type_,
            value: None,
            binder_info: BinderInfo::Default,
            index: 0,
        };
        let expanded = |domain: Expr, first: u32, second: u32| {
            Expr::lam(
                Name::anonymous(),
                Expr::sort(Level::one()),
                Expr::lam(
                    Name::anonymous(),
                    domain,
                    Expr::app(
                        Expr::app(Expr::fvar(f.clone()), Expr::bvar(first).unwrap()),
                        Expr::bvar(second).unwrap(),
                    ),
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            )
        };
        assert!(
            context
                .fixed_recursive_argument(&expanded(Expr::bvar(0).unwrap(), 1, 0), &parameter)
                .unwrap()
        );
        assert!(
            !context
                .fixed_recursive_argument(&expanded(Expr::sort(Level::zero()), 1, 0), &parameter)
                .unwrap()
        );
        assert!(
            !context
                .fixed_recursive_argument(&expanded(Expr::bvar(0).unwrap(), 0, 1), &parameter)
                .unwrap()
        );
        assert!(
            !context
                .fixed_recursive_argument(&expanded(Expr::bvar(0).unwrap(), 1, 1), &parameter)
                .unwrap()
        );
    }

    #[test]
    fn fixed_parameter_is_recognized_under_a_head_redex_only() {
        let mut context = Context::new(&Environment::new(), Budget::DEFAULT);
        let id = |name: &str| FVarId(Name::from_components([name]));
        let parameter = LocalDecl {
            id: id("fixed"),
            user_name: id("fixed").0,
            type_: Expr::sort(Level::one()),
            value: None,
            binder_info: BinderInfo::Default,
            index: 0,
        };
        // `(fun _ => body) x`, also with `x` a variable bound outside the redex.
        let mut fixed = |body: Expr, argument: Expr| {
            let function = Expr::lam(
                Name::anonymous(),
                Expr::sort(Level::one()),
                body,
                BinderInfo::Default,
            );
            context
                .fixed_recursive_argument(&Expr::app(function, argument), &parameter)
                .unwrap()
        };
        let other = Expr::fvar(id("other"));
        assert!(fixed(Expr::fvar(id("fixed")), other.clone()));
        assert!(fixed(Expr::fvar(id("fixed")), Expr::bvar(3).unwrap()));
        assert!(fixed(Expr::bvar(0).unwrap(), Expr::fvar(id("fixed"))));
        assert!(!fixed(Expr::bvar(0).unwrap(), other.clone()));
        assert!(!fixed(other.clone(), Expr::fvar(id("fixed"))));
        assert!(!fixed(
            Expr::app(Expr::fvar(id("fixed")), Expr::bvar(0).unwrap()),
            other
        ));
    }

    #[test]
    fn fixed_parameter_eta_refusal_does_not_reduce_discardable_annotations() {
        let mut context = Context::new(&Environment::new(), Budget::DEFAULT);
        let f = FVarId(Name::from_components(["fixed"]));
        let parameter = LocalDecl {
            id: f.clone(),
            user_name: f.0.clone(),
            type_: Expr::forall_e(
                Name::anonymous(),
                Expr::sort(Level::one()),
                Expr::sort(Level::one()),
                BinderInfo::Default,
            ),
            value: None,
            binder_info: BinderInfo::Default,
            index: 0,
        };
        let body = Expr::let_e(
            Name::anonymous(),
            Expr::sort(Level::zero()),
            Expr::sort(Level::one()),
            Expr::app(Expr::fvar(f), Expr::bvar(1).unwrap()),
            false,
        );
        let value = Expr::lam(
            Name::anonymous(),
            Expr::sort(Level::one()),
            body,
            BinderInfo::Default,
        );
        assert!(
            !context
                .fixed_recursive_argument(&value, &parameter)
                .unwrap()
        );
        context.txn.budget.max_heartbeats = context.txn.budget.heartbeats_consumed;
        assert!(matches!(
            context.fixed_recursive_argument(&value, &parameter),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::ResourceLimit
            ))
        ));
    }
}
