//! Matchers: the auxiliary definition `f.match_<n>` a definition by pattern matching applies at
//! the pin, and its `MatcherInfo` (vendored `Lean/Meta/Match/Match.lean`: `mkMatcher`
//! 1159-1215, `mkMatcherAuxDefinition` 1094-1132; `Lean/Meta/Match/MatcherInfo.lean:52`).
//!
//! The pin elaborates `match` to `matcher params motive discrs alts`, where the matcher is a
//! closed definition over the motive and one function per alternative: `Unit → motive pats`
//! for an alternative without pattern variables, `(fields) → motive pats` otherwise. Its body
//! case-splits the discriminants with `T.casesOn` for constructor patterns and with
//! `dite (x = v) (Eq.ndrec_symm …) fun h => …` for a literal (`processConstructor` and
//! `processValue` and `process` in Match.lean:549, 668, 960), and calls the first alternative
//! left at each leaf.
//!
//! This engine compiles a `match` to recursor applications. For a definition whose root
//! `match` the equation capture recorded, the matcher is built from the recorded alternatives
//! as the pin builds it and declared before the definition: non-recursive definitions apply it
//! in their value, and structurally recursive definitions apply it in `<f>._sunfold` while
//! keeping their checked `brecOn` value. Both the matcher and the owner are ordinary
//! declarations that both checkers admit: nothing here is trusted. A match outside what this
//! models keeps its recursor compilation; nothing claims a matcher it does not have.
//!
//! Modelled: discriminants that are parameters whose types depend on no discriminant;
//! patterns that are variables and constructors of an inductive type without indices
//! (applied to patterns), with a `Nat` literal beside a constructor in its column read as
//! `Nat.zero`/`Nat.succ` (the pin's `expandNatValuePattern`). A case tree that needs a literal
//! test is not built: the pin's `dite (x = v) …` is not definitionally equal to the `Nat.beq`
//! test this engine compiles a `match` written in a statement to, so the two may not meet
//! until every `match` shares one matcher. A matcher whose closed value equals an earlier
//! one's is shared, as the pin's `matcherExt` cache shares it within a module.
use super::*;
use crate::source::equation_theorems::capture::{erase_names, mentions};
use fln_core::expr::NatLit;
use fln_core::level::{LMVarId, LevelView};
use fln_env::constants::{ConstantInfo, DefinitionVal};
use std::collections::HashSet;

pub(in crate::source) mod inline;
pub mod journal;

/// One recorded alternative over the definition's opened parameters: its pattern variables,
/// one pattern per discriminant, and its right-hand side.
pub(in crate::source) struct Arm {
    pub fields: Vec<LocalDecl>,
    pub patterns: Vec<Expr>,
    /// A wildcard also elaborates to a variable with a printable name. Only
    /// an identifier written in the source can trigger `expandSimpleMatch`.
    pub single_ident: bool,
    pub rhs: Expr,
    /// Optional per-discriminant equality-hypothesis field IDs (`match h : x with`).
    pub h_fields: Vec<Option<FVarId>>,
}

/// One discriminant of a recorded root `match`, over the definition's opened parameters.
pub(in crate::source) struct Discriminant {
    pub value: Expr,
    pub type_: Expr,
    /// When the discriminant is directly `parameters[pos]` (distinct from earlier
    /// discriminants), its parameter position for abstracting the motive and
    /// specializing dependent alternative types.
    pub parameter: Option<usize>,
    /// Binder info used in the matcher's motive and discriminant telescope (`Default` for
    /// explicit discriminants; preserved for generalized dependent parameters).
    pub binder_info: BinderInfo,
    /// True when this discriminant is an index parameter prepended for a later indexed
    /// inductive discriminant (its column carries inaccessible index patterns refined
    /// when the indexed inductive is case-split via `casesOn`).
    pub is_index: bool,
    /// Optional equality binder name for `match h : x with` discriminants.
    pub h_name: Option<Name>,
}

/// A recorded root `match` of a definition, over its opened parameters.
pub(in crate::source) struct Site<'a> {
    pub definition: &'a DefinitionVal,
    pub parameters: &'a [FVarId],
    /// Each discriminant expression, type, and optional distinct parameter position.
    pub discriminants: &'a [Discriminant],
    /// The motive's binder names.
    pub motive_names: &'a [Name],
    /// The match's type, over the parameters.
    pub result: &'a Expr,
    pub arms: &'a [Arm],
}

/// A definition's matcher.
#[derive(Debug, Clone, PartialEq)]
pub struct Matcher {
    /// Auxiliary `_sparseCasesOn_*` combinators this matcher applies, admitted before it.
    pub sparse_cases: Vec<DefinitionVal>,
    /// Its declaration; absent when an earlier matcher of the same shape is shared.
    pub declaration: Option<DefinitionVal>,
    pub info: journal::Row,
}

/// The sparse `casesOn`s that the matchers of `rows` apply, as far as `owner` may use them again.
fn sparse_cases_in(rows: &[journal::Row], owner: &Name) -> Vec<Name> {
    let mut found: Vec<Name> = Vec::new();
    for row in rows.iter().filter(|row| row.is_shared_with(owner)) {
        let mut stack = vec![&row.key];
        while let Some(node) = stack.pop() {
            match node.node() {
                ExprNode::Const { name, .. }
                    if matches!(
                        name.leaf_view(),
                        LeafView::Str(s) if s.starts_with("_sparseCasesOn_")
                    ) && !found.contains(name) =>
                {
                    found.push(name.clone());
                }
                ExprNode::App { f, a } => stack.extend([f, a]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => stack.extend([binder_type, body]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => stack.extend([type_, value, body]),
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => stack.push(expr),
                _ => {}
            }
        }
    }
    found
}

/// Whether a definition that declares some of `matchers` itself could share one of them, or a
/// sparse `casesOn` of theirs, in `env`. If it was elaborated before `env` had its latest
/// declarations, it is likely to come out otherwise there.
pub fn could_be_shared(env: &Environment, matchers: &[Matcher]) -> bool {
    let mut own = matchers
        .iter()
        .filter_map(|matcher| Some((matcher, matcher.declaration.as_ref()?)))
        .peekable();
    if own.peek().is_none() {
        return false;
    }
    let Ok(rows) = journal::read_local(env) else {
        return true;
    };
    own.any(|(matcher, declaration)| {
        let Some(owner) = declaration.base.name.parent_ref() else {
            return true;
        };
        let key = |value: &DefinitionVal| erase_names(&value.value, &value.base.level_params);
        rows.iter().any(|row| {
            row.key == matcher.info.key
                && row.compile == matcher.info.compile
                && row.is_shared_with(owner)
        }) || !matcher.sparse_cases.is_empty()
            && sparse_cases_in(&rows, owner).iter().any(|name| {
                env.find_defn(name).is_some_and(|known| {
                    let known = key(known);
                    matcher.sparse_cases.iter().any(|own| key(own) == known)
                })
            })
    })
}

/// The matcher and the definition's value applying it.
pub(in crate::source) struct Built {
    pub matcher: Matcher,
    pub value: Expr,
}

#[derive(Clone, Debug)]
enum Pattern {
    /// A pattern variable, or `None` for a position a variable pattern expanded into.
    Variable(Option<FVarId>),
    /// An inaccessible index pattern refined by splitting the indexed inductive that owns it.
    Inaccessible(Expr),
    Constructor {
        name: Name,
        fields: Vec<Pattern>,
    },
    Value {
        number: NatLit,
        expr: Expr,
    },
}

#[derive(Clone)]
struct Row {
    arm: usize,
    patterns: Vec<Pattern>,
    assigned: Vec<(FVarId, Expr)>,
}

#[derive(Default)]
struct SparseCasesState {
    declarations: Vec<DefinitionVal>,
    local_cache: Vec<((Name, Vec<Name>), Name)>,
}

struct Plan<'a> {
    owner_name: &'a Name,
    arms: &'a [Arm],
    alternatives: Vec<FVarId>,
    /// Matcher discriminant FVars and the `lctx` boundary where `compile_match`
    /// branch fields/dependents begin, so impossible empty branches only use
    /// matcher-scoped evidence for contradiction proofs.
    initial_discriminants: Vec<FVarId>,
    branch_lctx_start: usize,
    /// The universe the motive eliminates into, a parameter of the matcher being built.
    motive_level: Level,
    sparse: std::cell::RefCell<SparseCasesState>,
}

fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn constant(text: &str, levels: Vec<Level>) -> Expr {
    Expr::const_(name(text), levels)
}

fn app<const N: usize>(head: Expr, args: [Expr; N]) -> Expr {
    args.into_iter().fold(head, Expr::app)
}

fn nat_type() -> Expr {
    constant("Nat", Vec::new())
}

/// The number a `Nat` literal pattern is, in any of the forms elaboration leaves.
fn literal(expr: &Expr) -> Option<NatLit> {
    match expr.node() {
        ExprNode::Lit {
            literal: Literal::Nat(value),
        } => Some(value.clone()),
        ExprNode::MData { expr, .. } => literal(expr),
        _ => {
            let (head, args) = spine(expr);
            match (head.node(), args.as_slice()) {
                (ExprNode::Const { name: head, .. }, [type_, value, _])
                    if *head == name("OfNat.ofNat") && *type_ == nat_type() =>
                {
                    literal(value)
                }
                _ => None,
            }
        }
    }
}

/// A `Nat` literal recognized strictly from a raw `Literal::Nat` or
/// `@OfNat.ofNat Nat (Literal::Nat n) (instOfNatNat _)`.
fn strict_nat_literal(expr: &Expr) -> Option<NatLit> {
    let mut unwrapped = expr;
    while let ExprNode::MData { expr: inner, .. } = unwrapped.node() {
        unwrapped = inner;
    }
    if let ExprNode::Lit {
        literal: Literal::Nat(value),
    } = unwrapped.node()
    {
        return Some(value.clone());
    }
    let (head, args) = spine(unwrapped);
    if let (
        ExprNode::Const {
            name: head_name, ..
        },
        [type_, value, inst],
    ) = (head.node(), args.as_slice())
        && *head_name == name("OfNat.ofNat")
        && *type_ == nat_type()
    {
        let mut unwrapped_inst = inst;
        while let ExprNode::MData { expr: inner, .. } = unwrapped_inst.node() {
            unwrapped_inst = inner;
        }
        if let ExprNode::App { f: inst_head, a } = unwrapped_inst.node()
            && matches!(
                inst_head.node(),
                ExprNode::Const { name: inst_name, .. } if *inst_name == name("instOfNatNat")
            )
            && literal(a).is_some()
        {
            return literal(value);
        }
    }
    None
}

/// A compact numeral is a closed index. Variable collection and comparison
/// need only its value, even when the corresponding successor chain would
/// exceed the address space. Require the same constructors as a full walk.
pub(in crate::source) fn closed_nat_index(env: &Environment, expr: &Expr) -> Option<NatLit> {
    let value = strict_nat_literal(expr)?;
    if !matches!(env.find(&name("Nat")), Some(ConstantInfo::Induct(_)))
        || !matches!(env.find(&name("Nat.zero")), Some(ConstantInfo::Ctor(_)))
        || (value != NatLit::from_u64(0)
            && !matches!(env.find(&name("Nat.succ")), Some(ConstantInfo::Ctor(_))))
    {
        return None;
    }
    Some(value)
}

/// A constructor application of a non-indexed inductive type (including `Nat`
/// numerals normalized to `Nat.zero` / `Nat.succ`).
pub(in crate::source) struct NonIndexedCtorApp {
    pub ctor: fln_env::constants::ConstructorVal,
    pub inductive: fln_env::constants::InductiveVal,
    pub levels: Vec<Level>,
    pub params: Vec<Expr>,
    pub fields: Vec<Expr>,
}

pub(in crate::source) fn non_indexed_ctor_app(
    env: &Environment,
    expr: &Expr,
) -> Option<NonIndexedCtorApp> {
    let mut unwrapped = expr;
    while let ExprNode::MData { expr: inner, .. } = unwrapped.node() {
        unwrapped = inner;
    }
    if let Some(number) = strict_nat_literal(unwrapped) {
        let Some(ConstantInfo::Induct(inductive)) = env.find(&name("Nat")).cloned() else {
            return None;
        };
        return match pred_nat_lit(&number) {
            None => {
                let Some(ConstantInfo::Ctor(ctor)) = env.find(&name("Nat.zero")).cloned() else {
                    return None;
                };
                Some(NonIndexedCtorApp {
                    ctor,
                    inductive,
                    levels: Vec::new(),
                    params: Vec::new(),
                    fields: Vec::new(),
                })
            }
            Some(pred) => {
                let Some(ConstantInfo::Ctor(ctor)) = env.find(&name("Nat.succ")).cloned() else {
                    return None;
                };
                let pred_expr = decrement_nat_literal_expr(unwrapped, &pred);
                Some(NonIndexedCtorApp {
                    ctor,
                    inductive,
                    levels: Vec::new(),
                    params: Vec::new(),
                    fields: vec![pred_expr],
                })
            }
        };
    }
    let (head, args) = spine(unwrapped);
    let ExprNode::Const {
        name: ctor_name,
        levels,
    } = head.node()
    else {
        return None;
    };
    let Some(ConstantInfo::Ctor(ctor)) = env.find(ctor_name).cloned() else {
        return None;
    };
    let Some(ConstantInfo::Induct(inductive)) = env.find(&ctor.induct).cloned() else {
        return None;
    };
    if inductive.num_indices != 0 {
        return None;
    }
    let num_params = ctor.num_params as usize;
    let num_fields = ctor.num_fields as usize;
    if args.len() != num_params + num_fields {
        return None;
    }
    Some(NonIndexedCtorApp {
        ctor,
        inductive,
        levels: levels.clone(),
        params: args[..num_params].to_vec(),
        fields: args[num_params..].to_vec(),
    })
}

/// Decrement a positive arbitrary-precision `NatLit` by 1, returning `None` for 0.
fn pred_nat_lit(number: &NatLit) -> Option<NatLit> {
    let mut limbs = number.limbs_le().to_vec();
    if limbs.is_empty() {
        return None;
    }
    for limb in &mut limbs {
        if *limb > 0 {
            *limb -= 1;
            break;
        }
        *limb = u64::MAX;
    }
    Some(NatLit::from_limbs_le(limbs))
}

/// Rebuild a `Nat` literal pattern expression at its decremented value `pred`,
/// preserving `OfNat.ofNat Nat (nat_lit pred) (instOfNatNat (nat_lit pred))` when
/// the input used `OfNat.ofNat` (matching Lean's `expandNatValuePattern`).
fn decrement_nat_literal_expr(expr: &Expr, pred: &NatLit) -> Expr {
    let mut unwrapped = expr;
    while let ExprNode::MData { expr: inner, .. } = unwrapped.node() {
        unwrapped = inner;
    }
    let pred_lit = Expr::lit(Literal::Nat(pred.clone()));
    let (head, args) = spine(unwrapped);
    if let (
        ExprNode::Const {
            name: head_name, ..
        },
        [type_, _, inst],
    ) = (head.node(), args.as_slice())
        && *head_name == name("OfNat.ofNat")
        && *type_ == nat_type()
    {
        let mut unwrapped_inst = inst;
        while let ExprNode::MData { expr: inner, .. } = unwrapped_inst.node() {
            unwrapped_inst = inner;
        }
        if let ExprNode::App { f: inst_head, a } = unwrapped_inst.node()
            && matches!(
                inst_head.node(),
                ExprNode::Const { name: inst_name, .. } if *inst_name == name("instOfNatNat")
            )
            && literal(a).is_some()
        {
            return app(
                head.clone(),
                [
                    nat_type(),
                    pred_lit.clone(),
                    Expr::app(inst_head.clone(), pred_lit),
                ],
            );
        }
    }
    pred_lit
}

fn spine(expr: &Expr) -> (&Expr, Vec<Expr>) {
    let mut args = Vec::new();
    let mut head = expr;
    while let ExprNode::App { f, a } = head.node() {
        args.push(a.clone());
        head = f;
    }
    args.reverse();
    (head, args)
}

fn replace(expr: &Expr, id: &FVarId, value: &Expr) -> Result<Expr, NatDefinitionElabError> {
    expr.abstract_fvar(id, 0)
        .ok()
        .and_then(|body| body.subst_loose(0, std::slice::from_ref(value)).ok())
        .ok_or_else(|| failure(SourceInferenceError::Scope))
}

/// The names `u_1`, `u_2`, … the pin's closure gives a matcher's universe parameters.
fn universe_name(index: usize) -> Name {
    Name::from_components([format!("u_{}", index + 1).as_str()])
}

/// Universe atoms (parameters or unassigned level metavariables) collected in first-occurrence
/// order so a matcher is always closed over fresh `u_1, u_2, ...` while call sites pass back
/// the original param or level metavariable.
#[derive(Clone, PartialEq, Eq)]
pub(in crate::source) enum LevelAtom {
    Param(Name),
    MVar(LMVarId),
}

/// The level atoms `level` mentions, in order of first occurrence.
fn level_atoms(level: &Level, order: &mut Vec<LevelAtom>) {
    match level.view() {
        LevelView::Succ(inner) => level_atoms(inner, order),
        LevelView::Max(a, b) | LevelView::IMax(a, b) => {
            level_atoms(a, order);
            level_atoms(b, order);
        }
        LevelView::Param(param) => {
            let atom = LevelAtom::Param(param.clone());
            if !order.contains(&atom) {
                order.push(atom);
            }
        }
        LevelView::MVar(mvar) => {
            let atom = LevelAtom::MVar(mvar.clone());
            if !order.contains(&atom) {
                order.push(atom);
            }
        }
        LevelView::Zero => {}
    }
}

pub(in crate::source) fn expr_level_atoms(expr: &Expr, order: &mut Vec<LevelAtom>) {
    let mut pending = vec![expr];
    while let Some(expr) = pending.pop() {
        match expr.node() {
            ExprNode::Sort { level } => level_atoms(level, order),
            ExprNode::Const { levels, .. } => {
                for level in levels {
                    level_atoms(level, order);
                }
            }
            // Left to right: the stack takes the later child first.
            ExprNode::App { f, a } => pending.extend([a, f]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => pending.extend([body, binder_type]),
            ExprNode::LetE {
                type_, value, body, ..
            } => pending.extend([body, value, type_]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
            _ => {}
        }
    }
}

fn replace_level_atoms(
    level: &Level,
    order: &[LevelAtom],
    renamed: &[Level],
) -> Result<Level, NatDefinitionElabError> {
    let scope = || failure(SourceInferenceError::Scope);
    match level.view() {
        LevelView::Zero => Ok(Level::zero()),
        LevelView::Succ(inner) => replace_level_atoms(inner, order, renamed)?
            .succ()
            .map_err(|_| scope()),
        LevelView::Max(a, b) => Level::max(
            replace_level_atoms(a, order, renamed)?,
            replace_level_atoms(b, order, renamed)?,
        )
        .map_err(|_| scope()),
        LevelView::IMax(a, b) => Level::imax(
            replace_level_atoms(a, order, renamed)?,
            replace_level_atoms(b, order, renamed)?,
        )
        .map_err(|_| scope()),
        LevelView::Param(param) => Ok(order
            .iter()
            .position(|atom| matches!(atom, LevelAtom::Param(p) if p == param))
            .map_or_else(|| level.clone(), |index| renamed[index].clone())),
        LevelView::MVar(mvar) => Ok(order
            .iter()
            .position(|atom| matches!(atom, LevelAtom::MVar(m) if m == mvar))
            .map_or_else(|| level.clone(), |index| renamed[index].clone())),
    }
}

pub(in crate::source) fn replace_expr_level_atoms(
    expr: &Expr,
    order: &[LevelAtom],
    renamed: &[Level],
) -> Result<Expr, NatDefinitionElabError> {
    match expr.node() {
        ExprNode::Sort { level } => Ok(Expr::sort(replace_level_atoms(level, order, renamed)?)),
        ExprNode::Const { name, levels } => {
            let new_levels: Vec<Level> = levels
                .iter()
                .map(|l| replace_level_atoms(l, order, renamed))
                .collect::<Result<_, _>>()?;
            Ok(Expr::const_(name.clone(), new_levels))
        }
        ExprNode::App { f, a } => Ok(Expr::app(
            replace_expr_level_atoms(f, order, renamed)?,
            replace_expr_level_atoms(a, order, renamed)?,
        )),
        ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Ok(Expr::lam(
            binder_name.clone(),
            replace_expr_level_atoms(binder_type, order, renamed)?,
            replace_expr_level_atoms(body, order, renamed)?,
            *binder_info,
        )),
        ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Ok(Expr::forall_e(
            binder_name.clone(),
            replace_expr_level_atoms(binder_type, order, renamed)?,
            replace_expr_level_atoms(body, order, renamed)?,
            *binder_info,
        )),
        ExprNode::LetE {
            decl_name,
            type_,
            value,
            body,
            non_dep,
        } => Ok(Expr::let_e(
            decl_name.clone(),
            replace_expr_level_atoms(type_, order, renamed)?,
            replace_expr_level_atoms(value, order, renamed)?,
            replace_expr_level_atoms(body, order, renamed)?,
            *non_dep,
        )),
        ExprNode::MData { data, expr } => Ok(Expr::mdata(
            data.clone(),
            replace_expr_level_atoms(expr, order, renamed)?,
        )),
        ExprNode::Proj {
            struct_name,
            idx,
            expr,
        } => Ok(Expr::proj(
            struct_name.clone(),
            *idx,
            replace_expr_level_atoms(expr, order, renamed)?,
        )),
        _ => Ok(expr.clone()),
    }
}

impl Context {
    /// The matcher of `site`'s match and the definition's value applying it, or `None` when
    /// its patterns, types or the environment are outside what this models.
    pub(in crate::source) fn build_matcher(
        &mut self,
        site: &Site<'_>,
    ) -> Result<Option<Built>, NatDefinitionElabError> {
        let checkpoint = self.txn.lctx.len();
        let built = self.build_matcher_in(site);
        self.txn.lctx.truncate(checkpoint);
        built
    }

    /// Build a matcher and its call-site application for an inline `match` expression in the
    /// current local context, without abstracting over `parameters`.
    pub(in crate::source) fn build_inline_matcher(
        &mut self,
        owner_name: &Name,
        parameters: &[FVarId],
        discriminants: &[Discriminant],
        motive_names: &[Name],
        result: &Expr,
        arms: &[Arm],
    ) -> Result<Option<(Matcher, Expr)>, NatDefinitionElabError> {
        let checkpoint = self.txn.lctx.len();
        let built = self.build_matcher_core(
            owner_name,
            parameters,
            discriminants,
            motive_names,
            result,
            arms,
        );
        self.txn.lctx.truncate(checkpoint);
        built
    }

    fn build_matcher_in(
        &mut self,
        site: &Site<'_>,
    ) -> Result<Option<Built>, NatDefinitionElabError> {
        let Some((matcher, application)) = self.build_matcher_core(
            &site.definition.base.name,
            site.parameters,
            site.discriminants,
            site.motive_names,
            site.result,
            site.arms,
        )?
        else {
            return Ok(None);
        };
        let local = |cx: &Context, id: &FVarId| {
            cx.txn
                .lctx
                .find(id)
                .cloned()
                .ok_or_else(|| failure(SourceInferenceError::Scope))
        };
        // The pin names an equation-style parameter `x✝`, an anonymous instance `inst✝`.
        let mut value = application;
        for id in site.parameters.iter().rev() {
            let decl = local(self, id)?;
            let generated = matches!(decl.user_name.leaf_view(), LeafView::Num(_))
                || decl.user_name.to_display_string().starts_with("_fln")
                || decl.user_name.is_anonymous();
            let binder_name = if generated {
                let stem = if decl.binder_info == BinderInfo::InstImplicit {
                    "inst"
                } else {
                    "x"
                };
                self.fresh_inaccessible(&name(stem))?
            } else {
                decl.user_name.clone()
            };
            let type_ = self.instantiate(&decl.type_)?;
            value = Expr::lam(
                binder_name,
                type_,
                value
                    .abstract_fvar(id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                decl.binder_info,
            );
        }
        if value.has_fvar() || value.has_expr_mvar() || value.has_level_mvar() {
            return Ok(None);
        }
        Ok(Some(Built { matcher, value }))
    }

    fn build_matcher_core(
        &mut self,
        owner_name: &Name,
        parameters: &[FVarId],
        discriminants: &[Discriminant],
        motive_names: &[Name],
        result: &Expr,
        arms: &[Arm],
    ) -> Result<Option<(Matcher, Expr)>, NatDefinitionElabError> {
        if !self.allow_auxiliary_declarations
            || self.private_auxiliary_declarations
            || owner_name.to_display_string().starts_with("_fln")
        {
            return Ok(None);
        }
        for required in ["Unit", "Unit.unit"] {
            if !self.txn.env.contains(&name(required)) {
                return Ok(None);
            }
        }
        let param_discriminants: Vec<FVarId> = discriminants
            .iter()
            .filter_map(|discr| discr.parameter.map(|position| parameters[position].clone()))
            .collect();
        let local = |cx: &Context, id: &FVarId| {
            cx.txn
                .lctx
                .find(id)
                .cloned()
                .ok_or_else(|| failure(SourceInferenceError::Scope))
        };
        let mut discriminant_types = Vec::new();
        for (index, discr) in discriminants.iter().enumerate() {
            let type_ = self.instantiate(&discr.type_)?;
            // A discriminant's type may depend on earlier parameter discriminants
            // (e.g. generalized `(h : n = n)` after `(n : Nat)`), never on itself
            // or a later discriminant.
            if discriminants[index..]
                .iter()
                .filter_map(|later| later.parameter.map(|pos| &parameters[pos]))
                .any(|other| mentions(&type_, other))
            {
                return Ok(None);
            }
            discriminant_types.push(type_);
        }
        let has_named_eq = discriminants.iter().any(|discr| discr.h_name.is_some());
        if has_named_eq {
            for required in ["Eq", "Eq.refl"] {
                if !self.txn.env.contains(&name(required)) {
                    return Ok(None);
                }
            }
            for (j, discr) in discriminants.iter().enumerate() {
                if discr.h_name.is_some() {
                    if discr.is_index || discr.parameter.is_none() {
                        return Ok(None);
                    }
                    let pos = discr.parameter.unwrap();
                    let discr_fvar = &parameters[pos];
                    if discriminants.iter().enumerate().any(|(k, other)| {
                        k != j
                            && (mentions(&other.type_, discr_fvar)
                                || other.parameter.is_some_and(|other_pos| {
                                    mentions(&discr.type_, &parameters[other_pos])
                                }))
                    }) {
                        return Ok(None);
                    }
                    if !arms.iter().all(|arm| {
                        arm.h_fields
                            .get(j)
                            .and_then(Option::as_ref)
                            .is_some_and(|h_id| arm.fields.iter().any(|f| &f.id == h_id))
                    }) {
                        return Ok(None);
                    }
                }
            }
        }
        // Patterns and arm field types are elaborated after substituting earlier
        // discriminants with their patterns, so they must not mention any parameter
        // discriminant directly (except a `match h : x` equality field mentioning `x`).
        for arm in arms {
            for root in &arm.patterns {
                if param_discriminants.iter().any(|id| mentions(root, id)) {
                    return Ok(None);
                }
            }
            for field in &arm.fields {
                let allowed_discr = arm.h_fields.iter().enumerate().find_map(|(j, h_id)| {
                    (h_id.as_ref() == Some(&field.id))
                        .then(|| discriminants[j].parameter.map(|p| &parameters[p]))
                        .flatten()
                });
                if param_discriminants
                    .iter()
                    .any(|id| Some(id) != allowed_discr && mentions(&field.type_, id))
                {
                    return Ok(None);
                }
            }
        }
        // The closure: the parameters the discriminants' types, the patterns and the fields'
        // types mention, and those their own types mention (`Closure.mkValueTypeClosure`).
        let mut roots: Vec<Expr> = discriminant_types.clone();
        for arm in arms {
            roots.extend(arm.patterns.iter().cloned());
            roots.extend(arm.fields.iter().map(|field| field.type_.clone()));
        }
        let mut closure: Vec<FVarId> = Vec::new();
        loop {
            let mut grew = false;
            for id in parameters {
                if closure.contains(id)
                    || param_discriminants.contains(id)
                    || !roots.iter().any(|root| mentions(root, id))
                {
                    continue;
                }
                let local_type = local(self, id)?.type_;
                if param_discriminants
                    .iter()
                    .any(|discr_id| mentions(&local_type, discr_id))
                {
                    return Ok(None);
                }
                roots.push(local_type);
                closure.push(id.clone());
                grew = true;
            }
            if !grew {
                break;
            }
        }
        closure.sort_by_key(|id| parameters.iter().position(|p| p == id));
        for id in &closure {
            if local(self, id)?.is_let() {
                return Ok(None);
            }
        }
        // The motive's universe: `0` for a proof, else a fresh parameter (`uElimGen`).
        let Some(result_sort) = self.known_type(result)? else {
            return Ok(None);
        };
        let result_sort = self.whnf(&result_sort)?;
        let ExprNode::Sort {
            level: result_level,
        } = result_sort.node()
        else {
            return Ok(None);
        };
        let result_level = self.instantiate_level(result_level)?;
        let eliminates_to_prop = matches!(result_level.view(), LevelView::Zero);
        let motive_param = Name::from_components(["_fln_matcher_motive_level"]);
        let motive_level = if eliminates_to_prop {
            Level::zero()
        } else {
            Level::param(motive_param.clone())
        };
        // Patterns as the compiler reads them.
        let mut rows = Vec::new();
        for (index, arm) in arms.iter().enumerate() {
            if arm.patterns.len() != discriminants.len() {
                return Ok(None);
            }
            let mut patterns = Vec::with_capacity(discriminants.len());
            for (discr, pattern) in discriminants.iter().zip(&arm.patterns) {
                let pattern = self.instantiate(pattern)?;
                if discr.is_index {
                    patterns.push(Pattern::Inaccessible(pattern));
                } else {
                    let Some(pattern) = self.read_pattern(&pattern, &arm.fields)? else {
                        return Ok(None);
                    };
                    patterns.push(pattern);
                }
            }
            rows.push(Row {
                arm: index,
                patterns,
                assigned: Vec::new(),
            });
        }
        // `elabMatch` (`Lean/Elab/Match.lean:1288-1292`): a 1-discriminant, 1-arm
        // match whose sole pattern is an explicit identifier variable expands via
        // `expandSimpleMatch` (`let y := discr; rhs`) without declaring a matcher.
        if discriminants.len() == 1
            && discriminants[0].h_name.is_none()
            && rows.len() == 1
            && arms[0].single_ident
            && let [Pattern::Variable(Some(var_id))] = rows[0].patterns.as_slice()
            && arms[0].fields.iter().any(|field| {
                field.id == *var_id
                    && !field.user_name.is_anonymous()
                    && !field.user_name.has_macro_scopes()
            })
        {
            return Ok(None);
        }
        // The matcher's own locals: motive, discriminants, alternatives.
        // Build `motive_type` over fresh telescope binders so later discriminant
        // domains properly abstract over earlier parameter discriminants.
        let motive_checkpoint = self.txn.lctx.len();
        let mut motive_vars: Vec<FVarId> = Vec::with_capacity(discriminants.len());
        for (index, ((discr, type_), binder)) in discriminants
            .iter()
            .zip(&discriminant_types)
            .zip(motive_names)
            .enumerate()
        {
            let mut domain = type_.clone();
            for earlier in 0..index {
                if let Some(pos) = discriminants[earlier].parameter {
                    domain = replace(
                        &domain,
                        &parameters[pos],
                        &Expr::fvar(motive_vars[earlier].clone()),
                    )?;
                }
            }
            let id = FVarId(self.fresh_name()?);
            self.txn
                .lctx
                .add_param(id.clone(), binder.clone(), domain, discr.binder_info);
            motive_vars.push(id);
        }
        let motive_type =
            self.close_over(&motive_vars, Expr::sort(motive_level.clone()), Binder::Pi)?;
        self.txn.lctx.truncate(motive_checkpoint);
        let motive = FVarId(self.fresh_name()?);
        self.txn.lctx.add_param(
            motive.clone(),
            name("motive"),
            motive_type,
            BinderInfo::Default,
        );
        let mut matcher_discriminants: Vec<FVarId> = Vec::with_capacity(discriminants.len());
        for (index, ((discr, type_), binder)) in discriminants
            .iter()
            .zip(&discriminant_types)
            .zip(motive_names)
            .enumerate()
        {
            let mut domain = type_.clone();
            for earlier in 0..index {
                if let Some(pos) = discriminants[earlier].parameter {
                    domain = replace(
                        &domain,
                        &parameters[pos],
                        &Expr::fvar(matcher_discriminants[earlier].clone()),
                    )?;
                }
            }
            let id = FVarId(self.fresh_name()?);
            self.txn
                .lctx
                .add_param(id.clone(), binder.clone(), domain, discr.binder_info);
            matcher_discriminants.push(id);
        }
        let mut alternatives = Vec::new();
        for (index, arm) in arms.iter().enumerate() {
            let goal = arm
                .patterns
                .iter()
                .fold(Expr::fvar(motive.clone()), |head, pattern| {
                    Expr::app(head, pattern.clone())
                });
            let goal = self.instantiate(&goal)?;
            let type_ = if arm.fields.is_empty() {
                // `mkSimpleThunkType`.
                Expr::forall_e(
                    Name::from_components(["_"]),
                    constant("Unit", Vec::new()),
                    goal,
                    BinderInfo::Default,
                )
            } else if has_named_eq {
                let mut alt_fields = arm.fields.clone();
                for field in &mut alt_fields {
                    for (j, discr) in discriminants.iter().enumerate() {
                        if discr.h_name.is_some()
                            && let Some(pos) = discr.parameter
                        {
                            field.type_ = replace(
                                &field.type_,
                                &parameters[pos],
                                &Expr::fvar(matcher_discriminants[j].clone()),
                            )?;
                        }
                    }
                }
                self.close_arm_fields(&alt_fields, goal, Binder::Pi)?
            } else {
                self.close_arm_fields(&arm.fields, goal, Binder::Pi)?
            };
            let id = FVarId(self.fresh_name()?);
            self.txn.lctx.add_param(
                id.clone(),
                Name::from_components([format!("h_{}", index + 1).as_str()]),
                type_,
                BinderInfo::Default,
            );
            alternatives.push(id);
        }
        let goal = matcher_discriminants
            .iter()
            .fold(Expr::fvar(motive.clone()), |head, id| {
                Expr::app(head, Expr::fvar(id.clone()))
            });
        let plan = Plan {
            owner_name,
            arms,
            alternatives: alternatives.clone(),
            initial_discriminants: matcher_discriminants.clone(),
            branch_lctx_start: self.txn.lctx.len(),
            motive_level: motive_level.clone(),
            sparse: std::cell::RefCell::new(SparseCasesState::default()),
        };
        let body = if !has_named_eq {
            let vars: Vec<Expr> = matcher_discriminants
                .iter()
                .cloned()
                .map(Expr::fvar)
                .collect();
            let Some(body) = self.compile_match(&plan, vars, rows, goal.clone(), 0)? else {
                return Ok(None);
            };
            body
        } else {
            let eq_checkpoint = self.txn.lctx.len();
            let mut compile_vars: Vec<Expr> = Vec::with_capacity(discriminants.len() * 2);
            let mut eq_splits: Vec<(usize, FVarId, FVarId, Expr, Level)> = Vec::new();
            for (j, ((discr, type_), binder)) in discriminants
                .iter()
                .zip(&discriminant_types)
                .zip(motive_names)
                .enumerate()
            {
                if let Some(h_name) = &discr.h_name {
                    let domain = self
                        .txn
                        .lctx
                        .find(&matcher_discriminants[j])
                        .map(|d| d.type_.clone())
                        .unwrap_or_else(|| type_.clone());
                    let Some(u_j) = self.sort_level_of_type(&domain)? else {
                        self.txn.lctx.truncate(eq_checkpoint);
                        return Ok(None);
                    };
                    let split_id = FVarId(self.fresh_name()?);
                    self.txn.lctx.add_param(
                        split_id.clone(),
                        binder.clone(),
                        domain.clone(),
                        BinderInfo::Default,
                    );
                    let h_eq_id = FVarId(self.fresh_name()?);
                    let eq_ty = app(
                        constant("Eq", vec![u_j.clone()]),
                        [
                            domain.clone(),
                            Expr::fvar(matcher_discriminants[j].clone()),
                            Expr::fvar(split_id.clone()),
                        ],
                    );
                    self.txn.lctx.add_param(
                        h_eq_id.clone(),
                        h_name.clone(),
                        eq_ty,
                        BinderInfo::Default,
                    );
                    compile_vars.push(Expr::fvar(split_id.clone()));
                    eq_splits.push((j, split_id, h_eq_id, domain, u_j));
                } else {
                    compile_vars.push(Expr::fvar(matcher_discriminants[j].clone()));
                }
            }
            let compile_goal = compile_vars
                .iter()
                .fold(Expr::fvar(motive.clone()), |head, var| {
                    Expr::app(head, var.clone())
                });
            for (j, _, h_eq_id, _, _) in &eq_splits {
                compile_vars.push(Expr::fvar(h_eq_id.clone()));
                for row in &mut rows {
                    let Some(Some(arm_h_id)) = arms[row.arm].h_fields.get(*j) else {
                        self.txn.lctx.truncate(eq_checkpoint);
                        return Ok(None);
                    };
                    row.patterns.push(Pattern::Variable(Some(arm_h_id.clone())));
                }
            }
            let compiled = match self.compile_match(&plan, compile_vars, rows, compile_goal, 0) {
                Ok(Some(body)) => body,
                Ok(None) => {
                    self.txn.lctx.truncate(eq_checkpoint);
                    return Ok(None);
                }
                Err(err) => {
                    self.txn.lctx.truncate(eq_checkpoint);
                    return Err(err);
                }
            };
            let mut wrap_locals = Vec::with_capacity(eq_splits.len() * 2);
            for (_, split_id, _, _, _) in &eq_splits {
                wrap_locals.push(split_id.clone());
            }
            for (_, _, h_eq_id, _, _) in &eq_splits {
                wrap_locals.push(h_eq_id.clone());
            }
            let mut wrapped = self.close_over(&wrap_locals, compiled, Binder::Lam)?;
            self.txn.lctx.truncate(eq_checkpoint);
            for (j, _, _, _, _) in &eq_splits {
                wrapped = Expr::app(wrapped, Expr::fvar(matcher_discriminants[*j].clone()));
            }
            for (j, _, _, type_, u_j) in &eq_splits {
                wrapped = Expr::app(
                    wrapped,
                    app(
                        constant("Eq.refl", vec![u_j.clone()]),
                        [type_.clone(), Expr::fvar(matcher_discriminants[*j].clone())],
                    ),
                );
            }
            wrapped
        };
        if !alternatives.iter().all(|alt| mentions(&body, alt)) {
            return Ok(None);
        }
        let mut binders = closure.clone();
        binders.push(motive.clone());
        binders.extend(matcher_discriminants.iter().cloned());
        binders.extend(alternatives.iter().cloned());
        let value = self.close_over(&binders, body, Binder::Lam)?;
        let type_ = self.close_over(&binders, goal, Binder::Pi)?;
        if value.has_fvar() || type_.has_fvar() || value.has_expr_mvar() || type_.has_expr_mvar() {
            return Ok(None);
        }
        // Closure.mkValueTypeClosure visits the open type and value first.
        // Captured fvars are queued, then processed in decreasing local index.
        // Reading the already closed telescope from the outside instead would
        // put a captured type's universe before the motive (e.g. List.foldl).
        let (mut open_type, mut open_value) = (&type_, &value);
        let mut captured_domains = Vec::with_capacity(closure.len());
        for _ in &closure {
            let (
                ExprNode::ForallE {
                    binder_type,
                    body: codomain,
                    ..
                },
                ExprNode::Lam { body, .. },
            ) = (open_type.node(), open_value.node())
            else {
                return Err(failure(SourceInferenceError::Scope));
            };
            captured_domains.push(binder_type);
            open_type = codomain;
            open_value = body;
        }
        let mut order = Vec::new();
        expr_level_atoms(open_type, &mut order);
        expr_level_atoms(open_value, &mut order);
        for domain in captured_domains.into_iter().rev() {
            expr_level_atoms(domain, &mut order);
        }
        let renamed: Vec<Level> = (0..order.len())
            .map(|index| Level::param(universe_name(index)))
            .collect();
        let value = replace_expr_level_atoms(&value, &order, &renamed)?;
        let type_ = replace_expr_level_atoms(&type_, &order, &renamed)?;
        if value.has_level_mvar() || type_.has_level_mvar() {
            return Ok(None);
        }
        let level_params: Vec<Name> = (0..order.len()).map(universe_name).collect();
        let u_elim_pos = order
            .iter()
            .position(|atom| matches!(atom, LevelAtom::Param(param) if *param == motive_param));
        if !eliminates_to_prop && u_elim_pos.is_none() {
            return Ok(None);
        }
        let key = erase_names(&value, &level_params);
        let compile = self.txn.options.get_bool(
            &Name::from_components(["bootstrap", "genMatcherCode"]),
            true,
        );
        let is_private_def = owner_name.to_display_string().starts_with("_private");
        // In module mode, a public definition cannot reuse a private matcher
        // (`Match.lean:1101-1107`). Outside module mode, private matchers are
        // visible in the same file, so `pv.match_1` can be shared by later defs.
        let shared = journal::read_local(&self.txn.env)?.into_iter().find(|row| {
            row.key == key
                && row.compile == compile
                && row.is_shared_with(owner_name)
                && !(self.source_scope.private_module.is_some()
                    && !is_private_def
                    && row.matcher.to_display_string().starts_with("_private"))
        });
        let (matcher_name, declaration) = match &shared {
            Some(row) => (row.matcher.clone(), None),
            None => {
                let match_base = Name::str(owner_name.clone(), "match");
                let child_aux = self
                    .aux_names
                    .as_ref()
                    .filter(|aux| aux.prefix() == owner_name && aux.has_parents());
                let mut index = 1usize;
                let matcher_name = loop {
                    let candidate = match child_aux {
                        Some(aux) => aux.indexed_name(&match_base, index),
                        None => Name::str(owner_name.clone(), format!("match_{index}")),
                    };
                    if !self.txn.env.contains(&candidate)
                        && !self
                            .generated_name_environment
                            .as_ref()
                            .is_some_and(|env| env.contains(&candidate))
                    {
                        break candidate;
                    }
                    index += 1;
                };
                let declaration = DefinitionVal {
                    base: ConstantVal {
                        name: matcher_name.clone(),
                        level_params: level_params.clone(),
                        type_,
                    },
                    value,
                    hints: ReducibilityHints::Abbrev,
                    safety: DefinitionSafety::Safe,
                    all: vec![matcher_name.clone()],
                };
                (matcher_name, Some(declaration))
            }
        };
        let info = journal::Row {
            matcher: matcher_name.clone(),
            num_params: closure.len(),
            num_discrs: discriminants.len(),
            alt_fields: arms.iter().map(|arm| arm.fields.len()).collect(),
            u_elim_pos,
            compile,
            key,
        };
        // The call-site application: the matcher at the enclosing universes and the motive's,
        // the closure, `fun discrs => type`, the discriminants, then each alternative.
        let levels: Vec<Level> = order
            .iter()
            .map(|atom| match atom {
                LevelAtom::Param(param) if *param == motive_param => result_level.clone(),
                LevelAtom::Param(param) => Level::param(param.clone()),
                LevelAtom::MVar(mvar) => Level::mvar(mvar.clone()),
            })
            .collect();
        let mut application = Expr::const_(matcher_name, levels);
        for id in &closure {
            application = Expr::app(application, Expr::fvar(id.clone()));
        }
        let mut motive_value = result.clone();
        for ((discr, type_), binder) in discriminants
            .iter()
            .zip(&discriminant_types)
            .zip(motive_names)
            .rev()
        {
            let body = match discr.parameter {
                Some(position) => motive_value
                    .abstract_fvar(&parameters[position], 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                None => motive_value,
            };
            motive_value = Expr::lam(binder.clone(), type_.clone(), body, discr.binder_info);
        }
        application = Expr::app(application, motive_value);
        for discr in discriminants {
            application = Expr::app(application, discr.value.clone());
        }
        for arm in arms {
            // The pattern specializes the expected type, not occurrences of
            // the original local in the elaborated term. Pattern variables
            // already have distinct identities, even when they shadow it
            // (Lean.Elab.Term.elabMatchAltView).
            let rhs = self.instantiate(&arm.rhs)?;
            let alternative = if arm.fields.is_empty() {
                // `mkSimpleThunk`.
                Expr::lam(
                    Name::from_components(["_"]),
                    constant("Unit", Vec::new()),
                    rhs,
                    BinderInfo::Default,
                )
            } else {
                self.close_arm_fields(&arm.fields, rhs, Binder::Lam)?
            };
            application = Expr::app(application, alternative);
        }
        let sparse_cases = if declaration.is_some() {
            plan.sparse.into_inner().declarations
        } else {
            Vec::new()
        };
        Ok(Some((
            Matcher {
                sparse_cases,
                declaration,
                info,
            },
            application,
        )))
    }

    fn instantiate_level(&mut self, level: &Level) -> Result<Level, NatDefinitionElabError> {
        match self.instantiate(&Expr::sort(level.clone()))?.node() {
            ExprNode::Sort { level } => Ok(level.clone()),
            _ => Err(failure(SourceInferenceError::Scope)),
        }
    }

    /// A recorded pattern as the compiler reads it.
    fn read_pattern(
        &mut self,
        pattern: &Expr,
        fields: &[LocalDecl],
    ) -> Result<Option<Pattern>, NatDefinitionElabError> {
        self.tick()?;
        if let ExprNode::FVar { id } = pattern.node() {
            return Ok(fields
                .iter()
                .any(|field| field.id == *id)
                .then(|| Pattern::Variable(Some(id.clone()))));
        }
        if let Some(number) = literal(pattern)
            && !pattern.has_fvar()
            && !pattern.has_loose_bvars()
        {
            return Ok(Some(Pattern::Value {
                number,
                expr: pattern.clone(),
            }));
        }
        let (head, args) = spine(pattern);
        let ExprNode::Const { name: head, .. } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Ctor(constructor)) = self.txn.env.find(head).cloned() else {
            return Ok(None);
        };
        let parameters = constructor.num_params as usize;
        if args.len() != parameters + constructor.num_fields as usize {
            return Ok(None);
        }
        let mut fields_patterns = Vec::new();
        for arg in &args[parameters..] {
            let Some(field) = self.read_pattern(arg, fields)? else {
                return Ok(None);
            };
            fields_patterns.push(field);
        }
        Ok(Some(Pattern::Constructor {
            name: head.clone(),
            fields: fields_patterns,
        }))
    }

    /// Discharge an impossible empty branch of a declared matcher (e.g. the `0`
    /// branch of `match k, (hk : k ≠ 0) with | k + 1, _ => ...`) using only
    /// matcher-scoped evidence (`vars`, matcher discriminants, and branch locals).
    fn refute_empty_match_branch(
        &mut self,
        plan: &Plan<'_>,
        vars: &[Expr],
        goal: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let mut seen = HashSet::new();
        let mut evidence = Vec::new();
        let mut push_local = |id: &FVarId| {
            if seen.insert(id.clone())
                && let Some(local) = self.txn.lctx.find(id)
            {
                evidence.push(Typed {
                    value: Expr::fvar(id.clone()),
                    type_: local.type_.clone(),
                });
            }
        };
        for var in vars {
            if let ExprNode::FVar { id } = var.node() {
                push_local(id);
            }
        }
        for local in self.txn.lctx.decls().iter().skip(plan.branch_lctx_start) {
            push_local(&local.id);
        }
        for id in &plan.initial_discriminants {
            push_local(id);
        }
        if evidence.is_empty() {
            return Ok(None);
        }
        let mut trial = self.clone();
        let solved = (|| -> Result<Option<Expr>, NatDefinitionElabError> {
            let (hole, proof_goal) = trial.proof_goal(goal.clone())?;
            trial.contradict_evidence_goal(proof_goal, evidence)?;
            trial.resolve_instances(false)?;
            trial.flush(false)?;
            let value = trial.instantiate(&hole)?;
            if value.has_expr_mvar() || value.has_level_mvar() {
                return Ok(None);
            }
            Ok(Some(value))
        })();
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        match solved {
            Ok(proof) => Ok(proof),
            Err(problem) if super::tactics::backtrack::recoverable(&problem) => Ok(None),
            Err(problem) => Err(problem),
        }
    }

    /// The pin's `Match.process` over `vars`, for the rows left: a leaf calls the first row's
    /// alternative; a column of variables binds them; a column with a constructor splits the
    /// variable with `casesOn`; a column of literals and variables uses `dite`/`Eq.ndrec_symm`.
    /// Inaccessible index columns wait until the indexed inductive that owns them is split.
    fn compile_match(
        &mut self,
        plan: &Plan<'_>,
        mut vars: Vec<Expr>,
        mut rows: Vec<Row>,
        goal: Expr,
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        const MAX_MATCHER_DEPTH: usize = 128;
        self.tick()?;
        if depth >= MAX_MATCHER_DEPTH {
            return Ok(None);
        }
        if rows.is_empty() {
            return self.refute_empty_match_branch(plan, &vars, &goal);
        }
        if vars.is_empty() {
            let Some(row) = rows.first() else {
                return Ok(None);
            };
            let arm = &plan.arms[row.arm];
            let mut leaf = Expr::fvar(plan.alternatives[row.arm].clone());
            if arm.fields.is_empty() {
                return Ok(Some(Expr::app(leaf, constant("Unit.unit", Vec::new()))));
            }
            for field in &arm.fields {
                let Some((_, value)) = row.assigned.iter().find(|(id, _)| *id == field.id) else {
                    return Ok(None);
                };
                leaf = Expr::app(leaf, value.clone());
            }
            return Ok(Some(leaf));
        }
        // Mirror Lean 4's `Match.lean` early leaf selection: if the first remaining row
        // has only variable/wildcard patterns, it matches unconditionally and shadows every
        // later row, so bind its variables and emit the leaf without splitting shadowed columns.
        if let Some(first) = rows.first()
            && first
                .patterns
                .iter()
                .all(|pat| matches!(pat, Pattern::Variable(_)))
        {
            let mut first = first.clone();
            for (var, pat) in vars.iter().zip(first.patterns.drain(..)) {
                if let Pattern::Variable(Some(id)) = pat
                    && !first.assigned.iter().any(|(existing, _)| existing == &id)
                {
                    first.assigned.push((id, var.clone()));
                }
            }
            return self.compile_match(plan, Vec::new(), vec![first], goal, depth + 1);
        }
        // Pick the first column that is not all-inaccessible (an index column waits for
        // the indexed inductive column that owns it).
        let Some(col) = (0..vars.len()).find(|&c| {
            rows.iter()
                .any(|row| !matches!(row.patterns[c], Pattern::Inaccessible(_)))
        }) else {
            // Only inaccessible columns left (e.g. every arm was a wildcard on the indexed
            // inductive): bind any bare arm-field FVars and emit the leaf.
            for row in &mut rows {
                let arm = &plan.arms[row.arm];
                for (var, pat) in vars.iter().zip(row.patterns.drain(..)) {
                    if let Pattern::Inaccessible(expr) = pat
                        && let ExprNode::FVar { id } = expr.node()
                        && arm.fields.iter().any(|field| field.id == *id)
                        && !row.assigned.iter().any(|(existing, _)| existing == id)
                    {
                        row.assigned.push((id.clone(), var.clone()));
                    }
                }
            }
            return self.compile_match(plan, Vec::new(), rows, goal, depth + 1);
        };
        if rows
            .iter()
            .all(|row| matches!(row.patterns[col], Pattern::Variable(_)))
        {
            let var = vars.remove(col);
            let rows = rows
                .into_iter()
                .map(|mut row| {
                    if let Pattern::Variable(Some(id)) = row.patterns.remove(col)
                        && !row.assigned.iter().any(|(existing, _)| existing == &id)
                    {
                        row.assigned.push((id, var.clone()));
                    }
                    row
                })
                .collect();
            return self.compile_match(plan, vars, rows, goal, depth + 1);
        }
        let ExprNode::FVar { id: variable } = vars[col].node() else {
            return Ok(None);
        };
        let variable = variable.clone();
        let constructors = rows
            .iter()
            .any(|row| matches!(row.patterns[col], Pattern::Constructor { .. }));
        if constructors {
            // `expandNatValuePattern`: beside a constructor a literal is `Nat.zero`/`Nat.succ`.
            for row in &mut rows {
                if let Pattern::Value { number, expr } = &row.patterns[col] {
                    row.patterns[col] = match pred_nat_lit(number) {
                        None => Pattern::Constructor {
                            name: name("Nat.zero"),
                            fields: Vec::new(),
                        },
                        Some(pred) => {
                            let pred_expr = decrement_nat_literal_expr(expr, &pred);
                            Pattern::Constructor {
                                name: name("Nat.succ"),
                                fields: vec![Pattern::Value {
                                    number: pred,
                                    expr: pred_expr,
                                }],
                            }
                        }
                    };
                }
            }
            return self.compile_constructors(plan, col, &variable, vars, rows, goal, depth + 1);
        }
        if col != 0 {
            vars.remove(col);
            for row in &mut rows {
                let pat = row.patterns.remove(col);
                row.patterns.insert(0, pat);
            }
            return self.compile_values(plan, &variable, vars, rows, goal, depth + 1);
        }
        let rest = vars[1..].to_vec();
        self.compile_values(plan, &variable, rest, rows, goal, depth + 1)
    }

    /// `processValue` + `caseValues` (`Match.lean:675-705`, `CaseValues.lean:57-81`):
    /// compile a column of `Nat` literals and wildcards into nested
    /// `dite (x = v) (Eq.ndrec_symm ...) (fun h => ...)`.
    fn compile_values(
        &mut self,
        plan: &Plan<'_>,
        variable: &FVarId,
        rest: Vec<Expr>,
        rows: Vec<Row>,
        goal: Expr,
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let Some(decl) = self.txn.lctx.find(variable).cloned() else {
            return Ok(None);
        };
        let variable_type = self.instantiate(&decl.type_)?;
        let variable_type = self.whnf(&variable_type)?;
        if variable_type != nat_type() {
            return Ok(None);
        }
        for required in ["dite", "Eq", "Eq.ndrec_symm", "Not", "instDecidableEqNat"] {
            if !self.txn.env.contains(&name(required)) {
                return Ok(None);
            }
        }
        let mut values: Vec<(NatLit, Expr)> = Vec::new();
        for row in &rows {
            if let Pattern::Value { number, expr } = &row.patterns[0]
                && !values.iter().any(|(existing, _)| existing == number)
            {
                values.push((number.clone(), expr.clone()));
            }
        }
        if values.is_empty() {
            return Ok(None);
        }
        self.compile_value_chain(plan, &decl, &values, 0, &rest, &rows, &goal, depth)
    }

    #[allow(clippy::too_many_arguments)]
    fn compile_value_chain(
        &mut self,
        plan: &Plan<'_>,
        decl: &LocalDecl,
        values: &[(NatLit, Expr)],
        index: usize,
        rest: &[Expr],
        rows: &[Row],
        goal: &Expr,
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.tick()?;
        let (num_i, val_i) = &values[index];
        let one = Level::zero()
            .succ()
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let variable = &decl.id;

        let Some((dep_decls, elim_level)) = self.collect_dependent_locals(plan, variable)? else {
            return Ok(None);
        };
        let dep_ids: Vec<FVarId> = dep_decls.iter().map(|d| d.id.clone()).collect();
        let eq_x_v = app(
            constant("Eq", vec![one.clone()]),
            [nat_type(), Expr::fvar(variable.clone()), val_i.clone()],
        );

        // `then` branch: `x = val_i`, with `x` replaced by `val_i` (and any dependent locals
        // generalized and re-introduced with updated types).
        let then_checkpoint = self.txn.lctx.len();
        let fresh_deps = self.reintroduce_dependent_locals(&dep_decls, variable, val_i)?;
        let mut then_rows = Vec::new();
        for row in rows {
            match &row.patterns[0] {
                Pattern::Value { number, .. } if number == num_i => {}
                Pattern::Variable(_) => {}
                _ => continue,
            }
            let mut assigned = Vec::with_capacity(row.assigned.len() + 1);
            for (id, assignment) in &row.assigned {
                assigned.push((
                    id.clone(),
                    substitute_branch_expr(assignment, variable, val_i, &dep_decls, &fresh_deps)?,
                ));
            }
            if let Pattern::Variable(Some(id)) = &row.patterns[0] {
                assigned.push((id.clone(), val_i.clone()));
            }
            then_rows.push(Row {
                arm: row.arm,
                patterns: row.patterns[1..].to_vec(),
                assigned,
            });
        }
        let mut then_vars = Vec::with_capacity(rest.len());
        for var in rest {
            then_vars.push(substitute_branch_expr(
                var,
                variable,
                val_i,
                &dep_decls,
                &fresh_deps,
            )?);
        }
        let then_goal = substitute_branch_expr(goal, variable, val_i, &dep_decls, &fresh_deps)?;
        let then_body = self.compile_match(plan, then_vars, then_rows, then_goal, depth + 1);
        let then_body = match then_body {
            Ok(Some(body)) => {
                let closed = self.close_over(&fresh_deps, body, Binder::Lam);
                self.txn.lctx.truncate(then_checkpoint);
                closed?
            }
            Ok(None) => {
                self.txn.lctx.truncate(then_checkpoint);
                return Ok(None);
            }
            Err(err) => {
                self.txn.lctx.truncate(then_checkpoint);
                return Err(err);
            }
        };
        let generalized_goal = self.close_over(&dep_ids, goal.clone(), Binder::Pi)?;
        let eq_motive = Expr::lam(
            decl.user_name.clone(),
            nat_type(),
            generalized_goal
                .abstract_fvar(variable, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        );
        let then_fn = if dep_ids.is_empty() {
            app(
                constant("Eq.ndrec_symm", vec![elim_level, one]),
                [
                    nat_type(),
                    val_i.clone(),
                    eq_motive,
                    then_body,
                    Expr::fvar(variable.clone()),
                ],
            )
        } else {
            let h_eq = FVarId(self.fresh_name()?);
            let mut applied = app(
                constant("Eq.ndrec_symm", vec![elim_level, one]),
                [
                    nat_type(),
                    val_i.clone(),
                    eq_motive,
                    then_body,
                    Expr::fvar(variable.clone()),
                    Expr::fvar(h_eq.clone()),
                ],
            );
            for dep_id in &dep_ids {
                applied = Expr::app(applied, Expr::fvar(dep_id.clone()));
            }
            Expr::lam(
                Name::from_components(["h"]),
                eq_x_v.clone(),
                applied
                    .abstract_fvar(&h_eq, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            )
        };
        let dec_x_v = app(
            constant("instDecidableEqNat", Vec::new()),
            [Expr::fvar(variable.clone()), val_i.clone()],
        );
        let not_eq = Expr::app(constant("Not", Vec::new()), eq_x_v.clone());

        // CaseValues.caseValues clears earlier exclusions before substituting
        // the next literal (tryClearMany hs). They never occur in the rows
        // or goal. Bind the negative premise around the completed subtree so
        // collect_dependent_locals cannot generalize it into Eq.ndrec_symm.
        let h_name = Name::from_components([format!("h_{}", index + 1).as_str()]);
        let else_body = if index + 1 < values.len() {
            self.compile_value_chain(plan, decl, values, index + 1, rest, rows, goal, depth)
        } else {
            let else_rows: Vec<Row> = rows
                .iter()
                .filter(|row| matches!(row.patterns[0], Pattern::Variable(_)))
                .cloned()
                .collect();
            if else_rows.is_empty() {
                Ok(None)
            } else {
                let mut else_vars = Vec::with_capacity(1 + rest.len());
                else_vars.push(Expr::fvar(variable.clone()));
                else_vars.extend(rest.iter().cloned());
                self.compile_match(plan, else_vars, else_rows, goal.clone(), depth + 1)
            }
        };
        let Some(else_body) = else_body? else {
            return Ok(None);
        };
        let else_fn = Expr::lam(
            h_name,
            not_eq,
            else_body
                .lift_loose(0, 1)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        );
        Ok(Some(app(
            constant("dite", vec![plan.motive_level.clone()]),
            [goal.clone(), eq_x_v, dec_x_v, then_fn, else_fn],
        )))
    }

    /// Collect later local parameters whose types transitively mention any local in
    /// `eliminated` (excluding `eliminated` themselves, in telescope order) together
    /// with the sort level of `∀ deps, goal`.
    fn collect_dependent_locals_for(
        &mut self,
        plan: &Plan<'_>,
        eliminated: &[FVarId],
    ) -> Result<Option<(Vec<LocalDecl>, Level)>, NatDefinitionElabError> {
        let decls = self.txn.lctx.decls().to_vec();
        let mut start_pos = None;
        for id in eliminated {
            let Some(pos) = decls.iter().position(|d| d.id == *id) else {
                return Ok(None);
            };
            start_pos = Some(start_pos.map_or(pos, |cur: usize| cur.min(pos)));
        }
        let Some(start_pos) = start_pos else {
            return Ok(None);
        };
        let mut dep_ids: Vec<FVarId> = Vec::new();
        let mut dep_decls: Vec<LocalDecl> = Vec::new();
        for candidate in &decls[start_pos + 1..] {
            self.tick()?;
            if eliminated.contains(&candidate.id) {
                continue;
            }
            let ty = self.instantiate(&candidate.type_)?;
            if eliminated.iter().any(|id| mentions(&ty, id))
                || dep_ids.iter().any(|id| mentions(&ty, id))
            {
                if candidate.is_let() || plan.alternatives.contains(&candidate.id) {
                    return Ok(None);
                }
                dep_ids.push(candidate.id.clone());
                let mut cloned = candidate.clone();
                cloned.type_ = ty;
                dep_decls.push(cloned);
            }
        }
        let mut elim_level = plan.motive_level.clone();
        for dep in dep_decls.iter().rev() {
            self.tick()?;
            let Some(dep_sort) = self.known_type(&dep.type_)? else {
                return Ok(None);
            };
            let dep_sort = self.whnf(&dep_sort)?;
            let ExprNode::Sort { level: dep_level } = dep_sort.node() else {
                return Ok(None);
            };
            let dep_level = self.instantiate_level(dep_level)?;
            elim_level = Level::imax(dep_level, elim_level)
                .map_err(|_| failure(SourceInferenceError::Scope))?
                .normalize();
        }
        Ok(Some((dep_decls, elim_level)))
    }

    fn collect_dependent_locals(
        &mut self,
        plan: &Plan<'_>,
        variable: &FVarId,
    ) -> Result<Option<(Vec<LocalDecl>, Level)>, NatDefinitionElabError> {
        self.collect_dependent_locals_for(plan, std::slice::from_ref(variable))
    }

    /// Re-introduce copies of `dep_decls` with `subs` applied and earlier
    /// reverted locals remapped to their fresh branch copies.
    fn reintroduce_dependent_locals_multi(
        &mut self,
        dep_decls: &[LocalDecl],
        subs: &[(FVarId, Expr)],
    ) -> Result<Vec<FVarId>, NatDefinitionElabError> {
        let mut fresh_deps: Vec<FVarId> = Vec::with_capacity(dep_decls.len());
        for dep in dep_decls {
            self.tick()?;
            let mut ty = dep.type_.clone();
            for (var, val) in subs {
                ty = replace(&ty, var, val)?;
            }
            for (old, new_id) in dep_decls.iter().zip(&fresh_deps) {
                ty = replace(&ty, &old.id, &Expr::fvar(new_id.clone()))?;
            }
            let fresh_id = FVarId(self.fresh_name()?);
            self.txn
                .lctx
                .add_param(fresh_id.clone(), dep.user_name.clone(), ty, dep.binder_info);
            fresh_deps.push(fresh_id);
        }
        Ok(fresh_deps)
    }

    fn reintroduce_dependent_locals(
        &mut self,
        dep_decls: &[LocalDecl],
        variable: &FVarId,
        value: &Expr,
    ) -> Result<Vec<FVarId>, NatDefinitionElabError> {
        self.reintroduce_dependent_locals_multi(dep_decls, &[(variable.clone(), value.clone())])
    }

    #[allow(clippy::too_many_arguments)]
    fn compile_constructors(
        &mut self,
        plan: &Plan<'_>,
        col: usize,
        variable: &FVarId,
        vars: Vec<Expr>,
        rows: Vec<Row>,
        goal: Expr,
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let Some(decl) = self.txn.lctx.find(variable).cloned() else {
            return Ok(None);
        };
        let variable_type = self.instantiate(&decl.type_)?;
        let variable_type = self.whnf(&variable_type)?;
        let (head, type_args) = spine(&variable_type);
        let ExprNode::Const {
            name: family,
            levels: family_levels,
        } = head.node()
        else {
            return Ok(None);
        };
        let Some(ConstantInfo::Induct(inductive)) = self.txn.env.find(family).cloned() else {
            return Ok(None);
        };
        let num_params = inductive.num_params as usize;
        let num_indices = inductive.num_indices as usize;
        if type_args.len() != num_params + num_indices {
            return Ok(None);
        }
        let (params, index_args) = type_args.split_at(num_params);
        let all_bare_fvar_indices = index_args.iter().all(|idx_arg| {
            matches!(idx_arg.node(), ExprNode::FVar { id } if id != variable
            && vars.iter().enumerate().any(|(c, v)| {
                c != col && matches!(v.node(), ExprNode::FVar { id: v_id } if v_id == id)
            }))
        });
        if num_indices > 0 && !all_bare_fvar_indices {
            return self.compile_indexed_eq_constructors(
                plan,
                col,
                variable,
                &variable_type,
                family,
                family_levels,
                &inductive,
                params,
                index_args,
                vars,
                rows,
                goal,
                depth,
            );
        }
        let mut index_ids: Vec<FVarId> = Vec::with_capacity(num_indices);
        let mut index_cols: Vec<usize> = Vec::with_capacity(num_indices);
        for idx_arg in index_args {
            let ExprNode::FVar { id: idx_id } = idx_arg.node() else {
                return Ok(None);
            };
            if idx_id == variable || index_ids.contains(idx_id) {
                return Ok(None);
            }
            let Some(idx_col) = vars.iter().enumerate().position(|(c, v)| {
                c != col && matches!(v.node(), ExprNode::FVar { id } if id == idx_id)
            }) else {
                return Ok(None);
            };
            if !rows.iter().all(|row| {
                matches!(
                    row.patterns[idx_col],
                    Pattern::Inaccessible(_) | Pattern::Variable(_)
                )
            }) {
                return Ok(None);
            }
            if self.txn.lctx.find(idx_id).is_none() {
                return Ok(None);
            }
            index_ids.push(idx_id.clone());
            index_cols.push(idx_col);
        }
        // Verify index binders form a valid telescope preceding `variable`.
        for (i, idx_id) in index_ids.iter().enumerate() {
            let Some(idx_raw_ty) = self.txn.lctx.find(idx_id).map(|decl| decl.type_.clone()) else {
                return Ok(None);
            };
            let idx_ty = self.instantiate(&idx_raw_ty)?;
            if index_ids[i..].iter().any(|later| mentions(&idx_ty, later))
                || mentions(&idx_ty, variable)
            {
                return Ok(None);
            }
        }
        let cases_on = Name::str(family.clone(), "casesOn");
        let Some(ConstantInfo::Defn(cases)) = self.txn.env.find(&cases_on).cloned() else {
            return Ok(None);
        };
        if !self.is_auxiliary_recursor(&cases_on)? {
            return Ok(None);
        }
        let mut motive_binders = index_ids.clone();
        motive_binders.push(variable.clone());
        let Some((dep_decls, elim_level)) =
            self.collect_dependent_locals_for(plan, &motive_binders)?
        else {
            return Ok(None);
        };
        let dep_ids: Vec<FVarId> = dep_decls.iter().map(|d| d.id.clone()).collect();
        // None of the motive binders (`index_ids` or `variable`) may depend on a generalized dep.
        for binder_id in &motive_binders {
            let Some(binder_raw_ty) = self.txn.lctx.find(binder_id).map(|decl| decl.type_.clone())
            else {
                return Ok(None);
            };
            let binder_ty = self.instantiate(&binder_raw_ty)?;
            if dep_ids.iter().any(|dep_id| mentions(&binder_ty, dep_id)) {
                return Ok(None);
            }
        }
        let mut cases_levels = Vec::new();
        if cases.base.level_params.len() == family_levels.len() + 1 {
            cases_levels.push(elim_level);
        } else if cases.base.level_params.len() != family_levels.len()
            || !matches!(elim_level.view(), LevelView::Zero)
        {
            return Ok(None);
        }
        cases_levels.extend(family_levels.iter().cloned());
        let generalized_goal = self.close_over(&dep_ids, goal.clone(), Binder::Pi)?;
        let mut motive = generalized_goal;
        for binder_id in motive_binders.iter().rev() {
            let binder_decl = self
                .txn
                .lctx
                .find(binder_id)
                .cloned()
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            let binder_ty = if binder_id == variable {
                variable_type.clone()
            } else {
                self.instantiate(&binder_decl.type_)?
            };
            motive = Expr::lam(
                binder_decl.user_name,
                binder_ty,
                motive
                    .abstract_fvar(binder_id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
        }
        let kept_cols: Vec<usize> = (0..vars.len())
            .filter(|c| *c != col && !index_cols.contains(c))
            .collect();
        if num_indices == 0
            && let Some(sparse_app) = self.try_compile_sparse_constructors(
                plan,
                col,
                variable,
                family,
                family_levels,
                &inductive,
                &cases,
                &cases_levels,
                params,
                &motive,
                &dep_decls,
                &dep_ids,
                &kept_cols,
                &vars,
                &rows,
                &goal,
                depth,
            )?
        {
            return Ok(Some(sparse_app));
        }
        let mut application = Expr::const_(cases_on, cases_levels);
        for arg in params {
            application = Expr::app(application, arg.clone());
        }
        application = Expr::app(application, motive);
        for idx_id in &index_ids {
            application = Expr::app(application, Expr::fvar(idx_id.clone()));
        }
        application = Expr::app(application, Expr::fvar(variable.clone()));
        for constructor_name in &inductive.ctors {
            let Some(ConstantInfo::Ctor(constructor)) =
                self.txn.env.find(constructor_name).cloned()
            else {
                return Ok(None);
            };
            let checkpoint = self.txn.lctx.len();
            let mut type_ = self.instantiate_params(
                &constructor.base.type_,
                &constructor.base.level_params,
                family_levels,
            )?;
            for arg in params {
                let ExprNode::ForallE { body, .. } = type_.node() else {
                    self.txn.lctx.truncate(checkpoint);
                    return Ok(None);
                };
                type_ = self.substitute(body, arg)?;
            }
            let mut fields = Vec::new();
            for _ in 0..constructor.num_fields {
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    ..
                } = type_.node()
                else {
                    self.txn.lctx.truncate(checkpoint);
                    return Ok(None);
                };
                let (binder_name, binder_type, body) =
                    (binder_name.clone(), binder_type.clone(), body.clone());
                let id = FVarId(self.fresh_name()?);
                self.txn
                    .lctx
                    .add_param(id.clone(), binder_name, binder_type, BinderInfo::Default);
                type_ = self.substitute(&body, &Expr::fvar(id.clone()))?;
                fields.push(id);
            }
            let ctor_indices: Vec<Expr> = if num_indices == 0 {
                Vec::new()
            } else {
                let ctor_result = self.whnf(&type_)?;
                let (_, ctor_args) = spine(&ctor_result);
                if ctor_args.len() != num_params + num_indices {
                    self.txn.lctx.truncate(checkpoint);
                    return Ok(None);
                }
                ctor_args[num_params..].to_vec()
            };
            let mut value = Expr::const_(constructor_name.clone(), family_levels.to_vec());
            for arg in params {
                value = Expr::app(value, arg.clone());
            }
            for field in &fields {
                value = Expr::app(value, Expr::fvar(field.clone()));
            }
            let mut branch_subs: Vec<(FVarId, Expr)> = Vec::with_capacity(num_indices + 1);
            for (idx_id, ctor_idx) in index_ids.iter().zip(&ctor_indices) {
                branch_subs.push((idx_id.clone(), ctor_idx.clone()));
            }
            branch_subs.push((variable.clone(), value.clone()));
            let fresh_deps = self.reintroduce_dependent_locals_multi(&dep_decls, &branch_subs)?;
            let mut selected = Vec::new();
            for row in &rows {
                let mut patterns = match &row.patterns[col] {
                    Pattern::Constructor { name, fields } if name == constructor_name => {
                        fields.clone()
                    }
                    Pattern::Constructor { .. } => continue,
                    Pattern::Variable(_) => {
                        vec![Pattern::Variable(None); constructor.num_fields as usize]
                    }
                    Pattern::Value { .. } | Pattern::Inaccessible(_) => {
                        self.txn.lctx.truncate(checkpoint);
                        return Ok(None);
                    }
                };
                for &kept in &kept_cols {
                    patterns.push(row.patterns[kept].clone());
                }
                let mut assigned = Vec::new();
                for (id, assignment) in &row.assigned {
                    assigned.push((
                        id.clone(),
                        substitute_branch_expr_multi(
                            assignment,
                            &branch_subs,
                            &dep_decls,
                            &fresh_deps,
                        )?,
                    ));
                }
                if let Pattern::Variable(Some(id)) = &row.patterns[col]
                    && !assigned.iter().any(|(existing, _)| existing == id)
                {
                    assigned.push((id.clone(), value.clone()));
                }
                let arm = &plan.arms[row.arm];
                for (&idx_col, ctor_idx) in index_cols.iter().zip(&ctor_indices) {
                    match &row.patterns[idx_col] {
                        Pattern::Inaccessible(expr) => {
                            if let ExprNode::FVar { id } = expr.node()
                                && arm.fields.iter().any(|field| field.id == *id)
                                && !assigned.iter().any(|(existing, _)| existing == id)
                            {
                                assigned.push((id.clone(), ctor_idx.clone()));
                            }
                        }
                        Pattern::Variable(Some(id))
                            if !assigned.iter().any(|(existing, _)| existing == id) =>
                        {
                            assigned.push((id.clone(), ctor_idx.clone()));
                        }
                        _ => {}
                    }
                }
                selected.push(Row {
                    arm: row.arm,
                    patterns,
                    assigned,
                });
            }
            let mut next_vars: Vec<Expr> = fields.iter().cloned().map(Expr::fvar).collect();
            for &kept in &kept_cols {
                next_vars.push(substitute_branch_expr_multi(
                    &vars[kept],
                    &branch_subs,
                    &dep_decls,
                    &fresh_deps,
                )?);
            }
            let branch_goal =
                substitute_branch_expr_multi(&goal, &branch_subs, &dep_decls, &fresh_deps)?;
            let body = match self.compile_match(plan, next_vars, selected, branch_goal, depth) {
                Ok(Some(body)) => body,
                Ok(None) => {
                    self.txn.lctx.truncate(checkpoint);
                    return Ok(None);
                }
                Err(err) => {
                    self.txn.lctx.truncate(checkpoint);
                    return Err(err);
                }
            };
            let minor_body = self.close_over(&fresh_deps, body, Binder::Lam)?;
            let minor = self.close_over(&fields, minor_body, Binder::Lam)?;
            self.txn.lctx.truncate(checkpoint);
            application = Expr::app(application, minor);
        }
        for dep_id in &dep_ids {
            application = Expr::app(application, Expr::fvar(dep_id.clone()));
        }
        Ok(Some(application))
    }

    /// Mirror Lean 4's `Match.lean:559-568` + `Cases.lean:258-267` + `SparseCasesOn.lean`:
    /// when a non-indexed constructor column matches a strict non-empty subset of constructors
    /// alongside at least one fallback variable/wildcard row, and `Nat.hasNotBit`,
    /// `Nat.ne_of_beq_eq_false`, and `<I>.ctorIdx` exist in scope, synthesize (or reuse) a
    /// `@[reducible]` `<owner>._sparseCasesOn_<k>` combinator and compile only the interesting
    /// constructors plus one `else` branch.
    #[allow(clippy::too_many_arguments)]
    fn try_compile_sparse_constructors(
        &mut self,
        plan: &Plan<'_>,
        col: usize,
        variable: &FVarId,
        family: &Name,
        family_levels: &[Level],
        inductive: &fln_env::constants::InductiveVal,
        cases: &DefinitionVal,
        cases_levels: &[Level],
        params: &[Expr],
        motive: &Expr,
        dep_decls: &[LocalDecl],
        dep_ids: &[FVarId],
        kept_cols: &[usize],
        vars: &[Expr],
        rows: &[Row],
        goal: &Expr,
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        if !self
            .txn
            .options
            .get_bool(&name("backward.match.sparseCases"), true)
        {
            return Ok(None);
        }
        let has_fallback = rows
            .iter()
            .any(|row| matches!(row.patterns[col], Pattern::Variable(_)));
        if !has_fallback {
            return Ok(None);
        }
        let mut interesting_ctors: Vec<Name> = Vec::new();
        for row in rows {
            if let Pattern::Constructor {
                name: ctor_name, ..
            } = &row.patterns[col]
                && !interesting_ctors.contains(ctor_name)
            {
                interesting_ctors.push(ctor_name.clone());
            }
        }
        if interesting_ctors.is_empty()
            || interesting_ctors.len() >= inductive.ctors.len()
            || inductive.ctors.len() > 63
        {
            return Ok(None);
        }
        let ctor_idx_name = Name::str(family.clone(), "ctorIdx");
        if !self.txn.env.contains(&name("Nat.hasNotBit"))
            || !self.txn.env.contains(&name("Nat.ne_of_beq_eq_false"))
            || !self.txn.env.contains(&ctor_idx_name)
        {
            return Ok(None);
        }
        if cases.base.level_params.len() != inductive.base.level_params.len() + 1 {
            return Ok(None);
        }
        let mut mask: u64 = 0;
        for ctor_name in &interesting_ctors {
            let Some(cidx) = inductive.ctors.iter().position(|c| c == ctor_name) else {
                return Ok(None);
            };
            mask |= 1u64 << cidx;
        }
        let saved_sparse_decls = plan.sparse.borrow().declarations.len();
        let saved_sparse_cache = plan.sparse.borrow().local_cache.len();
        let Some(sparse_name) = self.get_or_make_sparse_cases_on(
            plan,
            family,
            inductive,
            cases,
            &interesting_ctors,
            mask,
        )?
        else {
            return Ok(None);
        };
        let rollback_sparse = |plan: &Plan<'_>| {
            let mut st = plan.sparse.borrow_mut();
            st.declarations.truncate(saved_sparse_decls);
            st.local_cache.truncate(saved_sparse_cache);
        };
        let mut application = Expr::const_(sparse_name, cases_levels.to_vec());
        for arg in params {
            application = Expr::app(application, arg.clone());
        }
        application = Expr::app(application, motive.clone());
        application = Expr::app(application, Expr::fvar(variable.clone()));
        for constructor_name in &interesting_ctors {
            let Some(ConstantInfo::Ctor(constructor)) =
                self.txn.env.find(constructor_name).cloned()
            else {
                rollback_sparse(plan);
                return Ok(None);
            };
            let checkpoint = self.txn.lctx.len();
            let mut type_ = self.instantiate_params(
                &constructor.base.type_,
                &constructor.base.level_params,
                family_levels,
            )?;
            for arg in params {
                let ExprNode::ForallE { body, .. } = type_.node() else {
                    self.txn.lctx.truncate(checkpoint);
                    rollback_sparse(plan);
                    return Ok(None);
                };
                type_ = self.substitute(body, arg)?;
            }
            let mut fields = Vec::new();
            for _ in 0..constructor.num_fields {
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    ..
                } = type_.node()
                else {
                    self.txn.lctx.truncate(checkpoint);
                    rollback_sparse(plan);
                    return Ok(None);
                };
                let (binder_name, binder_type, body) =
                    (binder_name.clone(), binder_type.clone(), body.clone());
                let id = FVarId(self.fresh_name()?);
                self.txn
                    .lctx
                    .add_param(id.clone(), binder_name, binder_type, BinderInfo::Default);
                type_ = self.substitute(&body, &Expr::fvar(id.clone()))?;
                fields.push(id);
            }
            let mut value = Expr::const_(constructor_name.clone(), family_levels.to_vec());
            for arg in params {
                value = Expr::app(value, arg.clone());
            }
            for field in &fields {
                value = Expr::app(value, Expr::fvar(field.clone()));
            }
            let branch_subs = vec![(variable.clone(), value.clone())];
            let fresh_deps = self.reintroduce_dependent_locals_multi(dep_decls, &branch_subs)?;
            let mut selected = Vec::new();
            for row in rows {
                let mut patterns = match &row.patterns[col] {
                    Pattern::Constructor { name, fields } if name == constructor_name => {
                        fields.clone()
                    }
                    Pattern::Constructor { .. } => continue,
                    Pattern::Variable(_) => {
                        vec![Pattern::Variable(None); constructor.num_fields as usize]
                    }
                    Pattern::Value { .. } | Pattern::Inaccessible(_) => {
                        self.txn.lctx.truncate(checkpoint);
                        rollback_sparse(plan);
                        return Ok(None);
                    }
                };
                for &kept in kept_cols {
                    patterns.push(row.patterns[kept].clone());
                }
                let mut assigned = Vec::new();
                for (id, assignment) in &row.assigned {
                    assigned.push((
                        id.clone(),
                        substitute_branch_expr_multi(
                            assignment,
                            &branch_subs,
                            dep_decls,
                            &fresh_deps,
                        )?,
                    ));
                }
                if let Pattern::Variable(Some(id)) = &row.patterns[col]
                    && !assigned.iter().any(|(existing, _)| existing == id)
                {
                    assigned.push((id.clone(), value.clone()));
                }
                selected.push(Row {
                    arm: row.arm,
                    patterns,
                    assigned,
                });
            }
            let mut next_vars: Vec<Expr> = fields.iter().cloned().map(Expr::fvar).collect();
            for &kept in kept_cols {
                next_vars.push(substitute_branch_expr_multi(
                    &vars[kept],
                    &branch_subs,
                    dep_decls,
                    &fresh_deps,
                )?);
            }
            let branch_goal =
                substitute_branch_expr_multi(goal, &branch_subs, dep_decls, &fresh_deps)?;
            let body = match self.compile_match(plan, next_vars, selected, branch_goal, depth) {
                Ok(Some(body)) => body,
                Ok(None) => {
                    self.txn.lctx.truncate(checkpoint);
                    rollback_sparse(plan);
                    return Ok(None);
                }
                Err(err) => {
                    self.txn.lctx.truncate(checkpoint);
                    rollback_sparse(plan);
                    return Err(err);
                }
            };
            let minor_body = self.close_over(&fresh_deps, body, Binder::Lam)?;
            let minor = self.close_over(&fields, minor_body, Binder::Lam)?;
            self.txn.lctx.truncate(checkpoint);
            application = Expr::app(application, minor);
        }
        // Else branch: `fun (h : Nat.hasNotBit mask (I.ctorIdx params... variable)) => ...`
        let checkpoint = self.txn.lctx.len();
        let mut ctor_idx_app = Expr::const_(ctor_idx_name, family_levels.to_vec());
        for arg in params {
            ctor_idx_app = Expr::app(ctor_idx_app, arg.clone());
        }
        ctor_idx_app = Expr::app(ctor_idx_app, Expr::fvar(variable.clone()));
        let hyp_ty = app(
            constant("Nat.hasNotBit", Vec::new()),
            [
                Expr::lit(Literal::Nat(NatLit::from_u64(mask))),
                ctor_idx_app,
            ],
        );
        let h_id = FVarId(self.fresh_name()?);
        self.txn.lctx.add_param(
            h_id.clone(),
            Name::str(Name::anonymous(), "h"),
            hyp_ty.clone(),
            BinderInfo::Default,
        );
        let fresh_deps = self.reintroduce_dependent_locals_multi(dep_decls, &[])?;
        let mut else_rows = Vec::new();
        for row in rows {
            let Pattern::Variable(var_opt) = &row.patterns[col] else {
                continue;
            };
            let mut patterns = Vec::with_capacity(kept_cols.len());
            for &kept in kept_cols {
                patterns.push(row.patterns[kept].clone());
            }
            let mut assigned = Vec::new();
            for (id, assignment) in &row.assigned {
                assigned.push((
                    id.clone(),
                    substitute_branch_expr_multi(assignment, &[], dep_decls, &fresh_deps)?,
                ));
            }
            if let Some(id) = var_opt
                && !assigned.iter().any(|(existing, _)| existing == id)
            {
                assigned.push((id.clone(), Expr::fvar(variable.clone())));
            }
            else_rows.push(Row {
                arm: row.arm,
                patterns,
                assigned,
            });
        }
        let mut next_vars = Vec::with_capacity(kept_cols.len());
        for &kept in kept_cols {
            next_vars.push(substitute_branch_expr_multi(
                &vars[kept],
                &[],
                dep_decls,
                &fresh_deps,
            )?);
        }
        let else_goal = substitute_branch_expr_multi(goal, &[], dep_decls, &fresh_deps)?;
        let else_body = match self.compile_match(plan, next_vars, else_rows, else_goal, depth) {
            Ok(Some(body)) => body,
            Ok(None) => {
                self.txn.lctx.truncate(checkpoint);
                rollback_sparse(plan);
                return Ok(None);
            }
            Err(err) => {
                self.txn.lctx.truncate(checkpoint);
                rollback_sparse(plan);
                return Err(err);
            }
        };
        let else_body = self.close_over(&fresh_deps, else_body, Binder::Lam)?;
        let else_minor = Expr::lam(
            Name::str(Name::anonymous(), "h"),
            hyp_ty,
            else_body
                .abstract_fvar(&h_id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        );
        self.txn.lctx.truncate(checkpoint);
        application = Expr::app(application, else_minor);
        for dep_id in dep_ids {
            application = Expr::app(application, Expr::fvar(dep_id.clone()));
        }
        Ok(Some(application))
    }

    fn mk_has_not_bit_proof(
        &mut self,
        mask: u64,
        cidx: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        if cidx >= 63 || (mask & (1u64 << cidx)) != 0 {
            return Ok(None);
        }
        let Some(ConstantInfo::Defn(has_not_bit)) =
            self.txn.env.find(&name("Nat.hasNotBit")).cloned()
        else {
            return Ok(None);
        };
        let ExprNode::Lam { body: body1, .. } = has_not_bit.value.node() else {
            return Ok(None);
        };
        let after_m = self.substitute(body1, &Expr::lit(Literal::Nat(NatLit::from_u64(mask))))?;
        let ExprNode::Lam { body: body2, .. } = after_m.node() else {
            return Ok(None);
        };
        let unfolded = self.substitute(
            body2,
            &Expr::lit(Literal::Nat(NatLit::from_u64(cidx as u64))),
        )?;
        let (head, args) = spine(&unfolded);
        let (lhs, rhs) = match (head.node(), args.as_slice()) {
            (
                ExprNode::Const {
                    name: head_name, ..
                },
                [_, lhs, rhs],
            ) if *head_name == name("Ne") => (lhs.clone(), rhs.clone()),
            (
                ExprNode::Const {
                    name: head_name, ..
                },
                [inner],
            ) if *head_name == name("Not") => {
                let (eq_head, eq_args) = spine(inner);
                match (eq_head.node(), eq_args.as_slice()) {
                    (ExprNode::Const { name: eq_name, .. }, [_, lhs, rhs])
                        if *eq_name == name("Eq") =>
                    {
                        (lhs.clone(), rhs.clone())
                    }
                    _ => return Ok(None),
                }
            }
            _ => return Ok(None),
        };
        let level_one =
            Level::succ(Level::zero()).map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
        let proof = app(
            constant("Nat.ne_of_beq_eq_false", Vec::new()),
            [
                lhs,
                rhs,
                app(
                    constant("Eq.refl", vec![level_one]),
                    [
                        constant("Bool", Vec::new()),
                        constant("Bool.false", Vec::new()),
                    ],
                ),
            ],
        );
        Ok(Some(proof))
    }

    fn get_or_make_sparse_cases_on(
        &mut self,
        plan: &Plan<'_>,
        family: &Name,
        inductive: &fln_env::constants::InductiveVal,
        cases: &DefinitionVal,
        interesting_ctors: &[Name],
        mask: u64,
    ) -> Result<Option<Name>, NatDefinitionElabError> {
        if let Some((_, existing)) = plan
            .sparse
            .borrow()
            .local_cache
            .iter()
            .find(|((f, c), _)| f == family && c.as_slice() == interesting_ctors)
        {
            return Ok(Some(existing.clone()));
        }
        let num_params = inductive.num_params as usize;
        let expected_xs = num_params + 1 + 1 + inductive.ctors.len();
        let level_params = cases.base.level_params.clone();
        let us: Vec<Level> = level_params[1..]
            .iter()
            .cloned()
            .map(Level::param)
            .collect();
        let checkpoint = self.txn.lctx.len();
        let built = (|| -> Result<Option<(Expr, Expr)>, NatDefinitionElabError> {
            let mut cur_ty = cases.base.type_.clone();
            let mut xs: Vec<(FVarId, Name, Expr, BinderInfo)> = Vec::with_capacity(expected_xs);
            for _ in 0..expected_xs {
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } = cur_ty.node()
                else {
                    return Ok(None);
                };
                let (bname, bty, body, binfo) = (
                    binder_name.clone(),
                    binder_type.clone(),
                    body.clone(),
                    *binder_info,
                );
                let id = FVarId(self.fresh_name()?);
                self.txn
                    .lctx
                    .add_param(id.clone(), bname.clone(), bty.clone(), binfo);
                cur_ty = self.substitute(&body, &Expr::fvar(id.clone()))?;
                xs.push((id, bname, bty, binfo));
            }
            let params_xs = &xs[..num_params];
            let motive_x = &xs[num_params];
            let major_x = &xs[num_params + 1];
            let minors_xs = &xs[num_params + 2..];
            let mut selected_minors = Vec::with_capacity(interesting_ctors.len());
            for ctor in interesting_ctors {
                let Some(cidx) = inductive.ctors.iter().position(|c| c == ctor) else {
                    return Ok(None);
                };
                selected_minors.push(minors_xs[cidx].clone());
            }
            let ctor_idx_name = Name::str(family.clone(), "ctorIdx");
            let mut ctor_idx_app = Expr::const_(ctor_idx_name, us);
            for (id, _, _, _) in params_xs {
                ctor_idx_app = Expr::app(ctor_idx_app, Expr::fvar(id.clone()));
            }
            ctor_idx_app = Expr::app(ctor_idx_app, Expr::fvar(major_x.0.clone()));
            let hyp_ty = app(
                constant("Nat.hasNotBit", Vec::new()),
                [
                    Expr::lit(Literal::Nat(NatLit::from_u64(mask))),
                    ctor_idx_app,
                ],
            );
            let motive_app = Expr::app(
                Expr::fvar(motive_x.0.clone()),
                Expr::fvar(major_x.0.clone()),
            );
            let catch_all_type = Expr::forall_e(
                Name::str(Name::anonymous(), "h"),
                hyp_ty,
                motive_app.clone(),
                BinderInfo::Default,
            );
            let else_pi = Expr::forall_e(
                Name::str(Name::anonymous(), "else"),
                catch_all_type,
                motive_app,
                BinderInfo::Default,
            );
            let motive_prime = Expr::lam(
                major_x.1.clone(),
                major_x.2.clone(),
                else_pi
                    .abstract_fvar(&major_x.0, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
            let mut e = cases.value.clone();
            let mut cases_ty = cases.base.type_.clone();
            let apply_step = |context: &mut Context,
                              e: Expr,
                              cases_ty: Expr,
                              arg: &Expr|
             -> Result<Option<(Expr, Expr)>, NatDefinitionElabError> {
                let ExprNode::ForallE { body: ty_body, .. } = cases_ty.node() else {
                    return Ok(None);
                };
                let next_ty = context.substitute(ty_body, arg)?;
                let next_e = match e.node() {
                    ExprNode::Lam { body, .. } => context.substitute(body, arg)?,
                    _ => Expr::app(e, arg.clone()),
                };
                Ok(Some((next_e, next_ty)))
            };
            for (id, _, _, _) in params_xs {
                let arg = Expr::fvar(id.clone());
                let Some((ne, nt)) = apply_step(self, e, cases_ty, &arg)? else {
                    return Ok(None);
                };
                e = ne;
                cases_ty = nt;
            }
            let Some((ne, nt)) = apply_step(self, e, cases_ty, &motive_prime)? else {
                return Ok(None);
            };
            e = ne;
            cases_ty = nt;
            let major_arg = Expr::fvar(major_x.0.clone());
            let Some((ne, nt)) = apply_step(self, e, cases_ty, &major_arg)? else {
                return Ok(None);
            };
            e = ne;
            cases_ty = nt;
            for (cidx, ctor_name) in inductive.ctors.iter().enumerate() {
                let Some(ConstantInfo::Ctor(constructor)) = self.txn.env.find(ctor_name).cloned()
                else {
                    return Ok(None);
                };
                let ExprNode::ForallE {
                    binder_type: raw_alt_ty,
                    body: rest_cases_ty,
                    ..
                } = cases_ty.node()
                else {
                    return Ok(None);
                };
                let mut alt_ty = raw_alt_ty.clone();
                let rest_cases_ty = rest_cases_ty.clone();
                let alt_checkpoint = self.txn.lctx.len();
                let mut field_binders = Vec::with_capacity(constructor.num_fields as usize);
                for _ in 0..constructor.num_fields {
                    let ExprNode::ForallE {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } = alt_ty.node()
                    else {
                        self.txn.lctx.truncate(alt_checkpoint);
                        return Ok(None);
                    };
                    let (bname, bty, body, binfo) = (
                        binder_name.clone(),
                        binder_type.clone(),
                        body.clone(),
                        *binder_info,
                    );
                    let id = FVarId(self.fresh_name()?);
                    self.txn
                        .lctx
                        .add_param(id.clone(), bname.clone(), bty.clone(), binfo);
                    alt_ty = self.substitute(&body, &Expr::fvar(id.clone()))?;
                    field_binders.push((id, bname, bty, binfo));
                }
                alt_ty = self.head_beta(alt_ty)?;
                let ExprNode::ForallE {
                    binder_name: else_bname,
                    binder_type: else_bty,
                    binder_info: else_binfo,
                    ..
                } = alt_ty.node()
                else {
                    self.txn.lctx.truncate(alt_checkpoint);
                    return Ok(None);
                };
                let (else_bname, else_bty, else_binfo) =
                    (else_bname.clone(), else_bty.clone(), *else_binfo);
                let else_id = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(
                    else_id.clone(),
                    else_bname.clone(),
                    else_bty.clone(),
                    else_binfo,
                );
                let mut ctor_body =
                    if let Some(sel_pos) = interesting_ctors.iter().position(|c| c == ctor_name) {
                        field_binders.iter().fold(
                            Expr::fvar(selected_minors[sel_pos].0.clone()),
                            |head, (fid, _, _, _)| Expr::app(head, Expr::fvar(fid.clone())),
                        )
                    } else {
                        let Some(proof) = self.mk_has_not_bit_proof(mask, cidx)? else {
                            self.txn.lctx.truncate(alt_checkpoint);
                            return Ok(None);
                        };
                        Expr::app(Expr::fvar(else_id.clone()), proof)
                    };
                ctor_body = Expr::lam(
                    else_bname,
                    else_bty,
                    ctor_body
                        .abstract_fvar(&else_id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    else_binfo,
                );
                for (fid, bname, bty, binfo) in field_binders.into_iter().rev() {
                    ctor_body = Expr::lam(
                        bname,
                        bty,
                        ctor_body
                            .abstract_fvar(&fid, 0)
                            .map_err(|_| failure(SourceInferenceError::Scope))?,
                        binfo,
                    );
                }
                self.txn.lctx.truncate(alt_checkpoint);
                e = match e.node() {
                    ExprNode::Lam { body, .. } => self.substitute(body, &ctor_body)?,
                    _ => Expr::app(e, ctor_body.clone()),
                };
                cases_ty = self.substitute(&rest_cases_ty, &ctor_body)?;
            }
            // Unfold the `casesOn` beta-redexes to `rec`, matching `SparseCasesOn.lean:126`,
            // then wrap `e` and `else_pi` in outer `(params..., motive, major, selected_minors...)`.
            let mut sparse_value = self.beta_zeta_reduce_expr(&e, 0)?;
            let mut sparse_type = else_pi;
            let outer_binders = params_xs
                .iter()
                .chain(std::iter::once(motive_x))
                .chain(std::iter::once(major_x))
                .chain(selected_minors.iter());
            let outer: Vec<_> = outer_binders.cloned().collect();
            for (id, bname, bty, binfo) in outer.into_iter().rev() {
                sparse_value = Expr::lam(
                    bname.clone(),
                    bty.clone(),
                    sparse_value
                        .abstract_fvar(&id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    binfo,
                );
                sparse_type = Expr::forall_e(
                    bname,
                    bty,
                    sparse_type
                        .abstract_fvar(&id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    binfo,
                );
            }
            if sparse_value.has_fvar()
                || sparse_type.has_fvar()
                || sparse_value.has_loose_bvars()
                || sparse_type.has_loose_bvars()
                || sparse_value.has_expr_mvar()
                || sparse_type.has_expr_mvar()
                || sparse_value.has_level_mvar()
                || sparse_type.has_level_mvar()
            {
                return Ok(None);
            }
            Ok(Some((sparse_type, sparse_value)))
        })();
        self.txn.lctx.truncate(checkpoint);
        let Some((sparse_type, sparse_value)) = built? else {
            return Ok(None);
        };
        let sparse_key = erase_names(&sparse_value, &level_params);
        let is_private_def = plan.owner_name.to_display_string().starts_with("_private");
        // Mirror Lean 4's `sparseCasesOnCacheExt` (`SparseCasesOn.lean:26-28`: `-- mere cache,
        // keep it local`): reuse only `_sparseCasesOn_*` combinators created in the current file
        // (referenced by local `matcher::journal` rows), never `.olean`-imported combinators from
        // `Init` or upstream dependencies.
        let local_sparse_candidates =
            sparse_cases_in(&journal::read_local(&self.txn.env)?, plan.owner_name);
        let sparse_tags = crate::eliminator_tags::read(
            &self.txn.env,
            crate::eliminator_tags::TagKind::SparseCasesOn,
        )
        .unwrap_or_default();
        for existing_name in local_sparse_candidates {
            if !sparse_tags.contains(&existing_name) {
                continue;
            }
            if self.source_scope.private_module.is_some()
                && !is_private_def
                && existing_name.to_display_string().starts_with("_private")
            {
                continue;
            }
            if let Some(ConstantInfo::Defn(existing_def)) = self.txn.env.find(&existing_name)
                && existing_def.base.level_params.len() == level_params.len()
                && erase_names(&existing_def.value, &existing_def.base.level_params) == sparse_key
            {
                plan.sparse.borrow_mut().local_cache.push((
                    (family.clone(), interesting_ctors.to_vec()),
                    existing_name.clone(),
                ));
                return Ok(Some(existing_name));
            }
        }
        let sparse_base = Name::str(plan.owner_name.clone(), "_sparseCasesOn");
        let child_aux = self
            .aux_names
            .as_ref()
            .filter(|aux| aux.prefix() == plan.owner_name && aux.has_parents());
        let mut index = 1usize;
        let sparse_name = loop {
            let candidate = match child_aux {
                Some(aux) => aux.indexed_name(&sparse_base, index),
                None => Name::str(plan.owner_name.clone(), format!("_sparseCasesOn_{index}")),
            };
            let used_locally = plan
                .sparse
                .borrow()
                .declarations
                .iter()
                .any(|d| d.base.name == candidate);
            if !used_locally
                && !self.txn.env.contains(&candidate)
                && !self
                    .generated_name_environment
                    .as_ref()
                    .is_some_and(|env| env.contains(&candidate))
            {
                break candidate;
            }
            index += 1;
        };
        let defn = DefinitionVal {
            base: ConstantVal {
                name: sparse_name.clone(),
                level_params,
                type_: sparse_type,
            },
            value: sparse_value,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: vec![sparse_name.clone()],
        };
        // Kernel-check the synthesized sparse combinator before committing to it.
        let env_snapshot = self.txn.env.clone();
        match self.admit_auxiliary_into_env(&env_snapshot, Declaration::Defn(defn.clone())) {
            Ok(_) => {}
            Err(NatDefinitionElabError::Inference(SourceInferenceError::TypeObligation(
                outcome,
            ))) if matches!(
                outcome.as_ref(),
                Outcome::Complete(Verdict::Rejected { .. })
            ) =>
            {
                return Ok(None);
            }
            Err(err) => return Err(err),
        }
        let mut st = plan.sparse.borrow_mut();
        st.declarations.push(defn);
        st.local_cache.push((
            (family.clone(), interesting_ctors.to_vec()),
            sparse_name.clone(),
        ));
        Ok(Some(sparse_name))
    }

    /// Compile `I.casesOn` when at least one index argument of `variable : I params idx...`
    /// is a constructor expression (e.g. `Vec A (Nat.succ n)`, `Choice true`), using
    /// equality/HEq motive equations, constructor-discrimination refutation for impossible
    /// branches, and `congrArg`/`Eq.ndrec_symm`/`eq_of_heq` transport for possible branches.
    #[allow(clippy::too_many_arguments)]
    fn compile_indexed_eq_constructors(
        &mut self,
        plan: &Plan<'_>,
        col: usize,
        variable: &FVarId,
        variable_type: &Expr,
        family: &Name,
        family_levels: &[Level],
        inductive: &fln_env::constants::InductiveVal,
        params: &[Expr],
        index_args: &[Expr],
        vars: Vec<Expr>,
        rows: Vec<Row>,
        goal: Expr,
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        for required in [
            "Eq",
            "Eq.refl",
            "Eq.ndrec",
            "Eq.ndrec_symm",
            "HEq",
            "HEq.refl",
            "eq_of_heq",
            "congrArg",
            "False",
            "False.elim",
            "True",
            "True.intro",
        ] {
            if !self.txn.env.contains(&name(required)) {
                return Ok(None);
            }
        }
        let cases_on = Name::str(family.clone(), "casesOn");
        let Some(ConstantInfo::Defn(cases)) = self.txn.env.find(&cases_on).cloned() else {
            return Ok(None);
        };
        if !self.is_auxiliary_recursor(&cases_on)? {
            return Ok(None);
        }
        let num_params = inductive.num_params as usize;
        let num_indices = inductive.num_indices as usize;
        // Collect linear FVar index parameters embedded inside `index_args`.
        let mut index_param_ids: Vec<FVarId> = Vec::new();
        let mut index_param_cols: Vec<usize> = Vec::new();
        for idx_arg in index_args {
            if !self.collect_index_expr_vars(
                idx_arg,
                col,
                variable,
                &vars,
                &rows,
                &mut index_param_ids,
                &mut index_param_cols,
            )? {
                return Ok(None);
            }
        }
        // Index parameters must be mutually non-dependent and precede `variable`.
        let mut index_param_info: Vec<(FVarId, Expr, Level)> =
            Vec::with_capacity(index_param_ids.len());
        for id in &index_param_ids {
            let Some(raw_ty) = self.txn.lctx.find(id).map(|d| d.type_.clone()) else {
                return Ok(None);
            };
            let ty = self.instantiate(&raw_ty)?;
            if index_param_ids.iter().any(|other| mentions(&ty, other)) || mentions(&ty, variable) {
                return Ok(None);
            }
            let Some(u) = self.sort_level_of_type(&ty)? else {
                return Ok(None);
            };
            index_param_info.push((id.clone(), ty, u));
        }
        // Extract non-dependent index binder types `T_0, ..., T_{k-1}` from `inductive.base.type_`.
        let mut fam_ty = self.instantiate_params(
            &inductive.base.type_,
            &inductive.base.level_params,
            family_levels,
        )?;
        for arg in params {
            if !matches!(fam_ty.node(), ExprNode::ForallE { .. }) {
                fam_ty = self.whnf(&fam_ty)?;
            }
            let ExprNode::ForallE { body, .. } = fam_ty.node() else {
                return Ok(None);
            };
            fam_ty = self.substitute(body, arg)?;
        }
        let mut index_types: Vec<(Name, Expr, Level)> = Vec::with_capacity(num_indices);
        for _ in 0..num_indices {
            if !matches!(fam_ty.node(), ExprNode::ForallE { .. }) {
                fam_ty = self.whnf(&fam_ty)?;
            }
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                ..
            } = fam_ty.node()
            else {
                return Ok(None);
            };
            if binder_type.has_loose_bvars() {
                return Ok(None);
            }
            let (b_name, b_ty, body) = (binder_name.clone(), binder_type.clone(), body.clone());
            let Some(u) = self.sort_level_of_type(&b_ty)? else {
                return Ok(None);
            };
            let dummy = FVarId(self.fresh_name()?);
            fam_ty = self.substitute(&body, &Expr::fvar(dummy.clone()))?;
            if mentions(&fam_ty, &dummy) {
                // Dependent index telescope: outside this non-dependent Eq/HEq lane.
                return Ok(None);
            }
            index_types.push((b_name, b_ty, u));
        }
        let Some(u_x) = self.sort_level_of_type(variable_type)? else {
            return Ok(None);
        };
        let mut elim_targets = index_param_ids.clone();
        elim_targets.push(variable.clone());
        let Some((dep_decls, elim_level)) =
            self.collect_dependent_locals_for(plan, &elim_targets)?
        else {
            return Ok(None);
        };
        let dep_ids: Vec<FVarId> = dep_decls.iter().map(|d| d.id.clone()).collect();
        for target_id in &elim_targets {
            let Some(raw_ty) = self.txn.lctx.find(target_id).map(|d| d.type_.clone()) else {
                return Ok(None);
            };
            let ty = self.instantiate(&raw_ty)?;
            if dep_ids.iter().any(|dep_id| mentions(&ty, dep_id)) {
                return Ok(None);
            }
        }
        let mut cases_levels = Vec::new();
        if cases.base.level_params.len() == family_levels.len() + 1 {
            cases_levels.push(elim_level.clone());
        } else if cases.base.level_params.len() != family_levels.len()
            || !matches!(elim_level.view(), LevelView::Zero)
        {
            return Ok(None);
        }
        cases_levels.extend(family_levels.iter().cloned());
        let generalized_goal = self.close_over(&dep_ids, goal.clone(), Binder::Pi)?;

        // Build `casesOn` motive:
        // `fun (a_0 : T_0) ... (x_fresh : I params a_0 ...) => Eq idx_0 a_0 → ... → HEq x x_fresh → generalized_goal`.
        let motive_checkpoint = self.txn.lctx.len();
        let mut fresh_a_ids: Vec<FVarId> = Vec::with_capacity(num_indices);
        for (b_name, b_ty, _) in &index_types {
            let a_id = FVarId(self.fresh_name()?);
            self.txn.lctx.add_param(
                a_id.clone(),
                b_name.clone(),
                b_ty.clone(),
                BinderInfo::Default,
            );
            fresh_a_ids.push(a_id);
        }
        let mut fresh_x_ty = Expr::const_(family.clone(), family_levels.to_vec());
        for arg in params {
            fresh_x_ty = Expr::app(fresh_x_ty, arg.clone());
        }
        for a_id in &fresh_a_ids {
            fresh_x_ty = Expr::app(fresh_x_ty, Expr::fvar(a_id.clone()));
        }
        let fresh_x_id = FVarId(self.fresh_name()?);
        self.txn.lctx.add_param(
            fresh_x_id.clone(),
            name("x"),
            fresh_x_ty.clone(),
            BinderInfo::Default,
        );
        let heq_x_fresh = app(
            constant("HEq", vec![u_x.clone()]),
            [
                variable_type.clone(),
                Expr::fvar(variable.clone()),
                fresh_x_ty,
                Expr::fvar(fresh_x_id.clone()),
            ],
        );
        let mut cases_motive_body = Expr::forall_e(
            Name::anonymous(),
            heq_x_fresh,
            generalized_goal.clone(),
            BinderInfo::Default,
        );
        for ((idx_arg, (_, b_ty, u_j)), a_id) in
            index_args.iter().zip(&index_types).zip(&fresh_a_ids).rev()
        {
            let eq_j = app(
                constant("Eq", vec![u_j.clone()]),
                [b_ty.clone(), idx_arg.clone(), Expr::fvar(a_id.clone())],
            );
            cases_motive_body = Expr::forall_e(
                Name::anonymous(),
                eq_j,
                cases_motive_body,
                BinderInfo::Default,
            );
        }
        let mut motive_locals = fresh_a_ids;
        motive_locals.push(fresh_x_id);
        let cases_motive = self.close_over(&motive_locals, cases_motive_body, Binder::Lam)?;
        self.txn.lctx.truncate(motive_checkpoint);

        let mut application = Expr::const_(cases_on, cases_levels);
        for arg in params {
            application = Expr::app(application, arg.clone());
        }
        application = Expr::app(application, cases_motive);
        for idx_arg in index_args {
            application = Expr::app(application, idx_arg.clone());
        }
        application = Expr::app(application, Expr::fvar(variable.clone()));

        let kept_cols: Vec<usize> = (0..vars.len())
            .filter(|c| *c != col && !index_param_cols.contains(c))
            .collect();
        let transport_level = Level::imax(u_x.clone(), elim_level.clone())
            .map_err(|_| failure(SourceInferenceError::Scope))?
            .normalize();

        for constructor_name in &inductive.ctors {
            let Some(ConstantInfo::Ctor(constructor)) =
                self.txn.env.find(constructor_name).cloned()
            else {
                return Ok(None);
            };
            let checkpoint = self.txn.lctx.len();
            let mut type_ = self.instantiate_params(
                &constructor.base.type_,
                &constructor.base.level_params,
                family_levels,
            )?;
            for arg in params {
                let ExprNode::ForallE { body, .. } = type_.node() else {
                    self.txn.lctx.truncate(checkpoint);
                    return Ok(None);
                };
                type_ = self.substitute(body, arg)?;
            }
            let mut fields = Vec::new();
            for _ in 0..constructor.num_fields {
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    ..
                } = type_.node()
                else {
                    self.txn.lctx.truncate(checkpoint);
                    return Ok(None);
                };
                let (binder_name, binder_type, body) =
                    (binder_name.clone(), binder_type.clone(), body.clone());
                let id = FVarId(self.fresh_name()?);
                self.txn
                    .lctx
                    .add_param(id.clone(), binder_name, binder_type, BinderInfo::Default);
                type_ = self.substitute(&body, &Expr::fvar(id.clone()))?;
                fields.push(id);
            }
            let ctor_result = self.whnf(&type_)?;
            let (_, ctor_args) = spine(&ctor_result);
            if ctor_args.len() != num_params + num_indices {
                self.txn.lctx.truncate(checkpoint);
                return Ok(None);
            }
            let ctor_indices: Vec<Expr> = ctor_args[num_params..].to_vec();
            let mut ctor_val = Expr::const_(constructor_name.clone(), family_levels.to_vec());
            for arg in params {
                ctor_val = Expr::app(ctor_val, arg.clone());
            }
            for field in &fields {
                ctor_val = Expr::app(ctor_val, Expr::fvar(field.clone()));
            }
            let mut eq_hyps: Vec<FVarId> = Vec::with_capacity(num_indices);
            let mut initial_eqs = Vec::with_capacity(num_indices);
            for (j, ((idx_arg, ctor_idx), (_, b_ty, u_j))) in index_args
                .iter()
                .zip(&ctor_indices)
                .zip(&index_types)
                .enumerate()
            {
                let h_id = FVarId(self.fresh_name()?);
                let eq_ty = app(
                    constant("Eq", vec![u_j.clone()]),
                    [b_ty.clone(), idx_arg.clone(), ctor_idx.clone()],
                );
                self.txn.lctx.add_param(
                    h_id.clone(),
                    Name::from_components([format!("h_eq_{j}").as_str()]),
                    eq_ty,
                    BinderInfo::Default,
                );
                eq_hyps.push(h_id.clone());
                initial_eqs.push((
                    idx_arg.clone(),
                    ctor_idx.clone(),
                    b_ty.clone(),
                    u_j.clone(),
                    Expr::fvar(h_id),
                ));
            }
            let h_heq_id = FVarId(self.fresh_name()?);
            let heq_ty = app(
                constant("HEq", vec![u_x.clone()]),
                [
                    variable_type.clone(),
                    Expr::fvar(variable.clone()),
                    ctor_result.clone(),
                    ctor_val.clone(),
                ],
            );
            self.txn
                .lctx
                .add_param(h_heq_id.clone(), name("h_heq"), heq_ty, BinderInfo::Default);

            let solve_result = self.solve_index_equalities(&index_param_ids, &fields, initial_eqs);
            let branch_term = match solve_result {
                Ok(Some(IndexSolve::Impossible(proof_false))) => app(
                    constant("False.elim", vec![elim_level.clone()]),
                    [generalized_goal.clone(), proof_false],
                ),
                Ok(Some(IndexSolve::Solved {
                    params: solved_map,
                    fields: solved_fields,
                })) => {
                    let mut ordered_solved: Vec<(FVarId, Expr, Expr, Level, Expr)> =
                        Vec::with_capacity(index_param_info.len());
                    for (p_id, p_ty, p_u) in &index_param_info {
                        let Some((_, val, proof)) = solved_map.iter().find(|(id, _, _)| id == p_id)
                        else {
                            self.txn.lctx.truncate(checkpoint);
                            return Ok(None);
                        };
                        ordered_solved.push((
                            p_id.clone(),
                            val.clone(),
                            p_ty.clone(),
                            p_u.clone(),
                            proof.clone(),
                        ));
                    }
                    if !solved_fields.is_empty() {
                        if !ordered_solved.is_empty() {
                            self.txn.lctx.truncate(checkpoint);
                            return Ok(None);
                        }
                        let Some(term) = self.compile_indexed_branch_with_solved_fields(
                            plan,
                            col,
                            variable,
                            variable_type,
                            &u_x,
                            &elim_level,
                            &generalized_goal,
                            constructor_name,
                            &fields,
                            &ctor_result,
                            &ctor_val,
                            &h_heq_id,
                            &solved_fields,
                            &dep_decls,
                            &kept_cols,
                            &vars,
                            &rows,
                            &goal,
                            depth,
                        )?
                        else {
                            self.txn.lctx.truncate(checkpoint);
                            return Ok(None);
                        };
                        term
                    } else {
                        let mut branch_subs: Vec<(FVarId, Expr)> =
                            Vec::with_capacity(ordered_solved.len() + 1);
                        for (p_id, p_val, _, _, _) in &ordered_solved {
                            branch_subs.push((p_id.clone(), p_val.clone()));
                        }
                        branch_subs.push((variable.clone(), ctor_val.clone()));
                        let fresh_deps =
                            self.reintroduce_dependent_locals_multi(&dep_decls, &branch_subs)?;
                        let mut selected = Vec::new();
                        for row in &rows {
                            let mut patterns = match &row.patterns[col] {
                                Pattern::Constructor { name, fields }
                                    if name == constructor_name =>
                                {
                                    fields.clone()
                                }
                                Pattern::Constructor { .. } => continue,
                                Pattern::Variable(_) => {
                                    vec![Pattern::Variable(None); constructor.num_fields as usize]
                                }
                                Pattern::Value { .. } | Pattern::Inaccessible(_) => {
                                    self.txn.lctx.truncate(checkpoint);
                                    return Ok(None);
                                }
                            };
                            for &kept in &kept_cols {
                                patterns.push(row.patterns[kept].clone());
                            }
                            let mut assigned = Vec::new();
                            for (id, assignment) in &row.assigned {
                                assigned.push((
                                    id.clone(),
                                    substitute_branch_expr_multi(
                                        assignment,
                                        &branch_subs,
                                        &dep_decls,
                                        &fresh_deps,
                                    )?,
                                ));
                            }
                            if let Pattern::Variable(Some(id)) = &row.patterns[col]
                                && !assigned.iter().any(|(existing, _)| existing == id)
                            {
                                assigned.push((id.clone(), ctor_val.clone()));
                            }
                            let arm = &plan.arms[row.arm];
                            for (&idx_col, (_, p_val, _, _, _)) in
                                index_param_cols.iter().zip(&ordered_solved)
                            {
                                match &row.patterns[idx_col] {
                                    Pattern::Inaccessible(expr) => {
                                        if let ExprNode::FVar { id } = expr.node()
                                            && arm.fields.iter().any(|field| field.id == *id)
                                            && !assigned.iter().any(|(existing, _)| existing == id)
                                        {
                                            assigned.push((id.clone(), p_val.clone()));
                                        }
                                    }
                                    Pattern::Variable(Some(id))
                                        if !assigned.iter().any(|(existing, _)| existing == id) =>
                                    {
                                        assigned.push((id.clone(), p_val.clone()));
                                    }
                                    _ => {}
                                }
                            }
                            selected.push(Row {
                                arm: row.arm,
                                patterns,
                                assigned,
                            });
                        }
                        let mut next_vars: Vec<Expr> =
                            fields.iter().cloned().map(Expr::fvar).collect();
                        for &kept in &kept_cols {
                            next_vars.push(substitute_branch_expr_multi(
                                &vars[kept],
                                &branch_subs,
                                &dep_decls,
                                &fresh_deps,
                            )?);
                        }
                        let branch_goal = substitute_branch_expr_multi(
                            &goal,
                            &branch_subs,
                            &dep_decls,
                            &fresh_deps,
                        )?;
                        let body =
                            match self.compile_match(plan, next_vars, selected, branch_goal, depth)
                            {
                                Ok(Some(body)) => body,
                                Ok(None) => {
                                    self.txn.lctx.truncate(checkpoint);
                                    return Ok(None);
                                }
                                Err(err) => {
                                    self.txn.lctx.truncate(checkpoint);
                                    return Err(err);
                                }
                            };
                        let branch_fn = self.close_over(&fresh_deps, body, Binder::Lam)?;

                        // Transport `branch_fn : generalized_goal[p := val, variable := ctor_val]`
                        // back to `generalized_goal` via `eq_of_heq` + chained `Eq.ndrec_symm`.
                        let mut goal_at_base = generalized_goal.clone();
                        let mut xs_ty_base = variable_type.clone();
                        for (p_id, p_val, _, _, _) in &ordered_solved {
                            goal_at_base = replace(&goal_at_base, p_id, p_val)?;
                            xs_ty_base = replace(&xs_ty_base, p_id, p_val)?;
                        }
                        let xs_b = FVarId(self.fresh_name()?);
                        let h_heq_b = FVarId(self.fresh_name()?);
                        let eq_x = app(
                            constant("eq_of_heq", vec![u_x.clone()]),
                            [
                                ctor_result.clone(),
                                Expr::fvar(xs_b.clone()),
                                ctor_val.clone(),
                                Expr::fvar(h_heq_b.clone()),
                            ],
                        );
                        let xs_motive = Expr::lam(
                            name("x"),
                            ctor_result.clone(),
                            goal_at_base
                                .abstract_fvar(variable, 0)
                                .map_err(|_| failure(SourceInferenceError::Scope))?,
                            BinderInfo::Default,
                        );
                        let base_body = app(
                            constant("Eq.ndrec_symm", vec![elim_level.clone(), u_x.clone()]),
                            [
                                ctor_result.clone(),
                                ctor_val.clone(),
                                xs_motive,
                                branch_fn,
                                Expr::fvar(xs_b.clone()),
                                eq_x,
                            ],
                        );
                        if ordered_solved.is_empty() {
                            let base_body =
                                replace(&base_body, &xs_b, &Expr::fvar(variable.clone()))?;
                            replace(&base_body, &h_heq_b, &Expr::fvar(h_heq_id.clone()))?
                        } else {
                            let base_heq_ty = app(
                                constant("HEq", vec![u_x.clone()]),
                                [
                                    xs_ty_base.clone(),
                                    Expr::fvar(xs_b.clone()),
                                    ctor_result.clone(),
                                    ctor_val.clone(),
                                ],
                            );
                            let mut cur_term = Expr::lam(
                                name("x"),
                                xs_ty_base,
                                Expr::lam(
                                    name("h"),
                                    base_heq_ty,
                                    base_body
                                        .abstract_fvar(&h_heq_b, 0)
                                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                                    BinderInfo::Default,
                                )
                                .abstract_fvar(&xs_b, 0)
                                .map_err(|_| failure(SourceInferenceError::Scope))?,
                                BinderInfo::Default,
                            );
                            for i in (0..ordered_solved.len()).rev() {
                                let (ref p_id, ref p_val, ref p_ty, ref p_u, ref h_p) =
                                    ordered_solved[i];
                                let p_fresh = FVarId(self.fresh_name()?);
                                let xs_m = FVarId(self.fresh_name()?);
                                let mut xs_ty_i = variable_type.clone();
                                let mut goal_i = generalized_goal.clone();
                                for (prev_id, prev_val, _, _, _) in &ordered_solved[..i] {
                                    xs_ty_i = replace(&xs_ty_i, prev_id, prev_val)?;
                                    goal_i = replace(&goal_i, prev_id, prev_val)?;
                                }
                                xs_ty_i = replace(&xs_ty_i, p_id, &Expr::fvar(p_fresh.clone()))?;
                                goal_i = replace(&goal_i, p_id, &Expr::fvar(p_fresh.clone()))?;
                                goal_i = replace(&goal_i, variable, &Expr::fvar(xs_m.clone()))?;
                                let heq_m = app(
                                    constant("HEq", vec![u_x.clone()]),
                                    [
                                        xs_ty_i.clone(),
                                        Expr::fvar(xs_m.clone()),
                                        ctor_result.clone(),
                                        ctor_val.clone(),
                                    ],
                                );
                                let inner_pi = Expr::forall_e(
                                    name("x"),
                                    xs_ty_i,
                                    Expr::forall_e(
                                        Name::anonymous(),
                                        heq_m,
                                        goal_i,
                                        BinderInfo::Default,
                                    )
                                    .abstract_fvar(&xs_m, 0)
                                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                                    BinderInfo::Default,
                                );
                                let step_motive = Expr::lam(
                                    name("p"),
                                    p_ty.clone(),
                                    inner_pi
                                        .abstract_fvar(&p_fresh, 0)
                                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                                    BinderInfo::Default,
                                );
                                cur_term = app(
                                    constant(
                                        "Eq.ndrec_symm",
                                        vec![transport_level.clone(), p_u.clone()],
                                    ),
                                    [
                                        p_ty.clone(),
                                        p_val.clone(),
                                        step_motive,
                                        cur_term,
                                        Expr::fvar(p_id.clone()),
                                        h_p.clone(),
                                    ],
                                );
                            }
                            app(
                                cur_term,
                                [Expr::fvar(variable.clone()), Expr::fvar(h_heq_id.clone())],
                            )
                        }
                    }
                }
                Ok(None) => {
                    self.txn.lctx.truncate(checkpoint);
                    return Ok(None);
                }
                Err(err) => {
                    self.txn.lctx.truncate(checkpoint);
                    return Err(err);
                }
            };

            let mut minor_locals = fields;
            minor_locals.extend(eq_hyps);
            minor_locals.push(h_heq_id);
            let minor = self.close_over(&minor_locals, branch_term, Binder::Lam)?;
            self.txn.lctx.truncate(checkpoint);
            application = Expr::app(application, minor);
        }

        for (idx_arg, (_, b_ty, u_j)) in index_args.iter().zip(&index_types) {
            application = Expr::app(
                application,
                app(
                    constant("Eq.refl", vec![u_j.clone()]),
                    [b_ty.clone(), idx_arg.clone()],
                ),
            );
        }
        application = Expr::app(
            application,
            app(
                constant("HEq.refl", vec![u_x]),
                [variable_type.clone(), Expr::fvar(variable.clone())],
            ),
        );
        for dep_id in &dep_ids {
            application = Expr::app(application, Expr::fvar(dep_id.clone()));
        }
        Ok(Some(application))
    }

    pub(in crate::source) fn sort_level_of_type(
        &mut self,
        ty: &Expr,
    ) -> Result<Option<Level>, NatDefinitionElabError> {
        let Some(sort) = self.known_type(ty)? else {
            return Ok(None);
        };
        let sort = self.whnf(&sort)?;
        let ExprNode::Sort { level } = sort.node() else {
            return Ok(None);
        };
        Ok(Some(self.instantiate_level(level)?))
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_index_expr_vars(
        &mut self,
        expr: &Expr,
        owner_col: usize,
        variable: &FVarId,
        vars: &[Expr],
        rows: &[Row],
        ids: &mut Vec<FVarId>,
        cols: &mut Vec<usize>,
    ) -> Result<bool, NatDefinitionElabError> {
        self.tick()?;
        if let ExprNode::FVar { id } = expr.node() {
            if id == variable || ids.contains(id) {
                return Ok(false);
            }
            if self.txn.lctx.find(id).is_none() {
                return Ok(false);
            }
            let Some(idx_col) = vars.iter().enumerate().position(|(c, v)| {
                c != owner_col && matches!(v.node(), ExprNode::FVar { id: v_id } if v_id == id)
            }) else {
                // An already-bound ambient local (e.g. a field introduced by splitting an
                // earlier shared-index discriminant) acts as a fixed index value that can
                // solve constructor fields via `Eq.ndrec`.
                return Ok(true);
            };
            if !rows.iter().all(|row| {
                matches!(
                    row.patterns[idx_col],
                    Pattern::Inaccessible(_) | Pattern::Variable(_)
                )
            }) {
                return Ok(false);
            }
            ids.push(id.clone());
            cols.push(idx_col);
            return Ok(true);
        }
        if closed_nat_index(&self.txn.env, expr).is_some() {
            return Ok(true);
        }
        let ctor_app = match non_indexed_ctor_app(&self.txn.env, expr) {
            Some(app) => app,
            None => {
                let reduced = self.whnf(expr)?;
                if reduced == *expr {
                    return Ok(false);
                }
                if let ExprNode::FVar { .. } = reduced.node() {
                    return self.collect_index_expr_vars(
                        &reduced, owner_col, variable, vars, rows, ids, cols,
                    );
                }
                let Some(app) = non_indexed_ctor_app(&self.txn.env, &reduced) else {
                    return Ok(false);
                };
                app
            }
        };
        for param in &ctor_app.params {
            if vars
                .iter()
                .any(|v| matches!(v.node(), ExprNode::FVar { id } if mentions(param, id)))
            {
                return Ok(false);
            }
        }
        for field in &ctor_app.fields {
            if !self.collect_index_expr_vars(field, owner_col, variable, vars, rows, ids, cols)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    #[allow(clippy::too_many_arguments)]
    fn compile_indexed_branch_with_solved_fields(
        &mut self,
        plan: &Plan<'_>,
        col: usize,
        variable: &FVarId,
        variable_type: &Expr,
        u_x: &Level,
        elim_level: &Level,
        generalized_goal: &Expr,
        constructor_name: &Name,
        fields: &[FVarId],
        ctor_result: &Expr,
        ctor_val: &Expr,
        h_heq_id: &FVarId,
        solved_fields: &[(FVarId, Expr, Expr)],
        dep_decls: &[LocalDecl],
        kept_cols: &[usize],
        vars: &[Expr],
        rows: &[Row],
        goal: &Expr,
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        // Order solved fields by their position in `fields` and check non-dependence.
        let mut solved_info: Vec<(usize, FVarId, Expr, Expr, Level, Expr)> =
            Vec::with_capacity(solved_fields.len());
        let mut unsolved_info: Vec<(usize, LocalDecl)> = Vec::new();
        for (pos, fid) in fields.iter().enumerate() {
            let Some(decl) = self.txn.lctx.find(fid).cloned() else {
                return Ok(None);
            };
            if let Some((_, val, proof)) = solved_fields.iter().find(|(id, _, _)| id == fid) {
                let ty = self.instantiate(&decl.type_)?;
                if fields.iter().any(|other| mentions(&ty, other)) {
                    return Ok(None);
                }
                let Some(u_f) = self.sort_level_of_type(&ty)? else {
                    return Ok(None);
                };
                solved_info.push((pos, fid.clone(), val.clone(), ty, u_f, proof.clone()));
            } else {
                unsolved_info.push((pos, decl));
            }
        }
        if solved_info.len() != solved_fields.len() {
            return Ok(None);
        }
        // Introduce fresh unsolved fields at the substituted index values so nested
        // indexed matches see concrete types (e.g. `tail : Vec Nat 1`, `rest : Vec Nat 0`).
        let sub_checkpoint = self.txn.lctx.len();
        let mut all_subs: Vec<(FVarId, Expr)> = solved_info
            .iter()
            .map(|(_, fid, val, _, _, _)| (fid.clone(), val.clone()))
            .collect();
        let mut fresh_unsolved: Vec<FVarId> = Vec::with_capacity(unsolved_info.len());
        for (_, decl) in &unsolved_info {
            let mut ty = self.instantiate(&decl.type_)?;
            for (from, to) in &all_subs {
                ty = replace(&ty, from, to)?;
            }
            let fresh_id = FVarId(self.fresh_name()?);
            self.txn.lctx.add_param(
                fresh_id.clone(),
                decl.user_name.clone(),
                ty,
                decl.binder_info,
            );
            all_subs.push((decl.id.clone(), Expr::fvar(fresh_id.clone())));
            fresh_unsolved.push(fresh_id);
        }
        let mut ctor_val_sub = ctor_val.clone();
        let mut ctor_result_sub = ctor_result.clone();
        for (from, to) in &all_subs {
            ctor_val_sub = replace(&ctor_val_sub, from, to)?;
            ctor_result_sub = replace(&ctor_result_sub, from, to)?;
        }
        let branch_subs = vec![(variable.clone(), ctor_val_sub.clone())];
        let fresh_deps = self.reintroduce_dependent_locals_multi(dep_decls, &branch_subs)?;
        let mut selected = Vec::new();
        for row in rows {
            let mut assigned = Vec::new();
            for (id, assignment) in &row.assigned {
                assigned.push((
                    id.clone(),
                    substitute_branch_expr_multi(assignment, &branch_subs, dep_decls, &fresh_deps)?,
                ));
            }
            let mut patterns = Vec::with_capacity(unsolved_info.len() + kept_cols.len());
            match &row.patterns[col] {
                Pattern::Constructor {
                    name,
                    fields: pat_fields,
                } if name == constructor_name => {
                    if pat_fields.len() != fields.len() {
                        self.txn.lctx.truncate(sub_checkpoint);
                        return Ok(None);
                    }
                    let mut row_matches = true;
                    for (pos, pat) in pat_fields.iter().enumerate() {
                        if let Some((_, _, val, _, _, _)) =
                            solved_info.iter().find(|(p, ..)| *p == pos)
                        {
                            if !match_ground_pattern(&self.txn.env, pat, val, &mut assigned) {
                                row_matches = false;
                                break;
                            }
                        } else {
                            patterns.push(pat.clone());
                        }
                    }
                    if !row_matches {
                        continue;
                    }
                }
                Pattern::Constructor { .. } => continue,
                Pattern::Variable(_) => {
                    for _ in 0..unsolved_info.len() {
                        patterns.push(Pattern::Variable(None));
                    }
                }
                Pattern::Value { .. } | Pattern::Inaccessible(_) => {
                    self.txn.lctx.truncate(sub_checkpoint);
                    return Ok(None);
                }
            }
            for &kept in kept_cols {
                patterns.push(row.patterns[kept].clone());
            }
            if let Pattern::Variable(Some(id)) = &row.patterns[col]
                && !assigned.iter().any(|(existing, _)| existing == id)
            {
                assigned.push((id.clone(), ctor_val_sub.clone()));
            }
            selected.push(Row {
                arm: row.arm,
                patterns,
                assigned,
            });
        }
        let mut next_vars: Vec<Expr> = fresh_unsolved.iter().cloned().map(Expr::fvar).collect();
        for &kept in kept_cols {
            next_vars.push(substitute_branch_expr_multi(
                &vars[kept],
                &branch_subs,
                dep_decls,
                &fresh_deps,
            )?);
        }
        let branch_goal = substitute_branch_expr_multi(goal, &branch_subs, dep_decls, &fresh_deps)?;
        let body = match self.compile_match(plan, next_vars, selected, branch_goal, depth) {
            Ok(Some(body)) => body,
            Ok(None) => {
                self.txn.lctx.truncate(sub_checkpoint);
                return Ok(None);
            }
            Err(err) => {
                self.txn.lctx.truncate(sub_checkpoint);
                return Err(err);
            }
        };
        let branch_fn = self.close_over(&fresh_deps, body, Binder::Lam)?;
        let h_heq_sub = FVarId(self.fresh_name()?);
        let heq_sub_ty = app(
            constant("HEq", vec![u_x.clone()]),
            [
                variable_type.clone(),
                Expr::fvar(variable.clone()),
                ctor_result_sub.clone(),
                ctor_val_sub.clone(),
            ],
        );
        self.txn.lctx.add_param(
            h_heq_sub.clone(),
            name("h"),
            heq_sub_ty,
            BinderInfo::Default,
        );
        let eq_x = app(
            constant("eq_of_heq", vec![u_x.clone()]),
            [
                ctor_result_sub.clone(),
                Expr::fvar(variable.clone()),
                ctor_val_sub.clone(),
                Expr::fvar(h_heq_sub.clone()),
            ],
        );
        let xs_motive = Expr::lam(
            name("x"),
            ctor_result_sub.clone(),
            generalized_goal
                .abstract_fvar(variable, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        );
        let base_body = app(
            constant("Eq.ndrec_symm", vec![elim_level.clone(), u_x.clone()]),
            [
                ctor_result_sub,
                ctor_val_sub,
                xs_motive,
                branch_fn,
                Expr::fvar(variable.clone()),
                eq_x,
            ],
        );
        let mut lam_binders = fresh_unsolved;
        lam_binders.push(h_heq_sub);
        let mut cur_term = self.close_over(&lam_binders, base_body, Binder::Lam)?;
        self.txn.lctx.truncate(sub_checkpoint);

        // Transport `cur_term` from `(f_i := val_i)` back to ambient `f_i` via `Eq.ndrec`.
        for i in (0..solved_info.len()).rev() {
            let (_, ref f_id, ref f_val, ref f_ty, ref f_u, ref f_proof) = solved_info[i];
            let step_checkpoint = self.txn.lctx.len();
            let z_id = FVarId(self.fresh_name()?);
            self.txn
                .lctx
                .add_param(z_id.clone(), name("z"), f_ty.clone(), BinderInfo::Default);
            let mut step_subs: Vec<(FVarId, Expr)> = solved_info[..i]
                .iter()
                .map(|(_, id, val, _, _, _)| (id.clone(), val.clone()))
                .collect();
            step_subs.push((f_id.clone(), Expr::fvar(z_id.clone())));
            let mut step_unsolved = Vec::with_capacity(unsolved_info.len());
            let mut step_levels = Vec::with_capacity(unsolved_info.len());
            for (_, decl) in &unsolved_info {
                let mut ty = self.instantiate(&decl.type_)?;
                for (from, to) in &step_subs {
                    ty = replace(&ty, from, to)?;
                }
                let Some(u_u) = self.sort_level_of_type(&ty)? else {
                    self.txn.lctx.truncate(step_checkpoint);
                    return Ok(None);
                };
                let u_id = FVarId(self.fresh_name()?);
                self.txn
                    .lctx
                    .add_param(u_id.clone(), decl.user_name.clone(), ty, decl.binder_info);
                step_subs.push((decl.id.clone(), Expr::fvar(u_id.clone())));
                step_unsolved.push(u_id);
                step_levels.push(u_u);
            }
            let mut cr_i = ctor_result.clone();
            let mut cv_i = ctor_val.clone();
            for (from, to) in &step_subs {
                cr_i = replace(&cr_i, from, to)?;
                cv_i = replace(&cv_i, from, to)?;
            }
            let heq_i = app(
                constant("HEq", vec![u_x.clone()]),
                [
                    variable_type.clone(),
                    Expr::fvar(variable.clone()),
                    cr_i,
                    cv_i,
                ],
            );
            let inner_pi = Expr::forall_e(
                Name::anonymous(),
                heq_i,
                generalized_goal.clone(),
                BinderInfo::Default,
            );
            let pi_i = self.close_over(&step_unsolved, inner_pi, Binder::Pi)?;
            self.txn.lctx.truncate(step_checkpoint);
            let mut pi_level = elim_level.clone();
            for u_u in step_levels.into_iter().rev() {
                pi_level = Level::imax(u_u, pi_level)
                    .map_err(|_| failure(SourceInferenceError::Scope))?
                    .normalize();
            }
            let motive_i = Expr::lam(
                name("z"),
                f_ty.clone(),
                pi_i.abstract_fvar(&z_id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
            cur_term = app(
                constant("Eq.ndrec", vec![pi_level, f_u.clone()]),
                [
                    f_ty.clone(),
                    f_val.clone(),
                    motive_i,
                    cur_term,
                    Expr::fvar(f_id.clone()),
                    f_proof.clone(),
                ],
            );
        }
        for (_, decl) in &unsolved_info {
            cur_term = Expr::app(cur_term, Expr::fvar(decl.id.clone()));
        }
        cur_term = Expr::app(cur_term, Expr::fvar(h_heq_id.clone()));
        Ok(Some(cur_term))
    }

    /// Solve structural equalities `lhs_j = rhs_j` between discriminant index patterns
    /// and constructor index expressions, either refuting an impossible constructor clash
    /// with a checked proof of `False` or returning checked `p = val` / `val = f` proofs
    /// for embedded index parameters `p` and constructor fields `f`.
    fn solve_index_equalities(
        &mut self,
        index_param_ids: &[FVarId],
        ctor_field_ids: &[FVarId],
        initial: Vec<(Expr, Expr, Expr, Level, Expr)>,
    ) -> Result<Option<IndexSolve>, NatDefinitionElabError> {
        let mut queue: std::collections::VecDeque<(Expr, Expr, Expr, Level, Expr)> = initial.into();
        let mut solved_params: Vec<(FVarId, Expr, Expr)> = Vec::new();
        let mut solved_fields: Vec<(FVarId, Expr, Expr)> = Vec::new();
        while let Some((lhs, rhs, ty, u_ty, proof)) = queue.pop_front() {
            self.tick()?;
            if let ExprNode::FVar { id } = lhs.node()
                && index_param_ids.contains(id)
            {
                if solved_params.iter().any(|(existing, _, _)| existing == id) {
                    return Ok(None);
                }
                solved_params.push((id.clone(), rhs, proof));
                continue;
            }
            if let ExprNode::FVar { id } = rhs.node()
                && ctor_field_ids.contains(id)
                && !index_param_ids.iter().any(|p| mentions(&lhs, p))
            {
                if ctor_field_ids.iter().any(|f| mentions(&lhs, f))
                    || solved_fields.iter().any(|(existing, _, _)| existing == id)
                {
                    return Ok(None);
                }
                solved_fields.push((id.clone(), lhs, proof));
                continue;
            }
            if lhs == rhs
                && !index_param_ids.iter().any(|p| mentions(&lhs, p))
                && !ctor_field_ids.iter().any(|f| mentions(&rhs, f))
            {
                continue;
            }
            let c1 = match non_indexed_ctor_app(&self.txn.env, &lhs) {
                Some(app) => app,
                None => {
                    let reduced = self.whnf(&lhs)?;
                    if let ExprNode::FVar { id } = reduced.node()
                        && index_param_ids.contains(id)
                    {
                        if solved_params.iter().any(|(existing, _, _)| existing == id) {
                            return Ok(None);
                        }
                        solved_params.push((id.clone(), rhs, proof));
                        continue;
                    }
                    let Some(app) = non_indexed_ctor_app(&self.txn.env, &reduced) else {
                        return Ok(None);
                    };
                    app
                }
            };
            let c2 = match non_indexed_ctor_app(&self.txn.env, &rhs) {
                Some(app) => app,
                None => {
                    let reduced = self.whnf(&rhs)?;
                    if let ExprNode::FVar { id } = reduced.node()
                        && ctor_field_ids.contains(id)
                    {
                        if index_param_ids.iter().any(|p| mentions(&lhs, p))
                            || ctor_field_ids.iter().any(|f| mentions(&lhs, f))
                            || solved_fields.iter().any(|(existing, _, _)| existing == id)
                        {
                            return Ok(None);
                        }
                        solved_fields.push((id.clone(), lhs, proof));
                        continue;
                    }
                    let Some(app) = non_indexed_ctor_app(&self.txn.env, &reduced) else {
                        return Ok(None);
                    };
                    app
                }
            };
            if c1.inductive.base.name != c2.inductive.base.name {
                return Ok(None);
            }
            let j_cases_on = Name::str(c1.inductive.base.name.clone(), "casesOn");
            let Some(ConstantInfo::Defn(j_cases)) = self.txn.env.find(&j_cases_on).cloned() else {
                return Ok(None);
            };
            if !self.is_auxiliary_recursor(&j_cases_on)? {
                return Ok(None);
            }
            if c1.ctor.base.name != c2.ctor.base.name {
                // Impossible branch: discriminate `c1` (`True`) from all other constructors (`False`).
                if j_cases.base.level_params.len() != c1.levels.len() + 1 {
                    return Ok(None);
                }
                let one = Level::zero()
                    .succ()
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                let mut cases_levels = vec![one];
                cases_levels.extend(c1.levels.iter().cloned());
                let z_id = FVarId(self.fresh_name()?);
                let disc_cases_motive = Expr::lam(
                    Name::anonymous(),
                    ty.clone(),
                    Expr::sort(Level::zero()),
                    BinderInfo::Default,
                );
                let mut disc_app = Expr::const_(j_cases_on, cases_levels);
                for arg in &c1.params {
                    disc_app = Expr::app(disc_app, arg.clone());
                }
                disc_app = Expr::app(disc_app, disc_cases_motive);
                disc_app = Expr::app(disc_app, Expr::fvar(z_id.clone()));
                for ctor_name in &c1.inductive.ctors {
                    let Some(ConstantInfo::Ctor(ctor)) = self.txn.env.find(ctor_name).cloned()
                    else {
                        return Ok(None);
                    };
                    let body = if *ctor_name == c1.ctor.base.name {
                        constant("True", Vec::new())
                    } else {
                        constant("False", Vec::new())
                    };
                    let Some(minor) =
                        self.wrap_constant_ctor_minor(&ctor, &c1.levels, &c1.params, body)?
                    else {
                        return Ok(None);
                    };
                    disc_app = Expr::app(disc_app, minor);
                }
                let disc_motive = Expr::lam(
                    name("z"),
                    ty.clone(),
                    disc_app
                        .abstract_fvar(&z_id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    BinderInfo::Default,
                );
                let proof_false = app(
                    constant("Eq.ndrec", vec![Level::zero(), u_ty]),
                    [
                        ty,
                        lhs,
                        disc_motive,
                        constant("True.intro", Vec::new()),
                        rhs,
                        proof,
                    ],
                );
                return Ok(Some(IndexSolve::Impossible(proof_false)));
            }
            // Same constructor: inject each non-dependent field with `congrArg` on `J.casesOn`.
            let mut c1_ty = self.instantiate_params(
                &c1.ctor.base.type_,
                &c1.ctor.base.level_params,
                &c1.levels,
            )?;
            for arg in &c1.params {
                if !matches!(c1_ty.node(), ExprNode::ForallE { .. }) {
                    c1_ty = self.whnf(&c1_ty)?;
                }
                let ExprNode::ForallE { body, .. } = c1_ty.node() else {
                    return Ok(None);
                };
                c1_ty = self.substitute(body, arg)?;
            }
            let mut field_types: Vec<Expr> = Vec::with_capacity(c1.fields.len());
            let mut dummy_fields: Vec<FVarId> = Vec::with_capacity(c1.fields.len());
            for _ in 0..c1.fields.len() {
                if !matches!(c1_ty.node(), ExprNode::ForallE { .. }) {
                    c1_ty = self.whnf(&c1_ty)?;
                }
                let ExprNode::ForallE {
                    binder_type, body, ..
                } = c1_ty.node()
                else {
                    return Ok(None);
                };
                if binder_type.has_loose_bvars()
                    || dummy_fields.iter().any(|d| mentions(binder_type, d))
                {
                    return Ok(None);
                }
                field_types.push(binder_type.clone());
                let dummy = FVarId(self.fresh_name()?);
                c1_ty = self.substitute(body, &Expr::fvar(dummy.clone()))?;
                dummy_fields.push(dummy);
            }
            for (f_idx, ((lhs_f, rhs_f), field_ty)) in c1
                .fields
                .iter()
                .zip(&c2.fields)
                .zip(&field_types)
                .enumerate()
            {
                let Some(u_f) = self.sort_level_of_type(field_ty)? else {
                    return Ok(None);
                };
                let mut cases_levels = Vec::new();
                if j_cases.base.level_params.len() == c1.levels.len() + 1 {
                    cases_levels.push(u_f.clone());
                } else if j_cases.base.level_params.len() != c1.levels.len()
                    || !matches!(u_f.view(), LevelView::Zero)
                {
                    return Ok(None);
                }
                cases_levels.extend(c1.levels.iter().cloned());
                let z_id = FVarId(self.fresh_name()?);
                let proj_motive = Expr::lam(
                    Name::anonymous(),
                    ty.clone(),
                    field_ty.clone(),
                    BinderInfo::Default,
                );
                let mut proj_app = Expr::const_(j_cases_on.clone(), cases_levels);
                for arg in &c1.params {
                    proj_app = Expr::app(proj_app, arg.clone());
                }
                proj_app = Expr::app(proj_app, proj_motive);
                proj_app = Expr::app(proj_app, Expr::fvar(z_id.clone()));
                for ctor_name in &c1.inductive.ctors {
                    let Some(ConstantInfo::Ctor(ctor)) = self.txn.env.find(ctor_name).cloned()
                    else {
                        return Ok(None);
                    };
                    let minor = if *ctor_name == c1.ctor.base.name {
                        let Some(m) =
                            self.wrap_proj_ctor_minor(&ctor, &c1.levels, &c1.params, f_idx)?
                        else {
                            return Ok(None);
                        };
                        m
                    } else {
                        let Some(m) = self.wrap_constant_ctor_minor(
                            &ctor,
                            &c1.levels,
                            &c1.params,
                            lhs_f.clone(),
                        )?
                        else {
                            return Ok(None);
                        };
                        m
                    };
                    proj_app = Expr::app(proj_app, minor);
                }
                let proj = Expr::lam(
                    name("z"),
                    ty.clone(),
                    proj_app
                        .abstract_fvar(&z_id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    BinderInfo::Default,
                );
                let h_f = app(
                    constant("congrArg", vec![u_ty.clone(), u_f.clone()]),
                    [
                        ty.clone(),
                        field_ty.clone(),
                        lhs.clone(),
                        rhs.clone(),
                        proj,
                        proof.clone(),
                    ],
                );
                queue.push_back((lhs_f.clone(), rhs_f.clone(), field_ty.clone(), u_f, h_f));
            }
        }
        Ok(Some(IndexSolve::Solved {
            params: solved_params,
            fields: solved_fields,
        }))
    }

    fn wrap_constant_ctor_minor(
        &mut self,
        ctor: &fln_env::constants::ConstructorVal,
        levels: &[Level],
        params: &[Expr],
        body: Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let checkpoint = self.txn.lctx.len();
        let mut type_ =
            self.instantiate_params(&ctor.base.type_, &ctor.base.level_params, levels)?;
        for arg in params {
            let ExprNode::ForallE { body: next, .. } = type_.node() else {
                self.txn.lctx.truncate(checkpoint);
                return Ok(None);
            };
            type_ = self.substitute(next, arg)?;
        }
        let mut fields = Vec::with_capacity(ctor.num_fields as usize);
        for _ in 0..ctor.num_fields {
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                body: next,
                ..
            } = type_.node()
            else {
                self.txn.lctx.truncate(checkpoint);
                return Ok(None);
            };
            let (b_name, b_ty, next) = (binder_name.clone(), binder_type.clone(), next.clone());
            let id = FVarId(self.fresh_name()?);
            self.txn
                .lctx
                .add_param(id.clone(), b_name, b_ty, BinderInfo::Default);
            type_ = self.substitute(&next, &Expr::fvar(id.clone()))?;
            fields.push(id);
        }
        let minor = self.close_over(&fields, body, Binder::Lam)?;
        self.txn.lctx.truncate(checkpoint);
        Ok(Some(minor))
    }

    fn wrap_proj_ctor_minor(
        &mut self,
        ctor: &fln_env::constants::ConstructorVal,
        levels: &[Level],
        params: &[Expr],
        selected_field: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let checkpoint = self.txn.lctx.len();
        let mut type_ =
            self.instantiate_params(&ctor.base.type_, &ctor.base.level_params, levels)?;
        for arg in params {
            let ExprNode::ForallE { body: next, .. } = type_.node() else {
                self.txn.lctx.truncate(checkpoint);
                return Ok(None);
            };
            type_ = self.substitute(next, arg)?;
        }
        let mut fields = Vec::with_capacity(ctor.num_fields as usize);
        for _ in 0..ctor.num_fields {
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                body: next,
                ..
            } = type_.node()
            else {
                self.txn.lctx.truncate(checkpoint);
                return Ok(None);
            };
            let (b_name, b_ty, next) = (binder_name.clone(), binder_type.clone(), next.clone());
            let id = FVarId(self.fresh_name()?);
            self.txn
                .lctx
                .add_param(id.clone(), b_name, b_ty, BinderInfo::Default);
            type_ = self.substitute(&next, &Expr::fvar(id.clone()))?;
            fields.push(id);
        }
        let Some(selected_id) = fields.get(selected_field).cloned() else {
            self.txn.lctx.truncate(checkpoint);
            return Ok(None);
        };
        let minor = self.close_over(&fields, Expr::fvar(selected_id), Binder::Lam)?;
        self.txn.lctx.truncate(checkpoint);
        Ok(Some(minor))
    }

    /// `body` closed over `locals` (innermost last) with their own binder names and kinds.
    fn close_over(
        &mut self,
        locals: &[FVarId],
        body: Expr,
        binder: Binder,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut body = body;
        for id in locals.iter().rev() {
            self.tick()?;
            let decl = self
                .txn
                .lctx
                .find(id)
                .cloned()
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            let type_ = self.instantiate(&decl.type_)?;
            let abstracted = body
                .abstract_fvar(id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            body = match binder {
                Binder::Lam => Expr::lam(decl.user_name, type_, abstracted, decl.binder_info),
                Binder::Pi => Expr::forall_e(decl.user_name, type_, abstracted, decl.binder_info),
            };
        }
        Ok(body)
    }

    fn close_arm_fields(
        &mut self,
        fields: &[LocalDecl],
        body: Expr,
        binder: Binder,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut body = body;
        for field in fields.iter().rev() {
            self.tick()?;
            let type_ = self.instantiate(&field.type_)?;
            let abstracted = body
                .abstract_fvar(&field.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            body = match binder {
                Binder::Lam => Expr::lam(
                    field.user_name.clone(),
                    type_,
                    abstracted,
                    BinderInfo::Default,
                ),
                Binder::Pi => Expr::forall_e(
                    field.user_name.clone(),
                    type_,
                    abstracted,
                    BinderInfo::Default,
                ),
            };
        }
        Ok(body)
    }
}

fn substitute_branch_expr_multi(
    expr: &Expr,
    subs: &[(FVarId, Expr)],
    dep_decls: &[LocalDecl],
    fresh_deps: &[FVarId],
) -> Result<Expr, NatDefinitionElabError> {
    let mut out = expr.clone();
    for (var, val) in subs {
        out = replace(&out, var, val)?;
    }
    for (dep, fresh_id) in dep_decls.iter().zip(fresh_deps) {
        out = replace(&out, &dep.id, &Expr::fvar(fresh_id.clone()))?;
    }
    Ok(out)
}

fn substitute_branch_expr(
    expr: &Expr,
    variable: &FVarId,
    value: &Expr,
    dep_decls: &[LocalDecl],
    fresh_deps: &[FVarId],
) -> Result<Expr, NatDefinitionElabError> {
    substitute_branch_expr_multi(
        expr,
        &[(variable.clone(), value.clone())],
        dep_decls,
        fresh_deps,
    )
}

fn add_u64_to_nat_lit(lit: &NatLit, mut carry: u64) -> NatLit {
    let mut limbs = lit.limbs_le().to_vec();
    for limb in &mut limbs {
        let (sum, overflow) = limb.overflowing_add(carry);
        *limb = sum;
        carry = u64::from(overflow);
        if carry == 0 {
            break;
        }
    }
    if carry != 0 {
        limbs.push(carry);
    }
    NatLit::from_limbs_le(limbs)
}

fn nat_expr_value(expr: &Expr) -> Option<NatLit> {
    let mut succs: u64 = 0;
    let mut current = expr;
    while succs < 1024 {
        while let ExprNode::MData { expr: inner, .. } = current.node() {
            current = inner;
        }
        if let Some(lit) = strict_nat_literal(current) {
            return Some(if succs == 0 {
                lit
            } else {
                add_u64_to_nat_lit(&lit, succs)
            });
        }
        if matches!(current.node(), ExprNode::Const { name: n, .. } if *n == name("Nat.zero")) {
            return Some(NatLit::from_u64(succs));
        }
        if let ExprNode::App { f, a } = current.node()
            && matches!(f.node(), ExprNode::Const { name: n, .. } if *n == name("Nat.succ"))
        {
            succs += 1;
            current = a;
            continue;
        }
        return None;
    }
    None
}

fn match_ground_pattern(
    env: &Environment,
    pat: &Pattern,
    expr: &Expr,
    assigned: &mut Vec<(FVarId, Expr)>,
) -> bool {
    match pat {
        Pattern::Variable(None) => true,
        Pattern::Variable(Some(id)) => {
            if let Some((_, existing_val)) = assigned.iter().find(|(existing, _)| existing == id) {
                return existing_val == expr
                    || nat_expr_value(existing_val)
                        .is_some_and(|v| nat_expr_value(expr).as_ref() == Some(&v));
            }
            assigned.push((id.clone(), expr.clone()));
            true
        }
        Pattern::Inaccessible(e) => {
            e == expr
                || nat_expr_value(e).is_some_and(|v| nat_expr_value(expr).as_ref() == Some(&v))
        }
        Pattern::Value { number, .. } => nat_expr_value(expr).as_ref() == Some(number),
        Pattern::Constructor {
            name: ctor_name,
            fields,
        } => {
            let Some(app) = non_indexed_ctor_app(env, expr) else {
                return false;
            };
            app.ctor.base.name == *ctor_name
                && app.fields.len() == fields.len()
                && fields
                    .iter()
                    .zip(&app.fields)
                    .all(|(p, f)| match_ground_pattern(env, p, f, assigned))
        }
    }
}

enum IndexSolve {
    Impossible(Expr),
    Solved {
        params: Vec<(FVarId, Expr, Expr)>,
        fields: Vec<(FVarId, Expr, Expr)>,
    },
}

#[derive(Clone, Copy)]
enum Binder {
    Lam,
    Pi,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pred_nat_lit_handles_zero_small_and_multi_limb_borrows() {
        assert_eq!(pred_nat_lit(&NatLit::from_u64(0)), None);
        assert_eq!(
            pred_nat_lit(&NatLit::from_u64(1)),
            Some(NatLit::from_u64(0))
        );
        assert_eq!(
            pred_nat_lit(&NatLit::from_u64(2)),
            Some(NatLit::from_u64(1))
        );
        // 2^64 -> 2^64 - 1
        assert_eq!(
            pred_nat_lit(&NatLit::from_limbs_le(vec![0, 1])),
            Some(NatLit::from_u64(u64::MAX))
        );
        // 2^128 -> 2^128 - 1 (two full u64::MAX limbs)
        assert_eq!(
            pred_nat_lit(&NatLit::from_limbs_le(vec![0, 0, 1])),
            Some(NatLit::from_limbs_le(vec![u64::MAX, u64::MAX]))
        );
    }

    #[test]
    fn decrement_nat_literal_expr_rewrites_ofnat_and_raw_literals() {
        let two = NatLit::from_u64(2);
        let one = NatLit::from_u64(1);
        let raw_two = Expr::lit(Literal::Nat(two.clone()));
        assert_eq!(
            decrement_nat_literal_expr(&raw_two, &one),
            Expr::lit(Literal::Nat(one.clone()))
        );

        let of_nat_two = app(
            constant("OfNat.ofNat", Vec::new()),
            [
                nat_type(),
                raw_two.clone(),
                Expr::app(constant("instOfNatNat", Vec::new()), raw_two.clone()),
            ],
        );
        let expected_one = app(
            constant("OfNat.ofNat", Vec::new()),
            [
                nat_type(),
                Expr::lit(Literal::Nat(one.clone())),
                Expr::app(
                    constant("instOfNatNat", Vec::new()),
                    Expr::lit(Literal::Nat(one.clone())),
                ),
            ],
        );
        assert_eq!(decrement_nat_literal_expr(&of_nat_two, &one), expected_one);

        // A non-`instOfNatNat` instance must fall back to a raw `Nat` literal
        // rather than blindly substituting its argument into an arbitrary instance.
        let custom_of_nat = app(
            constant("OfNat.ofNat", Vec::new()),
            [
                nat_type(),
                raw_two.clone(),
                Expr::app(constant("customOfNatTwo", Vec::new()), raw_two),
            ],
        );
        assert_eq!(
            decrement_nat_literal_expr(&custom_of_nat, &one),
            Expr::lit(Literal::Nat(one))
        );
    }

    #[test]
    fn match_ground_pattern_handles_succ_and_literal_numerals() {
        let env = Environment::new();
        let zero = constant("Nat.zero", Vec::new());
        let one_succ = Expr::app(constant("Nat.succ", Vec::new()), zero.clone());
        let two_succ = Expr::app(constant("Nat.succ", Vec::new()), one_succ.clone());
        let mut assigned = Vec::new();
        assert!(match_ground_pattern(
            &env,
            &Pattern::Value {
                number: NatLit::from_u64(1),
                expr: Expr::lit(Literal::Nat(NatLit::from_u64(1))),
            },
            &one_succ,
            &mut assigned
        ));
        assert!(!match_ground_pattern(
            &env,
            &Pattern::Value {
                number: NatLit::from_u64(1),
                expr: Expr::lit(Literal::Nat(NatLit::from_u64(1))),
            },
            &two_succ,
            &mut assigned
        ));
        assert!(match_ground_pattern(
            &env,
            &Pattern::Inaccessible(Expr::lit(Literal::Nat(NatLit::from_u64(0)))),
            &zero,
            &mut assigned
        ));
        assert_eq!(
            nat_expr_value(&Expr::app(
                constant("Nat.succ", Vec::new()),
                Expr::lit(Literal::Nat(NatLit::from_u64(u64::MAX))),
            )),
            Some(NatLit::from_limbs_le(vec![0, 1]))
        );
    }
}
