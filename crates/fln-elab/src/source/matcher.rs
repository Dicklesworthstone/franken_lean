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

pub(in crate::source) mod inline;
pub mod journal;

/// One recorded alternative over the definition's opened parameters: its pattern variables,
/// one pattern per discriminant, and its right-hand side.
pub(in crate::source) struct Arm {
    pub fields: Vec<LocalDecl>,
    pub patterns: Vec<Expr>,
    pub rhs: Expr,
}

/// One discriminant of a recorded root `match`, over the definition's opened parameters.
pub(in crate::source) struct Discriminant {
    pub value: Expr,
    pub type_: Expr,
    /// When the discriminant is directly `parameters[pos]` (distinct from earlier
    /// discriminants), its parameter position so alternatives and the motive substitute it.
    pub parameter: Option<usize>,
    /// Binder info used in the matcher's motive and discriminant telescope (`Default` for
    /// explicit discriminants; preserved for generalized dependent parameters).
    pub binder_info: BinderInfo,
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
    /// Its declaration; absent when an earlier matcher of the same shape is shared.
    pub declaration: Option<DefinitionVal>,
    pub info: journal::Row,
    /// `bootstrap.genMatcherCode` at creation time (`Lean/Meta/Match/Match.lean:1096,1127`):
    /// when `true` (default), `mkMatcherAuxDefinition` tags the matcher `@[inline]`.
    pub compile: bool,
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

struct Plan<'a> {
    arms: &'a [Arm],
    alternatives: Vec<FVarId>,
    /// The universe the motive eliminates into, a parameter of the matcher being built.
    motive_level: Level,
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
        if !self.allow_auxiliary_declarations || owner_name.to_display_string().starts_with("_fln")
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
        // Patterns and arm field types are elaborated after substituting earlier
        // discriminants with their patterns, so they must not mention any parameter
        // discriminant directly.
        for arm in arms {
            for root in arm
                .patterns
                .iter()
                .chain(arm.fields.iter().map(|field| &field.type_))
            {
                if param_discriminants.iter().any(|id| mentions(root, id)) {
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
            let mut patterns = Vec::new();
            for pattern in &arm.patterns {
                let pattern = self.instantiate(pattern)?;
                let Some(pattern) = self.read_pattern(&pattern, &arm.fields)? else {
                    return Ok(None);
                };
                patterns.push(pattern);
            }
            if patterns.len() != discriminants.len() {
                return Ok(None);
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
            && rows.len() == 1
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
                let unit = self.fresh_inaccessible(&name("x"))?;
                Expr::forall_e(
                    unit,
                    constant("Unit", Vec::new()),
                    goal,
                    BinderInfo::Default,
                )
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
            arms,
            alternatives: alternatives.clone(),
            motive_level: motive_level.clone(),
        };
        let vars: Vec<Expr> = matcher_discriminants
            .iter()
            .cloned()
            .map(Expr::fvar)
            .collect();
        let Some(body) = self.compile_match(&plan, vars, rows, goal.clone(), 0)? else {
            return Ok(None);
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
        let is_private_def = owner_name.to_display_string().starts_with("_private");
        // In module mode, a public definition cannot reuse a private matcher
        // (`Match.lean:1101-1107`). Outside module mode, private matchers are
        // visible in the same file, so `pv.match_1` can be shared by later defs.
        let shared = journal::read(&self.txn.env)?.into_iter().find(|row| {
            row.key == key
                && !(self.source_scope.private_module.is_some()
                    && !is_private_def
                    && row.matcher.to_display_string().starts_with("_private"))
        });
        let (matcher_name, declaration) = match &shared {
            Some(row) => (row.matcher.clone(), None),
            None => {
                let mut index = 1usize;
                let matcher_name = loop {
                    let candidate = Name::str(owner_name.clone(), format!("match_{index}"));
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
            // In an alternative a local parameter discriminant is its pattern, as the pin's
            // `match` generalizes a discriminant that is a local; computed discriminants stay
            // untouched in branch bodies (`tests/elab/splitIssue.lean`).
            let mut rhs = self.instantiate(&arm.rhs)?;
            for (discr, pattern) in discriminants.iter().zip(&arm.patterns) {
                if let Some(position) = discr.parameter {
                    rhs = replace(&rhs, &parameters[position], pattern)?;
                }
            }
            let alternative = if arm.fields.is_empty() {
                Expr::lam(
                    Name::anonymous(),
                    constant("Unit", Vec::new()),
                    rhs,
                    BinderInfo::Default,
                )
            } else {
                self.close_arm_fields(&arm.fields, rhs, Binder::Lam)?
            };
            application = Expr::app(application, alternative);
        }
        let compile = self.txn.options.get_bool(
            &Name::from_components(["bootstrap", "genMatcherCode"]),
            true,
        );
        Ok(Some((
            Matcher {
                declaration,
                info,
                compile,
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

    /// The pin's `Match.process` over `vars`, for the rows left: a leaf calls the first row's
    /// alternative; a column of variables binds them; a column with a constructor splits the
    /// variable with `casesOn`. A column of literals and variables is not built here.
    fn compile_match(
        &mut self,
        plan: &Plan<'_>,
        vars: Vec<Expr>,
        rows: Vec<Row>,
        goal: Expr,
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        const MAX_MATCHER_DEPTH: usize = 128;
        self.tick()?;
        if depth >= MAX_MATCHER_DEPTH {
            return Ok(None);
        }
        let Some((first, rest)) = vars.split_first() else {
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
        };
        let rest: Vec<Expr> = rest.to_vec();
        if rows
            .iter()
            .all(|row| matches!(row.patterns[0], Pattern::Variable(_)))
        {
            let rows = rows
                .into_iter()
                .map(|mut row| {
                    if let Pattern::Variable(Some(id)) = row.patterns.remove(0) {
                        row.assigned.push((id, first.clone()));
                    }
                    row
                })
                .collect();
            return self.compile_match(plan, rest, rows, goal, depth + 1);
        }
        let ExprNode::FVar { id: variable } = first.node() else {
            return Ok(None);
        };
        let variable = variable.clone();
        let constructors = rows
            .iter()
            .any(|row| matches!(row.patterns[0], Pattern::Constructor { .. }));
        let mut rows = rows;
        if constructors {
            // `expandNatValuePattern`: beside a constructor a literal is `Nat.zero`/`Nat.succ`.
            for row in &mut rows {
                if let Pattern::Value { number, expr } = &row.patterns[0] {
                    row.patterns[0] = match pred_nat_lit(number) {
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
            return self.compile_constructors(plan, &variable, rest, rows, goal, depth + 1);
        }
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

        // `else` branch: `fun (h_{i+1} : ¬(x = val_i)) => ...`.
        let checkpoint = self.txn.lctx.len();
        let h_name = Name::from_components([format!("h_{}", index + 1).as_str()]);
        let h_id = FVarId(self.fresh_name()?);
        self.txn.lctx.add_param(
            h_id.clone(),
            h_name.clone(),
            not_eq.clone(),
            BinderInfo::Default,
        );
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
        self.txn.lctx.truncate(checkpoint);
        let Some(else_body) = else_body? else {
            return Ok(None);
        };
        let else_fn = Expr::lam(
            h_name,
            not_eq,
            else_body
                .abstract_fvar(&h_id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        );
        Ok(Some(app(
            constant("dite", vec![plan.motive_level.clone()]),
            [goal.clone(), eq_x_v, dec_x_v, then_fn, else_fn],
        )))
    }

    /// Collect later local parameters whose types transitively mention `variable`
    /// (in telescope order) together with the sort level of `∀ deps, goal`.
    fn collect_dependent_locals(
        &mut self,
        plan: &Plan<'_>,
        variable: &FVarId,
    ) -> Result<Option<(Vec<LocalDecl>, Level)>, NatDefinitionElabError> {
        let decls = self.txn.lctx.decls().to_vec();
        let Some(var_pos) = decls.iter().position(|d| d.id == *variable) else {
            return Ok(None);
        };
        let mut dep_ids: Vec<FVarId> = Vec::new();
        let mut dep_decls: Vec<LocalDecl> = Vec::new();
        for candidate in &decls[var_pos + 1..] {
            self.tick()?;
            let ty = self.instantiate(&candidate.type_)?;
            if mentions(&ty, variable) || dep_ids.iter().any(|id| mentions(&ty, id)) {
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

    /// Re-introduce copies of `dep_decls` with `variable := value` and earlier
    /// reverted locals remapped to their fresh branch copies.
    fn reintroduce_dependent_locals(
        &mut self,
        dep_decls: &[LocalDecl],
        variable: &FVarId,
        value: &Expr,
    ) -> Result<Vec<FVarId>, NatDefinitionElabError> {
        let mut fresh_deps: Vec<FVarId> = Vec::with_capacity(dep_decls.len());
        for dep in dep_decls {
            self.tick()?;
            let mut ty = replace(&dep.type_, variable, value)?;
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

    fn compile_constructors(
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
        if inductive.num_indices != 0 || type_args.len() != inductive.num_params as usize {
            return Ok(None);
        }
        let cases_on = Name::str(family.clone(), "casesOn");
        let Some(ConstantInfo::Defn(cases)) = self.txn.env.find(&cases_on).cloned() else {
            return Ok(None);
        };
        if !self.is_auxiliary_recursor(&cases_on)? {
            return Ok(None);
        }
        let Some((dep_decls, elim_level)) = self.collect_dependent_locals(plan, variable)? else {
            return Ok(None);
        };
        let dep_ids: Vec<FVarId> = dep_decls.iter().map(|d| d.id.clone()).collect();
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
        let motive_body = generalized_goal
            .abstract_fvar(variable, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let motive = Expr::lam(
            decl.user_name.clone(),
            variable_type.clone(),
            motive_body,
            BinderInfo::Default,
        );
        let mut application = Expr::const_(cases_on, cases_levels);
        for arg in &type_args {
            application = Expr::app(application, arg.clone());
        }
        application = app(application, [motive, Expr::fvar(variable.clone())]);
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
            for arg in &type_args {
                let ExprNode::ForallE { body, .. } = type_.node() else {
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
            for arg in &type_args {
                value = Expr::app(value, arg.clone());
            }
            for field in &fields {
                value = Expr::app(value, Expr::fvar(field.clone()));
            }
            let fresh_deps = self.reintroduce_dependent_locals(&dep_decls, variable, &value)?;
            let mut selected = Vec::new();
            for row in &rows {
                let mut patterns = match &row.patterns[0] {
                    Pattern::Constructor { name, fields } if name == constructor_name => {
                        fields.clone()
                    }
                    Pattern::Constructor { .. } => continue,
                    Pattern::Variable(_) => {
                        vec![Pattern::Variable(None); constructor.num_fields as usize]
                    }
                    Pattern::Value { .. } => {
                        self.txn.lctx.truncate(checkpoint);
                        return Ok(None);
                    }
                };
                patterns.extend(row.patterns[1..].iter().cloned());
                let mut assigned = Vec::new();
                for (id, assignment) in &row.assigned {
                    assigned.push((
                        id.clone(),
                        substitute_branch_expr(
                            assignment,
                            variable,
                            &value,
                            &dep_decls,
                            &fresh_deps,
                        )?,
                    ));
                }
                if let Pattern::Variable(Some(id)) = &row.patterns[0] {
                    assigned.push((id.clone(), value.clone()));
                }
                selected.push(Row {
                    arm: row.arm,
                    patterns,
                    assigned,
                });
            }
            let mut vars: Vec<Expr> = fields.iter().cloned().map(Expr::fvar).collect();
            for var in &rest {
                vars.push(substitute_branch_expr(
                    var,
                    variable,
                    &value,
                    &dep_decls,
                    &fresh_deps,
                )?);
            }
            let branch_goal =
                substitute_branch_expr(&goal, variable, &value, &dep_decls, &fresh_deps)?;
            let body = match self.compile_match(plan, vars, selected, branch_goal, depth) {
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

fn substitute_branch_expr(
    expr: &Expr,
    variable: &FVarId,
    value: &Expr,
    dep_decls: &[LocalDecl],
    fresh_deps: &[FVarId],
) -> Result<Expr, NatDefinitionElabError> {
    let mut out = replace(expr, variable, value)?;
    for (dep, fresh_id) in dep_decls.iter().zip(fresh_deps) {
        out = replace(&out, &dep.id, &Expr::fvar(fresh_id.clone()))?;
    }
    Ok(out)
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
}
