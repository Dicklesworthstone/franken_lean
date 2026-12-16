//! `norm_cast` classification and registration (`Lean/Meta/Tactic/NormCast.lean`).
//!
//! Classifies an equality or iff lemma by counting coercion heads and internal
//! coercions registered in `coeExt` (`delaborator_tags::coercions`), then maps
//! each label (`elim`, `move`, `squash`) onto the checked named-simp sets:
//! - `elim`   → `_norm_cast_up` (forward)
//! - `move`   → `push_cast` (forward), `_norm_cast_up` (reverse), `_norm_cast_down` (forward)
//! - `squash` → `push_cast` (forward), `_norm_cast_squash` (forward), `_norm_cast_down` (forward)
use super::named::{AttributeScope, Registration};
use crate::constraint::unify::{UnificationBudget, UnificationTransparency};
use crate::delaborator_tags::coercions::{self, CoeFnInfo};
use crate::{ElabTxn, LocalContext};
use fln_core::expr::{BinderInfo, Expr, ExprNode, FVarId};
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_env::environment::Environment;
use fln_kernel::verdict::Budget;
use std::collections::BTreeMap;

pub const NORM_CAST_UP_SET: &str = "_norm_cast_up";
pub const NORM_CAST_DOWN_SET: &str = "_norm_cast_down";
pub const NORM_CAST_SQUASH_SET: &str = "_norm_cast_squash";
pub const PUSH_CAST_SET: &str = "push_cast";

const ATTR_INFER_SET: &str = "_norm_cast_attr";
const ATTR_ELIM_SET: &str = "_norm_cast_attr_elim";
const ATTR_MOVE_SET: &str = "_norm_cast_attr_move";
const ATTR_SQUASH_SET: &str = "_norm_cast_attr_squash";

const MAX_BINDERS: u32 = 1024;
const MAX_WALK_NODES: usize = 65_536;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NormCastLabel {
    Elim,
    Move,
    Squash,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NormCastError {
    ExpectedEqOrIff,
    MissingLhsCoe,
    RhsStartsWithCoe,
    SquashHeadCoesNotDecreasing,
    Limit,
    Malformed,
}

impl NormCastError {
    pub fn message(&self) -> &'static str {
        match self {
            Self::ExpectedEqOrIff => "invalid `norm_cast` lemma: expected an equality or iff",
            Self::MissingLhsCoe => {
                "invalid `norm_cast` lemma: at least one coe function must appear in the left-hand side"
            }
            Self::RhsStartsWithCoe => {
                "invalid `norm_cast` lemma: the right-hand side cannot start with a coe function"
            }
            Self::SquashHeadCoesNotDecreasing => {
                "invalid `norm_cast` squash lemma: the right-hand side must have fewer coe functions in head position than the left-hand side"
            }
            Self::Limit => "norm_cast classification exceeded resource budget",
            Self::Malformed => "invalid `norm_cast` declaration metadata",
        }
    }
}

pub fn attr_registration_set(label: Option<NormCastLabel>) -> Name {
    let tag = match label {
        None => ATTR_INFER_SET,
        Some(NormCastLabel::Elim) => ATTR_ELIM_SET,
        Some(NormCastLabel::Move) => ATTR_MOVE_SET,
        Some(NormCastLabel::Squash) => ATTR_SQUASH_SET,
    };
    Name::from_components([tag])
}

pub fn attr_registration_label(set: &Name) -> Option<Option<NormCastLabel>> {
    if !set.parent().is_anonymous() {
        return None;
    }
    match set.leaf_view() {
        fln_core::name::LeafView::Str(ATTR_INFER_SET) => Some(None),
        fln_core::name::LeafView::Str(ATTR_ELIM_SET) => Some(Some(NormCastLabel::Elim)),
        fln_core::name::LeafView::Str(ATTR_MOVE_SET) => Some(Some(NormCastLabel::Move)),
        fln_core::name::LeafView::Str(ATTR_SQUASH_SET) => Some(Some(NormCastLabel::Squash)),
        _ => None,
    }
}

pub fn is_internal_journal_set(name: &Name) -> bool {
    name.parent().is_anonymous()
        && matches!(
            name.leaf_view(),
            fln_core::name::LeafView::Str(
                NORM_CAST_UP_SET | NORM_CAST_DOWN_SET | NORM_CAST_SQUASH_SET
            )
        )
}

fn peel_mdata(mut expr: &Expr) -> &Expr {
    while let ExprNode::MData { expr: inner, .. } = expr.node() {
        expr = inner;
    }
    expr
}

fn spine(mut expr: &Expr) -> (&Expr, Vec<&Expr>) {
    let mut args = Vec::new();
    loop {
        expr = peel_mdata(expr);
        if let ExprNode::App { f, a } = expr.node() {
            args.push(a);
            expr = f;
        } else {
            break;
        }
    }
    args.reverse();
    (expr, args)
}

struct Classifier<'a> {
    env: &'a Environment,
    coes: BTreeMap<Name, CoeFnInfo>,
    steps: usize,
}

impl<'a> Classifier<'a> {
    fn tick(&mut self) -> Result<(), NormCastError> {
        self.steps = self.steps.checked_add(1).ok_or(NormCastError::Limit)?;
        if self.steps > MAX_WALK_NODES {
            return Err(NormCastError::Limit);
        }
        Ok(())
    }

    /// Mirrors `Lean.Meta.NormCast.countHeadCoes`.
    fn count_head_coes(&mut self, expr: &Expr) -> Result<usize, NormCastError> {
        let mut current = expr;
        let mut count = 0usize;
        loop {
            self.tick()?;
            let (head, args) = spine(current);
            if let ExprNode::Const { name, .. } = head.node()
                && let Some(info) = self.coes.get(name)
                && args.len() >= info.num_args as usize
            {
                count += 1;
                current = args[info.coercee as usize];
                continue;
            }
            if let ExprNode::Proj {
                struct_name,
                idx,
                expr: inner,
            } = head.node()
                && let Some(proj_name) = self.projection_name(struct_name, *idx)
                && self.coes.contains_key(&proj_name)
            {
                count += 1;
                current = inner;
                continue;
            }
            return Ok(count);
        }
    }

    fn projection_name(&self, struct_name: &Name, idx: u64) -> Option<Name> {
        let fln_env::constants::ConstantInfo::Induct(induct) = self.env.find(struct_name)? else {
            return None;
        };
        let [ctor_name] = induct.ctors.as_slice() else {
            return None;
        };
        let fln_env::constants::ConstantInfo::Ctor(ctor) = self.env.find(ctor_name)? else {
            return None;
        };
        let mut ty = &ctor.base.type_;
        let target = usize::try_from(induct.num_params)
            .ok()?
            .checked_add(usize::try_from(idx).ok()?)?;
        for i in 0..=target {
            let ExprNode::ForallE {
                binder_name, body, ..
            } = ty.node()
            else {
                return None;
            };
            if i == target {
                if let fln_core::name::LeafView::Str(field) = binder_name.leaf_view() {
                    return Some(Name::str(struct_name.clone(), field));
                }
                return None;
            }
            ty = body;
        }
        None
    }

    /// Mirrors `Lean.Meta.NormCast.getSimpArgs`: explicit non-dependent arguments
    /// that `simp` rewrites inside (`ArgKind.eq` in `mkCongrSimp?`).
    fn simp_args<'b>(&mut self, head: &'b Expr, args: &[&'b Expr]) -> Vec<&'b Expr> {
        let ExprNode::Const { name, .. } = head.node() else {
            return args.to_vec();
        };
        let Some(decl) = self.env.find(name) else {
            return args.to_vec();
        };
        let mut ty = decl.constant_val().type_.clone();
        let mut binder_infos = Vec::with_capacity(args.len());
        let mut bodies = Vec::with_capacity(args.len());
        for _ in 0..args.len() {
            let ExprNode::ForallE {
                binder_info, body, ..
            } = ty.node()
            else {
                break;
            };
            binder_infos.push(*binder_info);
            bodies.push(body.clone());
            ty = body.clone();
        }
        if binder_infos.len() < args.len() {
            // Over-applied or unfolded type: include remaining args conservatively.
            while binder_infos.len() < args.len() {
                binder_infos.push(BinderInfo::Default);
                bodies.push(ty.clone());
            }
        }
        let mut out = Vec::new();
        for (i, (&arg, info)) in args.iter().zip(binder_infos.iter()).enumerate() {
            if *info != BinderInfo::Default {
                continue;
            }
            // Skip dependent parameters (those referenced in later binder types or return type).
            let dependent = bodies.get(i).is_some_and(|body| body.has_loose_bvar(0));
            if dependent {
                continue;
            }
            out.push(arg);
        }
        out
    }

    /// Mirrors `Lean.Meta.NormCast.countCoes`.
    fn count_coes(&mut self, expr: &Expr) -> Result<usize, NormCastError> {
        self.tick()?;
        let mut inner = peel_mdata(expr);
        while let ExprNode::Lam { body, .. } = inner.node() {
            self.tick()?;
            inner = peel_mdata(body);
        }
        let (head, args) = spine(inner);
        if let ExprNode::Const { name, .. } = head.node()
            && let Some(info) = self.coes.get(name).copied()
            && args.len() >= info.num_args as usize
        {
            let mut coes = self.count_head_coes(args[info.coercee as usize])? + 1;
            for arg in &args[info.num_args as usize..] {
                coes += self.count_coes(arg)?;
            }
            return Ok(coes);
        }
        if let ExprNode::Proj {
            struct_name,
            idx,
            expr: target,
        } = head.node()
            && let Some(proj_name) = self.projection_name(struct_name, *idx)
            && self.coes.contains_key(&proj_name)
        {
            let mut coes = self.count_head_coes(target)? + 1;
            for arg in &args {
                coes += self.count_coes(arg)?;
            }
            return Ok(coes);
        }
        let simp_args = self.simp_args(head, &args);
        let mut total = 0usize;
        for arg in simp_args {
            total += self.count_coes(arg)?;
        }
        Ok(total)
    }

    fn count_internal_coes(&mut self, expr: &Expr) -> Result<usize, NormCastError> {
        Ok(self
            .count_coes(expr)?
            .saturating_sub(self.count_head_coes(expr)?))
    }
}

/// Classify a declaration's type into `NormCastLabel` (`Lean.Meta.NormCast.classifyType`).
pub fn classify_type(env: &Environment, ty: &Expr) -> Result<NormCastLabel, NormCastError> {
    let coes: BTreeMap<Name, CoeFnInfo> = coercions::read(env)
        .map_err(|_| NormCastError::Malformed)?
        .into_iter()
        .collect();
    let mut txn = ElabTxn::new(env.clone(), KVMap::new(), 0);
    let mut locals = LocalContext::new();
    let mut budget = UnificationBudget::new(Budget::for_stack_bytes(1024 * 1024));
    budget.transparency = UnificationTransparency::Default;
    let mut current = ty.clone();
    for index in 0..MAX_BINDERS {
        current = txn
            .whnf_with(&current, &locals, budget)
            .map_err(|_| NormCastError::Limit)?;
        let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = current.node()
        else {
            break;
        };
        let id = FVarId(Name::num(Name::anonymous(), u64::from(index)));
        locals.add_param(
            id.clone(),
            binder_name.clone(),
            binder_type.clone(),
            *binder_info,
        );
        current = body
            .subst_loose(0, &[Expr::fvar(id)])
            .map_err(|_| NormCastError::Limit)?;
    }
    if matches!(current.node(), ExprNode::ForallE { .. }) {
        return Err(NormCastError::Limit);
    }
    let (head, args) = spine(&current);
    let (lhs, rhs) = match (head.node(), args.as_slice()) {
        (ExprNode::Const { name, .. }, [_, lhs, rhs]) if *name == Name::from_components(["Eq"]) => {
            (*lhs, *rhs)
        }
        (ExprNode::Const { name, .. }, [lhs, rhs]) if *name == Name::from_components(["Iff"]) => {
            (*lhs, *rhs)
        }
        _ => return Err(NormCastError::ExpectedEqOrIff),
    };
    let mut classifier = Classifier {
        env,
        coes,
        steps: 0,
    };
    let lhs_coes = classifier.count_coes(lhs)?;
    if lhs_coes == 0 {
        return Err(NormCastError::MissingLhsCoe);
    }
    let lhs_head = classifier.count_head_coes(lhs)?;
    let rhs_head = classifier.count_head_coes(rhs)?;
    let rhs_internal = classifier.count_internal_coes(rhs)?;
    if lhs_head == 0 {
        Ok(NormCastLabel::Elim)
    } else if lhs_head == 1 {
        if rhs_head != 0 {
            return Err(NormCastError::RhsStartsWithCoe);
        }
        if rhs_internal == 0 {
            Ok(NormCastLabel::Squash)
        } else {
            Ok(NormCastLabel::Move)
        }
    } else if rhs_head < lhs_head {
        Ok(NormCastLabel::Squash)
    } else {
        Err(NormCastError::SquashHeadCoesNotDecreasing)
    }
}

/// Expand a `@[norm_cast]` sentinel registration into the concrete named-simp
/// registrations installed by `addElim` / `addMove` / `addSquash`.
pub fn expand_registrations(
    env: &Environment,
    declaration: &Name,
    registration: &Registration,
) -> Result<Vec<Registration>, NormCastError> {
    let Some(explicit_label) = attr_registration_label(&registration.set) else {
        return Ok(vec![registration.clone()]);
    };
    let label = match explicit_label {
        Some(label) => label,
        None => {
            let info = env.find(declaration).ok_or(NormCastError::Malformed)?;
            classify_type(env, &info.constant_val().type_)?
        }
    };
    let mk = |set: &str, reverse: bool| Registration {
        set: Name::from_components([set]),
        priority: registration.priority,
        reverse,
        post: true,
        scope: registration.scope,
    };
    let expanded = match label {
        NormCastLabel::Elim => vec![mk(NORM_CAST_UP_SET, false)],
        NormCastLabel::Move => vec![
            mk(PUSH_CAST_SET, false),
            mk(NORM_CAST_UP_SET, true),
            mk(NORM_CAST_DOWN_SET, false),
        ],
        NormCastLabel::Squash => vec![
            mk(PUSH_CAST_SET, false),
            mk(NORM_CAST_SQUASH_SET, false),
            mk(NORM_CAST_DOWN_SET, false),
        ],
    };
    Ok(expanded)
}

/// Helper to read the scope from an `Attr.norm_cast` attribute instance.
pub(super) fn parse_norm_cast_registration(
    syntax: &fln_syntax::tree::Syntax,
) -> Result<Option<Registration>, crate::NatDefinitionElabError> {
    use crate::source::*;
    let instance = expect_node(
        syntax,
        &parser_kind(&["Term", "attrInstance"]),
        2,
        "attribute instance",
    )?;
    let Syntax::Node { kind, args, .. } = &instance[1] else {
        return Ok(None);
    };
    if kind != &parser_kind(&["Attr", "norm_cast"]) {
        return Ok(None);
    }
    let [head, label, priority] = args.as_slice() else {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "norm_cast attribute",
        });
    };
    expect_atom(head, "norm_cast", "norm_cast attribute keyword")?;
    let label = match expect_null_args(label, "norm_cast label")? {
        [] => None,
        [Syntax::Atom { val, .. }] if val == "elim" => Some(NormCastLabel::Elim),
        [Syntax::Atom { val, .. }] if val == "move" => Some(NormCastLabel::Move),
        [Syntax::Atom { val, .. }] if val == "squash" => Some(NormCastLabel::Squash),
        _ => {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "norm_cast label (`elim`, `move`, or `squash`)",
            });
        }
    };
    let priority = match expect_null_args(priority, "norm_cast priority")? {
        [] => 1000,
        [prio] => super::priority_value(prio)?,
        _ => {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "norm_cast priority",
            });
        }
    };
    let scope_node = expect_node(
        &instance[0],
        &parser_kind(&["Term", "attrKind"]),
        1,
        "norm_cast attribute scope",
    )?;
    let scope = match expect_null_args(&scope_node[0], "norm_cast attribute scope")? {
        [] => AttributeScope::Global,
        [kind] if kind.kind() == Some(&parser_kind(&["Term", "local"])) => {
            let part = expect_node(kind, &parser_kind(&["Term", "local"]), 1, "local attribute")?;
            expect_atom(&part[0], "local", "local attribute keyword")?;
            AttributeScope::Local
        }
        [kind] if kind.kind() == Some(&parser_kind(&["Term", "scoped"])) => {
            let part = expect_node(
                kind,
                &parser_kind(&["Term", "scoped"]),
                1,
                "scoped attribute",
            )?;
            expect_atom(&part[0], "scoped", "scoped attribute keyword")?;
            AttributeScope::Scoped
        }
        _ => {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "global, local or scoped norm_cast attribute",
            });
        }
    };
    Ok(Some(Registration {
        set: attr_registration_set(label),
        priority,
        reverse: false,
        post: true,
        scope,
    }))
}
