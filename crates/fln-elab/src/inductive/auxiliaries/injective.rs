//! Native constructor injectivity theorem candidates (`<ctor>.inj` and
//! `<ctor>.injEq`), matching Lean 4's `Lean/Meta/Injective.lean`.
//!
//! Candidate generation confers no admission or attribute authority: every
//! produced theorem must pass both checking seats through the caller's
//! ordinary admission path.

use super::ctor_elim::{infer_sort_level, subst_expr_level_params, whnf_for_sort};
use super::ctor_idx::{bounded_telescope, is_prop_former};
use super::no_confusion::{
    contains_any_fvar, decompose_eq_or_heq, forall_telescope_plain, forall_telescope_reducing,
    is_def_eq_types, subst_fvars,
};
use super::*;
use fln_env::constants::{ConstantInfo, ConstructorVal, TheoremVal};
use std::collections::{HashMap, HashSet};

/// Generated injectivity theorem candidates for one constructor with fields.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstructorInjectiveCandidates {
    pub inj: TheoremVal,
    pub inj_eq: TheoremVal,
}

/// Strip `optParam α _` down to `α`, matching `Lean.Meta.elimOptParam`
/// (`Lean/Meta/Injective.lean:27-32`). `autoParam` is deliberately preserved.
fn elim_opt_param(work: &mut Builder, expr: &Expr) -> Result<Expr, AuxiliaryError> {
    let opt_param = Name::from_components(["optParam"]);
    let mut done: HashMap<usize, Expr> = HashMap::new();
    let mut stack = vec![(expr.clone(), false)];
    while let Some((cur, exit)) = stack.pop() {
        work.tick()?;
        let id = cur.allocation_identity();
        if done.contains_key(&id) {
            continue;
        }
        // Check `optParam α _` (exact arity 2) before descending.
        let opt_alpha = match cur.node() {
            ExprNode::App { f, .. } => match f.node() {
                ExprNode::App { f: head, a: alpha } if matches!(head.node(), ExprNode::Const { name, .. } if *name == opt_param) => {
                    Some(alpha.clone())
                }
                _ => None,
            },
            _ => None,
        };
        if let Some(alpha) = opt_alpha {
            let alpha_id = alpha.allocation_identity();
            if let Some(rebuilt) = done.get(&alpha_id).cloned() {
                done.insert(id, rebuilt);
            } else {
                stack.push((cur, true));
                stack.push((alpha, false));
            }
            continue;
        }
        if !exit {
            match cur.node() {
                ExprNode::App { f, a } => {
                    stack.push((cur.clone(), true));
                    stack.push((a.clone(), false));
                    stack.push((f.clone(), false));
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    stack.push((cur.clone(), true));
                    stack.push((body.clone(), false));
                    stack.push((binder_type.clone(), false));
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    stack.push((cur.clone(), true));
                    stack.push((body.clone(), false));
                    stack.push((value.clone(), false));
                    stack.push((type_.clone(), false));
                }
                ExprNode::MData { expr: inner, .. } | ExprNode::Proj { expr: inner, .. } => {
                    stack.push((cur.clone(), true));
                    stack.push((inner.clone(), false));
                }
                _ => {
                    done.insert(id, cur);
                }
            }
            continue;
        }
        let rebuilt = match cur.node() {
            ExprNode::App { f, a } => {
                let nf = done[&f.allocation_identity()].clone();
                let na = done[&a.allocation_identity()].clone();
                if nf.allocation_identity() == f.allocation_identity()
                    && na.allocation_identity() == a.allocation_identity()
                {
                    cur
                } else {
                    Expr::app(nf, na)
                }
            }
            ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let nt = done[&binder_type.allocation_identity()].clone();
                let nb = done[&body.allocation_identity()].clone();
                if nt.allocation_identity() == binder_type.allocation_identity()
                    && nb.allocation_identity() == body.allocation_identity()
                {
                    cur
                } else {
                    Expr::lam(binder_name.clone(), nt, nb, *binder_info)
                }
            }
            ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let nt = done[&binder_type.allocation_identity()].clone();
                let nb = done[&body.allocation_identity()].clone();
                if nt.allocation_identity() == binder_type.allocation_identity()
                    && nb.allocation_identity() == body.allocation_identity()
                {
                    cur
                } else {
                    Expr::forall_e(binder_name.clone(), nt, nb, *binder_info)
                }
            }
            ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                non_dep,
            } => {
                let nt = done[&type_.allocation_identity()].clone();
                let nv = done[&value.allocation_identity()].clone();
                let nb = done[&body.allocation_identity()].clone();
                if nt.allocation_identity() == type_.allocation_identity()
                    && nv.allocation_identity() == value.allocation_identity()
                    && nb.allocation_identity() == body.allocation_identity()
                {
                    cur
                } else {
                    Expr::let_e(decl_name.clone(), nt, nv, nb, *non_dep)
                }
            }
            ExprNode::MData { data, expr: inner } => {
                let ni = done[&inner.allocation_identity()].clone();
                if ni.allocation_identity() == inner.allocation_identity() {
                    cur
                } else {
                    Expr::mdata(data.clone(), ni)
                }
            }
            ExprNode::Proj {
                struct_name,
                idx,
                expr: inner,
            } => {
                let ni = done[&inner.allocation_identity()].clone();
                if ni.allocation_identity() == inner.allocation_identity() {
                    cur
                } else {
                    Expr::proj(struct_name.clone(), *idx, ni)
                }
            }
            _ => cur,
        };
        done.insert(id, rebuilt);
    }
    Ok(done[&expr.allocation_identity()].clone())
}

/// Mirror `Lean.Meta.occursOrInType` (`Lean/Meta/SameCtorUtils.lean:44-50`):
/// true iff `target` occurs in `expr` directly or in the declared type of an
/// FVar that occurs in `expr`.
fn occurs_or_in_type(
    work: &mut Builder,
    lctx: &HashMap<FVarId, &LocalDecl>,
    target: &FVarId,
    expr: &Expr,
) -> Result<bool, AuxiliaryError> {
    if !expr.has_fvar() {
        return Ok(false);
    }
    let mut target_set = HashSet::with_capacity(1);
    target_set.insert(target.clone());
    let mut stack = vec![expr];
    let mut seen = HashSet::new();
    while let Some(cur) = stack.pop() {
        work.tick()?;
        if !cur.has_fvar() || !seen.insert(cur.allocation_identity()) {
            continue;
        }
        match cur.node() {
            ExprNode::FVar { id } => {
                if id == target {
                    return Ok(true);
                }
                if let Some(decl) = lctx.get(id)
                    && contains_any_fvar(work, &decl.type_, &target_set)?
                {
                    return Ok(true);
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
    Ok(false)
}

fn fold_and(eqs: &[Expr]) -> Option<Expr> {
    let last = eqs.last()?.clone();
    let and_const = Expr::const_(Name::from_components(["And"]), vec![]);
    let mut acc = last;
    for eq in eqs[..eqs.len() - 1].iter().rev() {
        acc = app(and_const.clone(), [eq.clone(), acc]);
    }
    Some(acc)
}

struct KeptEq {
    field_idx: usize,
    level: Level,
    expr: Expr,
    is_heq: bool,
}

/// Recursively construct the reverse implication `and_tail(step) -> ctor_eq`
/// for `<ctor>.injEq` using `Lean.injEq_helper` (or `And.rec`) and `Eq.rec`,
/// matching `mkInjectiveEqTheoremValue` (`Lean/Meta/Injective.lean:143-163`).
#[allow(clippy::too_many_arguments)]
fn build_inj_eq_reverse(
    build: &mut Build,
    step: usize,
    kept: &[KeptEq],
    args1: &[LocalDecl],
    args2_new: &[(usize, LocalDecl)],
    current_eqs: &[Expr],
    current_ctor_eq: &Expr,
    ind_level: &Level,
    result_type: &Expr,
    lhs: &Expr,
    has_inj_eq_helper: bool,
) -> Result<Expr, AuxiliaryError> {
    build.work.tick()?;
    if step >= kept.len() {
        return Ok(app(
            Expr::const_(
                Name::from_components(["Eq", "refl"]),
                vec![ind_level.clone()],
            ),
            [result_type.clone(), lhs.clone()],
        ));
    }
    let cur = &kept[step];
    let k = cur.field_idx;
    let a1 = &args1[k];
    let a2_pos = args2_new
        .iter()
        .position(|(idx, _)| *idx == k)
        .ok_or(AuxiliaryError::InvalidTelescope)?;
    let a2 = args2_new[a2_pos].1.clone();
    let later = &args2_new[a2_pos + 1..];

    let eq_i = current_eqs[step].clone();
    let tail_and = fold_and(&current_eqs[step + 1..]);
    let rest_goal = match &tail_and {
        Some(tail) => Expr::forall_e(
            Name::anonymous(),
            tail.clone(),
            current_ctor_eq.clone(),
            BinderInfo::Default,
        ),
        None => current_ctor_eq.clone(),
    };

    // Close all later `args2_new` binders into `generalized_rest` so `Eq.rec`
    // rewrites dependent later fields, later `HEq` hypotheses, and `ctor_eq`
    // simultaneously.
    let later_decls: Vec<LocalDecl> = later.iter().map(|(_, d)| d.clone()).collect();
    let generalized_rest = build.close(&later_decls, rest_goal.clone(), false)?;

    // Motive: `fun (x : a1.type_) (_ : Eq a1 x) => generalized_rest[a2 := x]`.
    let x_local = build.local(a2.user_name.clone(), a1.type_.clone(), BinderInfo::Default)?;
    let eq_x_ty = app(
        Expr::const_(Name::from_components(["Eq"]), vec![cur.level.clone()]),
        [a1.type_.clone(), fv(a1), fv(&x_local)],
    );
    let h_x_local = build.local(Name::from_components(["h"]), eq_x_ty, BinderInfo::Default)?;
    let mut subst_x = HashMap::with_capacity(1);
    subst_x.insert(a2.id.clone(), fv(&x_local));
    let motive_body = subst_fvars(&mut build.work, &generalized_rest, &subst_x)?;
    let motive = build.close(&[x_local, h_x_local], motive_body, true)?;

    // Build `base_proof : motive a1 (Eq.refl a1)` by substituting `a2 := a1`
    // in all later `args2_new` types, remaining `current_eqs`, and `ctor_eq`,
    // introducing fresh locals for `later`, and recursing to `step + 1`.
    let mut subst_base = HashMap::with_capacity(1 + later.len());
    subst_base.insert(a2.id.clone(), fv(a1));
    let mut next_args2_new: Vec<(usize, LocalDecl)> = Vec::with_capacity(args2_new.len());
    for (idx, decl) in &args2_new[..=a2_pos] {
        next_args2_new.push((*idx, decl.clone()));
    }
    let mut fresh_later_decls = Vec::with_capacity(later.len());
    for (idx, decl) in later {
        let new_ty = subst_fvars(&mut build.work, &decl.type_, &subst_base)?;
        let fresh = build.local(decl.user_name.clone(), new_ty, decl.binder_info)?;
        subst_base.insert(decl.id.clone(), fv(&fresh));
        fresh_later_decls.push(fresh.clone());
        next_args2_new.push((*idx, fresh));
    }
    let mut next_eqs = Vec::with_capacity(current_eqs.len());
    for (j, eq) in current_eqs.iter().enumerate() {
        if j <= step {
            next_eqs.push(eq.clone());
        } else {
            next_eqs.push(subst_fvars(&mut build.work, eq, &subst_base)?);
        }
    }
    let next_ctor_eq = subst_fvars(&mut build.work, current_ctor_eq, &subst_base)?;
    let inner_base = build_inj_eq_reverse(
        build,
        step + 1,
        kept,
        args1,
        &next_args2_new,
        &next_eqs,
        &next_ctor_eq,
        ind_level,
        result_type,
        lhs,
        has_inj_eq_helper,
    )?;
    let base_proof = build.close(&fresh_later_decls, inner_base, true)?;

    // Construct `fun (h_i : eq_i) => (@Eq.rec.{0, u} a1.type_ a1 motive base_proof a2 h_eq_i) later...`.
    let h_i = build.local(
        Name::from_components(["h"]),
        eq_i.clone(),
        BinderInfo::Default,
    )?;
    let h_eq_i = if cur.is_heq {
        app(
            Expr::const_(
                Name::from_components(["eq_of_heq"]),
                vec![cur.level.clone()],
            ),
            [a1.type_.clone(), fv(a1), fv(&a2), fv(&h_i)],
        )
    } else {
        fv(&h_i)
    };
    let eq_rec = app(
        Expr::const_(
            Name::from_components(["Eq", "rec"]),
            vec![Level::zero(), cur.level.clone()],
        ),
        [
            a1.type_.clone(),
            fv(a1),
            motive,
            base_proof,
            fv(&a2),
            h_eq_i,
        ],
    );
    let applied = app(eq_rec, later_decls.iter().map(fv));
    let curried = build.close(&[h_i], applied, true)?;

    match tail_and {
        None => Ok(curried),
        Some(tail) => {
            if has_inj_eq_helper {
                Ok(app(
                    Expr::const_(Name::from_components(["Lean", "injEq_helper"]), vec![]),
                    [eq_i, tail, current_ctor_eq.clone(), curried],
                ))
            } else {
                // Fallback when `Lean.injEq_helper` is absent:
                // `fun (h_and : eq_i ∧ tail) => @And.rec eq_i tail (fun _ => current_ctor_eq) curried h_and`.
                let h_and = build.local(
                    Name::from_components(["h"]),
                    app(
                        Expr::const_(Name::from_components(["And"]), vec![]),
                        [eq_i.clone(), tail.clone()],
                    ),
                    BinderInfo::Default,
                )?;
                let and_motive = Expr::lam(
                    Name::anonymous(),
                    h_and.type_.clone(),
                    current_ctor_eq.clone(),
                    BinderInfo::Default,
                );
                let body = app(
                    Expr::const_(Name::from_components(["And", "rec"]), vec![]),
                    [eq_i, tail, and_motive, curried, fv(&h_and)],
                );
                build.close(&[h_and], body, true)
            }
        }
    }
}

/// Generate `<ctor>.inj` and `<ctor>.injEq` for a single constructor, if eligible.
pub fn constructor_injective_declarations<'a, F>(
    inductive: &InductiveVal,
    ctor: &ConstructorVal,
    budget: RecordBudget,
    lookup_const: F,
) -> Result<Option<ConstructorInjectiveCandidates>, AuxiliaryError>
where
    F: Fn(&Name) -> Option<&'a ConstantInfo>,
{
    if inductive.is_unsafe || ctor.num_fields == 0 {
        return Ok(None);
    }
    let mut work = Builder {
        remaining: budget.max_nodes,
    };
    work.scan(&inductive.base.type_, &HashSet::new(), &Name::anonymous())?;
    work.scan(&ctor.base.type_, &HashSet::new(), &Name::anonymous())?;
    if is_prop_former(&mut work, &inductive.base.type_)? {
        return Ok(None);
    }
    let mut build = Build {
        work,
        remaining_binders: budget.max_binders,
        next: 0,
    };
    let clean_type = elim_opt_param(&mut build.work, &ctor.base.type_)?;
    let (params, after_params) =
        bounded_telescope(&mut build, &clean_type, ctor.num_params as usize)?;
    let (args1, result_type) = forall_telescope_reducing(&mut build, &after_params, &lookup_const)?;
    if args1.len() != ctor.num_fields as usize {
        return Err(AuxiliaryError::InvalidTelescope);
    }

    let mut lctx_map: HashMap<FVarId, &LocalDecl> =
        HashMap::with_capacity(params.len() + args1.len());
    for local in params.iter().chain(args1.iter()) {
        lctx_map.insert(local.id.clone(), local);
    }

    let mut reused = Vec::with_capacity(args1.len());
    for arg1 in &args1 {
        reused.push(occurs_or_in_type(
            &mut build.work,
            &lctx_map,
            &arg1.id,
            &result_type,
        )?);
    }

    let mut args2 = Vec::with_capacity(args1.len());
    let mut args2_new: Vec<(usize, LocalDecl)> = Vec::new();
    let mut cursor = after_params;
    for (i, arg1) in args1.iter().enumerate() {
        build.work.tick()?;
        let reduced = whnf_for_sort(&mut build.work, cursor, &lookup_const)?;
        let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            ..
        } = reduced.node()
        else {
            return Err(AuxiliaryError::InvalidTelescope);
        };
        if reused[i] {
            args2.push(arg1.clone());
            cursor = body
                .subst_loose(0, &[fv(arg1)])
                .map_err(|_| AuxiliaryError::InvalidTelescope)?;
        } else {
            let arg2 = build.local(
                binder_name.clone(),
                binder_type.clone(),
                BinderInfo::Default,
            )?;
            args2.push(arg2.clone());
            args2_new.push((i, arg2.clone()));
            cursor = body
                .subst_loose(0, &[fv(&arg2)])
                .map_err(|_| AuxiliaryError::InvalidTelescope)?;
        }
    }

    let mut all_locals = Vec::with_capacity(params.len() + args1.len() + args2_new.len());
    all_locals.extend(params.iter().cloned());
    all_locals.extend(args1.iter().cloned());
    all_locals.extend(args2_new.iter().map(|(_, d)| d.clone()));

    let mut is_prop_field = Vec::with_capacity(args1.len());
    let mut prop_fvar_map: HashMap<FVarId, Expr> = HashMap::new();
    let mut kept_eqs: Vec<KeptEq> = Vec::new();

    for i in 0..args1.len() {
        build.work.tick()?;
        let ty1 = &args1[i].type_;
        let u1 = infer_sort_level(&mut build, &all_locals, ty1, &lookup_const)?;
        let is_prop = u1.normalize().is_zero();
        is_prop_field.push(is_prop);
        if reused[i] {
            continue;
        }
        let ty2_irrel = subst_fvars(&mut build.work, &args2[i].type_, &prop_fvar_map)?;
        let same_ty = is_def_eq_types(&mut build, &all_locals, ty1, &ty2_irrel, &lookup_const)?;
        if is_prop {
            if same_ty {
                prop_fvar_map.insert(args2[i].id.clone(), fv(&args1[i]));
            }
            continue;
        }
        let (eq_expr, is_heq) = if same_ty {
            (
                app(
                    Expr::const_(Name::from_components(["Eq"]), vec![u1.clone()]),
                    [ty1.clone(), fv(&args1[i]), fv(&args2[i])],
                ),
                false,
            )
        } else {
            (
                app(
                    Expr::const_(Name::from_components(["HEq"]), vec![u1.clone()]),
                    [
                        ty1.clone(),
                        fv(&args1[i]),
                        args2[i].type_.clone(),
                        fv(&args2[i]),
                    ],
                ),
                true,
            )
        };
        kept_eqs.push(KeptEq {
            field_idx: i,
            level: u1,
            expr: eq_expr,
            is_heq,
        });
    }

    let eq_exprs: Vec<Expr> = kept_eqs.iter().map(|k| k.expr.clone()).collect();
    let Some(and_eqs) = fold_and(&eq_exprs) else {
        return Ok(None);
    };

    let us: Vec<Level> = ctor
        .base
        .level_params
        .iter()
        .cloned()
        .map(Level::param)
        .collect();
    let ctor_const = Expr::const_(ctor.base.name.clone(), us.clone());
    let lhs = app(
        ctor_const.clone(),
        params.iter().chain(args1.iter()).map(fv),
    );
    let rhs = app(ctor_const, params.iter().chain(args2.iter()).map(fv));
    let ind_level = infer_sort_level(&mut build, &all_locals, &result_type, &lookup_const)?;
    let ctor_eq = app(
        Expr::const_(Name::from_components(["Eq"]), vec![ind_level.clone()]),
        [result_type.clone(), lhs.clone(), rhs.clone()],
    );

    // Build `<ctor>.inj` type: all `params`, `args1`, `args2_new` are implicit.
    let mut inj_locals = all_locals.clone();
    for local in &mut inj_locals {
        local.binder_info = BinderInfo::Implicit;
    }
    let inj_body = Expr::forall_e(
        Name::anonymous(),
        ctor_eq.clone(),
        and_eqs.clone(),
        BinderInfo::Default,
    );
    let inj_type = build.close(&inj_locals, inj_body, false)?;

    // Build `<ctor>.injEq` type: `params` and `args1` keep original binder infos,
    // `args2_new` are default.
    let level_one = Level::succ(Level::zero()).map_err(|_| AuxiliaryError::ResourceLimit)?;
    let inj_eq_body = app(
        Expr::const_(Name::from_components(["Eq"]), vec![level_one]),
        [Expr::sort(Level::zero()), ctor_eq.clone(), and_eqs.clone()],
    );
    let inj_eq_type = build.close(&all_locals, inj_eq_body, false)?;

    // Build `<ctor>.inj` proof via `<ctor>.noConfusion` (if present).
    let inj_name = Name::str(ctor.base.name.clone(), "inj");
    let inj_eq_name = Name::str(ctor.base.name.clone(), "injEq");
    let nc_name = Name::str(ctor.base.name.clone(), "noConfusion");
    let inj_value = match lookup_const(&nc_name) {
        Some(ConstantInfo::Defn(nc_def)) => {
            let mut nc_levels = Vec::with_capacity(1 + us.len());
            nc_levels.push(Level::zero());
            nc_levels.extend(us.iter().cloned());
            if nc_def.base.level_params.len() != nc_levels.len() {
                return Err(AuxiliaryError::InvalidTelescope);
            }
            let mut nc_ty = subst_expr_level_params(
                &mut build.work,
                &nc_def.base.type_,
                &nc_def.base.level_params,
                &nc_levels,
            )?;
            let mut nc_app = Expr::const_(nc_name, nc_levels);
            let mut prefix_args = Vec::with_capacity(params.len() + 1 + args1.len() + args2.len());
            prefix_args.extend(params.iter().map(fv));
            prefix_args.push(and_eqs.clone());
            prefix_args.extend(args1.iter().map(fv));
            prefix_args.extend(args2.iter().map(fv));
            for arg in prefix_args {
                build.work.tick()?;
                let reduced = whnf_for_sort(&mut build.work, nc_ty, &lookup_const)?;
                let ExprNode::ForallE { body, .. } = reduced.node() else {
                    return Err(AuxiliaryError::InvalidTelescope);
                };
                nc_ty = body
                    .subst_loose(0, std::slice::from_ref(&arg))
                    .map_err(|_| AuxiliaryError::InvalidTelescope)?;
                nc_app = Expr::app(nc_app, arg);
            }
            // Remaining binders of `nc_ty`: `[idx_eq..., val_eq, k] -> P`.
            let (remaining, _) = forall_telescope_plain(&mut build, &nc_ty)?;
            if remaining.len() < 2 {
                return Err(AuxiliaryError::InvalidTelescope);
            }
            let h_eq = build.local(
                Name::from_components(["h"]),
                ctor_eq.clone(),
                BinderInfo::Default,
            )?;
            let k_decl = remaining.last().ok_or(AuxiliaryError::InvalidTelescope)?;
            let eq_binders = &remaining[..remaining.len() - 1];
            let last_eq_idx = eq_binders.len() - 1;
            for (idx, binder) in eq_binders.iter().enumerate() {
                build.work.tick()?;
                let Some((rel, lvls, eq_args)) = decompose_eq_or_heq(&binder.type_) else {
                    return Err(AuxiliaryError::InvalidTelescope);
                };
                let witness = if idx == last_eq_idx {
                    if rel == "Eq" {
                        fv(&h_eq)
                    } else {
                        app(
                            Expr::const_(
                                Name::from_components(["heq_of_eq"]),
                                vec![ind_level.clone()],
                            ),
                            [result_type.clone(), lhs.clone(), rhs.clone(), fv(&h_eq)],
                        )
                    }
                } else if rel == "Eq" {
                    app(
                        Expr::const_(Name::from_components(["Eq", "refl"]), lvls),
                        [eq_args[0].clone(), eq_args[1].clone()],
                    )
                } else {
                    app(
                        Expr::const_(Name::from_components(["HEq", "refl"]), lvls),
                        [eq_args[0].clone(), eq_args[1].clone()],
                    )
                };
                nc_app = Expr::app(nc_app, witness);
            }
            // Open continuation `k : eq_field_0 -> ... -> eq_field_{m-1} -> P`.
            let (k_hyps, _) = forall_telescope_plain(&mut build, &k_decl.type_)?;
            let mut field_to_k = HashMap::new();
            let mut k_pos = 0usize;
            for (field_idx, &is_prop) in is_prop_field.iter().enumerate() {
                if !is_prop {
                    field_to_k.insert(field_idx, k_pos);
                    k_pos += 1;
                }
            }
            if k_hyps.len() != k_pos {
                return Err(AuxiliaryError::InvalidTelescope);
            }
            let mut coerced = Vec::with_capacity(kept_eqs.len());
            for kept in &kept_eqs {
                let hyp = &k_hyps[field_to_k[&kept.field_idx]];
                let Some((rel, _, _)) = decompose_eq_or_heq(&hyp.type_) else {
                    return Err(AuxiliaryError::InvalidTelescope);
                };
                let hyp_is_heq = rel == "HEq";
                let term = match (hyp_is_heq, kept.is_heq) {
                    (false, false) | (true, true) => fv(hyp),
                    (true, false) => app(
                        Expr::const_(
                            Name::from_components(["eq_of_heq"]),
                            vec![kept.level.clone()],
                        ),
                        [
                            args1[kept.field_idx].type_.clone(),
                            fv(&args1[kept.field_idx]),
                            fv(&args2[kept.field_idx]),
                            fv(hyp),
                        ],
                    ),
                    (false, true) => app(
                        Expr::const_(
                            Name::from_components(["heq_of_eq"]),
                            vec![kept.level.clone()],
                        ),
                        [
                            args1[kept.field_idx].type_.clone(),
                            fv(&args1[kept.field_idx]),
                            fv(&args2[kept.field_idx]),
                            fv(hyp),
                        ],
                    ),
                };
                coerced.push(term);
            }
            // Fold right with `And.intro`.
            let mut k_body = coerced.pop().ok_or(AuxiliaryError::InvalidTelescope)?;
            let mut right_prop = eq_exprs
                .last()
                .ok_or(AuxiliaryError::InvalidTelescope)?
                .clone();
            for (term, left_prop) in coerced
                .into_iter()
                .rev()
                .zip(eq_exprs[..eq_exprs.len() - 1].iter().rev())
            {
                k_body = app(
                    Expr::const_(Name::from_components(["And", "intro"]), vec![]),
                    [left_prop.clone(), right_prop.clone(), term, k_body],
                );
                right_prop = app(
                    Expr::const_(Name::from_components(["And"]), vec![]),
                    [left_prop.clone(), right_prop],
                );
            }
            let k_lam = build.close(&k_hyps, k_body, true)?;
            nc_app = Expr::app(nc_app, k_lam);
            let mut lam_locals = inj_locals;
            lam_locals.push(h_eq);
            build.close(&lam_locals, nc_app, true)?
        }
        _ => return Ok(None),
    };

    // Build `<ctor>.injEq` proof via `Eq.propIntro (<ctor>.inj ...) rev`.
    let fwd = app(
        Expr::const_(inj_name.clone(), us),
        all_locals.iter().map(fv),
    );
    let has_inj_eq_helper =
        lookup_const(&Name::from_components(["Lean", "injEq_helper"])).is_some();
    let rev = build_inj_eq_reverse(
        &mut build,
        0,
        &kept_eqs,
        &args1,
        &args2_new,
        &eq_exprs,
        &ctor_eq,
        &ind_level,
        &result_type,
        &lhs,
        has_inj_eq_helper,
    )?;
    let prop_intro = app(
        Expr::const_(Name::from_components(["Eq", "propIntro"]), vec![]),
        [ctor_eq, and_eqs, fwd, rev],
    );
    let inj_eq_value = build.close(&all_locals, prop_intro, true)?;

    build
        .work
        .scan(&inj_type, &HashSet::new(), &Name::anonymous())?;
    build
        .work
        .scan(&inj_value, &HashSet::new(), &Name::anonymous())?;
    build
        .work
        .scan(&inj_eq_type, &HashSet::new(), &Name::anonymous())?;
    build
        .work
        .scan(&inj_eq_value, &HashSet::new(), &Name::anonymous())?;

    Ok(Some(ConstructorInjectiveCandidates {
        inj: TheoremVal {
            base: ConstantVal {
                name: inj_name.clone(),
                level_params: ctor.base.level_params.clone(),
                type_: inj_type,
            },
            value: inj_value,
            all: vec![inj_name],
        },
        inj_eq: TheoremVal {
            base: ConstantVal {
                name: inj_eq_name.clone(),
                level_params: ctor.base.level_params.clone(),
                type_: inj_eq_type,
            },
            value: inj_eq_value,
            all: vec![inj_eq_name],
        },
    }))
}

/// Generate `<ctor>.inj` and `<ctor>.injEq` for all eligible constructors of an
/// inductive family, in constructor declaration order.
pub fn injective_declarations<'a, F>(
    inductive: &InductiveVal,
    ctors: &[ConstructorVal],
    budget: RecordBudget,
    lookup_const: F,
) -> Result<Vec<ConstructorInjectiveCandidates>, AuxiliaryError>
where
    F: Fn(&Name) -> Option<&'a ConstantInfo>,
{
    let mut work = Builder {
        remaining: budget.max_nodes,
    };
    work.scan(&inductive.base.type_, &HashSet::new(), &Name::anonymous())?;
    if inductive.is_unsafe || is_prop_former(&mut work, &inductive.base.type_)? {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for ctor in ctors {
        if let Some(cands) =
            constructor_injective_declarations(inductive, ctor, budget, &lookup_const)?
        {
            out.push(cands);
        }
    }
    Ok(out)
}
