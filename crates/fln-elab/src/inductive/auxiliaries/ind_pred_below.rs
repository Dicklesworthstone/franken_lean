//! Native `below`, `below.casesOn`, and `brecOn` candidates for recursive
//! inductive predicates (`Prop`-valued inductive families).
//!
//! Algorithm: vendored `Lean/Meta/IndPredBelow.lean` (`mkBelow`,
//! `mkBelowInductives`, `mkBRecOn`, lines 32–235). Unlike data-family
//! course-of-values recursion (`course_of_values.rs`), an inductive predicate
//! cannot eliminate into `Type` to build a `PProd` tuple of proofs; instead,
//! each `<I>.below` is itself an inductive predicate whose constructors carry
//! both nested `<I>.below` witnesses and motive proofs, paired with
//! `<I>.below.casesOn` and a theorem `<I>.brecOn`.
//!
//! These functions confer no admission or attribute authority: every generated
//! inductive block, `casesOn` definition, and `brecOn` theorem must pass
//! through both checking seats before publication.

use super::ctor_elim::subst_expr_level_params;
use super::*;
use crate::inductive::{ConstructorSpec, InductiveSpec, inductive_with_field_universes};
use fln_env::constants::TheoremVal;
use fln_kernel::Declaration;
use std::collections::HashMap;

/// Generated inductive-predicate `<I>.below` block, its `<I>.below.casesOn`
/// definitions, and its `<I>.brecOn` theorems.
#[derive(Debug, Clone)]
pub struct IndPredBelowCandidates {
    /// Mutual/single `Declaration::Inductive` defining `<I>.below` (and any
    /// nested `<first>.below_<k>`) together with constructors and `.rec`.
    pub below_block: Declaration,
    /// `<below>.casesOn` definitions (marked `@[reducible]` and `auxRec`,
    /// not `protected`, matching `Lean.mkCasesOn` at `IndPredBelow.lean:133`).
    pub cases_on: Vec<DefinitionVal>,
    /// `<I>.brecOn` (and any nested `<first>.brecOn_<k>`) theorems.
    pub brec_on: Vec<TheoremVal>,
}

fn is_prop_former(work: &mut Builder, inductive: &InductiveVal) -> Result<bool, AuxiliaryError> {
    let mut cursor = &inductive.base.type_;
    loop {
        work.tick()?;
        match cursor.node() {
            ExprNode::ForallE { body, .. } => cursor = body,
            ExprNode::MData { expr, .. } => cursor = expr,
            ExprNode::Sort { level } => return Ok(level.is_zero()),
            _ => return Ok(false),
        }
    }
}

fn spine(build: &mut Build, term: &Expr) -> Result<(Expr, Vec<Expr>), AuxiliaryError> {
    let mut head = term;
    let mut args = Vec::new();
    while let ExprNode::App { f, a } = head.node() {
        build.work.tick()?;
        args.push(a.clone());
        head = f;
    }
    args.reverse();
    Ok((head.clone(), args))
}

/// Replace `motive_param` with `Level::zero()` across an expression iteratively.
fn instantiate_zero_level_param(
    work: &mut Builder,
    expr: &Expr,
    param: &Name,
) -> Result<Expr, AuxiliaryError> {
    subst_expr_level_params(work, expr, std::slice::from_ref(param), &[Level::zero()])
}

/// If `ty` is `(x₁ : A₁) → ... → motive_i args...`, return `Some(i)`.
fn is_ih(
    work: &mut Builder,
    ty: &Expr,
    motive_to_idx: &HashMap<FVarId, usize>,
) -> Result<Option<usize>, AuxiliaryError> {
    let mut cursor = ty;
    loop {
        work.tick()?;
        match cursor.node() {
            ExprNode::ForallE { body, .. } => cursor = body,
            ExprNode::MData { expr, .. } => cursor = expr,
            _ => break,
        }
    }
    while let ExprNode::App { f, .. } = cursor.node() {
        work.tick()?;
        cursor = f;
    }
    match cursor.node() {
        ExprNode::FVar { id } => Ok(motive_to_idx.get(id).copied()),
        _ => Ok(None),
    }
}

/// Build `@<below_names[idx]> params... motives...`.
fn below_app_of_idx(
    below_names: &[Name],
    levels: &[Level],
    params: &[LocalDecl],
    motives: &[LocalDecl],
    idx: usize,
) -> Expr {
    app(
        Expr::const_(below_names[idx].clone(), levels.to_vec()),
        params.iter().chain(motives).map(fv),
    )
}

/// Iteratively replace the head motive FVar in `ty` with `@<below_names[i]> params... motives...`
/// (`IndPredBelow.lean:71-75`, `ihTypeToBelowType`).
fn ih_type_to_below_type(
    work: &mut Builder,
    ty: &Expr,
    below_names: &[Name],
    levels: &[Level],
    params: &[LocalDecl],
    motives: &[LocalDecl],
    motive_to_idx: &HashMap<FVarId, usize>,
) -> Result<Expr, AuxiliaryError> {
    enum Frame<'a> {
        Forall(&'a Name, &'a Expr, BinderInfo),
        App(&'a Expr),
    }
    let mut frames = Vec::new();
    let mut cur = ty;
    loop {
        work.tick()?;
        match cur.node() {
            ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                frames.push(Frame::Forall(binder_name, binder_type, *binder_info));
                cur = body;
            }
            ExprNode::App { f, a } => {
                frames.push(Frame::App(a));
                cur = f;
            }
            ExprNode::FVar { id } => {
                let Some(&idx) = motive_to_idx.get(id) else {
                    return Err(AuxiliaryError::InvalidTelescope);
                };
                let mut rebuilt = below_app_of_idx(below_names, levels, params, motives, idx);
                while let Some(frame) = frames.pop() {
                    work.tick()?;
                    rebuilt = match frame {
                        Frame::Forall(name, domain, bi) => {
                            Expr::forall_e(name.clone(), domain.clone(), rebuilt, bi)
                        }
                        Frame::App(arg) => Expr::app(rebuilt, arg.clone()),
                    };
                }
                return Ok(rebuilt);
            }
            _ => return Err(AuxiliaryError::InvalidTelescope),
        }
    }
}

/// Open the `ForallE` prefix of `expr` up to `limit` binders (or all `ForallE`
/// binders when `limit` is `None`).
fn open_foralls(
    build: &mut Build,
    expr: &Expr,
    limit: Option<usize>,
) -> Result<(Vec<LocalDecl>, Expr), AuxiliaryError> {
    let mut locals = Vec::new();
    let mut current = expr.clone();
    loop {
        if limit.is_some_and(|n| locals.len() >= n) {
            break;
        }
        build.work.tick()?;
        let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = current.node()
        else {
            break;
        };
        let local = build.local(binder_name.clone(), binder_type.clone(), *binder_info)?;
        let next = body
            .subst_loose(0, &[fv(&local)])
            .map_err(|_| AuxiliaryError::InvalidTelescope)?;
        locals.push(local);
        current = next;
    }
    Ok((locals, current))
}

/// Generate `<I>.below`, `<I>.below.casesOn`, and `<I>.brecOn` for the first
/// member of a safe recursive inductive predicate block (`IndPredBelow.lean:211-235`).
///
/// Returns `Ok(None)` when `inductive` is not a safe recursive inductive
/// predicate or is not the first member of its block (`inductive.all[0]`).
pub fn ind_pred_below_declarations(
    inductive: &InductiveVal,
    recursor: &RecursorVal,
    budget: RecordBudget,
) -> Result<Option<IndPredBelowCandidates>, AuxiliaryError> {
    if inductive.is_unsafe
        || !inductive.is_rec
        || inductive.all.first() != Some(&inductive.base.name)
    {
        return Ok(None);
    }
    let mut build = Build::new(budget, recursor)?;
    if !is_prop_former(&mut build.work, inductive)? {
        return Ok(None);
    }
    let level_params = &inductive.base.level_params;
    let large_elim = recursor.base.level_params.len() > level_params.len();
    if large_elim {
        if recursor.base.level_params.len() != level_params.len() + 1
            || recursor.base.level_params[1..] != level_params[..]
        {
            return Err(AuxiliaryError::InconsistentFamily);
        }
    } else if recursor.base.level_params != *level_params {
        return Err(AuxiliaryError::InconsistentFamily);
    }
    let t = if large_elim {
        instantiate_zero_level_param(
            &mut build.work,
            &recursor.base.type_,
            &recursor.base.level_params[0],
        )?
    } else {
        recursor.base.type_.clone()
    };

    let n_params = recursor.num_params as usize;
    let n_motives = recursor.num_motives as usize;
    let n_minors = recursor.num_minors as usize;
    let prefix_count = n_params
        .checked_add(n_motives)
        .and_then(|n| n.checked_add(n_minors))
        .ok_or(AuxiliaryError::ResourceLimit)?;
    let (prefix, _) = open_foralls(&mut build, &t, Some(prefix_count))?;
    if prefix.len() != prefix_count {
        return Err(AuxiliaryError::InvalidTelescope);
    }

    let params = &prefix[..n_params];
    let motives = &prefix[n_params..n_params + n_motives];
    let minors = &prefix[n_params + n_motives..];

    let mut motive_to_idx = HashMap::with_capacity(n_motives);
    for (idx, motive) in motives.iter().enumerate() {
        motive_to_idx.insert(motive.id.clone(), idx);
    }

    let first = &inductive.base.name;
    let mut rec_names = Vec::with_capacity(n_motives);
    let mut below_names = Vec::with_capacity(n_motives);
    let mut brec_on_names = Vec::with_capacity(n_motives);
    for member in &inductive.all {
        rec_names.push(Name::str(member.clone(), "rec"));
        below_names.push(Name::str(member.clone(), "below"));
        brec_on_names.push(Name::str(member.clone(), "brecOn"));
    }
    for k in 1..=inductive.num_nested {
        rec_names.push(Name::str(first.clone(), format!("rec_{k}")));
        below_names.push(Name::str(first.clone(), format!("below_{k}")));
        brec_on_names.push(Name::str(first.clone(), format!("brecOn_{k}")));
    }
    if rec_names.len() != n_motives {
        return Err(AuxiliaryError::InconsistentFamily);
    }

    let levels: Vec<Level> = level_params.iter().cloned().map(Level::param).collect();
    let mut params_and_motives = Vec::with_capacity(n_params + n_motives);
    params_and_motives.extend_from_slice(params);
    params_and_motives.extend_from_slice(motives);

    // 1. Build `InductiveSpec` for each `<I>.below` family (`mkBelowInductive`).
    let mut specs = Vec::with_capacity(n_motives);
    let mut minor_idx = 0usize;
    let mut single_field_universes: Vec<Vec<Level>> = Vec::new();
    for motive_idx in 0..n_motives {
        let motive = &motives[motive_idx];
        let (mut indices, _) = open_foralls(&mut build, &motive.type_, None)?;
        // `toImplicit` (`IndPredBelow.lean:77-80`): every index binder before the
        // major premise becomes `BinderInfo::Implicit`.
        if indices.len() > 1 {
            let last = indices.len() - 1;
            for idx_decl in &mut indices[..last] {
                idx_decl.binder_info = BinderInfo::Implicit;
            }
        }
        let mut constructors = Vec::new();
        while minor_idx < minors.len() {
            let minor = &minors[minor_idx];
            let (minor_args, minor_body) = open_foralls(&mut build, &minor.type_, None)?;
            let (head, result_indices) = spine(&mut build, &minor_body)?;
            if head != fv(motive) {
                break;
            }
            let mut fields = Vec::with_capacity(minor_args.len() * 2);
            let mut field_univs = Vec::with_capacity(minor_args.len() * 2);
            for arg in &minor_args {
                if is_ih(&mut build.work, &arg.type_, &motive_to_idx)?.is_some() {
                    let below_ty = ih_type_to_below_type(
                        &mut build.work,
                        &arg.type_,
                        &below_names,
                        &levels,
                        params,
                        motives,
                        &motive_to_idx,
                    )?;
                    let ih_below = build.local(
                        Name::from_components(["ih"]),
                        below_ty,
                        BinderInfo::Default,
                    )?;
                    fields.push(ih_below);
                    field_univs.push(Level::zero());
                    fields.push(arg.clone());
                    field_univs.push(Level::zero());
                } else {
                    fields.push(arg.clone());
                    // For single-family Prop inductives with 1 constructor,
                    // `<I>.below` eliminates large iff `I` itself eliminates large.
                    field_univs.push(if large_elim {
                        Level::zero()
                    } else {
                        Level::one()
                    });
                }
            }
            constructors.push(ConstructorSpec {
                name: minor.user_name.clone(),
                fields,
                result_indices,
            });
            if n_motives == 1 {
                single_field_universes.push(field_univs);
            }
            minor_idx += 1;
        }
        specs.push(InductiveSpec {
            name: below_names[motive_idx].clone(),
            level_params: level_params.clone(),
            parameters: params_and_motives.clone(),
            indices,
            constructors,
            result_level: Level::zero(),
        });
    }

    let below_block = if specs.len() == 1 {
        inductive_with_field_universes(&specs[0], budget, &single_field_universes)
            .map_err(|_| AuxiliaryError::InvalidTelescope)?
    } else {
        crate::inductive::mutual::build_ind_pred_below_block(&specs, budget)
            .map_err(|_| AuxiliaryError::InvalidTelescope)?
    };

    // 2. Build `<below>.casesOn` for each family in `below_block` (`Lean.mkCasesOn`).
    let Declaration::Inductive(ref ind_block) = below_block else {
        return Err(AuxiliaryError::InvalidTelescope);
    };
    let mut cases_on = Vec::with_capacity(ind_block.types.len());
    for (family, family_rec) in ind_block.types.iter().zip(&ind_block.recursors) {
        cases_on.push(cases_on_declaration(
            family,
            family_rec,
            &ind_block.types,
            budget,
        )?);
    }

    // 3. Build `<I>.brecOn` theorems (`withBRecOnArgs` + `mkBRecOn`, lines 135-208).
    let mut new_minors = Vec::with_capacity(n_motives);
    for (i, motive) in motives.iter().enumerate() {
        let (majors, _) = open_foralls(&mut build, &motive.type_, None)?;
        let below_app = app(
            below_app_of_idx(&below_names, &levels, params, motives, i),
            majors.iter().map(fv),
        );
        let motive_app = app(fv(motive), majors.iter().map(fv));
        let arrow = Expr::forall_e(
            Name::anonymous(),
            below_app,
            motive_app,
            BinderInfo::Default,
        );
        let f_type = build.work.close(&majors, arrow, false, false)?;
        let f_name = Name::from_components([format!("F_{}", i + 1).as_str()]);
        new_minors.push(build.local(f_name, f_type, BinderInfo::Default)?);
    }

    let rec_motives: Vec<Expr> = (0..n_motives)
        .map(|i| below_app_of_idx(&below_names, &levels, params, motives, i))
        .collect();
    let mut rec_minors = Vec::with_capacity(minors.len());
    for minor in minors {
        let (minor_args, minor_body) = open_foralls(&mut build, &minor.type_, None)?;
        let (head, _) = spine(&mut build, &minor_body)?;
        let ExprNode::FVar { id: head_id } = head.node() else {
            return Err(AuxiliaryError::InvalidTelescope);
        };
        let Some(&motive_i) = motive_to_idx.get(head_id) else {
            return Err(AuxiliaryError::InvalidTelescope);
        };
        let below_ctor_name = below_names[motive_i].append_core(&minor.user_name);
        let mut vars = Vec::with_capacity(minor_args.len());
        let mut args = Vec::with_capacity(minor_args.len() * 2);
        for arg in &minor_args {
            if let Some(i_prime) = is_ih(&mut build.work, &arg.type_, &motive_to_idx)? {
                let below_ty = ih_type_to_below_type(
                    &mut build.work,
                    &arg.type_,
                    &below_names,
                    &levels,
                    params,
                    motives,
                    &motive_to_idx,
                )?;
                let new_ih =
                    build.local(Name::from_components(["ih"]), below_ty, BinderInfo::Default)?;
                let (ih_args, ih_body) = open_foralls(&mut build, &arg.type_, None)?;
                let (_, ih_spine_args) = spine(&mut build, &ih_body)?;
                let proof_body = Expr::app(
                    app(fv(&new_minors[i_prime]), ih_spine_args),
                    app(fv(&new_ih), ih_args.iter().map(fv)),
                );
                let proof = build.work.close(&ih_args, proof_body, true, false)?;
                vars.push(new_ih.clone());
                args.push(fv(&new_ih));
                args.push(proof);
            } else {
                vars.push(arg.clone());
                args.push(fv(arg));
            }
        }
        let below_ctor = Expr::const_(below_ctor_name, levels.clone());
        let ctor_proof = app(
            app(
                app(below_ctor, params.iter().map(fv)),
                motives.iter().map(fv),
            ),
            args,
        );
        rec_minors.push(build.work.close(&vars, ctor_proof, true, false)?);
    }

    let mut proof_args = Vec::with_capacity(n_params + n_motives + minors.len());
    proof_args.extend(params.iter().map(fv));
    proof_args.extend(rec_motives);
    proof_args.extend(rec_minors);

    let mut rec_lparams = Vec::with_capacity(levels.len() + usize::from(large_elim));
    if large_elim {
        rec_lparams.push(Level::zero());
    }
    rec_lparams.extend(levels.iter().cloned());

    let mut brec_on = Vec::with_capacity(n_motives);
    for i in 0..n_motives {
        let motive = &motives[i];
        let (mut majors, _) = open_foralls(&mut build, &motive.type_, None)?;
        if majors.len() > 1 {
            let last = majors.len() - 1;
            for major in &mut majors[..last] {
                major.binder_info = BinderInfo::Implicit;
            }
        }
        let rec_app = app(
            app(
                Expr::const_(rec_names[i].clone(), rec_lparams.clone()),
                proof_args.iter().cloned(),
            ),
            majors.iter().map(fv),
        );
        let proof_body = Expr::app(app(fv(&new_minors[i]), majors.iter().map(fv)), rec_app);
        let type_body = app(fv(motive), majors.iter().map(fv));

        let mut thm_vars =
            Vec::with_capacity(n_params + n_motives + majors.len() + new_minors.len());
        thm_vars.extend_from_slice(params);
        thm_vars.extend_from_slice(motives);
        thm_vars.extend(majors);
        thm_vars.extend_from_slice(&new_minors);

        let value = build.work.close(&thm_vars, proof_body, true, false)?;
        let type_ = build.work.close(&thm_vars, type_body, false, false)?;
        let thm_name = brec_on_names[i].clone();
        brec_on.push(TheoremVal {
            base: ConstantVal {
                name: thm_name.clone(),
                level_params: level_params.clone(),
                type_,
            },
            value,
            all: vec![thm_name],
        });
    }

    Ok(Some(IndPredBelowCandidates {
        below_block,
        cases_on,
        brec_on,
    }))
}
