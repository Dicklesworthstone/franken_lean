//! Native `ReflBEq` and `LawfulBEq` deriving handlers, built from checked recursors.
//!
//! Mirrors `Lean/Elab/Deriving/ReflBEq.lean` and `Lean/Elab/Deriving/LawfulBEq.lean`:
//! adds `[BEq param]` and `[ReflBEq param]` / `[LawfulBEq param]` hypotheses for
//! every type parameter where the class is well-typed, synthesizes `[BEq target]`
//! (and `[ReflBEq target]` for `LawfulBEq`), and constructs kernel-checked recursor
//! proofs without external tactics or axioms.
use super::*;
use fln_env::constants::{ConstructorVal, RecursorVal, TheoremVal};

fn typed(context: &mut Context, value: Expr) -> Result<Typed, NatDefinitionElabError> {
    let type_ = context
        .known_type(&value)?
        .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
    Ok(Typed { value, type_ })
}

fn call(
    context: &mut Context,
    name: &str,
    arguments: &[Typed],
) -> Result<Typed, NatDefinitionElabError> {
    let mut function = context.constant(&named(name))?;
    for argument in arguments {
        function = context.match_apply(function, argument.clone())?;
    }
    Ok(function)
}

fn local(
    context: &mut Context,
    name: Name,
    type_: Expr,
    binder_info: BinderInfo,
) -> Result<LocalDecl, NatDefinitionElabError> {
    let id = FVarId(context.fresh_name()?);
    Ok(context
        .txn
        .lctx
        .add_param(id, name, type_, binder_info)
        .clone())
}

fn value(local: &LocalDecl) -> Typed {
    Typed {
        value: Expr::fvar(local.id.clone()),
        type_: local.type_.clone(),
    }
}

fn open_binder(
    context: &mut Context,
    cursor: &mut Expr,
) -> Result<LocalDecl, NatDefinitionElabError> {
    let normalized = context.whnf(cursor)?;
    let ExprNode::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = normalized.node()
    else {
        return Err(failure(SourceInferenceError::ExpectedFunction));
    };
    let local = local(
        context,
        binder_name.clone(),
        binder_type.clone(),
        *binder_info,
    )?;
    *cursor = context.substitute(body, &Expr::fvar(local.id.clone()))?;
    Ok(local)
}

fn bind(
    context: &mut Context,
    mut term: Typed,
    locals: &[LocalDecl],
) -> Result<Typed, NatDefinitionElabError> {
    for local in locals.iter().rev() {
        context.tick()?;
        let domain = context.instantiate(&local.type_)?;
        term.value = Expr::lam(
            local.user_name.clone(),
            domain.clone(),
            term.value
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            local.binder_info,
        );
        term.type_ = Expr::forall_e(
            local.user_name.clone(),
            domain,
            term.type_
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            local.binder_info,
        );
    }
    context.finish(term)
}

fn bool_type() -> Expr {
    Expr::const_(named("Bool"), Vec::new())
}

fn is_proof(context: &mut Context, field: &LocalDecl) -> Result<bool, NatDefinitionElabError> {
    let sort = context
        .known_type(&field.type_)?
        .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
    Ok(matches!(context.whnf(&sort)?.node(), ExprNode::Sort { level } if level.is_zero()))
}

fn synth_instance(
    context: &mut Context,
    class_expr: Expr,
) -> Result<Typed, NatDefinitionElabError> {
    let hole = context.instance_hole(class_expr.clone())?;
    context.resolve_instances(true)?;
    Ok(Typed {
        value: context.instantiate(&hole)?,
        type_: class_expr,
    })
}

fn beq_class(context: &mut Context, carrier: &Expr) -> Result<Typed, NatDefinitionElabError> {
    let carrier = typed(context, carrier.clone())?;
    let class = call(context, "BEq", &[carrier])?;
    context.finish(class)
}

fn law_class(
    context: &mut Context,
    class_name: &str,
    carrier: &Expr,
    beq_inst: Typed,
) -> Result<Typed, NatDefinitionElabError> {
    let carrier = typed(context, carrier.clone())?;
    let class = call(context, class_name, &[carrier, beq_inst])?;
    context.finish(class)
}

fn eq_expr(
    context: &mut Context,
    ty: &Expr,
    lhs: Typed,
    rhs: Typed,
) -> Result<Typed, NatDefinitionElabError> {
    let ty = typed(context, ty.clone())?;
    call(context, "Eq", &[ty, lhs, rhs])
}

fn eq_true(context: &mut Context, b: Typed) -> Result<Typed, NatDefinitionElabError> {
    let yes = context.constant(&named("Bool.true"))?;
    eq_expr(context, &bool_type(), b, yes)
}

fn beq_app(
    context: &mut Context,
    carrier: &Expr,
    beq_inst: &Typed,
    lhs: Typed,
    rhs: Typed,
) -> Result<Typed, NatDefinitionElabError> {
    let carrier = typed(context, carrier.clone())?;
    call(context, "BEq.beq", &[carrier, beq_inst.clone(), lhs, rhs])
}

fn constructor_val(
    context: &mut Context,
    family: &InductiveVal,
    name: &Name,
    nfields: u32,
) -> Result<ConstructorVal, NatDefinitionElabError> {
    let Some(ConstantInfo::Ctor(constructor)) = context.txn.env.find(name).cloned() else {
        return Err(unsupported(&family.base.name));
    };
    if constructor.is_unsafe
        || constructor.induct != family.base.name
        || constructor.num_params != family.num_params
        || constructor.num_fields != nfields
        || !family.ctors.contains(name)
    {
        return Err(unsupported(&family.base.name));
    }
    Ok(constructor)
}

fn valid_recursor(
    context: &Context,
    family: &InductiveVal,
) -> Result<RecursorVal, NatDefinitionElabError> {
    if family.all.len() != 1 || family.num_nested != 0 {
        return Err(unsupported(&family.base.name));
    }
    let recursor_name = Name::str(family.base.name.clone(), "rec");
    let Some(ConstantInfo::Rec(metadata)) = context.txn.env.find(&recursor_name).cloned() else {
        return Err(unsupported(&family.base.name));
    };
    if metadata.is_unsafe
        || metadata.num_motives != 1
        || metadata.num_indices != 0
        || metadata.num_params != family.num_params
        || metadata.num_minors as usize != family.ctors.len()
        || metadata.rules.len() != family.ctors.len()
        || metadata.all != family.all
    {
        return Err(unsupported(&family.base.name));
    }
    Ok(metadata)
}

fn minor_type(context: &mut Context, function: &Typed) -> Result<Expr, NatDefinitionElabError> {
    let type_ = context.whnf(&function.type_)?;
    let ExprNode::ForallE { binder_type, .. } = type_.node() else {
        return Err(failure(SourceInferenceError::ExpectedFunction));
    };
    Ok(binder_type.clone())
}

struct Minor {
    fields: Vec<LocalDecl>,
    hypotheses: Vec<Option<LocalDecl>>,
    binders: Vec<LocalDecl>,
    result: Expr,
}

fn open_minor(
    context: &mut Context,
    family: &InductiveVal,
    constructor: &ConstructorVal,
    target: &Expr,
    type_: &Expr,
) -> Result<Minor, NatDefinitionElabError> {
    if constructor.num_fields as usize > crate::records::RecordBudget::default().max_binders {
        return Err(failure(SourceInferenceError::ResourceLimit));
    }
    let mut cursor = type_.clone();
    let mut fields = Vec::new();
    for _ in 0..constructor.num_fields {
        fields.push(open_binder(context, &mut cursor)?);
    }
    let mut binders = fields.clone();
    let mut hypotheses = Vec::new();
    for field in &fields {
        context.tick()?;
        let type_ = context.whnf(&field.type_)?;
        let mut head = &type_;
        while let ExprNode::App { f, .. } = head.node() {
            context.tick()?;
            head = f;
        }
        if matches!(head.node(), ExprNode::Const { name, .. } if name == &family.base.name) {
            context.constrain_type(&field.type_, target)?;
            let hypothesis = open_binder(context, &mut cursor)?;
            binders.push(hypothesis.clone());
            hypotheses.push(Some(hypothesis));
        } else {
            hypotheses.push(None);
        }
    }
    Ok(Minor {
        fields,
        hypotheses,
        binders,
        result: cursor,
    })
}

fn build_header(
    context: &mut Context,
    parameters: &[LocalDecl],
    law_name: &str,
) -> Result<Vec<LocalDecl>, NatDefinitionElabError> {
    let mut header = parameters.to_vec();
    let mut beq_params: Vec<(usize, LocalDecl, LocalDecl)> = Vec::new();
    for (index, parameter) in parameters.iter().enumerate() {
        if !matches!(
            context.whnf(&parameter.type_)?.node(),
            ExprNode::Sort { .. }
        ) {
            continue;
        }
        let mut trial = context.clone();
        let result = beq_class(&mut trial, &Expr::fvar(parameter.id.clone()));
        context.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        match result {
            Ok(class) => {
                *context = trial;
                let inst = local(
                    context,
                    named(&format!("inst{index}")),
                    class.value,
                    BinderInfo::InstImplicit,
                )?;
                beq_params.push((index, parameter.clone(), inst.clone()));
                header.push(inst);
            }
            Err(error) if normal_failure(&error) => {}
            Err(error) => return Err(error),
        }
    }
    for (index, parameter, beq_inst) in beq_params {
        let mut trial = context.clone();
        let result = law_class(
            &mut trial,
            law_name,
            &Expr::fvar(parameter.id.clone()),
            value(&beq_inst),
        );
        context.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        match result {
            Ok(class) => {
                *context = trial;
                header.push(local(
                    context,
                    named(&format!("instLaw{index}")),
                    class.value,
                    BinderInfo::InstImplicit,
                )?);
            }
            Err(error) if normal_failure(&error) => {}
            Err(error) => return Err(error),
        }
    }
    Ok(header)
}

#[derive(Clone)]
enum BoolAndShape {
    BoolAnd {
        left: Expr,
        right: Expr,
    },
    BoolRec {
        motive: Expr,
        left: Expr,
        right: Expr,
    },
    Cond {
        levels: Vec<Level>,
        ty: Expr,
        left: Expr,
        right: Expr,
    },
}

impl BoolAndShape {
    fn left(&self) -> &Expr {
        match self {
            Self::BoolAnd { left, .. } | Self::BoolRec { left, .. } | Self::Cond { left, .. } => {
                left
            }
        }
    }

    fn right(&self) -> &Expr {
        match self {
            Self::BoolAnd { right, .. }
            | Self::BoolRec { right, .. }
            | Self::Cond { right, .. } => right,
        }
    }

    fn with_left(&self, x: Expr) -> Expr {
        match self {
            Self::BoolAnd { right, .. } => Expr::app(
                Expr::app(Expr::const_(named("Bool.and"), Vec::new()), x),
                right.clone(),
            ),
            Self::BoolRec { motive, right, .. } => {
                let rec = Expr::const_(
                    named("Bool.rec"),
                    vec![Level::succ(Level::zero()).expect("depth 1 level")],
                );
                Expr::app(
                    Expr::app(
                        Expr::app(
                            Expr::app(rec, motive.clone()),
                            Expr::const_(named("Bool.false"), Vec::new()),
                        ),
                        right.clone(),
                    ),
                    x,
                )
            }
            Self::Cond {
                levels, ty, right, ..
            } => Expr::app(
                Expr::app(
                    Expr::app(
                        Expr::app(Expr::const_(named("cond"), levels.clone()), ty.clone()),
                        x,
                    ),
                    right.clone(),
                ),
                Expr::const_(named("Bool.false"), Vec::new()),
            ),
        }
    }
}

fn decompose_bool_and(expr: &Expr) -> Option<BoolAndShape> {
    let mut head = expr;
    let mut args = Vec::new();
    while let ExprNode::App { f, a } = head.node() {
        args.push(a);
        head = f;
    }
    args.reverse();
    let ExprNode::Const { name, levels } = head.node() else {
        return None;
    };
    if name == &named("Bool.and") && args.len() == 2 {
        return Some(BoolAndShape::BoolAnd {
            left: args[0].clone(),
            right: args[1].clone(),
        });
    }
    if name == &named("Bool.rec")
        && args.len() == 4
        && matches!(args[1].node(), ExprNode::Const { name, .. } if name == &named("Bool.false"))
    {
        return Some(BoolAndShape::BoolRec {
            motive: args[0].clone(),
            right: args[2].clone(),
            left: args[3].clone(),
        });
    }
    if name == &named("cond")
        && args.len() == 4
        && matches!(args[3].node(), ExprNode::Const { name, .. } if name == &named("Bool.false"))
    {
        return Some(BoolAndShape::Cond {
            levels: levels.clone(),
            ty: args[0].clone(),
            left: args[1].clone(),
            right: args[2].clone(),
        });
    }
    None
}

fn is_bool_true(expr: &Expr) -> bool {
    matches!(expr.node(), ExprNode::Const { name, .. } if name == &named("Bool.true"))
}

fn is_bool_false(expr: &Expr) -> bool {
    matches!(expr.node(), ExprNode::Const { name, .. } if name == &named("Bool.false"))
}

fn check_defeq(
    context: &mut Context,
    left: &Expr,
    right: &Expr,
) -> Result<bool, NatDefinitionElabError> {
    let mut trial = context.clone();
    let result = trial.constrain_type(left, right);
    context.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
    match result {
        Ok(()) => Ok(true),
        Err(error) if normal_failure(&error) => Ok(false),
        Err(error) => Err(error),
    }
}

fn prove_refl_bool(
    context: &mut Context,
    expr: &Expr,
    fields: &[LocalDecl],
    hypotheses: &[Option<LocalDecl>],
) -> Result<Typed, NatDefinitionElabError> {
    context.tick()?;
    let reduced = context.whnf(expr)?;
    if is_bool_true(&reduced) {
        let bool_ty = typed(context, bool_type())?;
        let yes = context.constant(&named("Bool.true"))?;
        return call(context, "Eq.refl", &[bool_ty, yes]);
    }
    if let Some(shape) = decompose_bool_and(&reduced) {
        let p_left = prove_refl_bool(context, shape.left(), fields, hypotheses)?;
        let p_right = prove_refl_bool(context, shape.right(), fields, hypotheses)?;
        let bool_ty = typed(context, bool_type())?;
        let yes = context.constant(&named("Bool.true"))?;
        let left_typed = Typed {
            value: shape.left().clone(),
            type_: bool_type(),
        };
        let symm_left = call(
            context,
            "Eq.symm",
            &[bool_ty.clone(), left_typed.clone(), yes.clone(), p_left],
        )?;
        let saved = context.txn.lctx.clone();
        let x = local(context, named("x"), bool_type(), BinderInfo::Default)?;
        let eq_yes_x = eq_expr(context, &bool_type(), yes.clone(), value(&x))?;
        let h_eq = local(context, named("h"), eq_yes_x.value, BinderInfo::Default)?;
        let motive_body_bool = Typed {
            value: shape.with_left(Expr::fvar(x.id.clone())),
            type_: bool_type(),
        };
        let motive_body = eq_true(context, motive_body_bool)?;
        let motive = bind(context, motive_body, &[x, h_eq])?;
        context.txn.lctx = saved;
        return call(
            context,
            "Eq.rec",
            &[bool_ty, yes, motive, p_right, left_typed, symm_left],
        );
    }
    let goal = eq_true(
        context,
        Typed {
            value: reduced.clone(),
            type_: bool_type(),
        },
    )?;
    for (field, hyp) in fields.iter().zip(hypotheses.iter()) {
        context.tick()?;
        if is_proof(context, field)? {
            continue;
        }
        if let Some(ih) = hyp {
            if check_defeq(context, &ih.type_, &goal.value)? {
                return Ok(value(ih));
            }
            continue;
        }
        let mut trial = context.clone();
        let attempt = (|| {
            let beq_ty = beq_class(&mut trial, &field.type_)?;
            let beq_inst = synth_instance(&mut trial, beq_ty.value)?;
            let refl_ty = law_class(&mut trial, "ReflBEq", &field.type_, beq_inst.clone())?;
            let refl_inst = synth_instance(&mut trial, refl_ty.value)?;
            let carrier = typed(&mut trial, field.type_.clone())?;
            let proof = call(
                &mut trial,
                "BEq.rfl",
                &[carrier, beq_inst, refl_inst, value(field)],
            )?;
            trial.constrain_type(&proof.type_, &goal.value)?;
            Ok(proof)
        })();
        context.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        match attempt {
            Ok(proof) => {
                *context = trial;
                return Ok(proof);
            }
            Err(error) if normal_failure(&error) => {}
            Err(error) => return Err(error),
        }
    }
    Err(failure(SourceInferenceError::ExpectedType))
}

fn constructor_app(
    context: &mut Context,
    ctor_name: &Name,
    parameters: &[LocalDecl],
    fields: &[LocalDecl],
) -> Result<Typed, NatDefinitionElabError> {
    let mut term = context.constant(ctor_name)?;
    for param in parameters {
        term = context.match_apply(term, value(param))?;
    }
    for field in fields {
        term = context.match_apply(term, value(field))?;
    }
    Ok(term)
}

fn bool_false_eq_true_elim(
    context: &mut Context,
    goal_prop: Expr,
    h: Typed,
) -> Result<Typed, NatDefinitionElabError> {
    let goal = typed(context, goal_prop)?;
    let no = context.constant(&named("Bool.false"))?;
    let yes = context.constant(&named("Bool.true"))?;
    call(context, "Bool.noConfusion", &[goal, no, yes, h])
}

struct CtorEqInput<'a> {
    target: &'a Expr,
    ctor_name: &'a Name,
    parameters: &'a [LocalDecl],
    fields_a: &'a [LocalDecl],
    field_eqs: &'a [Option<Typed>],
}

/// Build `C f_1 ... f_k = C g_1 ... g_k` from equalities `eq_i : f_i = g_i` for
/// every non-proof field, handling dependent proof fields via `Eq.rec` + proof
/// irrelevance once data fields are unified.
fn build_ctor_eq(
    context: &mut Context,
    input: &CtorEqInput<'_>,
    fields_b: &[LocalDecl],
    start: usize,
) -> Result<Typed, NatDefinitionElabError> {
    let CtorEqInput {
        target,
        ctor_name,
        parameters,
        fields_a,
        field_eqs,
    } = *input;
    // Advance past proof fields (resolved by proof irrelevance once data fields match).
    let mut idx = start;
    while idx < fields_a.len() && field_eqs[idx].is_none() {
        idx += 1;
    }
    if idx >= fields_a.len() {
        let lhs = constructor_app(context, ctor_name, parameters, fields_a)?;
        let rhs = constructor_app(context, ctor_name, parameters, fields_b)?;
        let goal = eq_expr(context, target, lhs.clone(), rhs)?;
        let target_typed = typed(context, target.clone())?;
        let refl = call(context, "Eq.refl", &[target_typed, lhs])?;
        context.constrain_type(&refl.type_, &goal.value)?;
        return Ok(refl);
    }
    let eq_i = field_eqs[idx]
        .as_ref()
        .expect("non-proof field equality")
        .clone();
    let f_i = &fields_a[idx];
    let g_i = &fields_b[idx];
    // Recurse with fields_b[idx] replaced by fields_a[idx] (the remaining g_j
    // after idx are abstracted in the motive so dependent proof fields retype).
    let remaining_b: Vec<LocalDecl> = fields_b[(idx + 1)..].to_vec();
    // Build the tail equality assuming fields_b[idx] == f_i.
    // Substitute g_i -> f_i in the remaining fields_b types and build the inner proof
    // inside a local context with freshly retyped remaining_b locals.
    let saved_lctx = context.txn.lctx.clone();
    let mut sub_fields_b = fields_b[..idx].to_vec();
    sub_fields_b.push(f_i.clone());
    let mut fresh_tail_locals: Vec<LocalDecl> = Vec::new();
    for orig in &remaining_b {
        let mut ty = orig.type_.clone();
        ty = ty
            .abstract_fvar(&g_i.id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        ty = context.substitute(&ty, &Expr::fvar(f_i.id.clone()))?;
        for (old, new_loc) in remaining_b.iter().zip(fresh_tail_locals.iter()) {
            ty = ty
                .abstract_fvar(&old.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            ty = context.substitute(&ty, &Expr::fvar(new_loc.id.clone()))?;
        }
        let loc = local(context, orig.user_name.clone(), ty, orig.binder_info)?;
        fresh_tail_locals.push(loc.clone());
        sub_fields_b.push(loc);
    }
    // Update subsequent field_eqs references to fresh_tail_locals if needed.
    // Note: non-dependent data fields' `eq_j : f_j = g_j` don't depend on g_i;
    // for dependent fields we still support any proof fields depending on g_i!
    let mut sub_eqs: Vec<Option<Typed>> = field_eqs.to_vec();
    // If any remaining non-proof field equality mentions g_i, bail cleanly rather
    // than producing an ill-scoped term (matching beq.rs's non-dependent data field rule).
    for (offset, eq_opt) in sub_eqs[(idx + 1)..].iter().enumerate() {
        if let Some(eq_term) = eq_opt {
            let orig = &remaining_b[offset];
            if eq_term
                .value
                .abstract_fvar(&g_i.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?
                .has_loose_bvar(0)
                || eq_term
                    .value
                    .abstract_fvar(&orig.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?
                    .has_loose_bvar(0)
            {
                // Rewrite g_i inside non-dependent case: only abstract proof fields!
                context.txn.lctx = saved_lctx;
                return build_nondep_ctor_eq(
                    context, target, ctor_name, parameters, fields_a, fields_b, field_eqs,
                );
            }
        }
    }
    let _ = &mut sub_eqs;
    let inner = build_ctor_eq(context, input, &sub_fields_b, idx + 1)?;
    let refl_branch = bind(context, inner, &fresh_tail_locals)?;
    context.txn.lctx = saved_lctx.clone();

    // Build motive: fun (x : T_i) (_ : f_i = x) => ∀ (tail with g_i ↦ x), C f = C (b[..idx], x, tail)
    let x = local(context, named("x"), f_i.type_.clone(), BinderInfo::Default)?;
    let eq_fi_x = eq_expr(context, &f_i.type_, value(f_i), value(&x))?;
    let h_eq = local(context, named("h"), eq_fi_x.value, BinderInfo::Default)?;
    let mut motive_fields_b = fields_b[..idx].to_vec();
    motive_fields_b.push(x.clone());
    let mut motive_tail: Vec<LocalDecl> = Vec::new();
    for orig in &remaining_b {
        let mut ty = orig.type_.clone();
        ty = ty
            .abstract_fvar(&g_i.id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        ty = context.substitute(&ty, &Expr::fvar(x.id.clone()))?;
        for (old, new_loc) in remaining_b.iter().zip(motive_tail.iter()) {
            ty = ty
                .abstract_fvar(&old.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            ty = context.substitute(&ty, &Expr::fvar(new_loc.id.clone()))?;
        }
        let loc = local(context, orig.user_name.clone(), ty, orig.binder_info)?;
        motive_tail.push(loc.clone());
        motive_fields_b.push(loc);
    }
    let lhs = constructor_app(context, ctor_name, parameters, fields_a)?;
    let rhs = constructor_app(context, ctor_name, parameters, &motive_fields_b)?;
    let mut motive_prop = eq_expr(context, target, lhs, rhs)?.value;
    for loc in motive_tail.iter().rev() {
        let dom = context.instantiate(&loc.type_)?;
        motive_prop = Expr::forall_e(
            loc.user_name.clone(),
            dom,
            motive_prop
                .abstract_fvar(&loc.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            loc.binder_info,
        );
    }
    let motive_body = typed(context, motive_prop)?;
    let motive = bind(context, motive_body, &[x, h_eq])?;
    context.txn.lctx = saved_lctx;

    let f_i_ty = typed(context, f_i.type_.clone())?;
    let mut result = call(
        context,
        "Eq.rec",
        &[f_i_ty, value(f_i), motive, refl_branch, value(g_i), eq_i],
    )?;
    for loc in &remaining_b {
        result = context.match_apply(result, value(loc))?;
    }
    Ok(result)
}

/// Fast path when all non-proof fields are non-dependent: rewrite one field at a
/// time on the RHS via `Eq.rec`, leaving proof fields unified by proof irrelevance
/// at the end (or if a proof field depends on an earlier data field, abstract only
/// proof fields in the motive).
fn build_nondep_ctor_eq(
    context: &mut Context,
    target: &Expr,
    ctor_name: &Name,
    parameters: &[LocalDecl],
    fields_a: &[LocalDecl],
    fields_b: &[LocalDecl],
    field_eqs: &[Option<Typed>],
) -> Result<Typed, NatDefinitionElabError> {
    // Collect non-proof indices.
    let data_indices: Vec<usize> = field_eqs
        .iter()
        .enumerate()
        .filter_map(|(i, eq)| eq.as_ref().map(|_| i))
        .collect();
    // Start with current_rhs = fields_a, step through each data field replacing f_i -> g_i.
    let lhs = constructor_app(context, ctor_name, parameters, fields_a)?;
    let mut current_rhs_fields = fields_a.to_vec();
    let target_typed = typed(context, target.clone())?;
    let mut proof = call(context, "Eq.refl", &[target_typed, lhs.clone()])?;
    for &idx in &data_indices {
        let eq_i = field_eqs[idx].as_ref().expect("data eq").clone();
        let f_i = &fields_a[idx];
        let g_i = &fields_b[idx];
        let saved = context.txn.lctx.clone();
        let x = local(context, named("x"), f_i.type_.clone(), BinderInfo::Default)?;
        let eq_fi_x = eq_expr(context, &f_i.type_, value(f_i), value(&x))?;
        let h_eq = local(context, named("h"), eq_fi_x.value, BinderInfo::Default)?;
        let mut step_fields = current_rhs_fields.clone();
        step_fields[idx] = x.clone();
        let rhs_x = constructor_app(context, ctor_name, parameters, &step_fields)?;
        let body = eq_expr(context, target, lhs.clone(), rhs_x)?;
        let motive = bind(context, body, &[x, h_eq])?;
        context.txn.lctx = saved;
        let f_i_ty = typed(context, f_i.type_.clone())?;
        proof = call(
            context,
            "Eq.rec",
            &[f_i_ty, value(f_i), motive, proof, value(g_i), eq_i],
        )?;
        current_rhs_fields[idx] = g_i.clone();
    }
    let final_rhs = constructor_app(context, ctor_name, parameters, fields_b)?;
    let final_goal = eq_expr(context, target, lhs, final_rhs)?;
    context.constrain_type(&proof.type_, &final_goal.value)?;
    Ok(proof)
}

#[allow(clippy::too_many_arguments)]
fn prove_lawful_same_ctor(
    context: &mut Context,
    target: &Expr,
    target_beq: &Typed,
    ctor_name: &Name,
    parameters: &[LocalDecl],
    fields_a: &[LocalDecl],
    ihs_a: &[Option<LocalDecl>],
    fields_b: &[LocalDecl],
    expr: &Expr,
    h: Typed,
    collected: &mut [Option<Typed>],
    goal_prop: &Expr,
) -> Result<Typed, NatDefinitionElabError> {
    context.tick()?;
    let reduced = context.whnf(expr)?;
    if is_bool_true(&reduced) {
        let input = CtorEqInput {
            target,
            ctor_name,
            parameters,
            fields_a,
            field_eqs: collected,
        };
        return build_ctor_eq(context, &input, fields_b, 0);
    }
    if is_bool_false(&reduced) {
        return bool_false_eq_true_elim(context, goal_prop.clone(), h);
    }
    if let Some(shape) = decompose_bool_and(&reduced) {
        let left_expr = shape.left().clone();
        let right_expr = shape.right().clone();
        let left_typed = Typed {
            value: left_expr.clone(),
            type_: bool_type(),
        };
        let saved = context.txn.lctx.clone();
        // Motive: fun (x : Bool) => (left = x) → (and(x, right) = true) → goal_prop
        let x = local(context, named("x"), bool_type(), BinderInfo::Default)?;
        let eq_lx = eq_expr(context, &bool_type(), left_typed.clone(), value(&x))?;
        let and_x = eq_true(
            context,
            Typed {
                value: shape.with_left(Expr::fvar(x.id.clone())),
                type_: bool_type(),
            },
        )?;
        let body_type = Expr::forall_e(
            Name::anonymous(),
            eq_lx.value,
            Expr::forall_e(
                Name::anonymous(),
                and_x.value,
                goal_prop.clone(),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let body_typed = typed(context, body_type)?;
        let motive = bind(context, body_typed, &[x])?;
        context.txn.lctx = saved.clone();

        // False branch: fun (_ : left = false) (hf : false = true) => Bool.noConfusion hf
        let no = context.constant(&named("Bool.false"))?;
        let yes = context.constant(&named("Bool.true"))?;
        let eq_l_false = eq_expr(context, &bool_type(), left_typed.clone(), no.clone())?;
        let eq_false_true = eq_expr(context, &bool_type(), no, yes.clone())?;
        let hl_f = local(context, named("hl"), eq_l_false.value, BinderInfo::Default)?;
        let hf = local(
            context,
            named("hf"),
            eq_false_true.value,
            BinderInfo::Default,
        )?;
        let false_body = bool_false_eq_true_elim(context, goal_prop.clone(), value(&hf))?;
        let false_branch = bind(context, false_body, &[hl_f, hf])?;
        context.txn.lctx = saved.clone();

        // True branch: fun (hl : left = true) (hr : right = true) =>
        //   extract equality from `left` using `hl`, then recurse on `right` using `hr`.
        let eq_l_true = eq_expr(context, &bool_type(), left_typed.clone(), yes)?;
        let eq_r_true = eq_true(
            context,
            Typed {
                value: right_expr.clone(),
                type_: bool_type(),
            },
        )?;
        let hl = local(context, named("hl"), eq_l_true.value, BinderInfo::Default)?;
        let hr = local(context, named("hr"), eq_r_true.value, BinderInfo::Default)?;
        let mut branch_collected = collected.to_owned();
        extract_field_eq(
            context,
            target,
            target_beq,
            fields_a,
            ihs_a,
            fields_b,
            &left_expr,
            value(&hl),
            &mut branch_collected,
        )?;
        let true_body = prove_lawful_same_ctor(
            context,
            target,
            target_beq,
            ctor_name,
            parameters,
            fields_a,
            ihs_a,
            fields_b,
            &right_expr,
            value(&hr),
            &mut branch_collected,
            goal_prop,
        )?;
        let true_branch = bind(context, true_body, &[hl, hr])?;
        context.txn.lctx = saved;

        let bool_ty = typed(context, bool_type())?;
        let refl_left = call(context, "Eq.refl", &[bool_ty, left_typed.clone()])?;
        let elim = call(
            context,
            "Bool.rec",
            &[motive, false_branch, true_branch, left_typed],
        )?;
        let elim = context.match_apply(elim, refl_left)?;
        return context.match_apply(elim, h);
    }

    // Single leaf comparison: extract its field equality and build the constructor equality.
    extract_field_eq(
        context, target, target_beq, fields_a, ihs_a, fields_b, &reduced, h, collected,
    )?;
    let input = CtorEqInput {
        target,
        ctor_name,
        parameters,
        fields_a,
        field_eqs: collected,
    };
    build_ctor_eq(context, &input, fields_b, 0)
}

#[allow(clippy::too_many_arguments)]
fn extract_field_eq(
    context: &mut Context,
    target: &Expr,
    target_beq: &Typed,
    fields_a: &[LocalDecl],
    ihs_a: &[Option<LocalDecl>],
    fields_b: &[LocalDecl],
    expr: &Expr,
    h: Typed,
    collected: &mut [Option<Typed>],
) -> Result<(), NatDefinitionElabError> {
    let reduced = context.whnf(expr)?;
    for i in 0..fields_a.len() {
        context.tick()?;
        if collected[i].is_some() || is_proof(context, &fields_a[i])? {
            continue;
        }
        if let Some(ih) = &ihs_a[i] {
            let expected_beq = beq_app(
                context,
                target,
                target_beq,
                value(&fields_a[i]),
                value(&fields_b[i]),
            )?;
            if check_defeq(context, &reduced, &expected_beq.value)? {
                let step = context.match_apply(value(ih), value(&fields_b[i]))?;
                let eq_proof = context.match_apply(step, h)?;
                collected[i] = Some(eq_proof);
                return Ok(());
            }
            continue;
        }
        let mut trial = context.clone();
        let attempt = (|| {
            let beq_ty = beq_class(&mut trial, &fields_a[i].type_)?;
            let beq_inst = synth_instance(&mut trial, beq_ty.value)?;
            let expected_beq = beq_app(
                &mut trial,
                &fields_a[i].type_,
                &beq_inst,
                value(&fields_a[i]),
                value(&fields_b[i]),
            )?;
            trial.constrain_type(&reduced, &expected_beq.value)?;
            let lawful_ty = law_class(
                &mut trial,
                "LawfulBEq",
                &fields_a[i].type_,
                beq_inst.clone(),
            )?;
            let lawful_inst = synth_instance(&mut trial, lawful_ty.value)?;
            let carrier = typed(&mut trial, fields_a[i].type_.clone())?;
            call(
                &mut trial,
                "LawfulBEq.eq_of_beq",
                &[
                    carrier,
                    beq_inst,
                    lawful_inst,
                    value(&fields_a[i]),
                    value(&fields_b[i]),
                    h.clone(),
                ],
            )
        })();
        context.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        match attempt {
            Ok(eq_proof) => {
                *context = trial;
                collected[i] = Some(eq_proof);
                return Ok(());
            }
            Err(error) if normal_failure(&error) => {}
            Err(error) => return Err(error),
        }
    }
    Err(failure(SourceInferenceError::ExpectedType))
}

pub(super) fn elaborate_refl_beq(
    context: &mut Context,
    family: &InductiveVal,
    parameters: &[LocalDecl],
    target: &Expr,
) -> Result<DerivedInstance, NatDefinitionElabError> {
    let metadata = valid_recursor(context, family)?;
    let header = build_header(context, parameters, "ReflBEq")?;
    let target_beq_ty = beq_class(context, target)?;
    let target_beq = synth_instance(context, target_beq_ty.value)?;
    let class = law_class(context, "ReflBEq", target, target_beq.clone())?;
    let instance = context.generated_instance_name(parameters, &class.value)?;

    // Build motive: fun x : target => (x == x) = true
    let saved = context.txn.lctx.clone();
    let x = local(context, named("x"), target.clone(), BinderInfo::Default)?;
    let beq_xx = beq_app(context, target, &target_beq, value(&x), value(&x))?;
    let motive_body = eq_true(context, beq_xx)?;
    let motive = bind(context, motive_body, &[x])?;
    context.txn.lctx = saved;

    let mut rec_call = context.constant(&Name::str(family.base.name.clone(), "rec"))?;
    for param in parameters {
        rec_call = context.match_apply(rec_call, value(param))?;
    }
    rec_call = context.match_apply(rec_call, motive)?;

    for rule in &metadata.rules {
        context.tick()?;
        let ctor = constructor_val(context, family, &rule.ctor, rule.nfields)?;
        let m_ty = minor_type(context, &rec_call)?;
        let saved = context.txn.lctx.clone();
        let branch = open_minor(context, family, &ctor, target, &m_ty)?;
        let ctor_term = constructor_app(context, &rule.ctor, parameters, &branch.fields)?;
        let lhs_beq = beq_app(context, target, &target_beq, ctor_term.clone(), ctor_term)?;
        let proof = prove_refl_bool(context, &lhs_beq.value, &branch.fields, &branch.hypotheses)?;
        context.constrain_type(&proof.type_, &branch.result)?;
        let minor = bind(context, proof, &branch.binders)?;
        rec_call = context.match_apply(rec_call, minor)?;
        context.txn.lctx = saved;
    }

    let a = local(context, named("a"), target.clone(), BinderInfo::Implicit)?;
    let body = context.match_apply(rec_call, value(&a))?;
    let rfl_proof = bind(context, body, &[a])?;
    let carrier = typed(context, target.clone())?;
    let dictionary = call(context, "ReflBEq.mk", &[carrier, target_beq, rfl_proof])?;
    context.constrain_type(&dictionary.type_, &class.value)?;
    let instance_term = close(context, dictionary, &header)?;

    let theorem = Declaration::Thm(TheoremVal {
        base: ConstantVal {
            name: instance.clone(),
            level_params: family.base.level_params.clone(),
            type_: instance_term.type_,
        },
        value: instance_term.value,
        all: vec![instance.clone()],
    });
    Ok(DerivedInstance {
        declarations: vec![theorem],
        instance,
    })
}

pub(super) fn elaborate_lawful_beq(
    context: &mut Context,
    family: &InductiveVal,
    parameters: &[LocalDecl],
    target: &Expr,
) -> Result<DerivedInstance, NatDefinitionElabError> {
    let metadata = valid_recursor(context, family)?;
    let header = build_header(context, parameters, "LawfulBEq")?;
    let target_beq_ty = beq_class(context, target)?;
    let target_beq = synth_instance(context, target_beq_ty.value)?;
    let target_refl_ty = law_class(context, "ReflBEq", target, target_beq.clone())?;
    let target_refl = synth_instance(context, target_refl_ty.value)?;
    let class = law_class(context, "LawfulBEq", target, target_beq.clone())?;
    let instance = context.generated_instance_name(parameters, &class.value)?;

    // Outer motive: fun a : target => ∀ (b : target), (a == b) = true → a = b
    let saved = context.txn.lctx.clone();
    let ma = local(context, named("a"), target.clone(), BinderInfo::Default)?;
    let mb = local(context, named("b"), target.clone(), BinderInfo::Default)?;
    let beq_ab = beq_app(context, target, &target_beq, value(&ma), value(&mb))?;
    let eq_ab_true = eq_true(context, beq_ab)?;
    let eq_ab = eq_expr(context, target, value(&ma), value(&mb))?;
    let outer_motive_prop = Expr::forall_e(
        named("b"),
        target.clone(),
        Expr::forall_e(
            Name::anonymous(),
            eq_ab_true
                .value
                .abstract_fvar(&mb.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            eq_ab
                .value
                .abstract_fvar(&mb.id, 1)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    let outer_motive_typed = typed(context, outer_motive_prop)?;
    let outer_motive = bind(context, outer_motive_typed, &[ma])?;
    context.txn.lctx = saved;

    let mut outer_rec = context.constant(&Name::str(family.base.name.clone(), "rec"))?;
    for param in parameters {
        outer_rec = context.match_apply(outer_rec, value(param))?;
    }
    outer_rec = context.match_apply(outer_rec, outer_motive)?;

    for rule_a in &metadata.rules {
        context.tick()?;
        let ctor_a = constructor_val(context, family, &rule_a.ctor, rule_a.nfields)?;
        let m_ty_a = minor_type(context, &outer_rec)?;
        let saved_a = context.txn.lctx.clone();
        let mut branch_a = open_minor(context, family, &ctor_a, target, &m_ty_a)?;
        let receiver_b = open_binder(context, &mut branch_a.result)?;
        context.constrain_type(&receiver_b.type_, target)?;
        let ctor_a_term = constructor_app(context, &rule_a.ctor, parameters, &branch_a.fields)?;

        // Inner motive: fun b : target => (C_a ... == b) = true → C_a ... = b
        let saved_m = context.txn.lctx.clone();
        let ib = local(context, named("b"), target.clone(), BinderInfo::Default)?;
        let beq_cab = beq_app(
            context,
            target,
            &target_beq,
            ctor_a_term.clone(),
            value(&ib),
        )?;
        let eq_cab_true = eq_true(context, beq_cab)?;
        let eq_cab = eq_expr(context, target, ctor_a_term.clone(), value(&ib))?;
        let inner_motive_prop = Expr::forall_e(
            Name::anonymous(),
            eq_cab_true.value,
            eq_cab.value,
            BinderInfo::Default,
        );
        let inner_motive_typed = typed(context, inner_motive_prop)?;
        let inner_motive = bind(context, inner_motive_typed, &[ib])?;
        context.txn.lctx = saved_m;

        let mut inner_rec = context.constant(&Name::str(family.base.name.clone(), "rec"))?;
        for param in parameters {
            inner_rec = context.match_apply(inner_rec, value(param))?;
        }
        inner_rec = context.match_apply(inner_rec, inner_motive)?;

        for rule_b in &metadata.rules {
            context.tick()?;
            let ctor_b = constructor_val(context, family, &rule_b.ctor, rule_b.nfields)?;
            let m_ty_b = minor_type(context, &inner_rec)?;
            let saved_b = context.txn.lctx.clone();
            let mut branch_b = open_minor(context, family, &ctor_b, target, &m_ty_b)?;
            let h_beq = open_binder(context, &mut branch_b.result)?;
            let ctor_b_term = constructor_app(context, &rule_b.ctor, parameters, &branch_b.fields)?;
            let goal_prop =
                eq_expr(context, target, ctor_a_term.clone(), ctor_b_term.clone())?.value;
            let body_b = if rule_a.ctor != rule_b.ctor {
                bool_false_eq_true_elim(context, goal_prop, value(&h_beq))?
            } else {
                let lhs_beq = beq_app(
                    context,
                    target,
                    &target_beq,
                    ctor_a_term.clone(),
                    ctor_b_term,
                )?;
                let mut collected = vec![None; branch_a.fields.len()];
                prove_lawful_same_ctor(
                    context,
                    target,
                    &target_beq,
                    &rule_a.ctor,
                    parameters,
                    &branch_a.fields,
                    &branch_a.hypotheses,
                    &branch_b.fields,
                    &lhs_beq.value,
                    value(&h_beq),
                    &mut collected,
                    &goal_prop,
                )?
            };
            context.constrain_type(&body_b.type_, &branch_b.result)?;
            branch_b.binders.push(h_beq);
            let minor_b = bind(context, body_b, &branch_b.binders)?;
            inner_rec = context.match_apply(inner_rec, minor_b)?;
            context.txn.lctx = saved_b;
        }

        let body_a = context.match_apply(inner_rec, value(&receiver_b))?;
        context.constrain_type(&body_a.type_, &branch_a.result)?;
        branch_a.binders.push(receiver_b);
        let minor_a = bind(context, body_a, &branch_a.binders)?;
        outer_rec = context.match_apply(outer_rec, minor_a)?;
        context.txn.lctx = saved_a;
    }

    let a = local(context, named("a"), target.clone(), BinderInfo::Implicit)?;
    let b = local(context, named("b"), target.clone(), BinderInfo::Implicit)?;
    let beq_ab = beq_app(context, target, &target_beq, value(&a), value(&b))?;
    let eq_ab_true = eq_true(context, beq_ab)?;
    let h = local(context, named("h"), eq_ab_true.value, BinderInfo::Default)?;
    let body = context.match_apply(outer_rec, value(&a))?;
    let body = context.match_apply(body, value(&b))?;
    let body = context.match_apply(body, value(&h))?;
    let eq_of_beq_proof = bind(context, body, &[a, b, h])?;
    let carrier = typed(context, target.clone())?;
    let dictionary = call(
        context,
        "LawfulBEq.mk",
        &[carrier, target_beq, target_refl, eq_of_beq_proof],
    )?;
    context.constrain_type(&dictionary.type_, &class.value)?;
    let instance_term = close(context, dictionary, &header)?;

    let theorem = Declaration::Thm(TheoremVal {
        base: ConstantVal {
            name: instance.clone(),
            level_params: family.base.level_params.clone(),
            type_: instance_term.type_,
        },
        value: instance_term.value,
        all: vec![instance.clone()],
    });
    Ok(DerivedInstance {
        declarations: vec![theorem],
        instance,
    })
}
