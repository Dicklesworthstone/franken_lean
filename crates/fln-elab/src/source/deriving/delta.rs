//! Delta deriving reuses an instance for a definition's value while retaining
//! the definition in the new instance's type. This is the unary-class slice of
//! `Lean/Elab/Deriving/Basic.lean`'s `mkInst` and `processDefDeriving`.
//!
//! Class applications with extra parameters need the pin's argument-position
//! search and instance-diamond check. Refuse those shapes here rather than
//! silently choosing an argument or borrowing a different parent dictionary.
use super::*;
use fln_env::constants::{DefinitionVal, TheoremVal};

fn typed(context: &mut Context, value: Expr) -> Result<Typed, NatDefinitionElabError> {
    let type_ = context
        .known_type(&value)?
        .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
    Ok(Typed { value, type_ })
}

fn unsupported_class(class: &Name) -> NatDefinitionElabError {
    failure(SourceInferenceError::Deriving(
        DerivingError::UnsupportedHandler(class.clone()),
    ))
}

/// Inspect the annotation before reduction: `outParam` is itself an identity.
/// `semiOutParam` is deliberately not excluded by the pinned delta handler.
fn out_param(context: &mut Context, domain: &Expr) -> Result<bool, NatDefinitionElabError> {
    let mut head = domain;
    loop {
        context.tick()?;
        match head.node() {
            ExprNode::MData { expr, .. } => head = expr,
            ExprNode::App { f, .. } => head = f,
            ExprNode::Const { name, .. } => return Ok(name == &named("outParam")),
            _ => return Ok(false),
        }
    }
}

fn unary_class(
    context: &mut Context,
    class: &Name,
    target: &Expr,
) -> Result<(Typed, Expr), NatDefinitionElabError> {
    let function = context.constant(class)?;
    let type_ = context.whnf(&function.type_)?;
    let ExprNode::ForallE {
        binder_type,
        binder_info: BinderInfo::Default,
        ..
    } = type_.node()
    else {
        return Err(unsupported_class(class));
    };
    if out_param(context, binder_type)? {
        return Err(unsupported_class(class));
    }
    let target = typed(context, target.clone())?;
    let applied = context.match_apply(function.clone(), target)?;
    let result_type = context.whnf(&applied.type_)?;
    if !matches!(result_type.node(), ExprNode::Sort { .. }) {
        return Err(unsupported_class(class));
    }
    // In particular, `DecidableEq` is an abbreviation for a telescope ending
    // in `Decidable`. Do not require the written handler itself to be a class.
    let Some((_, head)) = crate::instances::instance_telescope(&context.txn.env, &applied.value)
    else {
        return Err(unsupported_class(class));
    };
    if !context.instance_registry()?.is_class(&head) {
        return Err(unsupported_class(class));
    }
    Ok((function, applied.value))
}

fn dictionary(
    context: &mut Context,
    class: &Typed,
    value: &Expr,
) -> Result<Expr, NatDefinitionElabError> {
    let value = typed(context, value.clone())?;
    let applied = context.match_apply(class.clone(), value)?;
    let dictionary = context.instance_hole(applied.value.clone())?;
    Ok(context
        .finish(Typed {
            value: dictionary,
            type_: applied.value,
        })?
        .value)
}

pub(super) fn elaborate(
    context: &mut Context,
    definition: &DefinitionVal,
    class_name: &Name,
) -> Result<DerivedInstance, NatDefinitionElabError> {
    if definition.safety != DefinitionSafety::Safe {
        return Err(unsupported(&definition.base.name));
    }
    // A standalone command cannot capture unrelated section locals. Parameters
    // already captured by the definition are reopened from its checked body.
    context.txn.lctx = LocalContext::new();
    context.level_params = definition.base.level_params.clone();
    context.explicit_levels = 0;
    let levels = definition
        .base
        .level_params
        .iter()
        .cloned()
        .map(Level::param)
        .collect();
    let mut target = Expr::const_(definition.base.name.clone(), levels);
    let mut value = definition.value.clone();
    let mut parameters = Vec::new();
    // Open only actual lambdas, not every arrow in the declaration's type:
    // `def MyList := List` can derive a class on a type constructor.
    while let ExprNode::Lam {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = value.node()
    {
        context.tick()?;
        if parameters.len() >= crate::records::RecordBudget::default().max_binders {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        let id = FVarId(context.fresh_name()?);
        let argument = Expr::fvar(id.clone());
        let next = context.substitute(body, &argument)?;
        parameters.push(
            context
                .txn
                .lctx
                .add_param(id, binder_name.clone(), binder_type.clone(), *binder_info)
                .clone(),
        );
        target = Expr::app(target, argument);
        value = next;
    }
    let (class, expected) = unary_class(context, class_name, &target)?;
    // Try each underlying spelling before unfolding it further. Eager full
    // WHNF would skip a deliberately registered instance for an intermediate
    // alias; searching the original target could select a competing instance.
    let dictionary = loop {
        context.tick()?;
        value = context.reduce_source_core(&value, UnificationTransparency::Default, true)?;
        let mut trial = context.clone();
        let result = dictionary(&mut trial, &class, &value);
        context.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        match result {
            Ok(dictionary) => {
                *context = trial;
                break dictionary;
            }
            Err(error) if normal_failure(&error) => {
                let (head, _) = operators::spine(&value);
                let ExprNode::Const { name, .. } = head.node() else {
                    return Err(error);
                };
                let Some(ConstantInfo::Defn(next)) = context.txn.env.find(name).cloned() else {
                    return Err(error);
                };
                let unfolded = context.unfold_selected_definition(&value, &next)?;
                if unfolded == value {
                    return Err(error);
                }
                value = unfolded;
            }
            Err(error) => return Err(error),
        }
    };
    let instance = context.generated_instance_name(&parameters, &expected)?;
    let term = close(
        context,
        Typed {
            value: dictionary,
            type_: expected,
        },
        &parameters,
    )?;
    let sort = context
        .known_type(&term.type_)?
        .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
    let sort = context.whnf(&sort)?;
    let is_prop = matches!(sort.node(), ExprNode::Sort { level } if level.normalize().is_zero());
    if !is_prop && !context.source_scope.noncomputable_section {
        // Inspect the original dictionary before any compiler normalization can
        // inline a noncomputable dependency. No declaration has been published.
        context.check_compiled_recursors(&term)?;
    }
    let base = ConstantVal {
        name: instance.clone(),
        level_params: context.declaration_levels(&[term.type_.clone(), term.value.clone()])?,
        type_: term.type_,
    };
    let declaration = if is_prop {
        Declaration::Thm(TheoremVal {
            base,
            value: term.value,
            all: vec![instance.clone()],
        })
    } else {
        Declaration::Defn(DefinitionVal {
            base,
            value: term.value,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![instance.clone()],
        })
    };
    Ok(DerivedInstance {
        declarations: vec![declaration],
        instance,
    })
}
