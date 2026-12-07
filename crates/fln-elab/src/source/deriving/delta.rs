//! Delta deriving reuses an instance for a definition's value while retaining
//! the definition in the new instance's type. Class applications follow
//! `Lean/Elab/Deriving/Basic.lean`'s `mkInst` and `processDefDeriving`: try every
//! explicit non-output parameter, synthesize the underlying dictionary, then
//! check dependent instance arguments again at the alias.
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum ParameterMode {
    Input,
    Output,
    SemiOutput,
}

/// Inspect annotations before reduction: both parameter markers are identities.
fn parameter_mode(
    context: &mut Context,
    domain: &Expr,
) -> Result<ParameterMode, NatDefinitionElabError> {
    let mut head = domain;
    loop {
        context.tick()?;
        match head.node() {
            ExprNode::MData { expr, .. } => head = expr,
            ExprNode::App { f, .. } => head = f,
            ExprNode::Const { name, .. } if name == &named("outParam") => {
                return Ok(ParameterMode::Output);
            }
            ExprNode::Const { name, .. } if name == &named("semiOutParam") => {
                return Ok(ParameterMode::SemiOutput);
            }
            _ => return Ok(ParameterMode::Input),
        }
    }
}

struct ClassArgument {
    value: Expr,
    domain: Expr,
    style: BinderInfo,
    mode: ParameterMode,
}

struct ClassApplication {
    head: Expr,
    arguments: Vec<ClassArgument>,
    type_: Expr,
}

fn class_application(
    context: &mut Context,
    class: &Name,
    syntax: Option<&Syntax>,
) -> Result<ClassApplication, NatDefinitionElabError> {
    let (function, supplied) = if let Some(syntax) = syntax {
        let term = context.term(syntax, None)?;
        context.flush(false)?;
        context.resolve_instances(false)?;
        // `mkInst` uses whnfCore: preserve named class abbreviations while
        // reducing syntactic beta/zeta/projection wrappers around applications.
        let value =
            context.reduce_source_core(&term.value, UnificationTransparency::Default, true)?;
        let (head, supplied) = operators::spine(&value);
        (typed(context, head)?, supplied)
    } else {
        (context.constant(class)?, Vec::new())
    };
    let mut supplied = supplied.into_iter();
    let mut type_ = function.type_;
    let mut applied = function.value.clone();
    let mut arguments = Vec::new();
    loop {
        context.tick()?;
        type_ = context.whnf(&type_)?;
        let ExprNode::ForallE {
            binder_type,
            body,
            binder_info,
            ..
        } = type_.node()
        else {
            break;
        };
        if arguments.len() >= crate::records::RecordBudget::default().max_binders {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        let value = context.hole(binder_type.clone())?;
        if *binder_info == BinderInfo::InstImplicit {
            let ExprNode::MVar { id } = value.node() else {
                return Err(failure(SourceInferenceError::Scope));
            };
            context
                .txn
                .mvars
                .set_kind(id, MetavarKind::Synthetic)
                .map_err(|error| {
                    failure(SourceInferenceError::Unification(Box::new(
                        UnificationError::Metavariable(error),
                    )))
                })?;
        }
        if let Some(argument) = supplied.next() {
            // Keep a metavariable wrapper for every telescope slot, as the
            // pin does. Its instantiated value determines whether the slot
            // was fixed by the user or remains an insertion placeholder.
            context.constrain(&value, &argument)?;
        }
        let mode = parameter_mode(context, binder_type)?;
        arguments.push(ClassArgument {
            value: value.clone(),
            domain: binder_type.clone(),
            style: *binder_info,
            mode,
        });
        applied = Expr::app(applied, value.clone());
        type_ = context.substitute(body, &value)?;
    }
    if supplied.next().is_some() || !matches!(type_.node(), ExprNode::Sort { .. }) {
        return Err(unsupported_class(class));
    }
    context.flush(false)?;
    // In particular, `DecidableEq` is an abbreviation for a telescope ending
    // in `Decidable`. Do not require the written handler itself to be a class.
    let Some((_, head)) = crate::instances::instance_telescope(&context.txn.env, &applied) else {
        return Err(unsupported_class(class));
    };
    if !context.instance_registry()?.is_class(&head) {
        return Err(unsupported_class(class));
    }
    Ok(ClassApplication {
        head: function.value,
        arguments,
        type_: applied,
    })
}

fn register_instance_arguments(
    context: &mut Context,
    class: &ClassApplication,
) -> Result<(), NatDefinitionElabError> {
    for argument in &class.arguments {
        context.tick()?;
        if argument.style != BinderInfo::InstImplicit {
            continue;
        }
        let ExprNode::MVar { id } = argument.value.node() else {
            return Err(failure(SourceInferenceError::Scope));
        };
        if !context.txn.mvars.is_assigned(id) {
            context.instance_goals.push(id.clone());
        }
    }
    Ok(())
}

/// The pin searches at a new metavariable depth, so caller-owned ordinary and
/// semi-output arguments cannot be assigned. Generic instances can use them
/// unchanged, and `mkValueTypeClosure` then abstracts them. Express that search
/// with rigid locals, entirely inside this deriving candidate. Outputs remain
/// inferable; instance parameters remain obligations rather than new binders.
fn generalize_inputs(
    context: &mut Context,
    class: &ClassApplication,
    dictionary: &Expr,
) -> Result<(Vec<LocalDecl>, Vec<MVarId>), NatDefinitionElabError> {
    let mut holes = Vec::new();
    for argument in &class.arguments {
        context.tick()?;
        if argument.style == BinderInfo::InstImplicit || argument.mode == ParameterMode::Output {
            continue;
        }
        let value = context.instantiate(&argument.value)?;
        context.collect_unassigned_holes(&value, &mut holes)?;
    }
    let mut parameters = Vec::new();
    let mut generalized = Vec::new();
    for hole in holes {
        context.tick()?;
        let declaration = context
            .txn
            .mvars
            .get_decl(&hole)
            .cloned()
            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
        // Output holes remain inferable even when a parameter's type mentions
        // them. Semi-output holes, unlike output holes, keep the caller's
        // metavariable depth and are generalized with ordinary inputs.
        if class.arguments.iter().any(|argument| {
            (argument.style == BinderInfo::InstImplicit || argument.mode == ParameterMode::Output)
                && matches!(argument.value.node(), ExprNode::MVar { id } if id == &hole)
        }) || declaration.kind != MetavarKind::Natural
        {
            continue;
        }
        if parameters.len() >= crate::records::RecordBudget::default().max_binders {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        let type_ = context.instantiate(&declaration.type_)?;
        let id = FVarId(context.fresh_name()?);
        let name = Name::str(Name::anonymous(), format!("_x_{}", parameters.len() + 1));
        parameters.push(
            context
                .txn
                .lctx
                .add_param(id.clone(), name, type_.clone(), BinderInfo::Default)
                .clone(),
        );
        // Generalization replaces this owned hole by a universally bound
        // input. Keep its saved typing scope valid before publishing that
        // substitution; no unrelated metavariable receives the new local.
        context.txn.mvars.declare(
            hole.clone(),
            declaration.user_name,
            type_,
            context.txn.lctx.clone(),
            declaration.kind,
            declaration.depth,
            declaration.origin,
        );
        context
            .txn
            .assign_mvar(
                hole.clone(),
                Expr::fvar(id),
                crate::mvar::AssignmentJustification::DirectDefEq,
            )
            .map_err(|error| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Metavariable(error),
                )))
            })?;
        generalized.push(hole);
    }
    if parameters.is_empty() {
        return Ok((parameters, generalized));
    }
    // Only the fresh holes owned by this class application acquire the new
    // parameters. They were opened before generalization; a goal's search uses
    // its saved scope, which must now contain those universally bound inputs.
    for value in class
        .arguments
        .iter()
        .map(|argument| &argument.value)
        .chain(std::iter::once(dictionary))
    {
        context.tick()?;
        // A supplied argument can be a hole owned by term elaboration rather
        // than this telescope wrapper. Its instance search needs the same
        // generalized locals in its saved typing context.
        let value = context.instantiate(value)?;
        let ExprNode::MVar { id } = value.node() else {
            continue;
        };
        if context.txn.mvars.is_assigned(id) {
            continue;
        }
        let declaration = context
            .txn
            .mvars
            .get_decl(id)
            .cloned()
            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
        let type_ = context.instantiate(&declaration.type_)?;
        context.txn.mvars.declare(
            id.clone(),
            declaration.user_name,
            type_,
            context.txn.lctx.clone(),
            declaration.kind,
            declaration.depth,
            declaration.origin,
        );
    }
    Ok((parameters, generalized))
}

/// Rigidification must not change the order in which the original open query
/// visits instances. In the pin, trying an earlier concrete candidate against
/// a caller-owned input throws `isDefEqStuckExceptionId` out of the whole
/// search; a later generic candidate is not tried. In particular, registering
/// a concrete default alongside a generic instance can change delta deriving.
/// Recheck only the preceding candidates with the original input holes frozen.
fn generic_search_blocked(
    context: &mut Context,
    class: &ClassApplication,
    dictionary: &Expr,
    generalized: &[MVarId],
) -> Result<bool, NatDefinitionElabError> {
    let (selected, _) = operators::spine(dictionary);
    let target = context.whnf_with_transparency(
        &class.type_,
        UnificationTransparency::Abbreviations,
        false,
    )?;
    let Some((_, class_name)) = crate::instances::instance_telescope(&context.txn.env, &target)
    else {
        return Ok(true);
    };
    let registry = context
        .registry_cache
        .read_with_scopes(&context.txn.env, &context.source_scope.instance_scopes)
        .map_err(instances::registry_error)?;
    let mut candidates = Vec::new();
    for local in context.txn.lctx.decls().iter().rev() {
        if context.excluded_local_instances.contains(&local.id) {
            continue;
        }
        if local.binder_info == BinderInfo::InstImplicit
            || crate::instances::instance_telescope(&context.txn.env, &local.type_)
                .is_some_and(|(_, head)| head == class_name)
        {
            candidates.push(Expr::fvar(local.id.clone()));
        }
    }
    let ceiling = if context.txn.budget.max_heartbeats == 0 {
        u64::MAX
    } else {
        context.txn.budget.max_heartbeats
    };
    let available = ceiling.saturating_sub(context.txn.budget.heartbeats_consumed);
    let initial = usize::try_from(available).unwrap_or(usize::MAX);
    let mut remaining = initial;
    let index = registry.instance_index(&context.txn.env, &mut remaining);
    context.txn.budget.heartbeats_consumed = context
        .txn
        .budget
        .heartbeats_consumed
        .checked_add((initial - remaining) as u64)
        .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
    for candidate in index.map_err(instances::registry_error)?.narrow(
        &context.txn.env,
        &context.txn.lctx,
        &target,
        registry.candidates(&class_name),
    ) {
        context.tick()?;
        // Fresh universe levels are created only if this candidate is probed.
        candidates.push(Expr::const_(candidate.declaration.clone(), Vec::new()));
    }
    for candidate in candidates {
        context.tick()?;
        let is_selected = match (candidate.node(), selected.node()) {
            (ExprNode::Const { name, .. }, ExprNode::Const { name: other, .. }) => name == other,
            (ExprNode::FVar { id }, ExprNode::FVar { id: other }) => id == other,
            _ => false,
        };
        if is_selected {
            return Ok(false);
        }
        let mut trial = context.clone();
        let result = (|| {
            for id in generalized {
                trial.tick()?;
                trial
                    .txn
                    .mvars
                    .set_kind(id, MetavarKind::SyntheticOpaque)
                    .map_err(|error| {
                        failure(SourceInferenceError::Unification(Box::new(
                            UnificationError::Metavariable(error),
                        )))
                    })?;
            }
            let mut term = match candidate.node() {
                ExprNode::Const { name, .. } => trial.constant(name)?,
                _ => typed(&mut trial, candidate.clone())?,
            };
            let mut binders = 0;
            let mut prerequisites = Vec::new();
            loop {
                trial.tick()?;
                term.type_ = trial.whnf(&term.type_)?;
                let ExprNode::ForallE {
                    binder_type,
                    body,
                    binder_info,
                    ..
                } = term.type_.node()
                else {
                    break;
                };
                if binders >= crate::records::RecordBudget::default().max_binders {
                    return Err(failure(SourceInferenceError::ResourceLimit));
                }
                binders += 1;
                let argument = trial.hole(binder_type.clone())?;
                if *binder_info == BinderInfo::InstImplicit {
                    let ExprNode::MVar { id } = argument.node() else {
                        return Err(failure(SourceInferenceError::Scope));
                    };
                    prerequisites.push(id.clone());
                }
                term.type_ = trial.substitute(body, &argument)?;
            }
            trial
                .equations
                .push(SourceEquation::selection(term.type_, target.clone()));
            trial.flush(true)?;
            // An earlier generic head may itself get stuck in a prerequisite.
            // Do not silently turn that into a definite failure by replacing
            // its caller-owned input with a rigid local.
            for prerequisite in prerequisites {
                match trial.search_instance(prerequisite, &registry)? {
                    instances::SearchResult::Stuck => return Ok(true),
                    instances::SearchResult::Failed => return Ok(false),
                    instances::SearchResult::Solved => {}
                }
            }
            Ok(false)
        })();
        context.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        match result {
            Err(NatDefinitionElabError::Inference(SourceInferenceError::Unification(error)))
                if matches!(error.as_ref(), UnificationError::Deferred(
                    crate::constraint::unify::UnificationDeferred::OpaqueMetavariable(id)
                        | crate::constraint::unify::UnificationDeferred::MetavariableDepth(id)
                ) if generalized.contains(id)) =>
            {
                return Ok(true);
            }
            Ok(true) => return Ok(true),
            Ok(false) => {}
            Err(error) if normal_failure(&error) => {}
            Err(error) => return Err(error),
        }
    }
    // A result whose provider is not in this query cannot justify changing its
    // search order. Leave the original goal for ordinary/default completion.
    Ok(true)
}

fn pending_instances(context: &Context) -> bool {
    context
        .instance_goals
        .iter()
        .any(|id| !context.txn.mvars.is_assigned(id))
}

fn dictionary(
    context: &mut Context,
    class: &ClassApplication,
) -> Result<(Expr, Vec<LocalDecl>), NatDefinitionElabError> {
    register_instance_arguments(context, class)?;
    // The pin synthesizes the class's own instance arguments before the root
    // dictionary. Their output parameters can determine ordinary class inputs.
    context.resolve_instances(false)?;
    let dictionary = context.instance_hole(class.type_.clone())?;
    let ExprNode::MVar { id: dictionary_id } = dictionary.node() else {
        return Err(failure(SourceInferenceError::Scope));
    };
    loop {
        context.tick()?;
        let already_synthesized = context.txn.mvars.is_assigned(dictionary_id);
        // Try the original ordinary search without letting it assign caller
        // inputs. A blocked candidate leaves the original context available
        // for synthetic-mvar completion, including its registered defaults.
        let mut trial = context.clone();
        let mut has_residual_inputs = false;
        let result = (|| {
            let (parameters, generalized) = generalize_inputs(&mut trial, class, &dictionary)?;
            has_residual_inputs = !parameters.is_empty();
            if parameters.is_empty() {
                trial.resolve_instances(false)?;
                if pending_instances(&trial) {
                    return Ok(None);
                }
                trial.flush(true)?;
                return Ok(Some((
                    parameters,
                    generalized,
                    trial.instantiate(&dictionary)?,
                )));
            }
            trial.resolve_instances(false)?;
            if pending_instances(&trial) {
                return Ok(None);
            }
            trial.flush(true)?;
            let value = trial.instantiate(&dictionary)?;
            Ok(Some((parameters, generalized, value)))
        })();
        context.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        match result {
            Ok(Some((parameters, generalized, value))) => {
                // Explicit default completion has already selected its
                // provider; only closure remains for its residual parameters.
                if already_synthesized
                    || generalized.is_empty()
                    || !generic_search_blocked(context, class, &value, &generalized)?
                {
                    trial.txn.budget.heartbeats_consumed = context.txn.budget.heartbeats_consumed;
                    *context = trial;
                    return Ok((value, parameters));
                }
            }
            Ok(None) => {}
            // A concrete failure is final for this insertion slot. Defaults
            // are available only to a stuck search, as in trySynthInstance.
            Err(error) if !has_residual_inputs => return Err(error),
            Err(error) if normal_failure(&error) => {}
            Err(error) => return Err(error),
        }
        // Only explicit default completion may specialize caller-owned inputs.
        // Retry ordinary synthesis after each default: its assignments can
        // determine a dependency needed by another class argument.
        if !context.resolve_next_default_instance()? {
            let ExprNode::MVar { id } = dictionary.node() else {
                return Err(failure(SourceInferenceError::Scope));
            };
            return Err(context.instance_synthesis_failure(id)?);
        }
        context.flush(true)?;
    }
}

/// `synthInstance?` for a dependent dictionary on the target alias. Absence
/// preserves the underlying dictionary; a found but unequal one is a fatal
/// diamond, not a reason to try another insertion slot or unfold further.
fn target_dictionary(
    context: &mut Context,
    type_: Expr,
) -> Result<Option<Expr>, NatDefinitionElabError> {
    let mut trial = context.clone();
    let value = trial.instance_hole(type_)?;
    let ExprNode::MVar { id } = value.node() else {
        return Err(failure(SourceInferenceError::Scope));
    };
    let registry = trial
        .registry_cache
        .read_with_scopes(&trial.txn.env, &trial.source_scope.instance_scopes)
        .map_err(instances::registry_error)?;
    let result = trial.search_instance(id.clone(), &registry);
    context.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
    match result {
        Ok(instances::SearchResult::Solved) => {
            let value = trial.instantiate(&value);
            context.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
            let value = value?;
            // The instance solver opens its own telescope in its local
            // context. Only the answer and assignments belong to this caller.
            trial.txn.lctx = context.txn.lctx.clone();
            *context = trial;
            Ok(Some(value))
        }
        Ok(instances::SearchResult::Failed | instances::SearchResult::Stuck) => Ok(None),
        Err(error) => Err(error),
    }
}

fn candidate(
    context: &mut Context,
    class: &ClassApplication,
    slot: usize,
    value: &Expr,
    target: &Expr,
    class_name: &Name,
    target_name: &Name,
) -> Result<(Typed, Vec<LocalDecl>), NatDefinitionElabError> {
    let underlying = typed(context, value.clone())?;
    context.constrain_type(&underlying.type_, &class.arguments[slot].domain)?;
    context.constrain(&class.arguments[slot].value, value)?;
    context.flush(true)?;
    let (dictionary, parameters) = dictionary(context, class)?;
    let mut expected = class.head.clone();
    for (index, argument) in class.arguments.iter().enumerate() {
        context.tick()?;
        let mut argument_value = if index == slot {
            target.clone()
        } else {
            context.instantiate(&argument.value)?
        };
        if argument.style == BinderInfo::InstImplicit {
            let original = argument_value.clone();
            let original_type = typed(context, original.clone())?.type_;
            let replaced = context.kabstract(&original_type, value)?;
            let target_type = context.substitute(&replaced, target)?;
            if let Some(selected) = target_dictionary(context, target_type)? {
                let check = context
                    .constrain(&original, &selected)
                    .and_then(|()| context.flush(true));
                match check {
                    Ok(()) => argument_value = selected,
                    Err(error) if normal_failure(&error) => {
                        return Err(failure(SourceInferenceError::Deriving(
                            DerivingError::InstanceDiamond {
                                class: class_name.clone(),
                                target: target_name.clone(),
                            },
                        )));
                    }
                    Err(error) => return Err(error),
                }
            }
        }
        expected = Expr::app(expected, argument_value);
    }
    Ok((
        Typed {
            value: dictionary,
            type_: expected,
        },
        parameters,
    ))
}

pub(super) fn elaborate(
    context: &mut Context,
    definition: &DefinitionVal,
    class_name: &Name,
) -> Result<DerivedInstance, NatDefinitionElabError> {
    elaborate_with_syntax(context, definition, class_name, None, false)
}

pub(super) fn elaborate_application(
    context: &mut Context,
    definition: &DefinitionVal,
    class_name: &Name,
    syntax: &Syntax,
    suffix: bool,
) -> Result<DerivedInstance, NatDefinitionElabError> {
    elaborate_with_syntax(context, definition, class_name, Some(syntax), suffix)
}

fn elaborate_with_syntax(
    context: &mut Context,
    definition: &DefinitionVal,
    class_name: &Name,
    syntax: Option<&Syntax>,
    suffix: bool,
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
        // MutualDef.processDeriving opens the stored leading lambdas before
        // elaborating a suffix, so its class term can use their names. A
        // standalone command reaches Basic.processDefDeriving directly, where
        // these newly reopened names are deliberately made inaccessible.
        let user_name = if suffix {
            binder_name.clone()
        } else {
            id.0.clone()
        };
        let mut parameter = context
            .txn
            .lctx
            .add_param(id, user_name, binder_type.clone(), *binder_info)
            .clone();
        parameter.user_name = binder_name.clone();
        parameters.push(parameter);
        target = Expr::app(target, argument);
        value = next;
    }
    let class = class_application(context, class_name, syntax)?;
    // Try each underlying spelling before unfolding it further. Eager full
    // WHNF would skip a deliberately registered instance for an intermediate
    // alias; searching the original target could select a competing instance.
    let (term, generalized) = loop {
        context.tick()?;
        value = context.reduce_source_core(&value, UnificationTransparency::Default, true)?;
        let mut selected = None;
        let mut last_error = unsupported_class(class_name);
        for (slot, argument) in class.arguments.iter().enumerate() {
            context.tick()?;
            if argument.style != BinderInfo::Default || argument.mode == ParameterMode::Output {
                continue;
            }
            let argument_value = context.instantiate(&argument.value)?;
            let (argument_head, _) = operators::spine(&argument_value);
            if !matches!(argument_head.node(), ExprNode::MVar { .. }) {
                // A supplied non-hole argument remains fixed even if it is
                // definitionally equal to the alias's underlying value.
                continue;
            }
            let mut trial = context.clone();
            let result = candidate(
                &mut trial,
                &class,
                slot,
                &value,
                &target,
                class_name,
                &definition.base.name,
            );
            context.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
            match result {
                Ok(result) => {
                    *context = trial;
                    selected = Some(result);
                    break;
                }
                Err(error) if normal_failure(&error) => last_error = error,
                Err(error) => return Err(error),
            }
        }
        if let Some(result) = selected {
            break result;
        }
        let (head, _) = operators::spine(&value);
        let ExprNode::Const { name, .. } = head.node() else {
            return Err(last_error);
        };
        let Some(ConstantInfo::Defn(next)) = context.txn.env.find(name).cloned() else {
            return Err(last_error);
        };
        let unfolded = context.unfold_selected_definition(&value, &next)?;
        if unfolded == value {
            return Err(last_error);
        }
        value = unfolded;
    };
    parameters.extend(generalized);
    let mut roots = vec![term.type_.clone(), term.value.clone()];
    roots.extend(parameters.iter().map(|parameter| parameter.type_.clone()));
    context.generalize_declaration_universes(&roots)?;
    let instance = context.generated_instance_name(&parameters, &term.type_)?;
    let term = close(context, term, &parameters)?;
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
