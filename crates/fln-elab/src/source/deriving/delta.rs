//! Delta deriving reuses an instance for a definition's value while retaining
//! the definition in the new instance's type. Class applications follow
//! `Lean/Elab/Deriving/Basic.lean`'s `mkInst` and `processDefDeriving`: try every
//! explicit non-output parameter, synthesize the underlying dictionary, then
//! check dependent instance arguments again at the alias.
use super::*;
use fln_core::level::LevelView;
use fln_env::constants::{DefinitionVal, TheoremVal};
use std::collections::{BinaryHeap, HashMap, HashSet};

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
    name: Name,
    head: Expr,
    arguments: Vec<ClassArgument>,
    type_: Expr,
}

fn class_application(
    context: &mut Context,
    mut expression: Expr,
) -> Result<ClassApplication, NatDefinitionElabError> {
    context.flush(false)?;
    context.resolve_instances(false)?;
    expression = context.instantiate(&expression)?;
    // Basic.processDefDeriving opens precisely the written forall expression,
    // without unfolding abbreviations such as DecidableEq. These hypotheses
    // are real local instance candidates and are closed only if used.
    let mut hypotheses = 0;
    while let ExprNode::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = expression.node()
    {
        context.tick()?;
        if hypotheses >= crate::records::RecordBudget::default().max_binders {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        hypotheses += 1;
        let id = FVarId(context.fresh_name()?);
        let argument = Expr::fvar(id.clone());
        let next = context.substitute(body, &argument)?;
        context
            .txn
            .lctx
            .add_param(id, binder_name.clone(), binder_type.clone(), *binder_info);
        expression = next;
    }
    // `mkInst` uses whnfCore: preserve named class abbreviations while
    // reducing syntactic beta/zeta/projection wrappers around applications.
    let expression =
        context.reduce_source_core(&expression, UnificationTransparency::Default, true)?;
    let (head, supplied) = operators::spine(&expression);
    let ExprNode::Const { name: class, .. } = head.node() else {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "a deriving expression ending in a registered class application",
        });
    };
    let class = class.clone();
    let function = typed(context, head)?;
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
        return Err(unsupported_class(&class));
    }
    context.flush(false)?;
    // In particular, `DecidableEq` is an abbreviation for a telescope ending
    // in `Decidable`. Do not require the written handler itself to be a class.
    let Some((_, head)) = crate::instances::instance_telescope(&context.txn.env, &applied) else {
        return Err(unsupported_class(&class));
    };
    if !context.instance_registry()?.is_class(&head) {
        return Err(unsupported_class(&class));
    }
    Ok(ClassApplication {
        name: class,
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

#[derive(Clone, PartialEq, Eq, Hash)]
enum ClosureVariable {
    Local(FVarId),
    Hole(MVarId),
}

/// Ordered, metered dependencies of instantiated expressions. Local domains
/// are visited separately so closure can topologically order dependencies that
/// inference introduced after the original local declaration was opened.
fn closure_variables(
    context: &mut Context,
    roots: &[Expr],
) -> Result<Vec<ClosureVariable>, NatDefinitionElabError> {
    let mut work: Vec<_> = roots.iter().rev().collect();
    let mut seen = HashSet::new();
    let mut variables = HashSet::new();
    let mut result = Vec::new();
    while let Some(expression) = work.pop() {
        context.tick()?;
        if !seen.insert(expression.allocation_identity()) {
            continue;
        }
        let variable = match expression.node() {
            ExprNode::FVar { id } => Some(ClosureVariable::Local(id.clone())),
            ExprNode::MVar { id } => Some(ClosureVariable::Hole(id.clone())),
            ExprNode::App { f, a } => {
                work.extend([a, f]);
                None
            }
            ExprNode::ForallE {
                binder_type, body, ..
            }
            | ExprNode::Lam {
                binder_type, body, ..
            } => {
                work.extend([body, binder_type]);
                None
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                work.extend([body, value, type_]);
                None
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                work.push(expr);
                None
            }
            _ => None,
        };
        if let Some(variable) = variable
            && variables.insert(variable.clone())
        {
            result.push(variable);
        }
    }
    Ok(result)
}

fn closure_expression(
    context: &mut Context,
    expression: &Expr,
) -> Result<Expr, NatDefinitionElabError> {
    let expression = context.instantiate(expression)?;
    context.zeta_locals(&expression)
}

/// Meta.Closure numbers universes by first occurrence in the open type, then
/// value, then captured local domains in reverse context order. A generalized
/// metavariable's domain is visited immediately at its first occurrence.
/// Source declaration order is different and would reverse explicit universe
/// arguments when an ambient carrier precedes the alias's own universe here.
fn closure_level_params(
    context: &mut Context,
    term: &Typed,
    parameters: &[LocalDecl],
    generalized: &HashSet<FVarId>,
) -> Result<Vec<Name>, NatDefinitionElabError> {
    let positions: HashMap<_, _> = parameters
        .iter()
        .enumerate()
        .map(|(index, local)| (local.id.clone(), index))
        .collect();
    let roots = [
        context.instantiate(&term.type_)?,
        context.instantiate(&term.value)?,
    ];
    let domains = parameters
        .iter()
        .map(|local| context.instantiate(&local.type_))
        .collect::<Result<Vec<_>, _>>()?;
    // Retain every instantiated root while allocation identities are memoized.
    let mut expressions = vec![roots[1].clone(), roots[0].clone()];
    let mut pending_locals = BinaryHeap::<(usize, usize)>::new();
    let mut seen = HashSet::new();
    let mut locals = HashSet::new();
    let mut names = HashSet::new();
    let mut result = Vec::new();
    loop {
        let expression = if let Some(expression) = expressions.pop() {
            expression
        } else if let Some((_, index)) = pending_locals.pop() {
            domains[index].clone()
        } else {
            break;
        };
        context.tick()?;
        if !seen.insert(expression.allocation_identity()) {
            continue;
        }
        let mut levels = Vec::new();
        match expression.node() {
            ExprNode::Sort { level } => levels.push(level.clone()),
            ExprNode::Const {
                levels: arguments, ..
            } => {
                levels.extend(arguments.iter().rev().cloned());
            }
            ExprNode::FVar { id } if locals.insert(id.clone()) => {
                let index = positions
                    .get(id)
                    .copied()
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                if generalized.contains(id) {
                    expressions.push(domains[index].clone());
                } else {
                    pending_locals.push((parameters[index].index, index));
                }
            }
            ExprNode::App { f, a } => expressions.extend([a.clone(), f.clone()]),
            ExprNode::ForallE {
                binder_type, body, ..
            }
            | ExprNode::Lam {
                binder_type, body, ..
            } => expressions.extend([body.clone(), binder_type.clone()]),
            ExprNode::LetE {
                type_, value, body, ..
            } => expressions.extend([body.clone(), value.clone(), type_.clone()]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                expressions.push(expr.clone());
            }
            ExprNode::MVar { .. } => return Err(failure(SourceInferenceError::Scope)),
            _ => {}
        }
        while let Some(level) = levels.pop() {
            context.tick()?;
            match level.view() {
                LevelView::Param(name) => {
                    if names.insert(name.clone()) {
                        result.push(name.clone());
                    }
                }
                LevelView::Succ(inner) => levels.push(inner.clone()),
                LevelView::Max(left, right) | LevelView::IMax(left, right) => {
                    levels.extend([right.clone(), left.clone()]);
                }
                LevelView::MVar(_) => return Err(failure(SourceInferenceError::Scope)),
                LevelView::Zero => {}
            }
        }
    }
    Ok(result)
}

/// Close the dictionary's actual dependency graph, not the ambient context or
/// the syntactically written binders. This is the zetaDelta=true closure used
/// by Basic.processDefDeriving: dictionary-only locals are captured, unused
/// hypotheses disappear, and inference holes become explicit parameters only
/// after all instance and equation obligations have been discharged.
fn close_dictionary(
    context: &mut Context,
    term: Typed,
    alias_parameters: &[LocalDecl],
    generalized_inputs: &[LocalDecl],
) -> Result<(Typed, Name, Vec<Name>), NatDefinitionElabError> {
    context.resolve_instances(true)?;
    context.flush(true)?;
    let mut term = Typed {
        type_: closure_expression(context, &term.type_)?,
        value: closure_expression(context, &term.value)?,
    };
    let mut work = closure_variables(context, &[term.type_.clone(), term.value.clone()])?;
    let mut selected = HashMap::new();
    let mut parameters = Vec::new();
    let mut dependencies = Vec::new();
    let mut holes = HashMap::new();
    let mut index = 0;
    while index < work.len() {
        context.tick()?;
        let variable = work[index].clone();
        index += 1;
        if selected.contains_key(&variable) {
            continue;
        }
        if parameters.len() >= crate::records::RecordBudget::default().max_binders {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        let mut local = match &variable {
            ClosureVariable::Local(id) => {
                let mut local = context
                    .txn
                    .lctx
                    .find(id)
                    .cloned()
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                if local.value.is_some() {
                    return Err(failure(SourceInferenceError::Scope));
                }
                if let Some(alias) = alias_parameters.iter().find(|alias| alias.id == *id) {
                    local.user_name = alias.user_name.clone();
                }
                local
            }
            ClosureVariable::Hole(id) => {
                let declaration = context
                    .txn
                    .mvars
                    .get_decl(id)
                    .cloned()
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                // Synthetic goals are obligations, never new assumptions.
                if declaration.kind != MetavarKind::Natural || declaration.delayed.is_some() {
                    return Err(failure(SourceInferenceError::UnresolvedHoles { count: 1 }));
                }
                let fresh = FVarId(context.fresh_name()?);
                holes.insert(id.clone(), fresh.clone());
                LocalDecl {
                    id: fresh,
                    user_name: Name::str(Name::anonymous(), format!("_x_{}", holes.len())),
                    type_: declaration.type_,
                    value: None,
                    binder_info: BinderInfo::Default,
                    index: context.txn.lctx.len() + holes.len() - 1,
                }
            }
        };
        local.type_ = closure_expression(context, &local.type_)?;
        let used = closure_variables(context, std::slice::from_ref(&local.type_))?;
        work.extend(used.iter().cloned());
        selected.insert(variable, parameters.len());
        parameters.push(local);
        dependencies.push(used);
    }

    // Preserve the existing section-variable reinterpretation check. Closure
    // itself ignores include/omit directives, just as Meta.Closure does.
    let mut roots = vec![term.type_.clone(), term.value.clone()];
    roots.extend(parameters.iter().map(|parameter| parameter.type_.clone()));
    context.section_parameters(&roots, false)?;

    // Meta.checkImpossibleInstance rejects an ordinary value-only capture:
    // callers cannot supply it through typeclass synthesis. Instance binders
    // seed reachability along with the result, and their domains can determine
    // further ordinary parameters transitively.
    let mut inferable = HashSet::new();
    let mut possible = closure_variables(context, std::slice::from_ref(&term.type_))?
        .iter()
        .map(|variable| {
            selected
                .get(variable)
                .copied()
                .ok_or_else(|| failure(SourceInferenceError::Scope))
        })
        .collect::<Result<Vec<_>, _>>()?;
    possible.extend(parameters.iter().enumerate().filter_map(|(index, local)| {
        (local.binder_info == BinderInfo::InstImplicit).then_some(index)
    }));
    while let Some(index) = possible.pop() {
        context.tick()?;
        if !inferable.insert(index) {
            continue;
        }
        for dependency in &dependencies[index] {
            possible.push(
                selected
                    .get(dependency)
                    .copied()
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?,
            );
        }
    }
    if let Some((_, parameter)) = parameters
        .iter()
        .enumerate()
        .find(|(index, _)| !inferable.contains(index))
    {
        return Err(failure(SourceInferenceError::Deriving(
            DerivingError::UninferableParameter(parameter.user_name.clone()),
        )));
    }

    let replace_holes = |context: &mut Context, expression: &Expr| {
        context
            .transform_subterms(expression, |_, expression| match expression.node() {
                ExprNode::MVar { id } => holes
                    .get(id)
                    .map(|id| Some(Expr::fvar(id.clone())))
                    .ok_or_else(|| failure(SourceInferenceError::Scope)),
                _ => Ok(None),
            })
            .map(|(expression, _)| expression)
    };
    term.type_ = replace_holes(context, &term.type_)?;
    term.value = replace_holes(context, &term.value)?;
    for parameter in &mut parameters {
        parameter.type_ = replace_holes(context, &parameter.type_)?;
    }

    // Existing locals retain their declaration order; newly abstracted holes
    // follow them except where a domain dependency requires earlier insertion.
    // A cycle is an invalid closure, never permission to emit an open term.
    let mut order: Vec<_> = (0..parameters.len()).collect();
    order.sort_by_key(|index| parameters[*index].index);
    let mut states = vec![0_u8; parameters.len()];
    let mut sorted = Vec::with_capacity(parameters.len());
    for start in order {
        let mut pending = vec![(start, false)];
        while let Some((index, exit)) = pending.pop() {
            context.tick()?;
            if exit {
                states[index] = 2;
                sorted.push(parameters[index].clone());
                continue;
            }
            match states[index] {
                2 => continue,
                1 => return Err(failure(SourceInferenceError::Scope)),
                _ => {}
            }
            states[index] = 1;
            pending.push((index, true));
            for dependency in dependencies[index].iter().rev() {
                let dependency = selected
                    .get(dependency)
                    .copied()
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                pending.push((dependency, false));
            }
        }
    }
    let mut lctx = LocalContext::new();
    for local in &sorted {
        lctx.add_param(
            local.id.clone(),
            local.user_name.clone(),
            local.type_.clone(),
            local.binder_info,
        );
    }
    context.txn.lctx = lctx;
    let mut roots = vec![term.type_.clone(), term.value.clone()];
    roots.extend(sorted.iter().map(|parameter| parameter.type_.clone()));
    context.generalize_declaration_universes(&roots)?;
    let generalized = holes
        .values()
        .cloned()
        .chain(generalized_inputs.iter().map(|local| local.id.clone()))
        .collect();
    let original_levels = closure_level_params(context, &term, &sorted, &generalized)?;
    let instance = context.generated_instance_name(&sorted, &term.type_)?;
    let mut term = close(context, term, &sorted)?;
    let level_params: Vec<_> = (1..=original_levels.len())
        .map(|index| Name::str(Name::anonymous(), format!("u_{index}")))
        .collect();
    let levels: Vec<_> = level_params.iter().cloned().map(Level::param).collect();
    term.type_ = context.instantiate_params(&term.type_, &original_levels, &levels)?;
    term.value = context.instantiate_params(&term.value, &original_levels, &levels)?;
    context.level_params = level_params.clone();
    Ok((term, instance, level_params))
}

pub(super) fn elaborate(
    context: &mut Context,
    definition: &DefinitionVal,
    class_name: &Name,
) -> Result<DerivedInstance, NatDefinitionElabError> {
    elaborate_with_syntax(context, definition, Some(class_name), None, false)
}

pub(super) fn elaborate_application(
    context: &mut Context,
    definition: &DefinitionVal,
    syntax: &Syntax,
    suffix: bool,
) -> Result<DerivedInstance, NatDefinitionElabError> {
    elaborate_with_syntax(context, definition, None, Some(syntax), suffix)
}

fn elaborate_with_syntax(
    context: &mut Context,
    definition: &DefinitionVal,
    class_name: Option<&Name>,
    syntax: Option<&Syntax>,
    suffix: bool,
) -> Result<DerivedInstance, NatDefinitionElabError> {
    if definition.safety != DefinitionSafety::Safe {
        return Err(unsupported(&definition.base.name));
    }
    // MutualDef opens a suffix in an empty context. Standalone commands retain
    // their ambient section locals and dictionaries, as runTermElabM does.
    if suffix {
        context.txn.lctx = LocalContext::new();
    }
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
    let expression = match (class_name, syntax) {
        (_, Some(syntax)) => context.term(syntax, None)?.value,
        (Some(name), None) => context.constant(name)?.value,
        (None, None) => return Err(failure(SourceInferenceError::Scope)),
    };
    let class = class_application(context, expression)?;
    // Try each underlying spelling before unfolding it further. Eager full
    // WHNF would skip a deliberately registered instance for an intermediate
    // alias; searching the original target could select a competing instance.
    let (term, generalized) = loop {
        context.tick()?;
        value = context.reduce_source_core(&value, UnificationTransparency::Default, true)?;
        let mut selected = None;
        let mut last_error = unsupported_class(&class.name);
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
                &class.name,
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
    let (term, instance, level_params) =
        close_dictionary(context, term, &parameters, &generalized)?;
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
        level_params,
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
