//! Bounded E-matching for quantified propositions.
//!
//! Patterns only select arguments. A selected instance is the original proof
//! applied to those arguments, with every domain checked again before the fact
//! enters saturation. Equality classes guide matching, never type conversion.
use super::*;

const MAX_PARAMETERS: usize = 16;
const MAX_PATTERNS: usize = 32;
const MAX_THEOREMS: usize = 64;
const MAX_INSTANCES: usize = 256;
const MAX_MATCHES: usize = 100_000;
const MAX_SUBSTITUTIONS: usize = 512;
const MAX_MATCH_DEPTH: usize = 128;
// The pinned Init.Grind.Config default. Each round sees only the terms already
// internalized by the ground engine; instances become terms in the next round.
const MAX_ROUNDS: usize = 5;

type PartialInstantiation = (Typed, Vec<Expr>, Vec<Level>);

/// The places the pin permits a selected theorem to use as triggers. A
/// direction selects patterns; it never reverses or otherwise changes the
/// theorem's proof.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum PatternKind {
    Local,
    Default,
    /// An unmodified global parameter, `grind [thm]`: the pin's `.infer` route
    /// (`mkEMatchTheoremAndSuggest (isParam := true)`). It tries the default places with
    /// minimal indexable subterms first and keeps that theorem, so each trigger is the
    /// innermost relevant candidate covering its variables. A term parameter, `[(thm)]`,
    /// keeps [`PatternKind::Default`].
    Parameter,
    /// An equation selected through its owning definition. This also permits
    /// ground left-hand sides, as `mkEMatchEqTheorem` does at the pin.
    Definition,
    EqualityLeft,
    EqualityRight,
    EqualityBoth,
    Forward,
    Backward,
    LeftRight,
    RightLeft,
    /// Select registered user patterns; never run inferred-pattern preparation.
    User,
    /// Enable higher-order congruence for a global function, without adding a theorem.
    FunCC,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Substitution {
    terms: Vec<Option<Expr>>,
    levels: Vec<Option<Level>>,
}

#[derive(Clone)]
struct Parameter {
    id: FVarId,
}

#[derive(Clone)]
struct Theorem {
    evidence: Typed,
    level_params: Vec<Name>,
    parameters: Vec<Parameter>,
    patterns: Vec<Vec<Expr>>,
    captured: bool,
    symbols: Vec<Name>,
}

#[derive(Clone, Default)]
pub(super) struct Quantifiers {
    theorems: Vec<Theorem>,
    instances: HashSet<(usize, Vec<Expr>, Vec<Level>)>,
    matches: usize,
    rounds: usize,
}

fn resource() -> Error {
    failure(SourceInferenceError::ResourceLimit)
}

fn parameter_at(parameters: &[Parameter], expression: &Expr) -> Option<usize> {
    let ExprNode::FVar { id } = expression.node() else {
        return None;
    };
    parameters.iter().position(|parameter| parameter.id == *id)
}

/// Patterns use application trees, with a bare constant also permitted for a
/// ground definition equation. Binding forms and projections need the pin's
/// pattern preprocessing and stay opaque.
fn variables(
    context: &mut Context,
    parameters: &[Parameter],
    expression: &Expr,
) -> Result<Option<Vec<bool>>, Error> {
    let mut found = vec![false; parameters.len()];
    let mut pending = vec![expression];
    let mut seen = HashSet::new();
    while let Some(term) = pending.pop() {
        context.tick()?;
        if !seen.insert(term.allocation_identity()) {
            continue;
        }
        if let Some(index) = parameter_at(parameters, term) {
            found[index] = true;
            continue;
        }
        match term.node() {
            ExprNode::App { f, a } => pending.extend([f, a]),
            ExprNode::MData { expr, .. } => pending.push(expr),
            ExprNode::Const { .. }
            | ExprNode::FVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Lit { .. } => {}
            _ => return Ok(None),
        }
    }
    Ok(Some(found))
}

fn pattern_head(
    context: &mut Context,
    parameters: &[Parameter],
    expression: &Expr,
) -> Result<bool, Error> {
    let mut head = expression;
    while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = head.node() {
        context.tick()?;
        head = f;
    }
    Ok(match head.node() {
        ExprNode::Const { name: head, .. } => {
            // Init.Grind.Tactics marks logical connectives as priority zero.
            // Interpreted arithmetic/conditionals are not triggers here either.
            ![
                "Eq",
                "HEq",
                "Iff",
                "And",
                "Or",
                "Not",
                "Ne",
                "ite",
                "dite",
                "HAdd.hAdd",
                "HSub.hSub",
                "HMul.hMul",
                "HDiv.hDiv",
                "HMod.hMod",
                "LT.lt",
                "LE.le",
            ]
            .iter()
            .any(|text| *head == name(text))
        }
        ExprNode::FVar { .. } => parameter_at(parameters, head).is_none(),
        _ => false,
    })
}

/// Ground expressions can retain raw kernel projections while stored user
/// patterns use their checked declaration applications. Fold only for matching;
/// theorem arguments and the congruence graph keep their original expressions.
fn folded_projection(context: &mut Context, expression: &Expr) -> Result<Expr, Error> {
    if let ExprNode::Proj {
        struct_name,
        idx,
        expr,
    } = expression.node()
    {
        return Ok(context
            .grind_fold_projection(struct_name, *idx, expr)?
            .unwrap_or_else(|| expression.clone()));
    }
    Ok(expression.clone())
}

fn head(context: &mut Context, expression: &Expr) -> Result<(Expr, usize), Error> {
    let mut term = expression;
    let mut arity = 0;
    loop {
        context.tick()?;
        match term.node() {
            ExprNode::App { f, .. } => {
                arity += 1;
                term = f;
            }
            ExprNode::MData { expr, .. } => term = expr,
            _ => return Ok((term.clone(), arity)),
        }
    }
}

fn matching_heads(
    context: &mut Context,
    graph: &Equalities,
    pattern: &Expr,
    ground: &Expr,
) -> Result<bool, Error> {
    let pattern = folded_projection(context, pattern)?;
    let ground = folded_projection(context, ground)?;
    let (left, a) = head(context, &pattern)?;
    let (right, b) = head(context, &ground)?;
    if a != b {
        return Ok(false);
    }
    match (left.node(), right.node()) {
        (ExprNode::Const { name: a, .. }, ExprNode::Const { name: b, .. }) => Ok(a == b),
        (ExprNode::FVar { .. }, ExprNode::FVar { .. }) => graph.equivalent(context, &left, &right),
        _ => Ok(false),
    }
}

/// Candidate order follows the pin's conclusion/premise traversal. Keep child
/// candidates too: local forall facts additionally use all singleton patterns
/// (Lean.Meta.Grind.ForallProp.addLocalEMatchTheorems).
fn candidates(
    context: &mut Context,
    parameters: &[Parameter],
    expression: &Expr,
) -> Result<Vec<(Expr, Vec<bool>)>, Error> {
    let mut result = Vec::new();
    let mut pending = vec![expression.clone()];
    let mut seen = HashSet::new();
    while let Some(term) = pending.pop() {
        context.tick()?;
        let term = normalize(context, &term)?;
        if !seen.insert(term.clone()) {
            continue;
        }
        match term.node() {
            ExprNode::App { .. } => {
                if pattern_head(context, parameters, &term)?
                    && let Some(found) = variables(context, parameters, &term)?
                    && found.iter().any(|found| *found)
                {
                    if result.len() >= MAX_PATTERNS {
                        return Err(resource());
                    }
                    result.push((term.clone(), found));
                }
                // Visit complete arguments, not artificial partial applications.
                let mut head = &term;
                while let ExprNode::App { f, a } = head.node() {
                    context.tick()?;
                    pending.push(a.clone());
                    head = f;
                }
            }
            ExprNode::ForallE {
                binder_type, body, ..
            } if !body.has_loose_bvars() && is_prop(context, binder_type)? => {
                pending.push(body.clone());
                pending.push(binder_type.clone());
            }
            _ => {}
        }
    }
    Ok(result)
}

fn collect_group(
    context: &mut Context,
    parameters: &[Parameter],
    places: &[Expr],
    minimal: bool,
) -> Result<Option<Vec<Expr>>, Error> {
    let mut covered = vec![false; parameters.len()];
    let mut group = Vec::new();
    for place in places {
        for (term, found) in candidates(context, parameters, place)? {
            context.tick()?;
            if !found
                .iter()
                .zip(&covered)
                .any(|(found, covered)| *found && !covered)
            {
                continue;
            }
            // Candidates come parent first, so a skipped candidate's subsuming argument
            // follows it, as the pin's collector descends into that argument.
            if minimal && subsumed_by_argument(context, parameters, &term, &found, &covered)? {
                continue;
            }
            for (covered, found) in covered.iter_mut().zip(found) {
                *covered |= found;
            }
            group.push(term);
            if covered.iter().all(|covered| *covered) {
                return Ok(Some(group));
            }
        }
    }
    Ok(None)
}

/// How the pin's `NormalizePattern.getPatternArgKinds` treats one argument.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ArgumentKind {
    Relevant,
    Support,
}

/// `getPatternArgKinds` over the head's own telescope, opened with locals as
/// `forallBoundedTelescope` opens it. A proposition is relevant; a proof is support;
/// a type former is support when a later argument's type depends on it (`hasFwdDeps`);
/// an instance-implicit, class-typed or `outParam` binder is support. `None` when the
/// head's type does not expose every argument as a binder.
fn argument_kinds(
    context: &mut Context,
    head: &Expr,
    count: usize,
) -> Result<Option<Vec<ArgumentKind>>, Error> {
    let Some(type_) = context.known_type(head)? else {
        return Ok(None);
    };
    let saved = context.txn.lctx.clone();
    let result = (|| {
        let mut type_ = type_;
        let mut binders = Vec::with_capacity(count);
        for _ in 0..count {
            context.tick()?;
            type_ = context.whnf(&type_)?;
            let ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } = type_.node()
            else {
                return Ok(None);
            };
            let local = context.equality_local(binder_type.clone())?;
            context.txn.lctx.add_param(
                local.id.clone(),
                local.user_name,
                binder_type.clone(),
                *binder_info,
            );
            binders.push((local.id.clone(), binder_type.clone(), *binder_info));
            type_ = context.substitute(body, &Expr::fvar(local.id))?;
        }
        let registry = context.instance_registry()?;
        let mut kinds = Vec::with_capacity(count);
        for (index, (id, binder_type, binder_info)) in binders.iter().enumerate() {
            context.tick()?;
            let domain = context.whnf(binder_type)?;
            let kind = if matches!(domain.node(), ExprNode::Sort { level } if level.normalize_fixpoint().is_zero())
            {
                ArgumentKind::Relevant
            } else if is_prop(context, binder_type)? {
                ArgumentKind::Support
            } else if type_former_type(&domain) {
                let mut forward = false;
                for (_, later, _) in &binders[index + 1..] {
                    context.tick()?;
                    if later
                        .abstract_fvar(id, 0)
                        .map_err(|_| resource())?
                        .has_loose_bvars()
                    {
                        forward = true;
                        break;
                    }
                }
                if forward {
                    ArgumentKind::Support
                } else {
                    ArgumentKind::Relevant
                }
            } else if *binder_info == BinderInfo::InstImplicit
                || class_head(&registry, &domain)
                || out_parameter(binder_type)
            {
                ArgumentKind::Support
            } else {
                ArgumentKind::Relevant
            };
            kinds.push(kind);
        }
        Ok(Some(kinds))
    })();
    context.txn.lctx = saved;
    result
}

/// `isTypeFormerType` of an already reduced binder type.
fn type_former_type(domain: &Expr) -> bool {
    let mut term = domain;
    loop {
        match term.node() {
            ExprNode::Sort { .. } => return true,
            ExprNode::ForallE { body, .. } => term = body,
            _ => return false,
        }
    }
}

/// `isClass?`: the head of the binder type's conclusion is a class.
fn class_head(registry: &crate::instances::InstanceRegistry, domain: &Expr) -> bool {
    let mut term = domain;
    while let ExprNode::ForallE { body, .. } = term.node() {
        term = body;
    }
    while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = term.node() {
        term = f;
    }
    matches!(term.node(), ExprNode::Const { name, .. } if registry.is_class(name))
}

/// `Expr.isOutParam` of the binder type as written.
fn out_parameter(binder_type: &Expr) -> bool {
    let mut term = binder_type;
    while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = term.node() {
        term = f;
    }
    matches!(term.node(), ExprNode::Const { name: head, .. } if *head == name("outParam"))
}

/// The pin's `minIndexable` condition (`normalizePattern?`): a candidate is not minimal
/// when one of its relevant arguments, itself a candidate and neither a variable nor an
/// offset, covers the same number of new pattern variables. The pin then descends into
/// the arguments. It never visits support arguments, which this fragment's candidate
/// order does, so a support argument carrying a new variable under a non-minimal
/// candidate refuses instead of choosing a different trigger. An offset needs the pin's
/// pattern normalization, which this fragment does not run, and refuses too.
fn subsumed_by_argument(
    context: &mut Context,
    parameters: &[Parameter],
    term: &Expr,
    found: &[bool],
    covered: &[bool],
) -> Result<bool, Error> {
    let fresh = |variables: &[bool]| {
        variables
            .iter()
            .zip(covered)
            .filter(|(found, covered)| **found && !**covered)
            .count()
    };
    let new = fresh(found);
    let mut arguments = Vec::new();
    let mut head = term;
    loop {
        context.tick()?;
        match head.node() {
            ExprNode::App { f, a } => {
                arguments.push(a.clone());
                head = f;
            }
            ExprNode::MData { expr, .. } => head = expr,
            _ => break,
        }
    }
    arguments.reverse();
    let Some(kinds) = argument_kinds(context, head, arguments.len())? else {
        return Err(unsupported());
    };
    let mut subsumed = false;
    let mut support_variables = false;
    for (argument, kind) in arguments.iter().zip(kinds) {
        let Some(argument_found) = variables(context, parameters, argument)? else {
            return Err(unsupported());
        };
        let argument_new = fresh(&argument_found);
        if argument_new == 0 {
            continue;
        }
        if kind == ArgumentKind::Support {
            support_variables = true;
            continue;
        }
        if argument_new != new
            || !matches!(
                argument.node(),
                ExprNode::App { .. } | ExprNode::Const { .. }
            )
            || !pattern_head(context, parameters, argument)?
        {
            continue;
        }
        let mut argument_head = argument;
        while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = argument_head.node() {
            argument_head = f;
        }
        if matches!(argument_head.node(), ExprNode::Const { name: head, .. } if *head == name("Nat.succ"))
        {
            return Err(unsupported());
        }
        subsumed = true;
    }
    if subsumed && support_variables {
        return Err(unsupported());
    }
    Ok(subsumed)
}

/// Equality modifiers use the selected side itself, not an arbitrary child
/// covering the same variables. This fragment admits ordinary application
/// patterns; the pin's preprocessing of forbidden heads and generalization
/// gadgets remain explicit capability boundaries.
fn equality_pattern(
    context: &mut Context,
    parameters: &[Parameter],
    expression: &Expr,
) -> Result<Option<Vec<Expr>>, Error> {
    let expression = normalize(context, expression)?;
    let application = matches!(expression.node(), ExprNode::App { .. });
    let ground_constant =
        parameters.is_empty() && matches!(expression.node(), ExprNode::Const { .. });
    if !(application || ground_constant) || !pattern_head(context, parameters, &expression)? {
        return Ok(None);
    }
    let Some(covered) = variables(context, parameters, &expression)? else {
        return Ok(None);
    };
    Ok(covered
        .iter()
        .all(|covered| *covered)
        .then(|| vec![expression]))
}

/// Inspect all selected terms, even ones the native matcher cannot index.
/// Only an omission from that overestimate can be a source diagnostic.
fn check_selected_coverage(
    context: &mut Context,
    parameters: &[Parameter],
    places: &[Expr],
    premises: &[Expr],
) -> Result<(), Error> {
    let mut known = vec![false; parameters.len()];
    for place in places {
        let Some(found) = variables(context, parameters, place)? else {
            return Ok(());
        };
        for (known, found) in known.iter_mut().zip(found) {
            *known |= found;
        }
    }
    if known.iter().all(|&covered| covered) {
        return Ok(());
    }
    // Proof binders were stripped from the telescope below. A class-valued
    // premise could still determine an output parameter through synthesis.
    for premise in premises {
        if context.grind_class_domain(premise)? {
            return Ok(());
        }
    }
    let ids: Vec<_> = parameters.iter().map(|p| p.id.clone()).collect();
    if !context.grind_coverage_possible(&ids, known)? {
        return Err(invalid_parameter(
            "invalid pattern(s), some theorem parameters cannot be instantiated",
        ));
    }
    Ok(())
}

impl Theorem {
    fn prepare(
        context: &mut Context,
        evidence: &Typed,
        level_params: &[Name],
        kind: PatternKind,
    ) -> Result<Option<Self>, Error> {
        let saved = context.txn.lctx.clone();
        let result = (|| {
            let mut type_ = normalize(context, &evidence.type_)?;
            let mut parameters = Vec::new();
            // Stop at a proof binder. After data instantiation the ordinary
            // implication engine can discharge it, including an ensuing forall.
            // This avoids guessing a dependent proof argument during matching.
            while let ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } = type_.node()
            {
                if is_prop(context, binder_type)? {
                    break;
                }
                if parameters.len() >= MAX_PARAMETERS {
                    return Err(resource());
                }
                let local = context.equality_local(binder_type.clone())?;
                context.txn.lctx.add_param(
                    local.id.clone(),
                    local.user_name,
                    binder_type.clone(),
                    *binder_info,
                );
                parameters.push(Parameter {
                    id: local.id.clone(),
                });
                let opened = context.substitute(body, &Expr::fvar(local.id))?;
                type_ = normalize(context, &opened)?;
            }
            if parameters.is_empty()
                && kind != PatternKind::Definition
                && (matches!(type_.node(), ExprNode::ForallE { .. })
                    || !matches!(
                        kind,
                        PatternKind::EqualityLeft
                            | PatternKind::EqualityRight
                            | PatternKind::EqualityBoth
                    ))
            {
                return Ok(None);
            }
            let mut conclusion = type_.clone();
            let mut premises = Vec::new();
            let mut implicit_premise = false;
            while let ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } = conclusion.node()
            {
                if body.has_loose_bvars() || !is_prop(context, binder_type)? {
                    break;
                }
                implicit_premise |= *binder_info == BinderInfo::InstImplicit;
                premises.push(binder_type.clone());
                conclusion = normalize(context, body)?;
            }
            // A dependent premise or a later data binder leaves the telescope
            // incomplete. The pin may be able to use those additional inputs.
            let complete =
                !implicit_premise && !matches!(conclusion.node(), ExprNode::ForallE { .. });
            let mut patterns = Vec::new();
            let places = if kind == PatternKind::Local {
                for place in premises.iter().chain(std::iter::once(&conclusion)) {
                    for (pattern, covered) in candidates(context, &parameters, place)? {
                        if covered.iter().all(|covered| *covered) {
                            let group = vec![pattern];
                            if !patterns.contains(&group) {
                                patterns.push(group);
                            }
                        }
                    }
                }
                let mut forwards = premises.clone();
                forwards.push(conclusion.clone());
                if let Some(group) = collect_group(context, &parameters, &forwards, false)?
                    && !patterns.contains(&group)
                {
                    patterns.push(group);
                }
                let mut backwards = vec![conclusion];
                backwards.extend(premises.into_iter().rev());
                backwards
            } else {
                match kind {
                    PatternKind::Definition
                    | PatternKind::EqualityLeft
                    | PatternKind::EqualityRight
                    | PatternKind::EqualityBoth => {
                        let sides = equality_target(&conclusion)
                            .map(|(_, _, left, right)| (left, right))
                            .or_else(|| {
                                equality::heterogeneous_target(&conclusion)
                                    .map(|(_, _, left, _, right)| (left, right))
                            })
                            .or_else(|| binary(&conclusion, "Iff"));
                        let Some((left, right)) = sides else {
                            if complete && kind != PatternKind::Definition {
                                return Err(invalid_parameter(
                                    "invalid E-matching equality theorem, conclusion must be an equality",
                                ));
                            }
                            return Ok(None);
                        };
                        for (side, selected) in [
                            (&left, kind != PatternKind::EqualityRight),
                            (
                                &right,
                                matches!(
                                    kind,
                                    PatternKind::EqualityRight | PatternKind::EqualityBoth
                                ),
                            ),
                        ] {
                            if !selected {
                                continue;
                            }
                            // Both directions must independently cover every
                            // parameter; merging their coverage would silently
                            // turn `_=_` into a different multi-pattern.
                            let Some(group) = equality_pattern(context, &parameters, side)? else {
                                if kind != PatternKind::Definition && complete {
                                    if parameter_at(&parameters, side).is_some() {
                                        return Err(invalid_parameter(
                                            "invalid pattern, (non-forbidden) application expected",
                                        ));
                                    }
                                    check_selected_coverage(
                                        context,
                                        &parameters,
                                        std::slice::from_ref(side),
                                        &premises,
                                    )?;
                                }
                                return Ok(None);
                            };
                            if !patterns.contains(&group) {
                                patterns.push(group);
                            }
                        }
                        Vec::new()
                    }
                    PatternKind::Forward => {
                        if complete && premises.is_empty() {
                            return Err(invalid_parameter(
                                "invalid `grind` forward theorem, no propositional hypotheses",
                            ));
                        }
                        premises
                    }
                    PatternKind::Backward => {
                        if complete {
                            check_selected_coverage(
                                context,
                                &parameters,
                                std::slice::from_ref(&conclusion),
                                &premises,
                            )?;
                        }
                        vec![conclusion]
                    }
                    PatternKind::LeftRight => {
                        premises.push(conclusion);
                        premises
                    }
                    PatternKind::Default | PatternKind::Parameter | PatternKind::RightLeft => {
                        if kind == PatternKind::RightLeft {
                            premises.reverse();
                        }
                        let mut places = vec![conclusion];
                        places.extend(premises);
                        places
                    }
                    PatternKind::Local => unreachable!("local patterns selected above"),
                    PatternKind::User | PatternKind::FunCC => return Err(unsupported()),
                }
            };
            if let Some(group) = collect_group(
                context,
                &parameters,
                &places,
                kind == PatternKind::Parameter,
            )? && !patterns.contains(&group)
            {
                patterns.push(group);
            }
            if patterns.is_empty() {
                if complete && kind == PatternKind::Forward {
                    // Every premise was already counted as a possible input.
                    check_selected_coverage(context, &parameters, &places, &[])?;
                }
                return Ok(None);
            }
            if patterns.len() > MAX_PATTERNS {
                return Err(resource());
            }
            Ok(Some(Self {
                evidence: evidence.clone(),
                level_params: level_params.to_vec(),
                parameters,
                patterns,
                captured: false,
                symbols: Vec::new(),
            }))
        })();
        // A cutoff while opening the telescope must not leave its pattern
        // variables visible to later goals, instance search or source lookup.
        context.txn.lctx = saved;
        result
    }

    /// Open one user-specified simultaneous pattern group. Serialized patterns
    /// are abstracted over the *entire* telescope, including proof premises;
    /// matching binds only its data prefix and leaves premises on the proof.
    fn prepare_explicit(
        context: &mut Context,
        evidence: &Typed,
        level_params: &[Name],
        row: &crate::grind_patterns::GrindPattern,
    ) -> Result<Self, Error> {
        if row.num_params as usize > MAX_PARAMETERS || row.patterns.len() > MAX_PATTERNS {
            return Err(resource());
        }
        if row.data_params > row.num_params || row.patterns.is_empty() {
            return Err(unsupported());
        }
        crate::grind_patterns::validate(&context.txn.env, row)
            .map_err(crate::source::grind_patterns::registry_error)?;
        let capture = row.captured.as_ref();
        let source_patterns = capture.map_or(row.patterns.as_slice(), |capture| {
            capture.patterns.as_slice()
        });
        let declaration_levels = context
            .txn
            .env
            .find(&row.declaration)
            .ok_or_else(unsupported)?
            .constant_val()
            .level_params
            .clone();
        if declaration_levels.len() != level_params.len() {
            return Err(unsupported());
        }
        let levels: Vec<_> = level_params.iter().cloned().map(Level::param).collect();
        let saved = context.txn.lctx.clone();
        let result = (|| {
            let mut type_ = if capture.is_some() {
                evidence.type_.clone()
            } else {
                normalize(context, &evidence.type_)?
            };
            let mut parameters = Vec::new();
            let mut locals = Vec::new();
            for _ in 0..row.data_params {
                context.tick()?;
                let ExprNode::ForallE {
                    binder_type,
                    body,
                    binder_info,
                    ..
                } = type_.node()
                else {
                    return Err(unsupported());
                };
                if is_prop(context, binder_type)? && !body.has_loose_bvar(0) {
                    return Err(unsupported());
                }
                let local = context.equality_local(binder_type.clone())?;
                context.txn.lctx.add_param(
                    local.id.clone(),
                    local.user_name,
                    binder_type.clone(),
                    *binder_info,
                );
                parameters.push(Parameter {
                    id: local.id.clone(),
                });
                let value = Expr::fvar(local.id);
                let opened = context.substitute(body, &value)?;
                locals.push(value);
                type_ = if capture.is_some() {
                    opened
                } else {
                    normalize(context, &opened)?
                };
            }
            let mut conclusion = type_;
            for _ in row.data_params..row.num_params {
                context.tick()?;
                let ExprNode::ForallE {
                    binder_type, body, ..
                } = conclusion.node()
                else {
                    return Err(unsupported());
                };
                if body.has_loose_bvars() || !is_prop(context, binder_type)? {
                    return Err(unsupported());
                }
                conclusion = if capture.is_some() {
                    body.clone()
                } else {
                    normalize(context, body)?
                };
            }
            if matches!(conclusion.node(), ExprNode::ForallE { .. })
                || !is_prop(context, &conclusion)?
            {
                return Err(unsupported());
            }
            let mut group = Vec::new();
            let mut covered = vec![false; parameters.len()];
            for pattern in source_patterns {
                context.tick()?;
                let pattern = context.instantiate_params(pattern, &declaration_levels, &levels)?;
                // subst_loose expects the original outer-to-inner order. The
                // trailing proof binders occupy the indices below this cutoff.
                let pattern = pattern
                    .subst_loose(row.num_params - row.data_params, &locals)
                    .map_err(|_| resource())?;
                let pattern = if capture.is_some() {
                    // The registration already selected and normalized this
                    // trigger. A later reducibility change must not rewrite it.
                    pattern
                } else {
                    let pattern = normalize(context, &pattern)?;
                    folded_projection(context, &pattern)?
                };
                if !matches!(
                    pattern.node(),
                    ExprNode::App { .. } | ExprNode::Const { .. }
                ) || !pattern_head(context, &parameters, &pattern)?
                {
                    return Err(unsupported());
                }
                let Some(found) = variables(context, &parameters, &pattern)? else {
                    return Err(unsupported());
                };
                for (covered, found) in covered.iter_mut().zip(found) {
                    *covered |= found;
                }
                group.push(pattern);
            }
            if !covered.iter().all(|covered| *covered) && capture.is_none() {
                return Err(unsupported());
            }
            Ok(Self {
                evidence: evidence.clone(),
                level_params: level_params.to_vec(),
                parameters,
                patterns: vec![group],
                captured: capture.is_some(),
                symbols: capture.map_or_else(Vec::new, |capture| capture.symbols.clone()),
            })
        })();
        context.txn.lctx = saved;
        result
    }

    fn instantiate(
        &self,
        context: &mut Context,
        arguments: &[Expr],
        levels: &[Level],
    ) -> Result<Option<Typed>, Error> {
        let mut type_ =
            context.instantiate_params(&self.evidence.type_, &self.level_params, levels)?;
        let mut value =
            context.instantiate_params(&self.evidence.value, &self.level_params, levels)?;
        for argument in arguments {
            context.tick()?;
            type_ = normalize(context, &type_)?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = type_.node()
            else {
                return Ok(None);
            };
            let Some(actual) = context.known_type(argument)? else {
                return Ok(None);
            };
            if !convert(context, &actual, binder_type)? {
                return Ok(None);
            }
            type_ = context.substitute(body, argument)?;
            value = Expr::app(value, argument.clone());
        }
        Ok(Some(Typed {
            value,
            type_: normalize(context, &type_)?,
        }))
    }

    /// Instantiate a captured pattern whose compound support arguments were
    /// wildcarded (`[grind_dontcare]`): infer missing type/level parameters by
    /// unifying matched argument types and synthesize missing class instances
    /// inside a rolled-back trial so zero trial metavariables leak.
    fn instantiate_partial(
        &self,
        context: &mut Context,
        terms: &[Option<Expr>],
        levels: &[Option<Level>],
    ) -> Result<Option<PartialInstantiation>, Error> {
        context.flush(false)?;
        let saved = context.txn.clone();
        let result = (|| -> Result<Option<PartialInstantiation>, Error> {
            let mut inst_levels = Vec::with_capacity(levels.len());
            for maybe_level in levels {
                context.tick()?;
                match maybe_level {
                    Some(level) => inst_levels.push(level.clone()),
                    None => inst_levels.push(context.level()?),
                }
            }
            let mut type_ = context.instantiate_params(
                &self.evidence.type_,
                &self.level_params,
                &inst_levels,
            )?;
            let mut value = context.instantiate_params(
                &self.evidence.value,
                &self.level_params,
                &inst_levels,
            )?;
            let mut chosen = Vec::with_capacity(terms.len());
            for maybe_arg in terms {
                context.tick()?;
                type_ = normalize(context, &type_)?;
                let ExprNode::ForallE {
                    binder_type,
                    body,
                    binder_info,
                    ..
                } = type_.node()
                else {
                    return Ok(None);
                };
                let binder_type = binder_type.clone();
                let body = body.clone();
                let binder_info = *binder_info;
                let arg = match maybe_arg {
                    Some(argument) => {
                        let Some(actual) = context.known_type(argument)? else {
                            return Ok(None);
                        };
                        let budget = UnificationBudget::new(context.kernel);
                        match context.txn.unify(&actual, &binder_type, budget) {
                            Ok(_) => argument.clone(),
                            Err(
                                UnificationError::HeartbeatLimit
                                | UnificationError::StepLimit { .. }
                                | UnificationError::NodeLimit { .. }
                                | UnificationError::AssignmentLimit { .. }
                                | UnificationError::Cancelled,
                            ) => return Err(resource()),
                            Err(_) => return Ok(None),
                        }
                    }
                    None => {
                        let mut head_ty = context.whnf(&binder_type)?;
                        while let ExprNode::App { f, .. } = head_ty.node() {
                            context.tick()?;
                            head_ty = f.clone();
                        }
                        let is_class = matches!(
                            head_ty.node(),
                            ExprNode::Const { name, .. }
                                if context.instance_registry()?.is_class(name)
                        );
                        if binder_info == BinderInfo::InstImplicit || is_class {
                            context.instance_hole(binder_type)?
                        } else {
                            context.hole(binder_type)?
                        }
                    }
                };
                type_ = context.substitute(&body, &arg)?;
                value = Expr::app(value, arg.clone());
                chosen.push(arg);
            }
            match context.resolve_instances(false) {
                Ok(()) => {}
                Err(NatDefinitionElabError::Inference(SourceInferenceError::ResourceLimit)) => {
                    return Err(resource());
                }
                Err(_) => return Ok(None),
            }
            match context.flush(false) {
                Ok(()) => {}
                Err(NatDefinitionElabError::Inference(SourceInferenceError::ResourceLimit)) => {
                    return Err(resource());
                }
                Err(_) => return Ok(None),
            }
            let mut resolved_args = Vec::with_capacity(chosen.len());
            for arg in &chosen {
                let arg = context.instantiate(arg)?;
                if arg.has_expr_mvar() || arg.has_level_mvar() {
                    return Ok(None);
                }
                resolved_args.push(arg);
            }
            let mut resolved_levels = Vec::with_capacity(inst_levels.len());
            for level in &inst_levels {
                let level = context
                    .txn
                    .universes
                    .instantiate(level)
                    .map_err(|error| failure(SourceInferenceError::Universe(error)))?;
                if level.has_mvar() {
                    return Ok(None);
                }
                resolved_levels.push(level);
            }
            let value = context.instantiate(&value)?;
            let type_ = context.instantiate(&type_)?;
            if value.has_expr_mvar()
                || value.has_level_mvar()
                || type_.has_expr_mvar()
                || type_.has_level_mvar()
            {
                return Ok(None);
            }
            Ok(Some((
                Typed {
                    value,
                    type_: normalize(context, &type_)?,
                },
                resolved_args,
                resolved_levels,
            )))
        })();
        let spent = context.txn.budget.clone();
        context.txn = saved;
        context.txn.budget = spent;
        result
    }
}

impl Theorem {
    /// A group is simultaneous. An absent opaque head rules out just
    /// that group, and only until another theorem introduces the symbol.
    /// Keep all other heads, including projections and reducible aliases.
    fn may_trigger(
        &self,
        context: &mut Context,
        symbols: &std::collections::BTreeSet<Name>,
    ) -> Result<bool, Error> {
        if self.captured {
            return Ok(self.symbols.iter().all(|s| symbols.contains(s)));
        }
        'group: for group in &self.patterns {
            for term in group {
                let (function, _) = head(context, term)?;
                if let ExprNode::Const { name, .. } = function.node()
                    && !symbols.contains(name)
                    && matches!(
                        context.txn.env.find(name),
                        Some(fln_env::constants::ConstantInfo::Opaque(_))
                    )
                {
                    continue 'group;
                }
            }
            return Ok(true);
        }
        Ok(false)
    }
}

impl Quantifiers {
    /// A zero-binder global is instantiated once, but explicit modifiers
    /// must still pass pattern selection *before* the fact can be asserted.
    pub(super) fn check_ground_modifier(
        context: &mut Context,
        evidence: &Typed,
        kind: PatternKind,
    ) -> Result<(), Error> {
        match kind {
            PatternKind::EqualityLeft | PatternKind::EqualityRight | PatternKind::EqualityBoth => {
                Theorem::prepare(context, evidence, &[], kind)?.ok_or_else(unsupported)?;
                Ok(())
            }
            PatternKind::Forward => Err(invalid_parameter(
                "invalid `grind` forward theorem, no propositional hypotheses",
            )),
            PatternKind::Default | PatternKind::Backward
                if matches!(evidence.type_.node(), ExprNode::App { .. })
                    && pattern_head(context, &[], &evidence.type_)? =>
            {
                Ok(())
            }
            _ => Err(unsupported()),
        }
    }

    /// The prefix registered before saturation comes from parameters and
    /// the imported registry. Later entries are derived or local.
    pub(super) fn len(&self) -> usize {
        self.theorems.len()
    }

    /// Overestimate which external hypotheses can participate. Start with
    /// all observed symbols, then close under *whole* active statements,
    /// including conclusions whose instances have not been generated yet.
    pub(super) fn external_hypotheses(
        &self,
        context: &mut Context,
        count: usize,
        graph: &Equalities,
        hypotheses: &mut Vec<Expr>,
    ) -> Result<std::collections::BTreeSet<Name>, Error> {
        let mut terms: Vec<_> = graph.nodes.iter().map(|node| node.term.clone()).collect();
        let mut symbols = std::collections::BTreeSet::new();
        let mut seen = HashSet::new();
        let mut pending: Vec<_> = self.theorems[..count].iter().collect();
        loop {
            while let Some(term) = terms.pop() {
                context.tick()?;
                if !seen.insert(term.clone()) {
                    continue;
                }
                match term.node() {
                    ExprNode::Const { name, .. } => {
                        symbols.insert(name.clone());
                    }
                    ExprNode::App { f, a } => terms.extend([f.clone(), a.clone()]),
                    ExprNode::Lam {
                        binder_type, body, ..
                    }
                    | ExprNode::ForallE {
                        binder_type, body, ..
                    } => {
                        terms.extend([binder_type.clone(), body.clone()]);
                    }
                    ExprNode::MData { expr, .. } => terms.push(expr.clone()),
                    ExprNode::Proj { .. } => {
                        let folded = folded_projection(context, &term)?;
                        if folded == term {
                            return Err(unsupported());
                        }
                        terms.push(folded);
                    }
                    ExprNode::LetE {
                        type_, value, body, ..
                    } => {
                        terms.extend([type_.clone(), value.clone(), body.clone()]);
                    }
                    _ => {}
                }
            }
            let mut inactive = Vec::new();
            for theorem in pending {
                context.tick()?;
                if theorem.may_trigger(context, &symbols)? {
                    terms.push(theorem.evidence.type_.clone());
                    hypotheses.push(theorem.evidence.type_.clone());
                } else {
                    inactive.push(theorem);
                }
            }
            if terms.is_empty() {
                return Ok(symbols);
            }
            pending = inactive;
        }
    }

    pub fn register(
        &mut self,
        context: &mut Context,
        evidence: &Typed,
        level_params: &[Name],
        kind: PatternKind,
    ) -> Result<bool, Error> {
        let Some(theorem) = Theorem::prepare(context, evidence, level_params, kind)? else {
            return Ok(false);
        };
        self.push(theorem)?;
        Ok(true)
    }

    /// Captured registry rows activate only when all their symbols occur, as the pin's
    /// theorem activation does, so [`MAX_THEOREMS`] bounds what one round can match
    /// ([`Self::instantiate`]), not the registry: a non-`only` grind registers every
    /// imported row. A theorem without captured symbols is active in every round and
    /// counts here.
    fn push(&mut self, theorem: Theorem) -> Result<(), Error> {
        if !theorem.captured
            && self
                .theorems
                .iter()
                .filter(|theorem| !theorem.captured)
                .count()
                >= MAX_THEOREMS
        {
            return Err(resource());
        }
        self.theorems.push(theorem);
        Ok(())
    }

    pub fn register_explicit(
        &mut self,
        context: &mut Context,
        evidence: &Typed,
        level_params: &[Name],
        row: &crate::grind_patterns::GrindPattern,
    ) -> Result<(), Error> {
        let theorem = Theorem::prepare_explicit(context, evidence, level_params, row)?;
        self.push(theorem)
    }

    fn tick(&mut self, context: &mut Context) -> Result<(), Error> {
        context.tick()?;
        self.matches = self.matches.checked_add(1).ok_or_else(resource)?;
        if self.matches > MAX_MATCHES {
            return Err(resource());
        }
        Ok(())
    }

    fn match_level(
        &mut self,
        context: &mut Context,
        parameters: &[Name],
        pattern: &Level,
        ground: &Level,
        substitution: &mut Substitution,
    ) -> Result<bool, Error> {
        use fln_core::level::LevelView;
        let mut pending = vec![(pattern.clone(), ground.clone())];
        while let Some((pattern, ground)) = pending.pop() {
            self.tick(context)?;
            let pattern = pattern.normalize_fixpoint();
            let ground = ground.normalize_fixpoint();
            if let LevelView::Param(name) = pattern.view()
                && let Some(index) = parameters.iter().position(|parameter| parameter == name)
            {
                if let Some(previous) = &substitution.levels[index] {
                    if !previous.is_equiv(&ground) {
                        return Ok(false);
                    }
                } else {
                    substitution.levels[index] = Some(ground);
                }
                continue;
            }
            if pattern == ground {
                continue;
            }
            match (pattern.view(), ground.view()) {
                (LevelView::Succ(a), LevelView::Succ(b)) => pending.push((a.clone(), b.clone())),
                (LevelView::Max(a, b), LevelView::Max(c, d))
                | (LevelView::IMax(a, b), LevelView::IMax(c, d)) => {
                    pending.push((a.clone(), c.clone()));
                    pending.push((b.clone(), d.clone()));
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Ground annotations use equality or reducible-and-instance conversion.
    /// As in the pin's withoutModifyingMCtx branch, polymorphic ground patterns
    /// get private universe holes whose assignments cannot choose theorem levels.
    fn match_captured_ground(
        &mut self,
        context: &mut Context,
        graph: &Equalities,
        theorem: &Theorem,
        pattern: &Expr,
        ground: &Expr,
    ) -> Result<bool, Error> {
        self.tick(context)?;
        context.flush(false)?;
        let saved = context.txn.clone();
        let result = (|| {
            let mut levels = Vec::with_capacity(theorem.level_params.len());
            for _ in &theorem.level_params {
                levels.push(context.level()?);
            }
            let pattern = context.instantiate_params(pattern, &theorem.level_params, &levels)?;
            if !pattern.has_level_mvar() && graph.equivalent(context, &pattern, ground)? {
                return Ok(true);
            }
            let mut budget = UnificationBudget::new(context.kernel);
            budget.transparency = UnificationTransparency::Instances;
            budget.zeta_delta = true;
            context.proof_types_match_at(&pattern, ground, budget)
        })();
        let spent = context.txn.budget.clone();
        context.txn = saved;
        context.txn.budget = spent;
        result
    }

    fn match_term(
        &mut self,
        context: &mut Context,
        graph: &Equalities,
        theorem: &Theorem,
        terms: (&Expr, &Expr),
        substitution: Substitution,
        depth: usize,
    ) -> Result<Vec<Substitution>, Error> {
        let (mut pattern, ground) = terms;
        self.tick(context)?;
        if depth >= MAX_MATCH_DEPTH {
            return Err(resource());
        }
        if theorem.captured {
            if crate::grind_patterns::is_wildcard(pattern) {
                return Ok(vec![substitution]);
            }
            if let Some(value) = crate::grind_patterns::ground_pattern(pattern) {
                return Ok(
                    if self.match_captured_ground(context, graph, theorem, value, ground)? {
                        vec![substitution]
                    } else {
                        Vec::new()
                    },
                );
            }
        } else {
            while let ExprNode::MData { expr, .. } = pattern.node() {
                self.tick(context)?;
                pattern = expr;
            }
        }
        // A pattern's function symbol matches the same constant syntactically, as the pin's
        // e-matcher compares symbols. Normalizing first would unfold a reducible one, such as a
        // structure projection function, and then no constant could match it.
        if let (
            ExprNode::Const {
                name: left,
                levels: a,
            },
            ExprNode::Const {
                name: right,
                levels: b,
            },
        ) = (pattern.node(), ground.node())
            && left == right
            && a.len() == b.len()
        {
            let mut substitution = substitution;
            for (a, b) in a.iter().zip(b) {
                if !self.match_level(context, &theorem.level_params, a, b, &mut substitution)? {
                    return Ok(Vec::new());
                }
            }
            return Ok(vec![substitution]);
        }
        // Keep the ground spelling for theorem application: reducing a
        // dictionary projection can hide arithmetic from the theory hook.
        // Matching and the instance's domain check retain checked conversion.
        let original_ground = ground;
        let ground = normalize(context, ground)?;
        let ground = &ground;
        if let Some(index) = parameter_at(&theorem.parameters, pattern) {
            if let Some(previous) = &substitution.terms[index] {
                return Ok(if graph.equivalent(context, previous, ground)? {
                    vec![substitution]
                } else {
                    Vec::new()
                });
            }
            let mut substitution = substitution;
            substitution.terms[index] = Some(original_ground.clone());
            return Ok(vec![substitution]);
        }
        let ground = folded_projection(context, ground)?;
        let ground = &ground;
        let Some(found) = variables(context, &theorem.parameters, pattern)? else {
            return Ok(Vec::new());
        };
        if !theorem.captured && !found.iter().any(|found| *found) && theorem.level_params.is_empty()
        {
            if graph.equivalent(context, pattern, ground)? {
                return Ok(vec![substitution]);
            }
            // A ground application need not have been internalized itself:
            // `flip false` can match `flip (flip true)` after the inner call
            // is equated with false. Continue through the same structural
            // matcher instead of manufacturing the unseen pattern as a fact.
            if !matches!(pattern.node(), ExprNode::App { .. }) {
                return Ok(Vec::new());
            }
        }
        match (pattern.node(), ground.node()) {
            (
                ExprNode::Const {
                    name: left,
                    levels: a,
                },
                ExprNode::Const {
                    name: right,
                    levels: b,
                },
            ) if left == right && a.len() == b.len() => {
                let mut substitution = substitution;
                for (a, b) in a.iter().zip(b) {
                    if !self.match_level(context, &theorem.level_params, a, b, &mut substitution)? {
                        return Ok(Vec::new());
                    }
                }
                return Ok(vec![substitution]);
            }
            (ExprNode::Sort { level: a }, ExprNode::Sort { level: b }) => {
                let mut substitution = substitution;
                return Ok(
                    if self.match_level(context, &theorem.level_params, a, b, &mut substitution)? {
                        vec![substitution]
                    } else {
                        Vec::new()
                    },
                );
            }
            (ExprNode::FVar { .. } | ExprNode::Lit { .. }, _) => {
                return Ok(if graph.equivalent(context, pattern, ground)? {
                    vec![substitution]
                } else {
                    Vec::new()
                });
            }
            _ => {}
        }
        let ExprNode::App {
            f: pattern_f,
            a: pattern_a,
        } = pattern.node()
        else {
            return Ok(Vec::new());
        };
        let mut answers = Vec::new();
        let mut seen = HashSet::new();
        for equivalent in graph.class_terms(context, ground)? {
            self.tick(context)?;
            let equivalent = folded_projection(context, &equivalent)?;
            let ExprNode::App { f, a } = equivalent.node() else {
                continue;
            };
            for partial in self.match_term(
                context,
                graph,
                theorem,
                (pattern_f, f),
                substitution.clone(),
                depth + 1,
            )? {
                for answer in
                    self.match_term(context, graph, theorem, (pattern_a, a), partial, depth + 1)?
                {
                    self.tick(context)?;
                    if seen.insert(answer.clone()) {
                        if answers.len() >= MAX_SUBSTITUTIONS {
                            return Err(resource());
                        }
                        answers.push(answer);
                    }
                }
            }
        }
        Ok(answers)
    }

    pub fn instantiate(
        &mut self,
        context: &mut Context,
        graph: &Equalities,
    ) -> Result<Vec<Typed>, Error> {
        let mut instances = Vec::new();
        // Snapshot before matching: no theorem in this round can see terms
        // manufactured by an earlier theorem in the same round.
        let ground_patterns = self.theorems.iter().any(|theorem| {
            theorem.parameters.is_empty()
                || theorem
                    .patterns
                    .iter()
                    .flatten()
                    .any(|pattern| matches!(pattern.node(), ExprNode::Const { .. }))
        });
        let terms: Vec<_> = graph
            .nodes
            .iter()
            .filter(|node| {
                node.application.is_some()
                    || matches!(node.term.node(), ExprNode::Proj { .. })
                    || (ground_patterns && matches!(node.term.node(), ExprNode::Const { .. }))
            })
            .map(|node| node.term.clone())
            .collect();
        let mut symbols = HashSet::new();
        if self.theorems.iter().any(|theorem| theorem.captured) {
            // Graph nodes share expression DAGs. Retain visited expressions
            // across the whole snapshot, including temporary projection views,
            // so repeated children neither multiply work nor reuse saved IDs.
            let mut symbol_terms = HashSet::new();
            for node in &graph.nodes {
                let view = folded_projection(context, &node.term)?;
                let mut pending = vec![&view];
                while let Some(term) = pending.pop() {
                    self.tick(context)?;
                    if !symbol_terms.insert(term.clone()) {
                        continue;
                    }
                    match term.node() {
                        ExprNode::Const { name, .. } => {
                            symbols.insert(name.clone());
                        }
                        ExprNode::App { f, a } => pending.extend([f, a]),
                        ExprNode::MData { expr, .. } => pending.push(expr),
                        _ => {}
                    }
                }
            }
        }
        let active = |theorem: &Theorem| {
            !theorem.captured
                || theorem
                    .symbols
                    .iter()
                    .all(|symbol| symbols.contains(symbol))
        };
        if self
            .theorems
            .iter()
            .filter(|theorem| active(theorem))
            .count()
            > MAX_THEOREMS
        {
            return Err(resource());
        }
        for (index, theorem) in self.theorems.clone().into_iter().enumerate() {
            if !active(&theorem) {
                continue;
            }
            for patterns in &theorem.patterns {
                let mut substitutions = vec![Substitution {
                    terms: vec![None; theorem.parameters.len()],
                    levels: vec![None; theorem.level_params.len()],
                }];
                for pattern in patterns {
                    let mut next = Vec::new();
                    let mut seen = HashSet::new();
                    for substitution in substitutions {
                        for term in &terms {
                            self.tick(context)?;
                            if !matching_heads(context, graph, pattern, term)? {
                                continue;
                            }
                            for answer in self.match_term(
                                context,
                                graph,
                                &theorem,
                                (pattern, term),
                                substitution.clone(),
                                0,
                            )? {
                                if seen.insert(answer.clone()) {
                                    if next.len() >= MAX_SUBSTITUTIONS {
                                        return Err(resource());
                                    }
                                    next.push(answer);
                                }
                            }
                        }
                    }
                    substitutions = next;
                    if substitutions.is_empty() {
                        break;
                    }
                }
                for substitution in substitutions {
                    self.tick(context)?;
                    let (key, instance) = if let (Some(arguments), Some(levels)) = (
                        substitution
                            .terms
                            .iter()
                            .cloned()
                            .collect::<Option<Vec<_>>>(),
                        substitution
                            .levels
                            .iter()
                            .cloned()
                            .collect::<Option<Vec<_>>>(),
                    ) {
                        let key = (index, arguments.clone(), levels.clone());
                        if self.instances.contains(&key) {
                            continue;
                        }
                        let Some(instance) = theorem.instantiate(context, &arguments, &levels)?
                        else {
                            continue;
                        };
                        (key, instance)
                    } else if theorem.captured {
                        let Some((instance, arguments, levels)) = theorem.instantiate_partial(
                            context,
                            &substitution.terms,
                            &substitution.levels,
                        )?
                        else {
                            continue;
                        };
                        let key = (index, arguments, levels);
                        if self.instances.contains(&key) {
                            continue;
                        }
                        (key, instance)
                    } else {
                        continue;
                    };
                    if self.rounds >= MAX_ROUNDS || self.instances.len() >= MAX_INSTANCES {
                        return Err(resource());
                    }
                    self.instances.insert(key);
                    instances.push(instance);
                }
            }
        }
        if !instances.is_empty() {
            self.rounds += 1;
        }
        Ok(instances)
    }
}

#[cfg(test)]
mod tests;
