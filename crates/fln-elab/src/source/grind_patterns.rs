//! Global explicit triggers, elaborated in the admitted theorem's telescope.
//! The pinned command is Lean/Elab/Tactic/Grind/Main.lean:elabGrindPattern.
//! Unsupported normalization and constraint forms refuse before publication.
use super::*;
use crate::grind_patterns::{self as registry, GrindPattern, GrindPatternError};
use fln_env::constants::ConstantInfo;
mod capture;
mod import;
pub use import::import_captured;
#[cfg(test)]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PatternScope {
    Global,
    Local,
    Scoped,
}

pub struct Request<'a> {
    scope: PatternScope,
    declaration: &'a Syntax,
    patterns: Vec<&'a Syntax>,
    constraints: Vec<&'a Syntax>,
}

pub fn registry_error(error: GrindPatternError) -> NatDefinitionElabError {
    match error {
        GrindPatternError::Limit => failure(SourceInferenceError::ResourceLimit),
        error => failure(SourceInferenceError::GrindPattern(error)),
    }
}

fn unsupported(feature: &'static str) -> NatDefinitionElabError {
    registry_error(GrindPatternError::Unsupported(feature))
}

pub fn command(syntax: &Syntax) -> Result<Request<'_>, NatDefinitionElabError> {
    let [
        kind,
        keyword,
        attribute,
        declaration,
        arrow,
        patterns,
        constraints,
    ] = expect_node(
        syntax,
        &parser_kind(&["Command", "grindPattern"]),
        7,
        "a grind_pattern command",
    )?
    else {
        return Err(unsupported("malformed command"));
    };
    let [kind] = expect_node(
        kind,
        &parser_kind(&["Term", "attrKind"]),
        1,
        "grind_pattern scope",
    )?
    else {
        return Err(unsupported("malformed command scope"));
    };
    let scope = match expect_null_args(kind, "grind_pattern scope")? {
        [] => PatternScope::Global,
        [syntax] if syntax.kind() == Some(&parser_kind(&["Term", "local"])) => {
            let parts = expect_node(
                syntax,
                &parser_kind(&["Term", "local"]),
                1,
                "local grind_pattern scope",
            )?;
            expect_atom(&parts[0], "local", "local grind_pattern keyword")?;
            PatternScope::Local
        }
        [syntax] if syntax.kind() == Some(&parser_kind(&["Term", "scoped"])) => {
            let parts = expect_node(
                syntax,
                &parser_kind(&["Term", "scoped"]),
                1,
                "scoped grind_pattern scope",
            )?;
            expect_atom(&parts[0], "scoped", "scoped grind_pattern keyword")?;
            PatternScope::Scoped
        }
        _ => return Err(unsupported("malformed command scope")),
    };
    expect_atom(keyword, "grind_pattern", "grind_pattern keyword")?;
    match expect_null_args(attribute, "grind registry selection")? {
        [] => {}
        [
            open,
            Syntax::Ident {
                val, preresolved, ..
            },
            close,
        ] if *val == Name::from_components(["grind"]) && preresolved.is_empty() => {
            expect_atom(open, "[", "grind registry opener")?;
            expect_atom(close, "]", "grind registry closer")?;
        }
        _ => return Err(unsupported("a custom grind registry")),
    }
    if !matches!(declaration, Syntax::Ident { preresolved, .. } if preresolved.is_empty()) {
        return Err(unsupported("a non-global or pre-resolved theorem name"));
    }
    if !matches!(arrow, Syntax::Atom { val, .. } if val == "=>" || val == "⇒") {
        return Err(unsupported("a malformed pattern arrow"));
    }
    let mut where_constraints = Vec::new();
    match expect_null_args(constraints, "grind pattern constraints")? {
        [] => {}
        [block] => {
            let parts = expect_node(
                block,
                &parser_kind(&["Command", "grindPatternCnstrs"]),
                2,
                "grind_pattern where constraints",
            )?;
            expect_atom(&parts[0], "where", "grind_pattern where keyword")?;
            let items = expect_null_args(&parts[1], "grind_pattern constraint list")?;
            if items.is_empty() || items.len() > registry::MAX_PATTERNS {
                return Err(unsupported("malformed where constraints"));
            }
            where_constraints.extend(items.iter());
        }
        _ => return Err(unsupported("malformed where constraints")),
    }
    let parts = expect_null_args(patterns, "grind multipattern")?;
    if parts.is_empty() || parts.len() % 2 == 0 {
        return Err(unsupported("an empty or malformed multipattern"));
    }
    if parts.len() > registry::MAX_PATTERNS * 2 - 1 {
        return Err(failure(SourceInferenceError::ResourceLimit));
    }
    let mut patterns = Vec::new();
    for (index, pattern) in parts.iter().enumerate() {
        if index % 2 == 0 {
            patterns.push(pattern);
        } else {
            expect_atom(pattern, ",", "grind pattern separator")?;
        }
    }
    Ok(Request {
        scope,
        declaration,
        patterns,
        constraints: where_constraints,
    })
}

fn proposition(context: &mut Context, expression: &Expr) -> Result<bool, NatDefinitionElabError> {
    let Some(type_) = context.known_type(expression)? else {
        return Err(unsupported("an unknown theorem or parameter type"));
    };
    let type_ = context.whnf(&type_)?;
    Ok(matches!(type_.node(), ExprNode::Sort { level } if level.normalize_fixpoint().is_zero()))
}

/// Compile without changing the supplied environment or lexical scope. All
/// terms are checked before normalization can erase an ill-typed subexpression.
/// Returns `Ok(None)` when a valid `grind_pattern` carries `where` constraints
/// (all patterns, coverage, and constraints are validated against the theorem's
/// telescope, while constrained rows stay out of the unconstrained native journal).
pub fn compile_command(
    env: &Environment,
    scope: &SourceScope,
    kernel: Budget,
    request: &Request<'_>,
) -> Result<Option<GrindPattern>, NatDefinitionElabError> {
    if request.scope == PatternScope::Scoped && scope.namespace.is_anonymous() {
        return Err(registry_error(GrindPatternError::Invalid(
            "scoped `grind_pattern` must be declared inside a namespace",
        )));
    }
    let constrained = !request.constraints.is_empty();
    let row = compile_inner(env, scope, kernel, request, constrained)?;
    if !constrained && request.scope == PatternScope::Global {
        Ok(Some(row))
    } else {
        Ok(None)
    }
}

/// Compile an unconstrained global `grind_pattern` command into a native row.
pub fn compile(
    env: &Environment,
    scope: &SourceScope,
    kernel: Budget,
    request: &Request<'_>,
) -> Result<GrindPattern, NatDefinitionElabError> {
    if request.scope != PatternScope::Global {
        return Err(unsupported("local or scoped registration"));
    }
    if !request.constraints.is_empty() {
        return Err(unsupported("where constraints"));
    }
    compile_inner(env, scope, kernel, request, false)
}

fn compile_inner(
    env: &Environment,
    scope: &SourceScope,
    kernel: Budget,
    request: &Request<'_>,
    constrained: bool,
) -> Result<GrindPattern, NatDefinitionElabError> {
    let Syntax::Ident { val, .. } = request.declaration else {
        return Err(unsupported("a theorem name"));
    };
    let declaration = scope::executable::resolve(env, scope, val)?
        .ok_or_else(|| failure(SourceInferenceError::UnknownConstant(val.clone())))?;
    let info = env.find(&declaration).ok_or_else(|| {
        registry_error(GrindPatternError::UnknownDeclaration(declaration.clone()))
    })?;
    let level_parameters = info.constant_val().level_params.clone();
    let mut cursor = info.constant_val().type_.clone();
    let mut context = Context::scoped(env, kernel, scope)?;
    context.infer_level_params = false;
    context.level_params = scope.universes.clone();
    for parameter in scope.variables.levels() {
        if !context.level_params.contains(parameter) {
            context.level_params.push(parameter.clone());
        }
    }
    const NON_PROOF_KIND: &str = "an unsafe or non-proof declaration kind";
    let candidate = registry::safe_proof_candidate(info);
    let is_proposition = match proposition(&mut context, &cursor) {
        Ok(is_proposition) => is_proposition,
        // Only a type shown not to be a proposition makes the program wrong. A kind native
        // matching does not take, whose type cannot be classified here, stays that gap.
        Err(_) if !candidate => return Err(unsupported(NON_PROOF_KIND)),
        Err(error) => return Err(error),
    };
    if !is_proposition {
        // The pin's `getProofFor` refuses any constant that is not originally a theorem unless its
        // type `isProp` (vendored `Lean/Meta/Tactic/Grind/EMatchTheorem.lean:871-876`): an axiom
        // or definition of a data type, an inductive type, a recursor. That is the program's
        // error, so it is checked before the kind below, which is a gap of ours.
        return Err(registry_error(GrindPatternError::Invalid(
            "invalid E-matching theorem, type is not a proposition",
        )));
    }
    if !candidate {
        // A proof the pin accepts (an `unsafe axiom` of a proposition registers there) but
        // native matching does not take.
        return Err(unsupported(NON_PROOF_KIND));
    }
    let mut locals = Vec::new();
    let mut data_params = 0u32;
    let mut proof_suffix = false;
    let mut contiguous_data_prefix = true;
    // Match forallTelescope, not forallTelescopeReducing: binder names come from
    // the declaration's actual telescope, not an unfolded result-type alias.
    while let ExprNode::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = cursor.node()
    {
        context.tick()?;
        if locals.len() >= registry::MAX_PARAMETERS as usize {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        let proof = proposition(&mut context, binder_type)?;
        if proof && !body.has_loose_bvar(0) {
            proof_suffix = true;
        } else if proof_suffix {
            if constrained {
                contiguous_data_prefix = false;
            } else {
                return Err(unsupported(if proof {
                    "a dependent proof parameter"
                } else {
                    "a data parameter following a proof parameter"
                }));
            }
        } else {
            data_params += 1;
        }
        let id = FVarId(context.fresh_name()?);
        context.txn.lctx.add_param(
            id.clone(),
            binder_name.clone(),
            binder_type.clone(),
            *binder_info,
        );
        let opened = context.substitute(body, &Expr::fvar(id.clone()))?;
        locals.push(id);
        cursor = opened;
    }
    let is_not_conclusion = matches!(
        cursor.node(),
        ExprNode::App { f, .. }
            if matches!(f.node(), ExprNode::Const { name, levels }
                if *name == Name::from_components(["Not"]) && levels.is_empty())
    );
    if !is_not_conclusion && matches!(context.whnf(&cursor)?.node(), ExprNode::ForallE { .. }) {
        return Err(unsupported("a telescope exposed by a result-type alias"));
    }
    let num_params =
        u32::try_from(locals.len()).map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
    let mut checking_levels = level_parameters;
    for parameter in &context.level_params {
        if !checking_levels.contains(parameter) {
            checking_levels.push(parameter.clone());
        }
    }
    let mut patterns = Vec::new();
    for syntax in &request.patterns {
        // Pattern elaboration must not create auxiliary proof declarations
        // that this metadata-only transaction could publish without admission.
        let mut pending = vec![*syntax];
        while let Some(syntax) = pending.pop() {
            context.tick()?;
            if let Syntax::Node { kind, args, .. } = syntax {
                if *kind == parser_kind(&["Term", "byTactic"]) {
                    return Err(unsupported("a tactic proof inside a pattern"));
                }
                pending.extend(args);
            }
        }
        let term = context.term(syntax, None)?;
        let term = context.finish(term)?;
        context.check_grind_pattern_term(&term, &checking_levels, true)?;
        let mut expression = context.prepare_grind_pattern(&term.value)?;
        for (index, id) in locals.iter().enumerate() {
            context.tick()?;
            expression = expression
                .abstract_fvar(id, num_params - index as u32 - 1)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
        }
        patterns.push(expression);
    }
    let (captured, found) = context.capture_grind_patterns(&patterns, constrained)?;
    context.check_grind_coverage(&locals, data_params, contiguous_data_prefix, &found)?;
    if constrained {
        validate_grind_constraints(&mut context, &locals, &request.constraints)?;
    }
    let row = GrindPattern {
        declaration,
        num_params,
        data_params,
        patterns,
        captured: Some(captured),
    };
    if !constrained {
        registry::validate(env, &row).map_err(registry_error)?;
    }
    Ok(row)
}

fn syntax_has_sorry_or_tactic(syntax: &Syntax) -> Result<bool, NatDefinitionElabError> {
    let mut stack = vec![syntax];
    let mut steps = 0usize;
    while let Some(node) = stack.pop() {
        steps += 1;
        if steps > 100_000 {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        match node {
            Syntax::Atom { val, .. } if val == "sorry" || val == "admit" => return Ok(true),
            Syntax::Node { kind, args, .. } => {
                if *kind == parser_kind(&["Term", "byTactic"]) {
                    return Ok(true);
                }
                stack.extend(args);
            }
            _ => {}
        }
    }
    Ok(false)
}

fn validate_nat_literal(syntax: &Syntax) -> Result<(), NatDefinitionElabError> {
    let [Syntax::Atom { val, .. }] = expect_node(
        syntax,
        &Name::from_components(["num"]),
        1,
        "grind constraint numeral",
    )?
    else {
        return Err(registry_error(GrindPatternError::Invalid(
            "invalid constraint numeral",
        )));
    };
    if val.is_empty() || !val.bytes().all(|b| b.is_ascii_digit()) {
        return Err(registry_error(GrindPatternError::Invalid(
            "invalid constraint numeral",
        )));
    }
    Ok(())
}

/// Replace earlier theorem telescope FVars in `expr` with fresh metavariables
/// so `elabCnstrRHS` (`Lean/Elab/Tactic/Grind/Main.lean:41-60`) accepts
/// polymorphic terms like `f =/= some` where `f : α → Option β`.
fn generalize_telescope_fvars(
    context: &mut Context,
    locals: &[FVarId],
    expr: &Expr,
) -> Result<Expr, NatDefinitionElabError> {
    let mut current = expr.clone();
    let mut replacements: Vec<(FVarId, Expr)> = Vec::new();
    for id in locals {
        context.tick()?;
        let Some(decl) = context.txn.lctx.find(id).cloned() else {
            continue;
        };
        let mut decl_type = decl.type_;
        for (prev_id, prev_hole) in &replacements {
            decl_type = decl_type
                .abstract_fvar(prev_id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?
                .subst_loose(0, std::slice::from_ref(prev_hole))
                .map_err(|_| failure(SourceInferenceError::Scope))?;
        }
        let hole = context.hole(decl_type)?;
        replacements.push((id.clone(), hole));
    }
    for (id, hole) in &replacements {
        context.tick()?;
        current = current
            .abstract_fvar(id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?
            .subst_loose(0, std::slice::from_ref(hole))
            .map_err(|_| failure(SourceInferenceError::Scope))?;
    }
    Ok(current)
}

/// Validate `grind_pattern ... where` constraints against the theorem's opened
/// telescope (`Lean/Elab/Tactic/Grind/Main.lean:31-121`).
fn validate_grind_constraints(
    context: &mut Context,
    locals: &[FVarId],
    constraints: &[&Syntax],
) -> Result<(), NatDefinitionElabError> {
    let cnstr_kind = |name: &str| parser_kind(&["Command", "GrindCnstr", name]);
    let find_lhs = |ctx: &Context, lhs: &Syntax| -> Result<Expr, NatDefinitionElabError> {
        let Syntax::Ident { val, .. } = lhs else {
            return Err(registry_error(GrindPatternError::Invalid(
                "invalid constraint, expected local variable identifier",
            )));
        };
        for id in locals {
            if let Some(decl) = ctx.txn.lctx.find(id)
                && decl.user_name == *val
            {
                return Ok(decl.type_.clone());
            }
        }
        Err(registry_error(GrindPatternError::Invalid(
            "invalid constraint, identifier is not a local variable of the theorem",
        )))
    };

    for cnstr in constraints {
        context.tick()?;
        let Syntax::Node { kind, args, .. } = cnstr else {
            return Err(registry_error(GrindPatternError::Invalid(
                "unexpected constraint",
            )));
        };
        if *kind == cnstr_kind("notDefEq") || *kind == cnstr_kind("defEq") {
            let [lhs, _, rhs, _] = args.as_slice() else {
                return Err(registry_error(GrindPatternError::Invalid(
                    "malformed defEq constraint",
                )));
            };
            let local_type = find_lhs(context, lhs)?;
            if syntax_has_sorry_or_tactic(rhs)? {
                return Err(registry_error(GrindPatternError::Invalid(
                    "invalid constraint, rhs contains a synthetic `sorry`",
                )));
            }
            let mut trial = context.clone();
            let hint = generalize_telescope_fvars(&mut trial, locals, &local_type)?;
            let hinted = (|| {
                let term = trial.term(rhs, Some(hint))?;
                trial.resolve_instances(false)?;
                trial.flush(false)?;
                Ok::<_, NatDefinitionElabError>(term)
            })();
            if hinted.is_err() {
                let mut fallback = context.clone();
                let _ = fallback.term(rhs, None)?;
                fallback.resolve_instances(false)?;
                fallback.flush(false)?;
            }
        } else if *kind == cnstr_kind("genLt") || *kind == cnstr_kind("maxInsts") {
            let [_, _, num, _] = args.as_slice() else {
                return Err(registry_error(GrindPatternError::Invalid(
                    "malformed numeric constraint",
                )));
            };
            validate_nat_literal(num)?;
        } else if *kind == cnstr_kind("sizeLt") || *kind == cnstr_kind("depthLt") {
            let [_, lhs, _, num, _] = args.as_slice() else {
                return Err(registry_error(GrindPatternError::Invalid(
                    "malformed size/depth constraint",
                )));
            };
            let _ = find_lhs(context, lhs)?;
            validate_nat_literal(num)?;
        } else if *kind == cnstr_kind("isValue")
            || *kind == cnstr_kind("isStrictValue")
            || *kind == cnstr_kind("notValue")
            || *kind == cnstr_kind("notStrictValue")
            || *kind == cnstr_kind("isGround")
        {
            let [_, lhs, _] = args.as_slice() else {
                return Err(registry_error(GrindPatternError::Invalid(
                    "malformed variable constraint",
                )));
            };
            let _ = find_lhs(context, lhs)?;
        } else if *kind == cnstr_kind("check") || *kind == cnstr_kind("guard") {
            let [_, term_stx, _] = args.as_slice() else {
                return Err(registry_error(GrindPatternError::Invalid(
                    "malformed proposition constraint",
                )));
            };
            if syntax_has_sorry_or_tactic(term_stx)? {
                return Err(registry_error(GrindPatternError::Invalid(
                    "invalid proposition, it contains a synthetic `sorry`",
                )));
            }
            let mut trial = context.clone();
            let term = trial.term(term_stx, Some(Expr::sort(Level::zero())))?;
            let _ = trial.finish(term)?;
        } else {
            return Err(registry_error(GrindPatternError::Invalid(
                "unexpected constraint",
            )));
        }
    }
    Ok(())
}

fn eta_reduce_grind_pattern(expr: &Expr) -> Option<Expr> {
    fn strip_mdata(mut expr: &Expr) -> &Expr {
        while let ExprNode::MData { expr: inner, .. } = expr.node() {
            expr = inner;
        }
        expr
    }
    let mut n = 0u32;
    let mut body = strip_mdata(expr);
    while let ExprNode::Lam {
        body: next_body, ..
    } = body.node()
    {
        n = n.checked_add(1)?;
        body = strip_mdata(next_body);
    }
    if n == 0 {
        return None;
    }
    let mut head = body;
    for expected_bvar in 0..n {
        let ExprNode::App { f, a } = head.node() else {
            return None;
        };
        if !matches!(strip_mdata(a).node(), ExprNode::BVar { idx } if *idx == expected_bvar) {
            return None;
        }
        head = strip_mdata(f);
    }
    // `prepare_grind_pattern` never descends under binders, so `expr` has no
    // outer loose bvars; requiring `!head.has_loose_bvars()` ensures none of
    // the `n` peeled binders appear free in `head`.
    if head.has_loose_bvars() {
        return None;
    }
    Some(head.clone())
}

impl Context {
    /// Fold only a physical projection named by checked structure metadata and
    /// whose admitted definition has the generated projection body. Shared with
    /// E-matching normalization so triggers and observed ground terms agree.
    pub(in crate::source) fn grind_fold_projection(
        &mut self,
        structure: &Name,
        index: u64,
        receiver: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let structures = crate::records::imported::ImportedStructures::read(&self.txn.env)
            .map_err(|error| failure(SourceInferenceError::Record(error)))?;
        let Some(field) = structures.get(structure).and_then(|entry| {
            usize::try_from(index)
                .ok()
                .and_then(|index| entry.fields.get(index))
        }) else {
            return Ok(None);
        };
        let name = field.projection.clone();
        let Some(ConstantInfo::Defn(definition)) = self.txn.env.find(&name).cloned() else {
            return Ok(None);
        };
        let env = self.txn.env.clone();
        let Some(descriptor) =
            crate::records::projection::generated_projection(&env, &definition, || self.tick())?
        else {
            return Ok(None);
        };
        if descriptor.structure != *structure || descriptor.index != index {
            return Ok(None);
        }
        let Some(type_) = self.known_type(receiver)? else {
            return Ok(None);
        };
        let type_ = self.whnf(&type_)?;
        let mut head = &type_;
        let mut parameters = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            self.tick()?;
            parameters.push(a.clone());
            head = f;
        }
        parameters.reverse();
        let ExprNode::Const {
            name: family,
            levels,
        } = head.node()
        else {
            return Ok(None);
        };
        if family != structure
            || parameters.len() != descriptor.parameters
            || levels.len() != definition.base.level_params.len()
        {
            return Ok(None);
        }
        let mut result = Expr::const_(name, levels.clone());
        for parameter in parameters {
            self.tick()?;
            result = Expr::app(result, parameter);
        }
        Ok(Some(Expr::app(result, receiver.clone())))
    }

    fn prepare_grind_pattern(&mut self, root: &Expr) -> Result<Expr, NatDefinitionElabError> {
        enum Task {
            Visit(Expr, usize),
            Apply,
            Projection(Name, u64),
        }
        let mut tasks = vec![Task::Visit(root.clone(), 0)];
        let mut values = Vec::new();
        let mut visited = 0usize;
        while let Some(task) = tasks.pop() {
            self.tick()?;
            visited += 1;
            if visited > 65_536 {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            match task {
                Task::Visit(term, depth) => {
                    if depth >= 128 {
                        return Err(failure(SourceInferenceError::ResourceLimit));
                    }
                    let term = self.whnf_with_transparency(
                        &term,
                        UnificationTransparency::Abbreviations,
                        true,
                    )?;
                    match term.node() {
                        ExprNode::MData { expr, .. } => {
                            tasks.push(Task::Visit(expr.clone(), depth))
                        }
                        ExprNode::App { f, a } => {
                            tasks.push(Task::Apply);
                            tasks.push(Task::Visit(a.clone(), depth + 1));
                            tasks.push(Task::Visit(f.clone(), depth + 1));
                        }
                        ExprNode::Proj {
                            struct_name,
                            idx,
                            expr,
                        } => {
                            tasks.push(Task::Projection(struct_name.clone(), *idx));
                            tasks.push(Task::Visit(expr.clone(), depth + 1));
                        }
                        ExprNode::Const { .. }
                        | ExprNode::FVar { .. }
                        | ExprNode::Sort { .. }
                        | ExprNode::Lit { .. } => values.push(term),
                        ExprNode::Lam { .. } => {
                            // Match Lean's `preprocessPattern` (`EMatchTheorem.lean:285`,
                            // `Sym.etaReduceAll`): e.g. `Exists fun a => p a` passes
                            // `fun a => p a` for `{p : α → Prop}` in `P.choose`.
                            if let Some(reduced) = eta_reduce_grind_pattern(&term) {
                                tasks.push(Task::Visit(reduced, depth + 1));
                            } else {
                                return Err(unsupported(
                                    "a binder, hole or higher-order subpattern",
                                ));
                            }
                        }
                        _ => return Err(unsupported("a binder, hole or higher-order subpattern")),
                    }
                }
                Task::Apply => {
                    let argument = values
                        .pop()
                        .ok_or_else(|| unsupported("a malformed application"))?;
                    let function = values
                        .pop()
                        .ok_or_else(|| unsupported("a malformed application"))?;
                    let Some(type_) = self.known_type(&argument)? else {
                        return Err(unsupported("a pattern argument with unknown type"));
                    };
                    if !matches!(argument.node(), ExprNode::FVar { .. })
                        && proposition(self, &type_)?
                    {
                        // The pin turns compound/ground proof arguments into `dontCare`
                        // before checking coverage (`EMatchTheorem.lean:675,703-707`),
                        // whereas bare theorem-parameter proof variables remain bound.
                        return Err(unsupported(
                            "a proof argument requiring wildcard preprocessing",
                        ));
                    }
                    self.check_grind_support_argument(&function, &argument, &type_)?;
                    values.push(Expr::app(function, argument));
                }
                Task::Projection(structure, index) => {
                    let receiver = values
                        .pop()
                        .ok_or_else(|| unsupported("a malformed projection"))?;
                    let projection = self
                        .grind_fold_projection(&structure, index, &receiver)?
                        .ok_or_else(|| unsupported("an unregistered physical projection"))?;
                    // Folding exposes implicit structure parameters and the
                    // receiver; they obey the same support rules as source apps.
                    let mut application = &projection;
                    while let ExprNode::App { f, a } = application.node() {
                        self.tick()?;
                        let Some(type_) = self.known_type(a)? else {
                            return Err(unsupported("a projection argument with unknown type"));
                        };
                        if !matches!(a.node(), ExprNode::FVar { .. }) && proposition(self, &type_)?
                        {
                            return Err(unsupported(
                                "a proof argument requiring wildcard preprocessing",
                            ));
                        }
                        self.check_grind_support_argument(f, a, &type_)?;
                        application = f;
                    }
                    values.push(projection);
                }
            }
        }
        let result = values
            .pop()
            .ok_or_else(|| unsupported("an empty pattern"))?;
        if !values.is_empty() {
            return Err(unsupported("malformed pattern normalization"));
        }
        Ok(result)
    }

    /// The pin erases nontrivial supporting arguments before coverage checks.
    /// Without its wildcard gadgets, accepting variables that occur only there
    /// would invent a usable trigger. Bare variables and ground support remain
    /// exact; compound type, instance and out-parameter support explicitly refuse.
    fn check_grind_support_argument(
        &mut self,
        function: &Expr,
        argument: &Expr,
        argument_type: &Expr,
    ) -> Result<(), NatDefinitionElabError> {
        if !argument.has_fvar() || matches!(argument.node(), ExprNode::FVar { .. }) {
            return Ok(());
        }
        let argument_type = self.whnf(argument_type)?;
        // Propositions are relevant arguments in the pin, before the instance
        // or type-former classification. Proof-valued arguments refuse earlier.
        if matches!(argument_type.node(), ExprNode::Sort { level } if level.normalize_fixpoint().is_zero())
        {
            return Ok(());
        }
        // This bounded subset also refuses compound function-valued support;
        // exposing an arbitrary codomain would require the pin's full classifier.
        let type_former = matches!(
            argument_type.node(),
            ExprNode::Sort { .. } | ExprNode::ForallE { .. }
        );
        let mut head = &argument_type;
        while let ExprNode::App { f, .. } = head.node() {
            self.tick()?;
            head = f;
        }
        let class = match head.node() {
            ExprNode::Const { name, .. } => self.instance_registry()?.is_class(name),
            _ => false,
        };
        let Some(function_type) = self.known_type(function)? else {
            return Err(unsupported("a pattern function with unknown type"));
        };
        let function_type = self.whnf(&function_type)?;
        let ExprNode::ForallE {
            binder_info,
            binder_type,
            ..
        } = function_type.node()
        else {
            return Err(unsupported("a pattern function without a parameter"));
        };
        let mut domain_head = binder_type;
        loop {
            self.tick()?;
            match domain_head.node() {
                ExprNode::App { f, .. } => domain_head = f,
                ExprNode::MData { expr, .. } => domain_head = expr,
                _ => break,
            }
        }
        let out_parameter = matches!(domain_head.node(), ExprNode::Const { name, .. }
            if *name == Name::from_components(["outParam"])
                || *name == Name::from_components(["semiOutParam"]));
        // Compound type, instance, and out-parameter support arguments are erased
        // to `[grind_dontcare]` by `capture_grind_pattern` before coverage checks,
        // matching Lean 4's `NormalizePattern.goArg` (`EMatchTheorem.lean:642-672`).
        let _ = (type_former, class, binder_info, out_parameter);
        Ok(())
    }

    fn check_grind_pattern_term(
        &mut self,
        term: &Typed,
        level_params: &[Name],
        use_source_reducibility: bool,
    ) -> Result<(), NatDefinitionElabError> {
        let mut value = term.value.clone();
        let mut expected = term.type_.clone();
        for local in self.txn.lctx.clone().decls().iter().rev() {
            self.tick()?;
            let domain = self.instantiate(&local.type_)?;
            value = value
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            expected = expected
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            if let Some(local_value) = &local.value {
                let local_value = self.instantiate(local_value)?;
                value = Expr::let_e(
                    local.user_name.clone(),
                    domain.clone(),
                    local_value.clone(),
                    value,
                    false,
                );
                expected = Expr::let_e(
                    local.user_name.clone(),
                    domain,
                    local_value,
                    expected,
                    false,
                );
            } else {
                value = Expr::lam(
                    local.user_name.clone(),
                    domain.clone(),
                    value,
                    local.binder_info,
                );
                expected =
                    Expr::forall_e(local.user_name.clone(), domain, expected, local.binder_info);
            }
        }
        // Source elaboration respects its current transparency policy.
        // Rechecking a stored witness uses ordinary kernel conversion, so a
        // later irreducibility attribute cannot invalidate existing metadata.
        let reducibility = if use_source_reducibility {
            Some(crate::reducibility::table(&self.txn.env).map_err(|error| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Reducibility(error),
                )))
            })?)
        } else {
            None
        };
        let no_opaque_definitions = std::collections::BTreeSet::new();
        let remaining = if self.txn.budget.max_heartbeats == 0 {
            u64::MAX
        } else {
            self.txn
                .budget
                .max_heartbeats
                .saturating_sub(self.txn.budget.heartbeats_consumed)
        };
        let outcome = fln_kernel::check_type_with_unfolding(
            &self.txn.env,
            level_params,
            &value,
            &expected,
            self.kernel
                .narrowed(self.kernel.steps.min(remaining), self.kernel.depth),
            fln_kernel::DefEqUnfolding {
                opaque_definitions: reducibility
                    .as_ref()
                    .map_or(&no_opaque_definitions, |table| table.opaque_definitions()),
                unfold_theorems: false,
                allow_unsafe: false,
            },
        );
        let consumed = match &outcome {
            Outcome::Complete(Verdict::Accepted { consumption })
            | Outcome::Complete(Verdict::Rejected { consumption, .. }) => consumption.steps_used,
            Outcome::Inconclusive(problem) => match &problem.cause {
                fln_core::outcome::InconclusiveCause::ResourceExhausted { usage }
                    if matches!(usage.reason, fln_core::diag::ResourceReason::ExecutionSteps) =>
                {
                    usage.observed
                }
                _ => 0,
            },
            _ => 0,
        };
        self.txn.budget.heartbeats_consumed =
            self.txn.budget.heartbeats_consumed.saturating_add(consumed);
        match outcome {
            Outcome::Complete(Verdict::Accepted { .. }) => Ok(()),
            outcome => Err(failure(SourceInferenceError::TypeObligation(Box::new(
                outcome,
            )))),
        }
    }
}
