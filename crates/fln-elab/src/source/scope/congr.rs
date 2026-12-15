//! Source requests for `@[congr]` (`Lean/Meta/Tactic/Simp/SimpCongrTheorems.lean`).
//!
//! Validates every congruence theorem strictly against `mkSimpCongrTheorem`:
//! conclusion must be an `Eq` or `Iff` of two applications of the same constant
//! with equal arity, and every explicit equality/iff hypothesis must determine a
//! previously unresolved RHS parameter applied only to local variables.
use super::*;
use std::collections::HashSet;

const MAX_ATTRIBUTE_ITEMS: usize = 4096;

pub use crate::congr::CongrEntry;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Global,
    Local,
    Scoped,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Request {
    pub kind: Kind,
    pub priority: u32,
}

fn refused(expected: &'static str) -> NatDefinitionElabError {
    NatDefinitionElabError::UnexpectedSyntax { expected }
}

fn invalid(reason: &'static str) -> NatDefinitionElabError {
    NatDefinitionElabError::InvalidModifier { reason }
}

pub(in crate::source) fn attribute(
    syntax: &Syntax,
) -> Result<Option<Request>, NatDefinitionElabError> {
    let parts = expect_node(
        syntax,
        &parser_kind(&["Term", "attrInstance"]),
        2,
        "attribute instance",
    )?;
    let Syntax::Node { kind, args, .. } = &parts[1] else {
        return Ok(None);
    };
    if kind != &parser_kind(&["Attr", "simple"]) {
        return Ok(None);
    }
    let [Syntax::Ident { val, .. }, argument] = args.as_slice() else {
        return Ok(None);
    };
    if val != &Name::from_components(["congr"]) {
        return Ok(None);
    }
    let priority = match expect_null_args(argument, "congr priority")? {
        [] => 1000,
        [priority] => simp::priority_value(priority)?,
        _ => return Err(refused("numeric congr priority")),
    };
    let scope = expect_node(
        &parts[0],
        &parser_kind(&["Term", "attrKind"]),
        1,
        "attribute kind",
    )?;
    let kind = match expect_null_args(&scope[0], "congr attribute kind")? {
        [] => Kind::Global,
        [syntax] if syntax.kind() == Some(&parser_kind(&["Term", "local"])) => {
            let parts = expect_node(
                syntax,
                &parser_kind(&["Term", "local"]),
                1,
                "local attribute",
            )?;
            expect_atom(&parts[0], "local", "local attribute keyword")?;
            Kind::Local
        }
        [syntax] if syntax.kind() == Some(&parser_kind(&["Term", "scoped"])) => {
            let parts = expect_node(
                syntax,
                &parser_kind(&["Term", "scoped"]),
                1,
                "scoped attribute",
            )?;
            expect_atom(&parts[0], "scoped", "scoped attribute keyword")?;
            Kind::Scoped
        }
        _ => return Err(refused("global, local or scoped congr attribute")),
    };
    Ok(Some(Request { kind, priority }))
}

pub fn registrations(syntax: &Syntax) -> Result<Vec<Request>, NatDefinitionElabError> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return Ok(Vec::new());
    };
    if kind != &parser_kind(&["Command", "declaration"]) {
        return Ok(Vec::new());
    }
    let [modifiers, declaration] = args.as_slice() else {
        return Err(refused("a declaration"));
    };
    let modifiers = expect_node(
        modifiers,
        &parser_kind(&["Command", "declModifiers"]),
        7,
        "declaration modifiers",
    )?;
    let mut rows = Vec::new();
    for syntax in visibility::attributes(&modifiers[1])? {
        if rows.len() >= MAX_ATTRIBUTE_ITEMS {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        if let Some(request) = attribute(syntax)? {
            rows.push(request);
        }
    }
    if !rows.is_empty()
        && ![
            "definition",
            "abbrev",
            "opaque",
            "axiom",
            "theorem",
            "instance",
        ]
        .iter()
        .any(|kind| declaration.kind() == Some(&parser_kind(&["Command", kind])))
    {
        return Err(refused("congr on one admitted constant"));
    }
    Ok(rows)
}

fn strip_mdata(mut expr: &Expr) -> &Expr {
    while let ExprNode::MData { expr: inner, .. } = expr.node() {
        expr = inner;
    }
    expr
}

fn app_spine(mut expr: &Expr) -> (&Expr, Vec<&Expr>) {
    let mut args = Vec::new();
    loop {
        expr = strip_mdata(expr);
        match expr.node() {
            ExprNode::App { f, a } => {
                args.push(a);
                expr = f;
            }
            _ => break,
        }
    }
    args.reverse();
    (expr, args)
}

fn eq_or_iff(expr: &Expr) -> Option<(&Expr, &Expr)> {
    let (head, args) = app_spine(expr);
    let ExprNode::Const { name, .. } = head.node() else {
        return None;
    };
    if name == &Name::from_components(["Eq"]) && args.len() == 3 {
        Some((args[1], args[2]))
    } else if name == &Name::from_components(["Iff"]) && args.len() == 2 {
        Some((args[0], args[1]))
    } else {
        None
    }
}

fn collect_fvars_in_set(expr: &Expr, allowed: &HashSet<FVarId>, out: &mut HashSet<FVarId>) {
    let mut visited = HashSet::new();
    let mut stack = vec![expr];
    while let Some(node) = stack.pop() {
        if !visited.insert(node.allocation_identity()) {
            continue;
        }
        match node.node() {
            ExprNode::FVar { id } => {
                if allowed.contains(id) {
                    out.insert(id.clone());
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
            ExprNode::Proj { expr, .. } | ExprNode::MData { expr, .. } => stack.push(expr),
            ExprNode::BVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Const { .. }
            | ExprNode::Lit { .. } => {}
        }
    }
}

/// Mirror `onlyMVarsAt`: true iff every telescope parameter occurring in `expr`
/// is already in `found`.
fn only_params_in(expr: &Expr, all_params: &HashSet<FVarId>, found: &HashSet<FVarId>) -> bool {
    let mut visited = HashSet::new();
    let mut stack = vec![expr];
    while let Some(node) = stack.pop() {
        if !visited.insert(node.allocation_identity()) {
            continue;
        }
        match node.node() {
            ExprNode::FVar { id } => {
                if all_params.contains(id) && !found.contains(id) {
                    return false;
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
            ExprNode::Proj { expr, .. } | ExprNode::MData { expr, .. } => stack.push(expr),
            ExprNode::BVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Const { .. }
            | ExprNode::Lit { .. } => {}
        }
    }
    true
}

/// Validate `declaration` against pinned `Lean.Meta.mkSimpCongrTheorem`
/// (`Lean/Meta/Tactic/Simp/SimpCongrTheorems.lean:56-109`), returning its
/// indexed congruence entry on success.
pub fn validate(
    env: &Environment,
    scope: &SourceScope,
    declaration: &Name,
    priority: u32,
    kernel: Budget,
) -> Result<CongrEntry, NatDefinitionElabError> {
    let info = env
        .find(declaration)
        .ok_or_else(|| failure(SourceInferenceError::UnknownConstant(declaration.clone())))?;
    let mut ctx = Context::scoped(env, kernel, scope)?;
    let mut cursor = info.constant_val().type_.clone();
    let mut params: Vec<(FVarId, BinderInfo, Expr)> = Vec::new();
    let mut all_params: HashSet<FVarId> = HashSet::new();
    loop {
        ctx.tick()?;
        let reduced =
            ctx.whnf_with_transparency(&cursor, UnificationTransparency::Abbreviations, true)?;
        let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = reduced.node()
        else {
            cursor = reduced;
            break;
        };
        let id = FVarId(ctx.fresh_name()?);
        ctx.txn.lctx.add_param(
            id.clone(),
            binder_name.clone(),
            binder_type.clone(),
            *binder_info,
        );
        let opened = ctx.substitute(body, &Expr::fvar(id.clone()))?;
        all_params.insert(id.clone());
        params.push((id, *binder_info, binder_type.clone()));
        cursor = opened;
    }

    let Some((lhs, rhs)) = eq_or_iff(&cursor) else {
        return Err(invalid(
            "Invalid `congr` theorem: Theorem is not an equality or iff",
        ));
    };
    let (lhs_fn, lhs_args) = app_spine(lhs);
    let (rhs_fn, rhs_args) = app_spine(rhs);
    let (ExprNode::Const { name: lhs_name, .. }, ExprNode::Const { name: rhs_name, .. }) =
        (lhs_fn.node(), rhs_fn.node())
    else {
        return Err(invalid(
            "Invalid `congr` theorem: The left- and right-hand sides of the equality are not applications of the same function",
        ));
    };
    if lhs_name != rhs_name || lhs_args.len() != rhs_args.len() {
        return Err(invalid(
            "Invalid `congr` theorem: The left- and right-hand sides of the equality are not applications of the same function",
        ));
    }

    let mut found = HashSet::new();
    for arg in &lhs_args {
        collect_fvars_in_set(arg, &all_params, &mut found);
    }

    let mut hypotheses_pos = Vec::new();
    for (param_index, (param_id, binder_info, binder_type)) in params.iter().enumerate() {
        ctx.tick()?;
        if *binder_info != BinderInfo::Default || found.contains(param_id) {
            continue;
        }
        let saved_lctx = ctx.txn.lctx.clone();
        let mut hyp_cursor = binder_type.clone();
        let mut y_types = Vec::new();
        loop {
            ctx.tick()?;
            let reduced = ctx.whnf_with_transparency(
                &hyp_cursor,
                UnificationTransparency::Abbreviations,
                true,
            )?;
            let ExprNode::ForallE {
                binder_name,
                binder_type: y_type,
                body,
                binder_info: y_info,
            } = reduced.node()
            else {
                hyp_cursor = reduced;
                break;
            };
            let y_id = FVarId(ctx.fresh_name()?);
            ctx.txn
                .lctx
                .add_param(y_id.clone(), binder_name.clone(), y_type.clone(), *y_info);
            y_types.push(y_type.clone());
            hyp_cursor = ctx.substitute(body, &Expr::fvar(y_id))?;
        }
        ctx.txn.lctx = saved_lctx;

        let Some((x_lhs, x_rhs)) = eq_or_iff(&hyp_cursor) else {
            continue;
        };
        for y_type in &y_types {
            if !only_params_in(y_type, &all_params, &found) {
                return Err(invalid(
                    "Invalid `congr` theorem: Argument of hypothesis contains unresolved parameter",
                ));
            }
        }
        if !only_params_in(x_lhs, &all_params, &found) {
            return Err(invalid(
                "Invalid `congr` theorem: Hypothesis left-hand side contains unresolved parameters",
            ));
        }
        let (x_rhs_fn, x_rhs_args) = app_spine(x_rhs);
        let ExprNode::FVar { id: rhs_fn_id } = x_rhs_fn.node() else {
            return Err(invalid(
                "Invalid `congr` theorem: Hypothesis right-hand side head is not a parameter",
            ));
        };
        if !all_params.contains(rhs_fn_id) {
            return Err(invalid(
                "Invalid `congr` theorem: Hypothesis right-hand side head is not a parameter",
            ));
        }
        if found.contains(rhs_fn_id) {
            return Err(invalid(
                "Invalid `congr` theorem: Hypothesis right-hand side head was already resolved",
            ));
        }
        for arg in &x_rhs_args {
            if !matches!(strip_mdata(arg).node(), ExprNode::FVar { .. }) {
                return Err(invalid(
                    "Invalid `congr` theorem: Hypothesis right-hand side argument is not a local variable",
                ));
            }
        }
        found.insert(param_id.clone());
        found.insert(rhs_fn_id.clone());
        let pos =
            u32::try_from(param_index).map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
        hypotheses_pos.push(pos);
    }

    Ok(CongrEntry {
        theorem: declaration.clone(),
        target_fn: lhs_name.clone(),
        arity: lhs_args.len(),
        hypotheses_pos,
        priority,
    })
}

/// Verify an imported `Lean.Meta.congrExtension` entry against the checked
/// `Environment` and derive the target application's arity from the theorem's
/// checked type without trusting `.olean` metadata.
pub fn infer_imported_entry(
    env: &Environment,
    theorem: &Name,
    fun_name: &Name,
    hypotheses_pos: &[u32],
    priority: u32,
    kernel: Budget,
) -> Result<CongrEntry, NatDefinitionElabError> {
    let info = env
        .find(theorem)
        .ok_or_else(|| failure(SourceInferenceError::UnknownConstant(theorem.clone())))?;
    if !env.contains(fun_name) {
        return Err(failure(SourceInferenceError::UnknownConstant(
            fun_name.clone(),
        )));
    }
    let mut cursor = info.constant_val().type_.clone();
    let mut num_params = 0usize;
    let conclusion = loop {
        cursor = strip_mdata(&cursor).clone();
        if let ExprNode::ForallE { body, .. } = cursor.node() {
            num_params = num_params
                .checked_add(1)
                .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
            cursor = body.clone();
            continue;
        }
        if eq_or_iff(&cursor).is_some() {
            break cursor;
        }
        // Fallback: open binders and unfold reducible heads as `mkSimpCongrTheorem` does.
        let mut ctx = Context::scoped(env, kernel, &SourceScope::default())?;
        let mut opened = info.constant_val().type_.clone();
        num_params = 0;
        loop {
            ctx.tick()?;
            let reduced =
                ctx.whnf_with_transparency(&opened, UnificationTransparency::Abbreviations, true)?;
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = reduced.node()
            else {
                opened = reduced;
                break;
            };
            let id = FVarId(ctx.fresh_name()?);
            ctx.txn.lctx.add_param(
                id.clone(),
                binder_name.clone(),
                binder_type.clone(),
                *binder_info,
            );
            opened = ctx.substitute(body, &Expr::fvar(id))?;
            num_params = num_params
                .checked_add(1)
                .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
        }
        break opened;
    };
    let Some((lhs, rhs)) = eq_or_iff(&conclusion) else {
        return Err(invalid(
            "Invalid `congr` theorem: Theorem is not an equality or iff",
        ));
    };
    let (lhs_fn, lhs_args) = app_spine(lhs);
    let (rhs_fn, rhs_args) = app_spine(rhs);
    let (ExprNode::Const { name: lhs_name, .. }, ExprNode::Const { name: rhs_name, .. }) =
        (lhs_fn.node(), rhs_fn.node())
    else {
        return Err(invalid(
            "Invalid `congr` theorem: The left- and right-hand sides of the equality are not applications of the same function",
        ));
    };
    if lhs_name != fun_name || rhs_name != fun_name || lhs_args.len() != rhs_args.len() {
        return Err(invalid(
            "Invalid `congr` theorem: Imported function name or arity does not match the checked theorem",
        ));
    }
    for &pos in hypotheses_pos {
        if (pos as usize) >= num_params {
            return Err(invalid(
                "Invalid `congr` theorem: Hypothesis position exceeds theorem arity",
            ));
        }
    }
    Ok(CongrEntry {
        theorem: theorem.clone(),
        target_fn: fun_name.clone(),
        arity: lhs_args.len(),
        hypotheses_pos: hypotheses_pos.to_vec(),
        priority,
    })
}
