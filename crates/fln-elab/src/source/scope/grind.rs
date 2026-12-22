//! Source requests for `@[grind ...]` and `attribute [grind ...] ...`
//! (vendored `Lean/Meta/Tactic/Grind/Attr.lean`, `EMatchTheorem.lean`, and
//! `ExtAttr.lean`).
//!
//! Every attribute request is strictly validated against the admitted
//! declaration's type and kind. When an E-matching pattern fits the native
//! `grind_patterns` journal, it is registered globally so `by grind` uses it
//! immediately and `.olean` exports persist it.
use super::*;
use crate::grind_patterns::{self as registry, GrindPattern, GrindPatternError};
use fln_env::constants::ConstantInfo;
use std::collections::HashSet;

const MAX_ATTRIBUTE_ITEMS: usize = 4096;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Global,
    Local,
    Scoped,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Modifier {
    Infer,
    Eq { generalize: bool },
    EqRhs { generalize: bool },
    EqBoth { generalize: bool },
    EqBwd,
    Bwd { generalize: bool },
    Fwd,
    LR,
    RL,
    Def { generalize: bool },
    Ext,
    Cases { eager: bool },
    Intro,
    Inj,
    FunCC,
    Unfold,
    Symbol,
    Gen,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Request {
    pub kind: Kind,
    pub modifier: Modifier,
    pub min_indexable: bool,
    /// `true` for `@[lia ...]` / `@[lia! ...]` (`Lean.Meta.Grind.liaExt`,
    /// vendored Lean/Meta/Tactic/Grind/Attr.lean:271): validated with the
    /// exact same rules as `@[grind ...]`, without leaking into `grindExt`.
    pub lia: bool,
}

fn refused(expected: &'static str) -> NatDefinitionElabError {
    NatDefinitionElabError::UnexpectedSyntax { expected }
}

fn invalid(message: &'static str) -> NatDefinitionElabError {
    failure(SourceInferenceError::GrindPattern(
        GrindPatternError::Invalid(message),
    ))
}

fn registry_error(error: GrindPatternError) -> NatDefinitionElabError {
    match error {
        GrindPatternError::Limit => failure(SourceInferenceError::ResourceLimit),
        error => failure(SourceInferenceError::GrindPattern(error)),
    }
}

fn parse_modifier(syntax: &Syntax) -> Result<Modifier, NatDefinitionElabError> {
    let parts = expect_null_args(syntax, "grind attribute modifier")?;
    if parts.is_empty() {
        return Ok(Modifier::Infer);
    }
    let [mod_node] = parts else {
        return Err(refused("grind attribute modifier"));
    };
    let [inner] = expect_node(
        mod_node,
        &parser_kind(&["Attr", "grindMod"]),
        1,
        "grind attribute modifier",
    )?
    else {
        return Err(refused("grind attribute modifier"));
    };
    let Syntax::Node { kind, args, .. } = inner else {
        return Err(refused("grind attribute modifier"));
    };
    let has_gen = |slot: &Syntax| -> Result<bool, NatDefinitionElabError> {
        Ok(!expect_null_args(slot, "grind gen modifier")?.is_empty())
    };
    if *kind == parser_kind(&["Attr", "grindUsr"]) {
        // Lean/Meta/Tactic/Grind/Attr.lean:200 (`throwInvalidUsrModifier`):
        // `usr` is only valid as a tactic parameter (`grind only [usr thm]`).
        return Err(invalid(
            "invalid `[grind usr]` attribute, `usr` modifier is only valid in `grind` parameters",
        ));
    }
    if *kind == parser_kind(&["Attr", "grindEq"]) {
        let [_, gen_slot] = args.as_slice() else {
            return Err(refused("grind = modifier"));
        };
        return Ok(Modifier::Eq {
            generalize: has_gen(gen_slot)?,
        });
    }
    if *kind == parser_kind(&["Attr", "grindEqRhs"]) {
        let [_, _, gen_slot] = args.as_slice() else {
            return Err(refused("grind =_ modifier"));
        };
        return Ok(Modifier::EqRhs {
            generalize: has_gen(gen_slot)?,
        });
    }
    if *kind == parser_kind(&["Attr", "grindEqBoth"]) {
        let [_, _, _, gen_slot] = args.as_slice() else {
            return Err(refused("grind _=_ modifier"));
        };
        return Ok(Modifier::EqBoth {
            generalize: has_gen(gen_slot)?,
        });
    }
    if *kind == parser_kind(&["Attr", "grindEqBwd"]) {
        return Ok(Modifier::EqBwd);
    }
    if *kind == parser_kind(&["Attr", "grindBwd"]) {
        let [_, gen_slot] = args.as_slice() else {
            return Err(refused("grind ← modifier"));
        };
        return Ok(Modifier::Bwd {
            generalize: has_gen(gen_slot)?,
        });
    }
    if *kind == parser_kind(&["Attr", "grindFwd"]) {
        return Ok(Modifier::Fwd);
    }
    if *kind == parser_kind(&["Attr", "grindLR"]) {
        return Ok(Modifier::LR);
    }
    if *kind == parser_kind(&["Attr", "grindRL"]) {
        return Ok(Modifier::RL);
    }
    if *kind == parser_kind(&["Attr", "grindDef"]) {
        let [_, gen_slot] = args.as_slice() else {
            return Err(refused("grind . modifier"));
        };
        return Ok(Modifier::Def {
            generalize: has_gen(gen_slot)?,
        });
    }
    if *kind == parser_kind(&["Attr", "grindExt"]) {
        return Ok(Modifier::Ext);
    }
    if *kind == parser_kind(&["Attr", "grindCases"]) {
        return Ok(Modifier::Cases { eager: false });
    }
    if *kind == parser_kind(&["Attr", "grindCasesEager"]) {
        return Ok(Modifier::Cases { eager: true });
    }
    if *kind == parser_kind(&["Attr", "grindIntro"]) {
        return Ok(Modifier::Intro);
    }
    if *kind == parser_kind(&["Attr", "grindInj"]) {
        return Ok(Modifier::Inj);
    }
    if *kind == parser_kind(&["Attr", "grindFunCC"]) {
        return Ok(Modifier::FunCC);
    }
    if *kind == parser_kind(&["Attr", "grindUnfold"]) {
        return Ok(Modifier::Unfold);
    }
    if *kind == parser_kind(&["Attr", "grindSym"]) {
        return Ok(Modifier::Symbol);
    }
    if *kind == parser_kind(&["Attr", "grindGen"]) {
        return Ok(Modifier::Gen);
    }
    Err(refused("supported grind attribute modifier"))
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
    let (min_indexable, lia) = if kind == &parser_kind(&["Attr", "grind"]) {
        (false, false)
    } else if kind == &parser_kind(&["Attr", "grind!"]) {
        (true, false)
    } else if kind == &parser_kind(&["Attr", "lia"]) {
        (false, true)
    } else if kind == &parser_kind(&["Attr", "lia!"]) {
        (true, true)
    } else {
        return Ok(None);
    };
    let [_, mod_slot] = args.as_slice() else {
        return Err(refused("grind attribute"));
    };
    let modifier = parse_modifier(mod_slot)?;
    let scope = expect_node(
        &parts[0],
        &parser_kind(&["Term", "attrKind"]),
        1,
        "attribute kind",
    )?;
    let kind = match expect_null_args(&scope[0], "grind attribute kind")? {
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
        _ => return Err(refused("global, local or scoped grind attribute")),
    };
    Ok(Some(Request {
        kind,
        modifier,
        min_indexable,
        lia,
    }))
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
        return Err(refused("grind attribute on one admitted declaration"));
    }
    Ok(rows)
}

pub fn command(syntax: &Syntax) -> Result<(Vec<Request>, Vec<Name>), NatDefinitionElabError> {
    let parts = expect_node(
        syntax,
        &parser_kind(&["Command", "attribute"]),
        5,
        "attribute command",
    )?;
    expect_atom(&parts[0], "attribute", "attribute keyword")?;
    expect_atom(&parts[1], "[", "attribute opener")?;
    expect_atom(&parts[3], "]", "attribute closer")?;
    let entries = expect_null_args(&parts[2], "attribute list")?;
    if entries.len() > MAX_ATTRIBUTE_ITEMS * 2 {
        return Err(failure(SourceInferenceError::ResourceLimit));
    }
    if entries.is_empty() || entries.len() % 2 == 0 {
        return Err(refused("a nonempty attribute list"));
    }
    let mut requests = Vec::new();
    for (index, entry) in entries.iter().enumerate() {
        if index % 2 == 0 {
            requests.push(attribute(entry)?.ok_or_else(|| refused("a grind attribute"))?);
        } else {
            expect_atom(entry, ",", "attribute separator")?;
        }
    }
    let declarations = expect_null_args(&parts[4], "attribute declarations")?;
    if declarations.len() > MAX_ATTRIBUTE_ITEMS {
        return Err(failure(SourceInferenceError::ResourceLimit));
    }
    if declarations.is_empty() {
        return Err(refused("attribute declarations"));
    }
    let declarations = declarations
        .iter()
        .map(|syntax| {
            let Syntax::Ident { val, .. } = syntax else {
                return Err(refused("an attribute declaration name"));
            };
            Ok(val.clone())
        })
        .collect::<Result<_, _>>()?;
    Ok((requests, declarations))
}

fn app_spine(mut expr: &Expr) -> (&Expr, Vec<&Expr>) {
    let mut args = Vec::new();
    while let ExprNode::App { f, a } = expr.node() {
        args.push(a);
        expr = f;
    }
    args.reverse();
    (expr, args)
}

fn equality_sides(expr: &Expr) -> Option<(Expr, Expr)> {
    let (head, args) = app_spine(expr);
    let ExprNode::Const { name, .. } = head.node() else {
        return None;
    };
    if *name == Name::from_components(["Eq"]) && args.len() == 3 {
        Some((args[1].clone(), args[2].clone()))
    } else if *name == Name::from_components(["HEq"]) && args.len() == 4 {
        Some((args[1].clone(), args[3].clone()))
    } else if *name == Name::from_components(["Iff"]) && args.len() == 2 {
        Some((args[0].clone(), args[1].clone()))
    } else {
        None
    }
}

fn is_prop(ctx: &mut Context, expr: &Expr) -> Result<bool, NatDefinitionElabError> {
    let Some(ty) = ctx.known_type(expr)? else {
        return Ok(false);
    };
    let ty = ctx.whnf(&ty)?;
    Ok(matches!(ty.node(), ExprNode::Sort { level } if level.normalize_fixpoint().is_zero()))
}

fn collect_fvars(expr: &Expr, locals: &[FVarId], out: &mut [bool]) {
    let mut stack = vec![expr];
    let mut seen = HashSet::new();
    while let Some(node) = stack.pop() {
        if !node.has_fvar() || !seen.insert(node.allocation_identity()) {
            continue;
        }
        match node.node() {
            ExprNode::FVar { id } => {
                if let Some(pos) = locals.iter().position(|local| local == id) {
                    out[pos] = true;
                }
            }
            ExprNode::App { f, a } => stack.extend([f, a]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => stack.extend([binder_type, body]),
            ExprNode::LetE {
                type_, value, body, ..
            } => stack.extend([type_, value, body]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => stack.push(expr),
            _ => {}
        }
    }
}

fn is_class_domain(ctx: &mut Context, domain: &Expr) -> Result<bool, NatDefinitionElabError> {
    let reduced = ctx.whnf(domain)?;
    let (head, _) = app_spine(&reduced);
    let ExprNode::Const { name, .. } = head.node() else {
        return Ok(false);
    };
    let registry = crate::instances::InstanceRegistry::read_arc(&ctx.txn.env)
        .map_err(instances::registry_error)?;
    Ok(registry.is_class(name))
}

fn is_indexable_pattern(expr: &Expr) -> bool {
    let mut cur = expr;
    while let ExprNode::MData { expr, .. } = cur.node() {
        cur = expr;
    }
    match cur.node() {
        ExprNode::App { .. } => {
            let (head, _) = app_spine(cur);
            matches!(head.node(), ExprNode::Const { name, .. } if ![
                "Eq", "HEq", "Iff", "And", "Or", "Not", "Ne",
            ].iter().any(|blocked| *name == Name::from_components([*blocked])))
        }
        ExprNode::Proj { .. } => true,
        _ => false,
    }
}

fn head_beta_reduce(ctx: &mut Context, mut expr: Expr) -> Result<Expr, NatDefinitionElabError> {
    loop {
        ctx.tick()?;
        while let ExprNode::MData { expr: inner, .. } = expr.node() {
            expr = inner.clone();
        }
        let mut head = &expr;
        let mut args = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            ctx.tick()?;
            args.push(a);
            head = f;
        }
        if args.is_empty() {
            return Ok(expr);
        }
        let mut unwrapped = head;
        while let ExprNode::MData { expr: inner, .. } = unwrapped.node() {
            unwrapped = inner;
        }
        if !matches!(unwrapped.node(), ExprNode::Lam { .. }) {
            return Ok(expr);
        }
        args.reverse();
        let mut current = unwrapped.clone();
        let mut idx = 0usize;
        while idx < args.len() {
            ctx.tick()?;
            while let ExprNode::MData { expr: inner, .. } = current.node() {
                current = inner.clone();
            }
            let ExprNode::Lam { body, .. } = current.node() else {
                break;
            };
            current = ctx.substitute(body, args[idx])?;
            idx += 1;
        }
        for rest in &args[idx..] {
            current = Expr::app(current, (*rest).clone());
        }
        expr = current;
    }
}

/// Extract indexable trigger subterms from a search place (skipping logical
/// connectives / equality heads at the root and descending into arguments).
fn collect_place_patterns(
    ctx: &mut Context,
    place: &Expr,
    out: &mut Vec<Expr>,
) -> Result<(), NatDefinitionElabError> {
    let mut stack = vec![place.clone()];
    let mut seen = HashSet::new();
    while let Some(node) = stack.pop() {
        ctx.tick()?;
        if !seen.insert(node.allocation_identity()) {
            continue;
        }
        // Mirror Lean 4's `preprocessPattern` (`Core.betaReduce` in
        // `EMatchTheorem.lean:281`): reduce head beta redexes such as
        // `(fun i => Fin.induction zero hs i) 0` produced by `@[elab_as_elim]`.
        let reduced = head_beta_reduce(ctx, node)?;
        let cur = &reduced;
        if is_indexable_pattern(cur) {
            out.push(cur.clone());
            continue;
        }
        match cur.node() {
            ExprNode::App { .. } => {
                let (_, args) = app_spine(cur);
                for arg in args.into_iter().rev() {
                    stack.push(arg.clone());
                }
            }
            ExprNode::ForallE {
                binder_type, body, ..
            } if !body.has_loose_bvars() => {
                stack.push(body.clone());
                stack.push(binder_type.clone());
            }
            _ => {}
        }
    }
    Ok(())
}

fn check_coverage(
    ctx: &mut Context,
    locals: &[FVarId],
    binder_infos: &[BinderInfo],
    binder_types: &[Expr],
    patterns: &[Expr],
    generalize: bool,
) -> Result<bool, NatDefinitionElabError> {
    let mut known = vec![false; locals.len()];
    for pattern in patterns {
        collect_fvars(pattern, locals, &mut known);
    }
    let mut used_gen = false;
    if generalize {
        // Mirror `detectGeneralizedPatterns?` (`Lean/Meta/Tactic/Grind/EMatchTheorem.lean:229-260`):
        // for hypotheses `h : x = rhs` (or `HEq x rhs`) where `x` is a theorem parameter
        // not occurring in `rhs`, matching `x` in a pattern generalizes `x` to `genPattern h x rhs`,
        // covering `h` and every parameter occurring in `rhs` (e.g. `Option.pbind_some'`).
        let mut gen_edges: Vec<(usize, usize, Expr)> = Vec::new();
        let mut mapped_lhs = vec![false; locals.len()];
        for (h_idx, ty) in binder_types.iter().enumerate() {
            let (head, args) = app_spine(ty);
            let ExprNode::Const { name, .. } = head.node() else {
                continue;
            };
            let eq_sides = if *name == Name::from_components(["Eq"]) && args.len() == 3 {
                Some((args[1], args[2]))
            } else if *name == Name::from_components(["HEq"]) && args.len() == 4 {
                Some((args[1], args[3]))
            } else {
                None
            };
            let Some((lhs, rhs)) = eq_sides else {
                continue;
            };
            let ExprNode::FVar { id: lhs_id } = lhs.node() else {
                continue;
            };
            let Some(lhs_idx) = locals.iter().position(|local| local == lhs_id) else {
                continue;
            };
            if mapped_lhs[lhs_idx] {
                continue;
            }
            let mut rhs_fvars = vec![false; locals.len()];
            collect_fvars(rhs, locals, &mut rhs_fvars);
            if rhs_fvars[lhs_idx] {
                continue;
            }
            mapped_lhs[lhs_idx] = true;
            gen_edges.push((lhs_idx, h_idx, rhs.clone()));
        }
        loop {
            let mut progress = false;
            for (lhs_idx, h_idx, rhs) in &gen_edges {
                if known[*lhs_idx] {
                    if !known[*h_idx] {
                        known[*h_idx] = true;
                        used_gen = true;
                        progress = true;
                    }
                    let before = known.clone();
                    collect_fvars(rhs, locals, &mut known);
                    if known != before {
                        used_gen = true;
                        progress = true;
                    }
                }
            }
            if !progress {
                break;
            }
        }
    }
    for index in (0..locals.len()).rev() {
        ctx.tick()?;
        if !known[index]
            && binder_infos[index] != BinderInfo::InstImplicit
            && !is_class_domain(ctx, &binder_types[index])?
        {
            if is_prop(ctx, &binder_types[index])? {
                continue;
            }
            return Err(invalid(
                "invalid pattern(s), the following theorem parameters cannot be instantiated",
            ));
        }
        collect_fvars(&binder_types[index], locals, &mut known);
    }
    Ok(used_gen)
}

fn capture_simple_expr(
    expr: &Expr,
    is_arg: bool,
    symbols: &mut Vec<Name>,
    seen_symbols: &mut HashSet<Name>,
    depth: usize,
) -> Option<Expr> {
    if depth > 64 {
        return None;
    }
    if is_arg && !expr.has_loose_bvars() {
        return Some(registry::mark_ground(expr.clone()));
    }
    if is_arg && matches!(expr.node(), ExprNode::BVar { .. }) {
        return Some(expr.clone());
    }
    let (head, args) = app_spine(expr);
    let ExprNode::Const { name, .. } = head.node() else {
        return None;
    };
    if !registry::supported_head(name) {
        return None;
    }
    if seen_symbols.insert(name.clone()) {
        symbols.push(name.clone());
    }
    let mut acc = head.clone();
    for arg in args {
        let captured = capture_simple_expr(arg, true, symbols, seen_symbols, depth + 1)?;
        acc = Expr::app(acc, captured);
    }
    Some(acc)
}

/// Try to lower a validated trigger group into the native `grind_patterns`
/// journal row (including its registration-time `CapturedPatterns` snapshot)
/// so `by grind` activates the theorem automatically and `.olean` export can
/// persist it. Returns `Ok(None)` only for valid Lean v4.36.0 patterns outside
/// `grind_patterns` v1's narrower direct-coverage / first-order storage subset.
fn try_build_native_row(
    env: &Environment,
    declaration: &Name,
    locals: &[FVarId],
    data_params: u32,
    patterns: &[Expr],
) -> Result<Option<GrindPattern>, NatDefinitionElabError> {
    if locals.len() > registry::MAX_PARAMETERS as usize || patterns.is_empty() {
        return Ok(None);
    }
    let num_params = locals.len() as u32;
    let mut abstracted = Vec::with_capacity(patterns.len());
    for pattern in patterns {
        let mut expr = pattern.clone();
        for (index, id) in locals.iter().enumerate() {
            expr = expr
                .abstract_fvar(id, num_params - index as u32 - 1)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
        }
        abstracted.push(expr);
    }
    let mut symbols = Vec::new();
    let mut seen_symbols = HashSet::new();
    let mut captured_patterns = Vec::with_capacity(abstracted.len());
    for pattern in &abstracted {
        let Some(captured) =
            capture_simple_expr(pattern, false, &mut symbols, &mut seen_symbols, 0)
        else {
            return Ok(None);
        };
        captured_patterns.push(captured);
    }
    let row = GrindPattern {
        declaration: declaration.clone(),
        num_params,
        data_params,
        patterns: abstracted,
        captured: Some(registry::CapturedPatterns {
            patterns: captured_patterns,
            symbols,
        }),
    };
    match registry::validate(env, &row) {
        Ok(()) => Ok(Some(row)),
        Err(
            GrindPatternError::Unsupported(_)
            | GrindPatternError::Malformed
            | GrindPatternError::Limit,
        ) => Ok(None),
        Err(error) => Err(registry_error(error)),
    }
}

/// Validate and apply `@[grind ...]` / `attribute [grind ...] ...` requests on
/// an admitted declaration. Returns the updated environment (with any native
/// `grind_patterns` rows registered atomically).
pub fn apply(
    environment: &Environment,
    scope: &SourceScope,
    declaration: &Name,
    requests: &[Request],
    kernel: Budget,
    standalone: bool,
) -> Result<Environment, NatDefinitionElabError> {
    apply_with_kind_env(
        environment,
        None,
        scope,
        declaration,
        requests,
        kernel,
        standalone,
    )
}

/// Like [`apply`], but consults `kind_environment` (when present, e.g. a module's
/// private world while publishing the public interface world where `public theorem`
/// and unexposed `public def` are represented as `ConstantInfo::Axiom`) to classify
/// the original declaration kind, matching Lean's `wasOriginallyTheorem`.
pub fn apply_with_kind_env(
    environment: &Environment,
    kind_environment: Option<&Environment>,
    scope: &SourceScope,
    declaration: &Name,
    requests: &[Request],
    kernel: Budget,
    standalone: bool,
) -> Result<Environment, NatDefinitionElabError> {
    let info = environment.find(declaration).ok_or_else(|| {
        registry_error(GrindPatternError::UnknownDeclaration(declaration.clone()))
    })?;
    let kind_info = kind_environment
        .and_then(|env| env.find(declaration))
        .unwrap_or(info);
    let original_kind = if matches!(kind_info, ConstantInfo::Axiom(_)) {
        crate::original_const_kinds::OriginalConstKinds::read(environment)
            .map_err(|_| registry_error(GrindPatternError::Malformed))?
            .get(declaration)
    } else {
        None
    };
    let is_originally_thm = matches!(kind_info, ConstantInfo::Thm(_))
        || (matches!(kind_info, ConstantInfo::Axiom(_))
            && original_kind == Some(crate::original_const_kinds::OriginalConstKind::Thm));
    let is_originally_defn = matches!(kind_info, ConstantInfo::Defn(_))
        || (matches!(kind_info, ConstantInfo::Axiom(_))
            && original_kind == Some(crate::original_const_kinds::OriginalConstKind::Defn));
    let mut next = environment.clone();
    let mut new_rows = Vec::new();
    for request in requests {
        if request.kind == Kind::Scoped {
            let scoped_namespace = if standalone {
                scope.namespace.clone()
            } else {
                declaration.parent()
            };
            if scoped_namespace.is_anonymous() {
                return Err(refused("scoped grind attribute inside a namespace"));
            }
        }
        match request.modifier {
            Modifier::Ext => {
                // Lean/Meta/Tactic/Grind/ExtAttr.lean:14-17:
                // declaration must be tagged with `[ext]` or be a structure.
                let is_ext = crate::ext::read_with_scopes(&next, &scope.ext_scopes)
                    .map_err(ext::registry_error)?
                    .iter()
                    .any(|lemma| lemma.declaration == *declaration);
                let is_struct = crate::records::imported::ImportedStructures::read(&next)
                    .map_err(|error| failure(SourceInferenceError::Record(error)))?
                    .get(declaration)
                    .is_some();
                if !is_ext && !is_struct {
                    return Err(invalid(
                        "invalid `[grind ext]`, declaration is neither tagged with `[ext]` nor is a structure",
                    ));
                }
                continue;
            }
            Modifier::Cases { .. } => {
                if !matches!(info, ConstantInfo::Induct(_)) {
                    return Err(invalid(
                        "invalid `[grind cases]`, declaration is not an inductive type",
                    ));
                }
                continue;
            }
            Modifier::Intro => {
                let is_ind_pred = if let ConstantInfo::Induct(ind) = info {
                    let mut ctx = Context::scoped(&next, kernel, scope)?;
                    let mut ty = ind.base.type_.clone();
                    while let ExprNode::ForallE {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } = ty.node()
                    {
                        let id = FVarId(ctx.fresh_name()?);
                        ctx.txn.lctx.add_param(
                            id.clone(),
                            binder_name.clone(),
                            binder_type.clone(),
                            *binder_info,
                        );
                        ty = ctx.substitute(body, &Expr::fvar(id))?;
                    }
                    let ty = ctx.whnf(&ty)?;
                    matches!(ty.node(), ExprNode::Sort { level } if level.normalize_fixpoint().is_zero())
                } else {
                    false
                };
                if !is_ind_pred {
                    return Err(invalid(
                        "invalid `[grind intro]`, declaration is not an inductive predicate",
                    ));
                }
                continue;
            }
            Modifier::FunCC => {
                if request.kind != Kind::Global {
                    return Err(registry_error(GrindPatternError::Unsupported(
                        "local or scoped grind funCC attribute",
                    )));
                }
                next = registry::register_fun_cc(&next, declaration).map_err(registry_error)?;
                continue;
            }
            Modifier::Inj | Modifier::Unfold | Modifier::Symbol | Modifier::Gen => {
                continue;
            }
            Modifier::Eq { .. } | Modifier::EqRhs { .. } | Modifier::EqBoth { .. } => {
                // Lean/Meta/Tactic/Grind/EMatchTheorem.lean:1410-1450 (`addGrindEqAttr`)
                if request.min_indexable {
                    return Err(invalid("redundant modifier `!` in `grind` attribute"));
                }
                if is_originally_thm {
                } else if is_originally_defn {
                    if matches!(
                        request.modifier,
                        Modifier::EqRhs { .. } | Modifier::EqBoth { .. }
                    ) {
                        return Err(invalid(
                            "declaration is a definition, you must only use the left-hand side for extracting patterns",
                        ));
                    }
                    continue;
                } else {
                    return Err(invalid(
                        "equational `grind` attribute can only be applied to equational theorems or function definitions",
                    ));
                }
            }
            _ => {
                // Lean/Meta/Tactic/Grind/EMatchTheorem.lean:1451-1457 & Attr.lean:209
                if matches!(kind_info, ConstantInfo::Induct(_))
                    && matches!(request.modifier, Modifier::Infer)
                {
                    continue;
                } else if is_originally_defn {
                    if request.min_indexable {
                        return Err(invalid("redundant modifier `!` in `grind` attribute"));
                    }
                    continue;
                } else if matches!(
                    kind_info,
                    ConstantInfo::Thm(_) | ConstantInfo::Ctor(_) | ConstantInfo::Axiom(_)
                ) {
                } else {
                    return Err(invalid(
                        "`grind` attribute can only be applied to equational theorems or function definitions",
                    ));
                }
            }
        }

        let mut ctx = Context::scoped(&next, kernel, scope)?;
        let decl_ty = info.constant_val().type_.clone();
        if !is_prop(&mut ctx, &decl_ty)? {
            return Err(invalid(
                "invalid E-matching theorem, type is not a proposition",
            ));
        }

        // Open theorem telescope with reducible transparency (matching
        // `withReducible <| forallTelescopeReducing`, EMatchTheorem.lean:1365).
        let mut cursor = decl_ty;
        let mut locals = Vec::new();
        let mut binder_infos = Vec::new();
        let mut binder_types = Vec::new();
        let mut premises = Vec::new();
        let mut data_params = 0u32;
        let mut saw_trailing_proof = false;
        let mut contiguous_data_prefix = true;
        loop {
            ctx.tick()?;
            let reduced =
                ctx.whnf_with_transparency(&cursor, UnificationTransparency::Instances, true)?;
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
            let binder_is_prop = is_prop(&mut ctx, binder_type)?;
            if binder_is_prop && !body.has_loose_bvar(0) {
                premises.push(binder_type.clone());
                saw_trailing_proof = true;
            } else if saw_trailing_proof {
                contiguous_data_prefix = false;
            } else {
                data_params += 1;
            }
            let id = FVarId(ctx.fresh_name()?);
            ctx.txn.lctx.add_param(
                id.clone(),
                binder_name.clone(),
                binder_type.clone(),
                *binder_info,
            );
            let opened = ctx.substitute(body, &Expr::fvar(id.clone()))?;
            locals.push(id);
            binder_infos.push(*binder_info);
            binder_types.push(binder_type.clone());
            cursor = opened;
        }

        let conclusion = cursor;
        let mut pattern_groups: Vec<Vec<Expr>> = Vec::new();
        let mut used_gen = false;
        let generalize = matches!(
            request.modifier,
            Modifier::Eq { generalize: true }
                | Modifier::EqRhs { generalize: true }
                | Modifier::EqBoth { generalize: true }
                | Modifier::Bwd { generalize: true }
                | Modifier::Def { generalize: true }
                | Modifier::Gen
        );
        match request.modifier {
            Modifier::Eq { .. }
            | Modifier::EqRhs { .. }
            | Modifier::EqBoth { .. }
            | Modifier::EqBwd => {
                let Some((lhs, rhs)) = equality_sides(&conclusion) else {
                    return Err(invalid(
                        "invalid equational `grind` theorem, conclusion is not an equality or `Iff`",
                    ));
                };
                let use_lhs = !matches!(request.modifier, Modifier::EqRhs { .. });
                let use_rhs = matches!(
                    request.modifier,
                    Modifier::EqRhs { .. } | Modifier::EqBoth { .. }
                );
                if use_lhs {
                    let mut pats = Vec::new();
                    collect_place_patterns(&mut ctx, &lhs, &mut pats)?;
                    if pats.is_empty() && !locals.is_empty() {
                        return Err(invalid(
                            "invalid `[grind =]` theorem, failed to extract pattern from left-hand side",
                        ));
                    }
                    used_gen |= check_coverage(
                        &mut ctx,
                        &locals,
                        &binder_infos,
                        &binder_types,
                        &pats,
                        generalize,
                    )?;
                    if !pats.is_empty() {
                        pattern_groups.push(pats);
                    }
                }
                if use_rhs {
                    let mut pats = Vec::new();
                    collect_place_patterns(&mut ctx, &rhs, &mut pats)?;
                    if pats.is_empty() && !locals.is_empty() {
                        return Err(invalid(
                            "invalid `[grind =_]` theorem, failed to extract pattern from right-hand side",
                        ));
                    }
                    used_gen |= check_coverage(
                        &mut ctx,
                        &locals,
                        &binder_infos,
                        &binder_types,
                        &pats,
                        generalize,
                    )?;
                    if !pats.is_empty() {
                        pattern_groups.push(pats);
                    }
                }
            }
            Modifier::Fwd => {
                if premises.is_empty() {
                    return Err(invalid(
                        "invalid `grind` forward theorem, theorem does not have propositional hypotheses",
                    ));
                }
                let mut pats = Vec::new();
                for premise in &premises {
                    collect_place_patterns(&mut ctx, premise, &mut pats)?;
                }
                used_gen |= check_coverage(
                    &mut ctx,
                    &locals,
                    &binder_infos,
                    &binder_types,
                    &pats,
                    false,
                )?;
                if !pats.is_empty() {
                    pattern_groups.push(pats);
                }
            }
            Modifier::Bwd { .. } => {
                let mut pats = Vec::new();
                collect_place_patterns(&mut ctx, &conclusion, &mut pats)?;
                used_gen |= check_coverage(
                    &mut ctx,
                    &locals,
                    &binder_infos,
                    &binder_types,
                    &pats,
                    generalize,
                )?;
                if !pats.is_empty() {
                    pattern_groups.push(pats);
                }
            }
            Modifier::LR | Modifier::RL | Modifier::Def { .. } | Modifier::Infer => {
                let mut places = Vec::new();
                if matches!(request.modifier, Modifier::LR) {
                    places.extend(premises.iter().cloned());
                    places.push(conclusion.clone());
                } else if matches!(request.modifier, Modifier::RL) {
                    places.push(conclusion.clone());
                    places.extend(premises.iter().rev().cloned());
                } else {
                    places.push(conclusion.clone());
                    places.extend(premises.iter().cloned());
                }
                let mut pats = Vec::new();
                for place in &places {
                    collect_place_patterns(&mut ctx, place, &mut pats)?;
                }
                used_gen |= check_coverage(
                    &mut ctx,
                    &locals,
                    &binder_infos,
                    &binder_types,
                    &pats,
                    generalize,
                )?;
                if !pats.is_empty() {
                    pattern_groups.push(pats);
                }
            }
            _ => unreachable!("handled above"),
        }

        if !request.lia && request.kind == Kind::Global && contiguous_data_prefix && !used_gen {
            for group in &pattern_groups {
                if let Some(row) =
                    try_build_native_row(&next, declaration, &locals, data_params, group)?
                {
                    new_rows.push(row);
                }
            }
        }
    }
    if !new_rows.is_empty() {
        next = registry::register(&next, &new_rows).map_err(registry_error)?;
    }
    Ok(next)
}
