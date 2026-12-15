//! Source requests for the pin's extensionality-theorem registry (`@[ext]` and
//! `attribute [ext] ...`). Syntax describes a request only; registration
//! validates the admitted declaration's actual type against the checked
//! environment and optionally constructs a kernel-checked `<decl>_iff` theorem.
use super::*;
use crate::Declaration;
use crate::ext::{ExtEntry, ExtLemma, ExtRegistryError};
use fln_env::constants::{ConstantInfo, ConstantVal, TheoremVal};

const MAX_ATTRIBUTE_ITEMS: usize = 4096;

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
    pub iff: bool,
    pub flat_false: bool,
}

fn refused(expected: &'static str) -> NatDefinitionElabError {
    NatDefinitionElabError::UnexpectedSyntax { expected }
}

pub(in crate::source) fn registry_error(error: ExtRegistryError) -> NatDefinitionElabError {
    match error {
        ExtRegistryError::Limit => failure(SourceInferenceError::ResourceLimit),
        error => failure(SourceInferenceError::Ext(error)),
    }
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
    let (iff, flat_false, priority) = if kind == &parser_kind(&["Attr", "ext"]) {
        let [head, iff_slot, flat_slot, prio_slot] = args.as_slice() else {
            return Err(refused("ext attribute"));
        };
        expect_atom(head, "ext", "ext attribute keyword")?;
        let iff = expect_null_args(iff_slot, "ext iff option")?.is_empty();
        let flat_false = !expect_null_args(flat_slot, "ext flat option")?.is_empty();
        let priority = match expect_null_args(prio_slot, "ext priority")? {
            [] => 1000,
            [prio] => simp::priority_value(prio)?,
            _ => return Err(refused("ext priority")),
        };
        (iff, flat_false, priority)
    } else if kind == &parser_kind(&["Attr", "simple"]) {
        let [Syntax::Ident { val, .. }, argument] = args.as_slice() else {
            return Ok(None);
        };
        if val != &Name::from_components(["ext"]) {
            return Ok(None);
        }
        let priority = match expect_null_args(argument, "ext priority")? {
            [] => 1000,
            [prio] => simp::priority_value(prio)?,
            _ => return Err(refused("ext priority")),
        };
        (true, false, priority)
    } else {
        return Ok(None);
    };

    let scope = expect_node(
        &parts[0],
        &parser_kind(&["Term", "attrKind"]),
        1,
        "attribute kind",
    )?;
    let kind = match expect_null_args(&scope[0], "ext attribute kind")? {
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
        _ => return Err(refused("global, local or scoped ext attribute")),
    };
    Ok(Some(Request {
        kind,
        priority,
        iff,
        flat_false,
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
    if !rows.is_empty() {
        let is_structure = declaration.kind() == Some(&parser_kind(&["Command", "structure"]));
        if !is_structure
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
            return Err(refused("ext on one admitted theorem or constant"));
        }
        if !is_structure && rows.iter().any(|request| request.flat_false) {
            return Err(refused("ext without flat option on a theorem"));
        }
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
            requests.push(attribute(entry)?.ok_or_else(|| refused("an ext attribute"))?);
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

pub fn compile(
    environment: &Environment,
    scope: &SourceScope,
    declaration: &Name,
    priority: u32,
    kernel: Budget,
) -> Result<ExtLemma, NatDefinitionElabError> {
    Context::scoped(environment, kernel, scope)?.ext_lemma(declaration, priority)
}

/// Apply one already checked extensionality lemma in attribute order. Local
/// rows live only in the supplied lexical clone; global and scoped rows extend
/// the checked journal.
pub fn apply(
    environment: &Environment,
    scope: &mut SourceScope,
    declaration: &Name,
    requests: &[Request],
    kernel: Budget,
    standalone: bool,
) -> Result<(Environment, Vec<ExtLemma>), NatDefinitionElabError> {
    let mut next = environment.clone();
    let mut scopes = scope.ext_scopes.clone();
    let mut locals = Vec::new();
    for request in requests {
        if request.flat_false {
            return Err(refused("ext without flat option on a theorem"));
        }
        let lemma = compile(&next, scope, declaration, request.priority, kernel)?;
        match request.kind {
            Kind::Local => {
                scopes
                    .register_local(&next, lemma.clone())
                    .map_err(registry_error)?;
                locals.push(lemma);
            }
            Kind::Scoped => {
                let scoped_namespace = if standalone {
                    scope.namespace.clone()
                } else {
                    declaration.parent()
                };
                if scoped_namespace.is_anonymous() {
                    return Err(refused("scoped ext inside a namespace"));
                }
                next = crate::ext::register(
                    &next,
                    ExtEntry {
                        lemma,
                        namespace: Some(scoped_namespace),
                    },
                )
                .map_err(registry_error)?;
            }
            Kind::Global => {
                next = crate::ext::register(
                    &next,
                    ExtEntry {
                        lemma,
                        namespace: None,
                    },
                )
                .map_err(registry_error)?;
            }
        }
    }
    scope.ext_scopes = scopes;
    Ok((next, locals))
}

/// Canonical `_iff` theorem name generated by `@[ext]` (vendored
/// `Lean/Elab/Tactic/Ext.lean:140-143`).
pub fn iff_theorem_name(ext_name: &Name) -> Name {
    match ext_name.leaf_view() {
        fln_core::name::LeafView::Str(text) => Name::str(ext_name.parent(), format!("{text}_iff")),
        _ => Name::str(ext_name.clone(), "ext_iff"),
    }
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

fn eq_parts(expr: &Expr) -> Option<(Level, Expr, Expr, Expr)> {
    let (head, args) = app_spine(expr);
    let ExprNode::Const { name, levels } = head.node() else {
        return None;
    };
    if *name == Name::from_components(["Eq"]) && levels.len() == 1 && args.len() == 3 {
        Some((
            levels[0].clone(),
            args[0].clone(),
            args[1].clone(),
            args[2].clone(),
        ))
    } else {
        None
    }
}

fn heq_parts(expr: &Expr) -> Option<(Level, Expr, Expr, Expr, Expr)> {
    let (head, args) = app_spine(expr);
    let ExprNode::Const { name, levels } = head.node() else {
        return None;
    };
    if *name == Name::from_components(["HEq"]) && levels.len() == 1 && args.len() == 4 {
        Some((
            levels[0].clone(),
            args[0].clone(),
            args[1].clone(),
            args[2].clone(),
            args[3].clone(),
        ))
    } else {
        None
    }
}

fn iff_parts(expr: &Expr) -> Option<(Expr, Expr)> {
    let (head, args) = app_spine(expr);
    let ExprNode::Const { name, levels } = head.node() else {
        return None;
    };
    if *name == Name::from_components(["Iff"]) && levels.is_empty() && args.len() == 2 {
        Some((args[0].clone(), args[1].clone()))
    } else {
        None
    }
}

/// Prove `P[y := x]` by introducing any leading universal binders and closing
/// reflexive `Eq`/`HEq`/`Iff` conclusions. Every generated proof is checked by
/// both kernel seats before admission.
fn prove_reflexive_premise(
    ctx: &mut Context,
    prop: &Expr,
    depth: usize,
) -> Result<Option<Expr>, NatDefinitionElabError> {
    if depth > 64 {
        return Ok(None);
    }
    ctx.tick()?;
    let prop = ctx.whnf(prop)?;
    if let ExprNode::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = prop.node()
    {
        let id = FVarId(ctx.fresh_name()?);
        let saved = ctx.txn.lctx.clone();
        ctx.txn.lctx.add_param(
            id.clone(),
            binder_name.clone(),
            binder_type.clone(),
            *binder_info,
        );
        let opened = ctx.substitute(body, &Expr::fvar(id.clone()))?;
        let inner = prove_reflexive_premise(ctx, &opened, depth + 1);
        ctx.txn.lctx = saved;
        let Some(inner) = inner? else {
            return Ok(None);
        };
        let abstracted = inner
            .abstract_fvar(&id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        return Ok(Some(Expr::lam(
            binder_name.clone(),
            binder_type.clone(),
            abstracted,
            *binder_info,
        )));
    }
    if let Some((u, alpha, lhs, _rhs)) = eq_parts(&prop) {
        return Ok(Some(Expr::app(
            Expr::app(
                Expr::const_(Name::from_components(["Eq", "refl"]), vec![u]),
                alpha,
            ),
            lhs,
        )));
    }
    if let Some((u, alpha, lhs, _beta, _rhs)) = heq_parts(&prop) {
        if ctx
            .txn
            .env
            .contains(&Name::from_components(["HEq", "refl"]))
        {
            return Ok(Some(Expr::app(
                Expr::app(
                    Expr::const_(Name::from_components(["HEq", "refl"]), vec![u]),
                    alpha,
                ),
                lhs,
            )));
        }
        return Ok(None);
    }
    if let Some((lhs, _rhs)) = iff_parts(&prop) {
        if ctx.txn.env.contains(&Name::from_components(["Iff", "rfl"])) {
            return Ok(Some(Expr::app(
                Expr::const_(Name::from_components(["Iff", "rfl"]), vec![]),
                lhs,
            )));
        }
        return Ok(None);
    }
    Ok(None)
}

fn expr_contains_fvar(expr: &Expr, target: &FVarId) -> bool {
    let mut stack = vec![expr];
    let mut seen = std::collections::HashSet::new();
    while let Some(node) = stack.pop() {
        if !node.has_fvar() || !seen.insert(node.allocation_identity()) {
            continue;
        }
        match node.node() {
            ExprNode::FVar { id } if id == target => return true,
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
    false
}

/// Synthesize a candidate `<decl>_iff` theorem for an admitted `@[ext]` theorem
/// (vendored `Lean/Elab/Tactic/Ext.lean:69-96, 139-165`). Returns `Ok(None)`
/// when the `_iff` theorem already exists, required core constants (`Iff`,
/// `And`, `Eq.rec`) are absent, or the converse requires tactics beyond
/// reflexivity. Callers MUST still admit the returned declaration through both
/// kernel seats.
pub fn synthesize_ext_iff(
    environment: &Environment,
    scope: &SourceScope,
    declaration: &Name,
    kernel: Budget,
) -> Result<Option<Declaration>, NatDefinitionElabError> {
    let iff_name = iff_theorem_name(declaration);
    if environment.contains(&iff_name) {
        return Ok(None);
    }
    for required in [
        &["Iff"][..],
        &["Iff", "intro"][..],
        &["Eq", "rec"][..],
        &["Eq", "refl"][..],
    ] {
        if !environment.contains(&Name::from_components(required.iter().copied())) {
            return Ok(None);
        }
    }
    let Some(info) = environment.find(declaration) else {
        return Ok(None);
    };
    let (level_params, mut cursor) = match info {
        ConstantInfo::Thm(thm) => (thm.base.level_params.clone(), thm.base.type_.clone()),
        ConstantInfo::Axiom(ax) if !ax.is_unsafe => {
            (ax.base.level_params.clone(), ax.base.type_.clone())
        }
        _ => return Ok(None),
    };
    let mut ctx = Context::scoped(environment, kernel, scope)?;
    let mut binders: Vec<(FVarId, Name, Expr, BinderInfo)> = Vec::new();
    while let ExprNode::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = cursor.node()
    {
        ctx.tick()?;
        let id = FVarId(ctx.fresh_name()?);
        ctx.txn.lctx.add_param(
            id.clone(),
            binder_name.clone(),
            binder_type.clone(),
            *binder_info,
        );
        let opened = ctx.substitute(body, &Expr::fvar(id.clone()))?;
        binders.push((id, binder_name.clone(), binder_type.clone(), *binder_info));
        cursor = opened;
    }
    let conclusion = ctx.whnf(&cursor)?;
    let Some((eq_level, eq_ty, lhs, rhs)) = eq_parts(&conclusion) else {
        return Ok(None);
    };
    let (ExprNode::FVar { id: x_id }, ExprNode::FVar { id: y_id }) = (lhs.node(), rhs.node())
    else {
        return Ok(None);
    };
    let Some(x_idx) = binders.iter().position(|(id, _, _, _)| id == x_id) else {
        return Ok(None);
    };
    let Some(y_idx) = binders.iter().position(|(id, _, _, _)| id == y_id) else {
        return Ok(None);
    };
    if x_idx + 1 != y_idx {
        return Ok(None);
    }
    let prefix = &binders[..=y_idx];
    let premises = &binders[y_idx + 1..];
    if premises.is_empty() {
        return Ok(None);
    }
    if premises.len() > 1
        && (!environment.contains(&Name::from_components(["And"]))
            || !environment.contains(&Name::from_components(["And", "intro"]))
            || !environment.contains(&Name::from_components(["And", "left"]))
            || !environment.contains(&Name::from_components(["And", "right"])))
    {
        return Ok(None);
    }
    for (idx, (id, _, ty, _)) in premises.iter().enumerate() {
        let Some(sort) = ctx.known_type(ty)? else {
            return Ok(None);
        };
        let sort = ctx.whnf(&sort)?;
        if !matches!(sort.node(), ExprNode::Sort { level } if level.normalize_fixpoint().is_zero())
        {
            return Ok(None);
        }
        for (_, _, later_ty, _) in &premises[idx + 1..] {
            if expr_contains_fvar(later_ty, id) {
                return Ok(None);
            }
        }
    }

    // Build right-nested conjunction P₁ ∧ (P₂ ∧ ... ∧ Pₖ).
    let mut conj = premises.last().expect("nonempty").2.clone();
    for (_, _, ty, _) in premises[..premises.len() - 1].iter().rev() {
        conj = Expr::app(
            Expr::app(
                Expr::const_(Name::from_components(["And"]), vec![]),
                ty.clone(),
            ),
            conj,
        );
    }

    // Forward proof: fun h_eq : x = y => Eq.rec (motive := fun y' _ => conj[y := y']) base h_eq
    let mut base_proofs = Vec::with_capacity(premises.len());
    for (_, _, ty, _) in premises {
        let diag_ty = ctx.specialize_locals(ty, &[(y_id.clone(), lhs.clone())])?;
        let Some(proof) = prove_reflexive_premise(&mut ctx, &diag_ty, 0)? else {
            return Ok(None);
        };
        base_proofs.push((diag_ty, proof));
    }
    let (mut base_ty, mut base_val) = base_proofs.pop().expect("nonempty");
    while let Some((p_ty, p_val)) = base_proofs.pop() {
        base_val = [p_ty.clone(), base_ty.clone(), p_val, base_val]
            .into_iter()
            .fold(
                Expr::const_(Name::from_components(["And", "intro"]), vec![]),
                Expr::app,
            );
        base_ty = Expr::app(
            Expr::app(Expr::const_(Name::from_components(["And"]), vec![]), p_ty),
            base_ty,
        );
    }
    let motive_eq_body = conj
        .abstract_fvar(y_id, 0)
        .map_err(|_| failure(SourceInferenceError::Scope))?;
    let motive_eq_ty = [
        eq_ty.clone(),
        lhs.clone(),
        Expr::bvar(0).map_err(|_| failure(SourceInferenceError::Scope))?,
    ]
    .into_iter()
    .fold(
        Expr::const_(Name::from_components(["Eq"]), vec![eq_level.clone()]),
        Expr::app,
    );
    // `motive := fun (y' : eq_ty) (_ : x = y') => conj[y := y']`
    let motive_body = Expr::lam(
        Name::anonymous(),
        motive_eq_ty,
        motive_eq_body
            .lift_loose(0, 1)
            .map_err(|_| failure(SourceInferenceError::Scope))?,
        BinderInfo::Default,
    );
    let motive = Expr::lam(
        binders[y_idx].1.clone(),
        eq_ty.clone(),
        motive_body,
        BinderInfo::Default,
    );
    let h_eq_id = FVarId(ctx.fresh_name()?);
    let fwd_body = [
        eq_ty,
        lhs,
        motive,
        base_val,
        rhs,
        Expr::fvar(h_eq_id.clone()),
    ]
    .into_iter()
    .fold(
        Expr::const_(
            Name::from_components(["Eq", "rec"]),
            vec![Level::zero(), eq_level],
        ),
        Expr::app,
    );
    let fwd = Expr::lam(
        Name::from_components(["h"]),
        conclusion.clone(),
        fwd_body
            .abstract_fvar(&h_eq_id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?,
        BinderInfo::Default,
    );

    // Backward proof: fun h_conj : conj => ext params x y h₁ ... hₖ
    let h_conj_id = FVarId(ctx.fresh_name()?);
    let mut bwd_app = Expr::const_(
        declaration.clone(),
        level_params.iter().cloned().map(Level::param).collect(),
    );
    for (id, _, _, _) in prefix {
        bwd_app = Expr::app(bwd_app, Expr::fvar(id.clone()));
    }
    let mut rest_expr = Expr::fvar(h_conj_id.clone());
    let mut rest_ty = conj.clone();
    for (idx, (_, _, p_ty, _)) in premises.iter().enumerate() {
        if idx + 1 == premises.len() {
            bwd_app = Expr::app(bwd_app, rest_expr);
            break;
        }
        let next_ty = match app_spine(&rest_ty) {
            (_, args) if args.len() == 2 => args[1].clone(),
            _ => return Ok(None),
        };
        let left_val = [p_ty.clone(), next_ty.clone(), rest_expr.clone()]
            .into_iter()
            .fold(
                Expr::const_(Name::from_components(["And", "left"]), vec![]),
                Expr::app,
            );
        let right_val = [p_ty.clone(), next_ty.clone(), rest_expr].into_iter().fold(
            Expr::const_(Name::from_components(["And", "right"]), vec![]),
            Expr::app,
        );
        bwd_app = Expr::app(bwd_app, left_val);
        rest_expr = right_val;
        rest_ty = next_ty;
    }
    let bwd = Expr::lam(
        Name::from_components(["h"]),
        conj.clone(),
        bwd_app
            .abstract_fvar(&h_conj_id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?,
        BinderInfo::Default,
    );

    let mut value = [conclusion.clone(), conj.clone(), fwd, bwd]
        .into_iter()
        .fold(
            Expr::const_(Name::from_components(["Iff", "intro"]), vec![]),
            Expr::app,
        );
    let mut type_ = Expr::app(
        Expr::app(
            Expr::const_(Name::from_components(["Iff"]), vec![]),
            conclusion,
        ),
        conj,
    );
    for (id, name, binder_type, binder_info) in prefix.iter().rev() {
        let info = match binder_info {
            BinderInfo::Default | BinderInfo::StrictImplicit => BinderInfo::Implicit,
            other => *other,
        };
        value = Expr::lam(
            name.clone(),
            binder_type.clone(),
            value
                .abstract_fvar(id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            info,
        );
        type_ = Expr::forall_e(
            name.clone(),
            binder_type.clone(),
            type_
                .abstract_fvar(id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            info,
        );
    }

    Ok(Some(Declaration::Thm(TheoremVal {
        base: ConstantVal {
            name: iff_name.clone(),
            level_params,
            type_,
        },
        value,
        all: vec![iff_name],
    })))
}

/// Synthesize a candidate `protected theorem <struct>.ext` for an admitted
/// `@[ext] structure` or `@[ext] class` (`Lean/Elab/Tactic/Ext.lean:28-132`).
/// Returns `Ok(None)` if `<struct>.ext` already exists or the structure uses
/// dependent/subobject fields beyond this direct kernel-checked builder.
/// Callers MUST admit the returned declaration through both kernel seats.
pub fn synthesize_structure_ext(
    environment: &Environment,
    scope: &SourceScope,
    struct_name: &Name,
    flat: bool,
    kernel: Budget,
) -> Result<Option<Declaration>, NatDefinitionElabError> {
    let ext_name = Name::str(struct_name.clone(), "ext");
    if environment.contains(&ext_name) {
        return Ok(None);
    }
    for required in [&["Eq"][..], &["Eq", "refl"][..], &["Eq", "rec"][..]] {
        if !environment.contains(&Name::from_components(required.iter().copied())) {
            return Ok(None);
        }
    }
    let Some(ConstantInfo::Induct(ind)) = environment.find(struct_name) else {
        return Ok(None);
    };
    if ind.num_indices != 0 || ind.ctors.len() != 1 {
        return Ok(None);
    }
    let ctor_name = ind.ctors[0].clone();
    let Some(ConstantInfo::Ctor(ctor)) = environment.find(&ctor_name) else {
        return Ok(None);
    };
    let cases_on_name = Name::str(struct_name.clone(), "casesOn");
    let Some(cases_on_info) = environment.find(&cases_on_name) else {
        return Ok(None);
    };
    let cases_on_level_params = match cases_on_info {
        ConstantInfo::Defn(v) => v.base.level_params.clone(),
        ConstantInfo::Rec(v) => v.base.level_params.clone(),
        ConstantInfo::Axiom(v) => v.base.level_params.clone(),
        _ => return Ok(None),
    };
    let level_params = ind.base.level_params.clone();
    let levels: Vec<Level> = level_params.iter().cloned().map(Level::param).collect();
    let cases_on_levels = if cases_on_level_params.len() == level_params.len() + 1 {
        let mut lvls = Vec::with_capacity(level_params.len() + 1);
        lvls.push(Level::zero());
        lvls.extend(levels.iter().cloned());
        lvls
    } else if cases_on_level_params.len() == level_params.len() {
        levels.clone()
    } else {
        return Ok(None);
    };

    let structures = crate::records::imported::ImportedStructures::read(environment)
        .map_err(|error| failure(SourceInferenceError::Record(error)))?;
    let structure_info = structures.get(struct_name);
    if flat
        && structure_info
            .as_ref()
            .is_some_and(|info| info.fields.iter().any(|field| field.subobject.is_some()))
    {
        return Ok(None);
    }

    let mut ctx = Context::scoped(environment, kernel, scope)?;
    let mut cursor = ctor.base.type_.clone();
    let mut params: Vec<(FVarId, Name, Expr, BinderInfo)> = Vec::new();
    for _ in 0..ind.num_params {
        ctx.tick()?;
        cursor = ctx.whnf(&cursor)?;
        let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = cursor.node()
        else {
            return Ok(None);
        };
        let id = FVarId(ctx.fresh_name()?);
        ctx.txn.lctx.add_param(
            id.clone(),
            binder_name.clone(),
            binder_type.clone(),
            *binder_info,
        );
        let opened = ctx.substitute(body, &Expr::fvar(id.clone()))?;
        params.push((id, binder_name.clone(), binder_type.clone(), *binder_info));
        cursor = opened;
    }

    let mut fields: Vec<(Name, Expr, Level, bool, Option<Name>)> = Vec::new();
    let mut field_fvars: Vec<FVarId> = Vec::new();
    for field_idx in 0..ctor.num_fields {
        ctx.tick()?;
        cursor = ctx.whnf(&cursor)?;
        let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = cursor.node()
        else {
            return Ok(None);
        };
        if field_fvars
            .iter()
            .any(|earlier| expr_contains_fvar(binder_type, earlier))
        {
            // Dependent field requires `HEq`; skip for now rather than emit an ill-typed term.
            return Ok(None);
        }
        let Some(field_sort) = ctx.known_type(binder_type)? else {
            return Ok(None);
        };
        let field_sort = ctx.whnf(&field_sort)?;
        let ExprNode::Sort { level: field_level } = field_sort.node() else {
            return Ok(None);
        };
        let is_prop = field_level.normalize().is_zero();
        let proj_fn = structure_info
            .as_ref()
            .and_then(|info| info.fields.get(field_idx as usize))
            .map(|field| field.projection.clone())
            .filter(|name| environment.contains(name));
        let id = FVarId(ctx.fresh_name()?);
        ctx.txn.lctx.add_param(
            id.clone(),
            binder_name.clone(),
            binder_type.clone(),
            *binder_info,
        );
        let opened = ctx.substitute(body, &Expr::fvar(id.clone()))?;
        field_fvars.push(id);
        fields.push((
            binder_name.clone(),
            binder_type.clone(),
            field_level.clone(),
            is_prop,
            proj_fn,
        ));
        cursor = opened;
    }

    let struct_type = params.iter().fold(
        Expr::const_(struct_name.clone(), levels.clone()),
        |acc, (id, _, _, _)| Expr::app(acc, Expr::fvar(id.clone())),
    );
    let Some(struct_sort) = ctx.known_type(&struct_type)? else {
        return Ok(None);
    };
    let struct_sort = ctx.whnf(&struct_sort)?;
    let ExprNode::Sort {
        level: struct_level,
    } = struct_sort.node()
    else {
        return Ok(None);
    };

    let make_proj = |target: &Expr, idx: usize| -> Expr {
        if let Some(proj_fn) = &fields[idx].4 {
            let applied = params.iter().fold(
                Expr::const_(proj_fn.clone(), levels.clone()),
                |acc, (id, _, _, _)| Expr::app(acc, Expr::fvar(id.clone())),
            );
            Expr::app(applied, target.clone())
        } else {
            Expr::proj(struct_name.clone(), idx as u64, target.clone())
        }
    };
    let make_eq = |lvl: &Level, ty: &Expr, lhs: Expr, rhs: Expr| -> Expr {
        [ty.clone(), lhs, rhs].into_iter().fold(
            Expr::const_(Name::from_components(["Eq"]), vec![lvl.clone()]),
            Expr::app,
        )
    };
    let make_mk = |field_args: &[Expr]| -> Expr {
        let base = params.iter().fold(
            Expr::const_(ctor_name.clone(), levels.clone()),
            |acc, (id, _, _, _)| Expr::app(acc, Expr::fvar(id.clone())),
        );
        field_args.iter().cloned().fold(base, Expr::app)
    };

    let data_indices: Vec<usize> = fields
        .iter()
        .enumerate()
        .filter_map(|(idx, (_, _, _, is_prop, _))| (!is_prop).then_some(idx))
        .collect();

    let x_id = FVarId(ctx.fresh_name()?);
    let y_id = FVarId(ctx.fresh_name()?);
    let x_expr = Expr::fvar(x_id.clone());
    let y_expr = Expr::fvar(y_id.clone());

    let hyps_for = |lhs_target: &Expr, rhs_target: &Expr| -> Vec<(Name, Expr)> {
        data_indices
            .iter()
            .map(|&idx| {
                let (ref fname, ref fty, ref flvl, _, _) = fields[idx];
                let eq = make_eq(
                    flvl,
                    fty,
                    make_proj(lhs_target, idx),
                    make_proj(rhs_target, idx),
                );
                (fname.clone(), eq)
            })
            .collect()
    };

    // Theorem type: `∀ {params} {x y : S params} (h_i : x.f_i = y.f_i)*, x = y`
    let mut thm_type = make_eq(struct_level, &struct_type, x_expr.clone(), y_expr.clone());
    for (hname, hty) in hyps_for(&x_expr, &y_expr).into_iter().rev() {
        thm_type = Expr::forall_e(
            hname,
            hty,
            thm_type
                .lift_loose(0, 1)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        );
    }
    thm_type = Expr::forall_e(
        Name::from_components(["y"]),
        struct_type.clone(),
        thm_type
            .abstract_fvar(&y_id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?,
        BinderInfo::Implicit,
    );
    thm_type = Expr::forall_e(
        Name::from_components(["x"]),
        struct_type.clone(),
        thm_type
            .abstract_fvar(&x_id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?,
        BinderInfo::Implicit,
    );
    for (id, name, ty, _) in params.iter().rev() {
        thm_type = Expr::forall_e(
            name.clone(),
            ty.clone(),
            thm_type
                .abstract_fvar(id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Implicit,
        );
    }

    // Proof value via `S.casesOn` on `x`, `S.casesOn` on `y`, and `Eq.rec` per data field.
    let mut a_ids = Vec::with_capacity(fields.len());
    let mut b_ids = Vec::with_capacity(fields.len());
    for _ in 0..fields.len() {
        a_ids.push(FVarId(ctx.fresh_name()?));
        b_ids.push(FVarId(ctx.fresh_name()?));
    }
    let a_exprs: Vec<Expr> = a_ids.iter().cloned().map(Expr::fvar).collect();
    let b_exprs: Vec<Expr> = b_ids.iter().cloned().map(Expr::fvar).collect();
    let mk_a = make_mk(&a_exprs);
    let mk_b = make_mk(&b_exprs);

    let mut h_ids = Vec::with_capacity(data_indices.len());
    for _ in &data_indices {
        h_ids.push(FVarId(ctx.fresh_name()?));
    }

    // Base: `Eq.refl mk_a` proves `mk_a = S.mk (a for data fields, b for prop fields)`
    // by kernel proof irrelevance on prop fields.
    let mut proof_body = [struct_type.clone(), mk_a.clone()].into_iter().fold(
        Expr::const_(
            Name::from_components(["Eq", "refl"]),
            vec![struct_level.clone()],
        ),
        Expr::app,
    );
    let mut is_data = vec![false; fields.len()];
    for &idx in &data_indices {
        is_data[idx] = true;
    }
    for (r, &field_idx) in data_indices.iter().enumerate().rev() {
        ctx.tick()?;
        let (_, ref fty, ref flvl, _, _) = fields[field_idx];
        let v_id = FVarId(ctx.fresh_name()?);
        let rhs_args: Vec<Expr> = (0..fields.len())
            .map(|t| {
                if !is_data[t] || t > field_idx {
                    b_exprs[t].clone()
                } else if t == field_idx {
                    Expr::fvar(v_id.clone())
                } else {
                    a_exprs[t].clone()
                }
            })
            .collect();
        let target_v = make_eq(struct_level, &struct_type, mk_a.clone(), make_mk(&rhs_args));
        let motive_eq_ty = make_eq(
            flvl,
            fty,
            a_exprs[field_idx].clone(),
            Expr::bvar(0).map_err(|_| failure(SourceInferenceError::Scope))?,
        );
        let motive_inner = Expr::lam(
            Name::anonymous(),
            motive_eq_ty,
            target_v
                .abstract_fvar(&v_id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?
                .lift_loose(0, 1)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        );
        let eq_motive = Expr::lam(
            fields[field_idx].0.clone(),
            fty.clone(),
            motive_inner,
            BinderInfo::Default,
        );
        proof_body = [
            fty.clone(),
            a_exprs[field_idx].clone(),
            eq_motive,
            proof_body,
            b_exprs[field_idx].clone(),
            Expr::fvar(h_ids[r].clone()),
        ]
        .into_iter()
        .fold(
            Expr::const_(
                Name::from_components(["Eq", "rec"]),
                vec![Level::zero(), flvl.clone()],
            ),
            Expr::app,
        );
    }

    // Abstract hypotheses `h_r` and `b_i` for inner `casesOn` branch.
    let inner_hyps = hyps_for(&mk_a, &mk_b);
    for (r, (hname, hty)) in inner_hyps.into_iter().enumerate().rev() {
        proof_body = Expr::lam(
            hname,
            hty,
            proof_body
                .abstract_fvar(&h_ids[r], 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        );
    }
    for idx in (0..fields.len()).rev() {
        proof_body = Expr::lam(
            fields[idx].0.clone(),
            fields[idx].1.clone(),
            proof_body
                .abstract_fvar(&b_ids[idx], 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        );
    }

    // Inner `motive_y := fun y => ∀ (h_r : mk_a.f_r = y.f_r)*, mk_a = y`.
    let mut motive_y_body = make_eq(struct_level, &struct_type, mk_a.clone(), y_expr.clone());
    for (hname, hty) in hyps_for(&mk_a, &y_expr).into_iter().rev() {
        motive_y_body = Expr::forall_e(
            hname,
            hty,
            motive_y_body
                .lift_loose(0, 1)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        );
    }
    let motive_y = Expr::lam(
        Name::from_components(["y"]),
        struct_type.clone(),
        motive_y_body
            .abstract_fvar(&y_id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?,
        BinderInfo::Default,
    );

    let cases_on_head = || {
        params.iter().fold(
            Expr::const_(cases_on_name.clone(), cases_on_levels.clone()),
            |acc, (id, _, _, _)| Expr::app(acc, Expr::fvar(id.clone())),
        )
    };
    let mut branch_a = [motive_y, y_expr.clone(), proof_body]
        .into_iter()
        .fold(cases_on_head(), Expr::app);
    branch_a = Expr::lam(
        Name::from_components(["y"]),
        struct_type.clone(),
        branch_a
            .abstract_fvar(&y_id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?,
        BinderInfo::Default,
    );
    for idx in (0..fields.len()).rev() {
        branch_a = Expr::lam(
            fields[idx].0.clone(),
            fields[idx].1.clone(),
            branch_a
                .abstract_fvar(&a_ids[idx], 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        );
    }

    // Outer `motive_x := fun x => ∀ (y : S params) (h_r : x.f_r = y.f_r)*, x = y`.
    let mut motive_x_body = make_eq(struct_level, &struct_type, x_expr.clone(), y_expr.clone());
    for (hname, hty) in hyps_for(&x_expr, &y_expr).into_iter().rev() {
        motive_x_body = Expr::forall_e(
            hname,
            hty,
            motive_x_body
                .lift_loose(0, 1)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        );
    }
    motive_x_body = Expr::forall_e(
        Name::from_components(["y"]),
        struct_type.clone(),
        motive_x_body
            .abstract_fvar(&y_id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?,
        BinderInfo::Default,
    );
    let motive_x = Expr::lam(
        Name::from_components(["x"]),
        struct_type.clone(),
        motive_x_body
            .abstract_fvar(&x_id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?,
        BinderInfo::Default,
    );

    let cases_x = [motive_x, x_expr, branch_a]
        .into_iter()
        .fold(cases_on_head(), Expr::app);
    let mut thm_value = Expr::app(cases_x, y_expr);
    thm_value = Expr::lam(
        Name::from_components(["y"]),
        struct_type.clone(),
        thm_value
            .abstract_fvar(&y_id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?,
        BinderInfo::Implicit,
    );
    thm_value = Expr::lam(
        Name::from_components(["x"]),
        struct_type,
        thm_value
            .abstract_fvar(&x_id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?,
        BinderInfo::Implicit,
    );
    for (id, name, ty, _) in params.iter().rev() {
        thm_value = Expr::lam(
            name.clone(),
            ty.clone(),
            thm_value
                .abstract_fvar(id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Implicit,
        );
    }

    Ok(Some(Declaration::Thm(TheoremVal {
        base: ConstantVal {
            name: ext_name.clone(),
            level_params,
            type_: thm_type,
        },
        value: thm_value,
        all: vec![ext_name],
    })))
}
