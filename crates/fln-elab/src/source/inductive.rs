//! Source constructor telescopes are elaborated in isolated local contexts.
//! The provisional family is a local type parameter, never an unchecked global.
use super::*;
use crate::inductive::{
    ConstructorSpec, InductiveError, InductiveSpec, inductive_with_promoted_parameters,
};
use crate::records::{Builder, RecordBudget};
use fln_core::level::LevelView;

mod mutual;
pub(super) use mutual::{elaborate_mutual, elaborate_mutual_with_effects};

/// An untrusted data declaration together with the checked local predecessors
/// its types reference. The caller admits the entire ordered batch atomically.
#[derive(Debug)]
pub struct SourceInductive {
    pub declaration: Declaration,
    pub auxiliary_declarations: Vec<Declaration>,
}

impl SourceInductive {
    pub fn into_declarations(mut self) -> Vec<Declaration> {
        self.auxiliary_declarations.push(self.declaration);
        self.auxiliary_declarations
    }
}

pub fn is_inductive(syntax: &Syntax) -> bool {
    matches!(syntax,Syntax::Node { kind,args,.. } if kind == &parser_kind(&["Command","declaration"])
        && matches!(args.as_slice(),[_,Syntax::Node { kind,.. }]
            if kind == &parser_kind(&["Command","inductive"])
                || kind == &parser_kind(&["Command","classInductive"])))
}

fn is_class_inductive(syntax: &Syntax) -> bool {
    matches!(syntax,Syntax::Node { kind,args,.. } if kind == &parser_kind(&["Command","declaration"])
        && matches!(args.as_slice(),[_,Syntax::Node { kind,.. }]
            if kind == &parser_kind(&["Command","classInductive"])))
}

/// The pinned class-inductive grammar has no computed-fields or `monotonicity_by`
/// slot: its deriving suffix follows the constructors directly. Keep its actual
/// parser shape when sharing the ordinary inductive elaborator and attribute readers.
pub(super) fn command_parts(syntax: &Syntax) -> Result<(bool, &[Syntax]), NatDefinitionElabError> {
    let is_class = syntax.kind() == Some(&parser_kind(&["Command", "classInductive"]));
    let parts = expect_node(
        syntax,
        &parser_kind(&[
            "Command",
            if is_class {
                "classInductive"
            } else {
                "inductive"
            },
        ]),
        if is_class { 6 } else { 8 },
        "inductive command",
    )?;
    if !is_class {
        expect_empty_null(&parts[7], "inductive without monotonicity_by")?;
    }
    Ok((is_class, parts))
}

/// Constructor modifiers have their own visibility rules. Only the existing
/// documentation slots and `protected` are supported here; in particular a
/// constructor's public/private modifier cannot silently affect its whole family.
fn constructor_header(syntax: &Syntax) -> Result<(&[Syntax], bool), NatDefinitionElabError> {
    let parts = expect_node(
        syntax,
        &parser_kind(&["Command", "ctor"]),
        5,
        "inductive constructor",
    )?;
    doc_comment_slot(&parts[0])?;
    expect_atom(&parts[1], "|", "constructor separator")?;
    let modifiers = expect_node(
        &parts[2],
        &parser_kind(&["Command", "declModifiers"]),
        7,
        "constructor modifiers",
    )?;
    doc_comment_slot(&modifiers[0])?;
    if !expect_null_args(&parts[0], "constructor documentation")?.is_empty()
        && !expect_null_args(&modifiers[0], "constructor documentation")?.is_empty()
    {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "one constructor doc comment",
        });
    }
    expect_empty_null(&modifiers[1], "constructor without attributes")?;
    expect_empty_null(
        &modifiers[2],
        "constructor without public or private visibility",
    )?;
    let protected = protected_slot(&modifiers[3])?;
    for modifier in &modifiers[4..] {
        expect_empty_null(modifier, "constructor without unsupported modifiers")?;
    }
    Ok((parts, protected))
}

fn explicitly_private(modifiers: &Syntax) -> Result<bool, NatDefinitionElabError> {
    let modifiers = expect_node(
        modifiers,
        &parser_kind(&["Command", "declModifiers"]),
        7,
        "inductive modifiers",
    )?;
    Ok(scope::visibility::modifier(&modifiers[2])? == Some(false))
}

fn private_constructor_refusal() -> NatDefinitionElabError {
    NatDefinitionElabError::UnexpectedSyntax {
        expected: "protected constructors outside an explicitly private inductive",
    }
}

/// Fully resolved names requested by constructor `protected` modifiers. The
/// caller registers them only after the complete data bundle has passed normal
/// admission. The existing protected journal then controls lookup and export.
pub fn protected_constructor_registrations(
    syntax: &Syntax,
    scope: &SourceScope,
) -> Result<Vec<Name>, NatDefinitionElabError> {
    if !is_inductive(syntax) {
        return Ok(Vec::new());
    }
    let root = expect_node(
        syntax,
        &parser_kind(&["Command", "declaration"]),
        2,
        "inductive declaration",
    )?;
    let (_, parts) = command_parts(&root[1])?;
    let id = expect_node(
        &parts[1],
        &parser_kind(&["Command", "declId"]),
        2,
        "inductive name",
    )?;
    let Syntax::Ident { val: family, .. } = &id[0] else {
        return Err(NatDefinitionElabError::AnonymousDeclarationName);
    };
    let family = scope
        .for_declaration(syntax)?
        .declaration_name(family)
        .map_err(|error| failure(SourceInferenceError::NameScope(error)))?;
    let private = explicitly_private(&root[0])?;
    let mut protected = Vec::new();
    for ctor in expect_null_args(&parts[4], "constructors")? {
        let (parts, requested) = constructor_header(ctor)?;
        if requested {
            if private {
                return Err(private_constructor_refusal());
            }
            let Syntax::Ident { val: name, .. } = &parts[3] else {
                return Err(NatDefinitionElabError::AnonymousDeclarationName);
            };
            protected.push(family.append_core(name));
        }
    }
    Ok(protected)
}

/// Resolve the class tag requested by a source inductive. The caller must
/// register it only after the whole inductive bundle has passed admission.
pub fn class_inductive_registration(
    syntax: &Syntax,
    scope: &SourceScope,
) -> Result<Option<Name>, NatDefinitionElabError> {
    if !is_class_inductive(syntax) {
        return Ok(None);
    }
    let root = expect_node(
        syntax,
        &parser_kind(&["Command", "declaration"]),
        2,
        "class inductive declaration",
    )?;
    let (_, parts) = command_parts(&root[1])?;
    let id = expect_node(
        &parts[1],
        &parser_kind(&["Command", "declId"]),
        2,
        "class inductive name",
    )?;
    let Syntax::Ident { val, .. } = &id[0] else {
        return Err(NatDefinitionElabError::AnonymousDeclarationName);
    };
    scope
        .for_declaration(syntax)?
        .declaration_name(val)
        .map(Some)
        .map_err(|error| failure(SourceInferenceError::NameScope(error)))
}
fn invalid() -> NatDefinitionElabError {
    failure(SourceInferenceError::Inductive(
        InductiveError::InvalidTelescope,
    ))
}

/// Reduction may discard source ascriptions and unused arguments. Check the
/// unreduced type in its complete telescope first; this candidate is never
/// published, and a non-answer retains its kernel outcome.
pub(super) fn checked_type(
    context: &mut Context,
    value: Expr,
    budget: RecordBudget,
) -> Result<Expr, NatDefinitionElabError> {
    let type_ = context.known_type(&value)?.ok_or_else(invalid)?;
    // `α → Prop` under an auto-bound `α : Sort ?u` lives in `Sort (imax ?u 0)`; that hole is
    // the family's to generalize, like the locals' below.
    let term = context.finish_open_universes(Typed { value, type_ })?;
    let mut locals = context.txn.lctx.decls().to_vec();
    for local in &mut locals {
        local.type_ = context.instantiate(&local.type_)?;
        // A universe hole may remain: an auto-bound implicit's `Sort ?u` is settled only once
        // the declaration is complete. A term hole may not.
        context.require_resolved_terms(std::slice::from_ref(&local.type_))?;
    }
    let mut closer = Builder {
        remaining: budget.max_nodes,
    };
    let type_ = closer
        .close(&locals, term.value.clone(), false, false)
        .map_err(|e| failure(SourceInferenceError::Inductive(e.into())))?;
    // Check the closed type with its remaining universe holes generalized, in a copy of the
    // context: a type well-formed at a fresh parameter `u` is well-formed at whatever `?u`
    // becomes, and the copy leaves the real holes open for the rest of the declaration.
    let mut probe;
    let (checker, type_, generalized) = if type_.has_level_mvar() {
        probe = context.clone();
        let generalized = probe.generalize_level_mvars(&Typed {
            value: type_.clone(),
            type_: type_.clone(),
        })?;
        let type_ = probe.instantiate(&type_)?;
        (&mut probe, type_, generalized)
    } else {
        (&mut *context, type_, Vec::new())
    };
    let name = loop {
        let name = checker.fresh_name()?;
        if !checker.txn.env.contains(&name) {
            break name;
        }
    };
    let candidate = Declaration::Axiom(fln_env::constants::AxiomVal {
        base: ConstantVal {
            name,
            level_params: checker
                .level_params
                .iter()
                .chain(&generalized)
                .cloned()
                .collect(),
            type_,
        },
        is_unsafe: false,
    });
    match check(&checker.txn.env, &candidate, checker.kernel) {
        Outcome::Complete(Verdict::Accepted { .. }) => Ok(term.value),
        outcome => Err(failure(SourceInferenceError::TypeObligation(Box::new(
            outcome,
        )))),
    }
}

fn rename(
    context: &mut Context,
    mut term: Expr,
    replacements: &[(FVarId, Expr)],
) -> Result<Expr, NatDefinitionElabError> {
    for (id, value) in replacements {
        context.tick()?;
        term = term
            .abstract_fvar(id, 0)
            .map_err(|_| invalid())?
            .subst_loose(0, std::slice::from_ref(value))
            .map_err(|_| invalid())?;
    }
    Ok(term)
}

/// The argument lists of the outermost applications of any of `families` in
/// `term`, as `forEachWhere (stopWhenVisited := true)` visits them: an
/// occurrence's own arguments are not searched further.
fn family_occurrences(
    context: &mut Context,
    term: &Expr,
    families: &[FVarId],
) -> Result<Vec<Vec<Expr>>, NatDefinitionElabError> {
    let mut found = Vec::new();
    let mut work = vec![term.clone()];
    let mut seen = std::collections::HashSet::new();
    while let Some(term) = work.pop() {
        if !seen.insert(term.allocation_identity()) {
            continue;
        }
        context.tick()?;
        let mut head = &term;
        let mut arguments = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            arguments.push(a.clone());
            head = f;
        }
        if matches!(head.node(), ExprNode::FVar { id } if families.contains(id)) {
            arguments.reverse();
            found.push(arguments);
            continue;
        }
        match term.node() {
            ExprNode::App { f, a } => {
                work.push(a.clone());
                work.push(f.clone());
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                work.push(body.clone());
                work.push(binder_type.clone());
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                work.push(body.clone());
                work.push(value.clone());
                work.push(type_.clone());
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => work.push(expr.clone()),
            _ => {}
        }
    }
    Ok(found)
}

/// One family of a block, as index promotion reads it: its indices, its
/// provisional local and its elaborated constructors.
struct PromotionFamily<'a> {
    indices: &'a [LocalDecl],
    id: &'a FVarId,
    constructors: &'a [ConstructorSpec],
}

/// The pin's `isPropCandidate` (Lean/Elab/MutualInductive.lean): each
/// family is a syntactic subsingleton, with at least one proof field across
/// the block and no field referring to a provisional family. Empty stubs and
/// nullary enumerations deliberately remain Type-valued.
fn prop_candidate(
    context: &mut Context,
    families: &[(&[ConstructorSpec], &[Vec<Level>])],
    ids: &[FVarId],
) -> Result<bool, NatDefinitionElabError> {
    if families.iter().map(|(ctors, _)| ctors.len()).max() != Some(1) {
        return Ok(false);
    }
    let mut has_field = false;
    for (constructors, universes) in families {
        if constructors.len() != universes.len() {
            return Err(invalid());
        }
        for (constructor, universes) in constructors.iter().zip(*universes) {
            if constructor.fields.len() != universes.len() {
                return Err(invalid());
            }
            for (field, universe) in constructor.fields.iter().zip(universes) {
                context.tick()?;
                if !universe.normalize().is_zero()
                    || !family_occurrences(context, &field.type_, ids)?.is_empty()
                {
                    return Ok(false);
                }
                has_field = true;
            }
        }
    }
    Ok(has_field)
}

/// Which of a family's indices are fixed (`computeFixedIndexBitMask`).
///
/// Index `j` is fixed when every constructor binds it as its own field `j` and
/// returns that field verbatim as result index `j`, and every occurrence of
/// any family of the block in a field type passes the constructor's own result
/// argument at that position.
fn fixed_indices(
    context: &mut Context,
    parameters: &[LocalDecl],
    family: &PromotionFamily<'_>,
    block: &[FVarId],
) -> Result<Vec<bool>, NatDefinitionElabError> {
    let first = parameters.len();
    let arity = first + family.indices.len();
    let mut fixed = vec![true; family.indices.len()];
    for ctor in family.constructors {
        context.tick()?;
        let mut type_args: Vec<Expr> = parameters
            .iter()
            .map(|p| Expr::fvar(p.id.clone()))
            .collect();
        for index in &ctor.result_indices {
            type_args.push(context.instantiate(index)?);
        }
        for (j, flag) in fixed.iter_mut().enumerate() {
            if ctor
                .fields
                .get(j)
                .is_none_or(|field| type_args[first + j] != Expr::fvar(field.id.clone()))
            {
                *flag = false;
            }
        }
        for field in &ctor.fields {
            let type_ = context.instantiate(&field.type_)?;
            for arguments in family_occurrences(context, &type_, block)? {
                for i in first..arity {
                    if arguments.get(i) != type_args.get(i) {
                        fixed[i - first] = false;
                    }
                }
            }
        }
    }
    Ok(fixed)
}

/// How many leading indices the Reference promotes to parameters
/// (`fixedIndicesToParams`, vendored Lean/Elab/MutualInductive.lean:509-608).
///
/// A prefix of indices fixed in every family of the block is promoted while
/// every other family's index and every constructor's field at that position
/// have a domain definitionally equal to the first family's index. The
/// promoted parameters are the first family's indices. Promotion is on by
/// default in the pin (`inductive.autoPromoteIndices`) and changes the
/// declaration: its parameter count, recursor and field counts.
fn promotable_indices(
    context: &mut Context,
    base: &LocalContext,
    parameters: &[LocalDecl],
    families: &[PromotionFamily<'_>],
) -> Result<usize, NatDefinitionElabError> {
    let block: Vec<FVarId> = families.iter().map(|f| f.id.clone()).collect();
    let mut masks = Vec::with_capacity(families.len());
    for family in families {
        masks.push(fixed_indices(context, parameters, family, &block)?);
    }
    let Some(lead) = families.first() else {
        return Ok(0);
    };
    let saved = context.txn.lctx.clone();
    context.txn.lctx = base.clone();
    // Per family, its own promoted indices renamed onto the lead's; per
    // family and constructor, its promoted fields renamed the same way.
    let mut indices: Vec<Vec<(FVarId, Expr)>> = vec![Vec::new(); families.len()];
    let mut fields: Vec<Vec<Vec<(FVarId, Expr)>>> = families
        .iter()
        .map(|f| vec![Vec::new(); f.constructors.len()])
        .collect();
    let mut promoted = 0;
    let result = loop {
        if !masks
            .iter()
            .all(|mask| mask.get(promoted).copied().unwrap_or(false))
        {
            break Ok(promoted);
        }
        let index = &lead.indices[promoted];
        let domain = context.instantiate(&index.type_)?;
        let mut agree = true;
        'families: for (position, (family, (renamed, fields))) in
            families.iter().zip(indices.iter().zip(&fields)).enumerate()
        {
            if position > 0 {
                let other = context.instantiate(&family.indices[promoted].type_)?;
                let other = rename(context, other, renamed)?;
                if other != domain && !context.defeq_guarded(&other, &domain)? {
                    agree = false;
                    break;
                }
            }
            for (ctor, replacements) in family.constructors.iter().zip(fields) {
                let field = context.instantiate(&ctor.fields[promoted].type_)?;
                let field = rename(context, field, replacements)?;
                if field != domain && !context.defeq_guarded(&field, &domain)? {
                    agree = false;
                    break 'families;
                }
            }
        }
        if !agree {
            break Ok(promoted);
        }
        context.txn.lctx.add_param(
            index.id.clone(),
            index.user_name.clone(),
            domain,
            index.binder_info,
        );
        for ((family, renamed), fields) in families.iter().zip(&mut indices).zip(&mut fields) {
            renamed.push((
                family.indices[promoted].id.clone(),
                Expr::fvar(index.id.clone()),
            ));
            for (ctor, replacements) in family.constructors.iter().zip(fields) {
                replacements.push((
                    ctor.fields[promoted].id.clone(),
                    Expr::fvar(index.id.clone()),
                ));
            }
        }
        promoted += 1;
    };
    context.txn.lctx = saved;
    result
}

/// Regroup a family's constructors after promotion: each constructor's first
/// `promoted.len()` fields become its own binders for the promoted parameters
/// (the returned telescopes, as `inductive_with_promoted_parameters` reads
/// them), and its remaining fields and result indices are renamed onto them.
fn promote_constructors(
    context: &mut Context,
    promoted: &[LocalDecl],
    constructors: &mut [ConstructorSpec],
    mut field_universes: Option<&mut [Vec<Level>]>,
) -> Result<Vec<Vec<LocalDecl>>, NatDefinitionElabError> {
    let count = promoted.len();
    let mut own_binders = vec![Vec::new(); constructors.len()];
    for (position, (ctor, own)) in constructors.iter_mut().zip(&mut own_binders).enumerate() {
        let mut replacements = Vec::new();
        let fields = ctor.fields.split_off(count);
        for (field, index) in ctor.fields.iter().zip(promoted) {
            let mut binder = field.clone();
            binder.id = index.id.clone();
            let type_ = context.instantiate(&field.type_)?;
            binder.type_ = rename(context, type_, &replacements)?;
            own.push(binder);
            replacements.push((field.id.clone(), Expr::fvar(index.id.clone())));
        }
        ctor.fields = fields;
        for field in &mut ctor.fields {
            let type_ = context.instantiate(&field.type_)?;
            field.type_ = rename(context, type_, &replacements)?;
        }
        let result_indices = ctor.result_indices.split_off(count);
        ctor.result_indices = Vec::with_capacity(result_indices.len());
        for index in result_indices {
            let index = context.instantiate(&index)?;
            ctor.result_indices
                .push(rename(context, index, &replacements)?);
        }
        if let Some(universes) = field_universes.as_deref_mut() {
            universes[position].drain(..count);
        }
    }
    Ok(own_binders)
}

/// Source ascriptions are retained as identity lets until checked_type checks
/// them. Remove only that encoding when inspecting the constructor's head.
fn without_ascription(mut value: Expr) -> Expr {
    loop {
        match value.node() {
            ExprNode::MData { expr, .. } => value = expr.clone(),
            ExprNode::LetE {
                decl_name,
                value: inner,
                body,
                ..
            } if decl_name.is_anonymous() && matches!(body.node(), ExprNode::BVar { idx: 0 }) => {
                value = inner.clone();
            }
            _ => return value,
        }
    }
}

pub fn elaborate_inductive(
    syntax: &Syntax,
    env: &Environment,
    kernel: Budget,
    budget: RecordBudget,
) -> Result<Declaration, NatDefinitionElabError> {
    elaborate_inductive_scoped(syntax, env, kernel, budget, &SourceScope::default())
}

struct Header<'a> {
    context: Context,
    name: Name,
    /// The name as written, without the namespace: the pin's `shortDeclName`.
    short_name: Name,
    is_protected: bool,
    parameters: Vec<LocalDecl>,
    indices: Vec<LocalDecl>,
    explicit: Option<Level>,
    ctors: &'a [Syntax],
}

/// The pin's source-level heuristic is independent of kernel validity. The
/// bootstrap option permits an inductive's universe to range over both Prop
/// and Type; it does not grant large elimination or apply to structures.
fn check_resulting_universe(scope: &SourceScope, level: &Level) -> bool {
    !level.has_mvar()
        && (!scope.options.get_bool(
            &Name::from_components(["bootstrap", "inductiveCheckResultingUniverse"]),
            true,
        ) || {
            let level = level.normalize_fixpoint();
            level.is_zero() || level.is_never_zero()
        })
}

#[derive(Default)]
struct HeaderSetup {
    allow_auxiliary_declarations: bool,
    aux_names: Option<tactics::AuxNames>,
    references: Option<inspect::ReferenceCollector>,
}

fn header<'a>(
    syntax: &'a Syntax,
    env: &Environment,
    kernel: Budget,
    budget: RecordBudget,
    scope: &SourceScope,
    setup: HeaderSetup,
) -> Result<Header<'a>, NatDefinitionElabError> {
    let root = expect_node(
        syntax,
        &parser_kind(&["Command", "declaration"]),
        2,
        "inductive declaration",
    )?;
    let is_protected = scope::visibility::data_modifiers(&root[0])?;
    let scope = scope.for_declaration(syntax)?;
    let (is_class, parts) = command_parts(&root[1])?;
    if is_class {
        let keywords = expect_node(
            &parts[0],
            &Name::from_components(["group"]),
            2,
            "class inductive keywords",
        )?;
        expect_atom(&keywords[0], "class", "class keyword")?;
        expect_atom(&keywords[1], "inductive", "inductive keyword")?;
    } else {
        expect_atom(&parts[0], "inductive", "inductive keyword")?;
    }
    let id = expect_node(
        &parts[1],
        &parser_kind(&["Command", "declId"]),
        2,
        "inductive name",
    )?;
    // Explicit parameters are installed before opening the family telescope.
    let Syntax::Ident { val: name, .. } = &id[0] else {
        return Err(invalid());
    };
    if name.is_anonymous() {
        return Err(invalid());
    }
    let sig = expect_node(
        &parts[2],
        &parser_kind(&["Command", "optDeclSig"]),
        2,
        "inductive signature",
    )?;
    match expect_null_args(&parts[3], "inductive body keyword")? {
        [] => {}
        [Syntax::Atom { val, .. }] if val == "where" || val == ":=" => {}
        _ => return Err(invalid()),
    }
    if !is_class {
        expect_empty_null(&parts[5], "unsupported computed inductive fields")?;
    }
    let deriving_index = if is_class { 5 } else { 6 };
    let deriving = expect_node(
        &parts[deriving_index],
        &parser_kind(&["Command", "optDeriving"]),
        1,
        "inductive deriving",
    )?;
    // The pin ignores class-inductive deriving suffixes (its shared view
    // reader looks at slot 6, while the class parser places it at slot 5).
    // In particular, this must not synthesize an instance absent at the pin.
    if !is_class {
        expect_empty_null(&deriving[0], "unsupported deriving")?;
    }
    let ctors = expect_null_args(&parts[4], "constructors")?;
    if ctors.len() > budget.max_binders {
        return Err(failure(SourceInferenceError::ResourceLimit));
    }
    // The pin distinguishes an explicit `private` modifier from a module's
    // inherited private default (`Lean/Elab/Inductive.lean`). Only the former
    // forbids a protected constructor. No constructor visibility is broadened.
    if explicitly_private(&root[0])? {
        for ctor in ctors {
            if constructor_header(ctor)?.1 {
                return Err(private_constructor_refusal());
            }
        }
    }
    let mut context = Context::scoped(env, kernel, &scope)?;
    if is_protected {
        context.check_protected_declaration_name(name)?;
    }
    let short_name = name.clone();
    let name = context.enter_declaration(name)?;
    context.allow_auxiliary_declarations = setup.allow_auxiliary_declarations;
    context.references = setup.references;
    context.diagnostic_declaration = Some(name.clone());
    context.aux_names = Some(
        setup
            .aux_names
            .unwrap_or_else(|| tactics::AuxNames::new(name.clone(), false)),
    );
    if env.contains(&name) {
        return Err(invalid());
    }
    context.declare_levels(&id[1])?;
    context.infer_level_params = true;
    // Auto-bound implicits become leading parameters, as at the pin (`@G : {n : Nat} → F n → Type`
    // for `inductive G : F n → Type`, 2026-10-11).
    let (autos, (mut parameters, annotation)) =
        context.with_auto_bound_implicits(&super::own_short_name(&short_name), |context| {
            let parameters = context.bind_parameters(&sig[0])?;
            let annotation = optional_type_syntax(&sig[1])?
                .map(|annotation| context.type_term(annotation))
                .transpose()?;
            Ok((parameters, annotation))
        })?;
    let auto_count = autos.len();
    if auto_count > 0 {
        context.resolve_instances(true)?;
        context.flush(true)?;
    }
    context.refuse_auto_bound_dependencies(&autos, &parameters)?;
    parameters.splice(0..0, autos);
    if auto_count > 0 {
        // The pin closes `addAutoBoundImplicits` before checking the family
        // type. A carrier left unknown by `a = b` becomes a parameter before
        // `a` and `b`, rather than an unresolved hole in their domains.
        let result = annotation
            .as_ref()
            .cloned()
            .unwrap_or_else(|| Expr::sort(Level::one()));
        context.generalize_auto_bound_holes(&mut parameters, auto_count, &result)?;
        for parameter in &mut parameters {
            parameter.type_ = context.instantiate(&parameter.type_)?;
        }
    }
    // ubs:ignore[rust.security.constant-time-compare] — these are public Lean binder names, not account credentials.
    if parameters.iter().any(|p| p.user_name == name) {
        return Err(invalid());
    }
    let parameter_context = context.txn.lctx.clone();
    let mut indices = Vec::new();
    let explicit = if let Some(value) = annotation {
        let value = checked_type(&mut context, value, budget)?;
        let mut value = context.whnf(&value)?;
        while let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = value.node()
        {
            context.tick()?;
            if parameters.len().saturating_add(indices.len()) >= budget.max_binders {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            let id = FVarId(context.fresh_name()?);
            context.txn.lctx.add_param(
                id.clone(),
                binder_name.clone(),
                binder_type.clone(),
                *binder_info,
            );
            indices.push(
                context
                    .txn
                    .lctx
                    .find(&id)
                    .expect("new family index")
                    .clone(),
            );
            let body = context.substitute(body, &Expr::fvar(id))?;
            value = context.whnf(&body)?;
        }
        let ExprNode::Sort { level } = value.node() else {
            return Err(invalid());
        };
        Some(level.clone())
    } else {
        None
    };
    context.txn.lctx = parameter_context;
    if let Some(level) = &explicit
        && !level.has_mvar()
        && !check_resulting_universe(&scope, level)
    {
        return Err(failure(SourceInferenceError::Inductive(
            InductiveError::UnsupportedSort,
        )));
    }
    Ok(Header {
        context,
        name,
        short_name,
        is_protected,
        parameters,
        indices,
        explicit,
        ctors,
    })
}

pub(super) fn elaborate_inductive_scoped(
    syntax: &Syntax,
    env: &Environment,
    kernel: Budget,
    budget: RecordBudget,
    scope: &SourceScope,
) -> Result<Declaration, NatDefinitionElabError> {
    elaborate_inductive_core(syntax, env, kernel, budget, scope, false)
        .map(|result| result.declaration)
}

pub(super) fn elaborate_inductive_with_effects_scoped(
    syntax: &Syntax,
    env: &Environment,
    kernel: Budget,
    budget: RecordBudget,
    scope: &SourceScope,
) -> Result<SourceInductive, NatDefinitionElabError> {
    elaborate_inductive_core(syntax, env, kernel, budget, scope, true)
}

/// Reuse the actual header, binder scopes and provisional family. All source
/// terms have been elaborated when the constructors return. Closing terms and
/// inferring the final universe cannot contribute further identifier sites.
pub(super) fn collect_references(
    syntax: &Syntax,
    env: &Environment,
    kernel: Budget,
    scope: &SourceScope,
    collector: inspect::ReferenceCollector,
) -> Result<inspect::ReferenceCollector, NatDefinitionElabError> {
    let budget = RecordBudget::default();
    let mut header = header(
        syntax,
        env,
        kernel,
        budget,
        scope,
        HeaderSetup {
            allow_auxiliary_declarations: true,
            references: Some(collector),
            ..Default::default()
        },
    )?;
    open_constructors(&mut header, budget)?;
    let references = header.context.references.take();
    Ok(references.expect("collecting inductive references"))
}

fn open_constructors(
    header: &mut Header<'_>,
    budget: RecordBudget,
) -> Result<(Level, FVarId, LocalContext, Bodies), NatDefinitionElabError> {
    // A constructor can fix the universe through a field or a result
    // ascription. Giving the family Type here would erase that constraint
    // when the term elaborator discharges the ascription.
    let provisional = match &header.explicit {
        Some(level) => level.clone(),
        None => header.context.level()?,
    };
    let family_type = mutual::family_type(header, &provisional, budget)?;
    let context = &mut header.context;
    if header.is_protected {
        context.protected_declarations.push(header.name.clone());
    }
    let self_id = FVarId(context.fresh_name()?);
    context.txn.lctx.add_param(
        self_id.clone(),
        header.name.clone(),
        family_type,
        BinderInfo::Default,
    );
    if let Some(collector) = &mut context.references {
        collector.family = Some((self_id.clone(), header.name.clone()));
    }
    let base = context.txn.lctx.clone();
    let constructors = bodies(
        context,
        &header.parameters,
        &header.indices,
        &self_id,
        header.ctors,
        budget,
    )?;
    Ok((provisional, self_id, base, constructors))
}

fn elaborate_inductive_core(
    syntax: &Syntax,
    env: &Environment,
    kernel: Budget,
    budget: RecordBudget,
    scope: &SourceScope,
    allow_auxiliary_declarations: bool,
) -> Result<SourceInductive, NatDefinitionElabError> {
    let mut header = header(
        syntax,
        env,
        kernel,
        budget,
        scope,
        HeaderSetup {
            allow_auxiliary_declarations,
            ..Default::default()
        },
    )?;
    let (provisional, self_id, base, constructors) = open_constructors(&mut header, budget)?;
    let Header {
        mut context,
        name,
        mut parameters,
        mut indices,
        ..
    } = header;
    let Bodies {
        mut constructors,
        mut field_universes,
        annotations,
    } = constructors;
    // An auto-bound implicit or a written `Type _` (including in a referenced `variable`
    // binder such as `variable {R : Type _}`) leaves a universe hole in the family's
    // header. Once the constructors have constrained it, it becomes a level parameter
    // `u_1`, `u_2`, … in order of first occurrence (the pin's `levelMVarToParamAtInductives`):
    // `inductive T (α : Type _)` is `T.{u_1} (α : Type u_1) : Type u_1`. A hole only a
    // constructor mentions is not generalized at the pin: `propagate_universes` fits it to the
    // family's universe, and it is refused when that leaves a choice.
    let mut section_roots: Vec<Expr> = parameters
        .iter()
        .chain(&indices)
        .map(|local| local.type_.clone())
        .collect();
    for ctor in &constructors {
        section_roots.extend(ctor.fields.iter().map(|field| field.type_.clone()));
        section_roots.extend(ctor.result_indices.iter().cloned());
    }
    let pre_section = context.section_parameters(&section_roots, false)?;
    let universe_roots: Vec<Expr> = pre_section
        .iter()
        .chain(&parameters)
        .chain(&indices)
        .map(|local| local.type_.clone())
        .collect();
    let written = instantiate_level(&context, &provisional)?;
    instantiate_levels(&context, &mut field_universes)?;
    let proofs = is_hole(&written)
        && prop_candidate(
            &mut context,
            &[(&constructors, &field_universes)],
            std::slice::from_ref(&self_id),
        )?;
    let result_level = settle_universes(
        &mut context,
        &written,
        &universe_roots,
        proofs,
        &mut field_universes,
    )?;
    if !check_resulting_universe(scope, &result_level) {
        return Err(failure(SourceInferenceError::Inductive(
            InductiveError::UnsupportedSort,
        )));
    }
    for ctor in &mut constructors {
        for field in &mut ctor.fields {
            field.type_ = context.instantiate(&field.type_)?;
            context.require_resolved(std::slice::from_ref(&field.type_))?;
        }
        for index in &mut ctor.result_indices {
            *index = context.instantiate(index)?;
            context.require_resolved(std::slice::from_ref(index))?;
        }
    }
    for parameter in &mut parameters {
        parameter.type_ = context.instantiate(&parameter.type_)?;
        context.require_resolved(std::slice::from_ref(&parameter.type_))?;
    }
    for index in &mut indices {
        index.type_ = context.instantiate(&index.type_)?;
        context.require_resolved(std::slice::from_ref(&index.type_))?;
    }
    context.resolve_instances(true)?;
    context.flush(true)?;
    // The family type is unchanged by promotion: its binders only regroup.
    let count = promotable_indices(
        &mut context,
        &base,
        &parameters,
        &[PromotionFamily {
            indices: &indices,
            id: &self_id,
            constructors: &constructors,
        }],
    )?;
    let mut promoted = vec![Vec::new(); constructors.len()];
    if count > 0 {
        let promoted_indices: Vec<LocalDecl> = indices.drain(..count).collect();
        promoted = promote_constructors(
            &mut context,
            &promoted_indices,
            &mut constructors,
            Some(&mut field_universes),
        )?;
        parameters.extend(promoted_indices);
    }
    let mut closer = Builder {
        remaining: budget.max_nodes,
    };
    let indexed_result = closer
        .close(&indices, Expr::sort(result_level.clone()), false, false)
        .map_err(|e| failure(SourceInferenceError::Inductive(e.into())))?;
    let family_type = closer
        .close(&parameters, indexed_result, false, false)
        .map_err(|e| failure(SourceInferenceError::Inductive(e.into())))?;
    for (annotation, locals) in annotations {
        let mut final_context = LocalContext::new();
        for local in locals.decls() {
            let type_ = if local.id == self_id {
                family_type.clone()
            } else {
                local.type_.clone()
            };
            if let Some(value) = &local.value {
                final_context.add_let(
                    local.id.clone(),
                    local.user_name.clone(),
                    type_,
                    value.clone(),
                );
            } else {
                final_context.add_param(
                    local.id.clone(),
                    local.user_name.clone(),
                    type_,
                    local.binder_info,
                );
            }
        }
        context.txn.lctx = final_context;
        checked_type(&mut context, annotation, budget)?;
    }
    let mut roots = vec![family_type];
    for (ctor, own) in constructors.iter().zip(&promoted) {
        roots.extend(own.iter().map(|b| b.type_.clone()));
        roots.extend(ctor.fields.iter().map(|f| f.type_.clone()));
        roots.extend(ctor.result_indices.iter().cloned());
    }
    // Local recursive references keep the written-parameter interface until
    // every constructor is elaborated. Only then can field-only dependencies
    // determine the shared section prefix for the family and its constructors.
    let section = section_prefix(&mut context, &mut roots)?;
    let level_params = context.declaration_levels(&roots)?;
    let mut family_constant = Expr::const_(
        name.clone(),
        level_params.iter().cloned().map(Level::param).collect(),
    );
    for parameter in &section {
        context.tick()?;
        family_constant = Expr::app(family_constant, Expr::fvar(parameter.id.clone()));
    }
    parameters.splice(0..0, section);
    for (ctor, own) in constructors.iter_mut().zip(&mut promoted) {
        for binder in own {
            binder.type_ = binder
                .type_
                .abstract_fvar(&self_id, 0)
                .map_err(|_| invalid())?
                .subst_loose(0, std::slice::from_ref(&family_constant))
                .map_err(|_| invalid())?;
        }
        for field in &mut ctor.fields {
            field.type_ = field
                .type_
                .abstract_fvar(&self_id, 0)
                .map_err(|_| invalid())?
                .subst_loose(0, std::slice::from_ref(&family_constant))
                .map_err(|_| invalid())?;
        }
        for index in &mut ctor.result_indices {
            *index = index
                .abstract_fvar(&self_id, 0)
                .map_err(|_| invalid())?
                .subst_loose(0, std::slice::from_ref(&family_constant))
                .map_err(|_| invalid())?;
        }
    }
    let specification = InductiveSpec {
        name,
        level_params,
        parameters,
        indices,
        constructors,
        result_level,
    };
    context.publish_deprecated_uses()?;
    context.flush_simp_arg_lints();
    // A field nesting the family under another inductive (`List T`) is built through the
    // kernel's nested translation, which the ordinary single-family builder refuses.
    let declaration = if let Some(declaration) = crate::inductive::nested_inductive_declaration(
        &context.txn.env,
        std::slice::from_ref(&specification),
        budget,
        std::slice::from_ref(&promoted),
    )
    .map_err(|e| failure(SourceInferenceError::Inductive(e)))?
    {
        declaration
    } else {
        inductive_with_promoted_parameters(&specification, budget, &field_universes, &promoted)
            .map_err(|e| failure(SourceInferenceError::Inductive(e)))?
    };
    Ok(SourceInductive {
        declaration,
        auxiliary_declarations: std::mem::take(&mut context.auxiliary_declarations),
    })
}

/// Select actual type/constructor dependencies, not theorem-only include/omit
/// choices. Domains contribute universe dependencies even when a selected local
/// appears only as a free-variable leaf in the constructor types.
fn section_prefix(
    context: &mut Context,
    roots: &mut Vec<Expr>,
) -> Result<Vec<LocalDecl>, NatDefinitionElabError> {
    let mut section = context.section_parameters(roots, false)?;
    for parameter in &mut section {
        context.tick()?;
        parameter.type_ = context.instantiate(&parameter.type_)?;
        context.require_resolved(std::slice::from_ref(&parameter.type_))?;
        roots.push(parameter.type_.clone());
    }
    Ok(section)
}

struct Bodies {
    constructors: Vec<ConstructorSpec>,
    field_universes: Vec<Vec<Level>>,
    annotations: Vec<(Expr, LocalContext)>,
}

pub(super) fn instantiate_level(
    context: &Context,
    level: &Level,
) -> Result<Level, NatDefinitionElabError> {
    context
        .txn
        .universes
        .instantiate(level)
        .map_err(|error| failure(SourceInferenceError::Universe(error)))
}

fn instantiate_levels(
    context: &Context,
    fields: &mut [Vec<Level>],
) -> Result<(), NatDefinitionElabError> {
    for level in fields.iter_mut().flatten() {
        *level = instantiate_level(context, level)?;
    }
    Ok(())
}

pub(super) fn is_hole(level: &Level) -> bool {
    matches!(level.normalize().view(), LevelView::MVar(_))
}

/// `level` as `r + k` for large values of what varies in it: its holes, and its parameters too
/// unless `constant_parameters`. `r` is then a hole, a parameter or zero
/// (`simplifyResultingUniverse`, `src/Lean/Elab/MutualInductive.lean:739-775`). `None` when
/// several such terms remain, or when only comparing the two sides of an `imax` could tell.
fn generic_part(level: &Level, constant_parameters: bool) -> Option<(Level, i64)> {
    let mut terms: Vec<(Level, i64)> = Vec::new();
    let mut pending = vec![(level.clone(), 0)];
    while let Some((level, above)) = pending.pop() {
        let offset = above + i64::from(level.get_offset());
        let base = level.get_level_offset();
        match base.view() {
            LevelView::Max(a, b) => pending.extend([(a.clone(), offset), (b.clone(), offset)]),
            LevelView::IMax(_, b) if b.is_always_zero() => pending.push((Level::zero(), offset)),
            LevelView::IMax(a, b) if a.is_always_zero() || b.is_never_zero() => {
                pending.extend([(a.clone(), offset), (b.clone(), offset)]);
            }
            LevelView::IMax(..) => return None,
            _ => match terms.iter_mut().find(|(known, _)| known == base) {
                Some((_, known)) => *known = offset.max(*known),
                None => terms.push((base.clone(), offset)),
            },
        }
    }
    // What does not vary is below anything that grows without bound.
    let varies = |base: &Level| base.has_mvar() || (!constant_parameters && !base.is_zero());
    if terms.iter().any(|(base, _)| varies(base)) {
        terms.retain(|(base, _)| varies(base));
    }
    match terms.as_slice() {
        [term] => Some(term.clone()),
        _ => None,
    }
}

/// The hole `?r` and the offset `k` of a result universe that still has one, `?r + k` once its
/// hole-free parts are set aside (`processResultingUniverseForInference`).
fn result_hole(written: &Level) -> Result<Option<(Level, i64)>, NatDefinitionElabError> {
    if !written.has_mvar() {
        return Ok(None);
    }
    match generic_part(&written.normalize(), true) {
        Some((hole, offset)) if hole.has_mvar() => Ok(Some((hole, offset))),
        _ => Err(failure(SourceInferenceError::UnresolvedUniverses)),
    }
}

/// The constraints `u ≤ ?r + k` a family's fields put on its result universe, each `u` a
/// parameter or zero with its least `k` (`AccLevelState`, `accLevel`,
/// `src/Lean/Elab/MutualInductive.lean:806-865`).
#[derive(Default)]
struct ResultBounds(Vec<(Level, i64)>);

impl ResultBounds {
    fn push(&mut self, level: Level, offset: i64) {
        match self.0.iter_mut().find(|(known, _)| *known == level) {
            Some((_, least)) => *least = offset.min(*least),
            None => self.0.push((level, offset)),
        }
    }

    /// Add the fields of one family, whose own result is `hole + own`, to a block whose result
    /// is `?r + offset`. A hole only a constructor mentions counts as zero: it is fitted to the
    /// result, not the reverse. Every other hole is a parameter by now.
    fn collect(
        &mut self,
        context: &mut Context,
        (hole, own): (&Level, i64),
        offset: i64,
        fields: &[Vec<Level>],
    ) -> Result<(), NatDefinitionElabError> {
        for field in fields.iter().flatten() {
            let mut pending = vec![(instantiate_level(context, field)?.normalize(), offset)];
            while let Some((level, offset_left)) = pending.pop() {
                context.tick()?;
                let left = offset_left - i64::from(level.get_offset());
                let base = level.get_level_offset();
                match base.view() {
                    LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                        pending.extend([(b.clone(), left), (a.clone(), left)]);
                    }
                    LevelView::Param(_) => self.push(base.clone(), left),
                    LevelView::MVar(_) if base == hole => {
                        // The family above its own universe: no value of the hole will do.
                        if left < offset - own {
                            return Err(failure(SourceInferenceError::UnresolvedUniverses));
                        }
                    }
                    _ if left < 0 => self.push(Level::zero(), left),
                    _ => {}
                }
            }
        }
        Ok(())
    }

    /// The least `?r` for which `written`, `?r + offset` with its hole-free parts, is above
    /// every constraint and above zero (`inferResultingUniverse`,
    /// `src/Lean/Elab/MutualInductive.lean:953-1009`). A constraint `u ≤ ?r + k` with `k > 0`
    /// has no least solution of that form; like the pin, `?r` is then `u`.
    fn solve(mut self, written: &Level, offset: i64) -> Result<Level, NatDefinitionElabError> {
        if offset == 0 {
            self.push(Level::zero(), -1);
        }
        let mut least = Level::zero();
        for (level, k) in &self.0 {
            if !written.is_geq(&raise(level, offset - k)?) {
                least = Level::max(least, raise(level, -k)?).map_err(|_| invalid())?;
            }
        }
        Ok(least.normalize())
    }
}

/// `level + by`, or `level` for a negative `by`.
fn raise(level: &Level, by: i64) -> Result<Level, NatDefinitionElabError> {
    let by = u32::try_from(by.max(0)).map_err(|_| invalid())?;
    level.add_offset(by).map_err(|_| invalid())
}

fn assign_universe(
    context: &mut Context,
    hole: &Level,
    value: Level,
) -> Result<(), NatDefinitionElabError> {
    let LevelView::MVar(id) = hole.view() else {
        return Err(invalid());
    };
    context
        .txn
        .universes
        .assign_scoped(id.clone(), value)
        .map_err(|id| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Deferred(UnificationDeferred::ReadOnlyUniverse(id)),
            )))
        })?;
    Ok(())
}

/// Settle one family's universes and return its result: holes in `header` become level
/// parameters, a hole in `written` (`Type _`, or no written sort at all) takes the least value
/// its fields allow, or zero for `proofs`, and a hole only a field mentions is fitted to the
/// result. Any other hole is refused.
pub(super) fn settle_universes(
    context: &mut Context,
    written: &Level,
    header: &[Expr],
    proofs: bool,
    fields: &mut [Vec<Level>],
) -> Result<Level, NatDefinitionElabError> {
    let result = if let Some((hole, offset)) = result_hole(written)? {
        context.generalize_declaration_universes(header)?;
        let value = if proofs {
            Level::zero()
        } else {
            let mut bounds = ResultBounds::default();
            bounds.collect(context, (&hole, offset), offset, fields)?;
            bounds.solve(written, offset)?
        };
        assign_universe(context, &hole, value)?;
        // The sort stays as written around its hole, which alone holds a normalized level.
        let result = instantiate_level(context, written)?;
        propagate_universes(context, &result, fields)?;
        result
    } else {
        propagate_universes(context, written, fields)?;
        context.generalize_declaration_universes(header)?;
        written.clone()
    };
    finish_field_universes(context, fields)?;
    Ok(result)
}

fn finish_field_universes(
    context: &mut Context,
    fields: &mut [Vec<Level>],
) -> Result<(), NatDefinitionElabError> {
    instantiate_levels(context, fields)?;
    for level in fields.iter().flatten() {
        context.tick()?;
        if level.has_mvar() {
            return Err(failure(SourceInferenceError::UnresolvedUniverses));
        }
    }
    Ok(())
}

/// Give each universe hole in a constructor's fields the one value the family's result universe
/// allows (the pin's `propagateUniversesToConstructors`,
/// `src/Lean/Elab/MutualInductive.lean:1019-1102`): `α` is a `Type` in
/// `inductive Any : Type 1 | mk {α} (a : α)`. A hole with a choice of values stays a hole, and
/// so does one whose only value would make a field's type a proposition.
fn propagate_universes(
    context: &mut Context,
    result: &Level,
    fields: &[Vec<Level>],
) -> Result<(), NatDefinitionElabError> {
    let result = result.normalize();
    if result.is_zero() {
        return Ok(());
    }
    let Some((base, offset)) = generic_part(&result, false) else {
        return Ok(());
    };
    // Each hole `v` with the least `k` of its constraints `v ≤ base + k`, and whether `v` must be
    // at least 1, in the order the holes occur.
    let mut constraints: Vec<(Level, i64, bool)> = Vec::new();
    for field in fields.iter().flatten() {
        let mut pending = vec![(instantiate_level(context, field)?.normalize(), offset, true)];
        while let Some((level, offset, positive)) = pending.pop() {
            context.tick()?;
            if !level.has_mvar() {
                continue;
            }
            match level.view() {
                LevelView::Succ(_) => pending.push((
                    level.get_level_offset().clone(),
                    offset - i64::from(level.get_offset()),
                    false,
                )),
                LevelView::Max(a, b) => {
                    pending.extend([(b.clone(), offset, positive), (a.clone(), offset, positive)]);
                }
                LevelView::IMax(a, b) => {
                    pending.push((b.clone(), offset, positive));
                    if positive {
                        pending.push((a.clone(), offset, positive));
                    }
                }
                LevelView::MVar(_) if level != base => {
                    match constraints.iter_mut().find(|(hole, ..)| *hole == level) {
                        Some((_, least, must)) => {
                            *least = offset.min(*least);
                            *must |= positive;
                        }
                        None => constraints.push((level, offset, positive)),
                    }
                }
                _ => {}
            }
        }
    }
    for (hole, offset, positive) in constraints {
        if offset != i64::from(positive) {
            continue;
        }
        let value = raise(&base, i64::from(positive))?;
        assign_universe(context, &hole, value)?;
    }
    Ok(())
}

fn settle_result_sort(
    context: &mut Context,
    provisional: &Level,
    result: &Level,
) -> Result<(), NatDefinitionElabError> {
    if provisional.has_mvar() {
        context
            .txn
            .unify(
                &Expr::sort(provisional.clone()),
                &Expr::sort(result.clone()),
                UnificationBudget::new(context.kernel),
            )
            .map_err(|e| failure(SourceInferenceError::Unification(Box::new(e))))?;
    }
    Ok(())
}

fn bodies(
    context: &mut Context,
    parameters: &[LocalDecl],
    indices: &[LocalDecl],
    self_id: &FVarId,
    ctors: &[Syntax],
    budget: RecordBudget,
) -> Result<Bodies, NatDefinitionElabError> {
    let kernel = context.kernel;
    let base = context.txn.lctx.clone();
    let family = parameters.iter().fold(Expr::fvar(self_id.clone()), |f, p| {
        Expr::app(f, Expr::fvar(p.id.clone()))
    });
    let mut constructors = Vec::new();
    let mut field_universes = Vec::new();
    let mut annotations = Vec::new();
    let mut count = parameters.len().saturating_add(indices.len());
    for ctor in ctors {
        context.tick()?;
        context.txn.lctx = base.clone();
        let (parts, _) = constructor_header(ctor)?;
        let Syntax::Ident { val: ctor_name, .. } = &parts[3] else {
            return Err(invalid());
        };
        let sig = expect_node(
            &parts[4],
            &parser_kind(&["Command", "optDeclSig"]),
            2,
            "constructor signature",
        )?;
        // Auto-bound implicits become leading implicit fields, after the family's parameters
        // (`@V.cons : {α : Type} → {n : Nat} → α → V α n → V α (n + 1)` at the pin, 2026-10-11).
        let (autos, (mut fields, annotation)) =
            context.with_auto_bound_implicits(&super::own_short_name(ctor_name), |context| {
                let fields = context.bind_parameters(&sig[0])?;
                let annotation = optional_type_syntax(&sig[1])?
                    .map(|result| context.type_term(result))
                    .transpose()?;
                Ok((fields, annotation))
            })?;
        let auto_count = autos.len();
        context.refuse_auto_bound_dependencies(&autos, &fields)?;
        fields.splice(0..0, autos);
        let mut checked_annotation = None;
        let mut result_indices = Vec::new();
        if let Some(annotation) = annotation {
            let annotation_context = context.txn.lctx.clone();
            let mut result = annotation.clone();
            loop {
                context.tick()?;
                let reduced = without_ascription(context.instantiate(&result)?);
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } = reduced.node()
                else {
                    break;
                };
                if count.saturating_add(fields.len()) >= budget.max_binders {
                    return Err(failure(SourceInferenceError::ResourceLimit));
                }
                let id = FVarId(context.fresh_name()?);
                context.txn.lctx.add_param(
                    id.clone(),
                    binder_name.clone(),
                    binder_type.clone(),
                    *binder_info,
                );
                fields.push(
                    context
                        .txn
                        .lctx
                        .find(&id)
                        .expect("new constructor field")
                        .clone(),
                );
                result = context.substitute(body, &Expr::fvar(id))?;
            }
            // Constructor result annotations are obligations, never hints to
            // discard. This is the same local family and uniform parameters.
            let result = without_ascription(context.instantiate(&result)?);
            let mut head = result.clone();
            let mut arguments = Vec::new();
            loop {
                context.tick()?;
                head = without_ascription(head);
                let ExprNode::App { f, a } = head.node() else {
                    break;
                };
                arguments.push(a.clone());
                head = f.clone();
            }
            // ubs:ignore[rust.security.constant-time-compare] — FVarId identifies the provisional inductive family, not a secret.
            if !matches!(head.node(), ExprNode::FVar { id } if id == self_id) {
                return Err(invalid());
            }
            arguments.reverse();
            if arguments.len() != parameters.len() + indices.len() {
                return Err(invalid());
            }
            result_indices = arguments[parameters.len()..].to_vec();
            let result_prefix = arguments[..parameters.len()]
                .iter()
                .cloned()
                .fold(head, Expr::app);
            let family = context.instantiate(&family)?;
            context
                .txn
                .unify(&result_prefix, &family, UnificationBudget::new(kernel))
                .map_err(|e| failure(SourceInferenceError::Unification(Box::new(e))))?;
            checked_annotation = Some((annotation, annotation_context));
        } else if !indices.is_empty() {
            // There is no determined result index to infer from an omitted
            // result signature. Never invent an index or silently add a field.
            return Err(invalid());
        }
        context.resolve_instances(true)?;
        context.flush(true)?;
        let previous_fields = fields.len();
        if auto_count > 0 {
            context.refuse_auto_bound_dependencies(&fields[..auto_count], &fields[auto_count..])?;
            let result = checked_annotation
                .as_ref()
                .map(|(annotation, _)| annotation.clone())
                .unwrap_or_else(|| family.clone());
            context.generalize_auto_bound_holes(&mut fields, auto_count, &result)?;
        }
        if let Some((annotation, mut annotation_context)) = checked_annotation {
            // Later constructors can raise the family's universe. Preserve the
            // original annotation telescope, including new auto-bound carriers
            // but excluding binders opened from the annotation itself.
            let added = fields.len() - previous_fields;
            if added > 0 {
                let length = annotation_context.len() + added;
                annotation_context = context.txn.lctx.clone();
                annotation_context.truncate(length);
            }
            annotations.push((annotation, annotation_context));
        }
        count = count
            .checked_add(fields.len())
            .and_then(|n| n.checked_add(1))
            .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
        if count > budget.max_binders {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        let mut universes = Vec::with_capacity(fields.len());
        for field in &mut fields {
            let domain = context.instantiate(&field.type_)?;
            let ty = context.known_type(&domain)?.ok_or_else(invalid)?;
            // A field's universe may still be a hole that the family's parameters
            // determine (`α : Type ?u`); the family generalizes it afterwards.
            let completed = context.finish_open_universes(Typed {
                value: domain,
                type_: ty,
            })?;
            let universe = context.sort_level(&completed)?;
            universes.push(universe);
            // Replace only the provisional family identity. Parameter and field
            // locals stay available for the candidate builder to close exactly.
            field.type_ = completed.value;
        }
        for index in &mut result_indices {
            *index = context.instantiate(index)?;
            context.require_resolved_terms(std::slice::from_ref(index))?;
        }
        field_universes.push(universes);
        constructors.push(ConstructorSpec {
            name: ctor_name.clone(),
            fields,
            result_indices,
        });
    }
    Ok(Bodies {
        constructors,
        field_universes,
        annotations,
    })
}
