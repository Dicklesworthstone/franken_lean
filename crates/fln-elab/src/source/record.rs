//! Source record signatures elaborate through the same bidirectional context as
//! ordinary definitions. Result universes follow field domains unless explicit.
use super::*;
mod constructor;
mod flat;
mod names;
mod parents;
use crate::records::defaults::{RecordDefault, inherited_helper_name};
use crate::records::imported::{StructureEntry, StructureField, StructureParent};
use crate::records::inheritance::RecordParent;
use crate::records::{RecordBudget, RecordSpec, record_declarations_with_member_names};
use names::MemberNames;

#[derive(Debug)]
pub struct SourceRecord {
    pub name: Name,
    pub is_class: bool,
    /// Checked local quotation predecessors, then the untrusted inductive block
    /// and its projections. The caller rechecks the complete ordered batch.
    pub declarations: Vec<Declaration>,
    /// References only: the caller registers these after admitting the full batch.
    pub defaults: Vec<RecordDefault>,
    /// Every generated default helper, including flat helpers outside the physical registry.
    /// Admission preserves these as definitions with ordinary default transparency.
    pub default_helpers: Vec<Name>,
    /// Exact checked syntax quotations used by header autoParams. Their bodies
    /// remain data needed by elaboration, even when a constructor is private.
    pub header_quotations: Vec<Name>,
    /// Parent metadata and instance registrations are published only after checking.
    pub parents: Vec<RecordParent>,
    pub parent_instances: Vec<Name>,
    /// The generated, checked flat constructor used by pinned record notation.
    pub flat_constructor: Name,
    /// Authored structure identity, never inferred from a one-constructor inductive.
    /// The caller registers it only after admitting the complete declaration batch.
    pub structure: StructureEntry,
    /// Field projections marked `protected` (authored or copied from a protected parent field).
    pub protected_projections: Vec<Name>,
    /// User aliases for generated private members. These are candidate identities;
    /// the caller publishes them only after checking the complete record batch.
    /// Private constructors remain part of the checked public inductive closure.
    pub private_members: Vec<(Name, Name)>,
}

pub fn is_record(syntax: &Syntax) -> bool {
    matches!(syntax, Syntax::Node { kind, args, .. }
        if kind == &parser_kind(&["Command", "declaration"])
        && matches!(args.as_slice(), [_, Syntax::Node { kind, .. }]
            if kind == &parser_kind(&["Command", "structure"])))
}

/// Validate structure field modifiers against `checkValidFieldModifier` and
/// `expandFields` in vendored `Lean/Elab/Structure.lean:320-364`.
#[derive(Clone, Copy)]
struct FieldModifiers {
    protected: bool,
    private: bool,
}

fn field_modifiers(
    syntax: &Syntax,
    structure_modifiers: &Syntax,
) -> Result<FieldModifiers, NatDefinitionElabError> {
    let parts = expect_node(
        syntax,
        &parser_kind(&["Command", "declModifiers"]),
        7,
        "record field modifiers",
    )?;
    super::doc_comment_slot(&parts[0])?;
    expect_empty_null(&parts[1], "field without attributes")?;
    let visibility = scope::visibility::modifier(&parts[2])?;
    let is_protected = super::protected_slot(&parts[3])?;
    for part in &parts[4..] {
        expect_empty_null(part, "absent unsupported record field modifier")?;
    }
    let structure_modifiers = expect_node(
        structure_modifiers,
        &parser_kind(&["Command", "declModifiers"]),
        7,
        "structure modifiers",
    )?;
    if scope::visibility::modifier(&structure_modifiers[2])? == Some(false)
        && (visibility == Some(false) || is_protected)
    {
        return Err(failure(SourceInferenceError::Record(
            crate::records::RecordError::InvalidName,
        )));
    }
    Ok(FieldModifiers {
        protected: is_protected,
        private: visibility == Some(false),
    })
}

/// Expand grouped fields while preserving their constructor binder style. The
/// common elaboration path handles their types, defaults and generated projections.
fn simple_fields(fields: &[Syntax]) -> Result<Vec<(Syntax, BinderInfo)>, NatDefinitionElabError> {
    let mut output = Vec::with_capacity(fields.len());
    for field in fields {
        let (kind, open, close, style, count) =
            if field.kind() == Some(&parser_kind(&["Command", "structExplicitBinder"])) {
                ("structExplicitBinder", "(", ")", BinderInfo::Default, 6)
            } else if field.kind() == Some(&parser_kind(&["Command", "structImplicitBinder"])) {
                ("structImplicitBinder", "{", "}", BinderInfo::Implicit, 5)
            } else if field.kind() == Some(&parser_kind(&["Command", "structInstBinder"])) {
                ("structInstBinder", "[", "]", BinderInfo::InstImplicit, 5)
            } else {
                output.push((field.clone(), BinderInfo::Default));
                continue;
            };
        let parts = expect_node(
            field,
            &parser_kind(&["Command", kind]),
            count,
            "grouped structure field",
        )?;
        expect_atom(&parts[1], open, "structure field opening bracket")?;
        expect_atom(&parts[count - 1], close, "structure field closing bracket")?;
        // Explicit groups already carry optDeclSig, including when the
        // default alone determines the type. Implicit groups carry declSig.
        let (field_decl, default) = if style == BinderInfo::Default {
            (parts[3].clone(), parts[4].clone())
        } else {
            let signature = expect_node(
                &parts[3],
                &parser_kind(&["Command", "declSig"]),
                2,
                "implicit structure field signature",
            )?;
            (
                Syntax::node(
                    parser_kind(&["Command", "optDeclSig"]),
                    vec![
                        signature[0].clone(),
                        Syntax::node(Name::from_components(["null"]), vec![signature[1].clone()]),
                    ],
                ),
                Syntax::node(Name::from_components(["null"]), vec![]),
            )
        };
        let names = expect_null_args(&parts[2], "structure field names")?;
        if names.is_empty() {
            return Err(failure(SourceInferenceError::Scope));
        }
        for name in names {
            output.push((
                Syntax::node(
                    parser_kind(&["Command", "structSimpleBinder"]),
                    vec![
                        parts[0].clone(),
                        name.clone(),
                        field_decl.clone(),
                        default.clone(),
                    ],
                ),
                style,
            ));
        }
    }
    Ok(output)
}

struct DefaultOverride {
    name: Name,
    signature: Syntax,
    value: Syntax,
    from_subobject: bool,
    tactic: bool,
}

struct RecordFlatConstructor {
    declarations: Vec<Declaration>,
    auto_parameters: std::collections::BTreeMap<Name, Expr>,
}

impl Context {
    fn record_auto_parameter_type(
        &mut self,
        domain: Expr,
        tactic: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let type_ = self
            .known_type(&domain)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let sort = self.whnf(&type_)?;
        let ExprNode::Sort { level } = sort.node() else {
            return Err(failure(SourceInferenceError::ExpectedType));
        };
        Ok(Expr::app(
            Expr::app(
                Expr::const_(Name::from_components(["autoParam"]), vec![level.clone()]),
                domain,
            ),
            tactic,
        ))
    }

    /// Whether every field's type is a proposition.
    fn record_fields_are_proofs(
        &mut self,
        fields: &[LocalDecl],
    ) -> Result<bool, NatDefinitionElabError> {
        for field in fields {
            self.tick()?;
            let domain = self.instantiate(&field.type_)?;
            let Some(sort) = self.known_type(&domain)? else {
                return Ok(false);
            };
            if !matches!(self.whnf(&sort)?.node(), ExprNode::Sort { level }
                if level.normalize_fixpoint().is_zero())
            {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// Inferred result sorts collect both bounds of a surviving `imax` (the pin's
/// MutualInductive.accLevel). Normalize first so that a function returning a
/// known proposition contributes zero. A polymorphic range, however, cannot
/// erase the domain bound when a caller later specializes it to Prop.
fn inferred_record_sort(
    context: &mut Context,
    level: &Level,
) -> Result<Level, NatDefinitionElabError> {
    use fln_core::level::LevelView;

    let normalized = level.normalize();
    if !matches!(
        normalized.get_level_offset().view(),
        LevelView::Max(..) | LevelView::IMax(..)
    ) {
        return Ok(normalized);
    }
    let mut pending = vec![(&normalized, 0u32)];
    let mut seen = std::collections::HashSet::new();
    let mut result = Level::zero();
    while let Some((current, offset)) = pending.pop() {
        context.tick()?;
        if !seen.insert((current.allocation_identity(), offset)) {
            continue;
        }
        match current.view() {
            LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                pending.extend([(a, offset), (b, offset)]);
            }
            LevelView::Succ(inner) => pending.push((inner, offset + 1)),
            LevelView::Zero | LevelView::Param(_) | LevelView::MVar(_) => {
                let bound = current
                    .add_offset(offset)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                result =
                    Level::max(result, bound).map_err(|_| failure(SourceInferenceError::Scope))?;
            }
        }
    }
    Ok(result.normalize())
}

/// Elaborate a nonrecursive structure/class with named fields. Prop-valued
/// records require proof fields, as in the pin's projection generator.
/// Registration is intentionally absent here: only checked successors can own it.
pub fn elaborate_record(
    syntax: &Syntax,
    environment: &Environment,
    kernel: Budget,
    budget: RecordBudget,
) -> Result<SourceRecord, NatDefinitionElabError> {
    elaborate_record_scoped(syntax, environment, kernel, budget, &SourceScope::default())
}

pub(super) fn elaborate_record_scoped(
    syntax: &Syntax,
    environment: &Environment,
    kernel: Budget,
    budget: RecordBudget,
    scope: &SourceScope,
) -> Result<SourceRecord, NatDefinitionElabError> {
    elaborate_record_in_world(syntax, environment, None, kernel, budget, scope, None)
}

/// Elaborate a modern exported record using only public declarations. The
/// complete predecessor is consulted solely to deny auto-binding a private
/// spelling as a fresh implicit; it grants no private term or body lookup.
pub fn elaborate_record_with_private_names(
    syntax: &Syntax,
    public: &Environment,
    private: &Environment,
    kernel: Budget,
    budget: RecordBudget,
    scope: &SourceScope,
) -> Result<SourceRecord, NatDefinitionElabError> {
    if !scope.for_declaration(syntax)?.exports_declaration() {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "a public record in a module file",
        });
    }
    elaborate_record_in_world(syntax, public, Some(private), kernel, budget, scope, None)
}

pub(super) fn elaborate_record_in_world(
    syntax: &Syntax,
    environment: &Environment,
    private_names: Option<&Environment>,
    kernel: Budget,
    budget: RecordBudget,
    scope: &SourceScope,
    references: Option<&mut inspect::ReferenceCollector>,
) -> Result<SourceRecord, NatDefinitionElabError> {
    let root = expect_node(
        syntax,
        &parser_kind(&["Command", "declaration"]),
        2,
        "record declaration",
    )?;
    let is_protected = scope::visibility::record_modifiers(&root[0])?;
    let scope = scope.for_declaration(syntax)?;
    let parts = expect_node(
        &root[1],
        &parser_kind(&["Command", "structure"]),
        6,
        "structure command",
    )?;
    // ubs:ignore[rust.security.constant-time-compare] — this is a public parser-node kind, not a secret.
    let is_class = matches!(&parts[0], Syntax::Node { kind, .. } if kind == &parser_kind(&["Command", "classTk"]));
    let keyword = expect_node(
        &parts[0],
        &parser_kind(&["Command", if is_class { "classTk" } else { "structureTk" }]),
        1,
        "record keyword",
    )?;
    expect_atom(
        &keyword[0],
        if is_class { "class" } else { "structure" },
        "record keyword",
    )?;
    let id = expect_node(
        &parts[1],
        &parser_kind(&["Command", "declId"]),
        2,
        "record name",
    )?;
    // The source declaration retains its explicit universe scope.
    let Syntax::Ident { val: name, .. } = &id[0] else {
        return Err(NatDefinitionElabError::AnonymousDeclarationName);
    };
    if name.is_anonymous() {
        return Err(NatDefinitionElabError::AnonymousDeclarationName);
    }
    let deriving = expect_node(
        &parts[5],
        &parser_kind(&["Command", "optDeriving"]),
        1,
        "deriving suffix",
    )?;
    expect_empty_null(&deriving[0], "unsupported deriving")?;
    let signature = expect_node(
        &parts[2],
        &parser_kind(&["Command", "optDeclSig"]),
        2,
        "record signature",
    )?;
    let own = super::own_short_name(name);
    let mut context = Context::scoped(environment, kernel, &scope)?;
    context.references = references.as_deref().cloned();
    context.auto_bound_private_names = private_names.cloned();
    if is_protected {
        context.check_protected_declaration_name(name)?;
    }
    let user_name = context
        .source_scope
        .user_declaration_name(name)
        .map_err(|error| failure(SourceInferenceError::NameScope(error)))?;
    let name = &context.enter_declaration(name)?;
    context.allow_auxiliary_declarations = true;
    context.diagnostic_declaration = Some(name.clone());
    context.aux_names = Some(tactics::AuxNames::new(name.clone(), false));
    context.declare_levels(&id[1])?;
    context.infer_level_params = true;
    // Auto-bound implicits become leading parameters, as at the pin (`@Box : {α : Sort u_1} → α →
    // Type` for `structure Box (x : α)`, 2026-10-11). A field's stay in that field's type (below).
    context.begin_header_hygiene();
    let (autos, (mut parameters, explicit)) =
        context.with_auto_bound_implicits(&own, |context| {
            let parameters = context.bind_parameters(&signature[0])?;
            let explicit = optional_type_syntax(&signature[1])?
                .map(|syntax| context.term(syntax, None).map(|term| term.value))
                .transpose()?;
            Ok((parameters, explicit))
        })?;
    context.finish_header_hygiene(name, &mut parameters, false)?;
    let auto_count = autos.len();
    if auto_count > 0 {
        context.resolve_instances(true)?;
        context.flush(true)?;
    }
    context.refuse_auto_bound_dependencies(&autos, &parameters)?;
    parameters.splice(0..0, autos);
    if auto_count > 0 {
        let result = explicit
            .as_ref()
            .cloned()
            .unwrap_or_else(|| Expr::sort(Level::one()));
        context.generalize_auto_bound_holes(&mut parameters, auto_count, &result)?;
        for parameter in &mut parameters {
            parameter.type_ = context.instantiate(&parameter.type_)?;
        }
    }
    // Keep the original sort expression checked, including invalid ascriptions
    // and unused let initializers, after its auto-bound telescope is closed and
    // before any record fields enter the context. This publishes nothing.
    let explicit = explicit
        .map(|value| inductive::checked_type(&mut context, value, budget))
        .transpose()?;
    let record_header = context.txn.lctx.clone();
    let mut inheritance = context.record_parents(&parts[3], name, is_class, budget)?;
    context.check_record_parent_member_names(&inheritance)?;
    let mut labels = std::mem::take(&mut inheritance.labels);
    let mut inferred = inheritance.level.clone();
    let (constructor, fields) = match expect_null_args(&parts[4], "record body")? {
        [] => (constructor::Constructor::default(), &[][..]),
        [keyword, ctor, fields] => {
            // `where`, or the pin's older `:=` (`" := " <|> " where "`), for which the pin's
            // `expandFields` only logs a deprecation lint, a warning.
            if expect_atom(keyword, ":=", "record body keyword").is_err() {
                expect_atom(keyword, "where", "record body keyword")?;
            }
            let constructor = constructor::name(ctor, &root[0])?;
            let fields = expect_node(
                fields,
                &parser_kind(&["Command", "structFields"]),
                1,
                "record fields",
            )?;
            (
                constructor,
                expect_null_args(&fields[0], "record field array")?,
            )
        }
        _ => return Err(failure(SourceInferenceError::Scope)),
    };
    let fields = &simple_fields(fields)?;
    if parameters.len().saturating_add(fields.len()) > budget.max_binders {
        return Err(failure(SourceInferenceError::Record(
            crate::records::RecordError::ResourceLimit,
        )));
    }
    // Choose visibility before constructing any dependent projection or helper.
    // The written field label remains the constructor binder and structure key;
    // only its separately recorded projection identity is made private.
    let mut member_names = MemberNames::new(name.clone());
    let mut private_fields = false;
    for (field, _) in fields {
        context.tick()?;
        let parts = expect_node(
            field,
            &parser_kind(&["Command", "structSimpleBinder"]),
            4,
            "named structure field",
        )?;
        let modifiers = field_modifiers(&parts[0], &root[0])?;
        let Syntax::Ident { val: field, .. } = &parts[1] else {
            return Err(failure(SourceInferenceError::Scope));
        };
        if modifiers.private && labels.contains(field) {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "private visibility on a newly declared record field",
            });
        }
        let projection = context.record_member_name(name, &user_name, field, modifiers.private)?;
        member_names.insert(field.clone(), projection);
        private_fields |= modifiers.private;
    }
    let constructor_name =
        context.record_constructor_name(name, &user_name, &constructor, private_fields)?;
    let mut output = std::mem::take(&mut inheritance.fields);
    let mut projection_overrides = crate::records::ProjectionBinderOverrides::new();
    let parameter_ids: std::collections::HashSet<_> =
        parameters.iter().map(|local| local.id.clone()).collect();
    let parent_count = output.len();
    let mut defaults = Vec::new();
    let mut helpers = Vec::new();
    // A copied field's default is its parent's, over this record's fields before it.
    for inherited in &inheritance.defaults {
        context.tick()?;
        // ubs:ignore[rust.security.constant-time-compare] — FVarId equality selects a public constructor field.
        let Some(position) = output.iter().position(|field| field.id == inherited.field) else {
            return Err(failure(SourceInferenceError::Scope));
        };
        let field = output[position].clone();
        let mut value =
            context.expand_record_aliases(inherited.value.clone(), &inheritance.aliases)?;
        let mut type_ = context.expand_record_aliases(field.type_.clone(), &inheritance.aliases)?;
        let locals = parameters
            .iter()
            .chain(&output[..position])
            .cloned()
            .collect::<Vec<_>>();
        for (index, local) in locals.iter().enumerate().rev() {
            context.tick()?;
            let local_type = context.instantiate(&local.type_)?;
            let local_type = context.expand_record_aliases(local_type, &inheritance.aliases)?;
            let style = if index < parameters.len() && local.binder_info == BinderInfo::Default {
                BinderInfo::Implicit
            } else {
                local.binder_info
            };
            value = value
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            type_ = type_
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            value = Expr::lam(local.user_name.clone(), local_type.clone(), value, style);
            type_ = Expr::forall_e(local.user_name.clone(), local_type, type_, style);
        }
        let helper = inherited_helper_name(name, &field.user_name);
        helpers.push(Declaration::Defn(DefinitionVal {
            base: ConstantVal {
                name: helper.clone(),
                level_params: Vec::new(),
                type_,
            },
            value,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: vec![helper.clone()],
        }));
        defaults.push(RecordDefault {
            record: name.clone(),
            field: u32::try_from(position)
                .map_err(|_| failure(SourceInferenceError::ResourceLimit))?,
            helper,
        });
    }
    // The pin elaborates every field's type before any default value, so a default's
    // deprecated constants are reported after all the types' (`deprecated.rs`).
    let mut default_uses = Vec::new();
    let mut auto_parameters = std::collections::BTreeMap::new();
    let mut pending_auto_parameters = Vec::new();
    let mut written_fields = std::collections::HashSet::new();
    let mut overrides = Vec::new();
    let mut protected_projections = std::mem::take(&mut inheritance.protected_fields);
    if constructor.protected && !protected_projections.contains(&constructor_name) {
        protected_projections.push(constructor_name.clone());
    }
    for (field, style) in fields {
        context.tick()?;
        let parts = expect_node(
            field,
            &parser_kind(&["Command", "structSimpleBinder"]),
            4,
            "named structure field",
        )?;
        let field_protected = field_modifiers(&parts[0], &root[0])?.protected;
        // The pin quotes a binder tactic after all field types are available.
        // It is not a proof of this generic field: the selected constructor or
        // record application runs it with that application's actual arguments.
        let tactic_default;
        let mut is_tactic_default = false;
        let default = match expect_null_args(&parts[3], "field default")? {
            [] => None,
            [syntax] if syntax.kind() == Some(&parser_kind(&["Term", "binderTactic"])) => {
                let tactic = expect_node(
                    syntax,
                    &parser_kind(&["Term", "binderTactic"]),
                    3,
                    "field tactic",
                )?;
                expect_atom(&tactic[0], ":=", "field tactic assignment")?;
                is_tactic_default = true;
                tactic_default = Syntax::node(
                    parser_kind(&["Term", "byTactic"]),
                    vec![tactic[1].clone(), tactic[2].clone()],
                );
                Some(&tactic_default)
            }
            [syntax] => {
                let parts = expect_node(
                    syntax,
                    &parser_kind(&["Term", "binderDefault"]),
                    2,
                    "field default value",
                )?;
                expect_atom(&parts[0], ":=", "field default assignment")?;
                Some(&parts[1])
            }
            _ => return Err(failure(SourceInferenceError::Scope)),
        };
        let Syntax::Ident { val: user_name, .. } = &parts[1] else {
            return Err(failure(SourceInferenceError::Scope));
        };
        if !written_fields.insert(user_name.clone()) {
            let error = if default.is_some()
                && overrides
                    .iter()
                    .any(|item: &DefaultOverride| &item.name == user_name)
            {
                crate::records::RecordError::DuplicateDefaultValue(user_name.clone())
            } else {
                crate::records::RecordError::DuplicateField
            };
            return Err(failure(SourceInferenceError::Record(error)));
        }
        if !labels.insert(user_name.clone()) {
            let Some(value) = default else {
                return Err(failure(SourceInferenceError::Record(
                    crate::records::RecordError::DuplicateField,
                )));
            };
            let inherited = context
                .txn
                .lctx
                .find_by_user_name(user_name)
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            if field_protected && inherited.value.is_none() {
                let projection = member_names.projection(user_name);
                if !protected_projections.contains(&projection) {
                    protected_projections.push(projection);
                }
            }
            // Only the flat leaf traversal can distinguish a real inherited
            // field from an indirect parent projection. Validate that below,
            // after every new field is available to the default.
            overrides.push(DefaultOverride {
                name: user_name.clone(),
                signature: parts[2].clone(),
                value: value.clone(),
                from_subobject: inherited.value.is_some(),
                tactic: is_tactic_default,
            });
            continue;
        }
        if field_protected {
            let projection = member_names.projection(user_name);
            if !protected_projections.contains(&projection) {
                protected_projections.push(projection);
            }
        }
        if parameters
            .len()
            .saturating_add(output.len())
            .saturating_add(1)
            > budget.max_binders
        {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        let sig = expect_node(
            &parts[2],
            &parser_kind(&["Command", "optDeclSig"]),
            2,
            "field signature",
        )?;
        let mut binders = expect_null_args(&sig[0], "field binders")?;
        while let Some((first, rest)) = binders.split_first() {
            let Some((info, ids)) =
                context.field_parameter_binder(first, |id| record_header.find(id).is_some())?
            else {
                break;
            };
            for id in ids {
                if !parameter_ids.contains(&id) {
                    return Err(NatDefinitionElabError::UnexpectedSyntax {
                        expected: "a parameter declared in the structure header",
                    });
                }
                projection_overrides
                    .entry(user_name.clone())
                    .or_default()
                    .insert(id, info);
            }
            binders = rest;
        }
        let remaining;
        let arguments = if projection_overrides.contains_key(user_name) {
            remaining = Syntax::node(Name::from_components(["null"]), binders.to_vec());
            &remaining
        } else {
            &sig[0]
        };
        let saved = context.txn.lctx.clone();
        let annotation = optional_type_syntax(&sig[1])?;
        // A field's own signature auto-binds as a declaration's header does: `l : x → foo x`
        // is `l : {x : Prop} → x → foo x` (`withAutoBoundImplicit` around the field).
        let (autos, (arguments, domain)) = context.with_auto_bound_implicits(&own, |context| {
            let arguments = context.bind_parameters(arguments)?;
            let domain = match annotation {
                Some(ty) => context.type_term(ty)?,
                // An ordinary default can constrain its field's type. Create
                // the hole under the method binders, before the field itself
                // is in scope. A quoted tactic supplies no such constraint.
                None if default.is_some() && !is_tactic_default => {
                    let sort = context.type_expected()?;
                    context.hole(sort)?
                }
                None => return Err(failure(SourceInferenceError::ExpectedType)),
            };
            Ok((arguments, domain))
        })?;
        let auto_count = autos.len();
        if auto_count > 0 {
            context.resolve_instances(true)?;
            context.flush(true)?;
        } else if !arguments.is_empty() {
            context.resolve_instances(false)?;
            context.flush(false)?;
        }
        context.refuse_auto_bound_dependencies(&autos, &arguments)?;
        let mut arguments = arguments;
        arguments.splice(0..0, autos);
        let domain = if !arguments.is_empty() {
            for argument in &mut arguments {
                argument.type_ = context.instantiate(&argument.type_)?;
            }
            context.instantiate(&domain)?
        } else {
            domain
        };
        // The physical field type needs projections. Its default, however,
        // must still distinguish a leaf alias from a projected parent.
        let default_domain = domain.clone();
        let mut domain = context.expand_record_aliases(domain, &inheritance.aliases)?;
        if auto_count > 0 {
            // `elabFieldType` generalizes before elaborating a default. These
            // binders belong to this field, never to the enclosing structure.
            context.generalize_auto_bound_holes(&mut arguments, auto_count, &domain)?;
            domain = context.instantiate(&domain)?;
            for argument in &mut arguments {
                argument.type_ = context.instantiate(&argument.type_)?;
            }
        }
        if is_tactic_default {
            let tactic = expect_node(
                default.ok_or_else(|| failure(SourceInferenceError::Scope))?,
                &parser_kind(&["Term", "byTactic"]),
                2,
                "field tactic term",
            )?;
            pending_auto_parameters.push((user_name.clone(), tactic[1].clone()));
        } else if let Some(syntax) = default {
            let recorded = context.deprecated_uses.len();
            context.infer_level_params = false;
            let term = context.term(syntax, Some(domain.clone()))?;
            context.infer_level_params = true;
            default_uses.extend(context.deprecated_uses.drain(recorded..));
            // Preserve the declared type even when the default is never selected.
            // Its ordinary helper declaration must still pass kernel checking.
            let mut term = context.finish(Typed {
                value: term.value,
                type_: default_domain,
            })?;
            if annotation.is_none() {
                // Solving the hole can expose inherited field aliases. Only
                // the physical constructor type should expand them here.
                domain = context.expand_record_aliases(term.type_.clone(), &inheritance.aliases)?;
            }
            // Leave aliases open until record_flat_defaults can substitute
            // their actual fields. Close the parameters, physical fields and
            // method arguments now. Section dependencies are selected across
            // the whole record (including every default) before closing them.
            // Closing the whole lctx here would capture unused section locals
            // and put helpers out of agreement with the constructor telescope.
            let locals = parameters
                .iter()
                .chain(&output)
                .chain(&arguments)
                .cloned()
                .collect::<Vec<_>>();
            for (index, local) in locals.iter().enumerate().rev() {
                context.tick()?;
                let local_type = context.instantiate(&local.type_)?;
                let style = if index < parameters.len() && local.binder_info == BinderInfo::Default
                {
                    BinderInfo::Implicit
                } else {
                    local.binder_info
                };
                term.value = term
                    .value
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                term.type_ = term
                    .type_
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                term.value = Expr::lam(
                    local.user_name.clone(),
                    local_type.clone(),
                    term.value,
                    style,
                );
                term.type_ = Expr::forall_e(local.user_name.clone(), local_type, term.type_, style);
            }
            let helper = member_names.helper(user_name, "_default");
            helpers.push(Declaration::Defn(DefinitionVal {
                base: ConstantVal {
                    name: helper.clone(),
                    level_params: Vec::new(),
                    type_: term.type_,
                },
                value: term.value,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: vec![helper.clone()],
            }));
            defaults.push(RecordDefault {
                record: name.clone(),
                field: u32::try_from(output.len())
                    .map_err(|_| failure(SourceInferenceError::ResourceLimit))?,
                helper,
            });
        }
        if !arguments.is_empty() {
            // Resolve instances and postponed terms while this field's own
            // binders (including local `[Class]` instances) are still in `lctx`,
            // then instantiate before abstracting those binders away.
            context.resolve_instances(true)?;
            context.resume_postponed_eliminators(true)?;
            context.flush(true)?;
            domain = context.instantiate(&domain)?;
            for arg in &mut arguments {
                arg.type_ = context.instantiate(&arg.type_)?;
            }
        }
        for arg in arguments.iter().rev() {
            context.tick()?;
            domain = domain
                .abstract_fvar(&arg.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            domain = Expr::forall_e(
                arg.user_name.clone(),
                context.expand_record_aliases(arg.type_.clone(), &inheritance.aliases)?,
                domain,
                arg.binder_info,
            );
        }
        context.txn.lctx = saved;
        let type_ = context
            .known_type(&domain)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        // Universe holes are generalized once the whole record is elaborated (below).
        let completed = context.finish_open_universes(Typed {
            value: domain,
            type_,
        })?;
        let universe = context.sort_level(&completed)?;
        inferred =
            Level::max(inferred, universe).map_err(|_| failure(SourceInferenceError::Scope))?;
        let id = FVarId(context.fresh_name()?);
        context
            .txn
            .lctx
            .add_param(id.clone(), user_name.clone(), completed.value, *style);
        output.push(
            context
                .txn
                .lctx
                .find(&id)
                .expect("inserted record field")
                .clone(),
        );
    }
    for (field, tactic) in pending_auto_parameters {
        context.tick()?;
        let quote = member_names.helper(&field, "_autoParam");
        let quote = context.declare_named_auto_tactic(&tactic, quote)?;
        auto_parameters.insert(field, Expr::const_(quote, Vec::new()));
    }
    context.deprecated_uses.append(&mut default_uses);
    let inferred_result_level = explicit.is_none();
    let result_level = match explicit {
        Some(value) => {
            let sort = context.whnf(&value)?;
            let ExprNode::Sort { level } = sort.node() else {
                return Err(failure(SourceInferenceError::ExpectedType));
            };
            level.clone()
        }
        // `isPropCandidate` (vendored `Lean/Elab/MutualInductive.lean:903-924`): with no
        // resulting sort written, a structure with at least one field, every field a proof, is a
        // `Prop` (`structure G where m (n : Nat) : n = n` is `G : Prop`).
        None if !output.is_empty() && context.record_fields_are_proofs(&output)? => Level::zero(),
        None => inferred,
    };
    if result_level.normalize_fixpoint().is_zero() {
        for field in &output {
            context.tick()?;
            let domain = context.instantiate(&field.type_)?;
            let sort = context
                .known_type(&domain)?
                .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
            if !matches!(context.whnf(&sort)?.node(), ExprNode::Sort { level }
                if level.normalize_fixpoint().is_zero())
            {
                return Err(failure(SourceInferenceError::Record(
                    crate::records::RecordError::NonProofField,
                )));
            }
        }
    }
    // Defaults may read later fields and section variables, so elaborate
    // inherited overrides before selecting the record's section parameters.
    // A fresh flat context prevents a removed leaf from resolving to an older
    // physical-parent alias while its default is being elaborated.
    let mut declared_defaults: Vec<_> = defaults.iter().map(|row| row.helper.clone()).collect();
    if !overrides.is_empty() {
        let provisional = RecordSpec {
            name: name.clone(),
            level_params: Vec::new(),
            parameters: parameters.clone(),
            fields: output.clone(),
            result_level: result_level.clone(),
            is_class,
        };
        let saved = std::mem::replace(&mut context.txn.lctx, record_header);
        let generated = context.record_default_overrides(
            flat::NamedRecord {
                spec: &provisional,
                names: &member_names,
            },
            &constructor_name,
            &inheritance,
            &overrides,
            &mut auto_parameters,
            budget,
        );
        context.txn.lctx = saved;
        for helper in generated? {
            if let Declaration::Defn(definition) = &helper {
                declared_defaults.push(definition.base.name.clone());
            }
            helpers.push(helper);
        }
    }
    let mut parameters = parameters;
    for param in &mut parameters {
        param.type_ = context.instantiate(&param.type_)?;
    }
    let mut roots: Vec<_> = parameters
        .iter()
        .chain(&output)
        .map(|p| p.type_.clone())
        .collect();
    roots.push(Expr::sort(result_level.clone()));
    // A wholly overlapping parent can retain a section parameter only through
    // its default. Its reconstructed type/value must participate in closure too.
    for parent in &inheritance.copied {
        roots.extend([parent.type_.clone(), parent.value.clone()]);
    }
    for helper in &helpers {
        if let Declaration::Defn(definition) = helper {
            roots.extend([definition.base.type_.clone(), definition.value.clone()]);
        }
    }
    // Defaults may mention section parameters absent from the field types.
    // Compute one dependency-closed telescope for the family and all helpers,
    // rather than giving each helper a different (and unusable) interface.
    let mut section = context.section_parameters(&roots, false)?;
    for param in &mut section {
        context.tick()?;
        param.type_ = context.instantiate(&param.type_)?;
        // Section variables such as `variable {R : Type _}` retain open universe holes
        // until `generalize_declaration_universes(&header)` below; expression holes must
        // already be resolved here.
        context.require_resolved_terms(std::slice::from_ref(&param.type_))?;
        roots.push(param.type_.clone());
    }
    if section
        .len()
        .saturating_add(parameters.len())
        .saturating_add(output.len())
        > budget.max_binders
    {
        return Err(failure(SourceInferenceError::ResourceLimit));
    }
    // An auto-bound implicit (or a written `Sort _`) leaves a universe hole in the telescope:
    // generalize it into a level parameter as a definition does (the pin's
    // `@Box : {α : Sort u_1} → α → Type` for `structure Box (x : α)`, 2026-10-11). Only the
    // header's holes, in the parameters and the parents, become parameters, as at the pin
    // (`collectExtraHeaderLMVars`; `levelMVarToParamAtInductives` skips a constructor hole no
    // header mentions). A hole only a field mentions is fitted or defaulted there, never
    // generalized: generalizing it accepted `structure S where β : Type _` with `⟨Type⟩`,
    // which the pin rejects. It stays refused here.
    let mut header: Vec<Expr> = parameters
        .iter()
        .chain(&section)
        .chain(&output[..parent_count])
        .map(|local| local.type_.clone())
        .collect();
    header.extend(inheritance.copied.iter().map(|parent| parent.type_.clone()));
    context.generalize_declaration_universes(&header)?;
    for root in &roots {
        context.tick()?;
        if context.instantiate(root)?.has_level_mvar() {
            return Err(failure(SourceInferenceError::UnresolvedUniverses));
        }
    }
    for local in parameters
        .iter_mut()
        .chain(section.iter_mut())
        .chain(output.iter_mut())
    {
        context.tick()?;
        local.type_ = context.instantiate(&local.type_)?;
    }
    let result_level = match context.instantiate(&Expr::sort(result_level))?.node() {
        // As for inductives, normalize the inferred universe after resolving
        // its metavariables. Explicit sorts retain their authored form.
        ExprNode::Sort { level } if inferred_result_level => {
            inferred_record_sort(&mut context, level)?
        }
        ExprNode::Sort { level } => level.clone(),
        _ => return Err(failure(SourceInferenceError::ExpectedType)),
    };
    for helper in &mut helpers {
        if let Declaration::Defn(definition) = helper {
            definition.base.type_ = context.instantiate(&definition.base.type_)?;
            definition.value = context.instantiate(&definition.value)?;
        }
    }
    let mut roots: Vec<_> = parameters
        .iter()
        .chain(&section)
        .chain(&output)
        .map(|p| p.type_.clone())
        .collect();
    roots.push(Expr::sort(result_level.clone()));
    for parent in &inheritance.copied {
        roots.extend([
            context.instantiate(&parent.type_)?,
            context.instantiate(&parent.value)?,
        ]);
    }
    for helper in &helpers {
        if let Declaration::Defn(definition) = helper {
            roots.extend([definition.base.type_.clone(), definition.value.clone()]);
        }
    }
    let level_params = context.declaration_levels(&roots)?;
    let mut closer = crate::records::Builder {
        remaining: budget.max_nodes,
    };
    // Helpers are instantiated at the record's levels by the default registry.
    // Constructor parameters, including explicit section variables, are implicit
    // in its helpers too; retain strict/instance binder styles unchanged.
    for helper in &mut helpers {
        if let Declaration::Defn(definition) = helper {
            definition.base.level_params = level_params.clone();
            definition.base.type_ = closer
                .close(&section, definition.base.type_.clone(), false, true)
                .map_err(|e| failure(SourceInferenceError::Record(e)))?;
            definition.value = closer
                .close(&section, definition.value.clone(), true, true)
                .map_err(|e| failure(SourceInferenceError::Record(e)))?;
        }
    }
    parameters.splice(0..0, section);
    let spec = RecordSpec {
        name: name.clone(),
        level_params,
        parameters,
        fields: output,
        result_level,
        is_class,
    };
    context.record_flat_defaults(
        flat::NamedRecord {
            spec: &spec,
            names: &member_names,
        },
        &constructor_name,
        &inheritance,
        &mut helpers,
        &mut defaults,
        budget,
    )?;
    let flat_constructor = Name::str(constructor_name.clone(), "_flat_ctor");
    let RecordFlatConstructor {
        declarations: flat_declarations,
        auto_parameters: resolved_auto_parameters,
    } = context.record_flat_constructor(
        flat::NamedRecord {
            spec: &spec,
            names: &member_names,
        },
        &constructor_name,
        &inheritance,
        &declared_defaults,
        &auto_parameters,
        budget,
    )?;
    // Constructor annotations are separate from the plain field context used
    // to elaborate projections and ordinary default-value helpers.
    let mut constructor_spec = spec.clone();
    for field in &mut constructor_spec.fields {
        context.tick()?;
        if let Some(tactic) = resolved_auto_parameters.get(&field.user_name) {
            field.type_ =
                context.record_auto_parameter_type(field.type_.clone(), tactic.clone())?;
        }
    }
    let projection_names: Vec<_> = spec
        .fields
        .iter()
        .map(|field| member_names.projection(&field.user_name))
        .collect();
    let mut declarations = record_declarations_with_member_names(
        &constructor_spec,
        &constructor_name,
        &projection_names,
        &projection_overrides,
        budget,
    )
    .map_err(|e| failure(SourceInferenceError::Record(e)))?;
    let mut default_helpers = Vec::new();
    for helper in &helpers {
        context.tick()?;
        if let Declaration::Defn(definition) = helper {
            default_helpers.push(definition.base.name.clone());
        }
    }
    for helper in &flat_declarations {
        context.tick()?;
        if let Declaration::Defn(definition) = helper
            && definition.base.name != flat_constructor
        {
            default_helpers.push(definition.base.name.clone());
        }
    }
    declarations.extend(flat_declarations);
    let (copied, _copied_instances) = context.copied_parent_projections(
        &spec,
        inheritance.copied,
        &inheritance.aliases,
        budget,
    )?;
    declarations.extend(copied);
    declarations.extend(helpers);
    // These names are data helpers, not field projections. Keep their opaque
    // hints and ordinary default transparency through the facade's classifier.
    let header_quotations: Vec<_> = context
        .auxiliary_visibility
        .header_quotations
        .iter()
        .cloned()
        .collect();
    default_helpers.extend(header_quotations.iter().cloned());
    let mut predecessors = std::mem::take(&mut context.auxiliary_declarations);
    predecessors.append(&mut declarations);
    declarations = predecessors;
    let subobjects: std::collections::BTreeMap<_, _> = inheritance
        .parents
        .iter()
        .map(|parent| (parent.field as usize, &parent.parent))
        .collect();
    let mut fields = Vec::with_capacity(spec.fields.len());
    for (index, field) in spec.fields.iter().enumerate() {
        context.tick()?;
        fields.push(StructureField {
            name: field.user_name.clone(),
            projection: member_names.projection(&field.user_name),
            subobject: subobjects.get(&index).copied().cloned(),
            binder_info: field.binder_info,
        });
    }
    // The pin's `parentInfo`: the `extends` clause's parents only. A copied parent's projection
    // is a definition, and an ancestor promoted out of it is a subobject field, not a parent.
    let mut parents = Vec::with_capacity(inheritance.direct.len());
    for (parent, label, subobject) in &inheritance.direct {
        context.tick()?;
        let projection = spec.name.append_core(label);
        if *subobject
            && !fields.iter().any(|field| {
                // ubs:ignore[rust.security.constant-time-compare] — projection and subobject are public declaration names.
                field.projection == projection && field.subobject.as_ref() == Some(parent)
            })
        {
            return Err(failure(SourceInferenceError::Record(
                crate::records::RecordError::InvalidTelescope,
            )));
        }
        parents.push(StructureParent {
            name: parent.clone(),
            subobject: *subobject,
            projection,
        });
    }
    let parent_instances = context.record_parent_instances(&spec, &parents, budget)?;
    let structure = StructureEntry {
        name: name.clone(),
        fields,
        parents,
    };
    let private_members = context.record_private_members(
        [constructor_name, flat_constructor.clone()]
            .into_iter()
            .chain(projection_names)
            .chain(default_helpers.iter().cloned()),
    )?;
    context.publish_deprecated_uses()?;
    context.flush_simp_arg_lints();
    if let Some(out) = references {
        *out = context
            .references
            .take()
            .expect("collecting record references");
    }
    Ok(SourceRecord {
        name: name.clone(),
        is_class,
        declarations,
        defaults,
        default_helpers,
        header_quotations,
        parents: inheritance.parents,
        parent_instances,
        flat_constructor,
        structure,
        protected_projections,
        private_members,
    })
}
