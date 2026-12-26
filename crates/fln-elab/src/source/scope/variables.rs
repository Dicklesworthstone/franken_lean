//! Checked, lexical section parameters. Their types are checked at the variable
//! command, with natural inference holes retained for each declaration to solve.
//! The pin keeps the command's syntax and elaborates it again in each
//! declaration, so a later `open` or declaration can change what its names mean:
//! a declaration using a variable whose binder would now elaborate differently is
//! refused, never checked against the earlier reading.
//! They become ordinary Pi/lambda binders; no section state reaches admission.
use super::*;
use std::collections::{HashMap, HashSet};

pub const MAX_SECTION_VARIABLES: usize = 4096;

/// A variable command's open inference state is a template, never the mutable
/// state of a later declaration. In particular, `variable (x : _)` may give `x`
/// a different type in each declaration, as `runTermElabM` does at the pin.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Inference {
    mvars: crate::mvar::MetavarStore,
    universes: crate::universe::UniverseStore,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SectionVariables {
    locals: LocalContext,
    next: u64,
    /// Quotation captures name a declaration, not its spelling or a reusable
    /// elaboration-local FVar. Only written binders receive these identities.
    captures: Vec<(Name, FVarId)>,
    /// A file's supply survives `end`, even though the captures do not.
    next_capture: u64,
    levels: Vec<Name>,
    included: HashSet<FVarId>,
    omitted: HashSet<FVarId>,
    /// Each `variable` command's binders, with the number of section locals after it. The pin
    /// keeps this syntax (`varDecls`) and elaborates it again in every declaration.
    commands: Vec<(Syntax, usize)>,
    inference: Option<Inference>,
}

impl SectionVariables {
    /// The allocator survives lexical scope exits, but is not an active scope
    /// effect. In particular it must not disable ordinary declaration batches
    /// after `end`. Keep full state equality available for replay checks.
    pub(super) fn same_scope(&self, other: &Self) -> bool {
        let Self {
            locals,
            next,
            captures,
            next_capture: _,
            levels,
            included,
            omitted,
            commands,
            inference,
        } = self;
        locals == &other.locals
            && next == &other.next
            && captures == &other.captures
            && levels == &other.levels
            && included == &other.included
            && omitted == &other.omitted
            && commands == &other.commands
            && inference == &other.inference
    }

    pub fn len(&self) -> usize {
        self.locals.len()
    }

    pub fn is_empty(&self) -> bool {
        self.locals.is_empty()
    }

    /// Every section variable in declaration order, as a term elaborated in this scope may
    /// name it; a later one with an earlier one's name shadows it.
    pub fn declared(&self) -> &[LocalDecl] {
        self.locals.decls()
    }

    /// The pin's `resolveSectionVariable`: resolve the longest local prefix,
    /// preserving macro scopes on that prefix and structural field components.
    pub fn quotation_capture(&self, name: &Name) -> Option<(Name, Vec<String>)> {
        if is_root_qualified(name) {
            return None;
        }
        let view = fln_syntax::hygiene::extract_macro_scopes(name).ok()?;
        let mut prefix = view.name.clone();
        let mut fields = Vec::new();
        while let LeafView::Str(field) = prefix.leaf_view() {
            let scoped = fln_syntax::hygiene::MacroScopesView {
                name: prefix.clone(),
                ..view.clone()
            }
            .review();
            if let Some(local) = self.locals.find_by_user_name(&scoped)
                && let Some((identity, _)) = self.captures.iter().find(|(_, id)| id == &local.id)
            {
                fields.reverse();
                return Some((identity.clone(), fields));
            }
            fields.push(field.to_owned());
            prefix = prefix.parent();
        }
        None
    }

    /// Restore lexical variables without reusing identities allocated inside
    /// the scope being left. The supply is deterministic and file-local.
    pub fn retain_capture_supply(&mut self, newer: &Self) {
        self.next_capture = self.next_capture.max(newer.next_capture);
    }

    /// Imported quotation metadata may contain expired captures from an
    /// earlier check of this module. Reserve their supply without reviving
    /// their locals, so resuming an engine cannot accidentally capture them.
    pub fn reserve_capture_identity(&mut self, identity: &Name) -> Result<(), ScopeError> {
        if !identity.has_macro_scopes() {
            return Ok(());
        }
        let view = fln_syntax::hygiene::extract_macro_scopes(identity)
            .map_err(|_| ScopeError::InvalidName)?;
        if matches!(view.context.leaf_view(), LeafView::Str("_fln_section_vars")) {
            self.next_capture = self
                .next_capture
                .max(view.scopes.into_iter().max().unwrap_or(0));
        }
        Ok(())
    }

    pub(in crate::source) fn captured_id(&self, identity: &Name) -> Option<&FVarId> {
        self.captures
            .iter()
            .find_map(|(name, id)| (name == identity).then_some(id))
    }

    pub(in crate::source) fn is_capture_identity(identity: &Name) -> bool {
        fln_syntax::hygiene::extract_macro_scopes(identity).is_ok_and(|view| {
            matches!(view.context.leaf_view(), LeafView::Str("_fln_section_vars"))
        })
    }

    /// Selection refers to declared identities, not namespace lookup or future
    /// binders. Resolve the entire command before changing either set.
    pub fn select(&mut self, names: &[Name], include: bool) -> Result<(), ScopeError> {
        if names.len() > MAX_SECTION_VARIABLES {
            return Err(ScopeError::VariableSelectionLimit);
        }
        let mut by_name: HashMap<&Name, Vec<&FVarId>> = HashMap::new();
        for local in self.locals.decls() {
            by_name.entry(&local.user_name).or_default().push(&local.id);
        }
        let mut selected = HashSet::new();
        for name in names {
            let ids = by_name
                .get(name)
                .ok_or_else(|| ScopeError::UnknownVariable(name.clone()))?;
            // Unlike term lookup and binder updates, the pin's `elabInclude`
            // uses `findIdx?` over declarations in source order. `elabOmit`
            // walks every local, so it omits every occurrence of a name.
            if include {
                selected.insert((*ids[0]).clone());
            } else {
                selected.extend(ids.iter().map(|id| (*id).clone()));
            }
        }
        for id in selected {
            if include {
                self.omitted.remove(&id);
                self.included.insert(id);
            } else {
                self.included.remove(&id);
                self.omitted.insert(id);
            }
        }
        Ok(())
    }

    pub(in crate::source) fn locals(&self) -> &LocalContext {
        &self.locals
    }

    pub(in crate::source) fn next(&self) -> u64 {
        self.next
    }

    pub(in crate::source) fn levels(&self) -> &[Name] {
        &self.levels
    }

    pub(in crate::source) fn restore_inference(&self, txn: &mut ElabTxn) {
        if let Some(inference) = &self.inference {
            txn.mvars = inference.mvars.clone();
            txn.universes = inference.universes.clone();
        }
    }
}

/// A stored bracketed binder, before optional-parameter expansion. Annotation
/// updates rewrite this syntax too: declarations replay it in their own scope.
struct VariableBinder<'a> {
    names: &'a [Syntax],
    type_: Option<&'a Syntax>,
    style: BinderInfo,
    has_default: bool,
}

fn variable_binder(syntax: &Syntax) -> Result<VariableBinder<'_>, NatDefinitionElabError> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return Err(failure(SourceInferenceError::Scope));
    };
    if kind == &parser_kind(&["Term", "instBinder"]) {
        let [open, names, type_, close] = args.as_slice() else {
            return Err(failure(SourceInferenceError::Scope));
        };
        expect_atom(open, "[", "instance binder opener")?;
        expect_atom(close, "]", "instance binder closer")?;
        let names = expect_null_args(names, "optional instance name")?;
        let names = match names {
            [] => names,
            [Syntax::Ident { .. }, colon] => {
                expect_atom(colon, ":", "instance name colon")?;
                &names[..1]
            }
            _ => return Err(failure(SourceInferenceError::Scope)),
        };
        return Ok(VariableBinder {
            names,
            type_: Some(type_),
            style: BinderInfo::InstImplicit,
            has_default: false,
        });
    }
    let (style, open, close, arity) = if kind == &parser_kind(&["Term", "implicitBinder"]) {
        (BinderInfo::Implicit, "{", "}", 4)
    } else if kind == &parser_kind(&["Term", "strictImplicitBinder"]) {
        (BinderInfo::StrictImplicit, "⦃", "⦄", 4)
    } else if kind == &parser_kind(&["Term", "explicitBinder"]) {
        (BinderInfo::Default, "(", ")", 5)
    } else {
        return Err(failure(SourceInferenceError::Scope));
    };
    let parts = expect_node(syntax, kind, arity, "section variable binder")?;
    super::super::binders::expect_delimiter(&parts[0], open, "binder opener")?;
    super::super::binders::expect_delimiter(&parts[arity - 1], close, "binder closer")?;
    let names = expect_null_args(&parts[1], "binder names")?;
    if names.is_empty() {
        return Err(failure(SourceInferenceError::Scope));
    }
    let type_ = match expect_null_args(&parts[2], "binder type")? {
        [] => None,
        [colon, type_] => {
            expect_atom(colon, ":", "binder type ascription")?;
            Some(type_)
        }
        _ => return Err(failure(SourceInferenceError::Scope)),
    };
    Ok(VariableBinder {
        names,
        type_,
        style,
        has_default: arity == 5 && !expect_null_args(&parts[3], "binder default")?.is_empty(),
    })
}

fn rebuilt_binder(name: Syntax, type_: Option<&Syntax>, style: BinderInfo) -> Syntax {
    let atom = |s: &str| Syntax::atom(fln_syntax::source::SourceInfo::None, s);
    let null = |args| Syntax::node(Name::from_components(["null"]), args);
    if style == BinderInfo::InstImplicit {
        return Syntax::node(
            parser_kind(&["Term", "instBinder"]),
            vec![
                atom("["),
                null(vec![name, atom(":")]),
                type_
                    .expect("instance updates require a written type")
                    .clone(),
                atom("]"),
            ],
        );
    }
    let (kind, open, close) = match style {
        BinderInfo::Default => ("explicitBinder", "(", ")"),
        BinderInfo::Implicit => ("implicitBinder", "{", "}"),
        BinderInfo::StrictImplicit => ("strictImplicitBinder", "⦃", "⦄"),
        BinderInfo::InstImplicit => unreachable!("handled above"),
    };
    let mut args = vec![
        atom(open),
        null(vec![name]),
        null(type_.map_or_else(Vec::new, |type_| vec![atom(":"), type_.clone()])),
    ];
    if style == BinderInfo::Default {
        args.push(null(vec![]));
    }
    args.push(atom(close));
    Syntax::node(parser_kind(&["Term", kind]), args)
}

impl Context {
    /// `replaceBinderAnnotation` (vendored Lean/Elab/BuiltinCommand.lean): only
    /// typeless binders update existing variables, and the latest declaration
    /// of a name wins. Unmatched names remain ordinary new binders. Process all
    /// updates before declaring that residue, as the pin's `flatMapM` does.
    fn section_binder_updates(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Syntax, NatDefinitionElabError> {
        let mut variables = self.source_scope.variables.clone();
        let mut locals = self.txn.lctx.decls().to_vec();
        let mut residue = Vec::new();
        for incoming in expect_null_args(syntax, "declaration binders")? {
            self.tick()?;
            let binder = variable_binder(incoming)?;
            let mut names = if binder.style == BinderInfo::InstImplicit
                && binder.names.is_empty()
                && let Some(name @ Syntax::Ident { .. }) = binder.type_
            {
                vec![name.clone()]
            } else if binder.type_.is_none() && !binder.has_default {
                binder.names.to_vec()
            } else {
                residue.push(incoming.clone());
                continue;
            };
            let initial = names.len();
            // Locate the same written occurrence in syntax and in the checked
            // local context. Consume even unselected occurrences so shadowed
            // names never change an older variable's identity or dependencies.
            let mut positions: HashMap<Name, Vec<usize>> = HashMap::new();
            for (index, local) in locals.iter().enumerate() {
                self.tick()?;
                positions
                    .entry(local.user_name.clone())
                    .or_default()
                    .push(index);
            }
            for (command, _) in variables.commands.iter_mut().rev() {
                let mut groups = expect_null_args(command, "stored variable binders")?.to_vec();
                for group_index in (0..groups.len()).rev() {
                    self.tick()?;
                    let old = variable_binder(&groups[group_index])?;
                    let mut replacements = Vec::new();
                    let mut changed = false;
                    for name in old.names.iter().rev() {
                        self.tick()?;
                        let Syntax::Ident { val, .. } = name else {
                            replacements.push(rebuilt_binder(name.clone(), old.type_, old.style));
                            continue;
                        };
                        let position = positions.get_mut(val).and_then(Vec::pop);
                        let selected = names.iter().position(|candidate| {
                            matches!(candidate, Syntax::Ident { val: target, .. } if target == val)
                        });
                        let style = if let Some(selected) = selected {
                            if old.has_default {
                                return Err(error(ScopeError::VariableBinderUpdateWithDefault));
                            }
                            if old.style == binder.style {
                                return Err(error(ScopeError::RedundantVariableBinderUpdate));
                            }
                            let position =
                                position.ok_or_else(|| failure(SourceInferenceError::Scope))?;
                            if binder.style == BinderInfo::InstImplicit {
                                if old.type_.is_none() {
                                    return Err(error(
                                        ScopeError::InstanceBinderUpdateWithoutType(val.clone()),
                                    ));
                                }
                                self.validate_instance_binder(&locals[position].type_)?;
                            }
                            names.remove(selected);
                            locals[position].binder_info = binder.style;
                            changed = true;
                            binder.style
                        } else {
                            old.style
                        };
                        replacements.push(rebuilt_binder(name.clone(), old.type_, style));
                    }
                    if changed {
                        replacements.reverse();
                        groups.splice(group_index..=group_index, replacements);
                    }
                }
                *command = Syntax::node(Name::from_components(["null"]), groups);
            }
            if names.len() == initial {
                residue.push(incoming.clone());
            } else {
                if binder.style == BinderInfo::InstImplicit && !names.is_empty() {
                    return Err(failure(SourceInferenceError::Scope));
                }
                residue.extend(
                    names
                        .into_iter()
                        .map(|name| rebuilt_binder(name, None, binder.style)),
                );
            }
        }
        let mut lctx = LocalContext::new();
        for local in locals {
            lctx.add_param(local.id, local.user_name, local.type_, local.binder_info);
        }
        self.txn.lctx = lctx.clone();
        variables.locals = lctx;
        self.source_scope.variables = variables;
        Ok(Syntax::node(Name::from_components(["null"]), residue))
    }
}

/// Sanity-check the entire telescope, retaining natural type holes for later
/// declarations (`elabVariable`, vendored Lean/Elab/BuiltinCommand.lean). A
/// temporary universally quantified telescope checks those holes without fixing
/// their source meaning. No axiom or other declaration is published.
pub fn declare(
    syntax: &Syntax,
    env: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<SectionVariables, NatDefinitionElabError> {
    elaborate_command(syntax, env, kernel, scope, None)
}

/// Elaborate bracketed selectors in the current section, as in
/// `BuiltinCommand.elabOmit`. A named binder selects by name alone. An
/// anonymous binder matches the type of any section variable, including an
/// ordinary explicit parameter. Each comparison gets its own metavariable state.
pub fn omit(
    syntax: &Syntax,
    env: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<SectionVariables, NatDefinitionElabError> {
    enum Selector {
        Name(Name),
        Type(Expr),
    }
    let parts = expect_node(syntax, &parser_kind(&["Command", "omit"]), 2, "omit")?;
    expect_atom(&parts[0], "omit", "omit keyword")?;
    let entries = expect_null_args(&parts[1], "omit selectors")?;
    if entries.len() > MAX_SECTION_VARIABLES {
        return Err(error(ScopeError::VariableSelectionLimit));
    }
    // Re-elaborate the telescope under the opens and environment at the omit
    // command. The stored capture identities link these locals to their
    // original section binders.
    let mut replay = scope.clone();
    replay.variables = SectionVariables::default();
    for (command, _) in &scope.variables.commands {
        replay.variables =
            elaborate_command(command, env, kernel, &replay, Some(&scope.variables))?;
    }
    let mut context = Context::scoped(env, kernel, &replay)?;
    context.declare_levels(&Syntax::node(Name::from_components(["null"]), vec![]))?;
    context.infer_level_params = true;
    let mut selectors = Vec::with_capacity(entries.len());
    for entry in entries {
        context.tick()?;
        let selector = if let Syntax::Ident { val, .. } = entry {
            Selector::Name(val.clone())
        } else {
            let binder = variable_binder(entry)?;
            if binder.style != BinderInfo::InstImplicit {
                return Err(failure(SourceInferenceError::Scope));
            }
            if let [Syntax::Ident { val, .. }] = binder.names {
                Selector::Name(val.clone())
            } else {
                let ty = binder
                    .type_
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                let term = context.term(ty, None)?;
                context.resolve_instances(true)?;
                context.flush(true)?;
                Selector::Type(context.instantiate(&term.value)?)
            }
        };
        selectors.push(selector);
    }

    let mut used = vec![false; selectors.len()];
    let mut result = scope.variables.clone();
    for local in replay.variables.declared() {
        for (i, selector) in selectors.iter().enumerate() {
            context.tick()?;
            let matched = match selector {
                Selector::Name(name) => *name == local.user_name,
                Selector::Type(ty) => {
                    let mut trial = context.clone();
                    let comparison = trial.coercion_eq(ty, &local.type_);
                    context.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
                    match comparison {
                        Ok(equal) => equal,
                        Err(err) if operators::probe_says_no(&err) => false,
                        Err(err) => return Err(err),
                    }
                }
            };
            if matched {
                if !replay
                    .variables
                    .captures
                    .iter()
                    .any(|(_, id)| id == &local.id)
                {
                    return Err(error(ScopeError::UnknownVariable(local.user_name.clone())));
                }
                result.included.remove(&local.id);
                result.omitted.insert(local.id.clone());
                used[i] = true;
                break;
            }
        }
    }
    if let Some(index) = used.iter().position(|matched| !matched) {
        return Err(error(ScopeError::UnmatchedOmitSelector(index + 1)));
    }
    Ok(result)
}

/// [`declare`]'s elaboration. A capture template marks replay: the telescope
/// need not be kernel-checked again, but each local must agree with the one
/// [`declare`] checked. Reuse its quotation identities while drawing fresh
/// elaboration names exactly as before, so equal elaborations yield equal locals.
fn elaborate_command(
    syntax: &Syntax,
    env: &Environment,
    kernel: Budget,
    scope: &SourceScope,
    capture_template: Option<&SectionVariables>,
) -> Result<SectionVariables, NatDefinitionElabError> {
    let kernel_check = capture_template.is_none();
    let mut context = Context::scoped(env, kernel, scope)?;
    context.declare_levels(&Syntax::node(Name::from_components(["null"]), vec![]))?;
    context.infer_level_params = true;
    let syntax = if kernel_check {
        context.section_binder_updates(syntax)?
    } else {
        // Stored commands already contain only declaration residue, with the
        // latest annotations substituted at their original binder positions.
        syntax.clone()
    };
    // Auto-bound implicits become implicit variables of their own, included where used, as at the
    // pin (`@r : ∀ {α : Sort u_1} (R : α → α → Prop) (x : α), …` after `variable (R : α → α → Prop)`).
    let (autos, written) =
        context.with_auto_bound_implicits(&[], |context| context.bind_parameters(&syntax))?;
    context.refuse_auto_bound_dependencies(&autos, &written)?;
    if context.txn.lctx.len() > MAX_SECTION_VARIABLES {
        return Err(failure(SourceInferenceError::ResourceLimit));
    }
    let mut locals = context.txn.lctx.decls().to_vec();
    // `withSynthesize` settles synthetic obligations, but an omitted binder
    // type is a natural hole. It is not an unresolved declaration obligation.
    context.resolve_instances(true)?;
    context.flush(true)?;
    for local in &mut locals {
        local.type_ = context.instantiate(&local.type_)?;
    }
    // A later binder may determine that an omitted type is a sort without
    // determining its universe. That universe must remain just as local to a
    // declaration: `variable {A}; variable (x : A)` permits `A : Type` in one
    // declaration and `A : Prop` in another.
    let open = locals
        .iter()
        .any(|local| local.type_.has_expr_mvar() || local.type_.has_level_mvar());
    if !open {
        let types: Vec<_> = locals.iter().map(|local| local.type_.clone()).collect();
        context.generalize_declaration_universes(&types)?;
        for local in &mut locals {
            local.type_ = context.instantiate(&local.type_)?;
            context.require_resolved(std::slice::from_ref(&local.type_))?;
        }
    }
    let name = loop {
        let name = context.fresh_name()?;
        if !env.contains(&name) {
            break name;
        }
    };
    if kernel_check {
        context.check_section_telescope(&locals, name)?;
        // The `variable` command's own elaboration, not a declaration's re-reading of it.
        context.publish_deprecated_uses()?;
        context.flush_simp_arg_lints();
    }
    let mut lctx = LocalContext::new();
    for local in locals {
        lctx.add_param(local.id, local.user_name, local.type_, local.binder_info);
    }
    let mut commands = context.source_scope.variables.commands.clone();
    // Even an update-only command consumes the temporary telescope-check name
    // above. Replay its empty residue too, so later variables keep their IDs.
    commands.push((syntax, lctx.len()));
    let mut captures = context.source_scope.variables.captures.clone();
    let mut next_capture = context.source_scope.variables.next_capture;
    let capture_context = Name::str(
        scope
            .source_module
            .clone()
            .unwrap_or_else(|| Name::from_components(["Main"])),
        "_fln_section_vars",
    );
    for local in written {
        context.tick()?;
        let identity = if let Some(template) = capture_template {
            // Replay may expose a changed binder telescope. Preserve only
            // identities with the same checked local; the ordinary replay
            // comparison still rejects a declaration using changed variables.
            let Some((identity, _)) = template.captures.iter().find(|(_, id)| id == &local.id)
            else {
                continue;
            };
            identity.clone()
        } else {
            next_capture = next_capture
                .checked_add(1)
                .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
            fln_syntax::hygiene::add_macro_scope(&capture_context, &local.user_name, next_capture)
                .map_err(|_| failure(SourceInferenceError::Scope))?
        };
        captures.push((identity, local.id));
    }
    Ok(SectionVariables {
        locals: lctx,
        next: context.next,
        captures,
        next_capture,
        levels: std::mem::take(&mut context.level_params),
        included: scope.variables.included.clone(),
        omitted: scope.variables.omitted.clone(),
        commands,
        inference: open.then(|| Inference {
            mvars: context.txn.mvars.clone(),
            universes: context.txn.universes.clone(),
        }),
    })
}

impl Context {
    /// Check an open telescope without choosing values for its holes. The
    /// temporary parameters precede the locals whose types need them; their own
    /// dependencies are visited first. All assignments and generalized
    /// universes belong to the probe, while its work remains charged here.
    fn check_section_telescope(
        &mut self,
        locals: &[LocalDecl],
        name: Name,
    ) -> Result<(), NatDefinitionElabError> {
        let mut probe = self.clone();
        let result = (|| {
            let locals = probe.section_probe_locals(locals)?;
            let types: Vec<_> = locals.iter().map(|local| local.type_.clone()).collect();
            probe.generalize_declaration_universes(&types)?;
            let mut closed = Expr::sort(Level::zero());
            for local in locals.iter().rev() {
                probe.tick()?;
                closed = closed
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                closed = Expr::forall_e(
                    local.user_name.clone(),
                    probe.instantiate(&local.type_)?,
                    closed,
                    local.binder_info,
                );
            }
            probe.require_resolved(std::slice::from_ref(&closed))?;
            let declaration = Declaration::Axiom(fln_env::constants::AxiomVal {
                base: ConstantVal {
                    name,
                    level_params: probe.declaration_levels(std::slice::from_ref(&closed))?,
                    type_: closed,
                },
                is_unsafe: false,
            });
            match check(&probe.txn.env, &declaration, probe.kernel) {
                Outcome::Complete(Verdict::Accepted { .. }) => Ok(()),
                outcome => Err(failure(SourceInferenceError::TypeObligation(Box::new(
                    outcome,
                )))),
            }
        })();
        self.txn.budget = probe.txn.budget;
        result
    }

    fn section_probe_locals(
        &mut self,
        locals: &[LocalDecl],
    ) -> Result<Vec<LocalDecl>, NatDefinitionElabError> {
        enum Task {
            Local(LocalDecl),
            Expression(Expr),
            Hole(MVarId),
        }
        let mut tasks = Vec::new();
        for local in locals.iter().rev() {
            tasks.push(Task::Local(local.clone()));
            tasks.push(Task::Expression(local.type_.clone()));
        }
        let mut result = Vec::new();
        let mut visiting = HashSet::new();
        while let Some(task) = tasks.pop() {
            self.tick()?;
            match task {
                Task::Local(mut local) => {
                    local.type_ = self.instantiate(&local.type_)?;
                    result.push(local);
                }
                Task::Hole(id) => {
                    let declaration = self
                        .txn
                        .mvars
                        .get_decl(&id)
                        .cloned()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let domain = self.instantiate(&declaration.type_)?;
                    let name = self.fresh_name()?;
                    let local = LocalDecl {
                        id: FVarId(name.clone()),
                        user_name: name,
                        type_: domain,
                        value: None,
                        binder_info: BinderInfo::Default,
                        index: result.len(),
                    };
                    self.txn
                        .mvars
                        .assign(
                            id.clone(),
                            Expr::fvar(local.id.clone()),
                            AssignmentJustification::SyntheticHole,
                        )
                        .map_err(|_| failure(SourceInferenceError::Scope))?;
                    visiting.remove(&id);
                    result.push(local);
                }
                Task::Expression(expression) => {
                    let expression = self.instantiate(&expression)?;
                    if !expression.has_expr_mvar() {
                        continue;
                    }
                    match expression.node() {
                        ExprNode::MVar { id } => {
                            let declaration = self
                                .txn
                                .mvars
                                .get_decl(id)
                                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                            if declaration.kind != MetavarKind::Natural
                                || declaration.delayed.is_some()
                                || !visiting.insert(id.clone())
                            {
                                return Err(failure(SourceInferenceError::UnresolvedHoles {
                                    count: 1,
                                }));
                            }
                            tasks.push(Task::Hole(id.clone()));
                            tasks.push(Task::Expression(declaration.type_.clone()));
                        }
                        ExprNode::App { f, a } => {
                            tasks
                                .extend([Task::Expression(a.clone()), Task::Expression(f.clone())]);
                        }
                        ExprNode::Lam {
                            binder_type, body, ..
                        }
                        | ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            tasks.extend([
                                Task::Expression(body.clone()),
                                Task::Expression(binder_type.clone()),
                            ]);
                        }
                        ExprNode::LetE {
                            type_, value, body, ..
                        } => {
                            tasks.extend([
                                Task::Expression(body.clone()),
                                Task::Expression(value.clone()),
                                Task::Expression(type_.clone()),
                            ]);
                        }
                        ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                            tasks.push(Task::Expression(expr.clone()));
                        }
                        _ => {}
                    }
                }
            }
        }
        Ok(result)
    }

    /// Metered DAG traversal, including annotation and let domains. This must
    /// inspect instantiated terms so dictionary/unification assignments cannot
    /// hide a dependency from generalization or theorem-header filtering.
    fn section_dependencies(
        &mut self,
        roots: &[Expr],
    ) -> Result<HashSet<FVarId>, NatDefinitionElabError> {
        let mut pending = Vec::new();
        for root in roots {
            pending.push(self.instantiate(root)?);
        }
        let mut seen = HashSet::new();
        let mut used = HashSet::new();
        while let Some(expr) = pending.pop() {
            self.tick()?;
            if !seen.insert(expr.allocation_identity()) {
                continue;
            }
            match expr.node() {
                ExprNode::FVar { id } => {
                    used.insert(id.clone());
                }
                ExprNode::App { f, a } => pending.extend([f.clone(), a.clone()]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    pending.extend([binder_type.clone(), body.clone()]);
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => pending.extend([type_.clone(), value.clone(), body.clone()]),
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    pending.push(expr.clone())
                }
                _ => {}
            }
        }
        Ok(used)
    }

    /// Dependencies close in reverse declaration order; instance parameters are
    /// then included only when every variable in their type is already included.
    /// The theorem caller runs this before elaborating the proof and removes all
    /// other section locals, so a proof cannot silently strengthen its statement.
    pub(in crate::source) fn section_parameters(
        &mut self,
        roots: &[Expr],
        include_instances: bool,
    ) -> Result<Vec<LocalDecl>, NatDefinitionElabError> {
        let locals = self.source_scope.variables.locals.decls().to_vec();
        let mut used = self.section_dependencies(roots)?;
        if include_instances {
            used.extend(self.source_scope.variables.included.iter().cloned());
        }
        for local in locals.iter().rev() {
            self.tick()?;
            if used.contains(&local.id) {
                used.extend(self.section_dependencies(std::slice::from_ref(&local.type_))?);
            }
        }
        if include_instances {
            // Omitting a signature dependency is an error, not permission to
            // alter the theorem's type or to leave a dangling free variable.
            for local in &locals {
                self.tick()?;
                if used.contains(&local.id)
                    && self.source_scope.variables.omitted.contains(&local.id)
                {
                    return Err(error(ScopeError::OmittedVariable(local.user_name.clone())));
                }
            }
            for local in &locals {
                self.tick()?;
                if local.binder_info == BinderInfo::InstImplicit
                    && !self.source_scope.variables.omitted.contains(&local.id)
                    && self
                        .section_dependencies(std::slice::from_ref(&local.type_))?
                        .iter()
                        .all(|id| used.contains(id))
                {
                    used.insert(local.id.clone());
                }
            }
        }
        let selected: Vec<LocalDecl> = locals
            .into_iter()
            .filter(|local| used.contains(&local.id))
            .collect();
        if !selected.is_empty() {
            let selected_ids: HashSet<&FVarId> = selected.iter().map(|local| &local.id).collect();
            let through = self
                .source_scope
                .variables
                .locals
                .decls()
                .iter()
                .rposition(|local| selected_ids.contains(&local.id))
                .map_or(0, |position| position + 1);
            let changed = self.reinterpreted_section_variables(through)?;
            if let Some(local) = selected.iter().find(|local| changed.contains(&local.id)) {
                return Err(error(ScopeError::ReinterpretedVariable(
                    local.user_name.clone(),
                )));
            }
        }
        if let Some(group) = self.partial.as_mut().and_then(|state| state.group.as_mut()) {
            group.captures = selected.clone();
        }
        Ok(selected)
    }

    /// The section variables whose binders elaborate differently in this declaration's scope
    /// and environment than they did at their `variable` commands. The pin elaborates the
    /// commands' syntax again in every declaration (`Lean.Elab.Command.runTermElabM` over
    /// `varDecls`), so after `open Second` an earlier `Carrier` may name `Second.Carrier`, or
    /// be ambiguous. The commands are elaborated again here, in order, and each local compared
    /// with the one first checked; a command that no longer elaborates leaves its locals and
    /// every later one unconfirmed. Replay all commands: a later binder can constrain an earlier
    /// omitted type even when the declaration captures only that earlier variable. Only the
    /// first `through` locals are compared.
    fn reinterpreted_section_variables(
        &mut self,
        through: usize,
    ) -> Result<HashSet<FVarId>, NatDefinitionElabError> {
        let stored = self.source_scope.variables.clone();
        let mut scope = self.source_scope.clone();
        scope.variables = SectionVariables::default();
        for (syntax, _) in &stored.commands {
            self.tick()?;
            if let Ok(variables) =
                elaborate_command(syntax, &self.txn.env, self.kernel, &scope, Some(&stored))
            {
                scope.variables = variables;
                continue;
            }
            // The pin elaborates binders one group at a time: a later group that no longer
            // elaborates leaves the earlier ones as they are. Keep the longest prefix that does.
            if let Syntax::Node { kind, args, .. } = syntax {
                for end in (1..args.len()).rev() {
                    self.tick()?;
                    let prefix = Syntax::node(kind.clone(), args[..end].to_vec());
                    if let Ok(variables) = elaborate_command(
                        &prefix,
                        &self.txn.env,
                        self.kernel,
                        &scope,
                        Some(&stored),
                    ) {
                        scope.variables = variables;
                        break;
                    }
                }
            }
            break;
        }
        let renewed = scope.variables.locals.decls();
        let mut changed = HashSet::new();
        for (position, local) in stored.locals.decls().iter().enumerate().take(through) {
            self.tick()?;
            let same = renewed.get(position).is_some_and(|again| {
                again.id == local.id
                    && again.user_name == local.user_name
                    && again.type_ == local.type_
                    && again.binder_info == local.binder_info
            });
            if !same {
                changed.insert(local.id.clone());
            }
        }
        Ok(changed)
    }

    pub(in crate::source) fn restrict_section_locals(&mut self, selected: &[LocalDecl]) {
        let all: HashSet<_> = self
            .source_scope
            .variables
            .locals
            .decls()
            .iter()
            .map(|local| &local.id)
            .collect();
        let keep: HashSet<_> = selected.iter().map(|local| &local.id).collect();
        let mut lctx = LocalContext::new();
        for local in self.txn.lctx.decls() {
            if !all.contains(&local.id) || keep.contains(&local.id) {
                lctx.add_param(
                    local.id.clone(),
                    local.user_name.clone(),
                    local.type_.clone(),
                    local.binder_info,
                );
            }
        }
        self.txn.lctx = lctx;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn expired_capture_supply_does_not_leave_an_active_source_scope() {
        let identity = fln_syntax::hygiene::add_macro_scope(
            &Name::from_components(["Main", "_fln_section_vars"]),
            &Name::from_components(["x"]),
            12,
        )
        .unwrap();
        let mut scope = SourceScope::default();
        scope.variables.reserve_capture_identity(&identity).unwrap();
        assert_eq!(scope, SourceScope::default());
        // Scope equality must not actually reset the supply or make the
        // expired identity resolve to a local.
        assert_eq!(scope.variables.next_capture, 12);
        assert!(scope.variables.captured_id(&identity).is_none());
        assert_ne!(scope.variables, SectionVariables::default());
    }

    #[test]
    fn selection_is_atomic_bounded_and_idempotent() {
        let name = Name::from_components(["h"]);
        let id = FVarId(Name::from_components(["section", "h"]));
        let mut vars = SectionVariables::default();
        vars.locals.add_param(
            id.clone(),
            name.clone(),
            Expr::sort(Level::zero()),
            BinderInfo::Default,
        );
        vars.select(std::slice::from_ref(&name), true).unwrap();
        let before = vars.clone();
        assert!(
            vars.select(&[name.clone(), Name::from_components(["missing"])], false)
                .is_err()
        );
        assert_eq!(vars, before);
        assert!(
            vars.select(&vec![name.clone(); MAX_SECTION_VARIABLES + 1], false)
                .is_err()
        );
        assert_eq!(vars, before);
        vars.select(&[name.clone(), name.clone()], true).unwrap();
        assert_eq!(vars, before);
        vars.select(std::slice::from_ref(&name), false).unwrap();
        assert!(vars.omitted.contains(&id));
        assert!(vars.included.is_empty());
        vars.select(&[name], true).unwrap();
        assert_eq!(vars, before);
    }

    #[test]
    fn include_selects_the_first_occurrence_and_omit_selects_all_occurrences() {
        let name = Name::from_components(["h"]);
        let first = FVarId(Name::from_components(["section", "first"]));
        let last = FVarId(Name::from_components(["section", "last"]));
        let mut vars = SectionVariables::default();
        for id in [&first, &last] {
            vars.locals.add_param(
                id.clone(),
                name.clone(),
                Expr::sort(Level::zero()),
                BinderInfo::Default,
            );
        }
        vars.select(std::slice::from_ref(&name), true).unwrap();
        assert_eq!(vars.included, HashSet::from([first.clone()]));
        vars.select(std::slice::from_ref(&name), false).unwrap();
        assert_eq!(vars.omitted, HashSet::from([first.clone(), last.clone()]));
        assert!(vars.included.is_empty());
        vars.select(&[name], true).unwrap();
        assert_eq!(vars.included, HashSet::from([first]));
        assert_eq!(vars.omitted, HashSet::from([last]));
    }
}
