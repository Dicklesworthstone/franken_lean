//! Named record construction. Field names select constructor arguments, never
//! independent declarations or trusted projections. Elaboration follows the
//! constructor telescope so later field types see the actual earlier values.
use super::*;
use crate::records::RecordBudget;
use crate::records::imported::ImportedStructures;
use crate::records::inheritance::{RecordParents, direct_fields};
use fln_core::name::LeafView;
use fln_env::constants::ConstantInfo;
use std::collections::{HashMap, HashSet};

mod imported;

#[cfg(test)]
mod expected_tests;
#[cfg(test)]
mod lookup_tests;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecordTermError {
    ExpectedRecordType,
    UnknownField(Name),
    DuplicateField(Name),
    MissingField(Name),
    /// A field with no value whose label is not one identifier: `{1}`, `{a.1}`.
    FieldAbbreviation,
    /// `e.i` with `i` past the structure's field count (`fields` of them).
    ProjectionIndex {
        index: u64,
        fields: usize,
    },
    /// `e.i` on a type that is not a one-constructor inductive.
    ProjectionNotStructure,
    /// A numeric projection would extract data from a proof.
    ProjectionNonPropFromProp,
}
impl std::fmt::Display for RecordTermError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ExpectedRecordType => f.write_str(
                "record construction requires a known structure type",
            ),
            Self::UnknownField(name) => {
                write!(f, "unknown record field {}", name.to_display_string())
            }
            Self::DuplicateField(name) => {
                write!(f, "duplicate record field {}", name.to_display_string())
            }
            Self::MissingField(name) => {
                write!(f, "missing record field {}", name.to_display_string())
            }
            // The pin's message (`expandStructInstField`, `Lean/Elab/StructInst.lean`).
            Self::FieldAbbreviation => f.write_str(
                "unsupported structure instance field abbreviation, expecting identifier",
            ),
            // The pin's messages' first lines (`Lean/Elab/App.lean`, `resolveLValAux`).
            Self::ProjectionIndex { index, fields } => write!(
                f,
                "Invalid projection: Index `{index}` is invalid for this structure; it must be between 1 and {fields}"
            ),
            Self::ProjectionNonPropFromProp => f.write_str(
                "Invalid projection: Cannot project a value of non-propositional type from a proof",
            ),
            Self::ProjectionNotStructure => f.write_str(
                "Invalid projection: Projections extract constructor fields for one-constructor inductive types.",
            ),
        }
    }
}
fn error(reason: RecordTermError) -> NatDefinitionElabError {
    failure(SourceInferenceError::RecordTerm(reason))
}

pub(super) struct RecordParts<'a> {
    fields: Vec<(Name, &'a Syntax)>,
    pub(super) annotation: Option<&'a Syntax>,
    pub(super) sources: Vec<&'a Syntax>,
    ellipsis: bool,
}

impl RecordParts<'_> {
    /// Written `{}`: no field, source, annotation or ellipsis.
    pub(super) fn is_empty_braces(&self) -> bool {
        self.fields.is_empty()
            && self.sources.is_empty()
            && self.annotation.is_none()
            && !self.ellipsis
    }
}

/// The pin's `choice` between the two readings of `{}`: the empty structure instance and
/// `notation "{" "}" => EmptyCollection.emptyCollection` (`Init/Core.lean:578`). The structure
/// reading runs first. `∅` is read only after definite evidence that no structure instance is
/// possible, so a reading this elaborator merely cannot decide is never replaced by the other.
pub(super) struct EmptyBraces {
    context: Box<Context>,
    expected: Expr,
    structure: Option<Box<NatDefinitionElabError>>,
    pub(super) tasks: usize,
    pub(super) values: usize,
}

impl EmptyBraces {
    /// Undo the failed reading, keeping the budget it spent.
    pub(super) fn restore(&self, context: &mut Context) {
        let spent = context.txn.budget.heartbeats_consumed;
        *context = (*self.context).clone();
        context.txn.budget.heartbeats_consumed = spent;
    }

    /// Whether `problem` is definite evidence against the structure reading: the known type is
    /// not a structure, or it has a field with neither a value nor a default.
    pub(super) fn rules_out_structure(&self, problem: &NatDefinitionElabError) -> bool {
        self.structure.is_none()
            && matches!(
                problem,
                NatDefinitionElabError::Inference(SourceInferenceError::RecordTerm(
                    RecordTermError::ExpectedRecordType | RecordTermError::MissingField(_),
                ))
            )
    }

    /// The expected type to read `∅` at, or the error that ends the choice.
    pub(super) fn next_reading(
        &mut self,
        problem: NatDefinitionElabError,
    ) -> Result<Expr, NatDefinitionElabError> {
        if self.rules_out_structure(&problem) {
            self.structure = Some(Box::new(problem));
            return Ok(self.expected.clone());
        }
        Err(match self.structure.take() {
            Some(structure) => failure(SourceInferenceError::EmptyBraces(
                Box::new(problem),
                structure,
            )),
            None => problem,
        })
    }
}

/// `∅` as the parser builds it, for the second reading of `{}`.
pub(super) fn empty_collection_notation() -> &'static Syntax {
    static NOTATION: std::sync::OnceLock<Syntax> = std::sync::OnceLock::new();
    NOTATION.get_or_init(|| {
        Syntax::node(
            Name::from_components(["term∅"]),
            vec![Syntax::atom(fln_syntax::source::SourceInfo::None, "∅")],
        )
    })
}

/// Keep nested assignments as paths until their expected record type is known.
/// A group owns only its remaining paths, not a recursive syntax/tree value.
enum RecordField<'a> {
    Value(&'a Syntax),
    Nested(Vec<(Name, &'a Syntax)>),
}

pub(super) struct RecordBuild<'a> {
    // Parent subobjects use heap continuations, never recursive elaboration.
    frames: Vec<RecordFrame<'a>>,
    imported: Option<imported::ImportedRecord<'a>>,
    // Written `{}`: no field, source or annotation ([`Context::empty_braces_ambiguous`]).
    empty_braces: bool,
}

impl RecordBuild<'_> {
    /// Whether the record was written `{}`, which the pin also reads as `∅`.
    pub(super) fn empty_braces(&self) -> bool {
        self.empty_braces
    }
}
struct RecordFrame<'a> {
    parents: HashMap<Name, Vec<Name>>,
    return_codomain: Option<Expr>,
    fields: HashMap<Name, RecordField<'a>>,
    constructor: Typed,
    remaining: u32,
    expected: Expr,
    sources: Vec<Typed>,
    source_bindings: Vec<LocalDecl>,
    saved_lctx: LocalContext,
    ellipsis: bool,
    defaults: Vec<Option<Name>>,
    levels: Vec<Level>,
    auto_parameters: Vec<optional::AutoParameter>,
}
pub(super) enum RecordTarget {
    Constructor(Expr),
    Imported(usize),
}

pub(super) enum RecordStep<'a> {
    Field {
        syntax: &'a Syntax,
        domain: Expr,
        target: RecordTarget,
    },
    Copy {
        value: Typed,
        target: RecordTarget,
    },
    Nested {
        parts: RecordParts<'a>,
        domain: Expr,
        sources: Vec<Typed>,
        target: RecordTarget,
    },
    Complete(Typed),
    Continue,
}

pub(super) enum FieldResolution {
    Value(Typed),
    Method {
        function: Typed,
        receiver: Typed,
        base: Name,
    },
    /// Lookup must wait for the receiver's carrier. The owning application
    /// retains its arguments until that carrier determines the method telescope.
    Blocked {
        receiver: Typed,
        path: Name,
        at: Option<Syntax>,
    },
}

/// Resume an already elaborated receiver on the ordinary term worklist. Syntax
/// arguments keep their original lexical context and expected-type inference.
pub(super) struct FieldApplication<'a> {
    pub(super) receiver: Typed,
    pub(super) path: Name,
    pub(super) arguments: &'a [Syntax],
    pub(super) explicit: bool,
    pub(super) finish: bool,
}

#[derive(Clone)]
struct DeferredFieldApplication {
    arguments: Vec<Syntax>,
    explicit: bool,
    finish: bool,
}

#[derive(Clone)]
enum PostponedFieldKind {
    Receiver {
        receiver: Typed,
        path: Name,
        at: Option<Syntax>,
        application: Option<DeferredFieldApplication>,
    },
    ExpectedNotation {
        syntax: Syntax,
        finish: bool,
        problem: NatDefinitionElabError,
    },
}

/// A field application's receiver and its field path, with the syntax the path is spelled at
/// the end of (the field, or the whole dotted identifier), where a deprecated method is reported.
pub(super) enum FieldReceiver<'a> {
    Syntax(&'a Syntax, Name, &'a Syntax),
    Elaborated(Typed, Name, &'a Syntax),
}

/// A field whose receiver or expected carrier will be determined by later
/// source constraints. Both the value and its result type explicitly apply their
/// captured parameters. The type hole excludes lexical lets, so an unrelated
/// let cannot add a cyclic type dependency. The value hole also captures let
/// slots, preserving their strict initialization and shared runtime objects.
/// Closing a lambda cannot hide a free variable in a later assignment.
#[derive(Clone)]
pub(super) struct PostponedField {
    id: MVarId,
    expected: Expr,
    kind: PostponedFieldKind,
    locals: Vec<LocalDecl>,
    lctx: LocalContext,
    options: KVMap,
    scope: SourceScope,
    /// Nested local functions belong to the source occurrence's enclosing
    /// helper and compiler row, even after that scope has finished elaborating.
    local_parent: Option<Name>,
    matrix_row: Option<Name>,
    local_self: Option<FVarId>,
    /// An ordinary local candidate suspends its outer recursion. Preserve
    /// that explicit `None` too, rather than replay in the caller's mode.
    local_recursion: Option<(Option<recursion::Recursion>, Vec<recursion::Recursion>)>,
    /// A selected structural self is not an ordinary closure parameter. Its
    /// original branch still governs checked recursive calls during replay.
    recursion: Option<(recursion::Recursion, Vec<recursion::Recursion>)>,
    /// Replay syntax once. Later inference may settle holes in this term, but
    /// must not repeat a tactic or create another set of synthetic obligations.
    replayed: Option<Typed>,
}

/// Field methods are syntax sugar for a checked lambda. A field's result
/// annotation belongs inside that lambda, where its binders are in scope.
pub(super) fn is_field_notation(syntax: &Syntax) -> bool {
    let Syntax::Node { kind, args, .. } = syntax else {
        return false;
    };
    if kind != &parser_kind(&["Term", "structInstField"]) {
        return false;
    }
    let Some(Syntax::Node { args: payload, .. }) = args.get(1) else {
        return false;
    };
    if payload
        .iter()
        .take(2)
        .any(|syntax| matches!(syntax, Syntax::Node { args, .. } if !args.is_empty()))
    {
        return true;
    }
    matches!(
        payload.get(2),
        Some(Syntax::Node { kind, args, .. })
            if kind == &parser_kind(&["Term", "structInstFieldDef"])
                && matches!(args.get(1), Some(Syntax::Node { args, .. }) if !args.is_empty())
    )
}

fn owned_args(mut syntax: Syntax) -> Result<Vec<Syntax>, NatDefinitionElabError> {
    match &mut syntax {
        Syntax::Node { args, .. } => Ok(std::mem::take(args)),
        _ => Err(failure(SourceInferenceError::Scope)),
    }
}

impl Context {
    /// A match cannot audit constructor patterns against a field's unresolved
    /// result before the receiver determines which projection it denotes.
    /// Report the actual receiver blocker so an enclosing inference checkpoint
    /// can resume the whole source value in its original scope.
    pub(super) fn postponed_field_type_blocker(
        &mut self,
        type_: &Expr,
    ) -> Result<Option<MVarId>, NatDefinitionElabError> {
        if self.application_type_unavailable(type_)?.is_none() {
            return Ok(None);
        }
        let type_ = self.instantiate(type_)?;
        let fields: Vec<_> = self
            .postponed_fields
            .iter()
            .filter_map(|field| match &field.kind {
                PostponedFieldKind::Receiver { receiver, .. } => {
                    Some((field.expected.clone(), receiver.type_.clone()))
                }
                PostponedFieldKind::ExpectedNotation { .. } => None,
            })
            .collect();
        for (expected, receiver) in fields {
            self.tick()?;
            if self.instantiate(&expected)? == type_
                && let Some(blocker) = self.application_type_unavailable(&receiver)?
            {
                return Ok(Some(blocker));
            }
        }
        Ok(None)
    }

    /// The whole application is synthetic, not just its unresolved field head.
    /// Its arguments cannot be checked before lookup supplies their telescope.
    pub(super) fn postpone_field_application(
        &mut self,
        receiver: Typed,
        path: &Name,
        at: &Syntax,
        arguments: &[Syntax],
        explicit: bool,
        finish: bool,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.postpone_field(
            receiver,
            path,
            Some(at),
            Some(DeferredFieldApplication {
                arguments: arguments.to_vec(),
                explicit,
                finish,
            }),
        )
    }

    fn postpone_field(
        &mut self,
        receiver: Typed,
        path: &Name,
        at: Option<&Syntax>,
        application: Option<DeferredFieldApplication>,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.postpone_field_kind(
            PostponedFieldKind::Receiver {
                receiver,
                path: path.clone(),
                at: at.cloned(),
                application,
            },
            None,
        )
    }

    /// `.ctor` waits for its expected carrier at the pin, including when no
    /// expected type was supplied (`resolveDottedIdentFn`). Keep the complete
    /// original application: none of its arguments have been elaborated yet.
    pub(super) fn postpone_expected_notation(
        &mut self,
        syntax: &Syntax,
        expected: Option<&Expr>,
        finish: bool,
        problem: &NatDefinitionElabError,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        if !matches!(
            problem,
            NatDefinitionElabError::Inference(
                SourceInferenceError::DottedIdent(
                    dotted_ident::DottedIdentError::ExpectedTypeUnknown { .. }
                ) | SourceInferenceError::AnonymousCtor(
                    anonymous_ctor::AnonymousCtorError::ExpectedTypeUnknown
                )
            )
        ) || (expected.is_some() && self.notation_type_unavailable(problem, expected)?.is_none())
        {
            return Ok(None);
        }
        let syntax = self.copy_pattern_syntax(syntax)?;
        self.postpone_field_kind(
            PostponedFieldKind::ExpectedNotation {
                syntax,
                finish,
                problem: problem.clone(),
            },
            expected,
        )
        .map(Some)
    }

    fn postpone_field_kind(
        &mut self,
        kind: PostponedFieldKind,
        supplied_expected: Option<&Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        let mut captured = self.txn.lctx.decls().to_vec();
        let local_self = self.local_function_lifting.active_local_self.clone();
        let mut local_recursion = None;
        if let Some(marker) = &local_self {
            // This compiler-issued ordinary let-rec marker was introduced
            // after its result header. Capturing it would make that header
            // depend on itself even when the deferred syntax never reads self.
            // Omission creates a permanent independence obligation below; an
            // actual or aliased recursive use must still be refused on replay.
            captured.retain(|local| &local.id != marker);
            local_recursion = Some((self.recursion.clone(), self.enclosing_recursions.clone()));
        }
        let recursion = self
            .recursion
            .as_ref()
            .filter(|recursion| {
                recursion.selected_primitive() && self.txn.lctx.contains(&recursion.marker)
            })
            .map(|recursion| (recursion.clone(), self.enclosing_recursions.clone()));
        if let Some((recursion, _)) = &recursion {
            // Passing an unused self to this opaque placeholder looks like an
            // escaping recursive value before the continuation can infer the
            // receiver type. Omit it from both telescopes and both argument
            // spines. The full lexical context remains available for replay,
            // whose completed term must discharge the dependency check below.
            captured.retain(|local| local.id != recursion.marker);
        }
        let outer = LocalContext::new();
        // The closed holes below also abstract the types of their parameters.
        // An unresolved receiver type can still capture earlier parameters in
        // its own metavariable context. Eliminate those hidden dependencies
        // before abstraction, or solving that type later would introduce free
        // locals beneath the already closed telescope. Process domains in
        // lexical order so each later domain sees the earlier redirections.
        for index in 0..captured.len() {
            self.tick()?;
            let local = &captured[index];
            let type_ = self.instantiate(&local.type_)?;
            let mut term = Typed {
                value: Expr::fvar(local.id.clone()),
                type_: self.zeta_locals(&type_)?,
            };
            self.capture_bound_metavars(&captured, &outer, &mut term)?;
            captured[index].type_ = term.type_;
        }
        let mut locals = Vec::new();
        let mut type_locals = Vec::new();
        for mut local in captured {
            self.tick()?;
            let type_ = self.instantiate(&local.type_)?;
            local.type_ = self.zeta_locals(&type_)?;
            if !local.is_let() {
                type_locals.push(local.clone());
            }
            locals.push(local);
        }
        let sort = self.type_expected()?;
        let type_type = self.forall_captured(&type_locals, sort)?;
        let type_name = self.fresh_name()?;
        let type_id = MVarId(type_name.clone());
        self.txn.mvars.declare(
            type_id.clone(),
            type_name,
            type_type,
            LocalContext::new(),
            MetavarKind::Natural,
            0,
            None,
        );
        // This hole abstracts its entire lexical scope, just like the holes
        // closed by `capture_bound_metavars`. Applying the local helper can
        // replace its receiver with an earlier captured argument, so the spine
        // need not remain a list of distinct locals. Preserve the scope-argument
        // count so ordinary constant approximation can solve an independent
        // result type without treating that repeated argument as injective.
        self.txn
            .mvars
            .set_scope_args(&type_id, type_locals.len())
            .map_err(|error| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Metavariable(error),
                )))
            })?;
        let mut expected = Expr::mvar(type_id);
        for local in &type_locals {
            self.tick()?;
            expected = Expr::app(expected, Expr::fvar(local.id.clone()));
        }
        if let Some(supplied) = supplied_expected {
            // Keep this equation in the original lexical context. Either side
            // can remain blocked until the continuation constrains the type;
            // an old hole's hidden dependencies are never closed by copying it
            // directly into the new placeholder's telescope.
            self.constrain_type(&expected, supplied)?;
        }
        let type_ = self.forall_captured(&locals, expected.clone())?;
        let name = self.fresh_name()?;
        let id = MVarId(name.clone());
        self.txn.mvars.declare(
            id.clone(),
            name,
            type_,
            LocalContext::new(),
            MetavarKind::SyntheticOpaque,
            0,
            None,
        );
        let mut value = Expr::mvar(id.clone());
        for local in &locals {
            self.tick()?;
            value = Expr::app(value, Expr::fvar(local.id.clone()));
        }
        self.postponed_fields.push(PostponedField {
            id,
            expected: expected.clone(),
            kind,
            locals,
            lctx: self.txn.lctx.clone(),
            options: self.txn.options.clone(),
            scope: self.source_scope.as_ref().clone(),
            local_parent: self.local_function_lifting.parent.clone(),
            matrix_row: self.local_function_lifting.active_matrix_row.clone(),
            local_self,
            local_recursion,
            recursion,
            replayed: None,
        });
        Ok(Typed {
            value,
            type_: expected,
        })
    }

    /// The pin's `resolveLValLoop` postpones field notation while its receiver
    /// type is unknown. Retry at the synthetic-constraint fixed point, in the
    /// original lexical context, after ordinary instance search has propagated
    /// output parameters. An unready receiver never chooses a record by name.
    pub(super) fn resume_postponed_fields(&mut self) -> Result<bool, NatDefinitionElabError> {
        let pending = std::mem::take(&mut self.postponed_fields);
        let mut waiting = Vec::new();
        let mut progressed = false;
        for mut record in pending {
            self.tick()?;
            let saved = std::mem::replace(&mut self.txn.lctx, record.lctx.clone());
            let options = std::mem::replace(&mut self.txn.options, record.options.clone());
            let scope = std::mem::replace(&mut *self.source_scope, record.scope.clone());
            let local_parent = std::mem::replace(
                &mut self.local_function_lifting.parent,
                record.local_parent.clone(),
            );
            let matrix_row = std::mem::replace(
                &mut self.local_function_lifting.active_matrix_row,
                record.matrix_row.clone(),
            );
            let local_self = std::mem::replace(
                &mut self.local_function_lifting.active_local_self,
                record.local_self.clone(),
            );
            let recursion = if let Some((active, enclosing)) = &record.local_recursion {
                Some((
                    std::mem::replace(&mut self.recursion, active.clone()),
                    std::mem::replace(&mut self.enclosing_recursions, enclosing.clone()),
                ))
            } else {
                record.recursion.as_ref().map(|(active, enclosing)| {
                    (
                        self.recursion.replace(active.clone()),
                        std::mem::replace(&mut self.enclosing_recursions, enclosing.clone()),
                    )
                })
            };
            let mut elaborated = false;
            let result = (|| {
                if record.replayed.is_none() {
                    let blocked = match &record.kind {
                        PostponedFieldKind::Receiver { receiver, .. } => {
                            self.application_type_unavailable(&receiver.type_)?
                        }
                        PostponedFieldKind::ExpectedNotation { problem, .. } => {
                            self.notation_type_unavailable(problem, Some(&record.expected))?
                        }
                    };
                    if blocked.is_some() {
                        return Ok(false);
                    }
                }
                let mut term = if let Some(term) = record.replayed.take() {
                    term
                } else {
                    match &record.kind {
                        PostponedFieldKind::Receiver {
                            receiver,
                            path,
                            at,
                            application: Some(application),
                        } => {
                            elaborated = true;
                            let at = at
                                .as_ref()
                                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                            let term = self.term_prepared_with_field(
                                at,
                                Some(record.expected.clone()),
                                Some(FieldApplication {
                                    receiver: receiver.clone(),
                                    path: path.clone(),
                                    arguments: &application.arguments,
                                    explicit: application.explicit,
                                    finish: application.finish,
                                }),
                                true,
                            )?;
                            if !application.finish {
                                // Preserve an unfinished callee's implicit telescope.
                                self.constrain_type(&term.type_, &record.expected)?;
                            }
                            term
                        }
                        PostponedFieldKind::Receiver {
                            receiver,
                            path,
                            at,
                            application: None,
                        } => {
                            let from_ident = matches!(
                                at.as_ref(),
                                Some(Syntax::Ident { val, .. }) if !val.parent().is_anonymous()
                            );
                            let field = self.resolve_field_path(
                                receiver.clone(),
                                path,
                                false,
                                at.as_ref(),
                                from_ident,
                            )?;
                            if matches!(&field, FieldResolution::Blocked { .. }) {
                                return Ok(false);
                            }
                            elaborated = true;
                            self.field_value(field, Some(&record.expected))?
                        }
                        PostponedFieldKind::ExpectedNotation { syntax, finish, .. } => {
                            elaborated = true;
                            let term = self.term_prepared_with_field(
                                syntax,
                                Some(record.expected.clone()),
                                None,
                                *finish,
                            )?;
                            if !finish {
                                self.constrain_type(&term.type_, &record.expected)?;
                            }
                            term
                        }
                    }
                };
                let type_ = self.instantiate(&term.type_)?;
                term.type_ = self.zeta_locals(&type_)?;
                // A replayed application has already used its original
                // finishing policy. In particular, do not insert implicits
                // into an explicit application or an unfinished callee.
                let mut term = if elaborated
                    && matches!(
                        &record.kind,
                        PostponedFieldKind::Receiver {
                            application: None,
                            ..
                        }
                    ) {
                    self.finish_optional_term(term, Some(&record.expected))?
                } else {
                    term
                };
                if let Some((recursion, _)) = &record.recursion
                    && !self.postponed_field_scope_ready(
                        &recursion.marker,
                        &term,
                        &record.expected,
                        &record.locals,
                        &record.lctx,
                    )?
                {
                    // A hole may later become independent of self. Retain the
                    // actual replay and its obligation rather than rejecting
                    // uncertainty or assigning an unchecked closed lambda.
                    record.replayed = Some(term);
                    return Ok(false);
                }
                if let Some(marker) = &record.local_self
                    && !self.postponed_field_scope_ready(
                        marker,
                        &term,
                        &record.expected,
                        &record.locals,
                        &record.lctx,
                    )?
                {
                    record.replayed = Some(term);
                    return Ok(false);
                }
                // Replay can create goals after the original helper's binders
                // closed. Their later solutions still belong inside the field
                // placeholder's closed telescope, just as in finish_telescope.
                term.value = self.instantiate(&term.value)?;
                term.type_ = self.instantiate(&term.type_)?;
                let outer = LocalContext::new();
                self.capture_bound_metavars(&record.locals, &outer, &mut term)?;
                if self.capture_bound_coercions(&record.locals, &outer, &term)? {
                    term.value = self.instantiate(&term.value)?;
                    term.type_ = self.instantiate(&term.type_)?;
                }
                let mut value = term.value;
                for local in record.locals.iter().rev() {
                    self.tick()?;
                    let domain = self.instantiate(&local.type_)?;
                    let domain = self.zeta_locals(&domain)?;
                    value = Expr::lam(
                        local.user_name.clone(),
                        domain,
                        value
                            .abstract_fvar(&local.id, 0)
                            .map_err(|_| failure(SourceInferenceError::Scope))?,
                        local.binder_info,
                    );
                }
                self.txn
                    .assign_mvar(
                        record.id.clone(),
                        value,
                        AssignmentJustification::SyntheticHole,
                    )
                    .map_err(|error| {
                        failure(SourceInferenceError::Unification(Box::new(
                            UnificationError::Metavariable(error),
                        )))
                    })?;
                Ok(true)
            })();
            self.txn.lctx = saved;
            self.txn.options = options;
            *self.source_scope = scope;
            self.local_function_lifting.parent = local_parent;
            self.local_function_lifting.active_matrix_row = matrix_row;
            self.local_function_lifting.active_local_self = local_self;
            if let Some((active, enclosing)) = recursion {
                self.recursion = active;
                self.enclosing_recursions = enclosing;
            }
            if result? {
                progressed = true;
            } else {
                // First replay can introduce instance or coercion work even
                // while its final closure remains pending.
                progressed |= elaborated;
                waiting.push(record);
            }
        }
        self.postponed_fields.extend(waiting);
        Ok(progressed)
    }

    /// Return the outer carrier hole blocking any `PostponedField` referenced
    /// by `exprs`, if one is still unresolved. Used so tactics such as `simpa`
    /// running inside an unannotated argument lambda can suspend that argument
    /// until a later argument determines the receiver's type.
    pub(super) fn postponed_field_blocker_in(
        &mut self,
        exprs: &[&Expr],
    ) -> Result<Option<MVarId>, NatDefinitionElabError> {
        if self.postponed_fields.is_empty() {
            return Ok(None);
        }
        let mut referenced = HashSet::new();
        for expr in exprs {
            self.tick()?;
            let inst = self.instantiate(expr)?;
            if inst.has_expr_mvar() {
                referenced.extend(self.txn.mvars.collect_mvars(&inst));
            }
        }
        if referenced.is_empty() {
            return Ok(None);
        }
        let records: Vec<_> = self
            .postponed_fields
            .iter()
            .filter(|record| {
                record.replayed.is_none()
                    && referenced.contains(&record.id)
                    && !self.txn.mvars.is_assigned(&record.id)
            })
            .cloned()
            .collect();
        for record in records {
            self.tick()?;
            let saved = std::mem::replace(&mut self.txn.lctx, record.lctx.clone());
            let blocked = match &record.kind {
                PostponedFieldKind::Receiver { receiver, .. } => {
                    self.application_type_unavailable(&receiver.type_)
                }
                PostponedFieldKind::ExpectedNotation { problem, .. } => {
                    self.notation_type_unavailable(problem, Some(&record.expected))
                }
            };
            self.txn.lctx = saved;
            if let Some(blocker) = blocked? {
                return Ok(Some(blocker));
            }
        }
        Ok(None)
    }

    /// A postponed field may cross its structural self binder only after its
    /// completed value, type, and captured declarations are independent of it.
    /// Follow aliases and hole dependencies with an explicit, budgeted walk.
    /// An unassigned hole's saved context is a possible dependency, not proof
    /// that the final term reads self. Keep such work pending until resolved;
    /// this also covers opaque closures whose delayed assignments live outside
    /// the ordinary metavariable store. Assigned holes use their actual value
    /// and type, never unrelated historical locals from their saved context.
    fn postponed_field_scope_ready(
        &mut self,
        marker: &FVarId,
        term: &Typed,
        expected: &Expr,
        locals: &[LocalDecl],
        context: &LocalContext,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut contexts = vec![context.clone()];
        let mut tasks = vec![
            (term.value.clone(), 0usize, false),
            (term.type_.clone(), 0, false),
            (expected.clone(), 0, false),
        ];
        for local in locals {
            self.tick()?;
            tasks.push((local.type_.clone(), 0, false));
            if let Some(value) = &local.value {
                tasks.push((value.clone(), 0, false));
            }
        }
        let mut nodes = HashSet::new();
        let mut visited_locals = HashSet::new();
        let mut metavars = HashSet::new();
        let mut waiting = false;
        while let Some((expression, scope, latent)) = tasks.pop() {
            self.tick()?;
            if !nodes.insert((expression.allocation_identity(), scope, latent)) {
                continue;
            }
            match expression.node() {
                ExprNode::FVar { id } => {
                    if id == marker {
                        if latent {
                            waiting = true;
                            continue;
                        }
                        return Err(failure(SourceInferenceError::Recursion(
                            recursion::RecursionError::NotDecreasing,
                        )));
                    }
                    if !visited_locals.insert((id.clone(), scope, latent)) {
                        continue;
                    }
                    let local = contexts[scope]
                        .find(id)
                        .cloned()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    tasks.push((local.type_, scope, latent));
                    if let Some(value) = local.value {
                        tasks.push((value, scope, latent));
                    }
                }
                ExprNode::MVar { id } => {
                    if !metavars.insert((id.clone(), latent)) {
                        continue;
                    }
                    let declaration = self
                        .txn
                        .mvars
                        .get_decl(id)
                        .cloned()
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    let inner = contexts.len();
                    contexts.push(declaration.lctx.clone());
                    tasks.push((declaration.type_, inner, latent));
                    if let Some(value) = self.txn.mvars.get_assigned_expr(id) {
                        tasks.push((value.clone(), inner, latent));
                    } else {
                        let mut deferred = None;
                        for index in 0..self.deferred_local_functions.len() {
                            self.tick()?;
                            let candidate = &self.deferred_local_functions[index];
                            if &candidate.id == id && candidate.partial_marker.is_none() {
                                deferred = Some(candidate.clone());
                                break;
                            }
                        }
                        if let Some(deferred) = deferred {
                            // Inspect the registered future closure only for
                            // independence. Do not assign its opaque hole or
                            // make its body reducible before normal completion.
                            // Actual application arguments are still walked
                            // separately, and both checkers still check the
                            // completed declaration after all obligations settle.
                            let inner = contexts.len();
                            contexts.push(deferred.lift_context);
                            tasks.push((deferred.value.value, inner, latent));
                            tasks.push((deferred.value.type_, inner, latent));
                            for capture in deferred.captures {
                                self.tick()?;
                                tasks.push((capture.type_, inner, latent));
                                if let Some(value) = capture.value {
                                    tasks.push((value, inner, latent));
                                }
                            }
                            continue;
                        }
                        waiting = true;
                        for local in declaration.lctx.decls() {
                            self.tick()?;
                            tasks.push((Expr::fvar(local.id.clone()), inner, true));
                        }
                    }
                }
                ExprNode::App { f, a } => {
                    tasks.push((f.clone(), scope, latent));
                    tasks.push((a.clone(), scope, latent));
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    tasks.push((binder_type.clone(), scope, latent));
                    tasks.push((body.clone(), scope, latent));
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    tasks.push((type_.clone(), scope, latent));
                    tasks.push((value.clone(), scope, latent));
                    tasks.push((body.clone(), scope, latent));
                }
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    tasks.push((expr.clone(), scope, latent));
                }
                _ => {}
            }
        }
        Ok(!waiting)
    }

    pub(super) fn finish_postponed_fields(&self) -> Result<(), NatDefinitionElabError> {
        match self.postponed_fields.first() {
            None => Ok(()),
            Some(record) => match &record.kind {
                PostponedFieldKind::Receiver { path, .. } => {
                    Err(error(if matches!(path.leaf_view(), LeafView::Num(_)) {
                        RecordTermError::ProjectionNotStructure
                    } else {
                        RecordTermError::ExpectedRecordType
                    }))
                }
                PostponedFieldKind::ExpectedNotation { problem, .. } => Err(problem.clone()),
            },
        }
    }

    /// Part of the ordinary inside-out source expansion. Moving the field body
    /// preserves heap-bounded traversal even when methods contain other records.
    pub(super) fn expand_record_field_node(
        &mut self,
        mut syntax: Syntax,
        pattern: bool,
    ) -> Result<Syntax, NatDefinitionElabError> {
        if pattern || !is_field_notation(&syntax) {
            return Ok(syntax);
        }
        self.tick()?;
        let field = expect_node(
            &syntax,
            &parser_kind(&["Term", "structInstField"]),
            2,
            "record field",
        )?;
        let [binders, annotation, definition] = expect_null_args(&field[1], "field value")? else {
            return Err(failure(SourceInferenceError::Scope));
        };
        expect_null_args(binders, "field method binders")?;
        optional_type_syntax(annotation)?;
        let definition = expect_node(
            definition,
            &parser_kind(&["Term", "structInstFieldDef"]),
            3,
            "field assignment",
        )?;
        expect_atom(&definition[0], ":=", "field assignment token")?;
        let is_private = match expect_null_args(&definition[1], "private field modifier")? {
            [] => false,
            [token] => {
                expect_atom(token, "private", "private field modifier")?;
                true
            }
            _ => {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "optional private modifier on field value",
                });
            }
        };

        let Syntax::Node { args: field, .. } = &mut syntax else {
            return Err(failure(SourceInferenceError::Scope));
        };
        let null = |args: Vec<Syntax>| Syntax::node(Name::from_components(["null"]), args);
        let atom = |text: &str| Syntax::atom(fln_syntax::source::SourceInfo::None, text);
        let payload = std::mem::replace(&mut field[1], null(Vec::new()));
        let [binders, annotation, mut definition]: [Syntax; 3] = owned_args(payload)?
            .try_into()
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let binders = owned_args(binders)?;
        let annotation = owned_args(annotation)?.into_iter().next();
        let Syntax::Node {
            args: definition_args,
            ..
        } = &mut definition
        else {
            return Err(failure(SourceInferenceError::Scope));
        };
        definition_args[1] = null(Vec::new());
        let mut value = std::mem::replace(&mut definition_args[2], null(Vec::new()));
        if let Some(annotation) = annotation {
            let [colon, type_]: [Syntax; 2] = owned_args(annotation)?
                .try_into()
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            value = Syntax::node(
                parser_kind(&["Term", "typeAscription"]),
                vec![atom("("), value, colon, null(vec![type_]), atom(")")],
            );
        }
        if is_private {
            value = Syntax::node(
                parser_kind(&["Term", "privateDecl"]),
                vec![atom("private_decl%"), value],
            );
        }
        if !binders.is_empty() {
            value = Syntax::node(
                parser_kind(&["Term", "fun"]),
                vec![
                    atom("fun"),
                    Syntax::node(
                        parser_kind(&["Term", "basicFun"]),
                        vec![null(binders), null(Vec::new()), atom("=>"), value],
                    ),
                ],
            );
        }
        definition_args[2] = value;
        field[1] = null(vec![null(Vec::new()), null(Vec::new()), definition]);
        Ok(syntax)
    }

    pub(super) fn field_application_receiver<'a>(
        &mut self,
        syntax: &'a Syntax,
    ) -> Result<Option<FieldReceiver<'a>>, NatDefinitionElabError> {
        let kind = parser_kind(&["Term", "proj"]);
        if syntax.kind() == Some(&kind) {
            let parts = expect_node(syntax, &kind, 3, "field projection")?;
            expect_atom(&parts[1], ".", "field dot")?;
            return Ok(Some(FieldReceiver::Syntax(
                &parts[0],
                projection_field(&parts[2])?,
                syntax,
            )));
        }
        if let Syntax::Ident { val: name, .. } = syntax
            && let Some((receiver, path)) = self.qualified_field_receiver_at(name, Some(syntax))?
        {
            return Ok(Some(FieldReceiver::Elaborated(receiver, path, syntax)));
        }
        Ok(None)
    }
    /// Resolve a qualified identifier only after exact local/global lookup has
    /// failed. Names are split structurally: an escaped dot is never a separator.
    pub(super) fn qualified_record_field(
        &mut self,
        name: &Name,
        expected: Option<&Expr>,
        at: Option<&Syntax>,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let Some((receiver, path)) = self.qualified_field_receiver_at(name, at)? else {
            return Ok(None);
        };
        let field = self.resolve_field_path(receiver, &path, false, at, true)?;
        Ok(Some(self.field_value(field, expected)?))
    }

    /// A template's dotted name reading a field of a local the same template bound
    /// (`` `(let xs := $x; xs.succ) ``): each prefix takes the name's macro scopes before it is
    /// looked up among the locals, as the pin's `resolveLocalName` does. `None` when no prefix
    /// names such a local.
    pub(super) fn hygienic_record_field(
        &mut self,
        name: &Name,
        expected: Option<&Expr>,
        at: &Syntax,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let Ok(view) = fln_syntax::hygiene::extract_macro_scopes(name) else {
            return Ok(None);
        };
        let mut prefix = view.name.clone();
        let mut suffix = Vec::new();
        while !prefix.is_anonymous() {
            self.tick()?;
            let LeafView::Str(part) = prefix.leaf_view() else {
                return Ok(None);
            };
            suffix.push(Name::from_components([part]));
            prefix = prefix.parent().clone();
            if prefix.is_anonymous() {
                break;
            }
            let scoped = fln_syntax::hygiene::MacroScopesView {
                name: prefix.clone(),
                ..view.clone()
            }
            .review();
            let Some(local) = self
                .txn
                .lctx
                .decls()
                .iter()
                .rev()
                .find(|local| local.user_name == scoped)
            else {
                continue;
            };
            let receiver = Typed {
                value: self
                    .matrix_aliases
                    .get(&local.id)
                    .cloned()
                    .unwrap_or_else(|| Expr::fvar(local.id.clone())),
                type_: local.type_.clone(),
            };
            let path = suffix
                .iter()
                .rev()
                .fold(Name::anonymous(), |path, part| path.append_core(part));
            let field = self.resolve_field_path(receiver, &path, false, Some(at), false)?;
            return Ok(Some(self.field_value(field, expected)?));
        }
        Ok(None)
    }

    /// A quoted section variable can carry a structural field suffix. Resolve
    /// that path from the captured FVar, never through a same-spelled namespace
    /// or a binder introduced where the quotation is expanded.
    pub(super) fn captured_section_reference(
        &mut self,
        syntax: &Syntax,
        expected: Option<&Expr>,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let Some((_, local, fields)) = self.captured_section_local(syntax)? else {
            return Ok(None);
        };
        let receiver = Typed {
            value: self
                .matrix_aliases
                .get(&local.id)
                .cloned()
                .unwrap_or_else(|| Expr::fvar(local.id.clone())),
            type_: local.type_,
        };
        if fields.is_empty() {
            return Ok(Some(receiver));
        }
        let path = Name::from_components(fields.iter().map(String::as_str));
        let field = self.resolve_field_path(receiver, &path, false, Some(syntax), false)?;
        Ok(Some(self.field_value(field, expected)?))
    }

    /// Splitting is reserved for identifiers that did not resolve as a whole.
    /// This preserves exact constants, local shadowing and escaped components.
    #[cfg(test)]
    pub(super) fn qualified_field_receiver(
        &mut self,
        name: &Name,
    ) -> Result<Option<(Typed, Name)>, NatDefinitionElabError> {
        self.qualified_field_receiver_at(name, None)
    }

    /// [`Self::qualified_field_receiver`] for the identifier `at`: a receiver that is a constant
    /// is a resolution the pin checks for deprecation (`elabAppFnResolutions`), at the
    /// identifier's leading components (`identComponents`).
    pub(super) fn qualified_field_receiver_at(
        &mut self,
        name: &Name,
        at: Option<&Syntax>,
    ) -> Result<Option<(Typed, Name)>, NatDefinitionElabError> {
        if self.txn.lctx.find_by_user_name(name).is_some()
            || self.resolve_source_name(name)?.is_some()
        {
            return Ok(None);
        }
        let mut prefix = name.clone();
        let mut suffix = Vec::new();
        while !prefix.is_anonymous() {
            self.tick()?;
            let LeafView::Str(part) = prefix.leaf_view() else {
                return Ok(None);
            };
            suffix.push(Name::from_components([part]));
            prefix = prefix.parent().clone();
            // An unqualified name has no receiver prefix. Anonymous internal
            // locals are scope slots, not a namespace or an implicit record.
            if prefix.is_anonymous() {
                break;
            }
            let (receiver, is_local) = if let Some(local) = self
                .txn
                .lctx
                .decls()
                .iter()
                .rev()
                .find(|local| local.user_name == prefix)
            {
                (
                    Some(Typed {
                        value: self
                            .matrix_aliases
                            .get(&local.id)
                            .cloned()
                            .unwrap_or_else(|| Expr::fvar(local.id.clone())),
                        type_: local.type_.clone(),
                    }),
                    true,
                )
            } else if let Some(resolved) = self.resolve_source_name(&prefix)?
                && self.txn.env.contains(&resolved)
            {
                let spans = super::deprecated::field_spans(at, name);
                let head = spans
                    .len()
                    .checked_sub(suffix.len() + 1)
                    .and_then(|last| spans.first().copied().flatten().zip(spans[last]))
                    .map(|((start, _), (_, end))| (start, end));
                let written = at.map(|at| (&prefix, at.info()));
                self.note_deprecated_reference(&resolved, written, head)?;
                (Some(self.constant(&resolved)?), false)
            } else {
                (None, false)
            };
            if let Some(receiver) = receiver {
                let type_ = self.whnf(&receiver.type_)?;
                if !is_local && matches!(type_.node(), ExprNode::Sort { .. }) {
                    // A global namespace prefix such as `Nat` or `T` is not a receiver,
                    // whereas a local variable (including an auto-bound implicit of type
                    // `Sort ?u`) elaborates as field notation on that local.
                    return Ok(None);
                }
                let path = suffix
                    .iter()
                    .rev()
                    .fold(Name::anonymous(), |path, part| path.append_core(part));
                return Ok(Some((receiver, path)));
            }
        }
        Ok(None)
    }

    fn receiver_const_head(
        &mut self,
        mut expr: &Expr,
    ) -> Result<Option<Name>, NatDefinitionElabError> {
        while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = expr.node() {
            self.tick()?;
            expr = f;
        }
        Ok(match expr.node() {
            ExprNode::Const { name, .. } => Some(name.clone()),
            _ => None,
        })
    }

    /// `at` is the syntax `path` is spelled at the end of, which places each field
    /// ([`super::deprecated::field_spans`]).
    pub(super) fn resolve_field_path(
        &mut self,
        mut receiver: Typed,
        path: &Name,
        has_arguments: bool,
        at: Option<&Syntax>,
        from_ident: bool,
    ) -> Result<FieldResolution, NatDefinitionElabError> {
        if self.overload_depth == 0
            && self
                .application_type_unavailable(&receiver.type_)?
                .is_some()
        {
            return Ok(FieldResolution::Blocked {
                receiver,
                path: path.clone(),
                at: at.cloned(),
            });
        }
        if let LeafView::Num(index) = path.leaf_view()
            && path.parent().is_anonymous()
        {
            return self.indexed_field(receiver, index, has_arguments);
        }
        let parts = scope::components(path).map_err(|_| failure(SourceInferenceError::Scope))?;
        let spans = super::deprecated::field_spans(at, path);
        let Some((last, prefix)) = parts.split_last() else {
            return Err(failure(SourceInferenceError::Scope));
        };
        for (index, part) in prefix.iter().enumerate() {
            self.tick()?;
            let field = self.resolve_field(
                receiver,
                &Name::from_components([part.as_str()]),
                false,
                spans.get(index).copied().flatten(),
                (from_ident && index == 0).then_some(path),
                at,
            )?;
            receiver = self.field_value(field, None)?;
        }
        self.resolve_field(
            receiver,
            &Name::from_components([last.as_str()]),
            has_arguments,
            spans.last().copied().flatten(),
            (from_ident && prefix.is_empty()).then_some(path),
            at,
        )
    }

    /// Real fields retain priority over methods. A failed candidate cannot
    /// leak implicit assignments or instance choices into a method lookup.
    /// Non-lookup errors, including resource stops, are never swallowed.
    /// `span` is the field's, where a deprecated method is reported (`LValResolution.const`'s
    /// `withRef lval.getRef <| mkConst`).
    fn resolve_field(
        &mut self,
        mut receiver: Typed,
        field: &Name,
        has_arguments: bool,
        span: Option<(usize, usize)>,
        suffix: Option<&Name>,
        at: Option<&Syntax>,
    ) -> Result<FieldResolution, NatDefinitionElabError> {
        self.flush(false)?;
        self.resolve_instances(false)?;
        loop {
            self.tick()?;
            // Inserted dictionaries may determine the receiver type through
            // their projections; inspect its head only after resolving them.
            self.resolve_instances(false)?;
            receiver.type_ =
                self.whnf_with_transparency(&receiver.type_, UnificationTransparency::None, true)?;
            if let ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } = receiver.type_.node()
            {
                let argument = if *binder_info == BinderInfo::Implicit
                    || has_arguments && *binder_info == BinderInfo::StrictImplicit
                {
                    Some(self.hole(binder_type.clone())?)
                } else if *binder_info == BinderInfo::InstImplicit {
                    Some(self.instance_hole(binder_type.clone())?)
                } else {
                    // The pin's receiver `consumeImplicits` also applies
                    // leading `optParam` defaults before namespace lookup.
                    optional::default_value(binder_type).cloned()
                };
                if let Some(argument) = argument {
                    receiver.type_ = self.substitute(body, &argument)?;
                    receiver.value = Expr::app(receiver.value, argument);
                    continue;
                }
            }
            let mut head = &receiver.type_;
            let mut arguments = Vec::new();
            while let ExprNode::App { f, a } = head.node() {
                self.tick()?;
                arguments.push(a.clone());
                head = f;
            }
            let base = match head.node() {
                ExprNode::MVar { .. } => {
                    if self.overload_depth == 0 {
                        return Ok(FieldResolution::Blocked {
                            receiver,
                            path: field.clone(),
                            at: None,
                        });
                    }
                    // Speculative overload candidates cannot publish a
                    // deferred lookup. Try eligible default instances without
                    // requiring unrelated synthetic goals to be solvable.
                    self.resolve_instances_with_defaults()?;
                    let instantiated = self.instantiate(&receiver.type_)?;
                    if instantiated == receiver.type_ {
                        return Err(error(RecordTermError::ExpectedRecordType));
                    }
                    receiver.type_ = instantiated;
                    continue;
                }
                ExprNode::Const { name, .. } => name.clone(),
                ExprNode::ForallE { .. } => Name::from_components(["Function"]),
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr,
                } => {
                    // Reduce the dictionary/record supplying a type field,
                    // preserving the projected field's own alias namespace.
                    let value = self.whnf(expr)?;
                    if &value == expr {
                        return Err(error(RecordTermError::ExpectedRecordType));
                    }
                    let mut projected = Expr::proj(struct_name.clone(), *idx, value);
                    for argument in arguments.into_iter().rev() {
                        self.tick()?;
                        projected = Expr::app(projected, argument);
                    }
                    receiver.type_ = projected;
                    continue;
                }
                _ => {
                    if let Some(suffix) = suffix
                        && let Some(constant) = self.receiver_const_head(&receiver.value)?
                    {
                        return Err(failure(SourceInferenceError::UnknownConstant(
                            constant.append_core(suffix),
                        )));
                    }
                    let receiver_value = self.instantiate(&receiver.value)?;
                    let receiver_type = self.instantiate(&receiver.type_)?;
                    return Err(failure(SourceInferenceError::InvalidFieldType(Box::new(
                        super::InvalidFieldTypeRefusal {
                            receiver: receiver_value,
                            receiver_type,
                            absent: None,
                            locals: self.txn.lctx.clone(),
                            offset: at.and_then(|syntax| self.syntax_original_offset(syntax)),
                            lean_message: None,
                        },
                    ))));
                }
            };
            let definition = self.txn.env.find(&base).cloned();
            let mut missing = if matches!(head.node(), ExprNode::ForallE { .. })
                && let Some(suffix) = suffix
                && let Some(constant) = self.receiver_const_head(&receiver.value)?
            {
                // `resolveLValAux` (`Lean/Elab/App.lean:1580-1588`): when the
                // receiver is a constant of function type and `Function.<field>`
                // is absent, a dotted identifier reports `Unknown constant`.
                Some(failure(SourceInferenceError::UnknownConstant(
                    constant.append_core(suffix),
                )))
            } else {
                None
            };
            if matches!(definition, Some(ConstantInfo::Induct(_))) {
                let mut trial = self.clone();
                let projected = trial.record_field(receiver.clone(), field);
                self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
                match projected {
                    Ok(value) => {
                        *self = trial;
                        return Ok(FieldResolution::Value(value));
                    }
                    Err(NatDefinitionElabError::Inference(SourceInferenceError::RecordTerm(
                        RecordTermError::ExpectedRecordType | RecordTermError::UnknownField(_),
                    ))) => {}
                    Err(reason) => return Err(reason),
                }
            }
            let method = base.append_core(field);
            let private_method = self.source_scope.private_name(&method);
            let method_candidates: [&Name; 2] = [&method, &private_method];
            let candidate_count = if private_method != method { 2 } else { 1 };
            // `l.size` inside `T.size`'s own body is a recursive call: after a structure
            // field and before the environment, the pin searches the local context for the
            // declaration being defined (`LValResolution.localRec`,
            // `Lean/Elab/App.lean:1557`). Check both the public name and the current
            // module's private name (e.g. `private def BitVec.addRecAux` calling `x.addRecAux`).
            for &candidate in &method_candidates[..candidate_count] {
                if let Some(reference) = self.predefinition_reference(candidate) {
                    return Ok(FieldResolution::Method {
                        function: reference,
                        receiver,
                        base,
                    });
                }
                if let Some(recursion) = &self.recursion
                    && recursion.name == *candidate
                {
                    return Ok(FieldResolution::Method {
                        function: recursion.reference.clone(),
                        receiver,
                        base,
                    });
                }
                if let Some(recursion) = &self.well_founded
                    && let Some(reference) = recursion.target(candidate)
                {
                    if recursion.proving {
                        return Err(failure(SourceInferenceError::Recursion(
                            recursion::RecursionError::RecursionInDecreasingProof,
                        )));
                    }
                    return Ok(FieldResolution::Method {
                        function: reference.clone(),
                        receiver,
                        base,
                    });
                }
                // A `partial` or `unsafe` definition has its own private header, not a
                // recursion context.
                if let Some(reference) = self
                    .partial
                    .as_ref()
                    .and_then(|state| state.reference.as_ref())
                    && reference.name == *candidate
                {
                    let function = reference.term.clone();
                    self.refuse_reference_metadata();
                    return Ok(FieldResolution::Method {
                        function,
                        receiver,
                        base,
                    });
                }
                // Dotted calls to mutually declared getters see the same typed
                // predefinition as a fully qualified identifier. `constant` first
                // selects the active structural/WF recursive reference, then the
                // private header local used by the group's dependency pass.
                if self
                    .partial
                    .as_ref()
                    .and_then(|state| state.group.as_ref())
                    .is_some_and(|group| group.names.contains(candidate))
                {
                    return Ok(FieldResolution::Method {
                        function: self.constant(candidate)?,
                        receiver,
                        base,
                    });
                }
                // Before the recursion context exists, a reference to the declaration being
                // defined is reported as the unknown constant it still is, exactly as a direct
                // `T.size l` is: `definition_body` retries such a failure with the structural
                // recursion context, where the branch above resolves it.
                if self.recursion.is_none()
                    && self.well_founded.is_none()
                    && self.defining.as_ref() == Some(candidate)
                    && !self.txn.env.contains(candidate)
                {
                    return Err(failure(SourceInferenceError::UnknownConstant(
                        candidate.clone(),
                    )));
                }
            }
            // An alias owns its method namespace. Only a failed lookup
            // unfolds one definition, so intermediate aliases are not skipped
            // in favor of a field on the final underlying structure.
            // The pin's `findMethod?` resolves exports as well as declarations,
            // with currNamespace cleared (Lean/Elab/App.lean). Keep `base`
            // unchanged: an alias target must accept this receiver's type,
            // not merely the type to which it could unfold after a missed lookup.
            let mut lookup = self.source_scope.clone();
            lookup.namespace = Name::anonymous();
            let lookup_cost = lookup
                .opened
                .len()
                .saturating_add(1)
                .saturating_mul(lookup.import_all_modules.len().saturating_add(1));
            for _ in 0..lookup_cost {
                self.tick()?;
            }
            let aliases = self
                .alias_cache
                .read(&self.txn.env)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let protected = self
                .protected_cache
                .read(&self.txn.env)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let resolve = |ctx: &Self, name: &Name| {
                lookup.resolve_with_aliases(
                    &lookup.user_name(name),
                    |name| ctx.txn.env.contains(name) && ctx.private_member_accessible(name),
                    &aliases,
                    &protected,
                )
            };
            let mut selected = resolve(self, &method);
            let mut inherited = None;
            // Lean.Elab.App.findMethod? consults the structure resolution
            // order only after a miss in the receiver's own namespace.
            // Select the method before testing its receiver parameter.
            if matches!(selected, Ok(None)) && matches!(definition, Some(ConstantInfo::Induct(_))) {
                let structures = ImportedStructures::read(&self.txn.env)
                    .map_err(|problem| failure(SourceInferenceError::Record(problem)))?;
                if structures
                    .get(&base)
                    .is_some_and(|row| !row.parents.is_empty())
                {
                    let order = self.imported_parent_order(&structures, &base, None)?;
                    for parent in order.into_iter().skip(1) {
                        for _ in 0..lookup_cost {
                            self.tick()?;
                        }
                        selected = resolve(self, &parent.append_core(field));
                        if !matches!(selected, Ok(None)) {
                            inherited = Some((structures, parent));
                            break;
                        }
                    }
                }
            }
            match selected {
                Ok(Some(method)) => {
                    self.require_private_member_access(&method)?;
                    self.note_deprecated(&method, span)?;
                    let (base, receiver) = if let Some((structures, parent)) = inherited {
                        let projected =
                            self.method_parent_receiver(&structures, receiver, &base, &parent)?;
                        (parent, projected)
                    } else {
                        (base, receiver)
                    };
                    return Ok(FieldResolution::Method {
                        function: self.constant(&method)?,
                        receiver,
                        base,
                    });
                }
                // resolveLValLoop retries failed lookup after one unfolding,
                // including ambiguous exports, but never retries an unusable
                // receiver on a method that lookup successfully selected.
                Err(reason @ scope::ScopeError::Ambiguous(_, _)) => {
                    missing = Some(failure(SourceInferenceError::NameScope(reason)));
                }
                Err(reason) => return Err(failure(SourceInferenceError::NameScope(reason))),
                Ok(None) => {}
            }
            let (
                Some(ConstantInfo::Defn(
                    definition @ DefinitionVal {
                        safety: DefinitionSafety::Safe,
                        ..
                    },
                )),
                ExprNode::Const { levels, .. },
            ) = (definition, head.node())
            else {
                return Err(match missing {
                    Some(reason) => reason,
                    None => self.absent_field(&receiver, &base, field, span)?,
                });
            };
            let mut unfolded =
                self.instantiate_params(&definition.value, &definition.base.level_params, levels)?;
            for argument in arguments.into_iter().rev() {
                self.tick()?;
                unfolded = Expr::app(unfolded, argument);
            }
            receiver.type_ = unfolded;
        }
    }

    /// `resolveLValAux`'s `throwInvalidFieldAt`, reported at the field itself.
    fn absent_field(
        &mut self,
        receiver: &Typed,
        base: &Name,
        field: &Name,
        span: Option<(usize, usize)>,
    ) -> Result<NatDefinitionElabError, NatDefinitionElabError> {
        Ok(failure(SourceInferenceError::InvalidFieldType(Box::new(
            super::InvalidFieldTypeRefusal {
                receiver: self.instantiate(&receiver.value)?,
                receiver_type: self.instantiate(&receiver.type_)?,
                absent: Some((
                    field.clone(),
                    self.source_scope.user_name(base).append_core(field),
                )),
                locals: self.txn.lctx.clone(),
                offset: span.map(|(start, _)| self.original_offset(start)),
                lean_message: None,
            },
        ))))
    }

    fn field_value(
        &mut self,
        field: FieldResolution,
        expected: Option<&Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        let (function, receiver, base) = match field {
            FieldResolution::Method {
                function,
                receiver,
                base,
            } => (function, receiver, base),
            FieldResolution::Value(value) => return Ok(value),
            FieldResolution::Blocked { receiver, path, at } => {
                return self.postpone_field(receiver, &path, at.as_ref(), None);
            }
        };
        // A bare qualified method still applies its receiver. Preserve the
        // whole term's expectation here, just as the explicit projection and
        // application paths do, so its implicit result constructor is chosen
        // before instance synthesis. Intermediate path receivers have no such
        // expectation: it belongs only to the final field or method.
        let mut state =
            self.start_field_application(function, receiver, &base, &[], expected.cloned(), false)?;
        if let Some(term) = self.named_eliminator_application(&state)? {
            return Ok(term);
        }
        while let Some(argument) = self.next_named_argument(&mut state)? {
            let application::ApplicationValue::Elaborated(value) = argument.value else {
                return Err(failure(SourceInferenceError::Scope));
            };
            let value = self.finish_term(value, Some(&argument.domain))?;
            self.constrain_type(&value.type_, &argument.domain)?;
            self.add_named_argument(&mut state, &argument.codomain, value)?;
        }
        self.finish_named_application(state)
    }

    /// Numeric projection uses a registered getter for a structure and a kernel
    /// projection for any other single-constructor family (Lean.Elab.App.resolveLValAux).
    fn indexed_field(
        &mut self,
        receiver: Typed,
        index: u64,
        has_arguments: bool,
    ) -> Result<FieldResolution, NatDefinitionElabError> {
        let receiver = self.insert_implicits(receiver, ImplicitInsertion::FieldReceiver)?;
        let target = self.whnf(&receiver.type_)?;
        let Some(name) = self.receiver_const_head(&target)? else {
            return Err(error(RecordTermError::ProjectionNotStructure));
        };
        let Some(ConstantInfo::Induct(family)) = self.txn.env.find(&name) else {
            return Err(error(RecordTermError::ProjectionNotStructure));
        };
        let [constructor] = family.ctors.as_slice() else {
            return Err(error(RecordTermError::ProjectionNotStructure));
        };
        let Some(ConstantInfo::Ctor(ctor)) = self.txn.env.find(constructor) else {
            return Err(error(RecordTermError::ProjectionNotStructure));
        };
        let position = index
            .checked_sub(1)
            .filter(|position| *position < u64::from(ctor.num_fields))
            .ok_or_else(|| {
                error(RecordTermError::ProjectionIndex {
                    index,
                    fields: ctor.num_fields as usize,
                })
            })?;
        let structures = ImportedStructures::read(&self.txn.env)
            .map_err(|problem| failure(SourceInferenceError::Record(problem)))?;
        if let Some(structure) = structures.get(&name) {
            let field = structure
                .fields
                .get(position as usize)
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            return self.resolve_field(receiver, &field.name, has_arguments, None, None, None);
        }
        let type_ = self
            .projection_type(&name, position, &receiver.value, &target)?
            .ok_or_else(|| error(RecordTermError::ProjectionNotStructure))?;
        // The pin checks this before exposing a projection to tactics or #check
        // (Lean.Elab.App.mkProjAndCheck), even if no declaration will be admitted.
        if self.projection_type_is_prop(&target)? && !self.projection_type_is_prop(&type_)? {
            return Err(error(RecordTermError::ProjectionNonPropFromProp));
        }
        Ok(FieldResolution::Value(Typed {
            value: Expr::proj(name, position, receiver.value),
            type_,
        }))
    }

    fn projection_type_is_prop(&mut self, type_: &Expr) -> Result<bool, NatDefinitionElabError> {
        let sort = self
            .known_type(type_)?
            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
        let sort = self.whnf(&sort)?;
        Ok(matches!(sort.node(), ExprNode::Sort { level } if level.normalize_fixpoint().is_zero()))
    }

    pub(super) fn record_field(
        &mut self,
        receiver: Typed,
        field: &Name,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.record_field_with_access(receiver, field, true)
    }

    /// Record construction and patterns already check their constructor's
    /// visibility. Their inserted projections copy fields without naming a
    /// source-visible getter, as the pin's `mkProjection` does for update sources.
    pub(super) fn record_field_from_record(
        &mut self,
        receiver: Typed,
        field: &Name,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.record_field_with_access(receiver, field, false)
    }

    fn record_field_with_access(
        &mut self,
        receiver: Typed,
        field: &Name,
        check_access: bool,
    ) -> Result<Typed, NatDefinitionElabError> {
        let receiver = self.insert_implicits(receiver, ImplicitInsertion::FieldReceiver)?;
        match self.physical_record_field(receiver.clone(), field, check_access) {
            Err(NatDefinitionElabError::Inference(SourceInferenceError::RecordTerm(
                RecordTermError::UnknownField(_),
            ))) => {}
            result => return result,
        }
        let target = self.whnf(&receiver.type_)?;
        let mut head = &target;
        while let ExprNode::App { f, .. } = head.node() {
            self.tick()?;
            head = f;
        }
        let ExprNode::Const { name, .. } = head.node() else {
            return Err(error(RecordTermError::ExpectedRecordType));
        };
        let registry = RecordParents::read(&self.txn.env)
            .map_err(|e| failure(SourceInferenceError::Record(e)))?;
        let path = registry
            .fields(&self.txn.env, name, RecordBudget::default())
            .map_err(|e| failure(SourceInferenceError::Record(e)))?
            .into_iter()
            .find(|row| &row.name == field)
            .ok_or_else(|| error(RecordTermError::UnknownField(field.clone())))?;
        let mut receiver = receiver;
        let mut remaining = RecordBudget::default().max_nodes;
        for (owner, index) in path.path {
            self.tick()?;
            let fields = direct_fields(&self.txn.env, &owner, &mut remaining)
                .map_err(|e| failure(SourceInferenceError::Record(e)))?;
            let (label, _) = fields
                .get(index as usize)
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            receiver = self.physical_record_field(receiver, label, check_access)?;
        }
        Ok(receiver)
    }

    fn physical_record_field(
        &mut self,
        receiver: Typed,
        field: &Name,
        check_access: bool,
    ) -> Result<Typed, NatDefinitionElabError> {
        // Field access opens ordinary implicit/instance arguments, but is not
        // an explicit argument that would trigger strict-implicit insertion.
        let receiver = self.insert_implicits(receiver, ImplicitInsertion::FieldReceiver)?;
        self.flush(false)?;
        // A known dictionary can determine the record's type itself. Unknown
        // inputs stay deferred until the selected field receives its context.
        self.resolve_instances(false)?;
        let target = self.whnf(&receiver.type_)?;
        let mut head = &target;
        let mut params = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            self.tick()?;
            params.push(a.clone());
            head = f;
        }
        params.reverse();
        let ExprNode::Const { name, levels } = head.node() else {
            return Err(error(RecordTermError::ExpectedRecordType));
        };
        let Some(ConstantInfo::Induct(family)) = self.txn.env.find(name).cloned() else {
            return Err(error(RecordTermError::ExpectedRecordType));
        };
        if family.is_unsafe
            || family.is_rec
            || family.num_indices != 0
            || family.ctors.len() != 1
            || params.len() != family.num_params as usize
            || levels.len() != family.base.level_params.len()
        {
            return Err(error(RecordTermError::ExpectedRecordType));
        }
        let Some(ConstantInfo::Ctor(ctor)) = self.txn.env.find(&family.ctors[0]).cloned() else {
            return Err(error(RecordTermError::ExpectedRecordType));
        };
        if ctor.is_unsafe || ctor.induct != *name || ctor.num_params != family.num_params {
            return Err(error(RecordTermError::ExpectedRecordType));
        }
        let mut telescope = &ctor.base.type_;
        let mut found = false;
        for index in 0..u64::from(ctor.num_params) + u64::from(ctor.num_fields) {
            self.tick()?;
            let ExprNode::ForallE {
                binder_name, body, ..
            } = telescope.node()
            else {
                return Err(failure(SourceInferenceError::Scope));
            };
            if index >= u64::from(ctor.num_params) && binder_name == field {
                found = true;
            }
            telescope = body;
        }
        if !found {
            return Err(error(RecordTermError::UnknownField(field.clone())));
        }
        let structures = ImportedStructures::read(&self.txn.env)
            .map_err(|problem| failure(SourceInferenceError::Record(problem)))?;
        let structure = structures
            .get(name)
            .ok_or_else(|| error(RecordTermError::UnknownField(field.clone())))?;
        let mut projection = None;
        for entry in &structure.fields {
            self.tick()?;
            if &entry.name == field {
                projection = Some(entry.projection.clone());
                break;
            }
        }
        let projection_name =
            projection.ok_or_else(|| error(RecordTermError::UnknownField(field.clone())))?;
        if check_access {
            self.require_private_member_access(&projection_name)?;
        }
        self.apply_field_projection(receiver, projection_name, levels, params, field)
    }

    fn apply_field_projection(
        &mut self,
        receiver: Typed,
        projection_name: Name,
        levels: &[Level],
        mut params: Vec<Expr>,
        field: &Name,
    ) -> Result<Typed, NatDefinitionElabError> {
        let projection = match self.txn.env.find(&projection_name).cloned() {
            Some(ConstantInfo::Defn(projection)) if projection.safety == DefinitionSafety::Safe => {
                projection.base
            }
            Some(ConstantInfo::Thm(projection)) => projection.base,
            // Module-system interfaces export public proof projections (e.g., `And.left`,
            // `Subtype.property`, `Std.IsPreorder.le_refl`) as safe axioms while keeping
            // their proof bodies in `.olean.private`.
            Some(ConstantInfo::Axiom(projection)) if !projection.is_unsafe => projection.base,
            _ => return Err(error(RecordTermError::UnknownField(field.clone()))),
        };
        if projection.level_params.len() != levels.len() {
            return Err(error(RecordTermError::UnknownField(field.clone())));
        }
        let mut term = Typed {
            value: Expr::const_(projection_name, levels.to_vec()),
            type_: self.instantiate_params(&projection.type_, &projection.level_params, levels)?,
        };
        params.push(receiver.value);
        for argument in params {
            self.tick()?;
            let type_ = self.whnf(&term.type_)?;
            let ExprNode::ForallE { body, .. } = type_.node() else {
                return Err(failure(SourceInferenceError::Scope));
            };
            term.type_ = self.substitute(body, &argument)?;
            term.value = Expr::app(term.value, argument);
        }
        Ok(term)
    }

    pub(super) fn record_parts<'a>(
        &mut self,
        syntax: &'a Syntax,
    ) -> Result<RecordParts<'a>, NatDefinitionElabError> {
        let parts = expect_node(
            syntax,
            &parser_kind(&["Term", "structInst"]),
            6,
            "record initializer",
        )?;
        expect_atom(&parts[0], "{", "record opener")?;
        expect_atom(&parts[5], "}", "record closer")?;
        let mut sources = Vec::new();
        match expect_null_args(&parts[1], "record update sources")? {
            [] => {}
            [items, keyword] => {
                expect_atom(keyword, "with", "record update keyword")?;
                let rows = expect_null_args(items, "record update source list")?;
                if rows.is_empty() || rows.len() % 2 == 0 {
                    return Err(failure(SourceInferenceError::Scope));
                }
                for (index, term) in rows.iter().enumerate() {
                    self.tick()?;
                    if index % 2 == 0 {
                        sources.push(term);
                    } else {
                        expect_atom(term, ",", "record source separator")?;
                    }
                }
            }
            _ => return Err(failure(SourceInferenceError::Scope)),
        }
        let ellipsis = expect_node(
            &parts[3],
            &parser_kind(&["Term", "optEllipsis"]),
            1,
            "record ellipsis",
        )?;
        let ellipsis = match expect_null_args(&ellipsis[0], "optional record ellipsis")? {
            [] => false,
            [token] => {
                expect_atom(token, "..", "record ellipsis")?;
                true
            }
            _ => return Err(failure(SourceInferenceError::Scope)),
        };
        let annotation = match expect_null_args(&parts[4], "record type annotation")? {
            [] => None,
            [colon, type_] => {
                expect_atom(colon, ":", "record annotation colon")?;
                Some(type_)
            }
            _ => return Err(failure(SourceInferenceError::Scope)),
        };
        let wrapper = expect_node(
            &parts[2],
            &parser_kind(&["Term", "structInstFields"]),
            1,
            "record fields",
        )?;
        let mut fields = Vec::new();
        let mut names = std::collections::HashSet::new();
        for (index, syntax) in expect_null_args(&wrapper[0], "record field rows")?
            .iter()
            .enumerate()
        {
            self.tick()?;
            if index % 2 == 1 {
                // `sepByIndent … (allowTrailingSep := true)`: a `,`, or a line break, which is
                // the pin's empty separator node.
                if expect_empty_null(syntax, "record line separator").is_err() {
                    expect_atom(syntax, ",", "record field separator")?;
                }
                continue;
            }
            let field = expect_node(
                syntax,
                &parser_kind(&["Term", "structInstField"]),
                2,
                "record field",
            )?;
            let label = expect_node(
                &field[0],
                &parser_kind(&["Term", "structInstLVal"]),
                2,
                "field label",
            )?;
            let suffixes = expect_null_args(&label[1], "record field path")?;
            let named = matches!(&label[0], Syntax::Ident { .. }) && suffixes.is_empty();
            if !named && expect_null_args(&field[1], "field value")?.is_empty() {
                return Err(error(RecordTermError::FieldAbbreviation));
            }
            let Syntax::Ident { val: name, .. } = &label[0] else {
                return Err(failure(SourceInferenceError::Scope));
            };
            // Syntax.identComponents erases hygiene before splitting names at
            // the pin. Structural components preserve an escaped `«a.b»` as
            // one field, while `a.b` remains a two-field path.
            let mut name = name.erase_macro_scopes();
            for suffix in suffixes {
                self.tick()?;
                let suffix = expect_node(
                    suffix,
                    &Name::from_components(["group"]),
                    2,
                    "record field path component",
                )?;
                expect_atom(&suffix[0], ".", "record field path separator")?;
                let Syntax::Ident { val, .. } = &suffix[1] else {
                    return Err(NatDefinitionElabError::UnexpectedSyntax {
                        expected: "a named record field path component",
                    });
                };
                let component = val.erase_macro_scopes();
                if component.is_anonymous() {
                    return Err(failure(SourceInferenceError::Scope));
                }
                name = name.append_core(&component);
            }
            if name.is_anonymous() {
                return Err(failure(SourceInferenceError::Scope));
            }
            if !names.insert(name.clone()) {
                return Err(error(RecordTermError::DuplicateField(name)));
            }
            let value = match expect_null_args(&field[1], "field value")? {
                [] => &label[0],
                [binders, annotation, value] => {
                    expect_empty_null(binders, "unsupported field method binders")?;
                    expect_empty_null(annotation, "unsupported field value annotation")?;
                    let value = expect_node(
                        value,
                        &parser_kind(&["Term", "structInstFieldDef"]),
                        3,
                        "field assignment",
                    )?;
                    expect_atom(&value[0], ":=", "field assignment token")?;
                    expect_empty_null(&value[1], "unsupported private field value")?;
                    &value[2]
                }
                _ => return Err(failure(SourceInferenceError::Scope)),
            };
            fields.push((name, value));
        }
        Ok(RecordParts {
            fields,
            annotation,
            sources,
            ellipsis,
        })
    }

    /// Normalize parent projections before grouping the first field. The pin's
    /// `normalizeField` consumes `toParent.x` as the inherited `x`, validating
    /// it in that parent's structure rather than in an unrelated sibling.
    fn record_field_path(
        &mut self,
        record: &Name,
        parents: &RecordParents,
        structures: &ImportedStructures,
        path: &Name,
    ) -> Result<(Name, Name), NatDefinitionElabError> {
        if path.parent().is_anonymous() {
            return Ok((path.clone(), Name::anonymous()));
        }
        let mut parts = Vec::new();
        let mut cursor = path.clone();
        while !cursor.is_anonymous() {
            self.tick()?;
            if parts.len() >= RecordBudget::default().max_binders {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            let LeafView::Str(component) = cursor.leaf_view() else {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "a named record field path component",
                });
            };
            parts.push(Name::str(Name::anonymous(), component));
            cursor = cursor.parent();
        }
        let mut owner = record.clone();
        let mut first = parts
            .pop()
            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
        loop {
            self.tick()?;
            // The pin searches the declared parent DAG before physical fields.
            // A copied parent in a diamond has a projection but no constructor
            // field, so RecordParents alone cannot recognize `toRight.x`.
            let mut ancestors = vec![owner.clone()];
            let mut visited = HashSet::new();
            let mut projected_parent = None;
            while let Some(ancestor) = ancestors.pop() {
                self.tick()?;
                if !visited.insert(ancestor.clone()) {
                    continue;
                }
                let Some(structure) = structures.get(&ancestor) else {
                    continue;
                };
                for parent in &structure.parents {
                    self.tick()?;
                    if let LeafView::Str(component) = parent.projection.leaf_view()
                        && Name::str(Name::anonymous(), component) == first
                    {
                        projected_parent = Some(parent.name.clone());
                        break;
                    }
                }
                if projected_parent.is_some() {
                    break;
                }
                ancestors.extend(
                    structure
                        .parents
                        .iter()
                        .rev()
                        .map(|parent| parent.name.clone()),
                );
            }
            if !parts.is_empty()
                && let Some(parent) = projected_parent
            {
                owner = parent;
                first = parts.pop().expect("a nonterminal parent projection");
                continue;
            }
            let visible = parents
                .fields(&self.txn.env, &owner, RecordBudget::default())
                .map_err(|problem| failure(SourceInferenceError::Record(problem)))?;
            let mut selected = None;
            for field in visible {
                self.tick()?;
                if field.name == first {
                    selected = Some(field);
                    break;
                }
            }
            let selected =
                selected.ok_or_else(|| error(RecordTermError::UnknownField(first.clone())))?;
            let (declaring, index) = selected
                .path
                .last()
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            let parent = parents
                .parents(declaring)
                .iter()
                .find(|parent| parent.field == *index);
            if !parts.is_empty()
                && let Some(parent) = parent
            {
                owner = parent.parent.clone();
                first = parts.pop().expect("a nonterminal parent projection");
                continue;
            }
            let mut rest = Name::anonymous();
            while let Some(component) = parts.pop() {
                self.tick()?;
                rest = rest.append_core(&component);
            }
            return Ok((first, rest));
        }
    }

    /// Sources are already strict, checked local bindings. Project every
    /// compatible source in its written order, as StructInst.addSourceFields
    /// and processField do, so different nested leaves can use different sources.
    fn nested_record_field<'a>(
        &mut self,
        fields: Vec<(Name, &'a Syntax)>,
        name: &Name,
        domain: Expr,
        sources: &[Typed],
        ellipsis: bool,
        target: RecordTarget,
    ) -> Result<RecordStep<'a>, NatDefinitionElabError> {
        let mut projected = Vec::new();
        for source in sources {
            self.tick()?;
            match self.record_field_from_record(source.clone(), name) {
                Ok(value) => projected.push(value),
                Err(NatDefinitionElabError::Inference(SourceInferenceError::RecordTerm(
                    RecordTermError::UnknownField(_),
                ))) => {}
                Err(problem) => return Err(problem),
            }
        }
        Ok(RecordStep::Nested {
            parts: RecordParts {
                fields,
                annotation: None,
                sources: Vec::new(),
                ellipsis,
            },
            domain,
            sources: projected,
            target,
        })
    }

    pub(super) fn start_record<'a>(
        &mut self,
        parts: RecordParts<'a>,
        expected: Option<Expr>,
        sources: Vec<Typed>,
    ) -> Result<RecordBuild<'a>, NatDefinitionElabError> {
        let empty_braces = parts.is_empty_braces();
        let (frame, structures) = self.start_record_frame(parts, expected, sources)?;
        if let Some(layout) = self.imported_record_layout(&frame, structures)? {
            return Ok(RecordBuild {
                frames: Vec::new(),
                imported: Some(self.start_imported_record(frame, layout)?),
                empty_braces,
            });
        }
        Ok(RecordBuild {
            frames: vec![frame],
            imported: None,
            empty_braces,
        })
    }

    /// Prepare the choice between the two readings of `{}` at a known type. `None` when the
    /// type is not known yet, where the structure reading decides how to postpone, and when
    /// `EmptyCollection` is not in scope, where that reading is the only one.
    pub(super) fn begin_empty_braces(
        &mut self,
        expected: &Expr,
        tasks: usize,
        values: usize,
    ) -> Result<Option<EmptyBraces>, NatDefinitionElabError> {
        let notation = Name::from_components(["EmptyCollection", "emptyCollection"]);
        if !self.txn.env.contains(&notation)
            || self.application_type_unavailable(expected)?.is_some()
        {
            return Ok(None);
        }
        Ok(Some(EmptyBraces {
            context: Box::new(self.clone()),
            expected: expected.clone(),
            structure: None,
            tasks,
            values,
        }))
    }

    /// Whether `{}` that elaborated as the empty structure instance of `type_` is ambiguous at
    /// the pin. There `{}` is a `choice` between that instance and `∅`
    /// (`EmptyCollection.emptyCollection`, vendored `Init/Core.lean`), and when both elaborate the
    /// pin reports `Ambiguous term` rather than picking one (`elab_fail/emptyc.lean`). The
    /// instance search is tried and rolled back; a resource stop is not read as an answer.
    pub(super) fn empty_braces_ambiguous(
        &mut self,
        type_: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        let class = Name::from_components(["EmptyCollection"]);
        if !self.txn.env.contains(&class) {
            return Ok(false);
        }
        let saved = self.clone();
        let result = (|| -> Result<bool, NatDefinitionElabError> {
            let target = self.instantiate(type_)?;
            // The instance search fixes `EmptyCollection`'s universe, as elaborating `∅` does.
            let universe = self.level()?;
            let goal = Expr::app(Expr::const_(class, vec![universe]), target);
            let hole = self.instance_hole(goal)?;
            match self.resolve_instances(false) {
                Ok(_) => Ok(!self.instantiate(&hole)?.has_expr_mvar()),
                Err(problem) if super::tactics::backtrack::recoverable(&problem) => Ok(false),
                Err(problem) => Err(problem),
            }
        })();
        *self = saved;
        result
    }

    fn start_record_frame<'a>(
        &mut self,
        parts: RecordParts<'a>,
        expected: Option<Expr>,
        sources: Vec<Typed>,
    ) -> Result<(RecordFrame<'a>, ImportedStructures), NatDefinitionElabError> {
        self.flush(false)?;
        let expected = self.record_expected_type(expected, &sources)?;
        let target = self.whnf(&expected)?;
        let mut head = &target;
        let mut arguments = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            self.tick()?;
            arguments.push(a.clone());
            head = f;
        }
        arguments.reverse();
        let ExprNode::Const { name, levels } = head.node() else {
            return Err(error(RecordTermError::ExpectedRecordType));
        };
        let structures = ImportedStructures::read(&self.txn.env)
            .map_err(|e| failure(SourceInferenceError::Record(e)))?;
        if structures.get(name).is_none() {
            return Err(error(RecordTermError::ExpectedRecordType));
        }
        let Some(ConstantInfo::Induct(family)) = self.txn.env.find(name).cloned() else {
            return Err(error(RecordTermError::ExpectedRecordType));
        };
        if family.is_rec
            || family.is_unsafe
            || family.num_indices != 0
            || family.ctors.len() != 1
            || arguments.len() != family.num_params as usize
            || levels.len() != family.base.level_params.len()
        {
            return Err(error(RecordTermError::ExpectedRecordType));
        }
        let Some(ConstantInfo::Ctor(ctor)) = self.txn.env.find(&family.ctors[0]).cloned() else {
            return Err(error(RecordTermError::ExpectedRecordType));
        };
        if ctor.is_unsafe || ctor.induct != *name || ctor.num_params != family.num_params {
            return Err(error(RecordTermError::ExpectedRecordType));
        }
        self.require_private_member_access(&ctor.base.name)?;
        let mut constructor = Typed {
            value: Expr::const_(ctor.base.name.clone(), levels.clone()),
            type_: self.instantiate_params(&ctor.base.type_, &ctor.base.level_params, levels)?,
        };
        for arg in arguments {
            self.tick()?;
            let type_ = self.whnf(&constructor.type_)?;
            let ExprNode::ForallE { body, .. } = type_.node() else {
                return Err(failure(SourceInferenceError::Scope));
            };
            constructor.type_ = self.substitute(body, &arg)?;
            constructor.value = Expr::app(constructor.value, arg);
        }
        // Check the complete label inventory before elaborating any field.
        // Validation walks binder bodies without reducing open bound variables.
        let mut known = std::collections::HashSet::new();
        let mut cursor = &constructor.type_;
        for _ in 0..ctor.num_fields {
            self.tick()?;
            let ExprNode::ForallE {
                binder_name, body, ..
            } = cursor.node()
            else {
                return Err(failure(SourceInferenceError::Scope));
            };
            if !known.insert(binder_name.clone()) {
                return Err(error(RecordTermError::ExpectedRecordType));
            }
            cursor = body;
        }
        let inherited = RecordParents::read(&self.txn.env)
            .map_err(|e| failure(SourceInferenceError::Record(e)))?;
        let mut parents = HashMap::new();
        let mut known_subobjects = HashMap::<Name, Name>::new();
        let mut remaining = RecordBudget::default().max_nodes;
        let physical = direct_fields(&self.txn.env, name, &mut remaining)
            .map_err(|e| failure(SourceInferenceError::Record(e)))?;
        for parent in inherited.parents(name) {
            if let Some((label, _)) = physical.get(parent.field as usize) {
                known_subobjects.insert(label.clone(), parent.parent.clone());
            }
        }
        for parent in inherited.parents(name) {
            self.tick()?;
            let (label, _) = physical
                .get(parent.field as usize)
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            let fields = inherited
                .fields(&self.txn.env, &parent.parent, RecordBudget::default())
                .map_err(|e| failure(SourceInferenceError::Record(e)))?;
            let mut labels = Vec::with_capacity(fields.len());
            for field in fields {
                self.tick()?;
                let subobject_target = field.path.last().and_then(|(owner, idx)| {
                    inherited
                        .parents(owner)
                        .iter()
                        .find(|p| p.field == *idx)
                        .map(|p| p.parent.clone())
                });
                if !known.insert(field.name.clone()) {
                    // Allow diamond-shared subobject labels pointing to the same parent
                    // structure (e.g., `Std.LawfulIdentity`'s `toLeftIdentity` reachable via
                    // both `toIdentity` and `toLawfulLeftIdentity`), while rejecting colliding
                    // leaf fields or subobjects targeting distinct structures.
                    if subobject_target.is_none()
                        || known_subobjects.get(&field.name) != subobject_target.as_ref()
                    {
                        return Err(error(RecordTermError::DuplicateField(field.name)));
                    }
                } else if let Some(target) = subobject_target {
                    known_subobjects.insert(field.name.clone(), target);
                }
                labels.push(field.name);
            }
            parents.insert(label.clone(), labels);
        }
        let mut fields = HashMap::new();
        for (path, syntax) in parts.fields {
            let (label, rest) = self.record_field_path(name, &inherited, &structures, &path)?;
            if !known.contains(&label) {
                return Err(error(RecordTermError::UnknownField(label)));
            }
            match fields.entry(label.clone()) {
                std::collections::hash_map::Entry::Vacant(entry) => {
                    entry.insert(if rest.is_anonymous() {
                        RecordField::Value(syntax)
                    } else {
                        RecordField::Nested(vec![(rest, syntax)])
                    });
                }
                std::collections::hash_map::Entry::Occupied(mut entry) => {
                    // Whole-field and nested assignments conflict in either
                    // order. Nested siblings merge in source order and are
                    // validated again against their own expected record type.
                    if let RecordField::Nested(nested) = entry.get_mut()
                        && !rest.is_anonymous()
                    {
                        nested.push((rest, syntax));
                    } else {
                        return Err(error(RecordTermError::DuplicateField(label)));
                    }
                }
            }
        }
        for (parent, labels) in &parents {
            self.tick()?;
            // Supplying a whole parent and any of its flattened fields is a
            // duplicate even when that field came from a nested path.
            if fields.contains_key(parent) && labels.iter().any(|label| fields.contains_key(label))
            {
                return Err(error(RecordTermError::DuplicateField(parent.clone())));
            }
        }
        let registry = crate::records::defaults::RecordDefaults::read(&self.txn.env)
            .map_err(|e| failure(SourceInferenceError::Record(e)))?;
        let defaults = (0..ctor.num_fields)
            .map(|field| registry.helper(name, field).cloned())
            .collect();
        let levels = levels.clone();
        // A local record is already shared. Bind every other source exactly
        // once, even when unused (StructInst.expandNonAtomicExplicitSources).
        let saved_lctx = self.txn.lctx.clone();
        let mut source_bindings = Vec::new();
        let mut bound_sources = Vec::new();
        for source in sources {
            self.tick()?;
            let type_ = self.whnf(&source.type_)?;
            let mut head = &type_;
            let mut params = 0_u32;
            while let ExprNode::App { f, .. } = head.node() {
                self.tick()?;
                params = params
                    .checked_add(1)
                    .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
                head = f;
            }
            let ExprNode::Const { name, levels } = head.node() else {
                return Err(error(RecordTermError::ExpectedRecordType));
            };
            if structures.get(name).is_none()
                || !matches!(self.txn.env.find(name), Some(ConstantInfo::Induct(family))
                if !family.is_unsafe && !family.is_rec && family.num_indices == 0
                && family.ctors.len() == 1 && params == family.num_params
                && levels.len() == family.base.level_params.len())
            {
                return Err(error(RecordTermError::ExpectedRecordType));
            }
            if let ExprNode::FVar { id } = source.value.node()
                && self.txn.lctx.find(id).is_some()
            {
                bound_sources.push(source);
                continue;
            }
            let id = FVarId(self.fresh_name()?);
            let user_name = self.fresh_inaccessible(&Name::from_components(["__src"]))?;
            // StructInst.expandNonAtomicExplicitSources introduces this let
            // as an implementation detail. Keep the hygienic identity so a
            // user parameter with the same spelling remains visible.
            self.hidden_generated_locals.insert(user_name.clone());
            self.txn
                .lctx
                .add_let(id.clone(), user_name, source.type_.clone(), source.value);
            source_bindings.push(
                self.txn
                    .lctx
                    .find(&id)
                    .expect("inserted source binding")
                    .clone(),
            );
            bound_sources.push(Typed {
                value: Expr::fvar(id),
                type_: source.type_,
            });
        }
        Ok((
            RecordFrame {
                parents,
                return_codomain: None,
                fields,
                constructor,
                remaining: ctor.num_fields,
                expected,
                sources: bound_sources,
                source_bindings,
                saved_lctx,
                defaults,
                levels,
                ellipsis: parts.ellipsis,
                auto_parameters: Vec::new(),
            },
            structures,
        ))
    }

    /// An unresolved expected type does not hide the update source's structure.
    /// Only its identity is inherited: the pin's `getStructName`/`mkCtorHeader`
    /// makes fresh parameters, so replacing a `Box Nat` field may produce a
    /// `Box String`, and copied fields constrain the parameters they retain.
    fn record_expected_type(
        &mut self,
        expected: Option<Expr>,
        sources: &[Typed],
    ) -> Result<Expr, NatDefinitionElabError> {
        if let Some(expected) = &expected {
            let target = self.whnf(expected)?;
            let mut head = &target;
            while let ExprNode::App { f, .. } = head.node() {
                self.tick()?;
                head = f;
            }
            if matches!(head.node(), ExprNode::Const { .. }) {
                // A concrete expected type wins over every source, including
                // the error when that type is not a structure.
                return Ok(expected.clone());
            }
        }
        let source = sources
            .first()
            .ok_or_else(|| error(RecordTermError::ExpectedRecordType))?;
        let source_type = self.whnf(&source.type_)?;
        let mut head = &source_type;
        while let ExprNode::App { f, .. } = head.node() {
            self.tick()?;
            head = f;
        }
        let ExprNode::Const { name, .. } = head.node() else {
            return Err(error(RecordTermError::ExpectedRecordType));
        };
        let Some(ConstantInfo::Induct(family)) = self.txn.env.find(name) else {
            return Err(error(RecordTermError::ExpectedRecordType));
        };
        let parameters = family.num_params;
        let mut target = self.constant(name)?;
        for _ in 0..parameters {
            self.tick()?;
            let type_ = self.whnf(&target.type_)?;
            let ExprNode::ForallE {
                binder_type,
                binder_info,
                body,
                ..
            } = type_.node()
            else {
                return Err(error(RecordTermError::ExpectedRecordType));
            };
            let argument = if *binder_info == BinderInfo::InstImplicit {
                self.instance_hole(binder_type.clone())?
            } else {
                self.hole(binder_type.clone())?
            };
            target.type_ = self.substitute(body, &argument)?;
            target.value = Expr::app(target.value, argument);
        }
        if let Some(expected) = expected {
            // Keep the surrounding declaration/application's obligation.
            // Inference from a source must never discard a conflicting hint.
            self.constrain_type(&target.value, &expected)?;
        }
        Ok(target.value)
    }

    pub(super) fn next_record_field<'a>(
        &mut self,
        state: &mut RecordBuild<'a>,
    ) -> Result<RecordStep<'a>, NatDefinitionElabError> {
        if let Some(imported) = &mut state.imported {
            return self.next_imported_record_field(imported);
        }
        loop {
            self.tick()?;
            let frame = state
                .frames
                .last_mut()
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            let mut parent = None;
            if frame.remaining != 0 {
                let type_ = self.whnf(&frame.constructor.type_)?;
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } = type_.node()
                else {
                    return Err(failure(SourceInferenceError::Scope));
                };
                if let Some(labels) = frame.parents.get(binder_name).cloned() {
                    parent = Some((labels, binder_type.clone(), body.clone(), *binder_info));
                }
            }
            let explicit_inherited = parent.as_ref().is_some_and(|(labels, _, _, _)| {
                labels.iter().any(|label| frame.fields.contains_key(label))
            });
            if !explicit_inherited {
                match self.next_physical_record_field(frame) {
                    Ok(RecordStep::Complete(term)) => {
                        let finished = state
                            .frames
                            .pop()
                            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                        let Some(codomain) = finished.return_codomain else {
                            return Ok(RecordStep::Complete(term));
                        };
                        self.accept_record_field(
                            state,
                            &RecordTarget::Constructor(codomain),
                            term,
                        )?;
                        continue;
                    }
                    // Copy a whole available parent before considering defaults:
                    // reconstructing it unnecessarily can change dependent types.
                    Err(NatDefinitionElabError::Inference(SourceInferenceError::RecordTerm(
                        RecordTermError::MissingField(_),
                    ))) if parent.is_some() => {}
                    result => return result,
                }
            }
            let (labels, domain, codomain, style) =
                parent.ok_or_else(|| failure(SourceInferenceError::Scope))?;
            if !explicit_inherited && style == BinderInfo::InstImplicit {
                // Omitted class parents may use an available dictionary. Probe
                // transactionally so a failed search cannot constrain a later
                // structural initializer or refund the work it already spent.
                let mut trial = self.clone();
                let attempt = (|| {
                    trial.flush(false)?;
                    let registry = trial
                        .registry_cache
                        .read_with_scopes(&trial.txn.env, &trial.source_scope.instance_scopes)
                        .map_err(instances::registry_error)?;
                    let saved = trial.txn.lctx.clone();
                    let suspended = std::mem::take(&mut trial.equations);
                    let hole = trial.instance_hole(domain.clone())?;
                    let ExprNode::MVar { id } = hole.node() else {
                        unreachable!("fresh parent instance hole");
                    };
                    // Pinned StructInst.trySynthParent uses trySynthInstance:
                    // a missing optional parent dictionary permits structural
                    // defaults. It is not a required synthetic instance goal,
                    // whose concrete failure resolve_instances must report.
                    if trial.search_instance(id.clone(), &registry)?
                        != instances::SearchResult::Solved
                    {
                        return Ok(None);
                    }
                    trial.txn.lctx = saved;
                    trial.equations.extend(suspended);
                    let value = trial.instantiate(&hole)?;
                    Ok::<_, NatDefinitionElabError>(
                        (!value.has_expr_mvar() && !value.has_level_mvar()).then_some(Typed {
                            value,
                            type_: domain.clone(),
                        }),
                    )
                })();
                self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
                if let Some(value) = attempt? {
                    *self = trial;
                    return Ok(RecordStep::Copy {
                        value,
                        target: RecordTarget::Constructor(codomain),
                    });
                }
            }
            let frame = state.frames.last_mut().expect("active record frame");
            let mut fields = Vec::new();
            for label in labels {
                self.tick()?;
                if let Some(field) = frame.fields.remove(&label) {
                    match field {
                        RecordField::Value(syntax) => fields.push((label, syntax)),
                        RecordField::Nested(nested) => {
                            for (path, syntax) in nested {
                                self.tick()?;
                                fields.push((label.append_core(&path), syntax));
                            }
                        }
                    }
                }
            }
            let sources = frame.sources.clone();
            let ellipsis = frame.ellipsis;
            if state.frames.len() >= RecordBudget::default().max_binders {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            let (mut child, _) = self.start_record_frame(
                RecordParts {
                    fields,
                    annotation: None,
                    sources: Vec::new(),
                    ellipsis,
                },
                Some(domain),
                sources,
            )?;
            child.return_codomain = Some(codomain);
            state.frames.push(child);
        }
    }

    fn close_record_sources(
        &mut self,
        frame: &RecordFrame<'_>,
        mut term: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        for local in frame.source_bindings.iter().rev() {
            self.tick()?;
            let type_ = self.instantiate(&local.type_)?;
            let value = self.instantiate(local.value.as_ref().expect("record source is a let"))?;
            let bind = |body| {
                Expr::let_e(
                    local.user_name.clone(),
                    type_.clone(),
                    value.clone(),
                    body,
                    false,
                )
            };
            term.value = bind(
                term.value
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
            );
            let abstracted_type = term
                .type_
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            if abstracted_type != term.type_ {
                term.type_ = bind(abstracted_type);
            }
        }
        self.txn.lctx = frame.saved_lctx.clone();
        Ok(term)
    }

    fn next_physical_record_field<'a>(
        &mut self,
        state: &mut RecordFrame<'a>,
    ) -> Result<RecordStep<'a>, NatDefinitionElabError> {
        self.tick()?;
        if state.remaining == 0 {
            if !state.fields.is_empty() {
                return Err(failure(SourceInferenceError::Scope));
            }
            self.finish_auto_parameters(std::mem::take(&mut state.auto_parameters))?;
            let mut term = self.finish_term(state.constructor.clone(), Some(&state.expected))?;
            term.value = self.instantiate(&term.value)?;
            term.type_ = self.instantiate(&term.type_)?;
            return self
                .close_record_sources(state, term)
                .map(RecordStep::Complete);
        }
        let type_ = self.whnf(&state.constructor.type_)?;
        let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = type_.node()
        else {
            return Err(failure(SourceInferenceError::Scope));
        };
        let Some(field) = state.fields.remove(binder_name) else {
            // Source order is semantic: the first source providing a field wins.
            // Copied fields remain real constructor arguments; K1 checks any
            // dependency invalidated by a preceding explicit replacement.
            for source in &state.sources {
                match self.record_field_from_record(source.clone(), binder_name) {
                    Ok(value) => {
                        let value = self.finish_term(value, Some(binder_type))?;
                        return Ok(RecordStep::Copy {
                            value,
                            target: RecordTarget::Constructor(body.clone()),
                        });
                    }
                    Err(NatDefinitionElabError::Inference(SourceInferenceError::RecordTerm(
                        RecordTermError::UnknownField(_),
                    ))) => {}
                    Err(error) => return Err(error),
                }
            }
            if *binder_info != BinderInfo::InstImplicit
                && let Some(tactic) = optional::auto_tactic(binder_type)
            {
                let domain = self.projection_domain(binder_type.clone())?;
                let parameter = self.defer_auto_parameter(tactic, domain.clone())?;
                let value = Typed {
                    value: parameter.value(),
                    type_: domain,
                };
                state.auto_parameters.push(parameter);
                return Ok(RecordStep::Copy {
                    value,
                    target: RecordTarget::Constructor(body.clone()),
                });
            }
            let index = state
                .defaults
                .len()
                .checked_sub(state.remaining as usize)
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            if let Some(helper) = &state.defaults[index] {
                let Some(ConstantInfo::Defn(definition)) = self.txn.env.find(helper).cloned()
                else {
                    return Err(failure(SourceInferenceError::Scope));
                };
                let mut value = Typed {
                    // The pin's instantiateStructDefaultValueFn? instantiates
                    // the registered helper's checked body, rather than leaving
                    // an application of its semireducible name. Later fields
                    // must see the actual chosen value at their expected type,
                    // without changing ordinary instance-search transparency.
                    value: self.instantiate_params(
                        &definition.value,
                        &definition.base.level_params,
                        &state.levels,
                    )?,
                    type_: self.instantiate_params(
                        &definition.base.type_,
                        &definition.base.level_params,
                        &state.levels,
                    )?,
                };
                // Explicitly supply the actual parameters and preceding values,
                // including instance parameters. Never re-search a dictionary.
                let mut arguments = Vec::new();
                let mut head = &state.constructor.value;
                while let ExprNode::App { f, a } = head.node() {
                    self.tick()?;
                    arguments.push(a.clone());
                    head = f;
                }
                for argument in arguments.into_iter().rev() {
                    self.tick()?;
                    let type_ = self.whnf(&value.type_)?;
                    let ExprNode::ForallE { body, .. } = type_.node() else {
                        return Err(failure(SourceInferenceError::Scope));
                    };
                    value.type_ = self.substitute(body, &argument)?;
                    let ExprNode::Lam { body, .. } = value.value.node() else {
                        return Err(failure(SourceInferenceError::Scope));
                    };
                    value.value = self.substitute(body, &argument)?;
                }
                let value = self.finish_term(value, Some(binder_type))?;
                return Ok(RecordStep::Copy {
                    value,
                    target: RecordTarget::Constructor(body.clone()),
                });
            }
            if let Some(value) = self.physical_record_default(state, binder_name)? {
                let value = self.finish_term(value, Some(binder_type))?;
                return Ok(RecordStep::Copy {
                    value,
                    target: RecordTarget::Constructor(body.clone()),
                });
            }
            // Parent fields are rebuilt from their leaves by the outer frame.
            if state.ellipsis && !state.parents.contains_key(binder_name) {
                let domain = self.projection_domain(binder_type.clone())?;
                let value = if *binder_info == BinderInfo::InstImplicit {
                    self.instance_hole(domain.clone())?
                } else {
                    self.hole(domain.clone())?
                };
                return Ok(RecordStep::Copy {
                    value: Typed {
                        value,
                        type_: domain,
                    },
                    target: RecordTarget::Constructor(body.clone()),
                });
            }
            return Err(error(RecordTermError::MissingField(binder_name.clone())));
        };
        match field {
            RecordField::Value(syntax) => Ok(RecordStep::Field {
                syntax,
                domain: binder_type.clone(),
                target: RecordTarget::Constructor(body.clone()),
            }),
            RecordField::Nested(fields) => self.nested_record_field(
                fields,
                binder_name,
                binder_type.clone(),
                &state.sources,
                state.ellipsis,
                RecordTarget::Constructor(body.clone()),
            ),
        }
    }

    pub(super) fn accept_record_field(
        &mut self,
        state: &mut RecordBuild<'_>,
        target: &RecordTarget,
        value: Typed,
    ) -> Result<(), NatDefinitionElabError> {
        self.tick()?;
        if let Some(imported) = &mut state.imported {
            let RecordTarget::Imported(index) = target else {
                return Err(failure(SourceInferenceError::Scope));
            };
            return self.accept_imported_record_field(imported, *index, value);
        }
        let RecordTarget::Constructor(codomain) = target else {
            return Err(failure(SourceInferenceError::Scope));
        };
        let state = state
            .frames
            .last_mut()
            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
        state.constructor.type_ = self.substitute(codomain, &value.value)?;
        state.constructor.value = Expr::app(state.constructor.value.clone(), value.value);
        state.remaining -= 1;
        Ok(())
    }
}

/// A projection's field: an identifier, or a `fieldIdx` numeral read as `Name::num`.
pub(super) fn projection_field(syntax: &Syntax) -> Result<Name, NatDefinitionElabError> {
    match syntax {
        Syntax::Ident { val, .. } => Ok(val.clone()),
        Syntax::Node { kind, args, .. }
            if kind == &Name::str(Name::anonymous(), "fieldIdx") && args.len() == 1 =>
        {
            let Syntax::Atom { val, .. } = &args[0] else {
                return Err(failure(SourceInferenceError::Scope));
            };
            val.parse::<u64>()
                .ok()
                .filter(|index| *index > 0)
                .map(|index| Name::num(Name::anonymous(), index))
                .ok_or_else(|| failure(SourceInferenceError::Scope))
        }
        _ => Err(failure(SourceInferenceError::Scope)),
    }
}
