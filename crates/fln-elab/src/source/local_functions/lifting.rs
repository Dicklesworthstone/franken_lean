//! Named, closed candidates for let-rec/where helpers. No environment mutation.
//! The inlined owner remains the same checked term; these independently checked
//! closures expose the pin's owner.helper source interface after admission.
use super::*;
use fln_syntax::source::{ByteSpan, SourceInfo};
use std::collections::HashMap;

pub(in crate::source) const MAX_LIFTED_FUNCTIONS: usize = 256;

/// A compiler-issued matrix row and a real source identifier within it. Neither
/// matching names nor synthetic/default positions identify one declaration.
#[derive(Clone, PartialEq, Eq)]
struct Origin {
    row: Name,
    identifier: ByteSpan,
}

#[derive(Clone, Default)]
pub(in crate::source) struct Lifting {
    pub parent: Option<Name>,
    /// The typed self of the initial ordinary let-rec candidate. Delayed
    /// notation may omit this provisional capture only while retaining an
    /// independent obligation that its eventual value does not read it.
    pub active_local_self: Option<FVarId>,
    names: HashSet<Name>,
    origins: HashMap<Name, Origin>,
    matrix_rows: HashSet<Name>,
    pub active_matrix_row: Option<Name>,
    pub(super) closed: Vec<Closed>,
    pub(super) body_syntaxes: HashMap<Name, Syntax>,
    pub(in crate::source) reducibilities: Vec<(Name, crate::reducibility::Reducibility)>,
    pub(in crate::source) equation_infos: Vec<equation_theorems::journal::Record>,
    /// How many deferred functions belong to the terms around the well-founded local
    /// being elaborated; completing that local leaves them alone.
    pub first_deferred: usize,
    /// Every closure is inlined into a temporary view of the declaration, which nothing
    /// is published from (`with_closed_local_function_header`).
    pub(super) inspecting: bool,
    /// The universe parameters the owner shares with its published well-founded locals.
    pub levels: Option<Vec<Name>>,
    /// The names of those locals, whose applications `beta_reduce_local_applications` reduces.
    pub(super) group: HashSet<Name>,
    /// Those locals' executable companions, admitted after the owner.
    pub(super) companions: Vec<Declaration>,
}

#[derive(Clone)]
pub(super) struct Closed {
    pub name: Name,
    pub term: Typed,
    pub context: LocalContext,
    pub attributes: scope::simp::LocalAttributes,
}

impl Lifting {
    /// Each lifted function's type and value.
    pub fn roots(&self) -> impl Iterator<Item = [Expr; 2]> + '_ {
        self.closed
            .iter()
            .map(|closed| [closed.term.type_.clone(), closed.term.value.clone()])
    }

    /// Whether `name` is that of one of these functions.
    pub fn declares(&self, name: &Name) -> bool {
        self.names.contains(name)
    }
}

impl Context {
    pub(in crate::source) fn register_local_function_row(
        &mut self,
        row: &Name,
    ) -> Result<(), NatDefinitionElabError> {
        self.tick()?;
        self.local_function_lifting.matrix_rows.insert(row.clone());
        Ok(())
    }

    pub(in crate::source) fn enter_local_function_row(&mut self, row: &Name) -> Option<Name> {
        let row = self
            .local_function_lifting
            .matrix_rows
            .contains(row)
            .then(|| row.clone());
        std::mem::replace(&mut self.local_function_lifting.active_matrix_row, row)
    }

    pub(super) fn reserve_local_function_name(
        &mut self,
        short: &Name,
        identifier: &Syntax,
    ) -> Result<Option<Name>, NatDefinitionElabError> {
        self.tick()?;
        // An enclosing structural/well-founded lowering may elaborate the
        // same source twice and specialize it to private recursion callbacks.
        // Those compiler-local closures retain the existing inline behavior;
        // they are not a sound owner.helper interface without closure of the
        // enclosing recursive group. Do not publish a specialized impostor.
        if self.recursion.is_some()
            || self.well_founded.is_some()
            || self.mutual_structural_member.is_some()
        {
            return Ok(None);
        }
        let Some(parent) = &self.local_function_lifting.parent else {
            return Ok(None);
        };
        let mut name = parent.append_core(short);
        if self.collect_partial_locals() && self.auxiliary_declarations_are_private() {
            let user = self.auxiliary_user_name(&name)?;
            name = self.source_scope.private_name(&user);
        }
        let origin = if self.collect_partial_locals()
            && let Some(row) = self.local_function_lifting.active_matrix_row.clone()
            && let Syntax::Ident {
                info: SourceInfo::Original { pos, end_pos, .. },
                ..
            } = identifier
            && pos < end_pos
        {
            Some(Origin {
                row,
                identifier: ByteSpan::new(*pos, *end_pos)
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?,
            })
        } else {
            None
        };
        let repeated = self.local_function_lifting.names.contains(&name);
        if self.txn.env.contains(&name)
            || repeated
                && !origin.as_ref().is_some_and(|origin| {
                    self.local_function_lifting.origins.get(&name) == Some(origin)
                })
        {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "a fresh local recursive declaration name",
            });
        }
        if !repeated {
            if self.local_function_lifting.names.len() >= MAX_LIFTED_FUNCTIONS {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            self.local_function_lifting.names.insert(name.clone());
            if let Some(origin) = origin {
                self.local_function_lifting
                    .origins
                    .insert(name.clone(), origin);
            }
        }
        Ok(Some(name))
    }

    pub(in crate::source) fn lift_local_functions(
        &mut self,
        owner: &Declaration,
    ) -> Result<Vec<Declaration>, NatDefinitionElabError> {
        let safety = match owner {
            Declaration::Defn(value) => value.safety,
            Declaration::Thm(_) | Declaration::Opaque(_) | Declaration::Axiom(_) => {
                DefinitionSafety::Safe
            }
            _ if self.local_function_lifting.closed.is_empty() => return Ok(Vec::new()),
            _ => {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "local helper lifting for an independently checked declaration",
                });
            }
        };
        let closed = std::mem::take(&mut self.local_function_lifting.closed);
        let body_syntaxes = std::mem::take(&mut self.local_function_lifting.body_syntaxes);
        let mut result = Vec::new();
        let mut lifted_defs: Vec<(DefinitionVal, Option<(Expr, matcher::journal::Row)>)> =
            Vec::new();
        for Closed {
            name,
            term,
            context,
            attributes,
        } in closed
        {
            self.tick()?;
            let mut term = self.finish(term)?;
            term.value = self.beta_reduce_local_applications(&term.value)?;
            let captures = self.close_over_captures(&mut term, &context)?;
            let capture_count = captures.len();
            // Explicit parameters belong to the owner, not every helper.
            // An unused owner universe must not force an unused-helper error.
            let explicit = self.explicit_levels;
            self.explicit_levels = 0;
            let level_params = self.declaration_levels(&[term.type_.clone(), term.value.clone()]);
            self.explicit_levels = explicit;
            let level_params = level_params?;
            let base = ConstantVal {
                name: name.clone(),
                level_params,
                type_: term.type_,
            };
            let sort = self
                .known_type(&base.type_)?
                .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
            let proof = matches!(self.whnf(&sort)?.node(), ExprNode::Sort { level } if level.is_always_zero());
            if proof && safety == DefinitionSafety::Safe {
                if attributes.reducibility.is_some() || attributes.inlining {
                    return Err(NatDefinitionElabError::UnexpectedSyntax {
                        expected: "reducibility or inlining attribute on a data local definition",
                    });
                }
                result.push(Declaration::Thm(fln_env::constants::TheoremVal {
                    base,
                    value: term.value,
                    all: vec![name],
                }));
            } else {
                if let Some(status) = attributes.reducibility {
                    self.local_function_lifting
                        .reducibilities
                        .push((name.clone(), status));
                }
                let mut helper_def = DefinitionVal {
                    base,
                    value: term.value,
                    hints: ReducibilityHints::Regular(1),
                    safety,
                    all: vec![name],
                };
                let mut helper_sunfold_matcher = None;
                if let Some(body_syntax) = body_syntaxes.get(&helper_def.base.name) {
                    helper_sunfold_matcher =
                        self.helper_equations(&mut helper_def, body_syntax, capture_count)?;
                }
                if attributes.macro_inline {
                    helper_def.value = self
                        .mark_source_recursors(&helper_def.value, &self.source_recursors.clone())?;
                }
                self.abstract_helper_proofs(&mut helper_def, helper_sunfold_matcher.as_mut())?;
                if helper_def.safety == DefinitionSafety::Safe {
                    lifted_defs.push((helper_def.clone(), helper_sunfold_matcher));
                }
                result.push(Declaration::Defn(helper_def));
            }
        }
        // Admit `<f>._sunfold` beside every non-Prop-typed safe structurally recursive
        // definition and lifted `let rec` helper
        // (`Lean/Elab/PreDefinition/Structural/SmartUnfolding.lean:66-74`),
        // after the helper/owner itself has been admitted so self-calls resolve.
        for (helper_def, helper_sunfold_matcher) in &mut lifted_defs {
            if !self
                .txn
                .env
                .contains(&Name::str(helper_def.base.name.clone(), "_sunfold"))
                && !self.is_prop_typed_definition(helper_def)
                && let Some(compiled) =
                    super::super::recursion::structural_smart_unfolding(&self.txn.env, helper_def)
            {
                let sunfold = if let Some((matcher_value, row)) = helper_sunfold_matcher.take()
                    && let Some(matched) =
                        super::super::recursion::structural_smart_unfolding_from_matcher(
                            &self.txn.env,
                            helper_def,
                            &matcher_value,
                            &row,
                        ) {
                    matched
                } else {
                    compiled
                };
                result.push(Declaration::Defn(sunfold));
            }
        }
        if let Declaration::Defn(definition) = owner
            && definition.safety == DefinitionSafety::Safe
            && !self
                .txn
                .env
                .contains(&Name::str(definition.base.name.clone(), "_sunfold"))
            && !self.is_prop_typed_definition(definition)
            && let Some(compiled) =
                super::super::recursion::structural_smart_unfolding(&self.txn.env, definition)
        {
            let sunfold = if self.matcher_state.is_some()
                && let Some(state) = self.seldom.matcher_state.as_mut()
                && let Some((matcher_value, row)) = state.sunfold_matcher.take()
                && let Some(matched) =
                    super::super::recursion::structural_smart_unfolding_from_matcher(
                        &self.txn.env,
                        definition,
                        &matcher_value,
                        &row,
                    ) {
                state.compiled_sunfold = Some(compiled);
                matched
            } else {
                compiled
            };
            result.push(Declaration::Defn(sunfold));
        }
        // Structural definitions' executable companions (`<f>._unsafe_rec`) are admitted
        // after every lifted helper their original body may call (`Structural/Main.lean:198`,
        // `shouldGenCodeFor`: every safe non-theorem, non-noncomputable structural `def`).
        if !self.declaration_is_noncomputable {
            for (helper_def, _) in &lifted_defs {
                if !self
                    .txn
                    .env
                    .contains(&Name::str(helper_def.base.name.clone(), "_unsafe_rec"))
                    && let Some(companion) =
                        super::super::recursion::structural_companion(helper_def)
                {
                    result.push(Declaration::Mutual(vec![companion]));
                }
            }
            if let Declaration::Defn(definition) = owner
                && definition.safety == DefinitionSafety::Safe
                && !self
                    .txn
                    .env
                    .contains(&Name::str(definition.base.name.clone(), "_unsafe_rec"))
                && let Some(companion) = super::super::recursion::structural_companion(definition)
            {
                result.push(Declaration::Mutual(vec![companion]));
            }
        }
        result.append(&mut self.local_function_lifting.companions);
        if let Declaration::Defn(definition) = owner
            && definition.safety == DefinitionSafety::Safe
            && let Some(companion) = self.close_well_founded_executable(definition)?
        {
            result.push(Declaration::Mutual(vec![companion]));
        }
        Ok(result)
    }

    /// Close a helper over the locals of its saved telescope that it reads, and
    /// return them, outermost first.
    pub(super) fn close_over_captures(
        &mut self,
        term: &mut Typed,
        context: &LocalContext,
    ) -> Result<Vec<LocalDecl>, NatDefinitionElabError> {
        // Instance synthesis in the continuation can reveal captures that
        // were absent when the opaque local value was first produced.
        // Recompute transitive captures against its exact saved telescope.
        let mut reads = self.elimination_reads(&term.value)?;
        reads.extend(self.elimination_reads(&term.type_)?);
        let mut captures = Vec::new();
        for local in context.decls().iter().rev() {
            self.tick()?;
            if reads.contains(&local.id) {
                // A captured `let` becomes a parameter too, so its value is not read.
                let domain = self.instantiate(&local.type_)?;
                reads.extend(self.elimination_reads(&domain)?);
                captures.push(local.clone());
            }
        }
        for local in &captures {
            self.tick()?;
            let domain = self.instantiate(&local.type_)?;
            term.value = Expr::lam(
                local.user_name.clone(),
                domain.clone(),
                term.value
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                local.binder_info,
            );
            term.type_ = Expr::forall_e(
                local.user_name.clone(),
                domain,
                term.type_
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                local.binder_info,
            );
        }
        if term.value.has_fvar()
            || term.type_.has_fvar()
            || term.value.has_loose_bvars()
            || term.type_.has_loose_bvars()
        {
            return Err(failure(SourceInferenceError::Scope));
        }
        captures.reverse();
        Ok(captures)
    }

    /// Record a helper's equations and admit the matcher they need. The body is replaced
    /// only for a nonrecursive helper; a recursive one gets back its matcher body, for
    /// the smart-unfolding companion.
    pub(super) fn helper_equations(
        &mut self,
        helper_def: &mut DefinitionVal,
        body_syntax: &Syntax,
        sections: usize,
    ) -> Result<Option<(Expr, matcher::journal::Row)>, NatDefinitionElabError> {
        let mut helper_sunfold_matcher = None;
        if helper_def.safety == DefinitionSafety::Safe
            && self.allow_auxiliary_declarations
            && !self.private_definition_body
            && !self.private_instance_body
            && !helper_def.base.name.to_display_string().starts_with("_fln")
        {
            let saved_macros = self.equation_macros.take();
            let captured = self.capture_equation_info(helper_def, body_syntax, sections);
            self.equation_macros = saved_macros;
            if let Some(captured) = captured? {
                if let Some(record) = captured.record {
                    self.local_function_lifting.equation_infos.push(record);
                }
                if !self.auxiliary_declarations_are_private()
                    && let Some(built) = captured.matcher
                {
                    let mut admitted = true;
                    if let Some(decl) = &built.matcher.declaration {
                        let mut base_env = self.txn.env.clone();
                        let mut sparse_ok = true;
                        for sparse in &built.matcher.sparse_cases {
                            match self.admit_auxiliary_into_env(
                                &base_env,
                                Declaration::Defn(sparse.clone()),
                            ) {
                                Ok(next) => {
                                    let next = crate::reducibility::register(
                                    &next,
                                    &sparse.base.name,
                                    crate::reducibility::Reducibility::Reducible,
                                )
                                .map_err(|e| {
                                    NatDefinitionElabError::Inference(
                                        SourceInferenceError::Unification(Box::new(
                                            crate::constraint::unify::UnificationError::Reducibility(
                                                e,
                                            ),
                                        )),
                                    )
                                })?;
                                    base_env = crate::eliminator_tags::register_module(
                                        &next,
                                        crate::eliminator_tags::TagKind::SparseCasesOn,
                                        std::slice::from_ref(&sparse.base.name),
                                    )
                                    .map_err(|e| {
                                        NatDefinitionElabError::Inference(match e {
                                            crate::eliminator_tags::EliminatorTagError::Limit => {
                                                SourceInferenceError::ResourceLimit
                                            }
                                            other => SourceInferenceError::EliminatorTags(other),
                                        })
                                    })?;
                                }
                                Err(err)
                                    if equation_theorems::macro_replay::capture_stopped(&err) =>
                                {
                                    return Err(err);
                                }
                                Err(_) => {
                                    sparse_ok = false;
                                    break;
                                }
                            }
                        }
                        if !sparse_ok {
                            admitted = false;
                        } else {
                            match self.admit_auxiliary_into_env(
                                &base_env,
                                Declaration::Defn(decl.clone()),
                            ) {
                                Ok(next) => {
                                    let status = if decl
                                        .base
                                        .name
                                        .to_display_string()
                                        .starts_with("_private")
                                    {
                                        crate::reducibility::Reducibility::Semireducible
                                    } else {
                                        crate::reducibility::Reducibility::InstanceReducible
                                    };
                                    let next = crate::reducibility::register(
                                    &next,
                                    &decl.base.name,
                                    status,
                                )
                                .map_err(|e| {
                                    NatDefinitionElabError::Inference(
                                        SourceInferenceError::Unification(Box::new(
                                            crate::constraint::unify::UnificationError::Reducibility(
                                                e,
                                            ),
                                        )),
                                    )
                                })?;
                                    let next = matcher::journal::push(&next, &built.matcher.info)?;
                                    self.txn.env = next;
                                }
                                Err(err)
                                    if equation_theorems::macro_replay::capture_stopped(&err) =>
                                {
                                    return Err(err);
                                }
                                Err(_) => {
                                    admitted = false;
                                }
                            }
                        }
                    }
                    if admitted {
                        if !captured.recursive {
                            helper_def.value = built.value;
                        } else {
                            helper_sunfold_matcher =
                                Some((built.value, built.matcher.info.clone()));
                        }
                        if built.matcher.declaration.is_some() {
                            self.matcher_state
                                .get_or_insert_with(|| Box::new(MatcherState::default()))
                                .matchers
                                .push(built.matcher);
                        }
                    }
                }
            }
        }
        Ok(helper_sunfold_matcher)
    }

    /// Give a helper's nested proofs their own `_proof_n` theorems, in its value and in
    /// the matcher body kept for its smart-unfolding companion.
    pub(super) fn abstract_helper_proofs(
        &mut self,
        helper_def: &mut DefinitionVal,
        matched: Option<&mut (Expr, matcher::journal::Row)>,
    ) -> Result<(), NatDefinitionElabError> {
        if helper_def.safety == DefinitionSafety::Safe
            && self.allow_auxiliary_declarations
            && !helper_def.base.name.to_display_string().starts_with("_fln")
        {
            let saved_lctx = std::mem::take(&mut self.txn.lctx);
            let saved_levels =
                std::mem::replace(&mut self.level_params, helper_def.base.level_params.clone());
            let need_aux_names = self
                .aux_names
                .as_ref()
                .is_none_or(|aux| aux.prefix().to_display_string().starts_with("_fln"));
            let saved_aux_names = need_aux_names.then(|| {
                let private = self.auxiliary_declarations_are_private();
                let names = tactics::AuxNames::new(helper_def.base.name.clone(), private);
                self.aux_names.replace(names)
            });
            let mut abstract_result = self
                .abstract_nested_proofs_in_context(&mut helper_def.value, &helper_def.base.type_);
            if abstract_result.is_ok()
                && let Some((matcher_value, _)) = matched
            {
                abstract_result =
                    self.abstract_nested_proofs_in_context(matcher_value, &helper_def.base.type_);
            }
            self.txn.lctx = saved_lctx;
            self.level_params = saved_levels;
            if let Some(saved) = saved_aux_names {
                self.aux_names = saved;
            }
            abstract_result?;
        }
        Ok(())
    }

    fn is_prop_typed_definition(&mut self, definition: &DefinitionVal) -> bool {
        self.known_type(&definition.base.type_)
            .ok()
            .flatten()
            .and_then(|sort| self.whnf(&sort).ok())
            .is_some_and(
                |sort| matches!(sort.node(), ExprNode::Sort { level } if level.is_always_zero()),
            )
    }

    pub(in crate::source) fn take_local_function_reducibilities(
        &mut self,
    ) -> Vec<(Name, crate::reducibility::Reducibility)> {
        std::mem::take(&mut self.local_function_lifting.reducibilities)
    }

    pub(in crate::source) fn take_local_function_equation_infos(
        &mut self,
    ) -> Vec<equation_theorems::journal::Record> {
        std::mem::take(&mut self.local_function_lifting.equation_infos)
    }
}
