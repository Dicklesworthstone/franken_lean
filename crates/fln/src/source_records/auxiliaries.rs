//! Publish the pin's derived recursor wrappers with their inductive command.
//! Candidate generation has no admission authority: the original family and
//! every generated definition still pass both checking seats, in order.
use super::*;
use fln_elab::inductive::auxiliaries::{
    AuxiliaryError, CtorIdxConstMeta, below_declaration, brec_on_declarations,
    brec_on_eq_declaration, cases_on_declaration, ctor_elim_declarations, ctor_idx_declarations,
    ind_pred_below_declarations, injective_declarations, no_confusion_declarations,
    rec_on_declaration_for,
};
use fln_elab::source::SourceInferenceError;
use fln_env::constants::{DefinitionVal, InductiveVal, RecursorVal};
use std::collections::HashSet;

#[derive(Default)]
struct AuxiliaryMetadata {
    reducible: Vec<Name>,
    tagged: Vec<Name>,
    no_confusion: Vec<Name>,
    protected: Vec<Name>,
    constructor_eliminators: Vec<Name>,
    macro_inline: Vec<Name>,
    always_inline: Vec<Name>,
    implemented_by: Vec<(Name, Name)>,
}

#[derive(Default)]
struct Candidates {
    declarations: Vec<Declaration>,
    metadata: AuxiliaryMetadata,
}

impl Candidates {
    fn push(&mut self, definition: DefinitionVal, reducible: bool, tagged: bool, protected: bool) {
        let name = definition.base.name.clone();
        if reducible {
            self.metadata.reducible.push(name.clone());
        }
        if tagged {
            self.metadata.tagged.push(name.clone());
        }
        if protected {
            self.metadata.protected.push(name);
        }
        self.declarations.push(Declaration::Defn(definition));
    }

    fn push_theorem(&mut self, theorem: fln_env::constants::TheoremVal, protected: bool) {
        if protected {
            self.metadata.protected.push(theorem.base.name.clone());
        }
        self.declarations.push(Declaration::Thm(theorem));
    }
}

fn has_ctor_elim_deps(env: &fln_env::environment::Environment) -> bool {
    [
        ["Nat"].as_slice(),
        &["Nat", "ble"],
        &["cond"],
        &["Eq"],
        &["Eq", "ndrec"],
        &["Eq", "symm"],
        &["PULift"],
        &["PULift", "up"],
        &["PULift", "down"],
    ]
    .into_iter()
    .all(|parts| env.contains(&Name::from_components(parts.iter().copied())))
}

fn has_no_confusion_deps(env: &fln_env::environment::Environment) -> bool {
    // These are shared by the generated construction. `eq_of_heq` is needed
    // only when a heterogeneous equality is actually substituted; requiring it
    // here suppresses early Prelude families such as Bool and Empty. Any such
    // branch must still generate and check its real dependencies normally.
    [
        ["PUnit"].as_slice(),
        &["Eq"],
        &["Eq", "refl"],
        &["Eq", "ndrec"],
        &["HEq"],
        &["HEq", "refl"],
    ]
    .into_iter()
    .all(|parts| env.contains(&Name::from_components(parts.iter().copied())))
}

fn has_no_confusion_enum_deps(env: &fln_env::environment::Environment) -> bool {
    [
        ["noConfusionEnum"].as_slice(),
        &["noConfusionTypeEnum"],
        &["Nat"],
        &["instDecidableEqNat"],
    ]
    .into_iter()
    .all(|parts| env.contains(&Name::from_components(parts.iter().copied())))
}

fn has_injective_deps(env: &fln_env::environment::Environment) -> bool {
    [
        ["Eq", "propIntro"].as_slice(),
        &["Eq"],
        &["Eq", "refl"],
        &["Eq", "rec"],
        &["HEq"],
        &["HEq", "refl"],
        &["eq_of_heq"],
        &["heq_of_eq"],
        &["And"],
        &["And", "intro"],
    ]
    .into_iter()
    .all(|parts| env.contains(&Name::from_components(parts.iter().copied())))
        && (env.contains(&Name::from_components(["Lean", "injEq_helper"]))
            || env.contains(&Name::from_components(["And", "rec"])))
}

fn is_prop_former(inductive: &InductiveVal, mut remaining: usize) -> Result<bool, AuxiliaryError> {
    let mut type_ = &inductive.base.type_;
    loop {
        remaining = remaining
            .checked_sub(1)
            .ok_or(AuxiliaryError::ResourceLimit)?;
        match type_.node() {
            ExprNode::ForallE { body, .. } => type_ = body,
            ExprNode::MData { expr, .. } => type_ = expr,
            ExprNode::Sort { level } => return Ok(level.is_zero()),
            _ => return Err(AuxiliaryError::InvalidTelescope),
        }
    }
}

/// Nested motives can eliminate different imported containers, each with its
/// own universe. Collect only admitted families actually named by the checked
/// recursor telescope, under the same bounded input-walk policy as generation.
fn course_families(
    environment: &fln_env::environment::Environment,
    block: &[InductiveVal],
    recursor: &RecursorVal,
    mut remaining: usize,
) -> Result<Vec<InductiveVal>, AuxiliaryError> {
    let mut families = block.to_vec();
    let mut names: HashSet<_> = block
        .iter()
        .map(|family| family.base.name.clone())
        .collect();
    let mut seen = HashSet::new();
    let mut work = vec![&recursor.base.type_];
    while let Some(term) = work.pop() {
        remaining = remaining
            .checked_sub(1)
            .ok_or(AuxiliaryError::ResourceLimit)?;
        if !seen.insert(term.allocation_identity()) {
            continue;
        }
        match term.node() {
            ExprNode::Const { name, .. } => {
                if !names.contains(name)
                    && let Some(ConstantInfo::Induct(family)) = environment.find(name)
                {
                    names.insert(name.clone());
                    families.push(family.clone());
                }
            }
            ExprNode::App { f, a } => work.extend([f, a]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => work.extend([binder_type, body]),
            ExprNode::LetE {
                type_, value, body, ..
            } => work.extend([type_, value, body]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => work.push(expr),
            _ => {}
        }
    }
    Ok(families)
}

fn frontend(reason: SourceInferenceError) -> EngineExecutionError {
    EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
        fln_elab::NatDefinitionElabError::Inference(reason),
    ))
}

impl Engine {
    pub(super) fn finish_source_inductive_auxiliaries(
        &self,
        result: Outcome<DeclarationBatchAdmission>,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
        is_class: bool,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        let mut batch = match result {
            Outcome::Complete(batch) => batch,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let mut candidates = Candidates::default();
        let mut course_recursors = Vec::new();
        // mkAuxConstructions tests PUnit once after admitting the inductive
        // block. A prelude-free bootstrap can therefore generate recOn before
        // PUnit exists, just as the pin does.
        let has_unit = batch
            .engine
            .environment()
            .contains(&Name::from_components(["PUnit"]));
        let has_prod = batch
            .engine
            .environment()
            .contains(&Name::from_components(["Prod"]));
        let budget = fln_elab::records::RecordBudget::default();
        for admission in &batch.admissions {
            let Declaration::Inductive(block) = &admission.declaration else {
                continue;
            };
            for inductive in &block.types {
                let recursor_name = Name::str(inductive.base.name.clone(), "rec");
                let Some(ConstantInfo::Rec(recursor)) =
                    batch.engine.environment().find(&recursor_name)
                else {
                    return Err(EngineExecutionError::UnexpectedPublication {
                        detail: "an admitted source inductive has no checked recursor",
                    });
                };
                // Pin `MutualInductive.lean:1554-1556`: build `casesOn` before
                // `recOn` so large-eliminating Prop structures reuse `casesOn`.
                let cases_on = if has_unit {
                    let cases_on = cases_on_declaration(inductive, recursor, &block.types, budget)
                        .map_err(|error| frontend(SourceInferenceError::Auxiliary(error)))?;
                    candidates.push(cases_on.clone(), true, true, false);
                    Some(cases_on)
                } else {
                    None
                };
                let rec_on = rec_on_declaration_for(inductive, recursor, cases_on.as_ref(), budget)
                    .map_err(|error| frontend(SourceInferenceError::Auxiliary(error)))?;
                candidates.push(rec_on, true, true, true);
                // The pin's mkBelow/mkBRecOn guard excludes nonrecursive and
                // Prop-valued families, even those with large elimination.
                if !has_unit
                    || !has_prod
                    || !inductive.is_rec
                    || is_prop_former(inductive, budget.max_nodes)
                        .map_err(|error| frontend(SourceInferenceError::Auxiliary(error)))?
                {
                    continue;
                }
                let nested = if inductive.all.first() == Some(&inductive.base.name) {
                    inductive.num_nested
                } else {
                    0
                };
                if nested as usize >= budget.max_binders {
                    return Err(frontend(SourceInferenceError::Auxiliary(
                        AuxiliaryError::ResourceLimit,
                    )));
                }
                for index in 0..=nested {
                    let recursor_name = if index == 0 {
                        recursor_name.clone()
                    } else {
                        Name::str(inductive.base.name.clone(), format!("rec_{index}"))
                    };
                    let Some(ConstantInfo::Rec(recursor)) =
                        batch.engine.environment().find(&recursor_name)
                    else {
                        return Err(EngineExecutionError::UnexpectedPublication {
                            detail: "an admitted recursive family has no checked nested recursor",
                        });
                    };
                    let families = course_families(
                        batch.engine.environment(),
                        &block.types,
                        recursor,
                        budget.max_nodes,
                    )
                    .map_err(|error| frontend(SourceInferenceError::Auxiliary(error)))?;
                    let below = below_declaration(recursor, &families, budget)
                        .map_err(|error| frontend(SourceInferenceError::Auxiliary(error)))?;
                    candidates.push(below, true, true, true);
                    course_recursors.push((recursor, families));
                }
            }
        }
        // Every motive's below definition must precede all of the mutually
        // dependent brecOn helpers. The helper is protected and reducible, but
        // only brecOn itself receives the auxiliary-recursion tag.
        let pending_defs: std::collections::HashMap<Name, ConstantInfo> = candidates
            .declarations
            .iter()
            .filter_map(|decl| match decl {
                Declaration::Defn(def) => {
                    Some((def.base.name.clone(), ConstantInfo::Defn(def.clone())))
                }
                _ => None,
            })
            .collect();
        for (recursor, families) in course_recursors {
            let [go, brec_on] = brec_on_declarations(recursor, &families, budget)
                .map_err(|error| frontend(SourceInferenceError::Auxiliary(error)))?;
            candidates.push(go, true, false, true);
            candidates.push(brec_on, true, true, true);
            if let Some(brec_on_eq) = brec_on_eq_declaration(recursor, &families, budget, |name| {
                pending_defs
                    .get(name)
                    .or_else(|| batch.engine.environment().find(name))
            })
            .map_err(|error| frontend(SourceInferenceError::Auxiliary(error)))?
            {
                candidates.push_theorem(brec_on_eq, true);
            }
        }
        if candidates.declarations.is_empty() {
            return Ok(Outcome::Complete(batch));
        }
        let mut metadata = AuxiliaryMetadata::default();
        match self.admit_auxiliary_declarations(
            &mut batch,
            candidates,
            &mut metadata,
            options,
            limits,
        )? {
            Outcome::Complete(()) => {}
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        }
        batch = match self.finish_source_inductive_ctor_auxiliaries(
            batch,
            &mut metadata,
            options,
            limits,
            scope,
        )? {
            Outcome::Complete(batch) => batch,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        batch = match self.finish_source_inductive_no_confusion(
            batch,
            &mut metadata,
            options,
            limits,
        )? {
            Outcome::Complete(batch) => batch,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        // Apply all auxiliary metadata journals once after every auxiliary
        // declaration has passed both checking seats, preserving an unbroken
        // chain of kernel declaration transitions (`pair[0].result == pair[1].base`)
        // before `sizeOf` elaboration runs.
        Self::finish_auxiliary_metadata(&mut batch, &metadata)?;
        // Vendored `Lean/Elab/MutualInductive.lean:1579-1583`:
        // `unless view0.isClass do`
        //   `mkSizeOfInstances view0.declName`
        //   `IndPredBelow.mkBelow view0.declName`
        //   `for e in elabs do mkInjectiveTheorems e.view.declName`
        if !is_class {
            batch =
                match self.finish_source_inductive_size_of(batch, None, options, limits, scope)? {
                    Outcome::Complete(batch) => batch,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
            batch = match self.finish_source_inductive_ind_pred_below(batch, options, limits)? {
                Outcome::Complete(batch) => batch,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            batch = match self.finish_source_inductive_injective(batch, options, limits, scope)? {
                Outcome::Complete(batch) => batch,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
        }
        batch.result_logical_root = batch.engine.deferred_root(options);
        Ok(Outcome::Complete(batch))
    }

    fn finish_auxiliary_metadata(
        batch: &mut DeclarationBatchAdmission,
        metadata: &AuxiliaryMetadata,
    ) -> Result<(), EngineExecutionError> {
        for name in &metadata.reducible {
            batch.engine.environment = fln_elab::reducibility::register(
                batch.engine.environment(),
                name,
                fln_elab::reducibility::Reducibility::Reducible,
            )
            .map_err(|error| {
                frontend(SourceInferenceError::Unification(Box::new(
                    fln_elab::constraint::unify::UnificationError::Reducibility(error),
                )))
            })?;
        }
        if !metadata.tagged.is_empty() {
            batch.engine.environment = fln_elab::aux_recursors::register_module(
                batch.engine.environment(),
                &metadata.tagged,
            )
            .map_err(|error| frontend(SourceInferenceError::AuxiliaryJournal(error)))?;
        }
        if !metadata.no_confusion.is_empty() {
            batch.engine.environment = fln_elab::aux_recursors::register_no_confusion(
                batch.engine.environment(),
                &metadata.no_confusion,
            )
            .map_err(|error| {
                frontend(match error {
                    fln_elab::aux_recursors::AuxRecursorError::Limit => {
                        SourceInferenceError::ResourceLimit
                    }
                    error => SourceInferenceError::AuxiliaryJournal(error),
                })
            })?;
        }
        if !metadata.protected.is_empty() {
            batch.engine.environment = fln_elab::protected_names::register_module(
                batch.engine.environment(),
                &metadata.protected,
            )
            .map_err(|error| frontend(SourceInferenceError::ProtectedJournal(error)))?;
        }
        if !metadata.constructor_eliminators.is_empty() {
            batch.engine.environment = fln_elab::eliminator_tags::register_generated(
                batch.engine.environment(),
                &metadata.constructor_eliminators,
            )
            .map_err(|error| {
                frontend(match error {
                    fln_elab::eliminator_tags::EliminatorTagError::Limit => {
                        SourceInferenceError::ResourceLimit
                    }
                    error => SourceInferenceError::EliminatorTags(error),
                })
            })?;
        }
        for name in &metadata.macro_inline {
            batch.engine.environment =
                fln_elab::macro_inline::register(batch.engine.environment(), name).map_err(
                    |error| {
                        frontend(match error {
                            fln_elab::macro_inline::MacroInlineError::Limit => {
                                SourceInferenceError::ResourceLimit
                            }
                            error => SourceInferenceError::MacroInlineJournal(error),
                        })
                    },
                )?;
        }
        for name in &metadata.always_inline {
            batch.engine.environment =
                fln_elab::macro_inline::register_always_inline(batch.engine.environment(), name)
                    .map_err(|error| {
                        frontend(match error {
                            fln_elab::macro_inline::MacroInlineError::Limit => {
                                SourceInferenceError::ResourceLimit
                            }
                            error => SourceInferenceError::MacroInlineJournal(error),
                        })
                    })?;
        }
        for (declaration, implementation) in &metadata.implemented_by {
            batch.engine.environment = fln_elab::implemented_by::register(
                batch.engine.environment(),
                declaration,
                implementation,
            )
            .map_err(|error| {
                frontend(match error {
                    fln_elab::implemented_by::ImplementedByError::Limit => {
                        SourceInferenceError::ResourceLimit
                    }
                    error => SourceInferenceError::ImplementedByJournal(error),
                })
            })?;
        }
        Ok(())
    }

    fn admit_auxiliary_declarations(
        &self,
        batch: &mut DeclarationBatchAdmission,
        candidates: Candidates,
        metadata: &mut AuxiliaryMetadata,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<()>, EngineExecutionError> {
        if candidates.declarations.is_empty() {
            return Ok(Outcome::Complete(()));
        }
        let successor = match batch
            .engine
            .admit_declarations(&candidates.declarations, options, limits)
            .map_err(EngineExecutionError::from)?
        {
            Outcome::Complete(successor) => successor,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        // Keep every council receipt in the command's admission stream so
        // module export and replay carry the actual generated definitions.
        // A late collision, budget stop, or journal error exposes no prefix.
        batch.admissions.extend(successor.admissions);
        batch.engine = successor.engine;
        metadata.reducible.extend(candidates.metadata.reducible);
        metadata.tagged.extend(candidates.metadata.tagged);
        metadata
            .no_confusion
            .extend(candidates.metadata.no_confusion);
        metadata.protected.extend(candidates.metadata.protected);
        metadata
            .constructor_eliminators
            .extend(candidates.metadata.constructor_eliminators);
        metadata
            .macro_inline
            .extend(candidates.metadata.macro_inline);
        metadata
            .always_inline
            .extend(candidates.metadata.always_inline);
        metadata
            .implemented_by
            .extend(candidates.metadata.implemented_by);
        Ok(Outcome::Complete(()))
    }

    /// Generate and admit `<T>.ctorIdx`, `<T>.ctorIdx._impl` (for non-builtin
    /// families with constructor count != 1 once `getObjTagNat` exists), and
    /// `<T>.ctorElimType`/`<T>.ctorElim`/`<ctor>.elim` for newly admitted
    /// inductive blocks, matching pinned `Lean/Elab/MutualInductive.lean:1557`,
    /// `Lean/Meta/Constructions/CtorIdx.lean`, and `CtorElim.lean`.
    fn finish_source_inductive_ctor_auxiliaries(
        &self,
        batch: DeclarationBatchAdmission,
        metadata: &mut AuxiliaryMetadata,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        let inductives: Vec<InductiveVal> = batch
            .admissions
            .iter()
            .filter_map(|admission| match &admission.declaration {
                Declaration::Inductive(block) => Some(block.types.iter().cloned()),
                _ => None,
            })
            .flatten()
            .collect();
        self.finish_constructor_auxiliaries(
            batch,
            metadata,
            &inductives,
            options,
            limits,
            scope,
            false,
        )
    }

    /// `gen_constructor_elims` may target a checked imported family. Candidate
    /// construction has no admission authority and never fabricates a new
    /// inductive receipt for the existing target.
    pub(crate) fn generate_source_constructor_elims(
        &self,
        target: &Name,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        let Some(ConstantInfo::Induct(inductive)) = self.environment().find(target) else {
            return Err(EngineExecutionError::Frontend(
                DefinitionFrontendError::Elaborate(
                    fln_elab::NatDefinitionElabError::UnexpectedSyntax {
                        expected: "an admitted inductive target for gen_constructor_elims",
                    },
                ),
            ));
        };
        let root = self.deferred_root(options);
        let mut metadata = AuxiliaryMetadata::default();
        let mut batch = match self.finish_constructor_auxiliaries(
            DeclarationBatchAdmission {
                engine: self.clone(),
                base_logical_root: root.clone(),
                result_logical_root: root,
                admissions: Vec::new(),
                local_instance: None,
                local_symm: Vec::new(),
                local_ext: Vec::new(),
                local_custom_eliminators: Vec::new(),
                local_named_simp: Vec::new(),
                local_simp: Vec::new(),
                congr_theorems: Vec::new(),
            },
            &mut metadata,
            std::slice::from_ref(inductive),
            options,
            limits,
            scope,
            true,
        )? {
            Outcome::Complete(batch) => batch,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        Self::finish_auxiliary_metadata(&mut batch, &metadata)?;
        batch.result_logical_root = batch.engine.deferred_root(options);
        Ok(Outcome::Complete(batch))
    }

    /// The pin calls mkCtorIdx and then mkCtorElim independently. In particular,
    /// a pre-existing ctorIdx never suppresses generation of missing eliminators.
    /// Automatic bootstrap generation may precede support constants; an explicit
    /// eligible request reports that capability boundary instead of dropping it.
    #[allow(clippy::too_many_arguments)]
    fn finish_constructor_auxiliaries(
        &self,
        mut batch: DeclarationBatchAdmission,
        metadata: &mut AuxiliaryMetadata,
        inductives: &[InductiveVal],
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
        explicit_request: bool,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        let option = Name::from_components(["genCtorIdx"]);
        let gen_ctor_idx = scope
            .options
            .get_bool(&option, options.get_bool(&option, true));
        let budget = fln_elab::records::RecordBudget::default();
        let mut idx_candidates = Candidates::default();
        let mut elim_targets = Vec::new();
        for inductive in inductives {
            if is_prop_former(inductive, budget.max_nodes)
                .map_err(|error| frontend(SourceInferenceError::Auxiliary(error)))?
            {
                continue;
            }
            let ctor_idx_name = Name::str(inductive.base.name.clone(), "ctorIdx");
            let has_index = batch.engine.environment().contains(&ctor_idx_name);
            let generate_index = gen_ctor_idx && !has_index;
            if !generate_index && (!has_index || inductive.ctors.len() <= 1) {
                continue;
            }
            if !batch
                .engine
                .environment()
                .contains(&Name::from_components(["Nat"]))
            {
                if explicit_request {
                    return Err(EngineExecutionError::NotImplemented {
                        feature: "constructor auxiliaries require admitted Nat support",
                    });
                }
                continue;
            }
            let cases_on_name = Name::str(inductive.base.name.clone(), "casesOn");
            let Some(ConstantInfo::Defn(cases_on)) =
                batch.engine.environment().find(&cases_on_name)
            else {
                if explicit_request {
                    return Err(EngineExecutionError::NotImplemented {
                        feature: "constructor auxiliaries require an exposed checked casesOn",
                    });
                }
                continue;
            };
            if cases_on.base.level_params.len() <= inductive.base.level_params.len() {
                continue;
            }
            let mut ctors = Vec::with_capacity(inductive.ctors.len());
            for ctor_name in &inductive.ctors {
                let Some(ConstantInfo::Ctor(ctor)) = batch.engine.environment().find(ctor_name)
                else {
                    return Err(EngineExecutionError::UnexpectedPublication {
                        detail: "an admitted source inductive is missing a checked constructor",
                    });
                };
                ctors.push(ctor.clone());
            }
            if generate_index {
                let generated = ctor_idx_declarations(inductive, &ctors, cases_on, budget, |n| {
                    batch
                        .engine
                        .environment()
                        .find(n)
                        .map(CtorIdxConstMeta::from_constant)
                })
                .map_err(|error| frontend(SourceInferenceError::Auxiliary(error)))?;
                let Some(cands) = generated else {
                    continue;
                };
                // `ctorIdx` has regular hints and is protected. Single-constructor
                // families receive `@[macro_inline]`; all other non-builtin families
                // (including 0-constructor inductives) emit unsafe protected
                // `@[always_inline]` `<T>.ctorIdx._impl` and attach
                // `@[implemented_by <T>.ctorIdx._impl]` once `getObjTagNat` exists
                // (`CtorIdx.lean:40-69, 129-139`).
                if inductive.ctors.len() == 1 {
                    idx_candidates
                        .metadata
                        .macro_inline
                        .push(cands.ctor_idx.base.name.clone());
                }
                idx_candidates.push(cands.ctor_idx, false, false, true);
                if let Some(ctor_idx_impl) = cands.ctor_idx_impl
                    && batch
                        .engine
                        .environment()
                        .contains(&Name::from_components(["getObjTagNat"]))
                {
                    let impl_name = ctor_idx_impl.base.name.clone();
                    idx_candidates
                        .metadata
                        .always_inline
                        .push(impl_name.clone());
                    idx_candidates
                        .metadata
                        .implemented_by
                        .push((ctor_idx_name, impl_name));
                    idx_candidates.push(ctor_idx_impl, false, false, true);
                }
            }
            if inductive.ctors.len() > 1 {
                let recursor_name = Name::str(inductive.base.name.clone(), "rec");
                let Some(ConstantInfo::Rec(recursor)) =
                    batch.engine.environment().find(&recursor_name)
                else {
                    return Err(EngineExecutionError::UnexpectedPublication {
                        detail: "an admitted inductive has no checked recursor",
                    });
                };
                if recursor.base.level_params.len() > inductive.base.level_params.len() {
                    elim_targets.push((inductive.clone(), ctors));
                }
            }
        }
        match self.admit_auxiliary_declarations(
            &mut batch,
            idx_candidates,
            metadata,
            options,
            limits,
        )? {
            Outcome::Complete(()) => {}
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        }
        if elim_targets.is_empty() {
            return Ok(Outcome::Complete(batch));
        }
        if !has_ctor_elim_deps(batch.engine.environment()) {
            if explicit_request {
                return Err(EngineExecutionError::NotImplemented {
                    feature: "constructor eliminators require checked Nat, Eq, cond and PULift support",
                });
            }
            return Ok(Outcome::Complete(batch));
        }
        let mut elim_candidates = Candidates::default();
        for (inductive, ctors) in &elim_targets {
            let cases_on_name = Name::str(inductive.base.name.clone(), "casesOn");
            let Some(ConstantInfo::Defn(cases_on)) =
                batch.engine.environment().find(&cases_on_name)
            else {
                continue;
            };
            let generated = ctor_elim_declarations(inductive, ctors, cases_on, budget, |n| {
                batch.engine.environment().find(n)
            })
            .map_err(|error| frontend(SourceInferenceError::Auxiliary(error)))?;
            let Some(cands) = generated else {
                continue;
            };
            // `CtorElim.lean:105-106, 157-160, 205-210`:
            // `ctorElimType` is protected + reducible; `ctorElim` and each
            // `<ctor>.elim` are protected + reducible + `markAuxRecursor`.
            elim_candidates.push(cands.ctor_elim_type, true, false, true);
            elim_candidates.push(cands.ctor_elim, true, true, true);
            for ctor_elim in cands.constructor_elims {
                elim_candidates
                    .metadata
                    .constructor_eliminators
                    .push(ctor_elim.base.name.clone());
                elim_candidates.push(ctor_elim, true, true, true);
            }
        }
        match self.admit_auxiliary_declarations(
            &mut batch,
            elim_candidates,
            metadata,
            options,
            limits,
        )? {
            Outcome::Complete(()) => Ok(Outcome::Complete(batch)),
            Outcome::Inconclusive(reason) => Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => Ok(Outcome::InternalFault(fault)),
        }
    }

    /// Generate and admit family and constructor no-confusion principles for newly
    /// admitted inductive blocks once `PUnit`, `Eq`, and `HEq` exist in the
    /// environment, matching pinned `Lean/Elab/MutualInductive.lean:1554` and
    /// `Lean/Meta/Constructions/NoConfusion.lean`.
    fn finish_source_inductive_no_confusion(
        &self,
        mut batch: DeclarationBatchAdmission,
        metadata: &mut AuxiliaryMetadata,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        if !has_no_confusion_deps(batch.engine.environment()) {
            return Ok(Outcome::Complete(batch));
        }
        let use_enum_helper = has_no_confusion_enum_deps(batch.engine.environment());
        let budget = fln_elab::records::RecordBudget::default();
        let inductives: Vec<InductiveVal> = batch
            .admissions
            .iter()
            .filter_map(|admission| match &admission.declaration {
                Declaration::Inductive(block) => Some(block.types.iter().cloned()),
                _ => None,
            })
            .flatten()
            .collect();
        let mut nc_candidates = Candidates::default();
        for inductive in &inductives {
            let cases_on_name = Name::str(inductive.base.name.clone(), "casesOn");
            let Some(ConstantInfo::Defn(cases_on)) =
                batch.engine.environment().find(&cases_on_name)
            else {
                continue;
            };
            let mut ctors = Vec::with_capacity(inductive.ctors.len());
            for ctor_name in &inductive.ctors {
                let Some(ConstantInfo::Ctor(ctor)) = batch.engine.environment().find(ctor_name)
                else {
                    return Err(EngineExecutionError::UnexpectedPublication {
                        detail: "an admitted source inductive is missing a checked constructor",
                    });
                };
                ctors.push(ctor.clone());
            }
            let generated = no_confusion_declarations(
                inductive,
                &ctors,
                cases_on,
                use_enum_helper,
                budget,
                |n| batch.engine.environment().find(n),
            )
            .map_err(|error| frontend(SourceInferenceError::Auxiliary(error)))?;
            let Some(cands) = generated else {
                continue;
            };
            // `NoConfusion.lean:144-145, 254-259` (core: protected + reducible)
            // vs `NoConfusion.lean:392-430` (enum: reducible, not protected).
            let protected = !cands.is_enum_construction;
            nc_candidates.push(cands.no_confusion_type, true, false, protected);
            nc_candidates
                .metadata
                .no_confusion
                .push(cands.no_confusion.base.name.clone());
            nc_candidates.push(cands.no_confusion, true, false, protected);
            for constructor in cands.constructors {
                nc_candidates
                    .metadata
                    .no_confusion
                    .push(constructor.base.name.clone());
                nc_candidates.push(constructor, true, false, false);
            }
        }
        match self.admit_auxiliary_declarations(
            &mut batch,
            nc_candidates,
            metadata,
            options,
            limits,
        )? {
            Outcome::Complete(()) => Ok(Outcome::Complete(batch)),
            Outcome::Inconclusive(reason) => Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => Ok(Outcome::InternalFault(fault)),
        }
    }

    /// Generate and admit `<first>._sizeOf_<k>`, `<I>._sizeOf_inst`, and
    /// `<ctor>.sizeOf_spec` for new or explicitly requested non-Prop safe inductive blocks
    /// once `SizeOf` and arithmetic prelude constants exist in the environment
    /// (vendored `Lean/Meta/SizeOf.lean:492-530`).
    pub(super) fn finish_source_inductive_size_of(
        &self,
        mut batch: DeclarationBatchAdmission,
        target: Option<&Name>,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        let enabled = |option| {
            let option = Name::from_components([option]);
            scope
                .options
                .get_bool(&option, options.get_bool(&option, true))
        };
        if !enabled("genSizeOf") {
            return Ok(Outcome::Complete(batch));
        }
        let blocks = if let Some(target) = target {
            let env = batch.engine.environment();
            let Some(ConstantInfo::Induct(inductive)) = env.find(target) else {
                return Err(EngineExecutionError::UnexpectedPublication {
                    detail: "SizeOf deriving needs its checked inductive target",
                });
            };
            let budget = fln_elab::records::RecordBudget::default();
            if inductive.is_unsafe
                || is_prop_former(inductive, budget.max_nodes)
                    .map_err(|error| frontend(SourceInferenceError::Auxiliary(error)))?
            {
                return Ok(Outcome::Complete(batch));
            }
            // The admitted family owns mutual membership and recursor order.
            let mut block = Vec::with_capacity(inductive.all.len());
            for name in &inductive.all {
                let Some(ConstantInfo::Induct(member)) = env.find(name) else {
                    return Err(EngineExecutionError::UnexpectedPublication {
                        detail: "missing member of the checked SizeOf mutual block",
                    });
                };
                block.push(member.clone());
            }
            if let Some(name) = fln_elab::source::size_of::existing_generated_name(
                env,
                &block,
                enabled("genSizeOfSpec"),
            ) {
                return Err(EngineExecutionError::DuplicateName { name });
            }
            vec![block]
        } else {
            batch
                .admissions
                .iter()
                .filter_map(|admission| match &admission.declaration {
                    Declaration::Inductive(block) => Some(block.types.clone()),
                    _ => None,
                })
                .collect()
        };
        for block in &blocks {
            let defs = match elaboration_outcome(fln_elab::source::size_of::generate_size_of_defs(
                batch.engine.environment(),
                block,
                limits.kernel,
                true,
            ))? {
                Outcome::Complete(Some(defs)) => defs,
                Outcome::Complete(None) if target.is_some() => {
                    return Err(EngineExecutionError::NotImplemented {
                        feature: "explicit SizeOf derivation requires a supported recursor and field sizes",
                    });
                }
                Outcome::Complete(None) => continue,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            if defs.declarations.is_empty() {
                continue;
            }
            let mut successor = match batch
                .engine
                .admit_declarations(&defs.declarations, options, limits)
                .map_err(EngineExecutionError::from)?
            {
                Outcome::Complete(successor) => successor,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            for fn_name in &defs.functions {
                successor.engine.environment = fln_elab::reducibility::register_default(
                    successor.engine.environment(),
                    fn_name,
                )
                .map_err(|error| {
                    frontend(SourceInferenceError::Unification(Box::new(
                        fln_elab::constraint::unify::UnificationError::Reducibility(error),
                    )))
                })?;
            }
            for inst_name in &defs.instances {
                successor.engine = match successor.engine.register_checked_source_instance(
                    inst_name,
                    1000,
                    None,
                    false,
                    limits.kernel,
                )? {
                    Outcome::Complete(engine) => engine,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
            }
            batch.admissions.extend(successor.admissions);
            batch.engine = successor.engine;

            if !enabled("genSizeOfSpec") || block.iter().all(|family| family.ctors.is_empty()) {
                continue;
            }
            let specs = match elaboration_outcome(
                fln_elab::source::size_of::generate_inductive_size_of_specs(
                    batch.engine.environment(),
                    block,
                    limits.kernel,
                ),
            )? {
                Outcome::Complete(Some(specs)) => specs,
                Outcome::Complete(None) if target.is_some() => {
                    return Err(EngineExecutionError::NotImplemented {
                        feature: "explicit SizeOf derivation requires checked specifications for all constructors",
                    });
                }
                Outcome::Complete(None) if block.iter().any(|family| family.num_nested != 0) => {
                    return Err(EngineExecutionError::NotImplemented {
                        feature: "nested SizeOf specifications require supported container induction and constructor specifications; use set_option genSizeOfSpec false to derive only the computing instance",
                    });
                }
                Outcome::Complete(None) => continue,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            if specs.declarations.is_empty() {
                continue;
            }
            let mut spec_batch = match batch
                .engine
                .admit_declarations(&specs.declarations, options, limits)
                .map_err(EngineExecutionError::from)?
            {
                Outcome::Complete(successor) => successor,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            batch.admissions.extend(spec_batch.admissions);
            for spec_name in &specs.theorems {
                let checked = match spec_batch.engine.apply_checked_source_simp(
                    spec_name,
                    Some((1000, false, true)),
                    true,
                    true,
                    options,
                    limits,
                )? {
                    Outcome::Complete(checked) => checked,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                batch.admissions.extend(checked.admissions);
                spec_batch.engine = checked.engine;
            }
            batch.engine = spec_batch.engine;
        }
        Ok(Outcome::Complete(batch))
    }

    /// Generate and admit `<I>.below`, `<I>.below.casesOn`, and `<I>.brecOn`
    /// for newly admitted safe recursive inductive predicates
    /// (`Lean/Meta/IndPredBelow.lean:211-235`).
    fn finish_source_inductive_ind_pred_below(
        &self,
        mut batch: DeclarationBatchAdmission,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        let budget = fln_elab::records::RecordBudget::default();
        let blocks: Vec<(InductiveVal, RecursorVal)> = batch
            .admissions
            .iter()
            .filter_map(|admission| match &admission.declaration {
                Declaration::Inductive(block) => {
                    let first = block.types.first()?.clone();
                    let rec = block.recursors.first()?.clone();
                    Some((first, rec))
                }
                _ => None,
            })
            .collect();
        let mut declarations = Vec::new();
        let mut metadata = AuxiliaryMetadata::default();
        for (first, rec) in &blocks {
            let Some(cands) = ind_pred_below_declarations(first, rec, budget)
                .map_err(|error| frontend(SourceInferenceError::Auxiliary(error)))?
            else {
                continue;
            };
            let below_is_mutual = matches!(
                &cands.below_block,
                Declaration::Inductive(b) if b.types.len() > 1
            );
            let allow_cases_on = !below_is_mutual
                || batch
                    .engine
                    .environment()
                    .contains(&Name::from_components(["PUnit"]));
            declarations.push(cands.below_block);
            if allow_cases_on {
                for cases in cands.cases_on {
                    metadata.reducible.push(cases.base.name.clone());
                    metadata.tagged.push(cases.base.name.clone());
                    declarations.push(Declaration::Defn(cases));
                }
            }
            for brec in cands.brec_on {
                declarations.push(Declaration::Thm(brec));
            }
        }
        if declarations.is_empty() {
            return Ok(Outcome::Complete(batch));
        }
        let admitted = match batch
            .engine
            .admit_declarations(&declarations, options, limits)
            .map_err(EngineExecutionError::from)?
        {
            Outcome::Complete(successor) => successor,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        batch.admissions.extend(admitted.admissions);
        batch.engine = admitted.engine;
        Self::finish_auxiliary_metadata(&mut batch, &metadata)?;
        Ok(Outcome::Complete(batch))
    }

    /// Generate and admit `<ctor>.inj` and `@[simp] <ctor>.injEq` for newly
    /// admitted safe non-Prop inductive families once `Eq.propIntro` and its
    /// logical dependencies exist in the environment (`Lean/Meta/Injective.lean:187-204`).
    fn finish_source_inductive_injective(
        &self,
        mut batch: DeclarationBatchAdmission,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        let gen_injectivity = Name::from_components(["genInjectivity"]);
        let enabled = scope
            .options
            .get_bool(&gen_injectivity, options.get_bool(&gen_injectivity, true));
        if !enabled || !has_injective_deps(batch.engine.environment()) {
            return Ok(Outcome::Complete(batch));
        }
        let budget = fln_elab::records::RecordBudget::default();
        let inductives: Vec<InductiveVal> = batch
            .admissions
            .iter()
            .filter_map(|admission| match &admission.declaration {
                Declaration::Inductive(block) => Some(block.types.iter().cloned()),
                _ => None,
            })
            .flatten()
            .collect();
        let mut declarations = Vec::new();
        let mut simp_theorems = Vec::new();
        for inductive in &inductives {
            let mut ctors = Vec::with_capacity(inductive.ctors.len());
            for ctor_name in &inductive.ctors {
                let Some(ConstantInfo::Ctor(ctor)) = batch.engine.environment().find(ctor_name)
                else {
                    return Err(EngineExecutionError::UnexpectedPublication {
                        detail: "an admitted source inductive is missing a checked constructor",
                    });
                };
                ctors.push(ctor.clone());
            }
            let generated = injective_declarations(inductive, &ctors, budget, |n| {
                batch.engine.environment().find(n)
            })
            .map_err(|error| frontend(SourceInferenceError::Auxiliary(error)))?;
            for cands in generated {
                simp_theorems.push(cands.inj_eq.base.name.clone());
                declarations.push(Declaration::Thm(cands.inj));
                declarations.push(Declaration::Thm(cands.inj_eq));
            }
        }
        if declarations.is_empty() {
            return Ok(Outcome::Complete(batch));
        }
        let mut inj_batch = match batch
            .engine
            .admit_declarations(&declarations, options, limits)
            .map_err(EngineExecutionError::from)?
        {
            Outcome::Complete(successor) => successor,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        batch.admissions.extend(inj_batch.admissions);
        for thm_name in &simp_theorems {
            let checked = match inj_batch.engine.apply_checked_source_simp(
                thm_name,
                Some((1000, false, true)),
                true,
                true,
                options,
                limits,
            )? {
                Outcome::Complete(checked) => checked,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            batch.admissions.extend(checked.admissions);
            inj_batch.engine = checked.engine;
        }
        batch.engine = inj_batch.engine;
        Ok(Outcome::Complete(batch))
    }
}
