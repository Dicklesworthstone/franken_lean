//! Source declarations may own lifted helpers. Retain each council receipt and
//! root transition; never claim the owner's checker admitted its helpers.
use super::*;

/// One source declaration and all of its separately checked local helpers.
/// `checker` describes the primary declaration only. `admissions` carries every
/// actual transition in publication order: auxiliary predecessors, the primary,
/// and any later local helpers. Metadata always describes the primary itself.
#[derive(Debug)]
pub struct SourceDeclarationAdmission {
    pub engine: Engine,
    pub declaration: Declaration,
    pub base_logical_root: LogicalRoot,
    pub result_logical_root: LogicalRoot,
    pub checker: CheckerAgreement,
    pub admissions: Vec<DeclarationAdmission>,
}
impl SourceDeclarationAdmission {
    pub fn into_batch(self) -> DeclarationBatchAdmission {
        DeclarationBatchAdmission {
            engine: self.engine,
            base_logical_root: self.base_logical_root,
            result_logical_root: self.result_logical_root,
            admissions: self.admissions,
            local_instance: None,
            local_symm: Vec::new(),
            local_ext: Vec::new(),
            local_custom_eliminators: Vec::new(),
            local_named_simp: Vec::new(),
            local_simp: Vec::new(),
            congr_theorems: Vec::new(),
        }
    }
}

impl Engine {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn finish_local_function_batch(
        &self,
        batch: DeclarationBatchAdmission,
        helpers: &[Declaration],
        helper_reducibilities: &[(Name, fln_elab::reducibility::Reducibility)],
        helper_equations: &[fln_elab::source::equation_theorems::journal::Record],
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        self.finish_local_function_batch_with_noncomputable(
            batch,
            helpers,
            helper_reducibilities,
            helper_equations,
            options,
            limits,
            false,
        )
    }

    /// A hidden public owner receives its metadata in the later atomic public
    /// replay. Carry only its noncomputable classification to the private helpers
    /// now, without inserting the owner's journal entry twice.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn finish_local_function_batch_with_noncomputable(
        &self,
        mut batch: DeclarationBatchAdmission,
        helpers: &[Declaration],
        helper_reducibilities: &[(Name, fln_elab::reducibility::Reducibility)],
        helper_equations: &[fln_elab::source::equation_theorems::journal::Record],
        options: &KVMap,
        limits: EngineAdmissionLimits,
        owner_noncomputable: bool,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        if helpers.is_empty() {
            let mut updated = false;
            let existing =
                fln_elab::reducibility::ReducibilityTable::read(batch.engine.environment())
                    .map_err(|error| {
                        EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                            fln_elab::NatDefinitionElabError::Inference(
                                fln_elab::source::SourceInferenceError::Unification(Box::new(
                                    fln_elab::constraint::unify::UnificationError::Reducibility(
                                        error,
                                    ),
                                )),
                            ),
                        ))
                    })?;
            for (helper_name, status) in helper_reducibilities {
                if matches!(
                    batch.engine.environment().find(helper_name),
                    Some(ConstantInfo::Defn(_))
                ) && existing.get(helper_name) != Some(*status)
                {
                    batch.engine.environment =
                        set_reducibility(&batch.engine, helper_name, *status)?;
                    updated = true;
                }
            }
            if updated {
                batch.result_logical_root = batch.engine.logical_root(options);
                if let Some(last) = batch.admissions.last_mut() {
                    last.engine = batch.engine.clone();
                    last.result_logical_root = batch.result_logical_root;
                }
            }
            return Ok(Outcome::Complete(batch));
        }
        let owner =
            batch
                .admissions
                .first()
                .ok_or(EngineExecutionError::UnexpectedPublication {
                    detail: "local helpers require a checked owner",
                })?;
        let owner_name = match &owner.declaration {
            Declaration::Defn(value) => &value.base.name,
            Declaration::Thm(value) => &value.base.name,
            Declaration::Opaque(value) => &value.base.name,
            Declaration::Axiom(value) => &value.base.name,
            _ => {
                return Err(EngineExecutionError::UnexpectedPublication {
                    detail: "local helper owner is not a named declaration",
                });
            }
        };
        let noncomputable = fln_elab::noncomputable::read(batch.engine.environment())
            .map_err(|error| {
                EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                    fln_elab::NatDefinitionElabError::Inference(
                        fln_elab::source::SourceInferenceError::NoncomputableJournal(error),
                    ),
                ))
            })?
            .contains(owner_name)
            || owner_noncomputable;
        for helper in helpers {
            let mut admitted =
                match batch
                    .engine
                    .admit_declaration(helper.clone(), options, limits)?
                {
                    Outcome::Complete(value) => value,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
            // addSmartUnfoldingDefAux resets the predefinition's modifiers.
            // The owner and executable companions keep their original policy.
            let smart = matches!(&admitted.declaration, Declaration::Defn(definition)
                if fln_elab::source::scope::SourceScope::is_smart_unfolding_helper(
                    admitted.engine.environment(), &definition.base.name));
            if noncomputable && !smart {
                // Recursive executable companions are admitted as a mutual
                // declaration, even for a singleton. The whole group has
                // already passed both checkers; carry the owner's suppressed
                // compiler failure to every checked member before publishing
                // any of this batch. A companion must not revive an owner's
                // genuinely noncomputable runtime dependencies.
                if let Declaration::Mutual(definitions) = &admitted.declaration {
                    for definition in definitions {
                        admitted.engine.environment = tag_noncomputable(
                            &admitted.engine,
                            &Declaration::Defn(definition.clone()),
                            &Name::anonymous(),
                            &fln_elab::source::scope::SourceScope::default(),
                        )?;
                    }
                } else {
                    admitted.engine.environment = tag_noncomputable(
                        &admitted.engine,
                        &admitted.declaration,
                        &Name::anonymous(),
                        &fln_elab::source::scope::SourceScope::default(),
                    )?;
                }
                admitted.result_logical_root = admitted.engine.logical_root(options);
            }
            if let Declaration::Defn(definition) = &admitted.declaration {
                if let Some((_, status)) = helper_reducibilities
                    .iter()
                    .find(|(name, _)| *name == definition.base.name)
                {
                    admitted.engine.environment =
                        set_reducibility(&admitted.engine, &definition.base.name, *status)?;
                    admitted.result_logical_root = admitted.engine.logical_root(options);
                }
                if let Some(record) = helper_equations
                    .iter()
                    .find(|record| record.declaration == definition.base.name)
                {
                    record_equation_info(&mut admitted.engine, &admitted.declaration, record)?;
                    admitted.result_logical_root = admitted.engine.logical_root(options);
                }
            }
            batch.engine = admitted.engine.clone();
            batch.admissions.push(admitted);
        }
        batch.result_logical_root = batch.engine.logical_root(options);
        Ok(Outcome::Complete(batch))
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn finish_local_function_admission(
        &self,
        primary: DeclarationAdmission,
        helpers: &[Declaration],
        helper_reducibilities: &[(Name, fln_elab::reducibility::Reducibility)],
        helper_equations: &[fln_elab::source::equation_theorems::journal::Record],
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<SourceDeclarationAdmission>, EngineExecutionError> {
        let declaration = primary.declaration.clone();
        let checker = primary.checker;
        let batch = DeclarationBatchAdmission {
            engine: primary.engine.clone(),
            base_logical_root: primary.base_logical_root,
            result_logical_root: primary.result_logical_root,
            admissions: vec![primary],
            local_instance: None,
            local_symm: Vec::new(),
            local_ext: Vec::new(),
            local_custom_eliminators: Vec::new(),
            local_named_simp: Vec::new(),
            local_simp: Vec::new(),
            congr_theorems: Vec::new(),
        };
        Ok(self
            .finish_local_function_batch(
                batch,
                helpers,
                helper_reducibilities,
                helper_equations,
                options,
                limits,
            )?
            .map_complete(|batch| SourceDeclarationAdmission {
                engine: batch.engine,
                declaration,
                checker,
                base_logical_root: batch.base_logical_root,
                result_logical_root: batch.result_logical_root,
                admissions: batch.admissions,
            }))
    }
}
