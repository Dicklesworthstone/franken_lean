//! Source declarations may own lifted helpers. Retain each council receipt and
//! root transition; never claim the owner's checker admitted its helpers.
use super::*;
use fln_elab::reducibility::{ReducibilityError, ReducibilityTable};

/// One source declaration and all of its separately checked local helpers.
/// `checker` describes the primary declaration only. `admissions` carries every
/// actual transition in publication order: auxiliary predecessors, the primary,
/// and any later local helpers. Metadata always describes the primary itself.
#[derive(Debug)]
pub struct SourceDeclarationAdmission {
    pub engine: Engine,
    pub declaration: Declaration,
    pub base_logical_root: DeferredRoot,
    pub result_logical_root: DeferredRoot,
    pub checker: CheckerAgreement,
    pub admissions: Vec<DeclarationAdmission>,
}
impl SourceDeclarationAdmission {
    pub(crate) fn from_primary(primary: DeclarationAdmission) -> Self {
        Self {
            engine: primary.engine.clone(),
            declaration: primary.declaration.clone(),
            checker: primary.checker,
            base_logical_root: primary.base_logical_root.clone(),
            result_logical_root: primary.result_logical_root.clone(),
            admissions: vec![primary],
        }
    }

    pub fn into_batch(self) -> DeclarationBatchAdmission {
        self.into_parts().0
    }

    fn into_parts(self) -> (DeclarationBatchAdmission, Declaration, CheckerAgreement) {
        let batch = DeclarationBatchAdmission {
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
        };
        (batch, self.declaration, self.checker)
    }
}

fn reducibility_error(error: ReducibilityError) -> EngineExecutionError {
    EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
        fln_elab::NatDefinitionElabError::Inference(
            fln_elab::source::SourceInferenceError::Unification(Box::new(
                fln_elab::constraint::unify::UnificationError::Reducibility(error),
            )),
        ),
    ))
}

impl Engine {
    pub(crate) fn local_function_reducibilities(
        &self,
    ) -> Result<ReducibilityTable, EngineExecutionError> {
        ReducibilityTable::read_shared(self.environment()).map_err(reducibility_error)
    }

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
        if helpers.is_empty() && helper_reducibilities.is_empty() {
            // Even with no statuses to compare, the successor's entire
            // journal must be valid before preparing its body.
            ReducibilityTable::validate(batch.engine.environment()).map_err(reducibility_error)?;
            return Ok(Outcome::Complete(batch));
        }
        // A structural functional or a well-founded local was admitted before its
        // owner, among the auxiliaries. Its metadata belongs to this transition too.
        let earlier = |name: &Name| {
            !helpers.iter().any(|helper| {
                matches!(helper, Declaration::Defn(definition) if definition.base.name == *name)
            })
        };
        let mut updated = false;
        let existing = batch.engine.local_function_reducibilities()?;
        for (helper_name, status) in helper_reducibilities {
            if earlier(helper_name)
                && matches!(
                    batch.engine.environment().find(helper_name),
                    Some(ConstantInfo::Defn(_))
                )
                && existing.get(helper_name) != Some(*status)
            {
                batch.engine.environment = set_reducibility(&batch.engine, helper_name, *status)?;
                updated = true;
            }
        }
        for record in helper_equations {
            if !earlier(&record.declaration) {
                continue;
            }
            if let Some(ConstantInfo::Defn(definition)) = batch
                .engine
                .environment()
                .find(&record.declaration)
                .cloned()
            {
                record_equation_info(&mut batch.engine, &Declaration::Defn(definition), record)?;
                updated = true;
            }
        }
        if updated {
            batch.result_logical_root = batch.engine.deferred_root(options);
            if let Some(last) = batch.admissions.last_mut() {
                last.engine = batch.engine.clone();
                last.result_logical_root = batch.result_logical_root.clone();
            }
        }
        if helpers.is_empty() {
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
                admitted.result_logical_root = admitted.engine.deferred_root(options);
            }
            if let Declaration::Defn(definition) = &admitted.declaration {
                if let Some((_, status)) = helper_reducibilities
                    .iter()
                    .find(|(name, _)| *name == definition.base.name)
                {
                    admitted.engine.environment =
                        set_reducibility(&admitted.engine, &definition.base.name, *status)?;
                    admitted.result_logical_root = admitted.engine.deferred_root(options);
                }
                if let Some(record) = helper_equations
                    .iter()
                    .find(|record| record.declaration == definition.base.name)
                {
                    record_equation_info(&mut admitted.engine, &admitted.declaration, record)?;
                    admitted.result_logical_root = admitted.engine.deferred_root(options);
                }
            }
            batch.engine = admitted.engine.clone();
            batch.admissions.push(admitted);
        }
        batch.result_logical_root = batch.engine.deferred_root(options);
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
        let (batch, declaration, checker) =
            SourceDeclarationAdmission::from_primary(primary).into_parts();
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

#[cfg(test)]
mod tests {
    use super::*;
    use fln_elab::constraint::unify::UnificationError;
    use fln_elab::reducibility::Reducibility;
    use fln_elab::source::SourceInferenceError;

    #[test]
    fn no_helpers_still_checks_the_successor_journal_after_a_status_update() {
        let engine = Engine::from_environment(Environment::new());
        let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
        let options = KVMap::new();
        let name = Name::from_components(["owner"]);
        let owner = Declaration::Defn(DefinitionVal {
            base: ConstantVal {
                name: name.clone(),
                level_params: Vec::new(),
                type_: Expr::sort(Level::one()),
            },
            value: Expr::sort(Level::zero()),
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: vec![name.clone()],
        });
        let batch = engine
            .admit_declarations(&[owner], &options, limits)
            .unwrap()
            .into_complete()
            .unwrap();
        let finish = |batch, updates: &[(Name, Reducibility)]| {
            engine.finish_local_function_batch(batch, &[], updates, &[], &options, limits)
        };
        let before = batch.result_logical_root.clone();
        let updated = finish(batch, &[(name.clone(), Reducibility::Irreducible)])
            .unwrap()
            .into_complete()
            .unwrap();
        let root = updated.result_logical_root.clone();
        assert_ne!(root, before);
        let mut batch = finish(updated, &[]).unwrap().into_complete().unwrap();
        assert_eq!(batch.result_logical_root, root);
        assert_eq!(batch.admissions[0].result_logical_root, root);
        assert_eq!(batch.engine.logical_root(&options), root);
        let raw = ReducibilityTable::read(batch.engine.environment()).unwrap();
        assert_eq!(raw.get(&name), Some(Reducibility::Irreducible));

        // Only the successor carries the bad suffix. Reading the predecessor
        // or skipping validation because there are no updates would succeed.
        batch.engine.environment = batch
            .engine
            .environment()
            .push_extension_entry(&fln_elab::reducibility::export::journal_name(), Vec::new())
            .unwrap();
        assert_eq!(
            finish(batch, &[]).unwrap_err(),
            EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                fln_elab::NatDefinitionElabError::Inference(SourceInferenceError::Unification(
                    Box::new(UnificationError::Reducibility(ReducibilityError::Malformed))
                ))
            ))
        );
    }
}
