//! Activate a named simp journal only after the complete artifact closure passed
//! admission. Scope and origin direction are metadata; all proof uses still go
//! through the ordinary elaborator and kernel.
use super::*;
use native::named::{self as named, ImportedNamedSimpRule};

fn extension_name() -> Name {
    metadata::method_specs_simp_extension_name()
}

fn registry_error(module: &Name, extension: Name, error: SimpSetError) -> SourceOleanImportError {
    match error {
        SimpSetError::Malformed => SourceOleanImportError::Metadata {
            module: module.clone(),
            declaration: extension,
            reason: "malformed native named simp journal",
        },
        SimpSetError::Limit => SourceOleanImportError::Limit("native named simp journal"),
        error => super::registry_error(module, error),
    }
}

/// Reuse the default importer's closed generic-proof and declaration checks.
/// Phase, scope and origin direction live in the named wrapper. Permutation
/// ordering is derived from the checked theorem by the native simp consumer,
/// never authorized by the foreign flag.
#[cfg(test)]
pub(super) fn operation(
    env: &Environment,
    module: &Name,
    row: &metadata::SimpEntry,
) -> Result<Option<ImportedNamedSimpRule>> {
    operation_for_set(
        env,
        module,
        Name::from_components(["method_specs_simp"]),
        row,
    )
}

fn operation_for_set(
    env: &Environment,
    module: &Name,
    set: Name,
    row: &metadata::SimpEntry,
) -> Result<Option<ImportedNamedSimpRule>> {
    let mut ordinary = row.clone();
    ordinary.scope = None;
    let (post, origin_reverse) = match &mut ordinary.kind {
        metadata::SimpKind::Theorem(theorem) => {
            let metadata = (theorem.post, theorem.origin_reverse);
            theorem.post = true;
            theorem.origin_reverse = false;
            metadata
        }
        _ => (true, false),
    };
    let (rule, deferred) = super::select(env, module, &ordinary)?;
    if deferred {
        return Ok(None);
    }
    Ok(rule.map(|rule| ImportedNamedSimpRule {
        set,
        rule,
        namespace: row.scope.clone(),
        post,
        origin_reverse,
    }))
}

pub(in crate::source_check::modules::imported) struct NamedSimpRows {
    pub method_specs_simps: Vec<metadata::SimpEntry>,
    pub norm_cast_up_simps: Vec<metadata::SimpEntry>,
    pub norm_cast_down_simps: Vec<metadata::SimpEntry>,
    pub norm_cast_squash_simps: Vec<metadata::SimpEntry>,
    pub push_cast_simps: Vec<metadata::SimpEntry>,
    pub bitvec_to_nat_simps: Vec<metadata::SimpEntry>,
    pub bool_to_prop_simps: Vec<metadata::SimpEntry>,
}

impl Replay<'_> {
    /// Register the rows of every named set. A module's own journal has them set by set, and so
    /// has the union: module after module, as every other journal.
    pub(in crate::source_check::modules::imported) fn activate_named(
        &self,
        env: &Environment,
        rows: NamedSimpRows,
        reports: &mut [SourceMetadataReport],
        journals: &mut BTreeMap<Name, (Environment, Environment)>,
    ) -> Result<Outcome<Environment>> {
        type Count = fn(&SourceMetadataReport) -> usize;
        let dotted = |name: &str| Name::from_components(name.split('.'));
        let sets: [(&str, Name, Vec<metadata::SimpEntry>, Count); 7] = [
            (
                "method_specs_simp",
                extension_name(),
                rows.method_specs_simps,
                |report| report.method_specs_simps,
            ),
            (
                native::norm_cast::NORM_CAST_UP_SET,
                dotted(metadata::NORM_CAST_UP_EXTENSION),
                rows.norm_cast_up_simps,
                |report| report.norm_cast_up_simps,
            ),
            (
                native::norm_cast::NORM_CAST_DOWN_SET,
                dotted(metadata::NORM_CAST_DOWN_EXTENSION),
                rows.norm_cast_down_simps,
                |report| report.norm_cast_down_simps,
            ),
            (
                native::norm_cast::NORM_CAST_SQUASH_SET,
                dotted(metadata::NORM_CAST_SQUASH_EXTENSION),
                rows.norm_cast_squash_simps,
                |report| report.norm_cast_squash_simps,
            ),
            (
                native::norm_cast::PUSH_CAST_SET,
                dotted(metadata::PUSH_CAST_EXTENSION),
                rows.push_cast_simps,
                |report| report.push_cast_simps,
            ),
            (
                "bitvec_to_nat",
                dotted(metadata::BITVEC_TO_NAT_EXTENSION),
                rows.bitvec_to_nat_simps,
                |report| report.bitvec_to_nat_simps,
            ),
            (
                "bool_to_prop",
                dotted(metadata::BOOL_TO_PROP_EXTENSION),
                rows.bool_to_prop_simps,
                |report| report.bool_to_prop_simps,
            ),
        ];
        let mut operations = vec![Vec::new(); reports.len()];
        for (set, extension, rows, count_of) in sets {
            let set = Name::from_components([set]);
            let registered = self.activate_named_set(
                env,
                set,
                extension,
                rows,
                reports,
                count_of,
                journals,
                &mut operations,
            )?;
            match registered {
                Outcome::Complete(()) => {}
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        }
        let operations = operations.concat();
        if operations.is_empty() {
            return Ok(Outcome::Complete(env.clone()));
        }
        let next = named::import_rules(env, &operations)
            .map_err(|error| registry_error(&extension_name(), extension_name(), error))?;
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "source-olean/named-simp",
            )));
        }
        Ok(Outcome::Complete(next))
    }

    /// Validate the rows of one set, add them to the journal of their module, and put them behind
    /// what `operations` has for it.
    #[allow(clippy::too_many_arguments)]
    fn activate_named_set(
        &self,
        env: &Environment,
        set: Name,
        extension: Name,
        rows: Vec<metadata::SimpEntry>,
        reports: &mut [SourceMetadataReport],
        count_of: fn(&SourceMetadataReport) -> usize,
        journals: &mut BTreeMap<Name, (Environment, Environment)>,
        operations: &mut [Vec<ImportedNamedSimpRule>],
    ) -> Result<Outcome<()>> {
        macro_rules! cancelled {
            () => {
                if self
                    .cancellation
                    .is_some_and(CancellationProbe::is_cancelled)
                {
                    return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                        "source-olean/named-simp",
                    )));
                }
            };
        }
        cancelled!();
        let expected = reports.iter().try_fold(0usize, |sum, report| {
            sum.checked_add(count_of(report))
                .ok_or(SourceOleanImportError::Limit("named simp entry inventory"))
        })?;
        if expected != rows.len() || self.order.len() != reports.len() {
            return Err(SourceOleanImportError::Internal(
                "decoded named simp entries escaped their module inventory",
            ));
        }
        if expected == 0 {
            return Ok(Outcome::Complete(()));
        }
        let mut scopes = ScopeIndex::new(self.checked, &rows, self.limits.metadata.max_objects)?;
        let mut rows = rows.into_iter();
        for ((&index, report), operations) in self.order.iter().zip(reports).zip(operations) {
            cancelled!();
            let count = count_of(report);
            if count == 0 {
                continue;
            }
            let reachable = scopes.closure(index)?;
            let start = operations.len();
            operations
                .try_reserve(count)
                .map_err(|_| SourceOleanImportError::Limit("named simp operation allocation"))?;
            for _ in 0..count {
                cancelled!();
                let row = rows.next().ok_or(SourceOleanImportError::Internal(
                    "named simp count changed during replay",
                ))?;
                scopes.spend(1)?;
                scopes.authorize_entry(self.origin, env, &reachable, &report.module, &row)?;
                let Some(operation) = operation_for_set(env, &report.module, set.clone(), &row)?
                else {
                    // A recognized set cannot become a misleading empty or partial
                    // set. Unsupported foreign proof forms are a nonanswer, not
                    // evidence that the declarations or a later source proof fail.
                    return Ok(Outcome::Inconclusive(
                        Inconclusive::unsupported("named simp proof metadata").with_progress(
                            format!(
                                "{}: {}",
                                report.module.to_display_string(),
                                origin_of(&row).to_display_string(),
                            ),
                        ),
                    ));
                };
                operations.push(operation);
            }
            let (_, after) =
                journals
                    .get_mut(&report.module)
                    .ok_or(SourceOleanImportError::Internal(
                        "named simp module lost its metadata snapshots",
                    ))?;
            *after = named::import_rules(after, &operations[start..])
                .map_err(|error| registry_error(&report.module, extension.clone(), error))?;
        }
        if rows.next().is_some() {
            return Err(SourceOleanImportError::Internal(
                "unconsumed named simp entries",
            ));
        }
        cancelled!();
        Ok(Outcome::Complete(()))
    }
}
