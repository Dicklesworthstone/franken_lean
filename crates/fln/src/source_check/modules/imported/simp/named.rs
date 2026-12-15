//! Activate a named simp journal only after the complete artifact closure passed
//! admission. Scope and origin direction are metadata; all proof uses still go
//! through the ordinary elaborator and kernel.
use super::*;
use native::named::{self as named, ImportedNamedSimpRule};

fn extension_name() -> Name {
    metadata::method_specs_simp_extension_name()
}

fn registry_error(module: &Name, error: SimpSetError) -> SourceOleanImportError {
    match error {
        SimpSetError::Malformed => SourceOleanImportError::Metadata {
            module: module.clone(),
            declaration: extension_name(),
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
pub(super) fn operation(
    env: &Environment,
    module: &Name,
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
        set: Name::from_components(["method_specs_simp"]),
        rule,
        namespace: row.scope.clone(),
        post,
        origin_reverse,
    }))
}

impl Replay<'_> {
    pub(in crate::source_check::modules::imported) fn activate_named(
        &self,
        env: &Environment,
        rows: Vec<metadata::SimpEntry>,
        reports: &mut [SourceMetadataReport],
        journals: &mut BTreeMap<Name, (Environment, Environment)>,
    ) -> Result<Outcome<Environment>> {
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
            sum.checked_add(report.method_specs_simps)
                .ok_or(SourceOleanImportError::Limit("named simp entry inventory"))
        })?;
        if expected != rows.len() || self.order.len() != reports.len() {
            return Err(SourceOleanImportError::Internal(
                "decoded named simp entries escaped their module inventory",
            ));
        }
        let mut scopes = ScopeIndex::new(self.checked, &rows, self.limits.metadata.max_objects)?;
        let mut rows = rows.into_iter();
        let mut operations = Vec::new();
        operations
            .try_reserve(expected)
            .map_err(|_| SourceOleanImportError::Limit("named simp operation allocation"))?;
        for (&index, report) in self.order.iter().zip(reports) {
            cancelled!();
            if report.method_specs_simps == 0 {
                continue;
            }
            let reachable = scopes.closure(index)?;
            let start = operations.len();
            for _ in 0..report.method_specs_simps {
                cancelled!();
                let row = rows.next().ok_or(SourceOleanImportError::Internal(
                    "named simp count changed during replay",
                ))?;
                scopes.spend(1)?;
                scopes.authorize_entry(self.origin, env, &reachable, &report.module, &row)?;
                let Some(operation) = operation(env, &report.module, &row)? else {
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
                .map_err(|error| registry_error(&report.module, error))?;
        }
        if rows.next().is_some() {
            return Err(SourceOleanImportError::Internal(
                "unconsumed named simp entries",
            ));
        }
        cancelled!();
        let next = named::import_rules(env, &operations)
            .map_err(|error| registry_error(&extension_name(), error))?;
        cancelled!();
        Ok(Outcome::Complete(next))
    }
}
