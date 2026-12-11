//! Bind standard metaExt marks to their checked owners and import windows.
use super::*;
use crate::source_check::modules::phase;

pub(super) struct Replay<'a> {
    pub checked: &'a CheckedOleanSet,
    pub order: &'a [usize],
    pub limits: &'a SourceOleanImportLimits,
    pub cancellation: Option<&'a dyn CancellationProbe>,
}

fn failure(module: &Name, error: EngineExecutionError) -> SourceOleanImportError {
    match error {
        EngineExecutionError::SourceScopeLimit { .. } => {
            SourceOleanImportError::Limit("checked meta annotation replay")
        }
        _ => SourceOleanImportError::Metadata {
            module: module.clone(),
            declaration: phase::journal_name(),
            reason: "invalid checked meta annotation receipt",
        },
    }
}

impl Replay<'_> {
    pub(super) fn activate(
        &self,
        environment: &Environment,
        rows: Vec<Name>,
        reports: &[SourceMetadataReport],
        journals: &mut BTreeMap<Name, (Environment, Environment)>,
    ) -> Result<Outcome<Environment>> {
        macro_rules! cancelled {
            () => {
                if self
                    .cancellation
                    .is_some_and(CancellationProbe::is_cancelled)
                {
                    return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                        "source-olean/meta-annotations",
                    )));
                }
            };
        }
        cancelled!();
        let expected = reports.iter().try_fold(0usize, |total, report| {
            total
                .checked_add(report.meta)
                .ok_or(SourceOleanImportError::Limit("meta annotation inventory"))
        })?;
        if expected != rows.len() || self.order.len() != reports.len() {
            return Err(SourceOleanImportError::Internal(
                "meta annotations escaped their exact module inventory",
            ));
        }
        let mut work_left = usize::try_from(self.limits.metadata.max_objects).unwrap_or(usize::MAX);
        let mut bytes_left = self.limits.metadata.max_bytes;
        let mut rows = rows.into_iter();
        let mut next = environment.clone();
        for (&index, report) in self.order.iter().zip(reports) {
            cancelled!();
            if report.meta == 0 {
                continue;
            }
            let mut owners = AttributeOwners::new(
                &self.checked.modules[index].decoded.constants,
                report.meta,
                self.limits.check.max_declarations,
                self.limits.metadata.max_entries,
            )?;
            let (_, after) =
                journals
                    .get_mut(&report.module)
                    .ok_or(SourceOleanImportError::Internal(
                        "meta annotation module lost its checked snapshots",
                    ))?;
            for _ in 0..report.meta {
                cancelled!();
                let declaration = rows.next().ok_or(SourceOleanImportError::Internal(
                    "meta annotation count changed during replay",
                ))?;
                owners.validate(&next, &report.module, &declaration)?;
                let window = phase::register_imported(
                    after,
                    &report.module,
                    std::slice::from_ref(&declaration),
                    work_left,
                    bytes_left,
                )
                .map_err(|error| failure(&report.module, error))?;
                work_left -= window.work;
                bytes_left -= window.bytes;
                *after = window.environment;
                let union = phase::register_imported(
                    &next,
                    &report.module,
                    std::slice::from_ref(&declaration),
                    work_left,
                    bytes_left,
                )
                .map_err(|error| failure(&report.module, error))?;
                work_left -= union.work;
                bytes_left -= union.bytes;
                next = union.environment;
            }
        }
        if rows.next().is_some() {
            return Err(SourceOleanImportError::Internal(
                "unconsumed meta annotations",
            ));
        }
        cancelled!();
        // With no row replayed and no inherited journal there is nothing to read:
        // `read_metered` would charge its one unit to find no extension, and an
        // import that replays no annotation must not need metadata work.
        if expected == 0 && next.extension(&phase::journal_name()).is_none() {
            return Ok(Outcome::Complete(next));
        }
        // A stale, malformed or duplicated inherited mark is never interpreted
        // as an unmarked runtime declaration.
        let _ = phase::read_metered(&next, work_left, bytes_left)
            .map_err(|error| failure(&phase::journal_name(), error))?;
        cancelled!();
        Ok(Outcome::Complete(next))
    }
}
