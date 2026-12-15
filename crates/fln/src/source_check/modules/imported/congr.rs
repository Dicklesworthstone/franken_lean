//! A module may register dependency congruence theorems, but never names from
//! sibling roots. Both the theorem and target function are checked in the
//! recording module's checked import closure, and arity is derived from the
//! checked theorem type rather than trusting `.olean` metadata.
use super::*;

pub(super) struct Scopes<'a> {
    indices: BTreeMap<&'a Name, usize>,
    owners: BTreeMap<Name, Vec<(usize, &'a ConstantInfo)>>,
    reach: super::structures::ModuleReachCache,
    work_left: u64,
}

fn names(row: &metadata::CongrEntry) -> [&Name; 2] {
    [&row.theorem_name, &row.fun_name]
}

impl<'a> Scopes<'a> {
    pub(super) fn new(
        checked: &'a CheckedOleanSet,
        rows: &[metadata::CongrEntry],
        work_left: u64,
    ) -> Result<Self> {
        let mut result = Self {
            indices: BTreeMap::new(),
            owners: BTreeMap::new(),
            reach: super::structures::ModuleReachCache::new(
                checked.modules.len(),
                "congruence import-closure work",
                "congruence import-closure allocation",
                "congruence import graph is incomplete",
            ),
            work_left,
        };
        if rows.is_empty() {
            return Ok(result);
        }
        for row in rows {
            result.tick()?;
            for name in names(row) {
                result.tick()?;
                result.owners.entry(name.clone()).or_default();
            }
        }
        for (index, module) in checked.modules.iter().enumerate() {
            result.tick()?;
            result.indices.insert(&module.name, index);
            for constant in &module.decoded.constants {
                result.tick()?;
                if let Some(owners) = result.owners.get_mut(constant.name()) {
                    owners.try_reserve(1).map_err(|_| {
                        SourceOleanImportError::Limit("congruence ownership allocation")
                    })?;
                    owners.push((index, constant));
                }
            }
        }
        Ok(result)
    }

    fn tick(&mut self) -> Result<()> {
        self.work_left = self
            .work_left
            .checked_sub(1)
            .ok_or(SourceOleanImportError::Limit(
                "congruence import-closure work",
            ))?;
        Ok(())
    }

    pub(super) fn validate_row(
        &mut self,
        checked: &CheckedOleanSet,
        origin: &Environment,
        active: &Environment,
        module: usize,
        row: &metadata::CongrEntry,
    ) -> Result<()> {
        for declaration in names(row) {
            self.validate(checked, origin, active, module, declaration)?;
        }
        Ok(())
    }

    fn validate(
        &mut self,
        checked: &CheckedOleanSet,
        origin: &Environment,
        active: &Environment,
        module: usize,
        declaration: &Name,
    ) -> Result<()> {
        self.tick()?;
        let error = |reason| SourceOleanImportError::Metadata {
            module: checked.modules[module].name.clone(),
            declaration: declaration.clone(),
            reason,
        };
        let target = active
            .find(declaration)
            .ok_or_else(|| error("a congruence entry names no admitted declaration"))?;
        if origin.find(declaration) == Some(target) {
            return Ok(());
        }
        let reachable = self
            .reach
            .closure(checked, &self.indices, module, &mut self.work_left)?;
        if self.owners.get(declaration).is_some_and(|owners| {
            owners.iter().any(|(owner, constant)| {
                super::structures::ModuleReachCache::contains(reachable, *owner)
                    && *constant == target
            })
        }) {
            return Ok(());
        }
        Err(error(
            "a congruence entry is outside this module's checked import closure",
        ))
    }
}

pub(super) fn error(
    module: &Name,
    error: fln_elab::congr::CongrRegistryError,
) -> SourceOleanImportError {
    SourceOleanImportError::Congr {
        module: module.clone(),
        error,
    }
}
