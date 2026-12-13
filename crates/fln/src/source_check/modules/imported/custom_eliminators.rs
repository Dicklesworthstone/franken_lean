//! A module may register dependency custom eliminators, but never names from sibling roots.
//! Every target type and eliminator declaration must lie in the recording module's checked closure.
use super::*;

pub(super) struct Scopes<'a> {
    indices: BTreeMap<&'a Name, usize>,
    owners: BTreeMap<Name, Vec<(usize, &'a ConstantInfo)>>,
    reach: super::structures::ModuleReachCache,
    work_left: u64,
}

fn names(row: &metadata::CustomEliminatorEntry) -> impl Iterator<Item = &Name> {
    std::iter::once(&row.elim_name).chain(row.type_names.iter())
}

impl<'a> Scopes<'a> {
    pub(super) fn new(
        checked: &'a CheckedOleanSet,
        rows: &[metadata::CustomEliminatorEntry],
        work_left: u64,
    ) -> Result<Self> {
        let mut result = Self {
            indices: BTreeMap::new(),
            owners: BTreeMap::new(),
            reach: super::structures::ModuleReachCache::new(
                checked.modules.len(),
                "custom-eliminator import-closure work",
                "custom-eliminator import-closure allocation",
                "custom-eliminator import graph is incomplete",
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
                        SourceOleanImportError::Limit("custom-eliminator ownership allocation")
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
                "custom-eliminator import-closure work",
            ))?;
        Ok(())
    }

    pub(super) fn validate_row(
        &mut self,
        checked: &CheckedOleanSet,
        origin: &Environment,
        active: &Environment,
        module: usize,
        row: &metadata::CustomEliminatorEntry,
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
            .ok_or_else(|| error("a custom-eliminator entry names no admitted declaration"))?;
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
            "a custom-eliminator entry is outside this module's checked import closure",
        ))
    }
}

pub(super) fn error(
    module: &Name,
    error: fln_elab::custom_eliminators::CustomEliminatorError,
) -> SourceOleanImportError {
    SourceOleanImportError::CustomEliminator {
        module: module.clone(),
        error,
    }
}
