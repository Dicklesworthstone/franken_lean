//! Global extra overrides may target a dependency, but never an unrelated root.
//! Index only referenced names; metadata still requires an admitted declaration.
use super::*;

pub(super) struct Scopes<'a> {
    indices: BTreeMap<&'a Name, usize>,
    owners: BTreeMap<Name, Vec<(usize, &'a ConstantInfo)>>,
    reach: super::structures::ModuleReachCache,
    work_left: u64,
    coercion: bool,
}

impl<'a> Scopes<'a> {
    pub(super) fn new(
        checked: &'a CheckedOleanSet,
        rows: &[metadata::ReducibilityExtraEntry],
        work_left: u64,
    ) -> Result<Self> {
        Self::from_names(
            checked,
            rows.iter().map(|row| &row.declaration),
            work_left,
            false,
        )
    }

    pub(super) fn coercions(
        checked: &'a CheckedOleanSet,
        rows: &[metadata::CoeEntry],
        work_left: u64,
    ) -> Result<Self> {
        Self::from_names(
            checked,
            rows.iter().map(|row| &row.declaration),
            work_left,
            true,
        )
    }

    fn from_names<'n>(
        checked: &'a CheckedOleanSet,
        names: impl IntoIterator<Item = &'n Name>,
        work_left: u64,
        coercion: bool,
    ) -> Result<Self> {
        let mut result = Self {
            indices: BTreeMap::new(),
            owners: BTreeMap::new(),
            reach: super::structures::ModuleReachCache::new(
                checked.modules.len(),
                "reducibility extra import-closure work",
                "reducibility extra import-closure allocation",
                "reducibility extra import graph is incomplete",
            ),
            work_left,
            coercion,
        };
        for name in names {
            result.tick()?;
            result.owners.entry(name.clone()).or_default();
        }
        if result.owners.is_empty() {
            return Ok(result);
        }
        for (index, module) in checked.modules.iter().enumerate() {
            result.tick()?;
            result.indices.insert(&module.name, index);
            for constant in &module.decoded.constants {
                result.tick()?;
                if let Some(owners) = result.owners.get_mut(constant.name()) {
                    owners.try_reserve(1).map_err(|_| {
                        SourceOleanImportError::Limit("reducibility extra ownership allocation")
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
                "reducibility extra import-closure work",
            ))?;
        Ok(())
    }

    pub(super) fn validate(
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
        let target = active.find(declaration).ok_or_else(|| {
            error(if self.coercion {
                "a coercion registration names no admitted declaration"
            } else {
                "a reducibility override names no admitted declaration"
            })
        })?;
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
        Err(error(if self.coercion {
            "a coercion registration is outside this module's checked import closure"
        } else {
            "a reducibility override is outside this module's checked import closure"
        }))
    }
}

pub(super) fn error(
    module: &Name,
    declaration: &Name,
    error: fln_elab::reducibility::ReducibilityError,
) -> SourceOleanImportError {
    use fln_elab::reducibility::ReducibilityError;
    let reason = match error {
        ReducibilityError::Limit => {
            return SourceOleanImportError::Limit("reducibility journal");
        }
        ReducibilityError::UnknownDeclaration(_) => {
            "a reducibility status names no admitted declaration"
        }
        ReducibilityError::Malformed | ReducibilityError::Instances(_) => {
            "malformed reducibility status"
        }
    };
    SourceOleanImportError::Metadata {
        module: module.clone(),
        declaration: declaration.clone(),
        reason,
    }
}
