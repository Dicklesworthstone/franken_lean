//! Imported `@[csimp]` theorems (`Lean.Compiler.CSimp.ext`).
//! All three referenced declarations (`thm_name`, `from_decl_name`, `to_decl_name`)
//! must belong to this module's checked import closure, and the kernel-checked
//! theorem type must equate `from_decl_name` and `to_decl_name` at matching
//! distinct universe parameters.
use super::*;

pub(super) struct Scopes<'a> {
    indices: BTreeMap<&'a Name, usize>,
    owners: BTreeMap<Name, Vec<(usize, &'a ConstantInfo)>>,
    reach: super::structures::ModuleReachCache,
    work_left: u64,
}

fn names(row: &metadata::CSimpEntry) -> [&Name; 3] {
    [&row.thm_name, &row.from_decl_name, &row.to_decl_name]
}

impl<'a> Scopes<'a> {
    pub(super) fn new(
        checked: &'a CheckedOleanSet,
        rows: &[metadata::CSimpEntry],
        work_left: u64,
    ) -> Result<Self> {
        let mut result = Self {
            indices: BTreeMap::new(),
            owners: BTreeMap::new(),
            reach: super::structures::ModuleReachCache::new(
                checked.modules.len(),
                "csimp import-closure work",
                "csimp import-closure allocation",
                "csimp import graph is incomplete",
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
                    owners
                        .try_reserve(1)
                        .map_err(|_| SourceOleanImportError::Limit("csimp ownership allocation"))?;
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
            .ok_or(SourceOleanImportError::Limit("csimp import-closure work"))?;
        Ok(())
    }

    pub(super) fn validate_row(
        &mut self,
        checked: &CheckedOleanSet,
        origin: &Environment,
        active: &Environment,
        module: usize,
        row: &metadata::CSimpEntry,
    ) -> Result<()> {
        for declaration in names(row) {
            self.validate(checked, origin, active, module, declaration)?;
        }
        let (from, to) = fln_elab::csimp::equation(active, &row.thm_name)
            .map_err(|problem| error(&checked.modules[module].name, &row.thm_name, problem))?;
        if from != row.from_decl_name || to != row.to_decl_name {
            return Err(SourceOleanImportError::Metadata {
                module: checked.modules[module].name.clone(),
                declaration: row.thm_name.clone(),
                reason: "csimp extension endpoints disagree with the checked theorem type",
            });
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
        let err = |reason| SourceOleanImportError::Metadata {
            module: checked.modules[module].name.clone(),
            declaration: declaration.clone(),
            reason,
        };
        let target = active
            .find(declaration)
            .ok_or_else(|| err("a csimp entry names no admitted declaration"))?;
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
        Err(err(
            "a csimp entry is outside this module's checked import closure",
        ))
    }
}

pub(super) fn error(
    module: &Name,
    declaration: &Name,
    problem: fln_elab::csimp::Error,
) -> SourceOleanImportError {
    let reason = match problem {
        fln_elab::csimp::Error::Limit => {
            return SourceOleanImportError::Limit("imported csimp attribute journal");
        }
        fln_elab::csimp::Error::InvalidEquation => {
            "csimp theorem is not a valid constant equality with matching universe parameters"
        }
        fln_elab::csimp::Error::Malformed => "malformed imported csimp attribute journal",
    };
    SourceOleanImportError::Metadata {
        module: module.clone(),
        declaration: declaration.clone(),
        reason,
    }
}

pub(super) fn validate_journal(env: &Environment) -> Result<()> {
    fln_elab::csimp::read_imported(env)
        .map(|_| ())
        .map_err(|problem| {
            error(
                &fln_elab::csimp::imported_journal_name(),
                &fln_elab::csimp::imported_journal_name(),
                problem,
            )
        })
}
