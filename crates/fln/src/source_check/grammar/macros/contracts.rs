//! Bind the dedicated quotation compiler to its imported helper contracts.
//!
//! Native helper calls are valid only while source attributes leave their
//! effective behavior unchanged. The pin may itself supply `extern` and
//! `implemented_by` defaults, so absence of attributes is not the criterion.

use crate::{EngineExecutionError, Environment};
use fln_core::name::{LeafView, Name};
use fln_elab::externs::{ExternError, ExternReadError, ExternTable};
use fln_elab::implemented_by::{ImplementedByError, ImplementedByReadError, ImplementedByTable};
use fln_elab::noncomputable::{self, NoncomputableError};
use std::collections::BTreeSet;

struct Meter {
    work: usize,
    limit: usize,
}

impl Meter {
    fn exhausted(&self) -> EngineExecutionError {
        super::limit("source macro helper contracts", self.limit)
    }

    fn spend(&mut self, amount: usize) -> Result<(), EngineExecutionError> {
        self.work = self
            .work
            .checked_add(amount)
            .filter(|work| *work <= self.limit)
            .ok_or_else(|| self.exhausted())?;
        Ok(())
    }
}

struct Contracts {
    externs: ExternTable,
    implementations: ImplementedByTable,
    noncomputable: BTreeSet<Name>,
}

impl Contracts {
    fn read(environment: &Environment, meter: &mut Meter) -> Result<Self, EngineExecutionError> {
        let externs = ExternTable::read_metered(environment, |amount| meter.spend(amount))
            .map_err(|error| match error {
                ExternReadError::Budget(error) => error,
                ExternReadError::Registry(ExternError::Limit) => meter.exhausted(),
                ExternReadError::Registry(_) => {
                    super::unsupported("invalid extern metadata for exported macro helpers")
                }
            })?;
        let implementations =
            ImplementedByTable::read_metered(environment, |amount| meter.spend(amount)).map_err(
                |error| match error {
                    ImplementedByReadError::Budget(error) => error,
                    ImplementedByReadError::Registry(ImplementedByError::Limit) => {
                        meter.exhausted()
                    }
                    ImplementedByReadError::Registry(_) => super::unsupported(
                        "invalid implemented_by metadata for exported macro helpers",
                    ),
                },
            )?;

        // The noncomputable reader has no callback. Precharge every journal
        // visit and byte before asking it to decode or validate a payload.
        meter.spend(1)?;
        let journal = noncomputable::journal_name();
        if let Some(extension) = environment.extension(&journal) {
            meter.spend(extension.len())?;
            for entry in extension.entries() {
                meter.spend(entry.payload.len())?;
            }
        }
        let noncomputable = noncomputable::read(environment).map_err(|error| match error {
            NoncomputableError::Limit => meter.exhausted(),
            _ => super::unsupported("invalid noncomputable metadata for exported macro helpers"),
        })?;
        Ok(Self {
            externs,
            implementations,
            noncomputable,
        })
    }
}

/// Return the actual graph work used, so artifact capture shares one budget
/// with logical validation and IR construction. A failed read grants nothing.
pub(super) fn validate(
    base: &Environment,
    current: &Environment,
    max_work: usize,
) -> Result<usize, EngineExecutionError> {
    let mut meter = Meter {
        work: 0,
        limit: max_work,
    };
    let imported = Contracts::read(base, &mut meter)?;
    let source = Contracts::read(current, &mut meter)?;
    let mut pending = super::dependencies();
    meter.spend(pending.len())?;
    let mut seen = BTreeSet::new();
    while let Some(helper) = pending.pop_first() {
        meter.spend(1)?;
        if !seen.insert(helper.clone()) {
            continue;
        }
        if base.contains(&helper) != current.contains(&helper)
            || imported.externs.get(&helper) != source.externs.get(&helper)
            || imported.implementations.get(&helper) != source.implementations.get(&helper)
            || imported.implementations.implementation(&helper)
                != source.implementations.implementation(&helper)
            || imported.noncomputable.contains(&helper) != source.noncomputable.contains(&helper)
        {
            return Err(super::unsupported(
                "source changes to an exported macro helper's executable contract",
            ));
        }
        // Generated helpers can lack logical headers. Attribute changes on
        // their logical owners must still invalidate this compilation path.
        if matches!(helper.leaf_view(), LeafView::Str("_override" | "_redArg")) {
            meter.spend(1)?;
            pending.insert(helper.parent());
        }
        // Preserve the entire pinned replacement contract, not merely its
        // first edge or final name: a target's attributes affect its behavior.
        if let Some(implementation) = imported.implementations.get(&helper) {
            meter.spend(1)?;
            pending.insert(implementation.clone());
        }
    }
    Ok(meter.work)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::expr::Expr;
    use fln_core::level::Level;
    use fln_elab::{externs, implemented_by};
    use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal};

    fn declaration(environment: &Environment, label: &str) -> Environment {
        environment
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: super::super::name(label),
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                is_unsafe: false,
            }))
            .unwrap()
    }

    fn extern_entry(symbol: &str) -> Vec<externs::ExternEntry> {
        vec![externs::ExternEntry::Standard {
            backend: super::super::name("all"),
            symbol: symbol.into(),
        }]
    }

    #[test]
    fn source_macro_helper_contracts_preserve_defaults_and_charge_exact_work() {
        let helper = super::super::name("Lean.Syntax.getArg");
        let replacement = super::super::name("Native.syntaxGetArg");
        let base = declaration(
            &declaration(&Environment::new(), "Lean.Syntax.getArg"),
            "Native.syntaxGetArg",
        );
        let base = implemented_by::register(&base, &helper, &replacement).unwrap();
        let base = externs::register(&base, &replacement, extern_entry("lean_get_arg")).unwrap();
        let base = noncomputable::register(&base, &helper).unwrap();
        let current = declaration(&base, "Unrelated.helper");
        let current = externs::register(
            &current,
            &super::super::name("Unrelated.helper"),
            extern_entry("unrelated"),
        )
        .unwrap();
        let work = validate(&base, &current, usize::MAX).unwrap();
        assert!(work > 0);
        assert_eq!(validate(&base, &current, work).unwrap(), work);
        assert!(matches!(
            validate(&base, &current, work - 1),
            Err(EngineExecutionError::SourceScopeLimit { .. })
        ));
        assert!(matches!(
            validate(&base, &current, 0),
            Err(EngineExecutionError::SourceScopeLimit { .. })
        ));
    }

    #[test]
    fn source_macro_helper_contracts_refuse_changed_parents_and_replacement_targets() {
        let helper = super::super::name("Lean.Macro.throwUnsupported");
        let replacement = super::super::name("Native.throwUnsupported");
        let base = declaration(
            &declaration(&Environment::new(), "Lean.Macro.throwUnsupported"),
            "Native.throwUnsupported",
        );
        let base = implemented_by::register(&base, &helper, &replacement).unwrap();
        let changed = [
            externs::register(&base, &helper, extern_entry("changed_parent")).unwrap(),
            externs::register(&base, &replacement, extern_entry("changed_target")).unwrap(),
            noncomputable::register(&base, &helper).unwrap(),
            noncomputable::register(&base, &replacement).unwrap(),
            declaration(&base, "Lean.Macro.throwUnsupported._redArg"),
        ];
        for current in changed {
            assert!(matches!(
                validate(&base, &current, usize::MAX),
                Err(EngineExecutionError::NotImplemented { .. })
            ));
        }

        let current = declaration(&base, "Native.otherThrow");
        let current = implemented_by::register(
            &current,
            &replacement,
            &super::super::name("Native.otherThrow"),
        )
        .unwrap();
        assert!(matches!(
            validate(&base, &current, usize::MAX),
            Err(EngineExecutionError::NotImplemented { .. })
        ));
    }
}
