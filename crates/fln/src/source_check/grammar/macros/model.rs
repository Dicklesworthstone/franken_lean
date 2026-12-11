//! Bind dedicated MacroM code to the complete pinned logical/runtime model.
//!
//! These immutable comparison rows are mechanically obtained from the three
//! independently decoded Init.Prelude fixtures. Regenerate and check with:
//! `cargo run -p fln-olean --example source_macro_contracts -- --write`
//! `cargo run -p fln-olean --example source_macro_contracts -- --check`.
//! The conditional scalar model uses the exact Init.Meta.Defs import closure;
//! the raw-syntax model uses only Init.Notation. The extractor's
//! `--write-coercions` / `--check-coercions` and `--write-raw-coercions` /
//! `--check-raw-coercions` modes read independent bytes from `FLN_REFERENCE_LIB`.
//! No comparison row installs or admits a declaration. A caller must supply
//! the checked complete runtime import view: public source signatures do not
//! expose every helper implementation and cannot prove this contract.

use crate::{EngineExecutionError, Environment};
use fln_core::name::Name;
use fln_elab::externs::{ExternEntry, ExternError, ExternReadError, ExternTable};
use fln_elab::implemented_by::{ImplementedByError, ImplementedByReadError, ImplementedByTable};
use fln_elab::noncomputable::{self, NoncomputableError};
use std::collections::BTreeSet;
use std::sync::OnceLock;

#[path = "model_encoding.rs"]
mod encoding;

struct Expected {
    name: Name,
    digest: &'static str,
    implementation: Option<Name>,
    native: &'static str,
    noncomputable: bool,
}

fn parse_inventory(text: &'static str) -> Vec<Expected> {
    let mut names = BTreeSet::new();
    let rows = text
        .lines()
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(|line| {
            let fields = line.split('\t').collect::<Vec<_>>();
            let [label, digest, implementation, native, noncomputable] = fields.as_slice() else {
                unreachable!("fixed source macro model column count");
            };
            let name = encoding::decode_name(label).expect("fixed source macro model name");
            assert!(names.insert(name.clone()), "unique pinned model name");
            Expected {
                name,
                digest,
                implementation: (*implementation != "-").then(|| {
                    encoding::decode_name(implementation).expect("fixed model implementation")
                }),
                native,
                noncomputable: noncomputable.parse().expect("fixed noncomputable marker"),
            }
        })
        .collect::<Vec<_>>();
    assert!(!rows.is_empty(), "the pinned macro model must be generated");
    rows
}

fn inventory() -> &'static [Expected] {
    static INVENTORY: OnceLock<Vec<Expected>> = OnceLock::new();
    INVENTORY.get_or_init(|| {
        let rows = parse_inventory(include_str!("model.tsv"));
        let names = rows.iter().map(|entry| entry.name.clone()).collect();
        assert!(
            super::dependencies().is_subset(&names),
            "every compiler helper is bound"
        );
        rows
    })
}

fn coercion_inventory() -> &'static [Expected] {
    static INVENTORY: OnceLock<Vec<Expected>> = OnceLock::new();
    INVENTORY.get_or_init(|| parse_inventory(include_str!("coercions_model.tsv")))
}

fn raw_coercion_inventory() -> &'static [Expected] {
    static INVENTORY: OnceLock<Vec<Expected>> = OnceLock::new();
    INVENTORY.get_or_init(|| parse_inventory(include_str!("raw_coercions_model.tsv")))
}

pub(super) fn contains(name: &Name) -> bool {
    inventory()
        .iter()
        .any(|entry| entry.digest != "-" && &entry.name == name)
}

pub(super) fn contains_coercion(name: &Name) -> bool {
    coercion_inventory()
        .iter()
        .chain(raw_coercion_inventory())
        .any(|entry| entry.digest != "-" && &entry.name == name)
}

/// A value-dependent search bridge is trusted by its complete admitted
/// declaration, never merely by a familiar global name.
pub(super) fn is_pinned_coercion(environment: &Environment, name: &Name) -> bool {
    coercion_inventory()
        .iter()
        .chain(raw_coercion_inventory())
        .any(|expected| {
            &expected.name == name
                && expected.digest != "-"
                && environment
                    .entry(name)
                    .is_some_and(|entry| entry.digest().to_hex() == expected.digest)
        })
}

struct Meter {
    used: usize,
    maximum: usize,
}

impl Meter {
    fn error(&self) -> EngineExecutionError {
        super::limit("source macro pinned model work", self.maximum)
    }

    fn charge(&mut self, amount: usize) -> Result<(), EngineExecutionError> {
        self.used = self
            .used
            .checked_add(amount)
            .filter(|used| *used <= self.maximum)
            .ok_or_else(|| self.error())?;
        Ok(())
    }
}

pub(crate) fn validate(
    environment: &Environment,
    runtime_initializers: &BTreeSet<Name>,
    max_work: usize,
) -> Result<usize, EngineExecutionError> {
    validate_inventory(environment, runtime_initializers, max_work, inventory())
}

/// Coercion dictionaries are needed only when the source program actually
/// selected a scalar conversion. Explicitly annotated antiquotations do not
/// acquire a dependency on Init.Coe or Init.Meta.Defs merely by being exported.
pub(crate) fn validate_coercions(
    environment: &Environment,
    runtime_initializers: &BTreeSet<Name>,
    max_work: usize,
) -> Result<usize, EngineExecutionError> {
    validate_inventory(
        environment,
        runtime_initializers,
        max_work,
        coercion_inventory(),
    )
}

/// A standalone quoted rule selects the raw-syntax conversion supplied by
/// Init.Notation. Its complete runtime contract does not require Meta.Defs'
/// separate conversions between different typed syntax categories.
pub(crate) fn validate_raw_coercions(
    environment: &Environment,
    runtime_initializers: &BTreeSet<Name>,
    max_work: usize,
) -> Result<usize, EngineExecutionError> {
    validate_inventory(
        environment,
        runtime_initializers,
        max_work,
        raw_coercion_inventory(),
    )
}

fn validate_inventory(
    environment: &Environment,
    runtime_initializers: &BTreeSet<Name>,
    max_work: usize,
    entries: &[Expected],
) -> Result<usize, EngineExecutionError> {
    let mut meter = Meter {
        used: 0,
        maximum: max_work,
    };
    meter.charge(1)?;
    let externs =
        ExternTable::read_metered(environment, |work| meter.charge(work)).map_err(|error| {
            match error {
                ExternReadError::Budget(error) => error,
                ExternReadError::Registry(ExternError::Limit) => meter.error(),
                ExternReadError::Registry(_) => {
                    super::unsupported("invalid pinned macro helper extern metadata")
                }
            }
        })?;
    let implementations = ImplementedByTable::read_metered(environment, |work| meter.charge(work))
        .map_err(|error| match error {
            ImplementedByReadError::Budget(error) => error,
            ImplementedByReadError::Registry(ImplementedByError::Limit) => meter.error(),
            ImplementedByReadError::Registry(_) => {
                super::unsupported("invalid pinned macro helper replacement metadata")
            }
        })?;
    meter.charge(1)?;
    if let Some(state) = environment.extension(&noncomputable::journal_name()) {
        meter.charge(state.len())?;
        for entry in state.entries() {
            meter.charge(entry.payload.len())?;
        }
    }
    let noncomputable = noncomputable::read(environment).map_err(|error| match error {
        NoncomputableError::Limit => meter.error(),
        _ => super::unsupported("invalid pinned macro helper noncomputable metadata"),
    })?;
    for expected in entries {
        meter.charge(1)?;
        // Initialization can replace a value while leaving its checked logical
        // fallback and ordinary executable attributes unchanged. These pure
        // native helpers must retain the pin's initialization-free contract.
        if runtime_initializers.contains(&expected.name) {
            return Err(super::unsupported(
                "exported macro helper requires runtime initialization",
            ));
        }
        let matches = if expected.digest == "-" {
            !environment.contains(&expected.name)
        } else {
            environment
                .entry(&expected.name)
                .is_some_and(|entry| entry.digest().to_hex() == expected.digest)
        };
        if !matches {
            return Err(super::unsupported(
                "exported macro types or helpers differ from the complete pinned model",
            ));
        }
        if implementations.get(&expected.name) != expected.implementation.as_ref()
            || noncomputable.contains(&expected.name) != expected.noncomputable
        {
            return Err(super::unsupported(
                "exported macro helper execution selection differs from the pin",
            ));
        }
        let entries = externs.get(&expected.name);
        if expected.native == "-" && entries.is_none() {
            continue;
        }
        let observed = encoding::externs(entries.map(|entries| {
            entries.iter().map(|entry| match entry {
                ExternEntry::Adhoc { backend } => encoding::External::Adhoc(backend),
                ExternEntry::Inline { backend, pattern } => {
                    encoding::External::Inline(backend, pattern)
                }
                ExternEntry::Standard { backend, symbol } => {
                    encoding::External::Standard(backend, symbol)
                }
                ExternEntry::Opaque => encoding::External::Opaque,
            })
        }));
        meter.charge(observed.len())?;
        if observed != expected.native {
            return Err(super::unsupported(
                "exported macro helper extern binding differs from the pin",
            ));
        }
    }
    Ok(meter.used)
}

#[cfg(test)]
#[path = "model_tests.rs"]
mod model_tests;
