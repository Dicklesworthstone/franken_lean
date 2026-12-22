//! Bind dedicated MacroM code to the complete pinned logical/runtime model.
//!
//! These immutable comparison rows are mechanically obtained from the three
//! independently decoded Init.Prelude fixtures. Regenerate and check with:
//! `cargo run -p fln-olean --example source_macro_contracts -- --write`
//! `cargo run -p fln-olean --example source_macro_contracts -- --check`.
//! Generate source_model.tsv with `--source-prelude` on a native Prelude.olean.
//! A changed proof or annotation in our own Prelude makes it stale, which also
//! stops that native build; `extract_text_equality SourcePrelude <Prelude.lean> Model`
//! refreshes the digests from source. Include the entire pin dictionary filter.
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

#[derive(Eq, Ord, PartialEq, PartialOrd)]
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

/// Pick one *complete* inventory before the validation walk. Our own Prelude's
/// Nat.div differs from the pin's, so it tells the two producers apart. It only
/// chooses the table to check; it cannot authorize a single helper. A
/// conflicting row never causes a retry with the other table.
fn source_inventory(environment: &Environment) -> Option<&'static [Expected]> {
    static SOURCE: OnceLock<(Vec<Expected>, usize)> = OnceLock::new();
    let (rows, selector) = SOURCE.get_or_init(|| {
        let rows = parse_inventory(include_str!("source_model.tsv"));
        let position = |rows: &[Expected]| {
            let selector = super::name("Nat.div");
            rows.iter()
                .position(|row| row.name == selector)
                .expect("native comparison includes Nat.div")
        };
        let selector = position(&rows);
        assert_ne!(
            rows[selector].digest,
            inventory()[position(inventory())].digest,
            "ambiguous source producer"
        );
        let names: BTreeSet<_> = rows.iter().map(|row| &row.name).collect();
        assert!(inventory().iter().all(|row| names.contains(&row.name)));
        (rows, selector)
    });
    let expected = &rows[*selector];
    environment
        .entry(&expected.name)
        .is_some_and(|entry| entry.digest().to_hex() == expected.digest)
        .then_some(rows)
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
    validate_inventory(
        environment,
        runtime_initializers,
        max_work,
        source_inventory(environment).unwrap_or_else(inventory),
    )
}

/// The native Prelude closure includes the complete Name implementation,
/// its hash workers and all selected or absent recursive companions. Physical
/// parser data needs the same logical constructors as quotation. Only a
/// foreign producer may continue to the separate reference adapter.
pub(crate) fn validate_native_parser_names(
    environment: &Environment,
    runtime_initializers: &BTreeSet<Name>,
    max_work: usize,
) -> Result<Option<usize>, EngineExecutionError> {
    use fln_elab::{computed_fields, records::RecordBudget};
    let Some(rows) = source_inventory(environment) else {
        return Ok(None);
    };
    let mut meter = Meter {
        used: validate_inventory(environment, runtime_initializers, max_work, rows)?,
        maximum: max_work,
    };
    // The logical data reader never executes a constructor or accesses a
    // cache slot. The generated inventory above binds the exact checked
    // bodies (including overrides). Require the matching Name claim as well.
    // Runtime use still requires the separate, kernel-budgeted regeneration.
    let invalid = || super::unsupported("unexpected native Name computed-field metadata");
    let (claim, used) = computed_fields::claim_with_work(
        environment,
        &super::name("Lean.Name"),
        RecordBudget {
            max_nodes: max_work - meter.used,
            ..Default::default()
        },
    )
    .map_err(|error| {
        if error.is_resource_limit() {
            meter.error()
        } else {
            invalid()
        }
    })?;
    meter.charge(used)?;
    let claim = claim.ok_or_else(invalid)?;
    if claim.fields != [super::name("Lean.Name.hash")] || claim.inline_fields != claim.fields {
        return Err(invalid());
    }
    Ok(Some(meter.used))
}

/// Coercion dictionaries are needed only when the source program actually
/// selected a scalar conversion. Explicitly annotated antiquotations do not
/// acquire a dependency on Init.Coe or Init.Meta.Defs merely by being exported.
pub(crate) fn validate_coercions(
    environment: &Environment,
    runtime_initializers: &BTreeSet<Name>,
    max_work: usize,
) -> Result<usize, EngineExecutionError> {
    validate_conversions(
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
    validate_conversions(
        environment,
        runtime_initializers,
        max_work,
        raw_coercion_inventory(),
    )
}

/// A conversion inventory includes a copy of its Prelude dependencies. For
/// native Prelude, check the *whole* selected closure in place of those rows,
/// including the source producer's extra workers. Compare all five fields
/// before replacing a shared row. The conversion-specific declarations and
/// their execution choices must still match the reference exactly.
fn validate_conversions(
    environment: &Environment,
    runtime_initializers: &BTreeSet<Name>,
    max_work: usize,
    entries: &'static [Expected],
) -> Result<usize, EngineExecutionError> {
    let Some(source) = source_inventory(environment) else {
        return validate_inventory(environment, runtime_initializers, max_work, entries);
    };
    static PRELUDE: OnceLock<BTreeSet<&Expected>> = OnceLock::new();
    let prelude = PRELUDE.get_or_init(|| inventory().iter().collect());
    let remaining = max_work
        .checked_sub(entries.len())
        .ok_or_else(|| super::limit("source macro pinned model work", max_work))?;
    let additional = entries.iter().filter(|row| !prelude.contains(*row));
    let work = validate_inventory(
        environment,
        runtime_initializers,
        remaining,
        source.iter().chain(additional),
    )?;
    Ok(entries.len() + work)
}

fn validate_inventory(
    environment: &Environment,
    runtime_initializers: &BTreeSet<Name>,
    max_work: usize,
    entries: impl IntoIterator<Item = &'static Expected>,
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
