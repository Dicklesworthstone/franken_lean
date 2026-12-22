//! Authorize the pin's Array traversal replacements. The five-column
//! executable dependency check is also used by decision adapters.
//!
//! Constant digests bind the complete safe/unsafe traversal models, data
//! families and computational dependencies. Extension journals are checked
//! separately: a new extern, replacement or initializer can change execution
//! without changing any ConstantInfo digest.
use super::*;

const DEPENDENCIES: &str = include_str!("array_iteration/dependencies.txt");
const SIZE_DEPENDENCIES: &str = include_str!("array_iteration/size_dependencies.txt");
const GET_DEPENDENCIES: &str = include_str!("array_iteration/get_dependencies.txt");

fn malformed_inventory() -> IngressError {
    IngressError::UnsupportedNode {
        kind: "malformed executable dependency inventory",
    }
}

fn dependency_name(
    encoded: &str,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<Name, IngressError> {
    let mut result = Name::anonymous();
    for component in encoded.split('/') {
        charge_catalog_node(visited, limits)?;
        result = if let Some(text) = component.strip_prefix("s:") {
            Name::str(result, text)
        } else if let Some(number) = component.strip_prefix("n:") {
            Name::num(result, number.parse().map_err(|_| malformed_inventory())?)
        } else {
            return Err(malformed_inventory());
        };
    }
    Ok(result)
}

pub(crate) fn matches(
    environment: &Environment,
    implementations: &fln_elab::implemented_by::ImplementedByTable,
    initializers: Option<&BTreeSet<Name>>,
    externs: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<(), IngressError> {
    matches_inventory(
        DEPENDENCIES,
        environment,
        implementations,
        initializers,
        externs,
        visited,
        limits,
    )
}

pub(crate) fn size_matches(
    environment: &Environment,
    implementations: &fln_elab::implemented_by::ImplementedByTable,
    initializers: Option<&BTreeSet<Name>>,
    externs: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<(), IngressError> {
    matches_inventory(
        SIZE_DEPENDENCIES,
        environment,
        implementations,
        initializers,
        externs,
        visited,
        limits,
    )
}

pub(crate) fn get_matches(
    environment: &Environment,
    implementations: &fln_elab::implemented_by::ImplementedByTable,
    initializers: Option<&BTreeSet<Name>>,
    externs: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<(), IngressError> {
    matches_inventory(
        GET_DEPENDENCIES,
        environment,
        implementations,
        initializers,
        externs,
        visited,
        limits,
    )
}

pub(crate) fn matches_inventory(
    inventory: &str,
    environment: &Environment,
    implementations: &fln_elab::implemented_by::ImplementedByTable,
    initializers: Option<&BTreeSet<Name>>,
    externs: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<(), IngressError> {
    match execution_inventory(
        Inventory::Exact(inventory),
        environment,
        implementations,
        initializers,
        externs,
        visited,
        limits,
    )? {
        Selection::Pinned => Ok(()),
        Selection::Initializer => Err(IngressError::UnsupportedNode {
            kind: "Array iteration dependency requires runtime initialization",
        }),
        Selection::Replacement => Err(IngressError::UnsupportedNode {
            kind: "Array iteration dependency has a different selected implementation",
        }),
        Selection::DifferentModel => Err(IngressError::UnsupportedNode {
            kind: "Array iteration dependency differs from the exact pinned model",
        }),
        Selection::DifferentCompanion => Err(IngressError::UnsupportedNode {
            kind: "Array iteration dependency has a different recursive companion",
        }),
        Selection::DifferentExtern => Err(IngressError::UnsupportedNode {
            kind: "Array iteration dependency has a different selected extern",
        }),
    }
}

/// An optional adapter can decline a different model. Invalid journals,
/// conflicting ABI symbols and exhausted budgets always propagate as errors.
pub(crate) enum Selection {
    Pinned,
    Initializer,
    Replacement,
    DifferentModel,
    DifferentCompanion,
    DifferentExtern,
}

pub(crate) enum Inventory<'a> {
    Exact(&'a str),
    /// The native elaborators share all names, ordering and dispatch columns.
    /// The producer retaining borrowed annotations has a distinct fingerprint
    /// over the entire ordered sequence of fixed-width declaration digests.
    Source {
        rows: &'a str,
        borrowed: &'a str,
    },
}

/// Compare journal entries without resolving them through another adapter.
/// The extracted rows also cover the implementation bodies and companions.
pub(crate) fn execution_inventory(
    inventory: Inventory<'_>,
    environment: &Environment,
    implementations: &fln_elab::implemented_by::ImplementedByTable,
    initializers: Option<&BTreeSet<Name>>,
    externs: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<Selection, IngressError> {
    use fln_hash::domain::{Domain, DomainHasher};
    let (inventory, mut alternate) = match inventory {
        Inventory::Exact(rows) => (rows, None),
        Inventory::Source { rows, borrowed } => {
            let mut hasher = DomainHasher::new(Domain::ArtifactClosureComponent);
            hasher.update(b"fln.native-prelude-execution/1\0");
            (rows, Some((hasher, borrowed)))
        }
    };
    let mut exact = true;
    if inventory.trim().is_empty() {
        return Err(IngressError::UnsupportedNode {
            kind: "empty executable dependency inventory",
        });
    }
    for line in inventory.lines() {
        charge_catalog_node(visited, limits)?;
        // name, ConstantInfo digest, selected implemented_by target (or -),
        // whether a native extern is present, and the selected recursive
        // companion (or -). Presence is authority even when a name was absent.
        let mut columns = line.split('\t');
        let encoded = columns.next().ok_or_else(malformed_inventory)?;
        let digest = columns.next().ok_or_else(malformed_inventory)?;
        let implementation = columns.next().ok_or_else(malformed_inventory)?;
        let native = columns.next().ok_or_else(malformed_inventory)?;
        let companion = columns.next().ok_or_else(malformed_inventory)?;
        if columns.next().is_some()
            || !matches!(native, "-" | "extern")
            || digest.len() != 64
            || !digest.bytes().all(|byte| byte.is_ascii_hexdigit())
        {
            return Err(malformed_inventory());
        }
        let dependency = dependency_name(encoded, visited, limits)?;
        let Some(actual_digest) = environment.decl_digest(&dependency) else {
            return Ok(Selection::DifferentModel);
        };
        let actual = actual_digest.to_hex();
        exact &= actual == digest;
        if let Some((hasher, _)) = &mut alternate {
            charge_catalog_node(visited, limits)?;
            hasher.update(actual.as_bytes());
        } else if !exact {
            return Ok(Selection::DifferentModel);
        }
        if initializers.is_some_and(|names| names.contains(&dependency)) {
            return Ok(Selection::Initializer);
        }
        let selected = if implementation == "-" {
            None
        } else {
            Some(dependency_name(implementation, visited, limits)?)
        };
        if implementations.get(&dependency) != selected.as_ref() {
            return Ok(Selection::Replacement);
        }
        let candidate = Name::str(dependency.clone(), "_unsafe_rec");
        let actual_companion = if environment.contains(&candidate) {
            let has_logical_body = match environment.find(&dependency) {
                Some(ConstantInfo::Defn(value)) => value.safety == DefinitionSafety::Safe,
                Some(ConstantInfo::Opaque(value)) => !value.is_unsafe,
                _ => false,
            };
            has_logical_body.then_some(candidate)
        } else {
            None
        };
        let expected_companion = if companion == "-" {
            None
        } else {
            Some(dependency_name(companion, visited, limits)?)
        };
        if actual_companion != expected_companion {
            return Ok(Selection::DifferentCompanion);
        }
        check_selected_extern_attribute(environment, &dependency, externs, visited, limits)?;
        let has_extern = externs
            .as_ref()
            .is_some_and(|table| table.get(&dependency).is_some());
        if has_extern != (native == "extern") {
            return Ok(Selection::DifferentExtern);
        }
    }
    if exact || alternate.is_some_and(|(hasher, expected)| hasher.finalize().to_hex() == expected) {
        Ok(Selection::Pinned)
    } else {
        Ok(Selection::DifferentModel)
    }
}
