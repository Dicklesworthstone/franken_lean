//! Imported executable replacements from `Lean.Compiler.implementedByAttr`.
//!
//! The logical declarations remain unchanged. This journal records the pin's
//! compiler-only choice between already admitted constants; it grants neither
//! declaration authority nor an implementation for an unsupported runtime ABI.
//! Readers validate the whole journal, including overwritten rows, and resolve
//! replacement chains before any executable body is selected.
pub mod export;

use crate::instances::{InstanceRegistryError, read_name, write_name};
use crate::journal_memo::{self, JournalMemo, Memos};
use fln_core::name::Name;
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::convert::Infallible;

mod signature;

const MAGIC: &[u8] = b"FLNIMPLBY\x01";
const MAX_ROWS: usize = 65_536;
const MAX_ENTRY_BYTES: usize = 65_536;
const MAX_WORK: usize = 4_000_000;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ImplementedByError {
    Malformed,
    Limit,
    UnknownDeclaration(Name),
    InvalidSignature {
        declaration: Name,
        implementation: Name,
    },
    SelfImplementation(Name),
    Cycle(Name),
}

impl std::fmt::Display for ImplementedByError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed => f.write_str("malformed native implemented_by journal"),
            Self::Limit => f.write_str("native implemented_by journal resource limit"),
            Self::UnknownDeclaration(name) => write!(
                f,
                "implemented_by names {}, which is not admitted",
                name.to_display_string()
            ),
            Self::InvalidSignature {
                declaration,
                implementation,
            } => write!(
                f,
                "implemented_by target {} has a different type or universe arity from {}",
                implementation.to_display_string(),
                declaration.to_display_string()
            ),
            Self::SelfImplementation(name) => write!(
                f,
                "implemented_by declaration {} implements itself",
                name.to_display_string()
            ),
            Self::Cycle(name) => write!(
                f,
                "implemented_by replacement cycle at {}",
                name.to_display_string()
            ),
        }
    }
}
impl std::error::Error for ImplementedByError {}

/// Resource refusal from a compiler remains distinct from malformed metadata.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ImplementedByReadError<E> {
    Registry(ImplementedByError),
    Budget(E),
}

impl<E> From<ImplementedByError> for ImplementedByReadError<E> {
    fn from(error: ImplementedByError) -> Self {
        Self::Registry(error)
    }
}

fn codec(error: InstanceRegistryError) -> ImplementedByError {
    match error {
        InstanceRegistryError::Limit => ImplementedByError::Limit,
        _ => ImplementedByError::Malformed,
    }
}

pub fn journal_name() -> Name {
    Name::from_components(["FrankenLean", "sourceImplementedBy", "v1"])
}

fn descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: journal_name(),
        merge: MergeSemantics::AppendOrdered,
        checkpoint: CheckpointSemantics::FullJournal,
        provenance: PayloadProvenance::Understood,
    }
}

pub fn supports(descriptor_: &ExtensionDescriptor) -> bool {
    *descriptor_ == descriptor()
}

fn encode_entry(declaration: &Name, implementation: &Name) -> Result<Vec<u8>, ImplementedByError> {
    let mut bytes = MAGIC.to_vec();
    write_name(declaration, &mut bytes).map_err(codec)?;
    write_name(implementation, &mut bytes).map_err(codec)?;
    Ok(bytes)
}

/// Exact native row syntax. This function alone says nothing about either
/// declaration's admission, type compatibility or executability.
pub fn decode_entry(payload: &[u8]) -> Result<(Name, Name), ImplementedByError> {
    if payload.len() > MAX_ENTRY_BYTES {
        return Err(ImplementedByError::Limit);
    }
    let mut bytes = payload
        .strip_prefix(MAGIC)
        .ok_or(ImplementedByError::Malformed)?;
    let declaration = read_name(&mut bytes).map_err(codec)?;
    let implementation = read_name(&mut bytes).map_err(codec)?;
    if !bytes.is_empty() {
        return Err(ImplementedByError::Malformed);
    }
    Ok((declaration, implementation))
}

/// Append a compatible replacement without changing either logical constant.
/// As in the pin's parametric-attribute NameMap, a later row replaces an earlier
/// choice. Whole-journal readers additionally reject replacement cycles.
pub fn register(
    env: &Environment,
    declaration: &Name,
    implementation: &Name,
) -> Result<Environment, ImplementedByError> {
    let mut remaining = MAX_WORK;
    signature::validate(env, declaration, implementation, &mut |amount| {
        remaining = remaining
            .checked_sub(amount)
            .ok_or(ImplementedByError::Limit)?;
        Ok::<_, ImplementedByError>(())
    })?;
    append(env, declaration, implementation)
}

/// Retain a compiler replacement on an already checked public interface whose
/// target is available only in its checked complete implementation world.
///
/// The caller supplies the complete transitive implementation closure, including
/// hidden targets of inherited metadata. Both worlds must have passed ordinary
/// admission. Only the journal changes here: the implementation declarations
/// remain unavailable to logical lookup, reduction, and source name resolution.
pub fn register_projected(
    public: &Environment,
    checked_complete: &Environment,
    declaration: &Name,
    implementation: &Name,
) -> Result<Environment, ImplementedByError> {
    let mut remaining = MAX_WORK;
    let mut spend = |amount| {
        remaining = remaining
            .checked_sub(amount)
            .ok_or(ImplementedByError::Limit)?;
        Ok::<_, ImplementedByError>(())
    };
    signature::validate_projection(public, checked_complete, declaration, &mut spend)?;
    signature::validate(checked_complete, declaration, implementation, &mut spend)?;
    let registered = append(public, declaration, implementation)?;
    Ok(registered.with_journal_validated_in(&journal_name(), checked_complete))
}

fn append(
    env: &Environment,
    declaration: &Name,
    implementation: &Name,
) -> Result<Environment, ImplementedByError> {
    let payload = encode_entry(declaration, implementation)?;
    let env = match env.extension(&journal_name()) {
        Some(state) if !supports(&state.descriptor) => return Err(ImplementedByError::Malformed),
        Some(state) if state.len() >= MAX_ROWS => return Err(ImplementedByError::Limit),
        Some(_) => env.clone(),
        None => env
            .register_extension(descriptor())
            .map_err(|_| ImplementedByError::Malformed)?,
    };
    env.push_extension_entry(&journal_name(), payload)
        .map_err(|_| ImplementedByError::Malformed)
}

/// A copy shares the rows.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ImplementedByTable {
    entries: std::sync::Arc<HashMap<Name, Name>>,
    resolved: std::sync::Arc<HashMap<Name, Name>>,
}

/// A table and what reading it is charged.
type Charged = (std::sync::Arc<[usize]>, std::sync::Arc<ImplementedByTable>);

thread_local! {
    static IMPLEMENTED_BY: Memos<Charged, 1> =
        const { [std::cell::RefCell::new(JournalMemo::new())] };
}

/// What this thread has kept, for the threads that call the result ([`crate::warm`]).
pub(crate) fn hand_over() -> crate::warm::Installer {
    journal_memo::hand_over(&IMPLEMENTED_BY)
}

/// The last replacement of each declaration's chain of them.
fn resolve_chains<E: From<ImplementedByError>>(
    entries: &HashMap<Name, Name>,
    spend: &mut impl FnMut(usize) -> Result<(), E>,
) -> Result<HashMap<Name, Name>, E> {
    spend(entries.len())?;
    let mut roots = Vec::new();
    roots
        .try_reserve_exact(entries.len())
        .map_err(|_| ImplementedByError::Limit)?;
    roots.extend(entries.keys().cloned());
    roots.sort_unstable();
    let mut resolved = HashMap::new();
    resolved
        .try_reserve(roots.len())
        .map_err(|_| ImplementedByError::Limit)?;
    for root in roots {
        let mut current = root;
        let mut path = Vec::new();
        let mut seen = HashSet::new();
        while let Some(next) = entries.get(&current) {
            spend(1)?;
            if let Some(terminal) = resolved.get(&current) {
                current = Name::clone(terminal);
                break;
            }
            seen.try_reserve(1).map_err(|_| ImplementedByError::Limit)?;
            if !seen.insert(current.clone()) {
                return Err(ImplementedByError::Cycle(current).into());
            }
            path.try_reserve(1).map_err(|_| ImplementedByError::Limit)?;
            path.push(current);
            current = next.clone();
        }
        for declaration in path {
            spend(1)?;
            resolved.insert(declaration, current.clone());
        }
    }
    Ok(resolved)
}

impl ImplementedByTable {
    pub fn read(env: &Environment) -> Result<Self, ImplementedByError> {
        match Self::read_metered(env, |_| Ok::<_, Infallible>(())) {
            Ok(table) => Ok(table),
            Err(ImplementedByReadError::Registry(error)) => Err(error),
            Err(ImplementedByReadError::Budget(error)) => match error {},
        }
    }

    /// Charge payloads before decoding, and signature/chain visits before work.
    /// Failure returns no table, so it cannot silently mean "use logical code".
    pub fn read_metered<E>(
        env: &Environment,
        charge: impl FnMut(usize) -> Result<(), E>,
    ) -> Result<Self, ImplementedByReadError<E>> {
        Self::read_metered_arc(env, charge).map(|arc| (*arc).clone())
    }

    pub fn read_metered_arc<E>(
        env: &Environment,
        mut charge: impl FnMut(usize) -> Result<(), E>,
    ) -> Result<std::sync::Arc<Self>, ImplementedByReadError<E>> {
        let ext_name = journal_name();
        let kept = IMPLEMENTED_BY.with(|[memo]| memo.borrow_mut().get(env, &[&ext_name]));
        if let Some((charges, table)) = kept {
            for amount in charges.iter() {
                charge(*amount).map_err(ImplementedByReadError::Budget)?;
            }
            return Ok(table);
        }
        let keep = |charges: Vec<usize>, table: Self, hidden: BTreeSet<Name>| {
            let table = std::sync::Arc::new(table);
            let charged = (charges.into(), std::sync::Arc::clone(&table));
            let hidden = std::sync::Arc::new(hidden);
            IMPLEMENTED_BY.with(|[memo]| memo.borrow_mut().set(env, hidden, charged));
            table
        };
        let mut remaining = MAX_WORK;
        let mut recorded_charges = Vec::new();
        let mut spend = |amount| {
            remaining = remaining
                .checked_sub(amount)
                .ok_or(ImplementedByError::Limit)?;
            recorded_charges.push(amount);
            charge(amount).map_err(ImplementedByReadError::Budget)
        };
        spend(1)?;
        let Some(extension) = env.extension(&ext_name) else {
            return Ok(keep(recorded_charges, Self::default(), BTreeSet::new()));
        };
        if !supports(&extension.descriptor) {
            return Err(ImplementedByError::Malformed.into());
        }
        if extension.len() > MAX_ROWS {
            return Err(ImplementedByError::Limit.into());
        }
        spend(extension.len())?;
        let mut entries = HashMap::new();
        for (entry, validation) in env.metadata_validation_entries(&ext_name) {
            if entry.payload.len() > MAX_ENTRY_BYTES {
                return Err(ImplementedByError::Limit.into());
            }
            spend(entry.payload.len())?;
            let (declaration, implementation) = decode_entry(&entry.payload)?;
            signature::validate(validation, &declaration, &implementation, &mut spend)?;
            entries
                .try_reserve(1)
                .map_err(|_| ImplementedByError::Limit)?;
            entries.insert(declaration, implementation);
        }
        let mut resolved = resolve_chains(&entries, &mut spend)?;
        let mut hidden_names = BTreeSet::new();
        entries.retain(|name, _| {
            let visible = env.contains(name);
            if !visible {
                hidden_names.insert(name.clone());
            }
            visible
        });
        resolved.retain(|name, _| {
            let visible = env.contains(name);
            if !visible {
                hidden_names.insert(name.clone());
            }
            visible
        });
        let table = Self {
            entries: std::sync::Arc::new(entries),
            resolved: std::sync::Arc::new(resolved),
        };
        Ok(keep(recorded_charges, table, hidden_names))
    }

    /// The explicit one-step attribute parameter.
    pub fn get(&self, declaration: &Name) -> Option<&Name> {
        self.entries.get(declaration)
    }

    /// The final replacement, after validating every intermediate signature.
    pub fn implementation(&self, declaration: &Name) -> Option<&Name> {
        self.resolved.get(declaration)
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

#[cfg(test)]
mod tests;
