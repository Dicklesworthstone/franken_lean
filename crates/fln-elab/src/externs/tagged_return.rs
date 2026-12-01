//! Persistent `tagged_return` tags from `Lean/Compiler/LCNF/ToImpure.lean`.
//! Registration retains exact admitted names; the compiler separately checks
//! that each compiled declaration is extern and its result is not scalar.
use crate::instances::{InstanceRegistryError, read_name, write_name};
use fln_core::name::Name;
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use std::collections::{BTreeMap, BTreeSet};

const MAGIC: &[u8] = b"FLNTAGGEDRETURN\x01";
pub const MAX_ROWS: usize = 65_536;
const MAX_ENTRY_BYTES: usize = 65_536;
const MAX_JOURNAL_BYTES: usize = 16 * 1024 * 1024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    Malformed,
    Limit,
    UnknownDeclaration(Name),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed => f.write_str("malformed native tagged_return journal"),
            Self::Limit => f.write_str("native tagged_return journal resource limit"),
            Self::UnknownDeclaration(name) => write!(
                f,
                "a tagged_return tag names {}, which is not admitted",
                name.to_display_string()
            ),
        }
    }
}
impl std::error::Error for Error {}

fn codec(error: InstanceRegistryError) -> Error {
    match error {
        InstanceRegistryError::Limit => Error::Limit,
        _ => Error::Malformed,
    }
}

pub fn journal_name() -> Name {
    Name::from_components(["FrankenLean", "taggedReturn", "v1"])
}

fn descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: journal_name(),
        merge: MergeSemantics::AppendOrdered,
        checkpoint: CheckpointSemantics::FullJournal,
        provenance: PayloadProvenance::Understood,
    }
}

pub fn supports(candidate: &ExtensionDescriptor) -> bool {
    *candidate == descriptor()
}

fn validate(env: &Environment, name: &Name) -> Result<(), Error> {
    if name.is_anonymous() {
        return Err(Error::Malformed);
    }
    if !env.contains(name) {
        return Err(Error::UnknownDeclaration(name.clone()));
    }
    Ok(())
}

#[derive(Default)]
struct State {
    tags: BTreeSet<Name>,
    compilations: BTreeMap<Name, bool>,
}

/// Validate chronological rows against their admission environments. A tag
/// applied after compilation does not retroactively alter its frozen result ABI.
fn read_state(env: &Environment) -> Result<State, Error> {
    let Some(extension) = env.extension(&journal_name()) else {
        return Ok(State::default());
    };
    if !supports(&extension.descriptor) {
        return Err(Error::Malformed);
    }
    if extension.len() > MAX_ROWS {
        return Err(Error::Limit);
    }
    let mut state = State::default();
    let mut total = 0usize;
    for (entry, validation) in env.metadata_validation_entries(&journal_name()) {
        total = total.checked_add(entry.payload.len()).ok_or(Error::Limit)?;
        if entry.payload.len() > MAX_ENTRY_BYTES || total > MAX_JOURNAL_BYTES {
            return Err(Error::Limit);
        }
        let mut bytes = entry.payload.strip_prefix(MAGIC).ok_or(Error::Malformed)?;
        let (&kind, rest) = bytes.split_first().ok_or(Error::Malformed)?;
        bytes = rest;
        let compiled_tag = match kind {
            0 => None,
            1 => {
                let (&value, rest) = bytes.split_first().ok_or(Error::Malformed)?;
                bytes = rest;
                match value {
                    0 => Some(false),
                    1 => Some(true),
                    _ => return Err(Error::Malformed),
                }
            }
            _ => return Err(Error::Malformed),
        };
        let name = read_name(&mut bytes).map_err(codec)?;
        if !bytes.is_empty() {
            return Err(Error::Malformed);
        }
        validate(validation, &name)?;
        if let Some(tagged) = compiled_tag {
            if tagged != state.tags.contains(&name)
                || state.compilations.insert(name, tagged).is_some()
            {
                return Err(Error::Malformed);
            }
        } else if !state.tags.insert(name) {
            return Err(Error::Malformed);
        }
    }
    state.tags.retain(|name| env.contains(name));
    state.compilations.retain(|name, _| env.contains(name));
    Ok(state)
}

/// Persistent exact tag membership, including tags added after compilation.
pub fn read(env: &Environment) -> Result<BTreeSet<Name>, Error> {
    Ok(read_state(env)?.tags)
}

/// Source compilation snapshots. An absent name has no recorded compilation;
/// importing persistent tag metadata alone does not supply this provenance.
pub fn read_compilations(env: &Environment) -> Result<BTreeMap<Name, bool>, Error> {
    Ok(read_state(env)?.compilations)
}

pub fn register(env: &Environment, name: &Name) -> Result<Environment, Error> {
    register_many(env, std::slice::from_ref(name))
}

/// Validate an entire batch and its inherited journal before publishing an
/// idempotent update. A refused batch leaves the original environment intact.
pub fn register_many(env: &Environment, names: &[Name]) -> Result<Environment, Error> {
    if names.len() > MAX_ROWS {
        return Err(Error::Limit);
    }
    let mut known = read(env)?;
    let extension = env.extension(&journal_name());
    let mut rows = extension.map_or(0, |state| state.len());
    let mut total: usize = extension
        .into_iter()
        .flat_map(|state| state.entries())
        .map(|entry| entry.payload.len())
        .sum();
    let mut additions = Vec::new();
    for name in names {
        validate(env, name)?;
        if !known.insert(name.clone()) {
            continue;
        }
        let mut payload = MAGIC.to_vec();
        payload.push(0);
        write_name(name, &mut payload).map_err(codec)?;
        rows = rows.checked_add(1).ok_or(Error::Limit)?;
        total = total.checked_add(payload.len()).ok_or(Error::Limit)?;
        if rows > MAX_ROWS || payload.len() > MAX_ENTRY_BYTES || total > MAX_JOURNAL_BYTES {
            return Err(Error::Limit);
        }
        additions.push(payload);
    }
    if additions.is_empty() {
        return Ok(env.clone());
    }
    let mut result = if extension.is_some() {
        env.clone()
    } else {
        env.register_extension(descriptor())
            .map_err(|_| Error::Malformed)?
    };
    for payload in additions {
        result = result
            .push_extension_entry(&journal_name(), payload)
            .map_err(|_| Error::Malformed)?;
    }
    Ok(result)
}

/// Freeze the tag visible at an actual source compilation event, including
/// absence. Repeating the same event is idempotent; recompiling after a changed
/// ABI tag is refused rather than overwriting the original compiled contract.
pub fn record_compilation(env: &Environment, name: &Name) -> Result<Environment, Error> {
    let state = read_state(env)?;
    validate(env, name)?;
    let tagged = state.tags.contains(name);
    if let Some(previous) = state.compilations.get(name) {
        return if *previous == tagged {
            Ok(env.clone())
        } else {
            Err(Error::Malformed)
        };
    }
    let mut payload = MAGIC.to_vec();
    payload.extend([1, u8::from(tagged)]);
    write_name(name, &mut payload).map_err(codec)?;
    let extension = env.extension(&journal_name());
    let rows = extension.map_or(0, |state| state.len());
    let total: usize = extension
        .into_iter()
        .flat_map(|state| state.entries())
        .map(|entry| entry.payload.len())
        .sum();
    if rows >= MAX_ROWS
        || payload.len() > MAX_ENTRY_BYTES
        || total.checked_add(payload.len()).ok_or(Error::Limit)? > MAX_JOURNAL_BYTES
    {
        return Err(Error::Limit);
    }
    let result = if extension.is_some() {
        env.clone()
    } else {
        env.register_extension(descriptor())
            .map_err(|_| Error::Malformed)?
    };
    result
        .push_extension_entry(&journal_name(), payload)
        .map_err(|_| Error::Malformed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::{expr::Expr, level::Level};
    use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal};

    fn n(value: &str) -> Name {
        Name::from_components(value.split('.'))
    }

    fn environment() -> Environment {
        Environment::new()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("User.foreign"),
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                is_unsafe: false,
            }))
            .unwrap()
    }

    #[test]
    fn tags_are_exact_idempotent_and_do_not_authorize_unknown_names() {
        let base = environment();
        let env = register_many(&base, &[n("User.foreign"), n("User.foreign")]).unwrap();
        let env = register(&env, &n("User.foreign")).unwrap();
        assert_eq!(env.extension(&journal_name()).unwrap().len(), 1);
        assert_eq!(read(&env).unwrap(), BTreeSet::from([n("User.foreign")]));
        assert_eq!(
            register_many(&base, &[n("User.foreign"), n("missing")]),
            Err(Error::UnknownDeclaration(n("missing")))
        );
        assert!(base.extension(&journal_name()).is_none());
        assert_eq!(register(&base, &Name::anonymous()), Err(Error::Malformed));
    }

    #[test]
    fn malformed_unknown_and_duplicate_rows_never_change_the_result_abi() {
        let base = environment();
        let mut good = MAGIC.to_vec();
        good.push(0);
        write_name(&n("User.foreign"), &mut good).unwrap();
        let mut unknown = MAGIC.to_vec();
        unknown.push(0);
        write_name(&n("missing"), &mut unknown).unwrap();
        let mut trailing = good.clone();
        trailing.push(0);
        for rows in [
            vec![b"broken".to_vec()],
            vec![unknown],
            vec![trailing],
            vec![good.clone(), good],
            vec![vec![0; MAX_ENTRY_BYTES + 1]],
        ] {
            let mut env = base.register_extension(descriptor()).unwrap();
            for row in rows {
                env = env.push_extension_entry(&journal_name(), row).unwrap();
            }
            assert!(read(&env).is_err());
            assert!(register(&env, &n("User.foreign")).is_err());
        }
    }

    #[test]
    fn late_tags_do_not_rewrite_compilation_snapshots_or_grant_imported_provenance() {
        let base = environment();
        let compiled = record_compilation(&base, &n("User.foreign")).unwrap();
        let late = register(&compiled, &n("User.foreign")).unwrap();
        assert_eq!(read(&late).unwrap(), BTreeSet::from([n("User.foreign")]));
        assert_eq!(
            read_compilations(&late).unwrap(),
            BTreeMap::from([(n("User.foreign"), false)])
        );
        assert_eq!(
            record_compilation(&late, &n("User.foreign")),
            Err(Error::Malformed)
        );

        let imported = register(&base, &n("User.foreign")).unwrap();
        assert!(read_compilations(&imported).unwrap().is_empty());
        let early = record_compilation(&imported, &n("User.foreign")).unwrap();
        assert_eq!(
            read_compilations(&early).unwrap(),
            BTreeMap::from([(n("User.foreign"), true)])
        );
        assert_eq!(
            record_compilation(&early, &n("User.foreign")).unwrap(),
            early
        );
    }
}
