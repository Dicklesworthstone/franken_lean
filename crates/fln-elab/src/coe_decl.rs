//! Persistent `coe_decl` tags from the pin's `Lean/Meta/Coe.lean`.
//! Tags select admitted coercion helpers for elaboration-time expansion; they
//! grant neither declaration admission nor permission to ignore transparency.
//! Source and import drivers enforce global scope and current-module ownership.
use crate::instances::{InstanceRegistryError, read_name, write_name};
use fln_core::name::Name;
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use std::collections::BTreeSet;

const MAGIC: &[u8] = b"FLNCOEDECL\x01";
pub const MAX_ROWS: usize = 65_536;
const MAX_ENTRY_BYTES: usize = 65_536;
const MAX_JOURNAL_BYTES: usize = 16 * 1024 * 1024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoeDeclError {
    Malformed,
    Limit,
    UnknownDeclaration(Name),
}

impl std::fmt::Display for CoeDeclError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed => f.write_str("malformed native coe_decl journal"),
            Self::Limit => f.write_str("native coe_decl journal resource limit"),
            Self::UnknownDeclaration(name) => write!(
                f,
                "a coe_decl tag names {}, which is not admitted",
                name.to_display_string()
            ),
        }
    }
}
impl std::error::Error for CoeDeclError {}

fn codec(error: InstanceRegistryError) -> CoeDeclError {
    match error {
        InstanceRegistryError::Limit => CoeDeclError::Limit,
        _ => CoeDeclError::Malformed,
    }
}

pub fn journal_name() -> Name {
    Name::from_components(["FrankenLean", "coeDecl", "v1"])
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

fn validate(env: &Environment, name: &Name) -> Result<(), CoeDeclError> {
    if name.is_anonymous() {
        return Err(CoeDeclError::Malformed);
    }
    if !env.contains(name) {
        return Err(CoeDeclError::UnknownDeclaration(name.clone()));
    }
    Ok(())
}

/// Validate all rows in their admission environments, then project visible
/// names. An invalid hidden row cannot silently turn into an absent tag.
pub fn read(env: &Environment) -> Result<BTreeSet<Name>, CoeDeclError> {
    let Some(extension) = env.extension(&journal_name()) else {
        return Ok(BTreeSet::new());
    };
    if !supports(&extension.descriptor) {
        return Err(CoeDeclError::Malformed);
    }
    if extension.len() > MAX_ROWS {
        return Err(CoeDeclError::Limit);
    }
    let mut names = BTreeSet::new();
    let mut total = 0usize;
    for (entry, validation) in env.metadata_validation_entries(&journal_name()) {
        total = total
            .checked_add(entry.payload.len())
            .ok_or(CoeDeclError::Limit)?;
        if entry.payload.len() > MAX_ENTRY_BYTES || total > MAX_JOURNAL_BYTES {
            return Err(CoeDeclError::Limit);
        }
        let mut bytes = entry
            .payload
            .strip_prefix(MAGIC)
            .ok_or(CoeDeclError::Malformed)?;
        let name = read_name(&mut bytes).map_err(codec)?;
        if !bytes.is_empty() || !names.insert(name.clone()) {
            return Err(CoeDeclError::Malformed);
        }
        validate(validation, &name)?;
    }
    names.retain(|name| env.contains(name));
    Ok(names)
}

/// Exact membership, as for the pin's plain TagAttribute. Internal helpers do
/// not inherit a parent's tag, and spelling a familiar coercion name is inert.
pub fn has_tag(env: &Environment, name: &Name) -> Result<bool, CoeDeclError> {
    Ok(read(env)?.contains(name))
}

pub fn register(env: &Environment, name: &Name) -> Result<Environment, CoeDeclError> {
    register_many(env, std::slice::from_ref(name))
}

/// Register an idempotent batch after validating the entire inherited journal
/// and every new declaration. A refused batch publishes no partial prefix.
pub fn register_many(env: &Environment, names: &[Name]) -> Result<Environment, CoeDeclError> {
    if names.len() > MAX_ROWS {
        return Err(CoeDeclError::Limit);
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
        write_name(name, &mut payload).map_err(codec)?;
        rows = rows.checked_add(1).ok_or(CoeDeclError::Limit)?;
        total = total
            .checked_add(payload.len())
            .ok_or(CoeDeclError::Limit)?;
        if rows > MAX_ROWS || payload.len() > MAX_ENTRY_BYTES || total > MAX_JOURNAL_BYTES {
            return Err(CoeDeclError::Limit);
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
            .map_err(|_| CoeDeclError::Malformed)?
    };
    for payload in additions {
        result = result
            .push_extension_entry(&journal_name(), payload)
            .map_err(|_| CoeDeclError::Malformed)?;
    }
    Ok(result)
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
                    name: n("User.convert"),
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                is_unsafe: false,
            }))
            .unwrap()
    }

    #[test]
    fn arbitrary_admitted_declarations_have_exact_idempotent_tags() {
        let env = register_many(&environment(), &[n("User.convert"), n("User.convert")]).unwrap();
        let env = register(&env, &n("User.convert")).unwrap();
        assert_eq!(env.extension(&journal_name()).unwrap().len(), 1);
        assert!(has_tag(&env, &n("User.convert")).unwrap());
        for name in [
            n("User.convert._lambda"),
            n("User.convert.child"),
            Name::num(n("User.convert"), 0),
            Name::str(Name::anonymous(), "User.convert"),
            n("Coe.coe"),
        ] {
            assert!(!has_tag(&env, &name).unwrap(), "{name:?}");
        }
    }

    #[test]
    fn invalid_batch_leaves_the_original_journal_absent() {
        let env = environment();
        assert_eq!(
            register_many(&env, &[n("User.convert"), n("missing")]),
            Err(CoeDeclError::UnknownDeclaration(n("missing")))
        );
        assert!(env.extension(&journal_name()).is_none());
        assert_eq!(
            register(&env, &Name::anonymous()),
            Err(CoeDeclError::Malformed)
        );
    }

    #[test]
    fn malformed_unknown_and_duplicate_rows_never_grant_expansion() {
        let base = environment();
        let mut good = MAGIC.to_vec();
        write_name(&n("User.convert"), &mut good).unwrap();
        let mut unknown = MAGIC.to_vec();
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
            assert!(has_tag(&env, &n("User.convert")).is_err());
            assert!(register(&env, &n("User.convert")).is_err());
        }
    }
}
