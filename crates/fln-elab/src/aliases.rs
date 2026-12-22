//! Imported `export` aliases: the pin's `aliasExtension` (vendored
//! `src/Lean/ResolveName.lean`). `export A (x)` in namespace `B` records the
//! alias `B.x ~> A.x`; global name resolution consults aliases beside real
//! declarations. They are activated from imported modules like the instance
//! journals, and grant no declaration authority: an alias names only a
//! declaration the environment already holds.
use crate::instances::{InstanceRegistryError, read_name, write_name};
use fln_core::name::Name;
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use std::collections::{BTreeMap, BTreeSet};

pub mod export;

const MAGIC: &[u8] = b"FLNALIAS\x01";
const MAX_ROWS: usize = 65_536;
const MAX_ENTRY_BYTES: usize = 65_536;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AliasError {
    Malformed,
    Limit,
    UnknownDeclaration(Name),
}

impl std::fmt::Display for AliasError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed => f.write_str("malformed native source alias journal"),
            Self::Limit => f.write_str("native source alias journal resource limit"),
            Self::UnknownDeclaration(name) => write!(
                f,
                "an alias names {}, which is not admitted",
                name.to_display_string()
            ),
        }
    }
}
impl std::error::Error for AliasError {}

fn codec(error: InstanceRegistryError) -> AliasError {
    match error {
        InstanceRegistryError::Limit => AliasError::Limit,
        _ => AliasError::Malformed,
    }
}

fn extension_name() -> Name {
    Name::from_components(["FrankenLean", "sourceAliases", "v1"])
}
fn descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: extension_name(),
        merge: MergeSemantics::AppendOrdered,
        checkpoint: CheckpointSemantics::FullJournal,
        provenance: PayloadProvenance::Understood,
    }
}

/// The alias journal's content identity, if it exists: what a reader keyed on
/// it can cache.
pub fn journal_digest(env: &Environment) -> Option<[u8; 32]> {
    env.extension(&extension_name())
        .map(|extension| extension.content_digest().0)
}

/// Record `alias ~> declaration`, as the pin's `addAlias env a e` records
/// `(a, e)`. The declaration must be admitted. A pair already recorded is not
/// recorded again (the pin's `addAliasEntry` keeps each target once).
pub fn register(
    env: &Environment,
    alias: &Name,
    declaration: &Name,
) -> Result<Environment, AliasError> {
    if !env.contains(declaration) {
        return Err(AliasError::UnknownDeclaration(declaration.clone()));
    }
    if alias.is_anonymous() {
        return Err(AliasError::Malformed);
    }
    if AliasTable::read(env)?.targets(alias).contains(declaration) {
        return Ok(env.clone());
    }
    let mut payload = MAGIC.to_vec();
    write_name(alias, &mut payload).map_err(codec)?;
    write_name(declaration, &mut payload).map_err(codec)?;
    if payload.len() > MAX_ENTRY_BYTES {
        return Err(AliasError::Limit);
    }
    let env = if env.extension(&extension_name()).is_none() {
        env.register_extension(descriptor())
            .map_err(|_| AliasError::Malformed)?
    } else {
        env.clone()
    };
    if env
        .extension(&extension_name())
        .is_some_and(|state| state.len() >= MAX_ROWS)
    {
        return Err(AliasError::Limit);
    }
    env.push_extension_entry(&extension_name(), payload)
        .map_err(|_| AliasError::Malformed)
}

/// Every alias with its targets, each target once, in journal order.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AliasTable {
    targets: BTreeMap<Name, Vec<Name>>,
}

impl AliasTable {
    /// The table the journal records. A row naming a declaration the
    /// environment does not hold is refused, never kept as a dangling alias.
    pub fn read(env: &Environment) -> Result<Self, AliasError> {
        Self::read_arc(env).map(|table| (*table).clone())
    }

    pub fn read_arc(env: &Environment) -> Result<std::sync::Arc<Self>, AliasError> {
        struct CachedAliases {
            base_env: Environment,
            last_env: Environment,
            hidden_names: BTreeSet<Name>,
            table: std::sync::Arc<AliasTable>,
        }
        thread_local! {
            static SHARED_ALIASES: std::cell::RefCell<Option<CachedAliases>> =
                const { std::cell::RefCell::new(None) };
        }
        let ext_name = extension_name();
        let exts = [&ext_name];
        if let Some(hit) = SHARED_ALIASES.with(|cell| {
            let mut borrow = cell.borrow_mut();
            let entry = borrow.as_mut()?;
            if entry.last_env.has_same_snapshot(env) {
                return Some(std::sync::Arc::clone(&entry.table));
            }
            if (env.preserves_extensions_from(&entry.last_env, &exts)
                && env.hidden_names_still_absent(&entry.last_env, &entry.hidden_names))
                || (env.preserves_extensions_from(&entry.base_env, &exts)
                    && env.hidden_names_still_absent(&entry.base_env, &entry.hidden_names))
            {
                entry.last_env = env.clone();
                return Some(std::sync::Arc::clone(&entry.table));
            }
            None
        }) {
            return Ok(hit);
        }
        let (raw, hidden_names) = Self::read_with_hidden_names(env)?;
        let table = std::sync::Arc::new(raw);
        SHARED_ALIASES.with(|cell| {
            *cell.borrow_mut() = Some(CachedAliases {
                base_env: env.clone(),
                last_env: env.clone(),
                hidden_names,
                table: std::sync::Arc::clone(&table),
            });
        });
        Ok(table)
    }

    fn read_with_hidden_names(env: &Environment) -> Result<(Self, BTreeSet<Name>), AliasError> {
        let Some(extension) = env.extension(&extension_name()) else {
            return Ok((Self::default(), BTreeSet::new()));
        };
        if extension.descriptor != descriptor() {
            return Err(AliasError::Malformed);
        }
        if extension.len() > MAX_ROWS {
            return Err(AliasError::Limit);
        }
        let mut table = Self::default();
        let mut hidden_names = BTreeSet::new();
        for (entry, validation) in env.metadata_validation_entries(&extension_name()) {
            if entry.payload.len() > MAX_ENTRY_BYTES {
                return Err(AliasError::Limit);
            }
            let mut bytes: &[u8] = &entry.payload;
            if bytes.len() < MAGIC.len() || &bytes[..MAGIC.len()] != MAGIC {
                return Err(AliasError::Malformed);
            }
            bytes = &bytes[MAGIC.len()..];
            let alias = read_name(&mut bytes).map_err(codec)?;
            let declaration = read_name(&mut bytes).map_err(codec)?;
            if !bytes.is_empty() {
                return Err(AliasError::Malformed);
            }
            if !validation.contains(&declaration) {
                return Err(AliasError::UnknownDeclaration(declaration));
            }
            if !env.contains(&declaration) {
                hidden_names.insert(declaration);
                continue;
            }
            let targets = table.targets.entry(alias).or_default();
            if !targets.contains(&declaration) {
                targets.push(declaration);
            }
        }
        Ok((table, hidden_names))
    }

    /// The declarations `alias` names, in journal order; empty if none.
    pub fn targets(&self, alias: &Name) -> &[Name] {
        self.targets.get(alias).map_or(&[], Vec::as_slice)
    }

    /// Every alias with the declarations it names, in alias order.
    pub fn entries(&self) -> impl Iterator<Item = (&Name, &[Name])> {
        self.targets
            .iter()
            .map(|(alias, targets)| (alias, targets.as_slice()))
    }

    pub fn is_empty(&self) -> bool {
        self.targets.is_empty()
    }
}

/// One elaboration's alias table, re-read only when what [`AliasTable::read`]
/// reads can have changed, including the exact imported validation context and
/// the logical declarations whose aliases it may select. A failed read is never kept.
#[derive(Clone, Default)]
pub(crate) struct AliasCache {
    last: std::cell::RefCell<Option<(Environment, std::sync::Arc<AliasTable>)>>,
}

impl AliasCache {
    pub(crate) fn read(&self, env: &Environment) -> Result<std::sync::Arc<AliasTable>, AliasError> {
        if let Some((cached, table)) = self.last.borrow().as_ref()
            && cached.has_same_snapshot(env)
        {
            return Ok(std::sync::Arc::clone(table));
        }
        let table = AliasTable::read_arc(env)?;
        *self.last.borrow_mut() = Some((env.clone(), std::sync::Arc::clone(&table)));
        Ok(table)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::expr::Expr;
    use fln_core::level::Level;
    use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal};

    fn n(text: &str) -> Name {
        Name::from_components(text.split('.'))
    }

    fn with_axiom(env: &Environment, name: &str) -> Environment {
        env.add_decl(ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: n(name),
                level_params: Vec::new(),
                type_: Expr::sort(Level::one()),
            },
            is_unsafe: false,
        }))
        .unwrap()
    }

    #[test]
    fn an_alias_names_its_declarations_once_each_in_journal_order() {
        let env = with_axiom(&with_axiom(&Environment::new(), "A.x"), "C.x");
        assert!(AliasTable::read(&env).unwrap().is_empty());
        let env = register(&env, &n("x"), &n("A.x")).unwrap();
        let env = register(&env, &n("x"), &n("C.x")).unwrap();
        let again = register(&env, &n("x"), &n("A.x")).unwrap();
        assert_eq!(again, env, "a recorded pair is not recorded twice");
        let table = AliasTable::read(&env).unwrap();
        assert_eq!(table.targets(&n("x")), [n("A.x"), n("C.x")]);
        assert!(table.targets(&n("y")).is_empty());
    }

    #[test]
    fn an_alias_cannot_name_what_the_environment_does_not_hold() {
        let env = with_axiom(&Environment::new(), "A.x");
        assert_eq!(
            register(&env, &n("x"), &n("A.missing")),
            Err(AliasError::UnknownDeclaration(n("A.missing")))
        );
        assert_eq!(
            register(&env, &Name::anonymous(), &n("A.x")),
            Err(AliasError::Malformed)
        );
    }

    #[test]
    fn checked_imported_aliases_validate_hidden_rows_without_selecting_them() {
        let complete = with_axiom(&with_axiom(&Environment::new(), "Public"), "Private");
        let complete = register(&complete, &n("choice"), &n("Private")).unwrap();
        let complete = register(&complete, &n("choice"), &n("Public")).unwrap();
        let mut projected = Environment::new()
            .with_entry(complete.entry(&n("Public")).unwrap())
            .unwrap();
        let state = complete.extension(&extension_name()).unwrap();
        projected = projected
            .register_extension(state.descriptor.clone())
            .unwrap();
        for entry in state.entries() {
            projected = projected
                .push_extension_entry(&extension_name(), std::sync::Arc::clone(&entry.payload))
                .unwrap();
        }
        let cache = AliasCache::default();
        assert!(cache.read(&projected).is_err());
        let bound = projected.with_imported_metadata_validation(&complete);
        assert_eq!(
            cache.read(&bound).unwrap().targets(&n("choice")),
            [n("Public")]
        );
        assert!(!bound.contains(&n("Private")));
        assert!(
            cache.read(&projected).is_err(),
            "the validation context is part of the cache key"
        );
        assert_eq!(
            AliasTable::read(&complete).unwrap().targets(&n("choice")),
            [n("Private"), n("Public")]
        );
        let copied_private_row = state.entries().next().unwrap().payload.clone();
        let forged_suffix = bound
            .push_extension_entry(&extension_name(), copied_private_row)
            .unwrap();
        assert!(matches!(
            AliasTable::read(&forged_suffix),
            Err(AliasError::UnknownDeclaration(name)) if name == n("Private")
        ));
    }

    #[test]
    fn a_malformed_or_foreign_journal_is_refused_not_read_as_empty() {
        let env = with_axiom(&Environment::new(), "A.x");
        for payload in [Vec::new(), MAGIC.to_vec(), [MAGIC, &[9]].concat()] {
            let broken = env
                .register_extension(descriptor())
                .unwrap()
                .push_extension_entry(&extension_name(), payload)
                .unwrap();
            assert!(AliasTable::read(&broken).is_err());
        }
        let mut foreign = descriptor();
        foreign.provenance = PayloadProvenance::Opaque;
        let env = env.register_extension(foreign).unwrap();
        assert_eq!(AliasTable::read(&env), Err(AliasError::Malformed));
    }
}
