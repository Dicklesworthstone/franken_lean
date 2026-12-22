//! Auxiliary-recursion metadata from admitted native generators and the pin's
//! `Lean.auxRecExt` (`src/Lean/AuxRecursor.lean`). The tag authorizes the
//! elaborator's dependent-eliminator treatment, never declaration admission.
//!
//! There is no source attribute for these tags and no suffix-based inference:
//! an ordinary user definition called `casesOn` is still an ordinary function.
//! Each imported module contributes only its own tags after both checking seats
//! admitted its declarations. A malformed journal is refused, not read as empty.
//! Generated no-confusion helpers use the same bounded name codec in a
//! separate journal. They are compiler annotations, never eliminator tags.
use crate::instances::{InstanceRegistryError, read_name, write_name};
use fln_core::name::Name;
#[cfg(test)]
use fln_env::constants::ConstantInfo;
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use std::collections::BTreeSet;

const MAGIC: &[u8] = b"FLNAUXR\x01";
const NO_CONFUSION_MAGIC: &[u8] = b"FLNNOCF\x01";
const MAX_ROWS: usize = 65_536;
const MAX_NAMES: usize = 1 << 20;
const MAX_ENTRY_BYTES: usize = 16 << 20;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AuxRecursorError {
    Malformed,
    Limit,
    UnknownDeclaration(Name),
    NotDefinition(Name),
    Duplicate(Name),
}

impl std::fmt::Display for AuxRecursorError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed => f.write_str("malformed native auxiliary-recursor journal"),
            Self::Limit => f.write_str("native auxiliary-recursor journal resource limit"),
            Self::UnknownDeclaration(name) => write!(
                f,
                "auxiliary recursor {} is not admitted",
                name.to_display_string()
            ),
            Self::NotDefinition(name) => write!(
                f,
                "auxiliary recursor {} is not a definition",
                name.to_display_string()
            ),
            Self::Duplicate(name) => write!(
                f,
                "{} is tagged as an auxiliary recursor twice",
                name.to_display_string()
            ),
        }
    }
}
impl std::error::Error for AuxRecursorError {}

fn codec(error: InstanceRegistryError) -> AuxRecursorError {
    match error {
        InstanceRegistryError::Limit => AuxRecursorError::Limit,
        _ => AuxRecursorError::Malformed,
    }
}

/// Native append-only identity, distinct from the pin's serialized extension.
pub fn journal_name() -> Name {
    Name::from_components(["FrankenLean", "sourceAuxRecursors", "v1"])
}

fn descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: journal_name(),
        merge: MergeSemantics::AppendOrdered,
        checkpoint: CheckpointSemantics::FullJournal,
        provenance: PayloadProvenance::Understood,
    }
}

/// Whether a journal can be exported as the pin's `Lean.auxRecExt` tag array.
pub fn supports(candidate: &ExtensionDescriptor) -> bool {
    *candidate == descriptor()
}

pub fn no_confusion_journal_name() -> Name {
    Name::from_components(["FrankenLean", "sourceNoConfusion", "v1"])
}

fn no_confusion_descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: no_confusion_journal_name(),
        ..descriptor()
    }
}

pub fn supports_no_confusion(candidate: &ExtensionDescriptor) -> bool {
    *candidate == no_confusion_descriptor()
}

pub fn journal_digest(env: &Environment) -> Option<[u8; 32]> {
    env.extension(&journal_name())
        .map(|extension| extension.content_digest().0)
}

fn validate(env: &Environment, name: &Name) -> Result<(), AuxRecursorError> {
    if name.is_anonymous() {
        return Err(AuxRecursorError::Malformed);
    }
    match env.is_defn(name) {
        Some(true) => Ok(()),
        Some(false) => Err(AuxRecursorError::NotDefinition(name.clone())),
        None => Err(AuxRecursorError::UnknownDeclaration(name.clone())),
    }
}

/// Append the tags of one checked module or one admitted native generation
/// batch. The source importer separately checks module ownership. Repeated names
/// within this batch fail immediately; repeats across batches are refused by
/// [`AuxRecursors::read`] without rereading the whole journal for every module.
pub fn register_module(env: &Environment, names: &[Name]) -> Result<Environment, AuxRecursorError> {
    register_names(env, names, descriptor(), MAGIC)
}

/// Called after admission of the generator's batch, never from an untrusted
/// object-file descriptor. The writer derives the layout from the checked type.
pub fn register_no_confusion(
    env: &Environment,
    names: &[Name],
) -> Result<Environment, AuxRecursorError> {
    register_names(env, names, no_confusion_descriptor(), NO_CONFUSION_MAGIC)
}

fn register_names(
    env: &Environment,
    names: &[Name],
    descriptor: ExtensionDescriptor,
    magic: &[u8],
) -> Result<Environment, AuxRecursorError> {
    if names.is_empty() {
        return Ok(env.clone());
    }
    if names.len() > MAX_NAMES {
        return Err(AuxRecursorError::Limit);
    }
    let mut seen = BTreeSet::new();
    let mut payload = magic.to_vec();
    payload.extend(
        u32::try_from(names.len())
            .map_err(|_| AuxRecursorError::Limit)?
            .to_le_bytes(),
    );
    for name in names {
        validate(env, name)?;
        if !seen.insert(name) {
            return Err(AuxRecursorError::Duplicate(name.clone()));
        }
        write_name(name, &mut payload).map_err(codec)?;
        if payload.len() > MAX_ENTRY_BYTES {
            return Err(AuxRecursorError::Limit);
        }
    }
    let key = descriptor.name.clone();
    let env = match env.extension(&key) {
        Some(state) if state.descriptor != descriptor => {
            return Err(AuxRecursorError::Malformed);
        }
        Some(state) if state.len() >= MAX_ROWS => return Err(AuxRecursorError::Limit),
        Some(_) => env.clone(),
        None => env
            .register_extension(descriptor)
            .map_err(|_| AuxRecursorError::Malformed)?,
    };
    env.push_extension_entry(&key, payload)
        .map_err(|_| AuxRecursorError::Malformed)
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AuxRecursors {
    names: BTreeSet<Name>,
}

impl AuxRecursors {
    /// Validate and read the exact tag set. Every entry must still name an
    /// admitted definition; suffix spelling does not grant membership.
    pub fn read(env: &Environment) -> Result<Self, AuxRecursorError> {
        Self::read_names(env, descriptor(), MAGIC)
    }

    pub fn read_no_confusion(env: &Environment) -> Result<Self, AuxRecursorError> {
        Self::read_names(env, no_confusion_descriptor(), NO_CONFUSION_MAGIC)
    }

    fn read_names(
        env: &Environment,
        descriptor: ExtensionDescriptor,
        magic: &[u8],
    ) -> Result<Self, AuxRecursorError> {
        let Some(extension) = env.extension(&descriptor.name) else {
            return Ok(Self::default());
        };
        if extension.descriptor != descriptor {
            return Err(AuxRecursorError::Malformed);
        }
        if extension.len() > MAX_ROWS {
            return Err(AuxRecursorError::Limit);
        }
        struct CachedAux {
            base_env: Environment,
            last_env: Environment,
            hidden_names: BTreeSet<Name>,
            names: std::sync::Arc<AuxRecursors>,
        }
        thread_local! {
            static LAST_AUX: std::cell::RefCell<[Option<(Name, CachedAux)>; 2]> =
                const { std::cell::RefCell::new([None, None]) };
        }
        let slot = usize::from(magic == NO_CONFUSION_MAGIC);
        let exts = [&descriptor.name];
        if let Some(hit) = LAST_AUX.with(|cell| {
            let mut borrow = cell.borrow_mut();
            let (_, entry) = borrow[slot]
                .as_mut()
                .filter(|(cached_name, _)| cached_name == &descriptor.name)?;
            if entry.last_env.has_same_snapshot(env) {
                return Some(std::sync::Arc::clone(&entry.names));
            }
            if (env.preserves_extensions_from(&entry.last_env, &exts)
                && env.hidden_names_still_absent(&entry.last_env, &entry.hidden_names))
                || (env.preserves_extensions_from(&entry.base_env, &exts)
                    && env.hidden_names_still_absent(&entry.base_env, &entry.hidden_names))
            {
                entry.last_env = env.clone();
                return Some(std::sync::Arc::clone(&entry.names));
            }
            None
        }) {
            return Ok((*hit).clone());
        }
        let mut names = BTreeSet::new();
        for (entry, validation) in env.metadata_validation_entries(&descriptor.name) {
            if entry.payload.len() > MAX_ENTRY_BYTES {
                return Err(AuxRecursorError::Limit);
            }
            let mut bytes = entry
                .payload
                .strip_prefix(magic)
                .ok_or(AuxRecursorError::Malformed)?;
            if bytes.len() < 4 {
                return Err(AuxRecursorError::Malformed);
            }
            let (count, rest) = bytes.split_at(4);
            let count =
                u32::from_le_bytes(count.try_into().map_err(|_| AuxRecursorError::Malformed)?);
            let count = usize::try_from(count).map_err(|_| AuxRecursorError::Limit)?;
            if count == 0 {
                return Err(AuxRecursorError::Malformed);
            }
            if names.len().saturating_add(count) > MAX_NAMES {
                return Err(AuxRecursorError::Limit);
            }
            bytes = rest;
            for _ in 0..count {
                let name = read_name(&mut bytes).map_err(codec)?;
                validate(validation, &name)?;
                if !names.insert(name.clone()) {
                    return Err(AuxRecursorError::Duplicate(name));
                }
            }
            if !bytes.is_empty() {
                return Err(AuxRecursorError::Malformed);
            }
        }
        let mut hidden_names = BTreeSet::new();
        if env.has_imported_metadata_validation() {
            names.retain(|name| {
                if env.contains(name) {
                    true
                } else {
                    hidden_names.insert(name.clone());
                    false
                }
            });
        }
        let out = std::sync::Arc::new(Self { names });
        LAST_AUX.with(|cell| {
            cell.borrow_mut()[slot] = Some((
                descriptor.name.clone(),
                CachedAux {
                    base_env: env.clone(),
                    last_env: env.clone(),
                    hidden_names,
                    names: std::sync::Arc::clone(&out),
                },
            ));
        });
        Ok((*out).clone())
    }

    pub fn contains(&self, name: &Name) -> bool {
        self.names.contains(name)
    }

    pub fn iter(&self) -> impl Iterator<Item = &Name> {
        self.names.iter()
    }

    pub fn len(&self) -> usize {
        self.names.len()
    }

    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }
}

/// An elaboration can branch into equally large declaration maps and can bind
/// the same journal to different private implementations. Retain the snapshot
/// that validated the names so both identities survive a clone or rollback.
#[derive(Clone, Default)]
pub(crate) struct AuxRecursorCache {
    last: std::cell::RefCell<Option<std::sync::Arc<ValidatedTags>>>,
}

struct ValidatedTags {
    env: Environment,
    names: AuxRecursors,
}

impl AuxRecursorCache {
    pub(crate) fn contains(
        &self,
        env: &Environment,
        name: &Name,
    ) -> Result<bool, AuxRecursorError> {
        if let Some(cached) = self.last.borrow().as_ref()
            && cached.env.has_same_snapshot(env)
        {
            return Ok(cached.names.contains(name));
        }
        let names = AuxRecursors::read(env)?;
        let contains = names.contains(name);
        *self.last.borrow_mut() = Some(std::sync::Arc::new(ValidatedTags {
            env: env.clone(),
            names,
        }));
        Ok(contains)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::expr::Expr;
    use fln_core::level::Level;
    use fln_env::constants::{
        AxiomVal, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
    };

    fn n(text: &str) -> Name {
        Name::from_components(text.split('.'))
    }

    fn declarations() -> Environment {
        let base = ConstantVal {
            name: n("Generated.recOn"),
            level_params: Vec::new(),
            type_: Expr::sort(Level::one()),
        };
        Environment::new()
            .add_decl(ConstantInfo::Defn(DefinitionVal {
                all: vec![base.name.clone()],
                base: base.clone(),
                value: Expr::sort(Level::zero()),
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
            }))
            .unwrap()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("User.casesOn"),
                    ..base
                },
                is_unsafe: false,
            }))
            .unwrap()
    }

    #[test]
    fn names_gain_membership_only_through_an_admitted_definition_tag() {
        let env = declarations();
        let cache = AuxRecursorCache::default();
        assert!(AuxRecursors::read(&env).unwrap().is_empty());
        assert!(!cache.contains(&env, &n("Generated.recOn")).unwrap());
        assert_eq!(register_module(&env, &[]).unwrap(), env);
        let tagged = register_module(&env, &[n("Generated.recOn")]).unwrap();
        let names = AuxRecursors::read(&tagged).unwrap();
        assert!(cache.contains(&tagged, &n("Generated.recOn")).unwrap());
        assert!(cache.contains(&tagged, &n("Generated.recOn")).unwrap());
        assert!(!cache.contains(&env, &n("Generated.recOn")).unwrap());
        assert_eq!(names.len(), 1);
        assert!(names.contains(&n("Generated.recOn")));
        assert!(!names.contains(&n("User.casesOn")));
        assert!(AuxRecursors::read(&env).unwrap().is_empty());
        assert_eq!(
            register_module(&env, &[n("User.casesOn")]),
            Err(AuxRecursorError::NotDefinition(n("User.casesOn")))
        );
        assert_eq!(
            register_module(&env, &[n("Missing.recOn")]),
            Err(AuxRecursorError::UnknownDeclaration(n("Missing.recOn")))
        );
        let twice = register_module(&tagged, &[n("Generated.recOn")]).unwrap();
        assert_eq!(
            AuxRecursors::read(&twice),
            Err(AuxRecursorError::Duplicate(n("Generated.recOn")))
        );
        assert!(cache.contains(&twice, &n("Generated.recOn")).is_err());
        assert!(cache.contains(&tagged, &n("Generated.recOn")).unwrap());
    }

    #[test]
    fn cached_tags_revalidate_equal_size_branches_and_private_bindings() {
        let name = n("Generated.recOn");
        let tagged = register_module(&declarations(), std::slice::from_ref(&name)).unwrap();
        let payload = tagged
            .extension(&journal_name())
            .unwrap()
            .entries()
            .next()
            .unwrap()
            .payload
            .clone();
        let mut sibling = Environment::new();
        for label in ["Generated.recOn", "User.casesOn"] {
            sibling = sibling
                .add_decl(ConstantInfo::Axiom(AxiomVal {
                    base: ConstantVal {
                        name: n(label),
                        level_params: vec![],
                        type_: Expr::sort(Level::one()),
                    },
                    is_unsafe: false,
                }))
                .unwrap();
        }
        let sibling = sibling
            .register_extension(descriptor())
            .unwrap()
            .push_extension_entry(&journal_name(), payload)
            .unwrap();
        let unbound = tagged.with_imported_metadata_validation(&Environment::new());
        let cache = AuxRecursorCache::default();
        for (env, failure) in [
            (&sibling, AuxRecursorError::NotDefinition(name.clone())),
            (&unbound, AuxRecursorError::UnknownDeclaration(name.clone())),
        ] {
            assert_eq!(env.len(), tagged.len());
            assert_eq!(journal_digest(env), journal_digest(&tagged));
            assert_eq!(AuxRecursors::read(env), Err(failure.clone()));
            assert_eq!(cache.contains(&tagged, &name), Ok(true));
            assert_eq!(cache.clone().contains(env, &name), Err(failure.clone()));
            assert_eq!(cache.contains(env, &name), Err(failure));
            assert_eq!(cache.contains(&tagged, &name), Ok(true));
        }
    }

    #[test]
    fn malformed_and_foreign_journals_are_never_empty_successes() {
        let env = declarations();
        let tagged = register_module(&env, &[n("Generated.recOn")]).unwrap();
        let valid = tagged
            .extension(&journal_name())
            .unwrap()
            .entries()
            .next()
            .unwrap()
            .payload
            .to_vec();
        let crossed = tagged
            .register_extension(no_confusion_descriptor())
            .unwrap()
            .push_extension_entry(&no_confusion_journal_name(), valid.clone())
            .unwrap();
        assert_eq!(
            AuxRecursors::read_no_confusion(&crossed),
            Err(AuxRecursorError::Malformed)
        );
        assert_eq!(AuxRecursors::read(&crossed), AuxRecursors::read(&tagged));
        for bad in [
            Vec::new(),
            MAGIC.to_vec(),
            [MAGIC, &0_u32.to_le_bytes()].concat(),
            [MAGIC, &2_u32.to_le_bytes(), &valid[MAGIC.len() + 4..]].concat(),
            [valid.as_slice(), &[0]].concat(),
        ] {
            let broken = env
                .register_extension(descriptor())
                .unwrap()
                .push_extension_entry(&journal_name(), bad)
                .unwrap();
            assert!(AuxRecursors::read(&broken).is_err());
        }
        let mut foreign = descriptor();
        foreign.provenance = PayloadProvenance::Opaque;
        let broken = env.register_extension(foreign).unwrap();
        assert_eq!(
            AuxRecursors::read(&broken),
            Err(AuxRecursorError::Malformed)
        );
        assert_eq!(
            register_module(&broken, &[n("Generated.recOn")]),
            Err(AuxRecursorError::Malformed)
        );
    }
}
