//! Original declaration kinds behind checked public `Axiom` interfaces,
//! mirroring the pin's `Lean.privateConstKindsExt` (`Lean/OriginalConstKind.lean`).
//!
//! When a Lean 4 `module` exports a `public theorem`, unexposed `public def`, or
//! `public opaque` into its primary `.olean`, the body is erased to an `Axiom`
//! header while `Lean.privateConstKindsExt` retains its original `ConstantKind`.
//! Storing those checked rows in a native journal allows elaborator features
//! such as `wasOriginallyTheorem` (`attribute [grind =]`) to distinguish an
//! erased public theorem/definition from a genuine `axiom` across `.olean` and
//! source-module boundaries without widening any kernel authority.
use crate::instances::{InstanceRegistryError, read_name, write_name};
use fln_core::name::Name;
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use std::collections::{BTreeMap, BTreeSet};

const MAGIC: &[u8] = b"FLNOCKD\x01";
const MAX_ROWS: usize = 65_536;
const MAX_ENTRIES: usize = 1 << 20;
const MAX_ENTRY_BYTES: usize = 16 << 20;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OriginalConstKind {
    Defn,
    Thm,
    Axiom,
    Opaque,
    Quot,
    Induct,
    Ctor,
    Recursor,
}

impl OriginalConstKind {
    const fn to_byte(self) -> u8 {
        match self {
            Self::Defn => 0,
            Self::Thm => 1,
            Self::Axiom => 2,
            Self::Opaque => 3,
            Self::Quot => 4,
            Self::Induct => 5,
            Self::Ctor => 6,
            Self::Recursor => 7,
        }
    }

    const fn from_byte(byte: u8) -> Option<Self> {
        Some(match byte {
            0 => Self::Defn,
            1 => Self::Thm,
            2 => Self::Axiom,
            3 => Self::Opaque,
            4 => Self::Quot,
            5 => Self::Induct,
            6 => Self::Ctor,
            7 => Self::Recursor,
            _ => return None,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OriginalConstKindEntry {
    pub declaration: Name,
    pub kind: OriginalConstKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OriginalConstKindError {
    Malformed,
    Limit,
    UnknownDeclaration(Name),
    Duplicate(Name),
    ConflictingKind(Name),
}

impl std::fmt::Display for OriginalConstKindError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed => f.write_str("malformed native original-const-kind journal"),
            Self::Limit => f.write_str("native original-const-kind journal resource limit"),
            Self::UnknownDeclaration(name) => write!(
                f,
                "original-const-kind entry {} is not admitted",
                name.to_display_string()
            ),
            Self::Duplicate(name) => write!(
                f,
                "{} has duplicate original-const-kind entries in one module",
                name.to_display_string()
            ),
            Self::ConflictingKind(name) => write!(
                f,
                "{} has conflicting original-const-kind entries across modules",
                name.to_display_string()
            ),
        }
    }
}

impl std::error::Error for OriginalConstKindError {}

fn codec(error: InstanceRegistryError) -> OriginalConstKindError {
    match error {
        InstanceRegistryError::Limit => OriginalConstKindError::Limit,
        _ => OriginalConstKindError::Malformed,
    }
}

pub fn journal_name() -> Name {
    Name::from_components(["FrankenLean", "sourceOriginalConstKinds", "v1"])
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

pub fn register_module(
    env: &Environment,
    entries: &[OriginalConstKindEntry],
) -> Result<Environment, OriginalConstKindError> {
    if entries.is_empty() {
        return Ok(env.clone());
    }
    if entries.len() > MAX_ENTRIES {
        return Err(OriginalConstKindError::Limit);
    }
    let mut seen = BTreeSet::new();
    let mut name_buf = Vec::new();
    let mut payload = MAGIC.to_vec();
    payload.extend(
        u32::try_from(entries.len())
            .map_err(|_| OriginalConstKindError::Limit)?
            .to_le_bytes(),
    );
    for entry in entries {
        if entry.declaration.is_anonymous() {
            return Err(OriginalConstKindError::Malformed);
        }
        if env.find(&entry.declaration).is_none() {
            return Err(OriginalConstKindError::UnknownDeclaration(
                entry.declaration.clone(),
            ));
        }
        if !seen.insert(&entry.declaration) {
            return Err(OriginalConstKindError::Duplicate(entry.declaration.clone()));
        }
        name_buf.clear();
        write_name(&entry.declaration, &mut name_buf).map_err(codec)?;
        payload.extend_from_slice(&name_buf);
        payload.push(entry.kind.to_byte());
        if payload.len() > MAX_ENTRY_BYTES {
            return Err(OriginalConstKindError::Limit);
        }
    }
    let key = descriptor().name;
    let env = match env.extension(&key) {
        Some(state) if state.descriptor != descriptor() => {
            return Err(OriginalConstKindError::Malformed);
        }
        Some(state) if state.len() >= MAX_ROWS => return Err(OriginalConstKindError::Limit),
        Some(_) => env.clone(),
        None => env
            .register_extension(descriptor())
            .map_err(|_| OriginalConstKindError::Malformed)?,
    };
    env.push_extension_entry(&key, payload)
        .map_err(|_| OriginalConstKindError::Malformed)
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct OriginalConstKinds {
    kinds: BTreeMap<Name, OriginalConstKind>,
}

impl OriginalConstKinds {
    pub fn get(&self, name: &Name) -> Option<OriginalConstKind> {
        self.kinds.get(name).copied()
    }

    pub fn is_empty(&self) -> bool {
        self.kinds.is_empty()
    }

    pub fn read(env: &Environment) -> Result<Self, OriginalConstKindError> {
        let Some(state) = env.extension(&journal_name()) else {
            return Ok(Self::default());
        };
        if state.descriptor != descriptor() {
            return Err(OriginalConstKindError::Malformed);
        }
        if state.len() > MAX_ROWS {
            return Err(OriginalConstKindError::Limit);
        }
        let mut kinds = BTreeMap::new();
        let mut total = 0usize;
        for entry in state.entries() {
            if entry.payload.len() > MAX_ENTRY_BYTES {
                return Err(OriginalConstKindError::Limit);
            }
            let Some(bytes) = entry.payload.strip_prefix(MAGIC) else {
                return Err(OriginalConstKindError::Malformed);
            };
            if bytes.len() < 4 {
                return Err(OriginalConstKindError::Malformed);
            }
            let (count_bytes, mut slice) = bytes.split_at(4);
            let count = u32::from_le_bytes(
                count_bytes
                    .try_into()
                    .map_err(|_| OriginalConstKindError::Malformed)?,
            ) as usize;
            total = total
                .checked_add(count)
                .ok_or(OriginalConstKindError::Limit)?;
            if total > MAX_ENTRIES {
                return Err(OriginalConstKindError::Limit);
            }
            let mut batch_seen = BTreeSet::new();
            for _ in 0..count {
                let name = read_name(&mut slice).map_err(codec)?;
                let Some((&tag, rest)) = slice.split_first() else {
                    return Err(OriginalConstKindError::Malformed);
                };
                slice = rest;
                let kind =
                    OriginalConstKind::from_byte(tag).ok_or(OriginalConstKindError::Malformed)?;
                if name.is_anonymous() {
                    return Err(OriginalConstKindError::Malformed);
                }
                if env.find(&name).is_none() {
                    return Err(OriginalConstKindError::UnknownDeclaration(name));
                }
                if !batch_seen.insert(name.clone()) {
                    return Err(OriginalConstKindError::Duplicate(name));
                }
                if let Some(previous) = kinds.insert(name.clone(), kind)
                    && previous != kind
                {
                    return Err(OriginalConstKindError::ConflictingKind(name));
                }
            }
            if !slice.is_empty() {
                return Err(OriginalConstKindError::Malformed);
            }
        }
        Ok(Self { kinds })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::expr::Expr;
    use fln_core::level::Level;
    use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal};

    fn env_with_axiom(env: Environment, name: Name) -> Environment {
        env.add_decl(ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name,
                level_params: Vec::new(),
                type_: Expr::sort(Level::zero()),
            },
            is_unsafe: false,
        }))
        .unwrap()
    }

    fn axiom_env(names: &[&str]) -> Environment {
        names.iter().fold(Environment::new(), |env, name| {
            env_with_axiom(env, Name::from_components([*name]))
        })
    }

    #[test]
    fn roundtrips_and_rejects_unknown_duplicate_or_conflicting_entries() {
        let env = axiom_env(&["t", "d"]);
        let env = register_module(
            &env,
            &[
                OriginalConstKindEntry {
                    declaration: Name::from_components(["t"]),
                    kind: OriginalConstKind::Thm,
                },
                OriginalConstKindEntry {
                    declaration: Name::from_components(["d"]),
                    kind: OriginalConstKind::Defn,
                },
            ],
        )
        .unwrap();
        let kinds = OriginalConstKinds::read(&env).unwrap();
        assert_eq!(
            kinds.get(&Name::from_components(["t"])),
            Some(OriginalConstKind::Thm)
        );
        assert_eq!(
            kinds.get(&Name::from_components(["d"])),
            Some(OriginalConstKind::Defn)
        );
        assert_eq!(kinds.get(&Name::from_components(["missing"])), None);

        // Unknown declaration refused.
        assert_eq!(
            register_module(
                &env,
                &[OriginalConstKindEntry {
                    declaration: Name::from_components(["unknown"]),
                    kind: OriginalConstKind::Thm,
                }],
            )
            .unwrap_err(),
            OriginalConstKindError::UnknownDeclaration(Name::from_components(["unknown"]))
        );

        // Same-batch duplicate refused.
        assert_eq!(
            register_module(
                &env,
                &[
                    OriginalConstKindEntry {
                        declaration: Name::from_components(["t"]),
                        kind: OriginalConstKind::Thm,
                    },
                    OriginalConstKindEntry {
                        declaration: Name::from_components(["t"]),
                        kind: OriginalConstKind::Thm,
                    },
                ],
            )
            .unwrap_err(),
            OriginalConstKindError::Duplicate(Name::from_components(["t"]))
        );

        // Cross-module conflicting kind refused on readback.
        let conflicting = register_module(
            &env,
            &[OriginalConstKindEntry {
                declaration: Name::from_components(["t"]),
                kind: OriginalConstKind::Defn,
            }],
        )
        .unwrap();
        assert_eq!(
            OriginalConstKinds::read(&conflicting).unwrap_err(),
            OriginalConstKindError::ConflictingKind(Name::from_components(["t"]))
        );
    }

    #[test]
    fn large_module_batch_exceeds_single_name_limit() {
        let mut env = Environment::new();
        let mut entries = Vec::new();
        // ~75 KiB payload exceeds `instances::MAX_ENTRY_BYTES` (64 KiB) while
        // staying well under `original_const_kinds::MAX_ENTRY_BYTES` (16 MiB).
        for i in 0..1600usize {
            let name = Name::from_components([
                "Init",
                "Data",
                "LargeModule",
                &format!("theorem_with_descriptive_name_{i:04}"),
            ]);
            env = env_with_axiom(env, name.clone());
            entries.push(OriginalConstKindEntry {
                declaration: name,
                kind: if i % 2 == 0 {
                    OriginalConstKind::Thm
                } else {
                    OriginalConstKind::Defn
                },
            });
        }
        let env = register_module(&env, &entries).expect("large batch must register");
        let kinds = OriginalConstKinds::read(&env).expect("large batch must read back");
        assert_eq!(kinds.kinds.len(), 1600);
        assert_eq!(
            kinds.get(&entries[0].declaration),
            Some(OriginalConstKind::Thm)
        );
        assert_eq!(
            kinds.get(&entries[1599].declaration),
            Some(OriginalConstKind::Defn)
        );
    }
}
