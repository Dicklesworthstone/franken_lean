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
//!
//! What was erased may depend on axioms. The pin exports them beside the interface
//! (`Lean.exportedAxiomsExt`), and the same rows keep them here for `#print axioms`.
use crate::instances::{InstanceRegistryError, read_name, write_name};
use fln_core::fast_map::FastMap;
use fln_core::name::Name;
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use std::collections::{BTreeMap, BTreeSet, hash_map::Entry};
use std::sync::Arc;

const MAGIC: &[u8] = b"FLNOCKD\x02";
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
    /// The axioms that the erased part depends on too, if its module says so.
    pub axioms: Option<Arc<[Name]>>,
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
    Name::from_components(["FrankenLean", "sourceOriginalConstKinds", "v2"])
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
    // A library has a handful of different lists. A row says which one is its own, from 1 on.
    let mut lists: BTreeMap<&[Name], u32> = BTreeMap::new();
    let mut listed = Vec::new();
    for axioms in entries.iter().filter_map(|entry| entry.axioms.as_deref()) {
        let next = u32::try_from(lists.len() + 1).map_err(|_| OriginalConstKindError::Limit)?;
        if let std::collections::btree_map::Entry::Vacant(place) = lists.entry(axioms) {
            place.insert(next);
            listed.push(axioms);
        }
    }
    let size = |count: usize| u32::try_from(count).map_err(|_| OriginalConstKindError::Limit);
    payload.extend(size(listed.len())?.to_le_bytes());
    for axioms in listed {
        payload.extend(size(axioms.len())?.to_le_bytes());
        for axiom in axioms {
            if axiom.is_anonymous() {
                return Err(OriginalConstKindError::Malformed);
            }
            write_name(axiom, &mut name_buf).map_err(codec)?;
            payload.append(&mut name_buf);
        }
        if payload.len() > MAX_ENTRY_BYTES {
            return Err(OriginalConstKindError::Limit);
        }
    }
    payload.extend(size(entries.len())?.to_le_bytes());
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
        let axioms = entry.axioms.as_deref().map_or(0, |axioms| lists[axioms]);
        payload.extend(axioms.to_le_bytes());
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

/// What an entry says of one declaration: see [`OriginalConstKindEntry`].
#[derive(Debug, Clone, PartialEq, Eq)]
struct Row {
    kind: OriginalConstKind,
    axioms: Option<Arc<[Name]>>,
    /// The place of the last entry in the journal that has a row for it.
    entry: usize,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct OriginalConstKinds {
    kinds: FastMap<Name, Row>,
}

fn read_u32(slice: &mut &[u8]) -> Result<usize, OriginalConstKindError> {
    let (value, rest) = slice
        .split_first_chunk::<4>()
        .ok_or(OriginalConstKindError::Malformed)?;
    *slice = rest;
    usize::try_from(u32::from_le_bytes(*value)).map_err(|_| OriginalConstKindError::Limit)
}

impl OriginalConstKinds {
    pub fn get(&self, name: &Name) -> Option<OriginalConstKind> {
        self.kinds.get(name).map(|row| row.kind)
    }

    /// What the erased part of `name` depends on, as its module says. It is sorted like the pin's
    /// table.
    pub fn axioms(&self, name: &Name) -> Option<&[Name]> {
        self.kinds.get(name)?.axioms.as_deref()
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
        let mut kinds = FastMap::<Name, Row>::default();
        let mut total = 0usize;
        for (place, entry) in state.entries().enumerate() {
            if entry.payload.len() > MAX_ENTRY_BYTES {
                return Err(OriginalConstKindError::Limit);
            }
            let Some(mut slice) = entry.payload.strip_prefix(MAGIC) else {
                return Err(OriginalConstKindError::Malformed);
            };
            let mut lists = Vec::new();
            for _ in 0..read_u32(&mut slice)? {
                let axioms: Arc<[Name]> = (0..read_u32(&mut slice)?)
                    .map(|_| match read_name(&mut slice).map_err(codec)? {
                        name if name.is_anonymous() => Err(OriginalConstKindError::Malformed),
                        name => Ok(name),
                    })
                    .collect::<Result<_, _>>()?;
                lists.push(axioms);
            }
            let count = read_u32(&mut slice)?;
            total = total
                .checked_add(count)
                .ok_or(OriginalConstKindError::Limit)?;
            if total > MAX_ENTRIES {
                return Err(OriginalConstKindError::Limit);
            }
            // A row takes twelve bytes or more, whatever `count` says.
            kinds.reserve(count.min(slice.len() / 12));
            for _ in 0..count {
                let name = read_name(&mut slice).map_err(codec)?;
                let Some((&tag, rest)) = slice.split_first() else {
                    return Err(OriginalConstKindError::Malformed);
                };
                slice = rest;
                let kind =
                    OriginalConstKind::from_byte(tag).ok_or(OriginalConstKindError::Malformed)?;
                let axioms = match read_u32(&mut slice)? {
                    0 => None,
                    at => Some(
                        lists
                            .get(at - 1)
                            .ok_or(OriginalConstKindError::Malformed)?
                            .clone(),
                    ),
                };
                if name.is_anonymous() {
                    return Err(OriginalConstKindError::Malformed);
                }
                if !env.contains(&name) {
                    return Err(OriginalConstKindError::UnknownDeclaration(name));
                }
                let row = Row {
                    kind,
                    axioms,
                    entry: place,
                };
                match kinds.entry(name) {
                    Entry::Vacant(free) => {
                        free.insert(row);
                    }
                    Entry::Occupied(known) if known.get().entry == place => {
                        return Err(OriginalConstKindError::Duplicate(known.key().clone()));
                    }
                    Entry::Occupied(known) if known.get().kind != kind => {
                        return Err(OriginalConstKindError::ConflictingKind(known.key().clone()));
                    }
                    Entry::Occupied(mut known) => {
                        known.insert(row);
                    }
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
                    axioms: None,
                },
                OriginalConstKindEntry {
                    declaration: Name::from_components(["d"]),
                    kind: OriginalConstKind::Defn,
                    axioms: None,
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
                    axioms: None,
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
                        axioms: None,
                    },
                    OriginalConstKindEntry {
                        declaration: Name::from_components(["t"]),
                        kind: OriginalConstKind::Thm,
                        axioms: None,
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
                axioms: None,
            }],
        )
        .unwrap();
        assert_eq!(
            OriginalConstKinds::read(&conflicting).unwrap_err(),
            OriginalConstKindError::ConflictingKind(Name::from_components(["t"]))
        );
    }

    /// Each module has its own lists. A row that says nothing is not one without axioms.
    #[test]
    fn the_axioms_behind_an_erased_declaration_are_kept_with_it() {
        let n = |name: &str| Name::from_components(name.split('.'));
        let row = |name: &str, axioms: Option<&[&str]>| OriginalConstKindEntry {
            declaration: n(name),
            kind: OriginalConstKind::Thm,
            axioms: axioms.map(|axioms| axioms.iter().map(|axiom| n(axiom)).collect()),
        };
        let first = [
            row("a", Some(&["Classical.choice", "propext"])),
            row("b", Some(&[])),
            row("c", None),
            row("d", Some(&["Classical.choice", "propext"])),
        ];
        let second = [row("e", Some(&["propext"])), row("f", Some(&["f"]))];
        let env = axiom_env(&["a", "b", "c", "d", "e", "f"]);
        let env = register_module(&env, &first).unwrap();
        let env = register_module(&env, &second).unwrap();
        let kinds = OriginalConstKinds::read(&env).unwrap();
        for row in first.iter().chain(&second) {
            assert_eq!(kinds.get(&row.declaration), Some(row.kind));
            assert_eq!(kinds.axioms(&row.declaration), row.axioms.as_deref());
        }
        assert_eq!(kinds.axioms(&n("g")), None);

        // Neither part of a payload may be cut short, name a list that is not there, or go on.
        let payload_of = |env: &Environment| {
            let state = env.extension(&journal_name()).unwrap();
            state.entries().next().unwrap().payload.to_vec()
        };
        let payload = payload_of(&env);
        let read = |payload: Vec<u8>| {
            let env = axiom_env(&["a", "b", "c", "d"])
                .register_extension(descriptor())
                .unwrap()
                .push_extension_entry(&journal_name(), payload)
                .unwrap();
            OriginalConstKinds::read(&env).map(|kinds| kinds.kinds.len())
        };
        assert_eq!(read(payload.clone()), Ok(4));
        for end in 0..payload.len() {
            assert!(read(payload[..end].to_vec()).is_err(), "{end}");
        }
        let mut longer = payload.clone();
        longer.push(0);
        assert_eq!(read(longer), Err(OriginalConstKindError::Malformed));
        let mut elsewhere = payload;
        let last = elsewhere.len() - 4;
        elsewhere[last] = 3;
        assert_eq!(read(elsewhere), Err(OriginalConstKindError::Malformed));

        // An entry has one row for a declaration. A later one replaces what an earlier one lists.
        let mut twice = payload_of(&env);
        let last = twice.iter().rposition(|byte| *byte == b'd').unwrap();
        twice[last] = b'c';
        assert_eq!(read(twice), Err(OriginalConstKindError::Duplicate(n("c"))));
        let env = register_module(&env, &[row("a", Some(&["propext"]))]).unwrap();
        let kinds = OriginalConstKinds::read(&env).unwrap();
        assert_eq!(kinds.axioms(&n("a")), Some([n("propext")].as_slice()));
        assert_eq!(kinds.kinds.len(), 6);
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
                axioms: None,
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
