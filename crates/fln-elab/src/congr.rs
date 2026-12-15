//! Checked declarations selected by the pin's `Lean.Meta.congrExtension`.
//!
//! Congruence registrations are selection metadata for `simp` and `split`, never
//! proof authority. Every use constructs an ordinary application checked by the
//! normal elaborator and both admission seats.
use crate::instances::{InstanceRegistryError, read_name, write_name};
use fln_core::name::Name;
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use std::collections::BTreeSet;

const MAGIC: &[u8] = b"FLNCGR\x01";
pub const MAX_ROWS: usize = 65_536;
const MAX_ENTRY_BYTES: usize = 65_536;
const MAX_HYPOTHESES_POS: usize = 4_096;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CongrEntry {
    pub theorem: Name,
    pub target_fn: Name,
    pub arity: usize,
    pub hypotheses_pos: Vec<u32>,
    pub priority: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoredCongrEntry {
    pub entry: CongrEntry,
    /// `None` is a global registration; `Some(ns)` is active when `ns` is open.
    pub namespace: Option<Name>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CongrRegistryError {
    Malformed,
    Limit,
    UnknownDeclaration(Name),
    InvalidEntry(Name),
}

impl std::fmt::Display for CongrRegistryError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed => f.write_str("malformed native congruence-theorem journal"),
            Self::Limit => f.write_str("native congruence-theorem journal resource limit"),
            Self::UnknownDeclaration(name) => write!(
                f,
                "a congruence-theorem entry names {}, which is not admitted",
                name.to_display_string()
            ),
            Self::InvalidEntry(name) => write!(
                f,
                "invalid congruence-theorem entry for {}",
                name.to_display_string()
            ),
        }
    }
}
impl std::error::Error for CongrRegistryError {}

fn codec(problem: InstanceRegistryError) -> CongrRegistryError {
    match problem {
        InstanceRegistryError::Limit => CongrRegistryError::Limit,
        _ => CongrRegistryError::Malformed,
    }
}

pub fn journal_name() -> Name {
    Name::from_components(["FrankenLean", "congr", "v1"])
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

fn validate(env: &Environment, entry: &CongrEntry) -> Result<(), CongrRegistryError> {
    if entry.theorem.is_anonymous() || entry.target_fn.is_anonymous() {
        return Err(CongrRegistryError::InvalidEntry(entry.theorem.clone()));
    }
    if !env.contains(&entry.theorem) {
        return Err(CongrRegistryError::UnknownDeclaration(
            entry.theorem.clone(),
        ));
    }
    if !env.contains(&entry.target_fn) {
        return Err(CongrRegistryError::UnknownDeclaration(
            entry.target_fn.clone(),
        ));
    }
    if entry.hypotheses_pos.len() > MAX_HYPOTHESES_POS {
        return Err(CongrRegistryError::Limit);
    }
    if u32::try_from(entry.arity).is_err() {
        return Err(CongrRegistryError::InvalidEntry(entry.theorem.clone()));
    }
    let mut seen = BTreeSet::new();
    for &pos in &entry.hypotheses_pos {
        if !seen.insert(pos) {
            return Err(CongrRegistryError::InvalidEntry(entry.theorem.clone()));
        }
    }
    Ok(())
}

fn encode(stored: &StoredCongrEntry) -> Result<Vec<u8>, CongrRegistryError> {
    let mut payload = MAGIC.to_vec();
    match &stored.namespace {
        None => payload.push(0),
        Some(namespace) if !namespace.is_anonymous() => {
            payload.push(1);
            write_name(namespace, &mut payload).map_err(codec)?;
        }
        Some(_) => return Err(CongrRegistryError::Malformed),
    }
    write_name(&stored.entry.theorem, &mut payload).map_err(codec)?;
    write_name(&stored.entry.target_fn, &mut payload).map_err(codec)?;
    let arity = u32::try_from(stored.entry.arity).map_err(|_| CongrRegistryError::Malformed)?;
    payload.extend_from_slice(&arity.to_le_bytes());
    payload.extend_from_slice(&stored.entry.priority.to_le_bytes());
    let hyp_count =
        u32::try_from(stored.entry.hypotheses_pos.len()).map_err(|_| CongrRegistryError::Limit)?;
    payload.extend_from_slice(&hyp_count.to_le_bytes());
    for &pos in &stored.entry.hypotheses_pos {
        payload.extend_from_slice(&pos.to_le_bytes());
    }
    if payload.len() > MAX_ENTRY_BYTES {
        return Err(CongrRegistryError::Limit);
    }
    Ok(payload)
}

fn read_u32(bytes: &mut &[u8]) -> Result<u32, CongrRegistryError> {
    if bytes.len() < 4 {
        return Err(CongrRegistryError::Malformed);
    }
    let (head, rest) = bytes.split_at(4);
    *bytes = rest;
    Ok(u32::from_le_bytes([head[0], head[1], head[2], head[3]]))
}

fn decode(payload: &[u8]) -> Result<StoredCongrEntry, CongrRegistryError> {
    if payload.len() > MAX_ENTRY_BYTES {
        return Err(CongrRegistryError::Limit);
    }
    let mut bytes = payload
        .strip_prefix(MAGIC)
        .ok_or(CongrRegistryError::Malformed)?;
    let Some((&kind, remaining)) = bytes.split_first() else {
        return Err(CongrRegistryError::Malformed);
    };
    bytes = remaining;
    let namespace = match kind {
        0 => None,
        1 => {
            let namespace = read_name(&mut bytes).map_err(codec)?;
            if namespace.is_anonymous() {
                return Err(CongrRegistryError::Malformed);
            }
            Some(namespace)
        }
        _ => return Err(CongrRegistryError::Malformed),
    };
    let theorem = read_name(&mut bytes).map_err(codec)?;
    let target_fn = read_name(&mut bytes).map_err(codec)?;
    let arity = read_u32(&mut bytes)? as usize;
    let priority = read_u32(&mut bytes)?;
    let hyp_count = read_u32(&mut bytes)? as usize;
    if hyp_count > MAX_HYPOTHESES_POS {
        return Err(CongrRegistryError::Limit);
    }
    let mut hypotheses_pos = Vec::with_capacity(hyp_count);
    for _ in 0..hyp_count {
        hypotheses_pos.push(read_u32(&mut bytes)?);
    }
    if !bytes.is_empty() {
        return Err(CongrRegistryError::Malformed);
    }
    Ok(StoredCongrEntry {
        entry: CongrEntry {
            theorem,
            target_fn,
            arity,
            hypotheses_pos,
            priority,
        },
        namespace,
    })
}

/// Append a checked registration. Repeated rows are retained in chronological order.
pub fn register(
    env: &Environment,
    stored: StoredCongrEntry,
) -> Result<Environment, CongrRegistryError> {
    validate(env, &stored.entry)?;
    read(env)?;
    let payload = encode(&stored)?;
    let env = match env.extension(&journal_name()) {
        Some(state) if state.len() >= MAX_ROWS => return Err(CongrRegistryError::Limit),
        Some(_) => env.clone(),
        None => env
            .register_extension(descriptor())
            .map_err(|_| CongrRegistryError::Malformed)?,
    };
    env.push_extension_entry(&journal_name(), payload)
        .map_err(|_| CongrRegistryError::Malformed)
}

pub fn read(env: &Environment) -> Result<Vec<StoredCongrEntry>, CongrRegistryError> {
    let Some(extension) = env.extension(&journal_name()) else {
        return Ok(Vec::new());
    };
    if extension.descriptor != descriptor() {
        return Err(CongrRegistryError::Malformed);
    }
    if extension.len() > MAX_ROWS {
        return Err(CongrRegistryError::Limit);
    }
    let mut entries = Vec::with_capacity(extension.len());
    for (entry, validation) in env.metadata_validation_entries(&journal_name()) {
        let decoded = decode(&entry.payload)?;
        validate(validation, &decoded.entry)?;
        entries.push(decoded);
    }
    Ok(entries)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::{expr::Expr, level::Level};
    use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal};

    fn name(value: &str) -> Name {
        Name::from_components(value.split('.'))
    }
    fn axiom(env: Environment, label: &str) -> Environment {
        env.add_decl(ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: name(label),
                level_params: Vec::new(),
                type_: Expr::sort(Level::zero()),
            },
            is_unsafe: false,
        }))
        .unwrap()
    }

    #[test]
    fn congr_journal_round_trips_and_validates_membership() {
        let mut env = Environment::new();
        for label in [
            "Option.pbind",
            "Option.pbind_congr",
            "Scoped.f",
            "Scoped.f_congr",
        ] {
            env = axiom(env, label);
        }
        let first = StoredCongrEntry {
            entry: CongrEntry {
                theorem: name("Option.pbind_congr"),
                target_fn: name("Option.pbind"),
                arity: 4,
                hypotheses_pos: vec![2, 5],
                priority: 1000,
            },
            namespace: None,
        };
        let second = StoredCongrEntry {
            entry: CongrEntry {
                theorem: name("Scoped.f_congr"),
                target_fn: name("Scoped.f"),
                arity: 2,
                hypotheses_pos: vec![1],
                priority: 1200,
            },
            namespace: Some(name("Scoped")),
        };
        env = register(&env, first.clone()).unwrap();
        env = register(&env, second.clone()).unwrap();
        assert_eq!(read(&env).unwrap(), vec![first, second]);

        let missing = StoredCongrEntry {
            entry: CongrEntry {
                theorem: name("Missing.thm"),
                target_fn: name("Option.pbind"),
                arity: 4,
                hypotheses_pos: vec![],
                priority: 1000,
            },
            namespace: None,
        };
        assert_eq!(
            register(&env, missing),
            Err(CongrRegistryError::UnknownDeclaration(name("Missing.thm")))
        );
    }
}
