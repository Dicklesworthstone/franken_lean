//! Compiler simplification for admitted source equalities (Lean.Compiler.CSimp).
//! Only proof names and their users are journaled. Both endpoints come from the checked type
//! at replay, so a serialized entry cannot supply an arbitrary implementation.

use crate::instances::{InstanceRegistryError, read_name, write_name};
use fln_core::{expr::ExprNode, level::LevelView, name::Name};
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use std::collections::{BTreeMap, BTreeSet};

const MAGIC: &[u8] = b"FLNCSIMP\x01";
const MAX_ROWS: usize = 65_536;
const MAX_BYTES: usize = 65_536;
const MAX_LEVELS: usize = 65_536;
const MAX_REPLACEMENTS: usize = 1024;

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    InvalidEquation,
    Malformed,
    Limit,
}

fn codec(error: InstanceRegistryError) -> Error {
    match error {
        InstanceRegistryError::Limit => Error::Limit,
        _ => Error::Malformed,
    }
}

pub fn journal_name() -> Name {
    Name::from_components(["FrankenLean", "csimp", "v1"])
}

pub fn imported_journal_name() -> Name {
    Name::from_components(["FrankenLean", "imported_csimp", "v1"])
}

fn descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: journal_name(),
        merge: MergeSemantics::AppendOrdered,
        checkpoint: CheckpointSemantics::FullJournal,
        provenance: PayloadProvenance::Understood,
    }
}

fn imported_descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: imported_journal_name(),
        merge: MergeSemantics::AppendOrdered,
        checkpoint: CheckpointSemantics::FullJournal,
        provenance: PayloadProvenance::Understood,
    }
}

pub fn supports(candidate: &ExtensionDescriptor) -> bool {
    *candidate == descriptor()
}

pub fn supports_imported(candidate: &ExtensionDescriptor) -> bool {
    *candidate == imported_descriptor()
}

// CSimpAttr.isConstantReplacement? inspects the literal equality. Reducing
// either side would let applications masquerade as constant replacements.
pub fn equation(env: &Environment, proof: &Name) -> Result<(Name, Name), Error> {
    let info = env.find(proof).ok_or(Error::InvalidEquation)?;
    let ExprNode::App { f, a: rhs } = info.constant_val().type_.node() else {
        return Err(Error::InvalidEquation);
    };
    let ExprNode::App { f, a: lhs } = f.node() else {
        return Err(Error::InvalidEquation);
    };
    let ExprNode::App { f, .. } = f.node() else {
        return Err(Error::InvalidEquation);
    };
    if !matches!(f.node(), ExprNode::Const { name, .. } if name == &Name::from_components(["Eq"])) {
        return Err(Error::InvalidEquation);
    }
    let (
        ExprNode::Const {
            name: from,
            levels: us,
        },
        ExprNode::Const {
            name: to,
            levels: vs,
        },
    ) = (lhs.node(), rhs.node())
    else {
        return Err(Error::InvalidEquation);
    };
    if us.len() > MAX_LEVELS {
        return Err(Error::Limit);
    }
    let mut parameters = BTreeSet::new();
    for level in us {
        let LevelView::Param(parameter) = level.view() else {
            return Err(Error::InvalidEquation);
        };
        if !parameters.insert(parameter.clone()) {
            return Err(Error::InvalidEquation);
        }
    }
    if us != vs || !env.contains(from) || !env.contains(to) {
        return Err(Error::InvalidEquation);
    }
    Ok((from.clone(), to.clone()))
}

/// Called after admission. A repeated source is resolved in declaration order.
pub fn register(env: &Environment, proof: &Name) -> Result<Environment, Error> {
    equation(env, proof)?;
    append(env, proof, None)
}

/// Record a validated `.olean`-imported `@[csimp]` theorem in the imported
/// journal (kept distinct from the local source journal so imported rules do
/// not trigger per-definition `bind_body` journaling on unrelated bodies).
pub fn register_imported(env: &Environment, proof: &Name) -> Result<Environment, Error> {
    equation(env, proof)?;
    append_to(
        env,
        &imported_journal_name(),
        imported_descriptor(),
        proof,
        None,
    )
}

fn append(env: &Environment, proof: &Name, owner: Option<&Name>) -> Result<Environment, Error> {
    append_to(env, &journal_name(), descriptor(), proof, owner)
}

fn append_to(
    env: &Environment,
    journal: &Name,
    desc: ExtensionDescriptor,
    proof: &Name,
    owner: Option<&Name>,
) -> Result<Environment, Error> {
    let mut payload = MAGIC.to_vec();
    write_name(proof, &mut payload).map_err(codec)?;
    if let Some(owner) = owner {
        write_name(owner, &mut payload).map_err(codec)?;
    }
    if payload.len() > MAX_BYTES {
        return Err(Error::Limit);
    }
    let env = match env.extension(journal) {
        Some(state) if state.descriptor != desc => return Err(Error::Malformed),
        Some(state) if state.len() >= MAX_ROWS => return Err(Error::Limit),
        Some(_) => env.clone(),
        None => env.register_extension(desc).map_err(|_| Error::Malformed)?,
    };
    env.push_extension_entry(journal, payload)
        .map_err(|_| Error::Malformed)
}

#[derive(Debug, Clone, Default)]
pub struct Rules {
    // A proof is stored alongside its target to bind a use to the selected
    // theorem even if another module registers a later rule for the same head.
    active: BTreeMap<Name, (Name, Name)>,
    bodies: BTreeMap<Name, BTreeMap<Name, (Name, Name)>>,
}

impl Rules {
    pub fn get(&self, source: &Name) -> Option<&Name> {
        self.active.get(source).map(|(target, _)| target)
    }

    pub fn is_empty(&self) -> bool {
        self.active.is_empty()
    }

    /// The compiler reapplies constant simplification before selecting an
    /// implementation. A cyclic rule can be registered but cannot be executed.
    pub fn resolve(&self, owner: Option<&Name>, source: &Name) -> Result<Option<Name>, Error> {
        let rules = match owner {
            None => &self.active,
            Some(name) => match self.bodies.get(name) {
                Some(rules) => rules,
                None => return Ok(None),
            },
        };
        let mut next = source;
        let mut seen = BTreeSet::new();
        while let Some((target, _)) = rules.get(next) {
            if !seen.insert(next) || seen.len() > MAX_REPLACEMENTS {
                return Err(Error::Limit);
            }
            next = target;
        }
        Ok((next != source).then(|| next.clone()))
    }
}

/// Compilation of a body is deferred until execution. Pin only reachable
/// proofs at admission so a later registration cannot rewrite an older body.
pub fn bind_body(
    env: &Environment,
    owner: &Name,
    references: &BTreeSet<Name>,
) -> Result<Environment, Error> {
    let rules = read(env)?;
    let mut used = BTreeSet::new();
    let mut result = env.clone();
    for reference in references {
        let mut next = reference;
        while let Some((target, proof)) = rules.active.get(next) {
            if !used.insert(next) {
                break;
            }
            result = append(&result, proof, Some(owner))?;
            next = target;
        }
    }
    Ok(result)
}

#[derive(Clone)]
struct CachedRules {
    base_env: Environment,
    last_env: Environment,
    hidden_names: std::collections::BTreeSet<Name>,
    rules: std::sync::Arc<Rules>,
}

thread_local! {
    static CSIMP_CACHE: std::cell::RefCell<[Option<CachedRules>; 2]> =
        const { std::cell::RefCell::new([None, None]) };
}

/// What this thread has kept, for the threads that call the result ([`crate::warm`]).
pub(crate) fn hand_over() -> crate::warm::Installer {
    let kept = CSIMP_CACHE.with_borrow(Clone::clone);
    Box::new(move || CSIMP_CACHE.set(kept.clone()))
}

pub fn read(env: &Environment) -> Result<Rules, Error> {
    read_arc(env).map(|arc| (*arc).clone())
}

pub fn read_arc(env: &Environment) -> Result<std::sync::Arc<Rules>, Error> {
    read_from_cached(env, 0, &journal_name(), &descriptor())
}

pub fn read_imported(env: &Environment) -> Result<Rules, Error> {
    read_imported_arc(env).map(|arc| (*arc).clone())
}

pub fn read_imported_arc(env: &Environment) -> Result<std::sync::Arc<Rules>, Error> {
    read_from_cached(env, 1, &imported_journal_name(), &imported_descriptor())
}

fn read_from_cached(
    env: &Environment,
    slot: usize,
    journal: &Name,
    expected: &ExtensionDescriptor,
) -> Result<std::sync::Arc<Rules>, Error> {
    let exts = [journal];
    if let Some(hit) = CSIMP_CACHE
        .try_with(|cell| {
            let mut borrow = cell.borrow_mut();
            let cached = borrow[slot].as_mut()?;
            if cached.last_env.has_same_snapshot(env) {
                return Some(std::sync::Arc::clone(&cached.rules));
            }
            let matches_anchor = |anchor: &Environment| {
                env.preserves_extensions_from(anchor, &exts)
                    && env.hidden_names_still_absent(anchor, &cached.hidden_names)
            };
            if !matches_anchor(&cached.last_env) && !matches_anchor(&cached.base_env) {
                return None;
            }
            cached.last_env = env.clone();
            Some(std::sync::Arc::clone(&cached.rules))
        })
        .ok()
        .flatten()
    {
        return Ok(hit);
    }
    let (rules, hidden_names) = read_from(env, journal, expected)?;
    let rules = std::sync::Arc::new(rules);
    let _ = CSIMP_CACHE.try_with(|cell| {
        cell.borrow_mut()[slot] = Some(CachedRules {
            base_env: env.clone(),
            last_env: env.clone(),
            hidden_names,
            rules: std::sync::Arc::clone(&rules),
        });
    });
    Ok(rules)
}

fn read_from(
    env: &Environment,
    journal: &Name,
    expected: &ExtensionDescriptor,
) -> Result<(Rules, std::collections::BTreeSet<Name>), Error> {
    let mut rules = Rules::default();
    let mut hidden = std::collections::BTreeSet::new();
    let Some(state) = env.extension(journal) else {
        return Ok((rules, hidden));
    };
    if &state.descriptor != expected {
        return Err(Error::Malformed);
    }
    if state.len() > MAX_ROWS {
        return Err(Error::Limit);
    }
    for (entry, validation) in env.metadata_validation_entries(journal) {
        if entry.payload.len() > MAX_BYTES {
            return Err(Error::Limit);
        }
        let mut bytes = entry.payload.strip_prefix(MAGIC).ok_or(Error::Malformed)?;
        let proof = read_name(&mut bytes).map_err(codec)?;
        let owner = if bytes.is_empty() {
            None
        } else {
            Some(read_name(&mut bytes).map_err(codec)?)
        };
        if !bytes.is_empty() {
            return Err(Error::Malformed);
        }
        let (from, to) = equation(validation, &proof)?;
        let proof_vis = env.contains(&proof);
        let from_vis = env.contains(&from);
        let to_vis = env.contains(&to);
        if !proof_vis || !from_vis || !to_vis {
            if !proof_vis {
                hidden.insert(proof);
            }
            if !from_vis {
                hidden.insert(from);
            }
            if !to_vis {
                hidden.insert(to);
            }
            continue;
        }
        if let Some(owner) = owner {
            if !validation.contains(&owner) {
                return Err(Error::Malformed);
            }
            if env.contains(&owner) {
                let entries = rules.bodies.entry(owner).or_default();
                if entries.insert(from, (to, proof)).is_some() {
                    return Err(Error::Malformed);
                }
            } else {
                hidden.insert(owner);
            }
        } else {
            rules.active.insert(from, (to, proof));
        }
    }
    Ok((rules, hidden))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_persisted_name_cannot_supply_a_missing_proof() {
        let env = Environment::new();
        let proof = Name::from_components(["Missing", "redirect"]);
        assert!(matches!(
            register(&env, &proof),
            Err(Error::InvalidEquation)
        ));
        assert!(env.extension(&journal_name()).is_none());
        let persisted = append(&env, &proof, None).expect("encode a name without admission");
        assert!(matches!(read(&persisted), Err(Error::InvalidEquation)));
        assert!(read(&env).unwrap().is_empty());
    }

    #[test]
    fn journal_refuses_wrong_version_truncation_trailing_data_and_oversize_rows() {
        let env = Environment::new().register_extension(descriptor()).unwrap();
        let check = |payload| {
            let persisted = env.push_extension_entry(&journal_name(), payload).unwrap();
            read(&persisted).unwrap_err()
        };
        assert_eq!(check(b"FLNCSIMP\x02".to_vec()), Error::Malformed);
        assert_eq!(check(MAGIC.to_vec()), Error::Malformed);
        let mut row = MAGIC.to_vec();
        for name in ["proof", "owner", "extra"] {
            write_name(&Name::from_components([name]), &mut row).unwrap();
        }
        assert_eq!(check(row), Error::Malformed);
        assert_eq!(check(vec![0; MAX_BYTES + 1]), Error::Limit);
        assert!(read(&env).unwrap().is_empty());
    }
}
