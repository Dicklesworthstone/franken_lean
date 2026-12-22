//! Source `noncomputable` declarations: the pin's `noncomputableExt` (vendored
//! `src/Lean/Compiler/NoncomputableAttr.lean`). A `noncomputable def` is checked but never
//! compiled. Code that must run (a computable definition, an `#eval`) may not depend on it: the
//! pin's "failed to compile definition, consider marking it as 'noncomputable' because it depends
//! on 'a'". Theorems and propositions may.
//!
//! One journal entry per source declaration, written once the council has admitted it. The tag
//! grants no declaration authority and only ever removes a declaration from the runtime catalog.
//! A name must be an admitted declaration and is tagged once. A malformed or foreign journal is
//! refused, never read as empty, which would let code depend on a noncomputable definition again.
use crate::instances::{InstanceRegistryError, read_name, write_name};
use fln_core::name::Name;
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use std::collections::BTreeSet;

const MAGIC: &[u8] = b"FLNNONC\x01";
/// Native tag journal row capacity; exported errors retain this exact bound.
pub const MAX_ROWS: usize = 65_536;
const MAX_ENTRY_BYTES: usize = 65_536;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NoncomputableError {
    Malformed,
    Limit,
    UnknownDeclaration(Name),
    Duplicate(Name),
    /// A compiler equation could not justify an executable dependency.
    /// This is invalid computability evidence, never a suppressible compiler failure.
    CompilerEquation {
        theorem: Name,
        reason: &'static str,
    },
}

impl std::fmt::Display for NoncomputableError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed => f.write_str("malformed native noncomputable journal"),
            Self::Limit => f.write_str("native noncomputable journal resource limit"),
            Self::CompilerEquation { theorem, reason } => write!(
                f,
                "compiler equation `{}` is unavailable: {reason}",
                theorem.to_display_string()
            ),
            Self::UnknownDeclaration(name) => write!(
                f,
                "a noncomputable tag names {}, which is not admitted",
                name.to_display_string()
            ),
            Self::Duplicate(name) => {
                write!(
                    f,
                    "{} is tagged noncomputable twice",
                    name.to_display_string()
                )
            }
        }
    }
}
impl std::error::Error for NoncomputableError {}

fn codec(error: InstanceRegistryError) -> NoncomputableError {
    match error {
        InstanceRegistryError::Limit => NoncomputableError::Limit,
        _ => NoncomputableError::Malformed,
    }
}

fn extension_name() -> Name {
    Name::from_components(["FrankenLean", "sourceNoncomputable", "v1"])
}

/// The native journal's extension name, for a refusal that names it.
pub fn journal_name() -> Name {
    extension_name()
}

fn descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: extension_name(),
        merge: MergeSemantics::AppendOrdered,
        checkpoint: CheckpointSemantics::FullJournal,
        provenance: PayloadProvenance::Understood,
    }
}

/// Exact native journal supported by the pinned-format noncomputable tag writer.
pub fn supports(candidate: &ExtensionDescriptor) -> bool {
    *candidate == descriptor()
}

/// Tag one admitted source declaration noncomputable.
pub fn register(env: &Environment, name: &Name) -> Result<Environment, NoncomputableError> {
    if name.is_anonymous() {
        return Err(NoncomputableError::Malformed);
    }
    if !env.contains(name) {
        return Err(NoncomputableError::UnknownDeclaration(name.clone()));
    }
    let mut payload = MAGIC.to_vec();
    write_name(name, &mut payload).map_err(codec)?;
    if payload.len() > MAX_ENTRY_BYTES {
        return Err(NoncomputableError::Limit);
    }
    let env = if env.extension(&extension_name()).is_none() {
        env.register_extension(descriptor())
            .map_err(|_| NoncomputableError::Malformed)?
    } else {
        env.clone()
    };
    if env
        .extension(&extension_name())
        .is_some_and(|state| state.len() >= MAX_ROWS)
    {
        return Err(NoncomputableError::Limit);
    }
    env.push_extension_entry(&extension_name(), payload)
        .map_err(|_| NoncomputableError::Malformed)
}

struct CachedNoncomputable {
    base_env: Environment,
    last_env: Environment,
    ext_len: usize,
    names: std::sync::Arc<BTreeSet<Name>>,
    hidden_names: BTreeSet<Name>,
}

thread_local! {
    static NONCOMPUTABLE_CACHE: std::cell::RefCell<Option<CachedNoncomputable>> =
        const { std::cell::RefCell::new(None) };
}

fn extension_shares_prefix(
    cached_env: &Environment,
    current_state: &fln_env::extensions::ExtensionState,
    prefix_len: usize,
) -> bool {
    if current_state.len() < prefix_len {
        return false;
    }
    let Some(old_state) = cached_env.extension(&current_state.descriptor.name) else {
        return false;
    };
    old_state.len() == prefix_len && current_state.shares_structural_prefix(old_state)
}

/// Every noncomputable declaration the journal records. A name the environment does not hold,
/// or one tagged twice, is refused, never kept or dropped quietly.
pub fn read(env: &Environment) -> Result<BTreeSet<Name>, NoncomputableError> {
    read_arc(env).map(|arc| (*arc).clone())
}

pub fn read_arc(env: &Environment) -> Result<std::sync::Arc<BTreeSet<Name>>, NoncomputableError> {
    let Some(extension) = env.extension(&extension_name()) else {
        return Ok(std::sync::Arc::new(BTreeSet::new()));
    };
    if extension.descriptor != descriptor() {
        return Err(NoncomputableError::Malformed);
    }
    if extension.len() > MAX_ROWS {
        return Err(NoncomputableError::Limit);
    }
    let cached_hit = NONCOMPUTABLE_CACHE.with(|cell| {
        let mut borrow = cell.borrow_mut();
        let cached = borrow.as_mut()?;
        if cached.last_env.has_same_snapshot(env) {
            return Some((
                cached.ext_len,
                std::sync::Arc::clone(&cached.names),
                cached.hidden_names.clone(),
            ));
        }
        let matches_anchor = |anchor: &Environment| {
            env.is_declaration_extension_of(anchor)
                && env.has_same_metadata_validation(anchor)
                && extension_shares_prefix(anchor, extension, cached.ext_len)
                && env.hidden_names_still_absent(anchor, &cached.hidden_names)
        };
        if !matches_anchor(&cached.last_env) && !matches_anchor(&cached.base_env) {
            return None;
        }
        if cached.ext_len == extension.len() {
            cached.last_env = env.clone();
        }
        Some((
            cached.ext_len,
            std::sync::Arc::clone(&cached.names),
            cached.hidden_names.clone(),
        ))
    });
    let (start, mut names, mut hidden_names) = match cached_hit {
        Some((start, names, _)) if start == extension.len() => return Ok(names),
        Some((start, names, hidden)) => (start, (*names).clone(), hidden),
        None => (0usize, BTreeSet::new(), BTreeSet::new()),
    };
    let mut suffix_names = Vec::new();
    for (entry, validation) in env
        .metadata_validation_entries(&extension_name())
        .skip(start)
    {
        if entry.payload.len() > MAX_ENTRY_BYTES {
            return Err(NoncomputableError::Limit);
        }
        let mut bytes: &[u8] = &entry.payload;
        if bytes.len() < MAGIC.len() || &bytes[..MAGIC.len()] != MAGIC {
            return Err(NoncomputableError::Malformed);
        }
        bytes = &bytes[MAGIC.len()..];
        let name = read_name(&mut bytes).map_err(codec)?;
        if !bytes.is_empty() {
            return Err(NoncomputableError::Malformed);
        }
        if !validation.contains(&name) {
            return Err(NoncomputableError::UnknownDeclaration(name));
        }
        if hidden_names.contains(&name) || !names.insert(name.clone()) {
            return Err(NoncomputableError::Duplicate(name));
        }
        if start > 0 {
            suffix_names.push(name);
        }
    }
    if start == 0 {
        names.retain(|name| {
            if env.contains(name) {
                true
            } else {
                hidden_names.insert(name.clone());
                false
            }
        });
    } else {
        for name in suffix_names {
            if !env.contains(&name) {
                names.remove(&name);
                hidden_names.insert(name);
            }
        }
    }
    let names = std::sync::Arc::new(names);
    NONCOMPUTABLE_CACHE.with(|cell| {
        *cell.borrow_mut() = Some(CachedNoncomputable {
            base_env: env.clone(),
            last_env: env.clone(),
            ext_len: extension.len(),
            names: std::sync::Arc::clone(&names),
            hidden_names,
        });
    });
    Ok(names)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::expr::Expr;
    use fln_core::level::Level;
    use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal};

    fn with_axiom(env: &Environment, name: &str) -> Environment {
        env.add_decl(ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: Name::from_components([name]),
                level_params: Vec::new(),
                type_: Expr::sort(Level::one()),
            },
            is_unsafe: false,
        }))
        .unwrap()
    }

    #[test]
    fn cached_names_follow_the_journal_prefix_not_just_its_length() {
        let base = with_axiom(&with_axiom(&Environment::new(), "a"), "b");
        let a = Name::from_components(["a"]);
        let b = Name::from_components(["b"]);
        let left = register(&base, &a).unwrap();
        let right = register(&base, &b).unwrap();
        let both = register(&right, &a).unwrap();

        assert_eq!(read(&left).unwrap(), BTreeSet::from([a.clone()]));
        assert_eq!(read(&left).unwrap(), BTreeSet::from([a.clone()]));
        assert_eq!(read(&right).unwrap(), BTreeSet::from([b.clone()]));
        assert_eq!(read(&both).unwrap(), BTreeSet::from([a.clone(), b]));
        assert_eq!(read(&left).unwrap(), BTreeSet::from([a]));
    }

    #[test]
    fn tags_are_admitted_declarations_recorded_once() {
        let env = with_axiom(&with_axiom(&Environment::new(), "a"), "b");
        assert!(read(&env).unwrap().is_empty());
        let a = Name::from_components(["a"]);
        let env = register(&env, &a).unwrap();
        assert_eq!(read(&env).unwrap(), BTreeSet::from([a.clone()]));
        assert_eq!(
            register(&env, &Name::from_components(["missing"])),
            Err(NoncomputableError::UnknownDeclaration(
                Name::from_components(["missing"])
            ))
        );
        let twice = register(&env, &a).unwrap();
        assert_eq!(read(&twice), Err(NoncomputableError::Duplicate(a)));
    }
}
