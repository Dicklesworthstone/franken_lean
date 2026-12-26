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
use crate::journal_memo::{self, JournalMemo, Memos};
use fln_core::name::Name;
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, ExtensionEntry, MergeSemantics, PayloadProvenance,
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

/// The declaration that `row` tags, if `journal` is this one. The compiler asks for the tag of a
/// constant that occurs in checked code.
pub fn row_subject(journal: &Name, row: &ExtensionEntry) -> Option<Name> {
    (*journal == extension_name())
        .then(|| journal_memo::subject(row, MAGIC))
        .flatten()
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

thread_local! {
    static NAMES: Memos<std::sync::Arc<BTreeSet<Name>>, 1> =
        const { [std::cell::RefCell::new(JournalMemo::new())] };
}

/// What this thread has kept, for the threads that call the result ([`crate::warm`]).
pub(crate) fn hand_over() -> crate::warm::Installer {
    journal_memo::hand_over(&NAMES)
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
    let journal = extension_name();
    if let Some(names) = NAMES.with(|[memo]| memo.borrow_mut().get(env, &[&journal])) {
        return Ok(names);
    }
    let earlier = NAMES.with(|[memo]| memo.borrow().prefix(env, [&journal]));
    let (start, mut names, mut hidden) = match earlier {
        Some(earlier) => (earlier.rows[0], earlier.table, earlier.hidden),
        None => Default::default(),
    };
    let entries = env.metadata_validation_entries(&journal);
    for (entry, validation) in entries.skip(start) {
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
        if hidden.contains(&name) || names.contains(&name) {
            return Err(NoncomputableError::Duplicate(name));
        }
        let shown = env.contains(&name);
        std::sync::Arc::make_mut(if shown { &mut names } else { &mut hidden }).insert(name);
    }
    NAMES.with(|[memo]| memo.borrow_mut().set(env, hidden, names.clone()));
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
