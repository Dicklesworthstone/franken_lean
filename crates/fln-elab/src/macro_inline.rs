//! Inlining attributes from `src/Lean/Compiler/InlineAttrs.lean`. Only one kind
//! changes evaluation, `@[macro_inline]`. The pin's compiler unfolds
//! every application of such a definition before it evaluates anything (`macroInline`, vendored
//! `src/Lean/Compiler/LCNF/ToDecl.lean:22`), so an argument the body does not select is never
//! evaluated: `true || x`, `false && x`, `cond`, `Option.getD`, the `Decidable` instances of `∧`
//! and `∨`.
//!
//! One journal entry per tagged declaration, written once the council has admitted it, from an
//! imported module's own entries or from a source declaration. The tag changes no declaration and
//! grants no authority: it only selects where the runtime unfolds an admitted definition's own
//! value. The pin's `isValidMacroInline` admits only a definition that is not mutual and not
//! recursive; the journal requires a definition alone in its `all` group. A definition's value
//! can mention only declarations admitted before it, so unfolding tagged definitions terminates.
//! A malformed or foreign journal is refused, never read as empty.
use crate::instances::{InstanceRegistryError, read_name, write_name};
use crate::journal_memo::{self, JournalMemo, Memos};
use fln_core::name::Name;
use fln_env::constants::ConstantInfo;
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, ExtensionEntry, MergeSemantics, PayloadProvenance,
};
use std::collections::BTreeSet;

pub mod export;
mod kind;
pub use kind::Kind;

/// Native tag journal row capacity.
pub const MAX_ROWS: usize = 65_536;
const MAX_ENTRY_BYTES: usize = 65_536;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MacroInlineError {
    Malformed,
    Limit,
    UnknownDeclaration(Name),
    /// The pin's "This attribute does not support this kind of declaration": not a definition,
    /// or a definition in a mutual group.
    NotADefinition(Name),
    Duplicate(Name),
}

impl std::fmt::Display for MacroInlineError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed => f.write_str("malformed native macro_inline journal"),
            Self::Limit => f.write_str("native macro_inline journal resource limit"),
            Self::UnknownDeclaration(name) => write!(
                f,
                "a macro_inline tag names {}, which is not admitted",
                name.to_display_string()
            ),
            Self::NotADefinition(name) => write!(
                f,
                "a macro_inline tag names {}, which is not a non-mutual definition",
                name.to_display_string()
            ),
            Self::Duplicate(name) => write!(
                f,
                "{} is tagged macro_inline twice",
                name.to_display_string()
            ),
        }
    }
}
impl std::error::Error for MacroInlineError {}

fn codec(error: InstanceRegistryError) -> MacroInlineError {
    match error {
        InstanceRegistryError::Limit => MacroInlineError::Limit,
        _ => MacroInlineError::Malformed,
    }
}

/// The native journal's extension name.
pub fn journal_name() -> Name {
    Kind::MacroInline.journal_name()
}

/// The declaration that `row` makes the choice for, if `journal` is one of these. The compiler
/// asks for the choice of a constant that occurs in checked code.
pub fn row_subject(journal: &Name, row: &ExtensionEntry) -> Option<Name> {
    let kind = Kind::ALL
        .into_iter()
        .find(|kind| kind.journal_name() == *journal)?;
    journal_memo::subject(row, kind.magic())
}

/// Replay only one of the exact native inlining journals.
pub fn supports(candidate: &ExtensionDescriptor) -> bool {
    Kind::ALL.iter().any(|kind| *candidate == kind.descriptor())
}

/// Record the final choice against the checked declaration.
pub fn register_kind(
    env: &Environment,
    name: &Name,
    kind: Kind,
) -> Result<Environment, MacroInlineError> {
    if name.is_anonymous() {
        return Err(MacroInlineError::Malformed);
    }
    kind.check(env, name)?;
    append(env, name, kind)
}

/// An unexposed public definition is an axiom in the public world. Only
/// ordinary hints may cross this boundary. Bind the exact prefix of this journal
/// to its checked implementation without making the private body reducible.
pub fn register_projected(
    public: &Environment,
    complete: &Environment,
    name: &Name,
    kind: Kind,
) -> Result<Environment, MacroInlineError> {
    use fln_env::constants::DefinitionSafety;
    let invalid = || MacroInlineError::NotADefinition(name.clone());
    let Some(ConstantInfo::Axiom(signature)) = public.find(name) else {
        return Err(invalid());
    };
    if kind == Kind::MacroInline {
        return Err(invalid());
    }
    let (base, is_unsafe) = match complete.find(name) {
        Some(ConstantInfo::Defn(d)) if d.safety != DefinitionSafety::Partial => {
            (&d.base, d.safety == DefinitionSafety::Unsafe)
        }
        Some(ConstantInfo::Opaque(d)) => (&d.base, d.is_unsafe),
        _ => return Err(invalid()),
    };
    if signature.base != *base || signature.is_unsafe != is_unsafe {
        return Err(invalid());
    }
    let tagged = append(public, name, kind)?;
    Ok(tagged.with_journal_validated_in(&kind.journal_name(), complete))
}

fn append(env: &Environment, name: &Name, kind: Kind) -> Result<Environment, MacroInlineError> {
    let mut payload = kind.magic().to_vec();
    write_name(name, &mut payload).map_err(codec)?;
    if payload.len() > MAX_ENTRY_BYTES {
        return Err(MacroInlineError::Limit);
    }
    let desc = kind.descriptor();
    let journal = desc.name.clone();
    let env = match env.extension(&journal) {
        Some(state) if state.descriptor != desc => return Err(MacroInlineError::Malformed),
        Some(state) if state.len() >= MAX_ROWS => return Err(MacroInlineError::Limit),
        Some(_) => env.clone(),
        None => env
            .register_extension(desc)
            .map_err(|_| MacroInlineError::Malformed)?,
    };
    env.push_extension_entry(&journal, payload)
        .map_err(|_| MacroInlineError::Malformed)
}

thread_local! {
    static NAMES: Memos<std::sync::Arc<BTreeSet<Name>>, 5> =
        const { [const { std::cell::RefCell::new(JournalMemo::new()) }; 5] };
}

/// What this thread has kept, for the threads that call the result ([`crate::warm`]).
pub(crate) fn hand_over() -> crate::warm::Installer {
    journal_memo::hand_over(&NAMES)
}

fn kind_slot(kind: Kind) -> usize {
    match kind {
        Kind::MacroInline => 0,
        Kind::AlwaysInline => 1,
        Kind::Inline => 2,
        Kind::NoInline => 3,
        Kind::InlineIfReduce => 4,
    }
}

/// Read a single kind without granting the other kinds macro semantics,
/// reusing the validated `Arc<BTreeSet<Name>>` across monotone extensions.
pub fn read_kind_arc(
    env: &Environment,
    kind: Kind,
) -> Result<std::sync::Arc<BTreeSet<Name>>, MacroInlineError> {
    NAMES.with(|memos| {
        let journal = kind.descriptor().name;
        journal_memo::read(&memos[kind_slot(kind)], env, &[&journal], || {
            let (names, hidden) = read_names(env, kind)?;
            Ok((std::sync::Arc::new(names), hidden))
        })
    })
}

/// The visible names that the journal of `kind` records, and the others.
fn read_names(
    env: &Environment,
    kind: Kind,
) -> Result<(BTreeSet<Name>, BTreeSet<Name>), MacroInlineError> {
    let desc = kind.descriptor();
    let Some(extension) = env.extension(&desc.name) else {
        return Ok(Default::default());
    };
    if extension.descriptor != desc {
        return Err(MacroInlineError::Malformed);
    }
    if extension.len() > MAX_ROWS {
        return Err(MacroInlineError::Limit);
    }
    let mut names = BTreeSet::new();
    for (entry, validation) in env.metadata_validation_entries(&desc.name) {
        if entry.payload.len() > MAX_ENTRY_BYTES {
            return Err(MacroInlineError::Limit);
        }
        let mut bytes = entry
            .payload
            .strip_prefix(kind.magic())
            .ok_or(MacroInlineError::Malformed)?;
        let name = read_name(&mut bytes).map_err(codec)?;
        if !bytes.is_empty() {
            return Err(MacroInlineError::Malformed);
        }
        kind.check(validation, &name)?;
        if !names.insert(name.clone()) {
            return Err(MacroInlineError::Duplicate(name));
        }
    }
    let mut hidden_names = BTreeSet::new();
    names.retain(|name| {
        let visible = env.contains(name);
        if !visible {
            hidden_names.insert(name.clone());
        }
        visible
    });
    Ok((names, hidden_names))
}

/// Read a single kind without granting the other kinds macro semantics.
pub fn read_kind(env: &Environment, kind: Kind) -> Result<BTreeSet<Name>, MacroInlineError> {
    read_kind_arc(env, kind).map(|arc| (*arc).clone())
}

/// Tag one admitted definition `@[macro_inline]`.
pub fn register(env: &Environment, name: &Name) -> Result<Environment, MacroInlineError> {
    register_kind(env, name, Kind::MacroInline)
}

/// Tag one admitted definition or opaque `@[always_inline]`.
pub fn register_always_inline(
    env: &Environment,
    name: &Name,
) -> Result<Environment, MacroInlineError> {
    register_kind(env, name, Kind::AlwaysInline)
}

/// Tag one admitted definition or opaque `@[inline]`.
pub fn register_inline(env: &Environment, name: &Name) -> Result<Environment, MacroInlineError> {
    register_kind(env, name, Kind::Inline)
}

/// Every tagged definition. A name the environment does not hold as a non-mutual definition,
/// or one tagged twice, is refused, never kept or dropped quietly.
pub fn read(env: &Environment) -> Result<BTreeSet<Name>, MacroInlineError> {
    read_kind(env, Kind::MacroInline)
}

/// Every `@[always_inline]` tagged definition or opaque.
pub fn read_always_inline(env: &Environment) -> Result<BTreeSet<Name>, MacroInlineError> {
    read_kind(env, Kind::AlwaysInline)
}

/// Every `@[inline]` tagged definition or opaque.
pub fn read_inline(env: &Environment) -> Result<BTreeSet<Name>, MacroInlineError> {
    read_kind(env, Kind::Inline)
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

    fn environment() -> Environment {
        let sort = Expr::sort(Level::one());
        let env = Environment::new()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("T"),
                    level_params: Vec::new(),
                    type_: sort.clone(),
                },
                is_unsafe: false,
            }))
            .unwrap();
        let definition = |name: &str, all: Vec<Name>| {
            ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: n(name),
                    level_params: Vec::new(),
                    type_: sort.clone(),
                },
                value: Expr::const_(n("T"), Vec::new()),
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all,
            })
        };
        env.add_decl(definition("d", vec![n("d")]))
            .unwrap()
            .add_decl(definition("m", vec![n("m"), n("other")]))
            .unwrap()
    }

    #[test]
    fn projected_hints_bind_only_checked_matching_interfaces() {
        let complete = environment();
        let name = n("d");
        let public = |is_unsafe, type_| {
            Environment::new()
                .add_decl(ConstantInfo::Axiom(AxiomVal {
                    base: ConstantVal {
                        name: name.clone(),
                        level_params: Vec::new(),
                        type_,
                    },
                    is_unsafe,
                }))
                .unwrap()
        };
        let ty = Expr::sort(Level::one());
        let signature = public(false, ty.clone());
        let wrong_type = public(false, Expr::sort(Level::zero()));
        let wrong_safety = public(true, ty);
        for kind in Kind::ALL {
            assert!(register_kind(&signature, &name, kind).is_err());
            assert!(register_projected(&wrong_type, &complete, &name, kind).is_err());
            assert!(register_projected(&wrong_safety, &complete, &name, kind).is_err());
            assert!(register_projected(&signature, &signature, &name, kind).is_err());
            let projected = register_projected(&signature, &complete, &name, kind);
            if kind == Kind::MacroInline {
                assert!(projected.is_err());
                continue;
            }
            let projected = projected.unwrap();
            assert_eq!(projected.find(&name), signature.find(&name));
            assert!(!projected.contains(&n("m")));
            assert_eq!(
                read_kind(&projected, kind).unwrap(),
                BTreeSet::from([name.clone()])
            );
            assert!(read(&projected).unwrap().is_empty());
            let rows = export::registrations(&Environment::new(), &projected, kind, usize::MAX)
                .unwrap()
                .unwrap();
            assert_eq!(rows.declarations, std::slice::from_ref(&name));
        }
    }

    #[test]
    fn tags_are_admitted_non_mutual_definitions_recorded_once() {
        let env = environment();
        assert!(read(&env).unwrap().is_empty());
        let env = register(&env, &n("d")).unwrap();
        assert_eq!(read(&env).unwrap(), BTreeSet::from([n("d")]));
        assert_eq!(
            register(&env, &n("missing")),
            Err(MacroInlineError::UnknownDeclaration(n("missing")))
        );
        assert_eq!(
            register(&env, &n("T")),
            Err(MacroInlineError::NotADefinition(n("T")))
        );
        assert_eq!(
            register(&env, &n("m")),
            Err(MacroInlineError::NotADefinition(n("m")))
        );
        let twice = register(&env, &n("d")).unwrap();
        assert_eq!(read(&twice), Err(MacroInlineError::Duplicate(n("d"))));
    }

    #[test]
    fn a_foreign_or_malformed_journal_is_refused_not_read_as_empty() {
        let env = register(&environment(), &n("d")).unwrap();
        let broken = env
            .push_extension_entry(&journal_name(), b"broken".to_vec())
            .unwrap();
        assert_eq!(read(&broken), Err(MacroInlineError::Malformed));
        let mut forged = Kind::MacroInline.magic().to_vec();
        write_name(&n("T"), &mut forged).unwrap();
        let forged = env.push_extension_entry(&journal_name(), forged).unwrap();
        assert_eq!(read(&forged), Err(MacroInlineError::NotADefinition(n("T"))));
    }

    #[test]
    fn always_inline_tags_admitted_definitions_including_mutual_and_refuses_axioms_or_duplicates() {
        let env = environment();
        assert!(read_always_inline(&env).unwrap().is_empty());
        let env = register_always_inline(&env, &n("d")).unwrap();
        let env = register_always_inline(&env, &n("m")).unwrap();
        assert_eq!(
            read_always_inline(&env).unwrap(),
            BTreeSet::from([n("d"), n("m")])
        );
        assert!(read(&env).unwrap().is_empty());
        assert_eq!(
            register_always_inline(&env, &n("T")),
            Err(MacroInlineError::NotADefinition(n("T")))
        );
        assert_eq!(
            register_always_inline(&env, &n("missing")),
            Err(MacroInlineError::UnknownDeclaration(n("missing")))
        );
        let twice = register_always_inline(&env, &n("d")).unwrap();
        assert_eq!(
            read_always_inline(&twice),
            Err(MacroInlineError::Duplicate(n("d")))
        );
    }

    #[test]
    fn inline_tags_admitted_definitions_including_mutual_and_refuses_axioms_or_duplicates() {
        let env = environment();
        assert!(read_inline(&env).unwrap().is_empty());
        let env = register_inline(&env, &n("d")).unwrap();
        let env = register_inline(&env, &n("m")).unwrap();
        assert_eq!(read_inline(&env).unwrap(), BTreeSet::from([n("d"), n("m")]));
        assert!(read(&env).unwrap().is_empty());
        assert!(read_always_inline(&env).unwrap().is_empty());
        assert_eq!(
            register_inline(&env, &n("T")),
            Err(MacroInlineError::NotADefinition(n("T")))
        );
        assert_eq!(
            register_inline(&env, &n("missing")),
            Err(MacroInlineError::UnknownDeclaration(n("missing")))
        );
        let twice = register_inline(&env, &n("d")).unwrap();
        assert_eq!(
            read_inline(&twice),
            Err(MacroInlineError::Duplicate(n("d")))
        );
    }
}
