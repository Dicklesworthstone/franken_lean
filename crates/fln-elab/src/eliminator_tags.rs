//! The pin's `Lean.Elab.Term.elabAsElim` and `Lean.sparseCasesOnExt` tags.
//!
//! These are separate from `Lean.auxRecExt`: an ordinary tagged theorem or
//! definition receives dependent application elaboration, not the auxiliary
//! recursor's reduction or compiler privileges. The sparse tag preserves the
//! identity of admitted generated cases eliminators; it does not assert that
//! the native compiler implements the pin's sparse-cases optimization.
//!
//! Generators register only after normal admission. Importers additionally
//! establish module ownership. Every journal read validates against the exact
//! checked metadata context, then projects the names visible in this world.
use crate::instances::{InstanceRegistryError, read_name, write_name};
use fln_core::{expr::Expr, name::Name};
use fln_env::constants::ConstantInfo;
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, ExtensionEntry, MergeSemantics, PayloadProvenance,
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

#[cfg(test)]
mod tests;
mod validation;

pub const MAX_ROWS: usize = 65_536;
const MAX_NAMES: usize = 1 << 20;
const MAX_ENTRY_BYTES: usize = 16 << 20;
const MAX_VALIDATION_STEPS: usize = 1_000_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TagKind {
    ElabAsElim,
    SparseCasesOn,
}

impl TagKind {
    fn component(self) -> &'static str {
        match self {
            Self::ElabAsElim => "elabAsElim",
            Self::SparseCasesOn => "sparseCasesOn",
        }
    }

    fn magic(self) -> &'static [u8] {
        match self {
            Self::ElabAsElim => b"FLNELABELIM\x01",
            Self::SparseCasesOn => b"FLNSPARSECASE\x01",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EliminatorTagError {
    Malformed,
    Limit,
    UnknownDeclaration(Name),
    NotDefinition(Name),
    InvalidEliminator(Name),
    /// A retained type needs normalization outside the bounded native header
    /// reader, or a later opacity policy hides its registration-time telescope.
    UnsupportedEliminator(Name),
    Duplicate(Name),
}

impl std::fmt::Display for EliminatorTagError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed => f.write_str("malformed native eliminator-tag journal"),
            Self::Limit => f.write_str("native eliminator-tag journal resource limit"),
            Self::UnknownDeclaration(name) => write!(
                f,
                "an eliminator tag names {}, which is not admitted",
                name.to_display_string()
            ),
            Self::NotDefinition(name) => write!(
                f,
                "a generated sparse cases tag requires an admitted definition: {}",
                name.to_display_string()
            ),
            Self::InvalidEliminator(name) => write!(
                f,
                "invalid elab_as_elim telescope for {}",
                name.to_display_string()
            ),
            Self::UnsupportedEliminator(name) => write!(
                f,
                "unsupported elab_as_elim type normalization for {}",
                name.to_display_string()
            ),
            Self::Duplicate(name) => write!(
                f,
                "{} occurs twice in an eliminator-tag journal",
                name.to_display_string()
            ),
        }
    }
}
impl std::error::Error for EliminatorTagError {}

fn codec(error: InstanceRegistryError) -> EliminatorTagError {
    match error {
        InstanceRegistryError::Limit => EliminatorTagError::Limit,
        _ => EliminatorTagError::Malformed,
    }
}

pub fn journal_name(kind: TagKind) -> Name {
    Name::from_components(["FrankenLean", kind.component(), "v1"])
}

fn descriptor(kind: TagKind) -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: journal_name(kind),
        merge: MergeSemantics::AppendOrdered,
        checkpoint: CheckpointSemantics::FullJournal,
        provenance: PayloadProvenance::Understood,
    }
}

pub fn supports(kind: TagKind, candidate: &ExtensionDescriptor) -> bool {
    *candidate == descriptor(kind)
}

/// The declaration that `row` tags with `@[elab_as_elim]`, if `journal` records these tags and it
/// tags no other. An application asks for the tag of its function once it has looked that up.
pub fn row_subject(journal: &Name, row: &ExtensionEntry) -> Option<Name> {
    let kind = TagKind::ElabAsElim;
    (*journal == journal_name(kind))
        .then(|| crate::journal_memo::only_subject(row, kind.magic()))
        .flatten()
}

fn validate(
    env: &Environment,
    kind: TagKind,
    name: &Name,
    remaining: &mut usize,
) -> Result<Expr, EliminatorTagError> {
    if name.is_anonymous() {
        return Err(EliminatorTagError::Malformed);
    }
    // Neither tag says anything about the value, which may be a large term.
    let statement = env
        .statement(name)
        .ok_or_else(|| EliminatorTagError::UnknownDeclaration(name.clone()))?;
    match kind {
        TagKind::ElabAsElim => validation::eliminator_type(env, statement, remaining),
        TagKind::SparseCasesOn if env.is_defn(name) == Some(true) => Ok(statement.type_.clone()),
        TagKind::SparseCasesOn => Err(EliminatorTagError::NotDefinition(name.clone())),
    }
}

/// Append one checked module's names. Ownership is checked by the importer;
/// this layer checks membership and the selected tag's supported semantics.
/// Repeated names within a batch fail now; cross-batch repeats fail on read,
/// without repeatedly traversing all earlier modules during import.
pub fn register_module(
    env: &Environment,
    kind: TagKind,
    names: &[Name],
) -> Result<Environment, EliminatorTagError> {
    if names.is_empty() {
        return Ok(env.clone());
    }
    if names.len() > MAX_NAMES {
        return Err(EliminatorTagError::Limit);
    }
    let mut remaining = MAX_VALIDATION_STEPS;
    let mut seen = BTreeSet::new();
    let mut payload = kind.magic().to_vec();
    payload.extend(
        u32::try_from(names.len())
            .map_err(|_| EliminatorTagError::Limit)?
            .to_le_bytes(),
    );
    for name in names {
        if !seen.insert(name) {
            return Err(EliminatorTagError::Duplicate(name.clone()));
        }
        validate(env, kind, name, &mut remaining)?;
        write_name(name, &mut payload).map_err(codec)?;
        if payload.len() > MAX_ENTRY_BYTES {
            return Err(EliminatorTagError::Limit);
        }
    }
    let env = match env.extension(&journal_name(kind)) {
        Some(state) if !supports(kind, &state.descriptor) => {
            return Err(EliminatorTagError::Malformed);
        }
        Some(state) if state.len() >= MAX_ROWS => return Err(EliminatorTagError::Limit),
        Some(_) => env.clone(),
        None => env
            .register_extension(descriptor(kind))
            .map_err(|_| EliminatorTagError::Malformed)?,
    };
    env.push_extension_entry(&journal_name(kind), payload)
        .map_err(|_| EliminatorTagError::Malformed)
}

/// Register one source declaration with `@[elab_as_elim]`.
/// Validates the existing journal and target telescope; an already-tagged
/// declaration is idempotent, matching the pin's `TagAttribute`.
pub fn register_source_elab_as_elim(
    env: &Environment,
    name: &Name,
) -> Result<Environment, EliminatorTagError> {
    let existing = read(env, TagKind::ElabAsElim)?;
    let mut remaining = MAX_VALIDATION_STEPS;
    validate(env, TagKind::ElabAsElim, name, &mut remaining)?;
    if existing.contains(name) {
        return Ok(env.clone());
    }
    register_module(env, TagKind::ElabAsElim, std::slice::from_ref(name))
}

/// Install both tags for a batch of admitted per-constructor `.elim`
/// definitions. A failure in either journal leaves the caller's world intact.
/// The family-level `ctorElim` and `ctorElimType` are deliberately not tagged.
pub fn register_generated(
    env: &Environment,
    names: &[Name],
) -> Result<Environment, EliminatorTagError> {
    let staged = register_module(env, TagKind::SparseCasesOn, names)?;
    register_module(&staged, TagKind::ElabAsElim, names)
}

fn read_types_with_hidden(
    env: &Environment,
    kind: TagKind,
) -> Result<(BTreeMap<Name, Expr>, BTreeSet<Name>), EliminatorTagError> {
    let Some(extension) = env.extension(&journal_name(kind)) else {
        return Ok((BTreeMap::new(), BTreeSet::new()));
    };
    if !supports(kind, &extension.descriptor) {
        return Err(EliminatorTagError::Malformed);
    }
    if extension.len() > MAX_ROWS {
        return Err(EliminatorTagError::Limit);
    }
    let mut remaining = MAX_VALIDATION_STEPS;
    let mut names = BTreeMap::new();
    for (entry, validation) in env.metadata_validation_entries(&journal_name(kind)) {
        if entry.payload.len() > MAX_ENTRY_BYTES {
            return Err(EliminatorTagError::Limit);
        }
        let mut bytes = entry
            .payload
            .strip_prefix(kind.magic())
            .ok_or(EliminatorTagError::Malformed)?;
        if bytes.len() < 4 {
            return Err(EliminatorTagError::Malformed);
        }
        let (count, rest) = bytes.split_at(4);
        let count = u32::from_le_bytes(
            count
                .try_into()
                .map_err(|_| EliminatorTagError::Malformed)?,
        );
        let count = usize::try_from(count).map_err(|_| EliminatorTagError::Limit)?;
        if count == 0 {
            return Err(EliminatorTagError::Malformed);
        }
        if names.len().saturating_add(count) > MAX_NAMES {
            return Err(EliminatorTagError::Limit);
        }
        bytes = rest;
        for _ in 0..count {
            let name = read_name(&mut bytes).map_err(codec)?;
            let type_ = validate(validation, kind, &name, &mut remaining)?;
            if names.insert(name.clone(), type_).is_some() {
                return Err(EliminatorTagError::Duplicate(name));
            }
        }
        if !bytes.is_empty() {
            return Err(EliminatorTagError::Malformed);
        }
    }
    let mut hidden_names = BTreeSet::new();
    names.retain(|name, _| {
        if env.contains(name) {
            true
        } else {
            hidden_names.insert(name.clone());
            false
        }
    });
    Ok((names, hidden_names))
}

#[derive(Clone)]
struct CachedElimTags {
    /// Where the set was read, and where it was used last.
    base: Environment,
    last: Environment,
    hidden_names: BTreeSet<Name>,
    names: Arc<BTreeSet<Name>>,
}

thread_local! {
    /// The sets of each kind, the one used last at the end. A `module` file has two worlds.
    static SHARED_ELIM_TAGS: std::cell::RefCell<[Vec<CachedElimTags>; 2]> =
        const { std::cell::RefCell::new([Vec::new(), Vec::new()]) };
}

/// What this thread has kept, for the threads that call the result ([`crate::warm`]).
pub(crate) fn hand_over() -> crate::warm::Installer {
    let kept = SHARED_ELIM_TAGS.with_borrow(Clone::clone);
    Box::new(move || SHARED_ELIM_TAGS.set(kept.clone()))
}

/// How many sets of a kind are kept.
const KEPT: usize = crate::journal_memo::KEPT;

/// Whether a constant of this name stops the type of an eliminator from unfolding as it did.
pub fn is_smart_unfolding(name: &Name) -> bool {
    matches!(name.leaf_view(), fln_core::name::LeafView::Str("_sunfold"))
}

pub fn read_arc(
    env: &Environment,
    kind: TagKind,
) -> Result<Arc<BTreeSet<Name>>, EliminatorTagError> {
    let slot = match kind {
        TagKind::ElabAsElim => 0usize,
        TagKind::SparseCasesOn => 1usize,
    };
    let tag_journal = journal_name(kind);
    let holds_from = |earlier: &Environment, hidden_names: &BTreeSet<Name>| {
        if earlier.has_same_snapshot(env) {
            return true;
        }
        let journals_preserved = match kind {
            TagKind::SparseCasesOn => env.preserves_extensions_from(earlier, &[&tag_journal]),
            TagKind::ElabAsElim => {
                let red = crate::reducibility::extension_name();
                let [inst, imp] = crate::instances::InstanceRegistry::journal_names();
                // Of the new constants only one with this last component matters, and only if it
                // belongs to a constant that was there: the types of the eliminators mention no
                // later one. An environment that is asked for all of them records that every
                // constant matters, which would make any later theorem spoil what is prepared
                // here. So a copy is asked, and whoever relies on the record watches for this
                // one name (`fln::look_ahead`).
                let (asked, _) = env.observed();
                let (known, _) = earlier.observed();
                let is_later = |name: Option<&Name>| name.is_some_and(|name| !known.contains(name));
                // Nor does the status matter that every definition gives itself.
                (env.preserves_extensions_from(earlier, &[&red])
                    || crate::reducibility::only_new_declarations_since(env, &known, &red))
                    && env.preserves_extensions_from(earlier, &[&tag_journal, &inst, &imp])
                    && asked.constants_added_since(earlier).all(|(added, _)| {
                        !is_smart_unfolding(added) || is_later(added.parent_ref())
                    })
            }
        };
        journals_preserved && env.hidden_names_still_absent(earlier, hidden_names)
    };
    let holds = |entry: &CachedElimTags| {
        holds_from(&entry.last, &entry.hidden_names) || holds_from(&entry.base, &entry.hidden_names)
    };
    let hit = SHARED_ELIM_TAGS.with_borrow_mut(|kept| {
        let kept = &mut kept[slot];
        let at = kept.iter().rposition(holds)?;
        kept[at..].rotate_left(1);
        let entry = kept.last_mut()?;
        entry.last = env.clone();
        Some(Arc::clone(&entry.names))
    });
    if let Some(names) = hit {
        return Ok(names);
    }
    let (raw, hidden_names) = read_types_with_hidden(env, kind)?;
    let names = Arc::new(raw.into_keys().collect());
    SHARED_ELIM_TAGS.with_borrow_mut(|kept| {
        let kept = &mut kept[slot];
        if kept.len() == KEPT {
            let given_up = crate::journal_memo::to_give_up(kept.iter().map(|kept| &kept.base));
            kept.remove(given_up);
        }
        kept.push(CachedElimTags {
            base: env.clone(),
            last: env.clone(),
            hidden_names,
            names: Arc::clone(&names),
        });
    });
    Ok(names)
}

pub fn read(env: &Environment, kind: TagKind) -> Result<BTreeSet<Name>, EliminatorTagError> {
    read_arc(env, kind).map(|names| (*names).clone())
}

/// Exact environment identity binds both the checked declarations and their
/// effective reducibility/metadata contexts. Equal counts or a tag digest do
/// not identify speculative sibling worlds. Errors are never cached.
#[derive(Clone, Default)]
pub(crate) struct ElabAsElimCache {
    last: std::cell::RefCell<Option<(Environment, Arc<BTreeSet<Name>>)>>,
    types: std::cell::RefCell<Arc<BTreeMap<Name, Expr>>>,
}

impl ElabAsElimCache {
    pub(crate) fn declared_type(
        &self,
        env: &Environment,
        name: &Name,
    ) -> Result<Option<Expr>, EliminatorTagError> {
        let unchanged = self
            .last
            .borrow()
            .as_ref()
            .is_some_and(|(cached, _)| cached.has_same_snapshot(env));
        if !unchanged {
            let names = read_arc(env, TagKind::ElabAsElim)?;
            *self.last.borrow_mut() = Some((env.clone(), names));
            *self.types.borrow_mut() = Arc::default();
        }
        if !self
            .last
            .borrow()
            .as_ref()
            .is_some_and(|(_, names)| names.contains(name))
        {
            return Ok(None);
        }
        if let Some(type_) = self.types.borrow().get(name) {
            return Ok(Some(type_.clone()));
        }
        // Metadata membership can validate using retained hidden definitions.
        // Actual type normalization may use only this visible environment.
        let mut remaining = MAX_VALIDATION_STEPS;
        let type_ = validate(env, TagKind::ElabAsElim, name, &mut remaining)?;
        Arc::make_mut(&mut self.types.borrow_mut()).insert(name.clone(), type_.clone());
        Ok(Some(type_))
    }
}
