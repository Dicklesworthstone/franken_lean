//! Reducibility status: the pin's `reducibilityCore` extension (vendored
//! `src/Lean/ReducibilityAttrs.lean`). A definition's status decides which
//! transparency modes may unfold it. At `instances` transparency the pin unfolds
//! `reducible` and `instanceReducible` definitions. `implicitReducible` requires
//! at least `implicit` (Lean/Meta/GetUnfoldableConst.lean, Lean 4.36).
//!
//! Statuses are activated from imported modules like the instance journals. They
//! grant no declaration authority: a status names only a declaration the
//! environment already holds, and only changes what elaboration may unfold, never
//! what the kernel accepts.
use crate::instances::{InstanceRegistryError, read_name, write_name};
use crate::journal_memo::to_give_up;
use crate::ordered::OrdSet;
use crate::shared_table::SharedTable;
use fln_core::name::Name;
use fln_env::environment::{Environment, MetadataValidationPrefix};
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, ExtensionEntry, MergeSemantics, PayloadProvenance,
};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

pub mod export;

const MAGIC: &[u8] = b"FLNREDUC\x01";
// Version 1 records explicit attributes. Version 2 records only a known
// semireducible default, which must not invent a `reducibilityCore` entry.
const DEFAULT_MAGIC: &[u8] = b"FLNREDUC\x02";
const MAX_ROWS: usize = 1 << 20;
const MAX_ENTRY_BYTES: usize = 65_536;

/// The pin's `ReducibilityStatus`, in its declaration order.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Reducibility {
    Reducible,
    Semireducible,
    Irreducible,
    ImplicitReducible,
    InstanceReducible,
}

impl Reducibility {
    fn tag(self) -> u8 {
        match self {
            Self::Reducible => 0,
            Self::Semireducible => 1,
            Self::Irreducible => 2,
            Self::ImplicitReducible => 3,
            Self::InstanceReducible => 4,
        }
    }
    fn from_tag(tag: u8) -> Option<Self> {
        Some(match tag {
            0 => Self::Reducible,
            1 => Self::Semireducible,
            2 => Self::Irreducible,
            3 => Self::ImplicitReducible,
            4 => Self::InstanceReducible,
            _ => return None,
        })
    }
    /// Whether the pin's `instances` transparency may unfold a definition with
    /// this status.
    pub fn unfolds_at_instances(self) -> bool {
        matches!(self, Self::Reducible | Self::InstanceReducible)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReducibilityError {
    Malformed,
    Limit,
    UnknownDeclaration(Name),
    /// The instance registry the native-instance default reads could not be read.
    Instances(InstanceRegistryError),
}

impl std::fmt::Display for ReducibilityError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed => f.write_str("malformed native reducibility journal"),
            Self::Limit => f.write_str("native reducibility journal resource limit"),
            Self::UnknownDeclaration(name) => write!(
                f,
                "a reducibility status names {}, which is not admitted",
                name.to_display_string()
            ),
            Self::Instances(error) => write!(f, "{error}"),
        }
    }
}
impl std::error::Error for ReducibilityError {}

fn codec(error: InstanceRegistryError) -> ReducibilityError {
    match error {
        InstanceRegistryError::Limit => ReducibilityError::Limit,
        _ => ReducibilityError::Malformed,
    }
}

pub(crate) fn extension_name() -> Name {
    Name::from_components(["FrankenLean", "sourceReducibility", "v1"])
}
fn descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: extension_name(),
        merge: MergeSemantics::AppendOrdered,
        checkpoint: CheckpointSemantics::FullJournal,
        provenance: PayloadProvenance::Understood,
    }
}

/// The journal's content identity, if it exists: what a reader keyed on it can
/// cache.
pub fn journal_digest(env: &Environment) -> Option<[u8; 32]> {
    env.extension(&extension_name())
        .map(|extension| extension.content_digest().0)
}

/// The declaration that `row` gives the status of, if `journal` is the one that records statuses.
/// A [`ReducibilityTable`] is only ever asked for the status of a name.
pub fn row_subject(journal: &Name, row: &ExtensionEntry) -> Option<Name> {
    if *journal != extension_name() {
        return None;
    }
    read_entry(&row.payload).ok().map(|(name, _)| name)
}

/// Whether `journal` is the one that records statuses, and every status recorded since `earlier`
/// is of a declaration `earlier` does not have. A [`ReducibilityTable`] is only ever asked for the
/// status of a name, so whoever asked it about the constants of `earlier` gets the same answers.
pub fn only_new_declarations_since(
    env: &Environment,
    earlier: &Environment,
    journal: &Name,
) -> bool {
    if *journal != extension_name() {
        return false;
    }
    let (Some(now), Some(then)) = (env.extension(journal), earlier.extension(journal)) else {
        return false;
    };
    now.shares_structural_prefix(then)
        && now
            .entries_from(then.len())
            .all(|entry| read_entry(&entry.payload).is_ok_and(|(name, _)| !earlier.contains(&name)))
}

/// Record `declaration`'s status. The declaration must be admitted. A later
/// entry for the same declaration replaces an earlier one, as the pin's
/// `NameMap.insert` does; appending never re-reads the journal.
pub fn register(
    env: &Environment,
    declaration: &Name,
    status: Reducibility,
) -> Result<Environment, ReducibilityError> {
    register_entry(env, declaration, Some(status))
}

/// Record the semireducible default independently of an explicit attribute.
/// This prevents fallback to a definition's kernel hints without exporting an
/// attribute the source never set. Explicit statuses take precedence, even if
/// this default is recorded after them.
pub fn register_default(
    env: &Environment,
    declaration: &Name,
) -> Result<Environment, ReducibilityError> {
    register_entry(env, declaration, None)
}

fn register_entry(
    env: &Environment,
    declaration: &Name,
    status: Option<Reducibility>,
) -> Result<Environment, ReducibilityError> {
    if !env.contains(declaration) {
        return Err(ReducibilityError::UnknownDeclaration(declaration.clone()));
    }
    let prefix = if status.is_some() {
        MAGIC
    } else {
        DEFAULT_MAGIC
    };
    let mut payload = prefix.to_vec();
    write_name(declaration, &mut payload).map_err(codec)?;
    if let Some(status) = status {
        payload.push(status.tag());
    }
    if payload.len() > MAX_ENTRY_BYTES {
        return Err(ReducibilityError::Limit);
    }
    let env = if env.extension(&extension_name()).is_none() {
        env.register_extension(descriptor())
            .map_err(|_| ReducibilityError::Malformed)?
    } else {
        env.clone()
    };
    if env
        .extension(&extension_name())
        .is_some_and(|state| state.len() >= MAX_ROWS)
    {
        return Err(ReducibilityError::Limit);
    }
    env.push_extension_entry(&extension_name(), payload)
        .map_err(|_| ReducibilityError::Malformed)
}

/// Keep existing explicit-status payloads readable. A default has a distinct
/// version and no status tag; trailing bytes and unknown legacy tags are errors.
fn read_entry(payload: &[u8]) -> Result<(Name, Option<Reducibility>), ReducibilityError> {
    if payload.len() > MAX_ENTRY_BYTES {
        return Err(ReducibilityError::Limit);
    }
    let (mut bytes, default) = if let Some(bytes) = payload.strip_prefix(MAGIC) {
        (bytes, false)
    } else if let Some(bytes) = payload.strip_prefix(DEFAULT_MAGIC) {
        (bytes, true)
    } else {
        return Err(ReducibilityError::Malformed);
    };
    let declaration = read_name(&mut bytes).map_err(codec)?;
    if default {
        if !bytes.is_empty() {
            return Err(ReducibilityError::Malformed);
        }
        Ok((declaration, None))
    } else {
        let [tag] = bytes else {
            return Err(ReducibilityError::Malformed);
        };
        let status = Reducibility::from_tag(*tag).ok_or(ReducibilityError::Malformed)?;
        Ok((declaration, Some(status)))
    }
}

/// Lexical transparency overrides. They live in a source scope, never in the
/// admitted environment's journal or a module's exported extension suffix.
/// An elaboration receives a temporary environment with these statuses, so
/// unification, instance selection and simplification read one coherent table.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LocalReducibility {
    statuses: BTreeMap<Name, Reducibility>,
}

impl LocalReducibility {
    const MAX_DECLARATIONS: usize = 4096;

    /// Stage one already resolved definition. Validation of the requested
    /// transition belongs to the source attribute handler; this boundary also
    /// validates embedders' names, declaration kinds and retained-state bounds.
    pub fn with_status(
        &self,
        env: &Environment,
        declaration: &Name,
        status: Reducibility,
    ) -> Result<Self, ReducibilityError> {
        match env.find(declaration) {
            Some(fln_env::constants::ConstantInfo::Defn(_)) => {}
            Some(_) => return Err(ReducibilityError::Malformed),
            None => return Err(ReducibilityError::UnknownDeclaration(declaration.clone())),
        }
        if !self.statuses.contains_key(declaration) && self.statuses.len() >= Self::MAX_DECLARATIONS
        {
            return Err(ReducibilityError::Limit);
        }
        // Use the persistent codec's exact name and payload limits, without
        // publishing the validation snapshot.
        register(env, declaration, status)?;
        let mut next = self.clone();
        next.statuses.insert(declaration.clone(), status);
        Ok(next)
    }

    /// The subset meaningful in a public module world. Private declarations
    /// and opaque public interfaces have no unfoldable body in that world.
    pub fn visible_in(&self, env: &Environment) -> Self {
        Self {
            statuses: self
                .statuses
                .iter()
                .filter(|(name, _)| {
                    matches!(
                        env.find(name),
                        Some(fln_env::constants::ConstantInfo::Defn(_))
                    )
                })
                .map(|(name, status)| (name.clone(), *status))
                .collect(),
        }
    }

    /// Apply this scope only to an elaboration snapshot. The caller retains
    /// its original environment for admission and publication. Reapplying the
    /// same scope to a child context does not grow the temporary journal.
    pub fn environment(&self, env: &Environment) -> Result<Environment, ReducibilityError> {
        if self.statuses.is_empty() {
            return Ok(env.clone());
        }
        let current = table(env)?;
        let mut next = env.clone();
        for (name, status) in &self.statuses {
            match env.find(name) {
                Some(fln_env::constants::ConstantInfo::Defn(_)) => {}
                Some(_) => return Err(ReducibilityError::Malformed),
                None => return Err(ReducibilityError::UnknownDeclaration(name.clone())),
            }
            if current.status(name) != *status {
                next = register(&next, name, *status)?;
            }
        }
        Ok(next)
    }
}

/// Every known status. The last explicit entry wins; defaults fill only absence.
///
/// A copy shares what it was copied from. A command adds a row or two to a journal that holds
/// every row of every import, and the table after it is a copy with those rows added.
#[derive(Debug, Clone, Default)]
pub struct ReducibilityTable {
    /// What the journal records: the rows first read together, and the later ones, which win.
    first: Arc<HashMap<Name, Reducibility>>,
    later: SharedTable<Name, Reducibility>,
    /// How many names only `later` has.
    fresh: usize,
    /// The instances declared here. One without a recorded status is `InstanceReducible`.
    native: OrdSet<Name>,
    opaque_definitions: Arc<BTreeSet<Name>>,
}

impl PartialEq for ReducibilityTable {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len()
            && self.opaque_definitions == other.opaque_definitions
            && self.names().all(|name| self.get(name) == other.get(name))
    }
}
impl Eq for ReducibilityTable {}

impl ReducibilityTable {
    /// Every name with a known status, once.
    fn names(&self) -> impl Iterator<Item = &Name> {
        let first = self.first.keys();
        let later = self
            .later
            .keys()
            .filter(|name| !self.first.contains_key(*name));
        let native = self
            .native
            .iter()
            .filter(|name| self.recorded(name).is_none());
        first.chain(later).chain(native)
    }

    /// The status the journal records.
    fn recorded(&self, declaration: &Name) -> Option<Reducibility> {
        if !self.later.is_empty()
            && let Some(status) = self.later.get(declaration)
        {
            return Some(*status);
        }
        self.first.get(declaration).copied()
    }

    /// The table the journal records. A row naming a declaration the environment
    /// does not hold is refused, never kept.
    pub fn read(env: &Environment) -> Result<Self, ReducibilityError> {
        Self::read_from(env, None).map(|(table, _)| table)
    }

    /// Validate the entire raw journal as in [`Self::read`], without retaining
    /// statuses or consulting the instance registry.
    pub fn validate(env: &Environment) -> Result<(), ReducibilityError> {
        let ext_name = extension_name();
        let exts = [&ext_name];
        let hit = LAST_VALIDATED_ENV
            .try_with(|cell| {
                let mut borrow = cell.borrow_mut();
                let pos = borrow.iter_mut().rposition(|cached| {
                    if cached.last_env.has_same_snapshot(env) {
                        return true;
                    }
                    if env.preserves_extensions_from(&cached.last_env, &exts)
                        || env.preserves_extensions_from(&cached.base_env, &exts)
                    {
                        cached.last_env = env.clone();
                        return true;
                    }
                    false
                })?;
                let last_idx = borrow.len() - 1;
                if pos != last_idx {
                    let entry = borrow.remove(pos);
                    borrow.push(entry);
                }
                Some(())
            })
            .ok()
            .flatten();
        if hit.is_some() {
            return Ok(());
        }
        // A row stays valid in every world that only adds declarations, so only the rows after
        // those of such a world are read.
        match validated_rows(env) {
            0 => {
                Self::validate_journal(env)?;
            }
            rows => Self::fold_journal(env, |_| ((), rows), &mut BTreeSet::new(), |(), _, _| {})?,
        }
        record_validated_env(env);
        Ok(())
    }

    /// Return the number of already validated rows. A table reader cannot use
    /// this proof: new declarations can make previously hidden statuses visible.
    fn validate_journal(env: &Environment) -> Result<usize, ReducibilityError> {
        // During thread teardown the slot may already have been destroyed.
        // The ordinary fold is always available.
        let previous = VALIDATED.try_with(std::cell::Cell::take).ok().flatten();
        // Bound the one retained name index and journal. Neither declaration
        // bodies nor the imported implementation are needed between calls.
        let name = extension_name();
        let current = env
            .extension(&name)
            .filter(|ext| {
                !ext.is_empty() && env.len() < 32_768 && ext.payload_bytes() <= 1024 * 1024
            })
            .and_then(|_| env.metadata_validation_prefix(&name));
        let mut ignored_hidden = BTreeSet::new();
        let reused = Self::fold_journal(
            env,
            |_| {
                let count = previous
                    .as_ref()
                    .zip(current.as_ref())
                    .map_or(0, |(old, new)| old.preserved_len(new));
                (count, count)
            },
            &mut ignored_hidden,
            |_, _, _| {},
        )?;
        let _ = VALIDATED.try_with(|slot| slot.set(current));
        Ok(reused)
    }

    fn read_from_prefix(
        env: &Environment,
        prefix: Option<(ReducibilityTable, usize, Arc<BTreeSet<Name>>)>,
    ) -> Result<(Self, Arc<BTreeSet<Name>>), ReducibilityError> {
        let (table, start, mut hidden) = prefix.unwrap_or_default();
        let mut newly_hidden = BTreeSet::new();
        let table = Self::fold_journal(env, |_| (table, start), &mut newly_hidden, Self::record)?;
        if !newly_hidden.is_empty() {
            Arc::make_mut(&mut hidden).append(&mut newly_hidden);
        }
        Ok((table, hidden))
    }

    fn read_from(
        env: &Environment,
        previous: Option<Cached>,
    ) -> Result<(Self, Arc<BTreeSet<Name>>), ReducibilityError> {
        let prefix = previous.and_then(|cached| cached.clone_prefix_for(env));
        Self::read_from_prefix(env, prefix)
    }

    /// Check the journal header before reusing any prefix. Only visible rows
    /// reach the infallible consumer, after validation in their original world.
    fn fold_journal<T: Default>(
        env: &Environment,
        prefix: impl FnOnce(&mut BTreeSet<Name>) -> (T, usize),
        hidden: &mut BTreeSet<Name>,
        mut record: impl FnMut(&mut T, Name, Option<Reducibility>),
    ) -> Result<T, ReducibilityError> {
        let Some(extension) = env.extension(&extension_name()) else {
            return Ok(T::default());
        };
        if extension.descriptor != descriptor() {
            return Err(ReducibilityError::Malformed);
        }
        if extension.len() > MAX_ROWS {
            return Err(ReducibilityError::Limit);
        }
        let (mut state, start) = prefix(hidden);
        let journal = extension_name();
        let rows = env.metadata_validation_entries(&journal).skip(start);
        for row in fln_parse::shares::read_rows(rows, 512, |(entry, validation)| {
            let (declaration, status) = read_entry(&entry.payload)?;
            if !validation.contains(&declaration) {
                return Err(ReducibilityError::UnknownDeclaration(declaration));
            }
            // A checked implementation can validate a row hidden by the public
            // projection. No status for that name may be visible in this table.
            let is_hidden = !std::ptr::eq(validation, env) && !env.contains(&declaration);
            Ok((declaration, status, is_hidden))
        }) {
            let (declaration, status, is_hidden) = row?;
            if is_hidden {
                hidden.insert(declaration);
            } else {
                record(&mut state, declaration, status);
            }
        }
        Ok(state)
    }

    fn record(&mut self, declaration: Name, status: Option<Reducibility>) {
        let before = self.recorded(&declaration);
        let status = match (status, before) {
            (Some(status), _) => status,
            (None, Some(_)) => return,
            (None, None) => Reducibility::Semireducible,
        };
        if status == Reducibility::Irreducible {
            if before != Some(Reducibility::Irreducible) {
                Arc::make_mut(&mut self.opaque_definitions).insert(declaration.clone());
            }
        } else if before == Some(Reducibility::Irreducible) {
            Arc::make_mut(&mut self.opaque_definitions).remove(&declaration);
        }
        // Nobody else holds the first rows while they are being read.
        if self.later.is_empty()
            && let Some(first) = Arc::get_mut(&mut self.first)
        {
            first.insert(declaration, status);
        } else {
            self.fresh += usize::from(before.is_none());
            self.later.insert(declaration, status);
        }
    }

    /// What the journal alone records in `env`, like [`Self::read`], from the kept table.
    pub fn read_shared(env: &Environment) -> Result<Self, ReducibilityError> {
        let mut table = (*table(env)?).clone();
        table.native = OrdSet::new();
        Ok(table)
    }

    /// The journal's statuses, plus `InstanceReducible` for each instance declared
    /// here (not imported) that the journal does not record: the status the pin's
    /// `instance` command gives it (`Lean/Meta/Instances.lean:330`).
    pub fn effective(env: &Environment) -> Result<Self, ReducibilityError> {
        let mut table = Self::read(env)?;
        let registry = crate::instances::InstanceRegistry::read_arc(env)
            .map_err(ReducibilityError::Instances)?;
        table.native = registry.native_instances().cloned().collect();
        Ok(table)
    }

    /// `declaration`'s status: `Semireducible`, the pin's default, when none is
    /// recorded.
    pub fn status(&self, declaration: &Name) -> Reducibility {
        self.get(declaration).unwrap_or(Reducibility::Semireducible)
    }

    /// `declaration`'s status if one is known: an explicit journal status, a
    /// known default, or a native instance's status. `None` is "unknown".
    pub fn get(&self, declaration: &Name) -> Option<Reducibility> {
        self.recorded(declaration).or_else(|| {
            (!self.native.is_empty() && self.native.contains(declaration))
                .then_some(Reducibility::InstanceReducible)
        })
    }

    /// The immutable Default-transparency restriction for kernel equality
    /// queries. Kept with the cached table so each conversion does not rebuild
    /// the journal's set; a later status overrides membership in either direction.
    pub(crate) fn opaque_definitions(&self) -> &BTreeSet<Name> {
        &self.opaque_definitions
    }

    pub fn len(&self) -> usize {
        let unrecorded = |name: &&Name| self.recorded(name).is_none();
        self.first.len() + self.fresh + self.native.iter().filter(unrecorded).count()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

const MAX_CACHED_TABLES: usize = crate::journal_memo::KEPT;

#[derive(Clone)]
struct ValidatedEnv {
    base_env: Environment,
    last_env: Environment,
}

#[derive(Clone)]
struct Cached {
    base_env: Environment,
    last_env: Environment,
    table: Arc<ReducibilityTable>,
    hidden_names: Arc<BTreeSet<Name>>,
}

impl Cached {
    fn matches_exact(&mut self, env: &Environment, exts: &[&Name]) -> bool {
        if self.last_env.has_same_snapshot(env) {
            return true;
        }
        let matches_anchor = |anchor: &Environment| {
            env.preserves_extensions_from(anchor, exts)
                && env.hidden_names_still_absent(anchor, &self.hidden_names)
        };
        if matches_anchor(&self.last_env) || matches_anchor(&self.base_env) {
            self.last_env = env.clone();
            return true;
        }
        false
    }

    fn prefix_len_for(&self, env: &Environment) -> Option<usize> {
        let name = extension_name();
        let new = env.extension(&name)?;
        let try_anchor = |anchor: &Environment| -> Option<usize> {
            let decls_compatible = anchor.has_same_declarations(env)
                || (env.is_declaration_extension_of(anchor)
                    && env.hidden_names_still_absent(anchor, &self.hidden_names));
            if !decls_compatible || !anchor.has_same_metadata_validation(env) {
                return None;
            }
            let old = anchor.extension(&name)?;
            if old.len() > new.len() || !new.shares_structural_prefix(old) {
                return None;
            }
            Some(old.len())
        };
        try_anchor(&self.last_env).or_else(|| try_anchor(&self.base_env))
    }

    /// Clone a validated journal prefix without evicting `self` from the LRU
    /// cache, so temporary elaboration forks (e.g. `course_of_values_body`)
    /// never destroy the base environment's warm prefix for sibling commits.
    fn clone_prefix_for(
        &self,
        env: &Environment,
    ) -> Option<(ReducibilityTable, usize, Arc<BTreeSet<Name>>)> {
        let start = self.prefix_len_for(env)?;
        Some(((*self.table).clone(), start, Arc::clone(&self.hidden_names)))
    }
}

/// The journals that an effective table is a function of, its own first.
static JOURNALS: std::sync::LazyLock<[Name; 3]> = std::sync::LazyLock::new(|| {
    let [instances, imported] = crate::instances::InstanceRegistry::journal_names();
    [extension_name(), instances, imported]
});

/// How many rows of `env`'s journal were validated in a world that `env` only adds to.
fn validated_rows(env: &Environment) -> usize {
    let name = extension_name();
    let Some(new) = env.extension(&name).filter(|_| !env.is_provisional()) else {
        return 0;
    };
    let rows = |anchor: &Environment| {
        let old = anchor.extension(&name)?;
        (old.descriptor == new.descriptor
            && old.len() <= new.len()
            && new.shares_structural_prefix(old)
            && env.is_declaration_extension_of(anchor)
            && env.has_same_metadata_validation(anchor))
        .then_some(old.len())
    };
    LAST_VALIDATED_ENV
        .try_with(|cell| {
            let kept = cell.borrow();
            let anchors = kept
                .iter()
                .flat_map(|kept| [&kept.last_env, &kept.base_env]);
            anchors.filter_map(rows).max()
        })
        .ok()
        .flatten()
        .unwrap_or(0)
}

fn record_validated_env(env: &Environment) {
    let exts = [&JOURNALS[0]];
    let _ = LAST_VALIDATED_ENV.try_with(|cell| {
        let mut borrow = cell.borrow_mut();
        if let Some(pos) = borrow.iter_mut().rposition(|cached| {
            env.preserves_extensions_from(&cached.last_env, &exts)
                || env.preserves_extensions_from(&cached.base_env, &exts)
        }) {
            borrow[pos].last_env = env.clone();
            let last_idx = borrow.len() - 1;
            if pos != last_idx {
                let entry = borrow.remove(pos);
                borrow.push(entry);
            }
            return;
        }
        if borrow.len() >= MAX_CACHED_TABLES {
            let given_up = to_give_up(borrow.iter().map(|kept| &kept.base_env));
            borrow.remove(given_up);
        }
        borrow.push(ValidatedEnv {
            base_env: env.clone(),
            last_env: env.clone(),
        });
    });
}

thread_local! {
    /// Raw journal success only. Never used to construct an effective table.
    static VALIDATED: std::cell::Cell<Option<MetadataValidationPrefix>> = const { std::cell::Cell::new(None) };

    /// Monotone `Environment` LRU snapshots for O(1) `ReducibilityTable::validate`
    /// reuse across arbitrary environment sizes and sibling forks.
    static LAST_VALIDATED_ENV: std::cell::RefCell<Vec<ValidatedEnv>> =
        const { std::cell::RefCell::new(Vec::new()) };

    /// One thread's recent effective tables (LRU, retaining earliest ancestors
    /// across speculative/auxiliary sibling forks). A failed read is never kept.
    static LAST: std::cell::RefCell<Vec<Cached>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// The environment's effective table, read once per change of what it reads.
pub fn table(env: &Environment) -> Result<Arc<ReducibilityTable>, ReducibilityError> {
    let exts = JOURNALS.each_ref();
    if let Some(table) = LAST
        .try_with(|last| {
            let mut borrow = last.borrow_mut();
            let pos = borrow
                .iter_mut()
                .rposition(|cached| cached.matches_exact(env, &exts))?;
            let last_idx = borrow.len() - 1;
            if pos != last_idx {
                let entry = borrow.remove(pos);
                borrow.push(entry);
            }
            Some(Arc::clone(&borrow.last()?.table))
        })
        .ok()
        .flatten()
    {
        record_validated_env(env);
        return Ok(table);
    }
    // Non-destructively pick the longest compatible prefix in `LAST` so
    // temporary auxiliary journals never evict the base `Init` table.
    let prefix = LAST
        .try_with(|last| {
            let borrow = last.borrow();
            let best_idx = borrow
                .iter()
                .enumerate()
                .filter_map(|(idx, cached)| Some((idx, cached.prefix_len_for(env)?)))
                .max_by_key(|&(_, len)| len)
                .map(|(idx, _)| idx)?;
            borrow[best_idx].clone_prefix_for(env)
        })
        .ok()
        .flatten();
    let read = ReducibilityTable::read_from_prefix(env, prefix)?;
    keep_effective(env, read, None)
}

/// [`table`] for a thread that has kept nothing yet and [`hand_over`]s the result: `instances` is
/// asked, after the journal has been read, for a fold of the instance journals read elsewhere.
pub(crate) fn read_beside(
    env: &Environment,
    instances: impl FnOnce() -> Option<Box<crate::instances::InstanceReplay>>,
) -> Result<Arc<ReducibilityTable>, ReducibilityError> {
    let read = ReducibilityTable::read_from_prefix(env, None)?;
    keep_effective(env, read, instances())
}

/// What this thread has kept, for the threads that call the result ([`crate::warm`]).
pub(crate) fn hand_over() -> crate::warm::Installer {
    let tables = LAST.with_borrow(Clone::clone);
    let validated = LAST_VALIDATED_ENV.with_borrow(Clone::clone);
    Box::new(move || {
        LAST.set(tables.clone());
        LAST_VALIDATED_ENV.set(validated.clone());
    })
}

/// Complete a table read from the journal with the instances declared here, and keep it.
fn keep_effective(
    env: &Environment,
    (mut table, mut hidden_names): (ReducibilityTable, Arc<BTreeSet<Name>>),
    instances: Option<Box<crate::instances::InstanceReplay>>,
) -> Result<Arc<ReducibilityTable>, ReducibilityError> {
    let instances = crate::instances::InstanceReplay::read(env, instances)
        .map_err(ReducibilityError::Instances)?;
    let mut hidden_instances = instances.hidden_native_instance_names();
    if !hidden_instances.is_empty() {
        Arc::make_mut(&mut hidden_names).append(&mut hidden_instances);
    }
    table.native = instances.visible_native_instances();
    let table = Arc::new(table);
    let _ = LAST.try_with(|last| {
        let mut borrow = last.borrow_mut();
        if borrow.len() >= MAX_CACHED_TABLES {
            let given_up = to_give_up(borrow.iter().map(|kept| &kept.base_env));
            borrow.remove(given_up);
        }
        borrow.push(Cached {
            base_env: env.clone(),
            last_env: env.clone(),
            table: Arc::clone(&table),
            hidden_names,
        });
    });
    record_validated_env(env);
    Ok(table)
}

/// `declaration`'s known reducibility status in `env` (bead fln-gkhu), for
/// readers outside unification such as the instance index's goal keys (bead
/// fln-52qv). `None` means no status is known: an imported declaration absent from
/// its module's `reducibilityCore` is semireducible at the pin, but a declaration
/// elaborated here without a recorded status is not known to be.
pub fn known_status(
    env: &Environment,
    declaration: &Name,
) -> Result<Option<Reducibility>, ReducibilityError> {
    Ok(table(env)?.get(declaration))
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
    fn the_last_status_for_a_declaration_wins_and_absence_is_semireducible() {
        let env = with_axiom(&with_axiom(&Environment::new(), "a"), "b");
        let empty = table(&env).unwrap();
        assert!(empty.is_empty());
        assert_eq!(empty.status(&n("a")), Reducibility::Semireducible);
        let env = register(&env, &n("a"), Reducibility::Reducible).unwrap();
        let env = register(&env, &n("b"), Reducibility::ImplicitReducible).unwrap();
        let env = register(&env, &n("a"), Reducibility::Irreducible).unwrap();
        let read = table(&env).unwrap();
        assert_eq!(
            known_status(&env, &n("a")),
            Ok(Some(Reducibility::Irreducible))
        );
        assert_eq!(known_status(&env, &n("unrecorded")), Ok(None));
        assert_eq!(read.status(&n("a")), Reducibility::Irreducible);
        assert_eq!(read.status(&n("b")), Reducibility::ImplicitReducible);
        assert_eq!(read.len(), 2);
        // The cache answers the new journal, not the empty one it held.
        assert!(!Arc::ptr_eq(&empty, &read));
        assert!(Arc::ptr_eq(&read, &table(&env).unwrap()));
    }

    #[test]
    fn statuses_of_new_declarations_leave_the_old_answers() {
        let journal = extension_name();
        let since = |env: &Environment, earlier: &Environment| {
            only_new_declarations_since(env, earlier, &journal)
        };
        let earlier = with_axiom(&with_axiom(&Environment::new(), "a"), "b");
        let earlier = register(&earlier, &n("a"), Reducibility::Reducible).unwrap();
        assert!(since(&earlier, &earlier));
        let later = with_axiom(&with_axiom(&earlier, "c"), "d");
        assert!(since(&later, &earlier));
        let later = register_default(&later, &n("c")).unwrap();
        let later = register(&later, &n("d"), Reducibility::Irreducible).unwrap();
        assert!(since(&later, &earlier));
        for name in ["a", "b"] {
            let (then, now) = (table(&earlier).unwrap(), table(&later).unwrap());
            assert_eq!(then.get(&n(name)), now.get(&n(name)));
        }
        // An old declaration, with or without a status of its own, and after a new one.
        for name in ["a", "b"] {
            let changed = register(&later, &n(name), Reducibility::Irreducible).unwrap();
            assert!(!since(&changed, &earlier), "{name}");
            assert!(!since(
                &register_default(&later, &n(name)).unwrap(),
                &earlier
            ));
        }
        // Not a continuation, and not this journal.
        assert!(!since(&earlier, &later));
        let other = register(
            &with_axiom(&Environment::new(), "a"),
            &n("a"),
            Reducibility::Reducible,
        );
        assert!(!since(&later, &other.unwrap()));
        assert!(!only_new_declarations_since(&later, &earlier, &n("other")));
        assert!(!since(&later, &Environment::new()));
        // A row that cannot be read vouches for nothing.
        let torn = later.push_extension_entry(&journal, vec![0]).unwrap();
        assert!(!since(&torn, &earlier));
    }

    #[test]
    fn only_reducible_and_instance_reducible_unfold_at_instances() {
        assert!(Reducibility::Reducible.unfolds_at_instances());
        assert!(Reducibility::InstanceReducible.unfolds_at_instances());
        assert!(!Reducibility::ImplicitReducible.unfolds_at_instances());
        assert!(!Reducibility::Semireducible.unfolds_at_instances());
        assert!(!Reducibility::Irreducible.unfolds_at_instances());
    }

    #[test]
    fn versioned_defaults_preserve_legacy_statuses_and_explicit_precedence() {
        let base = with_axiom(&Environment::new(), "a");
        let default = register_default(&base, &n("a")).unwrap();
        assert_eq!(
            known_status(&default, &n("a")),
            Ok(Some(Reducibility::Semireducible))
        );
        let opaque = register(&default, &n("a"), Reducibility::Irreducible).unwrap();
        let opaque = register_default(&opaque, &n("a")).unwrap();
        assert_eq!(
            known_status(&opaque, &n("a")),
            Ok(Some(Reducibility::Irreducible))
        );
        assert!(
            table(&opaque)
                .unwrap()
                .opaque_definitions()
                .contains(&n("a"))
        );
        let explicit = register(&opaque, &n("a"), Reducibility::Semireducible).unwrap();
        let explicit = register_default(&explicit, &n("a")).unwrap();
        assert_eq!(
            known_status(&explicit, &n("a")),
            Ok(Some(Reducibility::Semireducible))
        );
        assert!(table(&explicit).unwrap().opaque_definitions().is_empty());
        let entries: Vec<_> = explicit
            .extension(&extension_name())
            .unwrap()
            .entries()
            .collect();
        assert!(entries[0].payload.starts_with(DEFAULT_MAGIC));
        assert!(entries[1].payload.starts_with(MAGIC));
        assert_eq!(
            read_entry(&entries[1].payload).unwrap(),
            (n("a"), Some(Reducibility::Irreducible))
        );
        assert_eq!(read_entry(&entries[2].payload).unwrap(), (n("a"), None));
        assert_eq!(known_status(&base, &n("a")), Ok(None));
    }

    #[test]
    fn a_status_cannot_name_what_the_environment_does_not_hold() {
        let env = with_axiom(&Environment::new(), "a");
        assert_eq!(
            register(&env, &n("missing"), Reducibility::Reducible),
            Err(ReducibilityError::UnknownDeclaration(n("missing")))
        );
        assert_eq!(
            register_default(&env, &n("missing")),
            Err(ReducibilityError::UnknownDeclaration(n("missing")))
        );
    }

    #[test]
    fn replay_extends_only_an_exact_validated_prefix() {
        let base = with_axiom(&with_axiom(&Environment::new(), "a"), "b");
        let opaque = register(&base, &n("a"), Reducibility::Irreducible).unwrap();
        let sibling = register(&base, &n("b"), Reducibility::Reducible).unwrap();
        let extended = register_default(&opaque, &n("b")).unwrap();
        let changed = register(&extended, &n("a"), Reducibility::Reducible).unwrap();
        drop(table(&opaque).unwrap());
        let (prefix, count, hidden) = LAST
            .take()
            .pop()
            .unwrap()
            .clone_prefix_for(&changed)
            .unwrap();
        assert!(hidden.is_empty());
        assert_eq!(count, 1);
        assert_eq!(prefix, ReducibilityTable::read(&opaque).unwrap());
        for env in [&opaque, &sibling, &extended, &changed, &opaque] {
            let actual = table(env).unwrap();
            assert_eq!(*actual, ReducibilityTable::effective(env).unwrap());
        }
        let retained = table(&opaque).unwrap();
        let updated = table(&changed).unwrap();
        assert!(retained.opaque_definitions().contains(&n("a")));
        assert!(updated.opaque_definitions().is_empty());
        assert_eq!(updated.get(&n("b")), Some(Reducibility::Semireducible));
        drop(updated);
        let malformed = changed
            .push_extension_entry(&extension_name(), Vec::new())
            .unwrap();
        assert_eq!(table(&malformed), Err(ReducibilityError::Malformed));
        // A failed read is never cached in `LAST`.
        assert!(LAST.with(|cell| {
            !cell.borrow().iter().any(|c| {
                c.last_env.has_same_snapshot(&malformed) || c.base_env.has_same_snapshot(&malformed)
            })
        }));
        assert_eq!(
            *table(&extended).unwrap(),
            ReducibilityTable::read(&extended).unwrap()
        );
    }

    #[test]
    fn raw_validation_reuses_only_an_unchanged_prefix_with_all_names_still_present() {
        let root = Environment::new().register_extension(descriptor()).unwrap();
        let a = with_axiom(&root, "a");
        let first = register_default(&a, &n("a")).unwrap();
        let both = with_axiom(&first, "b");
        let second = register(&both, &n("b"), Reducibility::Irreducible).unwrap();
        let check = |env, count| {
            let expected = ReducibilityTable::read(env).map(|_| count);
            assert_eq!(ReducibilityTable::validate_journal(env), expected);
        };
        check(&first, 0);
        check(&second, 1);
        check(&second, 2);
        check(&first, 0);

        // The very same payload in a sibling with a replacement declaration
        // must fail, even when the sibling has more names than the original.
        let other = with_axiom(&with_axiom(&root, "b"), "c")
            .reset_extension_from(&first, &extension_name())
            .unwrap();
        assert_eq!(
            ReducibilityTable::validate(&other),
            Err(ReducibilityError::UnknownDeclaration(n("a")))
        );
        assert!(VALIDATED.take().is_none());
        check(&first, 0);
        let malformed = root
            .push_extension_entry(&extension_name(), Vec::new())
            .unwrap();
        let changed = both
            .reset_extension_from(&malformed, &extension_name())
            .unwrap();
        assert_eq!(
            ReducibilityTable::validate(&changed),
            Err(ReducibilityError::Malformed)
        );
        check(&first, 0);
        let broken_suffix = second
            .push_extension_entry(&extension_name(), Vec::new())
            .unwrap();
        assert_eq!(
            ReducibilityTable::validate(&broken_suffix),
            Err(ReducibilityError::Malformed)
        );
        assert!(VALIDATED.take().is_none());
        check(&first, 0);
        check(&root, 0);
        assert!(VALIDATED.take().is_none());
        check(&first, 0);
        check(&Environment::new(), 0);
        assert!(VALIDATED.take().is_none());
    }

    #[test]
    fn replay_rechecks_visibility_and_the_validation_environment() {
        let complete = with_axiom(&Environment::new(), "hidden");
        let journal = register(&complete, &n("hidden"), Reducibility::Irreducible).unwrap();
        let row = journal
            .extension(&extension_name())
            .unwrap()
            .entries()
            .next()
            .unwrap();
        let public = Environment::new()
            .register_extension(descriptor())
            .unwrap()
            .push_extension_entry(&extension_name(), Arc::clone(&row.payload))
            .unwrap();
        let bound = public.with_imported_metadata_validation(&complete);
        let unbound = public.with_imported_metadata_validation(&Environment::new());
        let visible = with_axiom(&bound, "hidden");
        assert_eq!(ReducibilityTable::validate(&journal), Ok(()));
        assert_eq!(ReducibilityTable::validate_journal(&visible), Ok(0));
        assert_eq!(ReducibilityTable::validate_journal(&bound), Ok(0));
        // Raw validation can reuse the imported row across a visibility
        // change. Effective table reads below must still see that change.
        assert_eq!(ReducibilityTable::validate_journal(&visible), Ok(1));
        let rebound = visible.with_imported_metadata_validation(&complete);
        assert_eq!(ReducibilityTable::validate_journal(&rebound), Ok(0));
        let local = register_default(&visible, &n("hidden")).unwrap();
        assert_eq!(ReducibilityTable::validate_journal(&visible), Ok(0));
        assert_eq!(ReducibilityTable::validate_journal(&local), Ok(1));
        assert_eq!(ReducibilityTable::validate_journal(&local), Ok(2));
        assert!(table(&bound).unwrap().is_empty());
        assert!(
            table(&visible)
                .unwrap()
                .opaque_definitions()
                .contains(&n("hidden"))
        );
        assert!(table(&bound).unwrap().opaque_definitions().is_empty());
        for invalid in [
            unbound,
            // Copying the bytes breaks the exact imported validation prefix.
            bound
                .reset_extension_from(&Environment::new(), &extension_name())
                .unwrap()
                .push_extension_entry(&extension_name(), row.payload.to_vec())
                .unwrap(),
            bound
                .push_extension_entry(&extension_name(), Arc::clone(&row.payload))
                .unwrap(),
        ] {
            assert!(table(&bound).unwrap().is_empty());
            assert_eq!(
                table(&invalid),
                Err(ReducibilityError::UnknownDeclaration(n("hidden")))
            );
            // A later malformed row must not mask the first missing target.
            let suffix = invalid
                .push_extension_entry(&extension_name(), Vec::new())
                .unwrap();
            assert_eq!(ReducibilityTable::validate(&bound), Ok(()));
            assert_eq!(
                ReducibilityTable::validate(&suffix),
                Err(ReducibilityError::UnknownDeclaration(n("hidden")))
            );
            assert!(VALIDATED.take().is_none());
        }
    }

    #[test]
    fn raw_validation_checks_mixed_rows_without_reading_instance_defaults() {
        let base = with_axiom(&Environment::new(), "C");
        let class = crate::instances::register_class(&base, &n("C")).unwrap();
        let env = class
            .push_extension_entry(&crate::instances::export::journal_name(), Vec::new())
            .unwrap();
        let env = register(&env, &n("C"), Reducibility::Irreducible).unwrap();
        let env = register_default(&env, &n("C")).unwrap();
        assert_eq!(
            ReducibilityTable::effective(&env),
            Err(ReducibilityError::Instances(
                InstanceRegistryError::Malformed
            ))
        );
        assert_eq!(ReducibilityTable::validate(&env), Ok(()));
        let raw = ReducibilityTable::read(&env).unwrap();
        assert_eq!(raw.get(&n("C")), Some(Reducibility::Irreducible));
        assert!(raw.opaque_definitions().contains(&n("C")));

        let oversized = env
            .push_extension_entry(&extension_name(), vec![0; MAX_ENTRY_BYTES + 1])
            .unwrap();
        assert_eq!(
            ReducibilityTable::validate(&oversized),
            Err(ReducibilityError::Limit)
        );
    }

    #[test]
    fn replay_refreshes_only_inferred_instance_statuses() {
        use crate::instances::{register_class, register_instance};

        let base = with_axiom(&Environment::new(), "C")
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("i"),
                    level_params: Vec::new(),
                    type_: Expr::const_(n("C"), Vec::new()),
                },
                is_unsafe: false,
            }))
            .unwrap();
        let base = register_default(&base, &n("C")).unwrap();
        let class = register_class(&base, &n("C")).unwrap();
        let instance = register_instance(&class, &n("i"), 1000).unwrap();
        let default = register_default(&instance, &n("i")).unwrap();
        let explicit = register(&class, &n("i"), Reducibility::InstanceReducible).unwrap();
        for (env, expected) in [
            (&instance, Some(Reducibility::InstanceReducible)),
            (&class, None),
            (&instance, Some(Reducibility::InstanceReducible)),
            (&default, Some(Reducibility::Semireducible)),
            (&explicit, Some(Reducibility::InstanceReducible)),
        ] {
            let actual = table(env).unwrap();
            assert_eq!(actual.get(&n("i")), expected);
            assert_eq!(*actual, ReducibilityTable::effective(env).unwrap());
        }
    }

    #[test]
    fn a_malformed_or_foreign_journal_is_refused_not_read_as_empty() {
        let env = with_axiom(&Environment::new(), "a");
        let mut good = MAGIC.to_vec();
        write_name(&n("a"), &mut good).unwrap();
        let mut default = DEFAULT_MAGIC.to_vec();
        write_name(&n("a"), &mut default).unwrap();
        for payload in [
            Vec::new(),
            MAGIC.to_vec(),
            [good.as_slice(), &[5]].concat(),
            [good.as_slice(), &[0, 0]].concat(),
            DEFAULT_MAGIC.to_vec(),
            [default.as_slice(), &[1]].concat(),
        ] {
            let broken = env
                .register_extension(descriptor())
                .unwrap()
                .push_extension_entry(&extension_name(), payload)
                .unwrap();
            assert!(ReducibilityTable::read(&broken).is_err());
            assert_eq!(
                ReducibilityTable::validate(&broken),
                Err(ReducibilityError::Malformed)
            );
        }
        let mut foreign = descriptor();
        foreign.provenance = PayloadProvenance::Opaque;
        let env = env.register_extension(foreign).unwrap();
        assert_eq!(
            ReducibilityTable::read(&env),
            Err(ReducibilityError::Malformed)
        );
        assert_eq!(
            ReducibilityTable::validate(&env),
            Err(ReducibilityError::Malformed)
        );
    }

    #[test]
    fn sibling_fork_with_auxiliary_reducibility_reuses_base_prefix_and_validates_cached() {
        let base = with_axiom(&with_axiom(&Environment::new(), "a"), "b");
        let base = register(&base, &n("a"), Reducibility::Reducible).unwrap();
        let base_table = table(&base).unwrap();
        assert_eq!(base_table.get(&n("a")), Some(Reducibility::Reducible));

        // Simulate `course_of_values_body`: a temporary auxiliary declaration +
        // reducibility row forked off `base`, then discarded.
        let aux = with_axiom(&base, "aux_f");
        let aux = register(&aux, &n("aux_f"), Reducibility::Reducible).unwrap();
        let aux_table = table(&aux).unwrap();
        assert_eq!(aux_table.get(&n("aux_f")), Some(Reducibility::Reducible));

        // Real command commits onto `base` (a sibling fork of `aux`) with no
        // reducibility change: must still hit `base_table` directly!
        let committed = with_axiom(&base, "fact");
        let committed_table = table(&committed).unwrap();
        assert!(Arc::ptr_eq(&base_table, &committed_table));

        // Adding a reducibility row on `committed` reuses `base`'s prefix cleanly
        // and populates `validate`'s cache.
        let committed_red = register(&committed, &n("fact"), Reducibility::Irreducible).unwrap();
        let committed_red_table = table(&committed_red).unwrap();
        assert_eq!(
            committed_red_table.get(&n("fact")),
            Some(Reducibility::Irreducible)
        );
        assert_eq!(
            committed_red_table.get(&n("a")),
            Some(Reducibility::Reducible)
        );
        assert!(ReducibilityTable::validate(&committed_red).is_ok());
        // Sibling of `committed_red` with extra decl still validates cleanly.
        let next = with_axiom(&committed_red, "thm");
        assert!(ReducibilityTable::validate(&next).is_ok());
    }
}
