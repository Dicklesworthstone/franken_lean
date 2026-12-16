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
use fln_core::name::Name;
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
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

fn extension_name() -> Name {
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
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ReducibilityTable {
    statuses: HashMap<Name, Reducibility>,
    opaque_definitions: BTreeSet<Name>,
}

impl ReducibilityTable {
    /// The table the journal records. A row naming a declaration the environment
    /// does not hold is refused, never kept.
    pub fn read(env: &Environment) -> Result<Self, ReducibilityError> {
        Self::read_from(env, None)
    }

    fn read_from(env: &Environment, previous: Option<Cached>) -> Result<Self, ReducibilityError> {
        let Some(extension) = env.extension(&extension_name()) else {
            return Ok(Self::default());
        };
        if extension.descriptor != descriptor() {
            return Err(ReducibilityError::Malformed);
        }
        if extension.len() > MAX_ROWS {
            return Err(ReducibilityError::Limit);
        }
        let (mut table, start) = previous
            .and_then(|cached| cached.into_prefix(env))
            .unwrap_or_default();
        for (entry, validation) in env
            .metadata_validation_entries(&extension_name())
            .skip(start)
        {
            let (declaration, status) = read_entry(&entry.payload)?;
            if !validation.contains(&declaration) {
                return Err(ReducibilityError::UnknownDeclaration(declaration));
            }
            // A checked implementation can validate a row hidden by the public
            // projection. No status for that name may be visible in this table.
            if !std::ptr::eq(validation, env) && !env.contains(&declaration) {
                continue;
            }
            if let Some(status) = status {
                if status == Reducibility::Irreducible {
                    table.opaque_definitions.insert(declaration.clone());
                } else {
                    table.opaque_definitions.remove(&declaration);
                }
                table.statuses.insert(declaration, status);
            } else {
                table
                    .statuses
                    .entry(declaration)
                    .or_insert(Reducibility::Semireducible);
            }
        }
        Ok(table)
    }

    /// The journal's statuses, plus `InstanceReducible` for each instance declared
    /// here (not imported) that the journal does not record: the status the pin's
    /// `instance` command gives it (`Lean/Meta/Instances.lean:330`).
    pub fn effective(env: &Environment) -> Result<Self, ReducibilityError> {
        let mut table = Self::read(env)?;
        table.add_instances(env)?;
        Ok(table)
    }

    fn add_instances(&mut self, env: &Environment) -> Result<Vec<Name>, ReducibilityError> {
        let registry =
            crate::instances::InstanceRegistry::read(env).map_err(ReducibilityError::Instances)?;
        let mut inferred = Vec::new();
        for name in registry.native_instances() {
            if let std::collections::hash_map::Entry::Vacant(slot) =
                self.statuses.entry(name.clone())
            {
                inferred.push(name.clone());
                slot.insert(Reducibility::InstanceReducible);
            }
        }
        Ok(inferred)
    }

    /// `declaration`'s status: `Semireducible`, the pin's default, when none is
    /// recorded.
    pub fn status(&self, declaration: &Name) -> Reducibility {
        self.statuses
            .get(declaration)
            .copied()
            .unwrap_or(Reducibility::Semireducible)
    }

    /// `declaration`'s status if one is known: an explicit journal status, a
    /// known default, or a native instance's status. `None` is "unknown".
    pub fn get(&self, declaration: &Name) -> Option<Reducibility> {
        self.statuses.get(declaration).copied()
    }

    /// The immutable Default-transparency restriction for kernel equality
    /// queries. Kept with the cached table so each conversion does not rebuild
    /// the journal's set; a later status overrides membership in either direction.
    pub(crate) fn opaque_definitions(&self) -> &BTreeSet<Name> {
        &self.opaque_definitions
    }

    pub fn len(&self) -> usize {
        self.statuses.len()
    }

    pub fn is_empty(&self) -> bool {
        self.statuses.is_empty()
    }
}

struct Cached {
    env: Environment,
    table: Arc<ReducibilityTable>,
    inferred: Vec<Name>,
}

impl Cached {
    /// Module activation appends journals while the admitted constants stay fixed.
    /// The same payload allocations in the same order also preserve the exact
    /// validation prefix selected by Environment::metadata_validation_entries.
    /// A branch, a different implementation, or a live reader forces a fresh fold.
    fn into_prefix(self, env: &Environment) -> Option<(ReducibilityTable, usize)> {
        if !self.env.has_same_declarations(env) || !self.env.has_same_metadata_validation(env) {
            return None;
        }
        let name = extension_name();
        let old = self.env.extension(&name)?;
        let new = env.extension(&name)?;
        let mut table = Arc::try_unwrap(self.table).ok()?;
        if old.len() > new.len()
            || !old
                .entries()
                .zip(new.entries())
                .all(|(a, b)| Arc::ptr_eq(&a.payload, &b.payload))
        {
            return None;
        }
        // Instance defaults were filled *after* reading the journal. Remove
        // just those additions before replaying a suffix or changing registries.
        for name in self.inferred {
            table.statuses.remove(&name);
        }
        Some((table, old.len()))
    }
}

thread_local! {
    /// One thread's last table. Unification consults statuses on every unfold,
    /// so the table is re-read only when what it reads can have changed. A failed
    /// read is never kept.
    static LAST: std::cell::RefCell<Option<Cached>> = const { std::cell::RefCell::new(None) };
}

/// The environment's effective table, read once per change of what it reads.
pub fn table(env: &Environment) -> Result<Arc<ReducibilityTable>, ReducibilityError> {
    if let Some(table) = LAST.with(|last| {
        last.borrow()
            .as_ref()
            .filter(|cached| cached.env.has_same_snapshot(env))
            .map(|cached| Arc::clone(&cached.table))
    }) {
        return Ok(table);
    }
    let mut table = ReducibilityTable::read_from(env, LAST.take())?;
    let inferred = table.add_instances(env)?;
    let table = Arc::new(table);
    LAST.set(Some(Cached {
        env: env.clone(),
        table: Arc::clone(&table),
        inferred,
    }));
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
        let (prefix, count) = LAST.take().unwrap().into_prefix(&changed).unwrap();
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
        assert!(LAST.take().is_none());
        assert_eq!(
            *table(&extended).unwrap(),
            ReducibilityTable::read(&extended).unwrap()
        );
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
            bound
                .push_extension_entry(&extension_name(), Arc::clone(&row.payload))
                .unwrap(),
        ] {
            assert!(table(&bound).unwrap().is_empty());
            assert_eq!(
                table(&invalid),
                Err(ReducibilityError::UnknownDeclaration(n("hidden")))
            );
        }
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
        }
        let mut foreign = descriptor();
        foreign.provenance = PayloadProvenance::Opaque;
        let env = env.register_extension(foreign).unwrap();
        assert_eq!(
            ReducibilityTable::read(&env),
            Err(ReducibilityError::Malformed)
        );
    }
}
