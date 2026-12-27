//! Native source instance registrations, stored in the immutable environment.
//!
//! This versioned journal is not the Reference's serialized instance extension.
//! It contains references to already admitted declarations, never declarations
//! or proof authority. No negative cache outlives a search. Reading a malformed
//! journal is a refusal, not an empty instance set.

mod captured;
pub mod coercions;
pub mod defaults;
pub mod discr_tree;
pub mod export;
pub mod imported;
pub mod numeric;
pub mod scoped;
pub mod slg_table;

use crate::journal_memo::to_give_up;
use crate::ordered::{OrdMap, OrdSet};
use fln_core::expr::{BinderInfo, Expr, ExprNode};
use fln_core::name::{LeafView, Name};
use fln_env::constants::{ConstantInfo, DefinitionSafety, ReducibilityHints};
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use std::collections::{BTreeMap, BTreeSet};

const MAGIC: &[u8] = b"FLNINST\x01";
const MAX_ROWS: usize = 262_144;
const MAX_ENTRY_BYTES: usize = 65_536;
const MAX_COMPONENTS: usize = 256;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InstanceRegistryError {
    Malformed,
    Limit,
    UnknownDeclaration(Name),
    InvalidClass(Name),
    /// The pin's `checkOutParam` (`Lean/Class.lean`): parameter `parameter` (1-based) is neither
    /// an `outParam` nor instance-implicit, yet its type mentions an earlier `outParam`.
    OutParamDependency {
        class: Name,
        parameter: u32,
    },
    UnknownClass(Name),
    InvalidInstance(Name),
    DuplicateInstance(Name),
    /// Multiple stored paths for one declaration are not represented yet.
    UnsupportedIndexUpdate(Name),
    /// Erasure requires an instance active in the current lexical view.
    NotAnInstance(Name),
}

impl std::fmt::Display for InstanceRegistryError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed => f.write_str("malformed native source instance registry"),
            Self::Limit => f.write_str("native source instance registry resource limit"),
            Self::UnknownDeclaration(n) => {
                write!(f, "unknown instance declaration {}", n.to_display_string())
            }
            Self::InvalidClass(n) => write!(
                f,
                "{} is not a supported class declaration",
                n.to_display_string()
            ),
            // `checkOutParam` (vendored `Lean/Class.lean`) does not name the class.
            Self::OutParamDependency { parameter, .. } => write!(
                f,
                "invalid class, parameter #{parameter} depends on `outParam`, but it is not an \
                 `outParam`"
            ),
            Self::UnknownClass(n) => {
                write!(f, "{} is not registered as a class", n.to_display_string())
            }
            Self::InvalidInstance(n) => {
                write!(
                    f,
                    "{} is not a supported class instance",
                    n.to_display_string()
                )
            }
            Self::NotAnInstance(n) => write!(
                f,
                "`{}` does not have [instance] attribute",
                n.to_display_string()
            ),
            Self::DuplicateInstance(n) => write!(
                f,
                "instance {} is already registered",
                n.to_display_string()
            ),
            Self::UnsupportedIndexUpdate(n) => write!(
                f,
                "changing the registration index of instance {} is unsupported",
                n.to_display_string()
            ),
        }
    }
}
impl std::error::Error for InstanceRegistryError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstanceEntry {
    pub declaration: Name,
    pub priority: u32,
    /// Monotone registration order. [`InstanceRegistry::candidates`] lists newer
    /// equal-priority entries first; instance search reorders the candidates the
    /// pin's index positions (`discr_tree`, bead `fln-vm35`).
    pub order: usize,
}

/// Each `(declaration, scope)` pair's slot in its candidate list.
type Positions = OrdMap<(Name, Option<Name>), usize>;

/// The candidates of each class. Copies of the map share the lists too.
type Candidates = OrdMap<Name, std::sync::Arc<Vec<InstanceEntry>>>;

/// Both journals folded in the order of their rows, hidden rows included: what the next row is
/// added to. Copies share their entries, so the fold of a journal with one more row costs the row.
#[derive(Debug, Clone, Default)]
struct Fold {
    registry: InstanceRegistry,
    positions: Positions,
    /// The instances declared here rather than activated from an import.
    native: OrdSet<Name>,
}

/// A fold of a valid prefix, and the lengths of the prefixes it covers.
type PrefixSeed = (std::sync::Arc<Fold>, (usize, usize));

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct InstanceRegistry {
    classes: OrdSet<Name>,
    instances: Candidates,
    imported: imported::Metadata,
    /// Dormant namespace registrations, in their original journal order.
    scoped: OrdMap<Name, Candidates>,
    /// Last registration event of each `(declaration, persistent scope)` pair.
    /// Priority updates preserve search order but still clear a prior lexical
    /// erasure, so their event position is distinct from `InstanceEntry::order`.
    updates: OrdMap<(Name, Option<Name>), usize>,
    /// Class identity established while validating each ordinary journal row.
    /// Cross-journal checks must not re-resolve hidden implementation declarations
    /// through the logical environment after validating their imported rows.
    instance_classes: OrdMap<Name, Name>,
    /// Erased global/local rows retained only for `native_instances`: erasure
    /// changes candidate availability, never a declaration's reducibility.
    inactive: Vec<InstanceEntry>,
    /// Registration-time metadata of active local instances. Reducibility
    /// changes cannot replace these keys with a newly derived or fallback path.
    local_indices: BTreeMap<Name, Option<std::sync::Arc<export::DerivedIndex>>>,
    /// A missing entry is a legacy row; a present `None` records that indexing
    /// was unsupported at registration and must not be retried in a later epoch.
    captured_indices: OrdMap<Name, Option<std::sync::Arc<export::DerivedIndex>>>,
    /// The pin's discrimination tree over `imported`, built on first use.
    index: discr_tree::IndexCell,
}

/// What a row of the journal says, as far as that can be told without the rows before it.
enum Row {
    Class(Name),
    Instance {
        class: Name,
        declaration: Name,
        priority: u32,
        /// 1 registers an instance that is not there yet, 2 an instance, 3 a scoped one.
        operation: u8,
        /// The class of the declaration's type.
        of: Result<Name, InstanceRegistryError>,
        /// The scope and the registration-time model, for an instance of `class`.
        rest: Result<InstanceRest, InstanceRegistryError>,
    },
}

/// A scope, and the model of a row that has one.
type InstanceRest = (Option<Name>, Option<Option<export::DerivedIndex>>);

impl Row {
    fn read(env: &Environment, payload: &[u8]) -> Result<Self, InstanceRegistryError> {
        if payload.len() > MAX_ENTRY_BYTES {
            return Err(InstanceRegistryError::Limit);
        }
        let mut bytes: &[u8] = payload;
        if take(&mut bytes, MAGIC.len())? != MAGIC {
            return Err(InstanceRegistryError::Malformed);
        }
        let tag = take(&mut bytes, 1)?[0];
        let class = read_name(&mut bytes)?;
        match tag {
            0 => {
                validate_class(env, &class)?;
                if !bytes.is_empty() {
                    return Err(InstanceRegistryError::Malformed);
                }
                Ok(Self::Class(class))
            }
            // Tags 4/5/6 retain the same strict/global/scoped operations as
            // 1/2/3, with a registration-time model trailer. Old readers reject
            // these tags instead of silently deriving a different current path.
            1..=6 => {
                let operation = (tag - 1) % 3 + 1;
                let declaration = read_name(&mut bytes)?;
                let priority = u32::from_le_bytes(
                    take(&mut bytes, 4)?
                        .try_into()
                        .map_err(|_| InstanceRegistryError::Malformed)?,
                );
                let of = validate_instance(env, &declaration);
                let rest = Self::read_rest(env, &class, &declaration, tag, bytes);
                Ok(Self::Instance {
                    class,
                    declaration,
                    priority,
                    operation,
                    of,
                    rest,
                })
            }
            _ => Err(InstanceRegistryError::Malformed),
        }
    }

    fn read_rest(
        env: &Environment,
        class: &Name,
        declaration: &Name,
        tag: u8,
        mut bytes: &[u8],
    ) -> Result<InstanceRest, InstanceRegistryError> {
        let scope = if matches!(tag, 3 | 6) {
            Some(read_name(&mut bytes)?)
        } else {
            None
        };
        if scope.as_ref().is_some_and(Name::is_anonymous) {
            return Err(InstanceRegistryError::Malformed);
        }
        let captured = if tag >= 4 {
            let model = captured::read(&mut bytes)?;
            captured::validate(env, class, declaration, model.as_ref())?;
            Some(model)
        } else {
            None
        };
        if !bytes.is_empty() {
            return Err(InstanceRegistryError::Malformed);
        }
        Ok((scope, captured))
    }
}

fn extension_name() -> Name {
    Name::from_components(["FrankenLean", "sourceInstances", "v1"])
}
fn descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: extension_name(),
        merge: MergeSemantics::AppendOrdered,
        checkpoint: CheckpointSemantics::FullJournal,
        provenance: PayloadProvenance::Understood,
    }
}

/// Syntactic result head, bounded and metadata-transparent. Alias class heads
/// require normalization by the elaborator, not a guess by the registry.
pub fn result_head(expr: &Expr) -> Option<Name> {
    let mut current = expr;
    for _ in 0..MAX_ENTRY_BYTES {
        match current.node() {
            ExprNode::ForallE { body, .. } | ExprNode::MData { expr: body, .. } => current = body,
            ExprNode::App { f, .. } => current = f,
            ExprNode::Const { name, .. } => return Some(name.clone()),
            _ => return None,
        }
    }
    None
}

/// An instance type's binder telescope and class, with safe abbreviations
/// unfolded at the head: the registry half of instance search's
/// `instance_type`, at the same `UnificationTransparency::Abbreviations`
/// (safe, `Abbrev` hints, matching level arity). The Reference derives both the
/// instance key and its synthesis order from `forallMetaTelescopeReducing`
/// (vendored Meta/Instances.lean:107, 171), so `instDecidableEqBool :
/// DecidableEq Bool` is a `Decidable` instance: `DecidableEq α` abbreviates
/// `(a b : α) → Decidable (a = b)` (Prelude.lean:1011). A regular definition
/// is not unfolded, so an instance keyed through one stays a typed refusal.
pub fn instance_telescope(env: &Environment, type_: &Expr) -> Option<(Vec<BinderInfo>, Name)> {
    let mut remaining = MAX_ENTRY_BYTES;
    metered_instance_telescope(env, type_, &mut remaining).ok()
}

/// Registration, captured-index validation and default export must agree on
/// the binder positions even when a class is hidden under a let or abbreviation.
/// Delay substitutions until a bound variable is demanded at the head. Scope
/// links are arena indices so neither traversal nor drop recurses with depth.
fn metered_instance_telescope(
    env: &Environment,
    type_: &Expr,
    remaining: &mut usize,
) -> Result<(Vec<BinderInfo>, Name), InstanceRegistryError> {
    #[derive(Clone)]
    struct Closure {
        expr: Expr,
        scope: Option<usize>,
    }
    struct Binding {
        value: Option<Closure>,
        outer: Option<usize>,
    }

    let mut current = Closure {
        expr: type_.clone(),
        scope: None,
    };
    let mut arguments = Vec::new();
    let mut bindings = Vec::<Binding>::new();
    let mut binders = Vec::new();
    loop {
        spend(remaining)?;
        match current.expr.node() {
            ExprNode::App { f, a } => {
                arguments.push(Closure {
                    expr: a.clone(),
                    scope: current.scope,
                });
                current.expr = f.clone();
            }
            ExprNode::MData { expr, .. } => current.expr = expr.clone(),
            ExprNode::Const { name, levels } => match env.find(name) {
                Some(ConstantInfo::Defn(definition))
                    if definition.safety == DefinitionSafety::Safe
                        && definition.hints == ReducibilityHints::Abbrev
                        && definition.base.level_params.len() == levels.len() =>
                {
                    // Universe instantiation cannot change a head constant.
                    current = Closure {
                        expr: definition.value.clone(),
                        scope: None,
                    };
                }
                _ => return Ok((binders, name.clone())),
            },
            ExprNode::BVar { idx } => {
                let mut scope = current.scope;
                for index in 0..=*idx {
                    spend(remaining)?;
                    let binding = scope
                        .and_then(|slot| bindings.get(slot))
                        .ok_or(InstanceRegistryError::Malformed)?;
                    if index == *idx {
                        current = binding
                            .value
                            .clone()
                            .ok_or(InstanceRegistryError::Malformed)?;
                        break;
                    }
                    scope = binding.outer;
                }
            }
            node => {
                let (body, value) = match node {
                    ExprNode::ForallE {
                        body, binder_info, ..
                    } if arguments.is_empty() => {
                        binders.push(*binder_info);
                        (body, None)
                    }
                    ExprNode::Lam { body, .. } => (
                        body,
                        Some(arguments.pop().ok_or(InstanceRegistryError::Malformed)?),
                    ),
                    // A let captures its outer scope. It consumes no argument
                    // and contributes no position to the synthesis order.
                    ExprNode::LetE { value, body, .. } => (
                        body,
                        Some(Closure {
                            expr: value.clone(),
                            scope: current.scope,
                        }),
                    ),
                    _ => return Err(InstanceRegistryError::Malformed),
                };
                bindings.push(Binding {
                    value,
                    outer: current.scope,
                });
                current = Closure {
                    expr: body.clone(),
                    scope: Some(bindings.len() - 1),
                };
            }
        }
    }
}

fn spend(remaining: &mut usize) -> Result<(), InstanceRegistryError> {
    *remaining = remaining
        .checked_sub(1)
        .ok_or(InstanceRegistryError::Limit)?;
    Ok(())
}

/// Apply `args` to `function`, substituting through as many leading lambdas as
/// there are arguments and re-applying the rest.
fn beta(function: &Expr, args: &[Expr]) -> Option<Expr> {
    let mut body = function;
    let mut taken = 0;
    while taken < args.len() {
        let ExprNode::Lam { body: inner, .. } = body.node() else {
            break;
        };
        body = inner;
        taken += 1;
    }
    let result = body.subst_loose(0, &args[..taken]).ok()?;
    Some(args[taken..].iter().cloned().fold(result, Expr::app))
}

/// Reducibility needs the native instances after each batch of imports.
/// Retain the unfiltered, unsorted fold so later priority updates still
/// address the original slots, including rows hidden by a public projection.
pub(crate) struct InstanceReplay {
    env: Environment,
    fold: std::sync::Arc<Fold>,
}

fn unsorted_prefix_lengths(cached: &Environment, env: &Environment) -> Option<(usize, usize)> {
    // Require monotone declaration extension + identical metadata validation +
    // identical assumption set before reusing any previously validated prefix.
    if !env.preserves_extensions_from(cached, &[]) {
        return None;
    }
    // Validation may use the hidden implementation only for a contiguous
    // prefix of identical payload allocations. Equal bytes do not suffice.
    let length = |name: Name| {
        let Some(old) = cached.extension(&name) else {
            return Some(0);
        };
        let new = env.extension(&name)?;
        (old.descriptor == new.descriptor
            && old.len() <= new.len()
            && (new.shares_structural_prefix(old)
                || old
                    .entries()
                    .zip(new.entries())
                    .all(|(a, b)| std::sync::Arc::ptr_eq(&a.payload, &b.payload))))
        .then_some(old.len())
    };
    Some((length(extension_name())?, length(imported::name())?))
}

impl InstanceReplay {
    #[cfg(test)]
    fn prefix(&self, env: &Environment) -> Option<(usize, usize)> {
        unsorted_prefix_lengths(&self.env, env)
    }

    pub(crate) fn read(
        env: &Environment,
        previous: Option<Box<Self>>,
    ) -> Result<Box<Self>, InstanceRegistryError> {
        Ok(Box::new(Self {
            env: env.clone(),
            fold: InstanceRegistry::read_unsorted_arc_from(env, previous)?,
        }))
    }

    /// Each instance declared here with its class.
    fn native_classes(&self) -> impl Iterator<Item = (&Name, &Name)> {
        let classes = &self.fold.registry.instance_classes;
        let native = self.fold.native.iter();
        native.filter_map(|name| Some((name, classes.get(name)?)))
    }

    /// The instances declared here whose names and classes are visible.
    pub(crate) fn visible_native_instances(&self) -> OrdSet<Name> {
        // The unfiltered fold has one class per declaration, even if it
        // occurs in multiple scopes. When `metadata_validation` is absent,
        // every row was validated directly against `self.env` (or a monotone
        // ancestor), so every native declaration and class is guaranteed visible.
        if !self.env.has_imported_metadata_validation() {
            return self.fold.native.clone();
        }
        self.native_classes()
            .filter(|(name, class)| self.env.contains(name) && self.env.contains(class))
            .map(|(name, _)| name.clone())
            .collect()
    }

    pub(crate) fn hidden_native_instance_names(&self) -> BTreeSet<Name> {
        if !self.env.has_imported_metadata_validation() {
            return BTreeSet::new();
        }
        self.native_classes()
            .flat_map(|(name, class)| [name, class])
            .filter(|name| !self.env.contains(name))
            .cloned()
            .collect()
    }
}

impl InstanceRegistry {
    pub fn read(env: &Environment) -> Result<Self, InstanceRegistryError> {
        Self::read_arc(env).map(|arc| (*arc).clone())
    }

    /// Borrow a thread-locally cached `Arc<InstanceRegistry>` reused in `O(1)`
    /// across monotone fresh-name declaration extensions whose instance
    /// journals and metadata validation are unchanged and no previously hidden
    /// name became visible.
    pub fn read_arc(env: &Environment) -> Result<std::sync::Arc<Self>, InstanceRegistryError> {
        Self::read_shared_with_hidden_names(env).map(|(reg, _)| reg)
    }

    pub(crate) fn read_shared_with_hidden_names(
        env: &Environment,
    ) -> Result<(std::sync::Arc<Self>, std::sync::Arc<BTreeSet<Name>>), InstanceRegistryError> {
        let [inst_ext, imp_ext] = Self::journal_names();
        let inst_exts = [&inst_ext, &imp_ext];
        if let Some(hit) = SHARED_UNSCOPED
            .try_with(|cell| {
                let mut kept = cell.borrow_mut();
                let at = kept.iter_mut().rposition(|entry| {
                    shared_env_matches_pair(
                        &entry.base_env,
                        &mut entry.last_env,
                        &entry.hidden_names,
                        &inst_exts,
                        env,
                    )
                })?;
                kept[at..].rotate_left(1);
                let entry = kept.last()?;
                Some((
                    std::sync::Arc::clone(&entry.registry),
                    std::sync::Arc::clone(&entry.hidden_names),
                ))
            })
            .ok()
            .flatten()
        {
            return Ok(hit);
        }
        let fold = Self::read_unsorted_arc_from(env, None)?;
        let earlier = SHARED_UNSCOPED
            .try_with(|cell| {
                let kept = cell.borrow();
                kept.iter().rfind(|entry| entry.goes_on_in(env)).cloned()
            })
            .ok()
            .flatten();
        let (view, hidden_names) = Self::view(env, &fold.registry, earlier.as_ref());
        let registry = std::sync::Arc::new(view);
        let _ = SHARED_UNSCOPED.try_with(|cell| {
            let mut kept = cell.borrow_mut();
            if kept.len() >= MAX_SHARED_ENTRIES {
                let given_up = to_give_up(kept.iter().map(|kept| &kept.base_env));
                kept.remove(given_up);
            }
            kept.push(SharedUnscopedEntry {
                base_env: env.clone(),
                last_env: env.clone(),
                hidden_names: std::sync::Arc::clone(&hidden_names),
                fold,
                registry: std::sync::Arc::clone(&registry),
            });
        });
        Ok((registry, hidden_names))
    }

    pub(crate) fn journal_names() -> [Name; 2] {
        [extension_name(), imported::name()]
    }

    /// The rows of `fold` whose names are visible in `env`, each class's candidates in search
    /// order, and the names that are not. Every entry is answered for by itself, so of the view
    /// that `earlier` holds only what changed in the fold since is looked at again.
    fn view(
        env: &Environment,
        fold: &Self,
        earlier: Option<&SharedUnscopedEntry>,
    ) -> (Self, std::sync::Arc<BTreeSet<Name>>) {
        let none = Self::default();
        let (old, before, mut hidden_names) = match earlier {
            Some(entry) => (
                &entry.fold.registry,
                entry.registry.as_ref(),
                std::sync::Arc::clone(&entry.hidden_names),
            ),
            None => (&none, &none, std::sync::Arc::default()),
        };
        let mut out = fold.clone();
        let sorted = |mut entries: Vec<InstanceEntry>| {
            entries.sort_by(|a, b| {
                b.priority
                    .cmp(&a.priority)
                    .then_with(|| b.order.cmp(&a.order))
            });
            Some(std::sync::Arc::new(entries))
        };
        // When `metadata_validation` is absent, every class and instance row in
        // `fold` was validated directly against `env` (or a monotone
        // ancestor), so all ~50k visibility checks are guaranteed true.
        if !env.has_imported_metadata_validation() {
            out.instances =
                fold.instances
                    .projected(&old.instances, &before.instances, |_, rows| {
                        sorted(rows.to_vec())
                    });
        } else {
            let hidden = std::cell::RefCell::new(BTreeSet::new());
            let visible = |name: &Name| {
                let visible = env.contains(name);
                if !visible {
                    hidden.borrow_mut().insert(name.clone());
                }
                visible
            };
            let visible_rows = |class: &Name, rows: &[InstanceEntry]| -> Vec<InstanceEntry> {
                let class_visible = rows.is_empty() || visible(class);
                let rows = rows.iter().filter(|row| visible(&row.declaration));
                rows.filter(|_| class_visible).cloned().collect()
            };
            let both = |name: &Name, class: &Name| {
                let (name_visible, class_visible) = (visible(name), visible(class));
                (name_visible && class_visible).then(|| class.clone())
            };
            out.classes = fold
                .classes
                .projected(&old.classes, &before.classes, visible);
            out.instances =
                fold.instances
                    .projected(&old.instances, &before.instances, |class, rows| {
                        sorted(visible_rows(class, rows))
                    });
            out.scoped = fold
                .scoped
                .projected(&old.scoped, &before.scoped, |_, classes| {
                    let rows = |(class, rows): (&Name, &std::sync::Arc<Vec<InstanceEntry>>)| {
                        let rows = visible_rows(class, rows);
                        (class.clone(), std::sync::Arc::new(rows))
                    };
                    Some(classes.iter().map(rows).collect())
                });
            let (imported, old_imported, before_imported) =
                (&fold.imported, &old.imported, &before.imported);
            out.imported = imported::Metadata {
                classes: imported.classes.projected(
                    &old_imported.classes,
                    &before_imported.classes,
                    |name, parameters| visible(name).then(|| parameters.clone()),
                ),
                instances: imported.instances.projected(
                    &old_imported.instances,
                    &before_imported.instances,
                    |name, parameters| visible(name).then(|| parameters.clone()),
                ),
                scopes: imported.scopes.projected(
                    &old_imported.scopes,
                    &before_imported.scopes,
                    |name, scopes| visible(name).then(|| scopes.clone()),
                ),
                instance_classes: imported.instance_classes.projected(
                    &old_imported.instance_classes,
                    &before_imported.instance_classes,
                    both,
                ),
            };
            out.instance_classes = fold.instance_classes.projected(
                &old.instance_classes,
                &before.instance_classes,
                both,
            );
            out.updates = fold
                .updates
                .projected(&old.updates, &before.updates, |(name, _), at| {
                    visible(name).then_some(*at)
                });
            out.captured_indices = fold.captured_indices.projected(
                &old.captured_indices,
                &before.captured_indices,
                |name, index| visible(name).then(|| index.clone()),
            );
            let mut hidden = hidden.into_inner();
            if !hidden.is_empty() {
                std::sync::Arc::make_mut(&mut hidden_names).append(&mut hidden);
            }
        }
        out.index = discr_tree::IndexCell::after(before);
        (out, hidden_names)
    }

    /// [`Self::read`] before candidates are put in search order, with the slot of
    /// every registered declaration: the state [`Self::apply_row`] extends.
    fn read_unsorted(env: &Environment) -> Result<(Self, Positions), InstanceRegistryError> {
        let fold = Self::read_unsorted_arc_from(env, None)?;
        Ok((fold.registry.clone(), fold.positions.clone()))
    }

    /// Shared unfiltered/unsorted fold backing both [`Self::read_arc`] and
    /// [`InstanceReplay::read`] so the first full journal validation is reused
    /// in `O(1)` by both typeclass synthesis and `reducibility::table`.
    fn read_unsorted_arc_from(
        env: &Environment,
        previous: Option<Box<InstanceReplay>>,
    ) -> Result<std::sync::Arc<Fold>, InstanceRegistryError> {
        let [inst_ext, imp_ext] = Self::journal_names();
        let inst_exts = [&inst_ext, &imp_ext];
        // Fast path 1: caller-supplied replay already has exact journals.
        if let Some(prior) = previous.as_ref()
            && env.preserves_extensions_from(&prior.env, &inst_exts)
        {
            record_shared_unsorted(env, &prior.fold, &inst_exts);
            return Ok(std::sync::Arc::clone(&prior.fold));
        }
        // Fast path 2: thread-local unsorted LRU cache already has exact journals
        // (preserving earliest ancestor across speculative/auxiliary sibling forks).
        if let Some(hit) = SHARED_UNSORTED
            .try_with(|cell| {
                let mut borrow = cell.borrow_mut();
                let pos = borrow.iter_mut().rposition(|entry| {
                    if entry.last_env.has_same_snapshot(env) {
                        return true;
                    }
                    if env.preserves_extensions_from(&entry.last_env, &inst_exts)
                        || env.preserves_extensions_from(&entry.base_env, &inst_exts)
                    {
                        entry.last_env = env.clone();
                        return true;
                    }
                    false
                })?;
                let last_idx = borrow.len() - 1;
                if pos != last_idx {
                    let entry = borrow.remove(pos);
                    borrow.push(entry);
                }
                Some(std::sync::Arc::clone(&borrow.last()?.fold))
            })
            .ok()
            .flatten()
        {
            return Ok(hit);
        }

        let Some(extension) = env.extension(&extension_name()) else {
            let metadata = imported::read_from(env, imported::Metadata::default(), 0)?;
            if !metadata.classes.is_empty() || !metadata.instances.is_empty() {
                return Err(InstanceRegistryError::Malformed);
            }
            let empty = std::sync::Arc::new(Fold::default());
            record_shared_unsorted(env, &empty, &inst_exts);
            return Ok(empty);
        };
        if extension.descriptor != descriptor() {
            return Err(InstanceRegistryError::Malformed);
        }
        if extension.len() > MAX_ROWS {
            return Err(InstanceRegistryError::Limit);
        }

        // Prefix path: pick the longer valid prefix between `previous` and all
        // entries in `SHARED_UNSORTED` (checking both `last_env` and `base_env`).
        let prior_seed = previous.and_then(|prior| {
            let starts = unsorted_prefix_lengths(&prior.env, env)?;
            Some((prior.fold, starts))
        });
        let shared_seed = SHARED_UNSORTED
            .try_with(|cell| {
                let borrow = cell.borrow();
                let mut best: Option<PrefixSeed> = None;
                for entry in borrow.iter() {
                    let starts = unsorted_prefix_lengths(&entry.last_env, env)
                        .or_else(|| unsorted_prefix_lengths(&entry.base_env, env));
                    if let Some(starts) = starts
                        && best
                            .as_ref()
                            .is_none_or(|b| starts.0 + starts.1 > b.1.0 + b.1.1)
                    {
                        best = Some((std::sync::Arc::clone(&entry.fold), starts));
                    }
                }
                best
            })
            .ok()
            .flatten();
        let best_seed = match (prior_seed, shared_seed) {
            (Some(a), Some(b)) => {
                if a.1.0 + a.1.1 >= b.1.0 + b.1.1 {
                    Some(a)
                } else {
                    Some(b)
                }
            }
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };

        let (seed, (ordinary_start, imported_start)) = best_seed.unwrap_or_default();
        let Fold {
            registry: mut out,
            mut positions,
            mut native,
        } = (*seed).clone();
        let seed = &seed.registry;
        // Keep a stable slot per declaration. Attribute updates replace its
        // priority in place, just as the Reference's DiscrTree.insertVal does;
        // re-registering an existing instance does not make it a newer peer.
        let journal = extension_name();
        let rows = env.metadata_validation_entries(&journal);
        for (order, row) in fln_parse::shares::read_rows(
            rows.enumerate().skip(ordinary_start),
            256,
            |(order, (entry, validation))| (order, Row::read(validation, &entry.payload)),
        ) {
            out.record(row?, &mut positions, order)?;
        }
        out.imported = imported::read_from(env, out.imported, imported_start)?;
        for (name, ..) in out.instance_classes.changes(&seed.instance_classes) {
            native.insert(name.clone());
        }
        for (name, ..) in out.imported.instances.changes(&seed.imported.instances) {
            native.remove(name);
        }
        for (name, ..) in out.instance_classes.changes(&seed.instance_classes) {
            if out.imported.instances.contains_key(name) {
                native.remove(name);
            }
        }
        // Recheck agreement across both complete journals. An update on
        // one side can invalidate an earlier row on the other, so every name is
        // checked of which either journal says something else than in the seed.
        // Classes and candidates are never taken away.
        let changed = out.imported.classes.changes(&seed.imported.classes);
        if let Some(name) = changed
            .map(|(name, ..)| name)
            .filter(|name| !out.classes.contains(name))
            .min()
        {
            return Err(InstanceRegistryError::UnknownClass(name.clone()));
        }
        let mut changed: Vec<&Name> = (out.imported.instances)
            .changes(&seed.imported.instances)
            .map(|(name, ..)| name)
            .chain(
                (out.imported.instance_classes)
                    .changes(&seed.imported.instance_classes)
                    .map(|(name, ..)| name),
            )
            .chain(
                (out.imported.scopes)
                    .changes(&seed.imported.scopes)
                    .map(|(name, ..)| name),
            )
            .chain(
                (out.instance_classes)
                    .changes(&seed.instance_classes)
                    .map(|(name, ..)| name),
            )
            .chain(
                (out.captured_indices)
                    .changes(&seed.captured_indices)
                    .map(|(name, ..)| name),
            )
            .collect();
        // Each of the maps gives its names in this order.
        changed.sort_by(|a, b| a.quick_cmp(b));
        changed.dedup();
        let refused = fln_parse::shares::read_rows(changed.into_iter(), 256, |name| {
            out.journals_agree_on(name).err().map(|error| (name, error))
        });
        if let Some((_, error)) = (refused.into_iter().flatten()).min_by_key(|(name, _)| *name) {
            return Err(error);
        }
        let fold = std::sync::Arc::new(Fold {
            registry: out,
            positions,
            native,
        });
        record_shared_unsorted(env, &fold, &inst_exts);
        Ok(fold)
    }

    /// Whether what the imported journal says of the instance `name` agrees with the ordinary one.
    fn journals_agree_on(&self, name: &Name) -> Result<(), InstanceRegistryError> {
        let Some(parameters) = self.imported.instances.get(name) else {
            return Ok(());
        };
        let class = self
            .imported
            .instance_classes
            .get(name)
            .ok_or(InstanceRegistryError::Malformed)?;
        if !self.classes.contains(class) {
            return Err(InstanceRegistryError::UnknownClass(class.clone()));
        }
        if self.instance_classes.get(name) != Some(class) {
            return Err(InstanceRegistryError::Malformed);
        }
        let scopes = self
            .imported
            .scopes
            .get(name)
            .ok_or(InstanceRegistryError::Malformed)?;
        for scope in scopes {
            let present = match scope {
                Some(namespace) => self
                    .scoped
                    .get(namespace)
                    .and_then(|classes| classes.get(class))
                    .is_some_and(|rows| rows.iter().any(|row| &row.declaration == name)),
                None => self
                    .instances
                    .get(class)
                    .is_some_and(|rows| rows.iter().any(|row| &row.declaration == name)),
            };
            if !present {
                return Err(InstanceRegistryError::Malformed);
            }
        }
        if let Some(captured) = self.captured_instance_index(name)
            && captured.is_none_or(|captured| {
                captured.keys != parameters.keys || captured.synth_order != parameters.synth_order
            })
        {
            return Err(InstanceRegistryError::Malformed);
        }
        Ok(())
    }

    /// Validate one journal row and fold it into the registry, as [`Self::read`]
    /// does for each row in journal order. `order` is the row's journal index.
    fn apply_row(
        &mut self,
        env: &Environment,
        positions: &mut Positions,
        order: usize,
        payload: &[u8],
    ) -> Result<(), InstanceRegistryError> {
        self.record(Row::read(env, payload)?, positions, order)
    }

    /// Check a row against the rows before it, and fold it in.
    fn record(
        &mut self,
        row: Row,
        positions: &mut Positions,
        order: usize,
    ) -> Result<(), InstanceRegistryError> {
        match row {
            Row::Class(class) => {
                if !self.classes.insert(class) {
                    return Err(InstanceRegistryError::Malformed);
                }
            }
            Row::Instance {
                class,
                declaration,
                priority,
                operation,
                of,
                rest,
            } => {
                if !self.classes.contains(&class) || of? != class {
                    return Err(InstanceRegistryError::Malformed);
                }
                if operation == 1 && self.instance_classes.contains_key(&declaration) {
                    return Err(InstanceRegistryError::Malformed);
                }
                if self
                    .instance_classes
                    .get(&declaration)
                    .is_some_and(|previous| previous != &class)
                {
                    return Err(InstanceRegistryError::Malformed);
                }
                self.instance_classes
                    .insert(declaration.clone(), class.clone());
                let (scope, captured) = rest?;
                if let Some(model) = captured {
                    if self
                        .captured_instance_index(&declaration)
                        .is_some_and(|previous| {
                            !matches!((previous, model.as_ref()),
                            (Some(previous), Some(model)) if previous == model)
                        })
                    {
                        return Err(InstanceRegistryError::Malformed);
                    }
                    self.captured_indices
                        .insert(declaration.clone(), model.map(std::sync::Arc::new));
                }
                let entries = match &scope {
                    Some(scope) => self.scoped.or_default(scope.clone()).or_default(class),
                    None => self.instances.or_default(class),
                };
                let entries = std::sync::Arc::make_mut(entries);
                let key = (declaration.clone(), scope);
                self.updates.insert(key.clone(), order);
                if let Some(&slot) = positions.get(&key) {
                    if operation == 1 {
                        return Err(InstanceRegistryError::Malformed);
                    }
                    let previous: &mut InstanceEntry = entries
                        .get_mut(slot)
                        .ok_or(InstanceRegistryError::Malformed)?;
                    if previous.declaration != declaration {
                        return Err(InstanceRegistryError::Malformed);
                    }
                    previous.priority = priority;
                } else {
                    positions.insert(key, entries.len());
                    entries.push(InstanceEntry {
                        declaration,
                        priority,
                        order,
                    });
                }
            }
        }
        Ok(())
    }
    pub fn is_class(&self, name: &Name) -> bool {
        self.classes.contains(name)
    }
    /// Whether this already validated view currently offers the declaration.
    /// Dormant scoped registrations, erased instances, and default-only
    /// candidates are not active ordinary instances.
    pub fn is_instance(&self, declaration: &Name) -> bool {
        self.instances
            .values()
            .flat_map(|rows| rows.iter())
            .any(|row| &row.declaration == declaration)
    }

    /// [`Self::is_instance`] for a registry read from an environment, which nobody changes.
    pub(crate) fn has_active_instance(&self, declaration: &Name) -> bool {
        self.index.names(self).contains(declaration)
    }

    pub fn candidates(&self, class: &Name) -> &[InstanceEntry] {
        self.instances
            .get(class)
            .map_or(&[], |rows| rows.as_slice())
    }
    /// Conservative candidates for a structural goal in this exact active view.
    /// Metavariables are wildcards; unreadable or exhausted query keys retain
    /// candidates. This is the same index used by ordinary instance search,
    /// and proves only possible applicability, never successful synthesis.
    pub fn potential_candidates<'a>(
        &'a self,
        env: &Environment,
        class: &Name,
        goal: &Expr,
        work_left: &mut usize,
    ) -> Result<Vec<&'a InstanceEntry>, InstanceRegistryError> {
        *work_left = work_left
            .checked_sub(self.candidates(class).len())
            .ok_or(InstanceRegistryError::Limit)?;
        let index = self.instance_index(env, work_left)?;
        Ok(index.narrow(
            env,
            &crate::lctx::LocalContext::new(),
            goal,
            self.candidates(class),
        ))
    }
    /// The pin's discrimination tree over imported paths and supported native
    /// models. Derivation reads the admitted environment, spends caller work,
    /// and publishes the cache only after the complete active view succeeds.
    pub(crate) fn instance_index(
        &self,
        env: &Environment,
        work_left: &mut usize,
    ) -> Result<&discr_tree::InstanceIndex, InstanceRegistryError> {
        self.index.get(self, env, work_left)
    }
    /// [`Self::instance_index`] for a search. As at the pin, which keeps this index with the
    /// environment, it costs the command that asks first nothing: all threads that elaborate a
    /// file share it, and which of them asks first is chance.
    pub(crate) fn search_index(
        &self,
        env: &Environment,
    ) -> Result<&discr_tree::InstanceIndex, InstanceRegistryError> {
        const MOST_WORK: usize = 2_000_000;
        self.instance_index(env, &mut MOST_WORK.clone())
    }
    pub fn imported_class_parameters(&self, class: &Name) -> Option<&imported::ClassParameters> {
        self.imported.classes.get(class)
    }
    pub(crate) fn local_instance_index(&self, declaration: &Name) -> Option<&export::DerivedIndex> {
        self.local_indices
            .get(declaration)
            .and_then(Option::as_deref)
    }
    pub(crate) fn local_registration_index(
        &self,
        declaration: &Name,
    ) -> Option<Option<&export::DerivedIndex>> {
        self.local_indices.get(declaration).map(Option::as_deref)
    }
    pub(crate) fn captured_instance_index(
        &self,
        declaration: &Name,
    ) -> Option<Option<&export::DerivedIndex>> {
        self.captured_indices.get(declaration).map(Option::as_deref)
    }
    pub fn imported_instance_parameters(
        &self,
        name: &Name,
    ) -> Option<&imported::InstanceParameters> {
        self.imported.instances.get(name)
    }

    /// Instances declared here rather than activated from an import, scoped ones
    /// included. The pin's `instance` command marks each `implicitReducible`
    /// (vendored `src/Lean/Meta/Instances.lean`, `addInstance` for the command);
    /// an imported instance's status is its module's own `reducibilityCore` entry.
    pub fn native_instances(&self) -> impl Iterator<Item = &Name> {
        let mut seen = BTreeSet::new();
        let active = self.instances.in_key_order().into_iter();
        let scoped = self.scoped.in_key_order().into_iter();
        active
            .chain(scoped.flat_map(|(_, classes)| classes.in_key_order()))
            .flat_map(|(_, rows)| rows.iter())
            .chain(self.inactive.iter())
            .map(|entry| &entry.declaration)
            .filter(move |name| !self.imported.instances.contains_key(*name) && seen.insert(*name))
    }

    /// Namespaces with dormant instances. Opening names and activating scoped
    /// registrations are separate operations on the source-scope plane.
    pub fn instance_namespaces(&self) -> impl Iterator<Item = &Name> {
        self.scoped.in_key_order().into_iter().map(|(name, _)| name)
    }

    fn is_scoped_instance(&self, declaration: &Name) -> bool {
        self.scoped.values().any(|classes| {
            classes.values().any(|entries| {
                entries
                    .iter()
                    .any(|entry| &entry.declaration == declaration)
            })
        })
    }
}

fn validate_class(env: &Environment, name: &Name) -> Result<(), InstanceRegistryError> {
    if let Some(valid) = env.is_valid_instance_class(name) {
        return if valid {
            Ok(())
        } else {
            Err(InstanceRegistryError::InvalidClass(name.clone()))
        };
    }
    match env.find(name) {
        Some(ConstantInfo::Induct(value)) if !value.is_unsafe => Ok(()),
        Some(ConstantInfo::Axiom(value)) if !value.is_unsafe => Ok(()),
        _ => Err(InstanceRegistryError::InvalidClass(name.clone())),
    }
}
fn validate_instance(env: &Environment, name: &Name) -> Result<Name, InstanceRegistryError> {
    let mut remaining = MAX_ENTRY_BYTES;
    if let Some(fast) = env.base_instance_type_head(name, &mut remaining) {
        match fast {
            fln_env::base_layer::BaseInstanceTypeHead::UnsupportedDecl => {
                return Err(InstanceRegistryError::InvalidInstance(name.clone()));
            }
            fln_env::base_layer::BaseInstanceTypeHead::BudgetExhausted => {
                return Err(InstanceRegistryError::Limit);
            }
            fln_env::base_layer::BaseInstanceTypeHead::HeadConst(_binders, head_name) => {
                if env.is_safe_abbrev_defn(&head_name) == Some(false) {
                    return Ok(head_name);
                }
                // Safe Abbrev head (e.g. `class abbrev`): restore exact budget
                // and fall through to `metered_instance_telescope`.
                remaining = MAX_ENTRY_BYTES;
            }
        }
    } else {
        remaining = MAX_ENTRY_BYTES;
    }
    let info = env
        .find(name)
        .ok_or_else(|| InstanceRegistryError::UnknownDeclaration(name.clone()))?;
    if !instance_declaration_is_supported(info) {
        return Err(InstanceRegistryError::InvalidInstance(name.clone()));
    }
    metered_instance_telescope(env, &info.constant_val().type_, &mut remaining)
        .map(|(_, class)| class)
        .map_err(|error| match error {
            InstanceRegistryError::Malformed => {
                InstanceRegistryError::InvalidInstance(name.clone())
            }
            other => other,
        })
}

/// Shared by registration, journal replay and native/export index derivation.
fn instance_declaration_is_supported(info: &ConstantInfo) -> bool {
    // The pin's Meta.addInstance registers an admitted declaration by its
    // class-valued type, not by whether callers may use it in safe code.
    // Keep unsafe definitions as real candidates: silently skipping one could
    // change priority selection. Ordinary declaration admission still rejects
    // every safe consumer containing the selected unsafe dictionary. Partial
    // implementation companions and unsafe axioms/constructors remain outside
    // this registration door; no declaration is admitted or reclassified here.
    match info {
        ConstantInfo::Defn(value) => matches!(
            value.safety,
            DefinitionSafety::Safe | DefinitionSafety::Unsafe
        ),
        ConstantInfo::Thm(_) => true,
        ConstantInfo::Opaque(value) => !value.is_unsafe,
        ConstantInfo::Axiom(value) => !value.is_unsafe,
        // `class abbrev C := A` registers the constructor `C.mk` itself as the instance; at
        // the pin, `Std.Internal.Do.Assertion.mk` is one, so `import Std` carries it.
        ConstantInfo::Ctor(value) => !value.is_unsafe,
        _ => false,
    }
}

fn append(env: &Environment, payload: Vec<u8>) -> Result<Environment, InstanceRegistryError> {
    if payload.len() > MAX_ENTRY_BYTES {
        return Err(InstanceRegistryError::Limit);
    }
    let env = if env.extension(&extension_name()).is_none() {
        env.register_extension(descriptor())
            .map_err(|_| InstanceRegistryError::Malformed)?
    } else {
        env.clone()
    };
    if env
        .extension(&extension_name())
        .is_some_and(|state| state.len() >= MAX_ROWS)
    {
        return Err(InstanceRegistryError::Limit);
    }
    env.push_extension_entry(&extension_name(), payload)
        .map_err(|_| InstanceRegistryError::Malformed)
}

/// One elaboration's view of the instance registry. [`InstanceRegistry::read`]
/// re-parses and re-validates every journal row and every imported instance. The
/// elaborator asks it on each numeric literal, operator and coercion, so under an
/// imported closure every such query paid for every imported instance (fln-uyuz's
/// profile of the implicit-Init import). Each view is bound to the immutable
/// environment it was read from, not just journal digests and a constant count:
/// speculative branches can have equal counts and different declarations. Exact
/// environment equality also binds extension descriptors and imported metadata.
/// Shared persistent-map roots make an unchanged snapshot's comparison O(1),
/// without hashing the whole environment. Unrelated changes may cause a harmless
/// extra read. A failed read is never kept.
const MAX_CACHE_SNAPSHOTS: usize = 8;
/// Small bounded LRU over active scope sets so tactics that briefly activate a
/// namespace (such as `by_cases` activating `Classical`) do not thrash the outer
/// scope's warm `InstanceIndex` on every call.
const MAX_SCOPED_CACHE_ENTRIES: usize = crate::journal_memo::KEPT;

struct CachedUnscopedEntry {
    snapshots: Vec<Environment>,
    registry: std::sync::Arc<InstanceRegistry>,
}

struct CachedScopedEntry {
    snapshots: Vec<Environment>,
    scopes: scoped::ActiveScopes,
    registry: std::sync::Arc<InstanceRegistry>,
}

struct CachedDefaultsEntry {
    snapshots: Vec<Environment>,
    defaults: std::sync::Arc<Vec<defaults::DefaultInstance>>,
}

fn push_equivalent_snapshot(
    snapshots: &mut Vec<Environment>,
    before: &Environment,
    after: &Environment,
) {
    if !snapshots
        .iter()
        .any(|cached| cached.has_same_snapshot(before))
        || snapshots
            .iter()
            .any(|cached| cached.has_same_snapshot(after))
    {
        return;
    }
    if snapshots.len() >= MAX_CACHE_SNAPSHOTS {
        // Keep `snapshots[0]` (the base snapshot before nested proofs) so a
        // speculative trial rolling all the way back still hits in O(1).
        snapshots.remove(1);
    }
    snapshots.push(after.clone());
}

#[derive(Clone, Default)]
pub(crate) struct RegistryCache {
    last: std::sync::Arc<std::sync::Mutex<Option<CachedUnscopedEntry>>>,
    /// Recent [`InstanceRegistry::read_with_scopes`] views, keyed also by the scopes they read.
    scoped: std::sync::Arc<std::sync::Mutex<Vec<CachedScopedEntry>>>,
    /// Cached [`defaults::read`] rows, invalidated on any environment extension change.
    defaults: std::sync::Arc<std::sync::Mutex<Option<CachedDefaultsEntry>>>,
}

impl std::fmt::Debug for RegistryCache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("RegistryCache").finish()
    }
}

/// Identity of the native row journal and the imported metadata journal only.
/// This does not identify the declarations against which rows are validated:
/// equal journal digests and constant counts can describe different branches.
/// A cached validated view must also be bound to its environment.
#[cfg(test)]
pub(crate) fn registry_identity(env: &Environment) -> (Option<[u8; 32]>, Option<[u8; 32]>) {
    (
        env.extension(&extension_name())
            .map(|extension| extension.content_digest().0),
        imported::journal_digest(env),
    )
}

const MAX_SHARED_ENTRIES: usize = crate::journal_memo::KEPT;

#[derive(Clone)]
struct SharedUnsortedEntry {
    base_env: Environment,
    last_env: Environment,
    fold: std::sync::Arc<Fold>,
}

#[derive(Clone)]
struct SharedUnscopedEntry {
    base_env: Environment,
    last_env: Environment,
    hidden_names: std::sync::Arc<BTreeSet<Name>>,
    /// What `registry` is a view of.
    fold: std::sync::Arc<Fold>,
    registry: std::sync::Arc<InstanceRegistry>,
}

impl SharedUnscopedEntry {
    /// Whether each entry of the view would come out the same in `env`, as long as the fold says
    /// the same of it there.
    fn goes_on_in(&self, env: &Environment) -> bool {
        let anchor = &self.last_env;
        match (
            anchor.has_imported_metadata_validation(),
            env.has_imported_metadata_validation(),
        ) {
            // Neither view leaves anything out.
            (false, false) => true,
            (true, true) => {
                env.has_same_metadata_validation(anchor)
                    && env.is_declaration_extension_of(anchor)
                    && env.hidden_names_still_absent(anchor, &self.hidden_names)
            }
            _ => false,
        }
    }
}

struct SharedScopedEntry {
    base_env: Environment,
    last_env: Environment,
    hidden_names: std::sync::Arc<BTreeSet<Name>>,
    scopes: scoped::ActiveScopes,
    registry: std::sync::Arc<InstanceRegistry>,
}

struct SharedDefaultsEntry {
    base_env: Environment,
    last_env: Environment,
    hidden_names: std::sync::Arc<BTreeSet<Name>>,
    defaults: std::sync::Arc<Vec<defaults::DefaultInstance>>,
}

thread_local! {
    /// Cross-command thread-local LRU cache of the unfiltered/unsorted fold shared
    /// between `InstanceRegistry::read_arc` and `InstanceReplay::read` (used by
    /// `reducibility::table`) so both consume one single journal validation and
    /// retain the earliest ancestor across speculative/auxiliary sibling forks.
    static SHARED_UNSORTED: std::cell::RefCell<Vec<SharedUnsortedEntry>> =
        const { std::cell::RefCell::new(Vec::new()) };
    /// Cross-command thread-local cache of validated `InstanceRegistry` (and
    /// its warm `InstanceIndex` `OnceLock` discrimination tree) across monotone
    /// fresh-name declaration extensions and sibling forks of its base ancestor.
    /// The commands of a `module` file ask by turns in its two worlds. The entry used
    /// last is at the end.
    static SHARED_UNSCOPED: std::cell::RefCell<Vec<SharedUnscopedEntry>> =
        const { std::cell::RefCell::new(Vec::new()) };
    static SHARED_SCOPED: std::cell::RefCell<Vec<SharedScopedEntry>> =
        const { std::cell::RefCell::new(Vec::new()) };
    static SHARED_DEFAULTS: std::cell::RefCell<Vec<SharedDefaultsEntry>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// Read what [`hand_over`] hands over. `replay` gets the fold that the reducibility table reads
/// too, as soon as it is there.
pub(crate) fn read_for_hand_over(
    env: &Environment,
    replay: impl FnOnce(Box<InstanceReplay>),
) -> Option<std::sync::Arc<InstanceRegistry>> {
    replay(InstanceReplay::read(env, None).ok()?);
    let (registry, _) = InstanceRegistry::read_shared_with_hidden_names(env).ok()?;
    Some(registry)
}

/// What this thread has kept, for the threads that call the result ([`crate::warm`]).
pub(crate) fn hand_over() -> crate::warm::Installer {
    let unsorted = SHARED_UNSORTED.with_borrow(Clone::clone);
    let unscoped = SHARED_UNSCOPED.with_borrow(Clone::clone);
    Box::new(move || {
        SHARED_UNSORTED.set(unsorted.clone());
        SHARED_UNSCOPED.set(unscoped.clone());
    })
}

fn shared_env_matches(
    cached: &Environment,
    hidden: &BTreeSet<Name>,
    ext_names: &[&Name],
    env: &Environment,
) -> bool {
    cached.has_same_snapshot(env)
        || (env.preserves_extensions_from(cached, ext_names)
            && env.hidden_names_still_absent(cached, hidden))
}

fn shared_env_matches_pair(
    base_env: &Environment,
    last_env: &mut Environment,
    hidden: &BTreeSet<Name>,
    ext_names: &[&Name],
    env: &Environment,
) -> bool {
    if last_env.has_same_snapshot(env) {
        return true;
    }
    if shared_env_matches(last_env, hidden, ext_names, env)
        || shared_env_matches(base_env, hidden, ext_names, env)
    {
        *last_env = env.clone();
        return true;
    }
    false
}

fn record_shared_unsorted(env: &Environment, fold: &std::sync::Arc<Fold>, inst_exts: &[&Name]) {
    let _ = SHARED_UNSORTED.try_with(|cell| {
        let mut borrow = cell.borrow_mut();
        if let Some(pos) = borrow.iter_mut().rposition(|entry| {
            std::sync::Arc::ptr_eq(&entry.fold, fold)
                && (env.preserves_extensions_from(&entry.last_env, inst_exts)
                    || env.preserves_extensions_from(&entry.base_env, inst_exts))
        }) {
            borrow[pos].last_env = env.clone();
            let last_idx = borrow.len() - 1;
            if pos != last_idx {
                let entry = borrow.remove(pos);
                borrow.push(entry);
            }
            return;
        }
        if borrow.len() >= MAX_SHARED_ENTRIES {
            let given_up = to_give_up(borrow.iter().map(|kept| &kept.base_env));
            borrow.remove(given_up);
        }
        borrow.push(SharedUnsortedEntry {
            base_env: env.clone(),
            last_env: env.clone(),
            fold: std::sync::Arc::clone(fold),
        });
    });
}

impl RegistryCache {
    /// Carry cached registries (and their warm `InstanceIndex` cells) across a
    /// strict single-declaration monotone extension (e.g. `expose_auxiliary_declaration`)
    /// whose extensions and metadata validation are unchanged. Every prior
    /// declaration, class, instance, and scoped registration remains identical.
    pub(crate) fn advance_for_new_declaration(&self, before: &Environment, after: &Environment) {
        if !before.has_same_extensions(after)
            || !before.has_same_metadata_validation(after)
            || after.len() <= before.len()
        {
            return;
        }
        {
            let mut guard = self
                .last
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            for entry in guard.iter_mut() {
                push_equivalent_snapshot(&mut entry.snapshots, before, after);
            }
        }
        {
            let mut guard = self
                .scoped
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            for entry in guard.iter_mut() {
                push_equivalent_snapshot(&mut entry.snapshots, before, after);
            }
        }
        {
            let mut guard = self
                .defaults
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            for entry in guard.iter_mut() {
                push_equivalent_snapshot(&mut entry.snapshots, before, after);
            }
        }
    }

    pub(crate) fn read_defaults(
        &self,
        env: &Environment,
    ) -> Result<std::sync::Arc<Vec<defaults::DefaultInstance>>, InstanceRegistryError> {
        {
            let guard = self
                .defaults
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if let Some(entry) = guard.as_ref()
                && entry
                    .snapshots
                    .iter()
                    .any(|cached| cached.has_same_snapshot(env))
            {
                return Ok(std::sync::Arc::clone(&entry.defaults));
            }
        }
        let [inst_ext, imp_ext] = InstanceRegistry::journal_names();
        let def_ext = defaults::journal_name();
        let def_exts = [&inst_ext, &imp_ext, &def_ext];
        if let Some(hit) = SHARED_DEFAULTS.with_borrow_mut(|kept| {
            let at = kept.iter_mut().rposition(|entry| {
                shared_env_matches_pair(
                    &entry.base_env,
                    &mut entry.last_env,
                    &entry.hidden_names,
                    &def_exts,
                    env,
                )
            })?;
            kept[at..].rotate_left(1);
            Some(std::sync::Arc::clone(&kept.last()?.defaults))
        }) {
            let mut guard = self
                .defaults
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            *guard = Some(CachedDefaultsEntry {
                snapshots: vec![env.clone()],
                defaults: std::sync::Arc::clone(&hit),
            });
            return Ok(hit);
        }
        let (registry, hidden_names) = self.read_with_hidden_names(env)?;
        let defaults = std::sync::Arc::new(defaults::read_with_registry(env, &registry)?);
        SHARED_DEFAULTS.with_borrow_mut(|kept| {
            if kept.len() >= MAX_SHARED_ENTRIES {
                let given_up = to_give_up(kept.iter().map(|kept| &kept.base_env));
                kept.remove(given_up);
            }
            kept.push(SharedDefaultsEntry {
                base_env: env.clone(),
                last_env: env.clone(),
                hidden_names,
                defaults: std::sync::Arc::clone(&defaults),
            });
        });
        let mut guard = self
            .defaults
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        *guard = Some(CachedDefaultsEntry {
            snapshots: vec![env.clone()],
            defaults: std::sync::Arc::clone(&defaults),
        });
        Ok(defaults)
    }

    pub(crate) fn read(
        &self,
        env: &Environment,
    ) -> Result<std::sync::Arc<InstanceRegistry>, InstanceRegistryError> {
        self.read_with_hidden_names(env)
            .map(|(registry, _)| registry)
    }

    fn read_with_hidden_names(
        &self,
        env: &Environment,
    ) -> Result<
        (
            std::sync::Arc<InstanceRegistry>,
            std::sync::Arc<BTreeSet<Name>>,
        ),
        InstanceRegistryError,
    > {
        {
            let guard = self
                .last
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if let Some(entry) = guard.as_ref()
                && entry
                    .snapshots
                    .iter()
                    .any(|cached| cached.has_same_snapshot(env))
            {
                let hidden = SHARED_UNSCOPED.with(|cell| {
                    cell.borrow()
                        .iter()
                        .rfind(|s| std::sync::Arc::ptr_eq(&s.registry, &entry.registry))
                        .map(|s| std::sync::Arc::clone(&s.hidden_names))
                });
                if let Some(hidden) = hidden {
                    return Ok((std::sync::Arc::clone(&entry.registry), hidden));
                }
            }
        }
        let (registry, hidden_names) = InstanceRegistry::read_shared_with_hidden_names(env)?;
        let mut guard = self
            .last
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        *guard = Some(CachedUnscopedEntry {
            snapshots: vec![env.clone()],
            registry: std::sync::Arc::clone(&registry),
        });
        Ok((registry, hidden_names))
    }

    /// [`InstanceRegistry::read_with_scopes`], read again only when what [`Self::read`] reads
    /// or the active scopes change. Elaborating one term reads the scoped view at every
    /// instance-resolution pass, and each read validated every imported instance row again.
    pub(crate) fn read_with_scopes(
        &self,
        env: &Environment,
        scopes: &scoped::ActiveScopes,
    ) -> Result<std::sync::Arc<InstanceRegistry>, InstanceRegistryError> {
        {
            let mut guard = self
                .scoped
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if let Some(pos) = guard.iter().position(|entry| {
                entry
                    .snapshots
                    .iter()
                    .any(|cached| cached.has_same_snapshot(env))
                    && &entry.scopes == scopes
            }) {
                let registry = std::sync::Arc::clone(&guard[pos].registry);
                if pos + 1 < guard.len() {
                    let entry = guard.remove(pos);
                    guard.push(entry);
                }
                return Ok(registry);
            }
        }
        let [inst_ext, imp_ext] = InstanceRegistry::journal_names();
        let inst_exts = [&inst_ext, &imp_ext];
        if let Some(hit) = SHARED_SCOPED.with(|cell| {
            let mut guard = cell.borrow_mut();
            let pos = guard.iter_mut().rposition(|entry| {
                &entry.scopes == scopes
                    && shared_env_matches_pair(
                        &entry.base_env,
                        &mut entry.last_env,
                        &entry.hidden_names,
                        &inst_exts,
                        env,
                    )
            })?;
            let registry = std::sync::Arc::clone(&guard[pos].registry);
            if pos + 1 < guard.len() {
                let entry = guard.remove(pos);
                guard.push(entry);
            }
            Some(registry)
        }) {
            let mut guard = self
                .scoped
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if guard.len() >= MAX_SCOPED_CACHE_ENTRIES {
                guard.remove(0);
            }
            guard.push(CachedScopedEntry {
                snapshots: vec![env.clone()],
                scopes: scopes.clone(),
                registry: std::sync::Arc::clone(&hit),
            });
            return Ok(hit);
        }
        let (_, hidden_names) = self.read_with_hidden_names(env)?;
        let registry = InstanceRegistry::read_cached_with_scopes(self, env, scopes)?;
        SHARED_SCOPED.with(|cell| {
            let mut guard = cell.borrow_mut();
            if let Some(pos) = guard.iter_mut().rposition(|entry| {
                &entry.scopes == scopes
                    && shared_env_matches_pair(
                        &entry.base_env,
                        &mut entry.last_env,
                        &entry.hidden_names,
                        &inst_exts,
                        env,
                    )
            }) {
                guard.remove(pos);
            } else if guard.len() >= MAX_SCOPED_CACHE_ENTRIES {
                let given_up = to_give_up(guard.iter().map(|kept| &kept.base_env));
                guard.remove(given_up);
            }
            guard.push(SharedScopedEntry {
                base_env: env.clone(),
                last_env: env.clone(),
                hidden_names,
                scopes: scopes.clone(),
                registry: std::sync::Arc::clone(&registry),
            });
        });
        let mut guard = self
            .scoped
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(pos) = guard.iter().position(|entry| {
            entry
                .snapshots
                .iter()
                .any(|cached| cached.has_same_snapshot(env))
                && &entry.scopes == scopes
        }) {
            guard.remove(pos);
        } else if guard.len() >= MAX_SCOPED_CACHE_ENTRIES {
            guard.remove(0);
        }
        guard.push(CachedScopedEntry {
            snapshots: vec![env.clone()],
            scopes: scopes.clone(),
            registry: std::sync::Arc::clone(&registry),
        });
        Ok(registry)
    }
}

pub fn register_class(
    env: &Environment,
    class: &Name,
) -> Result<Environment, InstanceRegistryError> {
    let registry = InstanceRegistry::read_arc(env)?;
    validate_class(env, class)?;
    if registry.is_class(class) {
        return Ok(env.clone());
    }
    // The pin's `addClass` runs `checkOutParam` on every new class.
    export::check_out_params(env, class)?;
    append(env, class_payload(class)?)
}

/// The journal row registering `class` (tag 0).
fn class_payload(class: &Name) -> Result<Vec<u8>, InstanceRegistryError> {
    let mut payload = MAGIC.to_vec();
    payload.push(0);
    write_name(class, &mut payload)?;
    Ok(payload)
}

/// A journal row registering `declaration` under `class`: tag 1 is the strict
/// registration, 2 the global upsert, 3 the namespace-scoped upsert (the only
/// tag that carries a scope).
fn instance_payload(
    tag: u8,
    class: &Name,
    declaration: &Name,
    priority: u32,
    scope: Option<&Name>,
) -> Result<Vec<u8>, InstanceRegistryError> {
    let mut payload = MAGIC.to_vec();
    payload.push(tag);
    write_name(class, &mut payload)?;
    write_name(declaration, &mut payload)?;
    payload.extend(priority.to_le_bytes());
    if let Some(scope) = scope {
        write_name(scope, &mut payload)?;
    }
    Ok(payload)
}

/// Register an already admitted declaration; never admit or execute it.
pub fn register_instance(
    env: &Environment,
    declaration: &Name,
    priority: u32,
) -> Result<Environment, InstanceRegistryError> {
    let registry = InstanceRegistry::read_arc(env)?;
    let class = validate_instance(env, declaration)?;
    if !registry.is_class(&class) {
        return Err(InstanceRegistryError::UnknownClass(class));
    }
    if registry.is_scoped_instance(declaration)
        || registry
            .candidates(&class)
            .iter()
            .any(|row| &row.declaration == declaration)
    {
        return Err(InstanceRegistryError::DuplicateInstance(
            declaration.clone(),
        ));
    }
    let model = captured::derive(env, &registry, declaration)?;
    captured::validate(env, &class, declaration, model.as_ref())?;
    append(
        env,
        captured::payload(1, &class, declaration, priority, None, model.as_ref())?,
    )
}

/// Add or reprioritize an already admitted declaration for a global
/// `attribute [instance]` command. Unlike [`register_instance`], this operation
/// deliberately permits an existing registration. Its original equal-priority
/// tie-break position is preserved; no stale higher-priority copy survives.
///
/// The update is an append-only, validated journal event, so immutable snapshots
/// and the native module export/replay path retain their ordinary identities.
/// This does not implement scoped/local attributes or instance erasure, and it
/// never admits a declaration or changes its reducibility metadata.
pub fn set_instance(
    env: &Environment,
    declaration: &Name,
    priority: u32,
) -> Result<Environment, InstanceRegistryError> {
    let registry = InstanceRegistry::read_arc(env)?;
    let class = validate_instance(env, declaration)?;
    if !registry.is_class(&class) {
        return Err(InstanceRegistryError::UnknownClass(class));
    }
    let model = captured::derive(env, &registry, declaration)?;
    captured::validate(env, &class, declaration, model.as_ref())?;
    append(
        env,
        captured::payload(2, &class, declaration, priority, None, model.as_ref())?,
    )
}

fn take<'a>(bytes: &mut &'a [u8], n: usize) -> Result<&'a [u8], InstanceRegistryError> {
    if n > bytes.len() {
        return Err(InstanceRegistryError::Malformed);
    }
    let (head, tail) = bytes.split_at(n);
    *bytes = tail;
    Ok(head)
}
pub(crate) fn write_name(name: &Name, out: &mut Vec<u8>) -> Result<(), InstanceRegistryError> {
    let mut parts = Vec::new();
    let mut cursor = name.clone();
    while !cursor.is_anonymous() {
        if parts.len() >= MAX_COMPONENTS {
            return Err(InstanceRegistryError::Limit);
        }
        parts.push(cursor.clone());
        cursor = cursor.parent();
    }
    if parts.is_empty() {
        return Err(InstanceRegistryError::Malformed);
    }
    out.extend(
        u16::try_from(parts.len())
            .map_err(|_| InstanceRegistryError::Limit)?
            .to_le_bytes(),
    );
    for part in parts.into_iter().rev() {
        match part.leaf_view() {
            LeafView::Str(s) => {
                if s.len() > MAX_ENTRY_BYTES {
                    return Err(InstanceRegistryError::Limit);
                }
                out.push(0);
                out.extend(
                    u32::try_from(s.len())
                        .map_err(|_| InstanceRegistryError::Limit)?
                        .to_le_bytes(),
                );
                out.extend(s.as_bytes());
            }
            LeafView::Num(v) => {
                out.push(if part.component_overflowed() { 2 } else { 1 });
                out.extend(v.to_le_bytes());
            }
            LeafView::Anonymous => return Err(InstanceRegistryError::Malformed),
        }
        if out.len() > MAX_ENTRY_BYTES {
            return Err(InstanceRegistryError::Limit);
        }
    }
    Ok(())
}
pub(crate) fn read_name(bytes: &mut &[u8]) -> Result<Name, InstanceRegistryError> {
    let count = usize::from(u16::from_le_bytes(
        take(bytes, 2)?
            .try_into()
            .map_err(|_| InstanceRegistryError::Malformed)?,
    ));
    if count == 0 || count > MAX_COMPONENTS {
        return Err(InstanceRegistryError::Malformed);
    }
    let mut name = Name::anonymous();
    for _ in 0..count {
        match take(bytes, 1)?[0] {
            0 => {
                let len = u32::from_le_bytes(
                    take(bytes, 4)?
                        .try_into()
                        .map_err(|_| InstanceRegistryError::Malformed)?,
                );
                let text = std::str::from_utf8(take(
                    bytes,
                    usize::try_from(len).map_err(|_| InstanceRegistryError::Malformed)?,
                )?)
                .map_err(|_| InstanceRegistryError::Malformed)?;
                name = Name::str(name, text);
            }
            1 => {
                name = Name::num(
                    name,
                    u64::from_le_bytes(
                        take(bytes, 8)?
                            .try_into()
                            .map_err(|_| InstanceRegistryError::Malformed)?,
                    ),
                )
            }
            2 => {
                name = Name::num_overflowing(
                    name,
                    u64::from_le_bytes(
                        take(bytes, 8)?
                            .try_into()
                            .map_err(|_| InstanceRegistryError::Malformed)?,
                    ),
                )
            }
            _ => return Err(InstanceRegistryError::Malformed),
        }
    }
    Ok(name)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn registry_name_codec_preserves_structural_identity() {
        let names = [
            Name::from_components(["a.b"]),
            Name::from_components(["a", "b"]),
            Name::from_components(["a", "2"]),
            Name::num(Name::from_components(["a"]), 2),
            Name::num_overflowing(Name::from_components(["a"]), 2),
        ];
        let mut encodings = BTreeSet::new();
        for name in names {
            let mut bytes = Vec::new();
            write_name(&name, &mut bytes).unwrap();
            let mut input = bytes.as_slice();
            assert_eq!(read_name(&mut input).unwrap(), name);
            assert!(input.is_empty());
            assert!(encodings.insert(bytes));
        }
    }
    #[test]
    fn malformed_or_foreign_registry_is_not_an_empty_candidate_set() {
        for payload in [Vec::new(), b"FLNINST\x02".to_vec(), [MAGIC, &[9]].concat()] {
            let env = Environment::new()
                .register_extension(descriptor())
                .unwrap()
                .push_extension_entry(&extension_name(), payload)
                .unwrap();
            assert!(InstanceRegistry::read(&env).is_err());
        }
        let mut wrong = descriptor();
        wrong.provenance = PayloadProvenance::Opaque;
        let env = Environment::new().register_extension(wrong).unwrap();
        assert_eq!(
            InstanceRegistry::read(&env),
            Err(InstanceRegistryError::Malformed)
        );
    }

    #[test]
    fn checked_public_metadata_cannot_activate_private_instance_candidates() {
        use fln_core::level::Level;
        use fln_env::constants::{AxiomVal, ConstantVal};
        let n = |name: &str| Name::from_components([name]);
        let declaration = |name: &str, type_: Expr| {
            ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n(name),
                    level_params: Vec::new(),
                    type_,
                },
                is_unsafe: false,
            })
        };
        let class = n("C");
        let mut complete = Environment::new()
            .add_decl(declaration("C", Expr::sort(Level::one())))
            .unwrap()
            .add_decl(declaration("PrivateClass", Expr::sort(Level::one())))
            .unwrap();
        for name in ["public", "private", "scopedPrivate"] {
            complete = complete
                .add_decl(declaration(name, Expr::const_(class.clone(), Vec::new())))
                .unwrap();
        }
        for name in [&class, &n("PrivateClass")] {
            complete = imported::register_class(
                &complete,
                name,
                &imported::ClassParameters {
                    out_params: Vec::new(),
                    out_level_params: Vec::new(),
                },
            )
            .unwrap();
        }
        for (name, priority, scope) in [
            ("public", 1000, None),
            ("private", 2000, None),
            ("scopedPrivate", 3000, Some(n("Namespace"))),
        ] {
            complete = imported::register_instance(
                &complete,
                &n(name),
                &imported::InstanceParameters {
                    priority,
                    synth_order: Vec::new(),
                    scope,
                    keys: Vec::new(),
                },
            )
            .unwrap();
        }
        complete = defaults::register(&complete, &n("private"), 4000).unwrap();
        let mut projected = Environment::new();
        for name in [&class, &n("public")] {
            projected = projected.with_entry(complete.entry(name).unwrap()).unwrap();
        }
        for (name, state) in complete.extensions() {
            projected = projected
                .register_extension(state.descriptor.clone())
                .unwrap();
            for entry in state.entries() {
                projected = projected
                    .push_extension_entry(name, entry.payload.clone())
                    .unwrap();
            }
        }
        assert!(InstanceRegistry::read(&projected).is_err());
        let bound = projected.with_imported_metadata_validation(&complete);
        let replay = InstanceReplay::read(&bound, None).unwrap();
        assert!(replay.prefix(&projected).is_none());
        assert!(InstanceReplay::read(&projected, Some(replay)).is_err());
        let registry = InstanceRegistry::read(&bound).unwrap();
        assert!(!registry.is_class(&n("PrivateClass")));
        assert_eq!(
            registry
                .candidates(&class)
                .iter()
                .map(|row| &row.declaration)
                .collect::<Vec<_>>(),
            [&n("public")]
        );
        assert!(defaults::read(&bound).unwrap().is_empty());
        let mut scopes = scoped::ActiveScopes::default();
        scopes.activate(&bound, &n("Namespace")).unwrap();
        let opened = InstanceRegistry::read_with_scopes(&bound, &scopes).unwrap();
        // Scope activation rebuilds insertion positions from the selected
        // events, so its order clock differs from the dormant journal's clock.
        // The selected declarations and their priorities must remain identical.
        assert_eq!(
            opened
                .candidates(&class)
                .iter()
                .map(|row| (&row.declaration, row.priority))
                .collect::<Vec<_>>(),
            [(&n("public"), 1000)]
        );
        assert_eq!(
            InstanceRegistry::read(&complete)
                .unwrap()
                .candidates(&class)[0]
                .declaration,
            n("private")
        );
        let suffix = bound
            .push_extension_entry(
                &extension_name(),
                instance_payload(2, &class, &n("private"), 9000, None).unwrap(),
            )
            .unwrap();
        assert!(
            matches!(InstanceRegistry::read(&suffix), Err(InstanceRegistryError::UnknownDeclaration(name)) if name == n("private"))
        );
        assert!(!bound.contains(&n("private")));
        let replay = InstanceReplay::read(&bound, None).unwrap();
        assert!(replay.prefix(&suffix).is_some());
        assert_eq!(
            InstanceReplay::read(&suffix, Some(replay)).err(),
            Some(InstanceRegistryError::UnknownDeclaration(n("private")))
        );
    }
    #[test]
    fn a_cached_registry_is_reread_exactly_when_what_it_reads_changes() {
        use fln_core::level::Level;
        use fln_env::constants::{AxiomVal, ConstantVal};
        let axiom = |name: &str| {
            ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: Name::from_components([name]),
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                is_unsafe: false,
            })
        };
        let class = Name::from_components(["C"]);
        let base = Environment::new().add_decl(axiom("C")).unwrap();
        let cache = RegistryCache::default();
        let before = cache.read(&base).unwrap();
        assert!(!before.is_class(&class));
        assert!(
            std::sync::Arc::ptr_eq(&before, &cache.read(&base).unwrap()),
            "an unchanged environment is not re-read"
        );
        // A new journal row, with no new constant, is seen.
        let registered = register_class(&base, &class).unwrap();
        assert_eq!(registered.len(), base.len());
        let after = cache.read(&registered).unwrap();
        assert!(after.is_class(&class));
        // The environment before the row (a rollback) is answered as it was.
        assert!(!cache.read(&base).unwrap().is_class(&class));
        // A new constant that no row mentions changes nothing, also after that rollback, and the
        // answer is a fresh read's.
        let grown = registered.add_decl(axiom("D")).unwrap();
        let again = cache.read(&grown).unwrap();
        assert!(std::sync::Arc::ptr_eq(&after, &again));
        let fresh = crate::journal_memo::testing::anew(|| InstanceRegistry::read(&grown).unwrap());
        assert_eq!(*again, fresh);
        // A failed read is not kept: a malformed journal stays an error.
        let broken = registered
            .push_extension_entry(&extension_name(), b"FLNINST\x02".to_vec())
            .unwrap();
        assert!(cache.read(&broken).is_err());
        assert!(cache.read(&broken).is_err());
    }
    #[test]
    fn a_cached_scoped_view_is_reread_exactly_when_its_environment_or_scopes_change() {
        use fln_core::level::Level;
        use fln_env::constants::{AxiomVal, ConstantVal};
        let axiom = |name: &str| {
            ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: Name::from_components([name]),
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                is_unsafe: false,
            })
        };
        let class = Name::from_components(["C"]);
        let base = Environment::new().add_decl(axiom("C")).unwrap();
        let none = scoped::ActiveScopes::default();
        let cache = RegistryCache::default();
        let before = cache.read_with_scopes(&base, &none).unwrap();
        assert!(
            std::sync::Arc::ptr_eq(&before, &cache.read_with_scopes(&base, &none).unwrap()),
            "an unchanged environment and scope set is not re-read"
        );
        // A new journal row is seen, and a rollback is answered as it was.
        let registered = register_class(&base, &class).unwrap();
        let after = cache.read_with_scopes(&registered, &none).unwrap();
        assert!(after.is_class(&class));
        assert!(
            !cache
                .read_with_scopes(&base, &none)
                .unwrap()
                .is_class(&class)
        );
        // A namespace without instances of its own shares the view that is there already, and
        // another scope set gets its own. Every answer is a fresh read's.
        let mut opened = none.clone();
        opened
            .activate(&registered, &Name::from_components(["N"]))
            .unwrap();
        let scoped_view = cache.read_with_scopes(&registered, &opened).unwrap();
        assert!(std::sync::Arc::ptr_eq(&after, &scoped_view));
        let instance = Name::from_components(["i"]);
        let with_instance = registered
            .add_decl(cache_test_axiom("i", Expr::const_(class, vec![]), false))
            .unwrap();
        let mut local = opened.clone();
        local
            .register_local(&with_instance, &instance, 1000)
            .unwrap();
        let local_view = cache.read_with_scopes(&with_instance, &local).unwrap();
        assert_ne!(*local_view, *scoped_view);
        for (env, scopes, view) in [
            (&registered, &opened, scoped_view),
            (&with_instance, &local, local_view),
        ] {
            assert_eq!(
                *view,
                InstanceRegistry::read_with_scopes(env, scopes).unwrap()
            );
            assert!(std::sync::Arc::ptr_eq(
                &view,
                &cache.read_with_scopes(env, scopes).unwrap()
            ));
        }
        // A failed read is not kept.
        let broken = registered
            .push_extension_entry(&extension_name(), b"FLNINST\x02".to_vec())
            .unwrap();
        assert!(cache.read_with_scopes(&broken, &none).is_err());
        assert!(cache.read_with_scopes(&broken, &none).is_err());
    }
    fn cache_test_axiom(name: &str, type_: Expr, is_unsafe: bool) -> ConstantInfo {
        use fln_env::constants::{AxiomVal, ConstantVal};
        ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: Name::from_components([name]),
                level_params: Vec::new(),
                type_,
            },
            is_unsafe,
        })
    }

    #[test]
    fn reducibility_replay_tracks_both_journals_and_rechecks_branches() {
        let class = Name::from_components(["C"]);
        let name = Name::from_components(["i"]);
        let env = Environment::new()
            .add_decl(cache_test_axiom(
                "C",
                Expr::sort(fln_core::level::Level::one()),
                false,
            ))
            .unwrap()
            .add_decl(cache_test_axiom(
                "i",
                Expr::const_(class.clone(), vec![]),
                false,
            ))
            .unwrap();
        let base = register_class(&env, &class).unwrap();
        let native = register_instance(&base, &name, 100).unwrap();
        let mut parameters = imported::InstanceParameters {
            priority: 200,
            scope: None,
            synth_order: vec![],
            keys: vec![],
        };
        assert_eq!(
            imported::register_instance(&native, &name, &parameters).err(),
            Some(InstanceRegistryError::Malformed)
        );
        parameters.keys.push(discr_tree::Key::Const(class, 0));
        let foreign = imported::register_instance(&native, &name, &parameters).unwrap();
        let replay = InstanceReplay::read(&native, None).unwrap();
        assert!(replay.visible_native_instances().iter().eq([&name]));
        assert_eq!(replay.prefix(&foreign), Some((2, 0)));
        let replay = InstanceReplay::read(&foreign, Some(replay)).unwrap();
        assert!(replay.visible_native_instances().is_empty());
        assert_eq!(
            replay.fold.registry,
            InstanceRegistry::read_unsorted(&foreign).unwrap().0
        );
        assert!(replay.prefix(&native).is_none());
        let broken = foreign
            .push_extension_entry(&imported::name(), vec![0])
            .unwrap();
        assert_eq!(replay.prefix(&broken), Some((3, 1)));
        assert_eq!(
            InstanceReplay::read(&broken, Some(replay)).err(),
            Some(InstanceRegistryError::Malformed)
        );
        let sibling = register_instance(&base, &name, 300).unwrap();
        let replay = InstanceReplay::read(&native, None).unwrap();
        assert!(replay.prefix(&sibling).is_none());
        for snapshot in [&native, &foreign, &broken, &foreign, &sibling, &base] {
            assert_eq!(
                crate::reducibility::table(snapshot).as_deref(),
                crate::reducibility::ReducibilityTable::effective(snapshot).as_ref()
            );
        }
    }

    #[test]
    fn registry_cache_revalidates_equal_sized_class_branches() {
        use fln_core::level::Level;
        use std::sync::Arc;

        let class = Name::from_components(["C"]);
        // Deliberately replay the same journal into several candidate branches.
        // Only the branch with a safe C declaration is a valid registry.
        let journal = append(&Environment::new(), class_payload(&class).unwrap()).unwrap();
        let valid = journal
            .add_decl(cache_test_axiom("C", Expr::sort(Level::one()), false))
            .unwrap();
        let missing = journal
            .add_decl(cache_test_axiom("D", Expr::sort(Level::one()), false))
            .unwrap();
        let unsafe_class = journal
            .add_decl(cache_test_axiom("C", Expr::sort(Level::one()), true))
            .unwrap();
        let cache = RegistryCache::default();
        let scopes = scoped::ActiveScopes::default();
        let before = cache.read(&valid).unwrap();
        let scoped_before = cache.read_with_scopes(&valid, &scopes).unwrap();

        // Context cloning carries caches into speculative branches.
        let branch_cache = cache.clone();
        for candidate in [&missing, &unsafe_class] {
            assert_eq!(valid.len(), candidate.len());
            assert_eq!(registry_identity(&valid), registry_identity(candidate));
            let expected = InstanceRegistryError::InvalidClass(class.clone());
            assert_eq!(InstanceRegistry::read(candidate), Err(expected.clone()));
            for cache in [&cache, &branch_cache] {
                for _ in 0..2 {
                    assert_eq!(cache.read(candidate), Err(expected.clone()));
                    assert_eq!(
                        cache.read_with_scopes(candidate, &scopes),
                        Err(expected.clone())
                    );
                }
                // Failed reads neither replace nor poison the last good view.
                assert!(Arc::ptr_eq(&before, &cache.read(&valid).unwrap()));
                assert!(Arc::ptr_eq(
                    &scoped_before,
                    &cache.read_with_scopes(&valid, &scopes).unwrap()
                ));
            }
        }
    }

    #[test]
    fn registry_cache_revalidates_changed_instance_type_and_safety() {
        use fln_core::level::Level;

        let class = Name::from_components(["C"]);
        let other = Name::from_components(["D"]);
        let instance = Name::from_components(["inst"]);
        let base = Environment::new()
            .add_decl(cache_test_axiom("C", Expr::sort(Level::one()), false))
            .unwrap()
            .add_decl(cache_test_axiom("D", Expr::sort(Level::one()), false))
            .unwrap();
        let base = register_class(&register_class(&base, &class).unwrap(), &other).unwrap();
        let journal = append(
            &base,
            instance_payload(1, &class, &instance, 1000, None).unwrap(),
        )
        .unwrap();
        let valid = journal
            .add_decl(cache_test_axiom(
                "inst",
                Expr::const_(class.clone(), Vec::new()),
                false,
            ))
            .unwrap();
        let wrong_class = journal
            .add_decl(cache_test_axiom(
                "inst",
                Expr::const_(other, Vec::new()),
                false,
            ))
            .unwrap();
        let unsafe_instance = journal
            .add_decl(cache_test_axiom(
                "inst",
                Expr::const_(class.clone(), Vec::new()),
                true,
            ))
            .unwrap();
        let cache = RegistryCache::default();
        let scopes = scoped::ActiveScopes::default();
        assert_eq!(cache.read(&valid).unwrap().candidates(&class).len(), 1);
        assert_eq!(
            cache
                .read_with_scopes(&valid, &scopes)
                .unwrap()
                .candidates(&class)
                .len(),
            1
        );
        for (candidate, expected) in [
            (&wrong_class, InstanceRegistryError::Malformed),
            (
                &unsafe_instance,
                InstanceRegistryError::InvalidInstance(instance),
            ),
        ] {
            assert_eq!(valid.len(), candidate.len());
            assert_eq!(registry_identity(&valid), registry_identity(candidate));
            assert_eq!(InstanceRegistry::read(candidate), Err(expected.clone()));
            assert_eq!(cache.read(candidate), Err(expected.clone()));
            assert_eq!(cache.read_with_scopes(candidate, &scopes), Err(expected));
        }
    }

    #[test]
    fn registry_cache_preserves_snapshot_hits_but_not_equal_sized_branch_hits() {
        use fln_core::level::Level;
        use std::sync::Arc;

        let class = Name::from_components(["C"]);
        let journal = append(&Environment::new(), class_payload(&class).unwrap()).unwrap();
        let first = journal
            .add_decl(cache_test_axiom("C", Expr::sort(Level::one()), false))
            .unwrap();
        let second = journal
            .add_decl(cache_test_axiom("C", Expr::sort(Level::zero()), false))
            .unwrap();
        assert_eq!(first.len(), second.len());
        assert_eq!(registry_identity(&first), registry_identity(&second));
        let cache = RegistryCache::default();
        let scopes = scoped::ActiveScopes::default();
        let first_view = cache.read(&first).unwrap();
        let first_scoped = cache.read_with_scopes(&first, &scopes).unwrap();
        // O(1) snapshots still hit, including after a Context/cache clone.
        let snapshot = first.clone();
        let cloned_cache = cache.clone();
        assert!(Arc::ptr_eq(
            &first_view,
            &cloned_cache.read(&snapshot).unwrap()
        ));
        assert!(Arc::ptr_eq(
            &first_scoped,
            &cloned_cache.read_with_scopes(&snapshot, &scopes).unwrap()
        ));
        // Both branches are readable and have the same names, counts and journal.
        // Their different types must not share a lazily derived instance index.
        let second_view = cache.read(&second).unwrap();
        let second_scoped = cache.read_with_scopes(&second, &scopes).unwrap();
        assert!(!Arc::ptr_eq(&first_view, &second_view));
        assert!(!Arc::ptr_eq(&first_scoped, &second_scoped));
        assert_eq!(*second_view, InstanceRegistry::read(&second).unwrap());
        assert_eq!(
            *second_scoped,
            InstanceRegistry::read_with_scopes(&second, &scopes).unwrap()
        );
        // Rollback recovers the original answer, not the newer branch's index.
        assert_eq!(*cache.read(&first).unwrap(), *first_view);
        assert_eq!(
            *cache.read_with_scopes(&first, &scopes).unwrap(),
            *first_scoped
        );
    }

    #[test]
    fn empty_or_unadmitted_registrations_cannot_supply_instances() {
        let env = Environment::new();
        let name = Name::from_components(["absent"]);
        assert!(register_class(&env, &name).is_err());
        assert!(register_instance(&env, &name, 1000).is_err());
        assert!(
            InstanceRegistry::read(&env)
                .unwrap()
                .candidates(&name)
                .is_empty()
        );
    }

    #[test]
    fn instance_telescope_zeta_reduces_let_bindings_without_adding_binders() {
        use fln_core::level::Level;

        let class_name = Name::from_components(["MyClass"]);
        let nat_name = Name::from_components(["Nat"]);
        let env = Environment::new()
            .add_decl(cache_test_axiom("Nat", Expr::sort(Level::one()), false))
            .unwrap()
            .add_decl(cache_test_axiom(
                "MyClass",
                Expr::forall_e(
                    Name::anonymous(),
                    Expr::const_(nat_name.clone(), Vec::new()),
                    Expr::sort(Level::one()),
                    BinderInfo::Default,
                ),
                false,
            ))
            .unwrap();
        let nat = Expr::const_(nat_name, Vec::new());
        let inst_type = Expr::forall_e(
            Name::from_components(["x"]),
            nat.clone(),
            Expr::let_e(
                Name::from_components(["this"]),
                nat.clone(),
                Expr::bvar(0).unwrap(),
                Expr::app(
                    Expr::const_(class_name.clone(), Vec::new()),
                    Expr::bvar(0).unwrap(),
                ),
                false,
            ),
            BinderInfo::InstImplicit,
        );
        let (binders, head) = instance_telescope(&env, &inst_type).expect("let-wrapped instance");
        assert_eq!(binders, vec![BinderInfo::InstImplicit]);
        assert_eq!(head, class_name);
    }

    #[test]
    fn shared_unsorted_and_read_arc_reuse_across_monotone_extensions_and_reject_forks() {
        use fln_core::level::Level;

        let env = Environment::new()
            .add_decl(cache_test_axiom("C", Expr::sort(Level::one()), false))
            .unwrap()
            .add_decl(cache_test_axiom(
                "instC",
                Expr::const_(Name::from_components(["C"]), Vec::new()),
                false,
            ))
            .unwrap();
        let env = register_class(&env, &Name::from_components(["C"])).unwrap();
        let env = register_instance(&env, &Name::from_components(["instC"]), 1000).unwrap();

        let first_arc = InstanceRegistry::read_arc(&env).unwrap();
        let replay1 = InstanceReplay::read(&env, None).unwrap();

        // Monotone fresh-name declaration extension shares both `read_arc` and `InstanceReplay`.
        let grown = env
            .add_decl(cache_test_axiom("Other", Expr::sort(Level::one()), false))
            .unwrap();
        let grown_arc = InstanceRegistry::read_arc(&grown).unwrap();
        assert!(std::sync::Arc::ptr_eq(&first_arc, &grown_arc));
        let replay2 = InstanceReplay::read(&grown, Some(replay1)).unwrap();
        assert!(std::sync::Arc::ptr_eq(
            &replay2.fold,
            &InstanceReplay::read(&grown, None).unwrap().fold
        ));

        // Sibling fork from the cached ancestor `env` (e.g. after a speculative
        // auxiliary declaration is discarded and the real command commits onto
        // `env`) preserves `first_arc` & warm `IndexCell` instead of evicting it.
        let sibling = env
            .add_decl(cache_test_axiom("Sibling", Expr::sort(Level::one()), false))
            .unwrap();
        let sibling_arc = InstanceRegistry::read_arc(&sibling).unwrap();
        assert!(std::sync::Arc::ptr_eq(&first_arc, &sibling_arc));
        assert_eq!(*sibling_arc, *grown_arc);

        // An independently built environment with the same declarations/journals
        // does NOT share lineage with `env`, so it must NOT reuse `first_arc`.
        let unrelated = Environment::new()
            .add_decl(cache_test_axiom("C", Expr::sort(Level::one()), false))
            .unwrap()
            .add_decl(cache_test_axiom(
                "instC",
                Expr::const_(Name::from_components(["C"]), Vec::new()),
                false,
            ))
            .unwrap();
        let unrelated = register_class(&unrelated, &Name::from_components(["C"])).unwrap();
        let unrelated =
            register_instance(&unrelated, &Name::from_components(["instC"]), 1000).unwrap();
        let unrelated_arc = InstanceRegistry::read_arc(&unrelated).unwrap();
        assert!(!std::sync::Arc::ptr_eq(&first_arc, &unrelated_arc));
        assert_eq!(*unrelated_arc, *first_arc);
    }
}
