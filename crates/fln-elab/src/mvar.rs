//! Expression metavariable store (`MetavarStore`) and dependency graph for Athanor (plan §10.1).
//!
//! Provides explicit metavariable declarations, kinds (Natural, Synthetic, SyntheticOpaque),
//! delayed assignments, assignment justifications, DAG-preserving instantiation, occurs-check,
//! and targeted wake-up dependency tracking.

use crate::lctx::{LocalContext, LocalDecl};
use crate::shared_table::{SharedSet, SharedTable};
use fln_core::expr::{Expr, ExprNode, FVarId, MVarId};
use fln_core::fast_map::{FastMap, FastSet};
use fln_core::name::Name;
use std::collections::HashSet;

/// The kind of metavariable (Lean.MetavarKind).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MetavarKind {
    /// Natural metavariable created during elaboration/unification.
    #[default]
    Natural,
    /// Synthetic metavariable to be solved by typeclass resolution or tactics.
    Synthetic,
    /// Synthetic opaque metavariable that must not be solved by ordinary unification.
    SyntheticOpaque,
}

/// A delayed assignment for a higher-order pattern metavariable (Lean.DelayedMetavarAssignment).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DelayedAssignment {
    pub fvars: Vec<FVarId>,
    pub val: Expr,
}

/// Provenance / justification for why a metavariable was assigned.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AssignmentJustification {
    DirectDefEq,
    Tactic { tactic_name: Name },
    InstanceSearch { class_name: Name },
    SyntheticHole,
    Coercion,
    UserGiven,
}

/// An assigned value along with its justification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MetavarAssignment {
    pub expr: Expr,
    pub justification: AssignmentJustification,
}

/// A declared metavariable with its typing, local context, and kind (Lean.MetavarDecl).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MetavarDecl {
    pub id: MVarId,
    pub user_name: Name,
    pub type_: Expr,
    pub lctx: LocalContext,
    pub kind: MetavarKind,
    /// A prerequisite of an instance candidate (Lean's `markInstanceTyped`).
    /// Still assignable, but its type must be preserved at instance transparency.
    pub instance_typed: bool,
    pub depth: u32,
    pub origin: Option<Name>,
    pub delayed: Option<DelayedAssignment>,
    /// The pin's `numScopeArgs`: a metavariable that abstracts this many parameters out of
    /// another (`elimMVarDeps`). Applied to exactly that many arguments it may be solved by
    /// constant approximation without `constApprox` (`processConstApprox`).
    pub scope_args: Option<usize>,
}

/// Error arising from invalid metavariable operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MetavarError {
    AlreadyAssigned { id: MVarId },
    OccursCheckFailed { id: MVarId },
    SyntheticOpaqueBlocked { id: MVarId },
    ReadOnly { id: MVarId },
    NotDeclared { id: MVarId },
}

impl std::fmt::Display for MetavarError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::AlreadyAssigned { id } => write!(
                f,
                "metavariable ?{} is already assigned",
                id.0.to_display_string()
            ),
            Self::OccursCheckFailed { id } => write!(
                f,
                "occurs check failed for metavariable ?{}",
                id.0.to_display_string()
            ),
            Self::SyntheticOpaqueBlocked { id } => write!(
                f,
                "cannot assign synthetic opaque metavariable ?{} via standard unification",
                id.0.to_display_string()
            ),
            Self::ReadOnly { id } => write!(
                f,
                "cannot assign metavariable ?{} from an enclosing scope",
                id.0.to_display_string()
            ),
            Self::NotDeclared { id } => write!(
                f,
                "metavariable ?{} is not declared",
                id.0.to_display_string()
            ),
        }
    }
}

impl std::error::Error for MetavarError {}

/// Metavariable store managing declarations, assignments, and dependency graph.
/// A copy shares its tables, so that keeping the state before an attempt costs the same
/// whether ten metavariables are declared or ten thousand.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct MetavarStore {
    decls: SharedTable<MVarId, MetavarDecl>,
    /// Operational index of declarations whose `kind == MetavarKind::SyntheticOpaque`,
    /// kept in exact sync with `decls` on declaration, kind changes, and trial rollback.
    synthetic_opaque: SharedSet<MVarId>,
    /// Index from non-generated user-facing metavariable names (`user_name != id.0`)
    /// to their most recently declared `MVarId`, mirroring Lean 4's `MetavarContext.userNames`
    /// (`Lean/MetavarContext.lean:860`) for `elabSyntheticHole` (`?name`).
    user_names: SharedTable<Name, MVarId>,
    assignments: SharedTable<MVarId, MetavarAssignment>,
    /// In a temporary metavariable scope, only declarations created inside it
    /// are assignable. Checkpoints carry this permission set with their store.
    assignment_scope: Option<SharedSet<MVarId>>,
    /// A replacement declaration retires only its own type and telescope edges.
    /// An assignment or explicit read can require the very same edge.
    declaration_readers: SharedTable<MVarId, SharedSet<MVarId>>,
    /// Reverse edges from assignment values and explicit reads.
    readers: SharedTable<MVarId, SharedSet<MVarId>>,
    /// The next index the unifier may use for a fresh local (`_fln_unify_local.N`).
    unify_locals: FreshLocalCounter,
    /// Monotone counter incremented on every accepted metavariable assignment.
    revision: AssignmentRevision,
    /// Operational O(delta) undo log active only during speculative unifier trials.
    undo: MVarUndoTrail,
}

#[derive(Debug)]
enum MVarUndo {
    Declared {
        id: MVarId,
        prev_decl: Option<MetavarDecl>,
        prev_user_name: Option<(Name, Option<MVarId>)>,
        added_to_scope: bool,
        added_readers: Vec<MVarId>,
        removed_readers: Vec<MVarId>,
    },
    Assigned {
        id: MVarId,
        prev_revision: u64,
        added_readers: Vec<MVarId>,
    },
}

/// Operational undo log for speculative in-place trials. Cloned stores start
/// outside any trial, and semantic equality ignores the trail.
#[derive(Debug, Default)]
struct MVarUndoTrail {
    active: usize,
    entries: Vec<MVarUndo>,
}

impl Clone for MVarUndoTrail {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl PartialEq for MVarUndoTrail {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for MVarUndoTrail {}

/// A name generator, like the pin's `ngen`: it only ever advances, and it travels
/// with every copy of the store, so no unification batch reuses an identity an
/// earlier batch created and nothing has to walk the store to avoid one. It is not
/// part of the store's meaning, so two stores that differ only here are equal.
#[derive(Debug, Clone, Copy, Default)]
struct FreshLocalCounter(u64);

impl PartialEq for FreshLocalCounter {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for FreshLocalCounter {}

/// Operational monotone counter tracking assignment mutations across checkpoints.
/// Semantic equality ignores the counter; transaction leak audits compare it explicitly.
#[derive(Debug, Clone, Copy, Default)]
struct AssignmentRevision(u64);

impl PartialEq for AssignmentRevision {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for AssignmentRevision {}

/// Expression children, including metadata. One inventory serves substitution
/// and dependency discovery so a container cannot be transparent to only one.
fn expression_children(expr: &Expr) -> [Option<&Expr>; 3] {
    match expr.node() {
        ExprNode::App { f, a } => [Some(f), Some(a), None],
        ExprNode::Lam {
            binder_type, body, ..
        }
        | ExprNode::ForallE {
            binder_type, body, ..
        } => [Some(binder_type), Some(body), None],
        ExprNode::LetE {
            type_, value, body, ..
        } => [Some(type_), Some(value), Some(body)],
        ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => [Some(expr), None, None],
        ExprNode::BVar { .. }
        | ExprNode::FVar { .. }
        | ExprNode::MVar { .. }
        | ExprNode::Sort { .. }
        | ExprNode::Const { .. }
        | ExprNode::Lit { .. } => [None, None, None],
    }
}

/// `f a₁ … aₙ`'s arguments, in order, when its head `f` is an assigned metavariable.
fn assigned_head<'a>(
    assignments: &'a SharedTable<MVarId, MetavarAssignment>,
    expr: &'a Expr,
) -> Option<(&'a MetavarAssignment, Vec<&'a Expr>)> {
    let mut arguments = Vec::new();
    let mut head = expr;
    while let ExprNode::App { f, a } = head.node() {
        arguments.push(a);
        head = f;
    }
    let ExprNode::MVar { id } = head.node() else {
        return None;
    };
    if arguments.is_empty() {
        return None;
    }
    arguments.reverse();
    Some((assignments.get(id)?, arguments))
}

/// The pin's `apply_beta` (`kernel/instantiate.cpp`) with `preserve_data = false` and
/// `zeta = true`: each leading lambda of `f` consumes one argument, a `let` or metadata
/// on that spine is removed while arguments remain, and the arguments left over are
/// applied to the result. The result is not reduced further.
fn apply_beta(f: &Expr, arguments: &[Expr]) -> Result<Expr, fln_core::expr::TooManyBoundVars> {
    let mut term = f.clone();
    let mut consumed = 0;
    loop {
        match term.node() {
            ExprNode::Lam { body, .. } => {
                consumed += 1;
                if consumed == arguments.len() {
                    return body.subst_loose(0, arguments);
                }
                term = body.clone();
            }
            ExprNode::LetE { value, body, .. } => {
                term = body.subst_loose(0, std::slice::from_ref(value))?;
            }
            ExprNode::MData { expr, .. } => term = expr.clone(),
            _ => {
                let head = term.subst_loose(0, &arguments[..consumed])?;
                return Ok(arguments[consumed..]
                    .iter()
                    .fold(head, |function, argument| {
                        Expr::app(function, argument.clone())
                    }));
            }
        }
    }
}

impl MetavarStore {
    pub fn new() -> Self {
        Self::default()
    }

    pub(crate) fn restrict_assignments_to_new(&mut self) {
        self.assignment_scope = Some(SharedSet::default());
    }

    /// A private substitution store for closing residual metavariables into
    /// universally quantified kernel obligations. Its assignments are temporary
    /// bound-local substitutions, not elaboration solutions; never publish this
    /// copy back into a transaction. The original store retains its scope.
    pub(crate) fn clone_for_validation(&self) -> Self {
        let mut copy = self.clone();
        copy.assignment_scope = None;
        copy
    }

    /// Whether only holes made since some point may be assigned.
    pub(crate) fn restricts_assignments(&self) -> bool {
        self.assignment_scope.is_some()
    }

    pub(crate) fn assignment_permitted(&self, id: &MVarId) -> bool {
        self.assignment_scope
            .as_ref()
            .is_none_or(|fresh| fresh.contains_key(id))
    }

    pub fn is_empty(&self) -> bool {
        self.decls.is_empty()
    }

    pub fn len(&self) -> usize {
        self.decls.len()
    }

    pub fn decls(&self) -> &SharedTable<MVarId, MetavarDecl> {
        &self.decls
    }

    pub(crate) fn synthetic_opaque_ids(&self) -> impl Iterator<Item = &MVarId> {
        self.synthetic_opaque.keys()
    }

    /// Whether `id` is declared, appears in any declaration's type or local
    /// context (`declaration_readers`), or appears in any assignment value
    /// (`readers`). Checked in O(1) via the maintained reverse-dependency maps,
    /// avoiding O(|decls| × |lctx|) walks when reserving fresh unifier IDs.
    pub(crate) fn mentions_id(&self, id: &MVarId) -> bool {
        self.decls.contains_key(id)
            || self.declaration_readers.contains_key(id)
            || self.readers.contains_key(id)
    }

    pub fn assignments(&self) -> &SharedTable<MVarId, MetavarAssignment> {
        &self.assignments
    }

    /// Monotone revision counter incremented whenever an assignment commits into this store.
    pub fn assignment_revision(&self) -> u64 {
        self.revision.0
    }

    /// The first index the next unification batch may use for a fresh local.
    pub(crate) fn unify_locals(&self) -> u64 {
        self.unify_locals.0
    }

    /// Record how far a batch advanced the fresh-local counter; it never moves back.
    pub(crate) fn advance_unify_locals(&mut self, next: u64) {
        self.unify_locals.0 = self.unify_locals.0.max(next);
    }

    pub fn get_decl(&self, id: &MVarId) -> Option<&MetavarDecl> {
        self.decls.get(id)
    }

    /// Record the trail position so nested commits can still be rolled back
    /// by their enclosing trial.
    pub(crate) fn begin_trial(&mut self) -> usize {
        self.undo.active += 1;
        self.undo.entries.len()
    }

    pub(crate) fn commit_trial(&mut self, mark: usize) {
        debug_assert!(self.undo.active > 0);
        debug_assert!(mark <= self.undo.entries.len());
        self.undo.active -= 1;
        if self.undo.active == 0 {
            self.undo.entries.clear();
        }
    }

    pub(crate) fn rollback_trial(&mut self, mark: usize) -> usize {
        debug_assert!(self.undo.active > 0);
        debug_assert!(mark <= self.undo.entries.len());
        let mut undone = 0usize;
        while self.undo.entries.len() > mark {
            let entry = self.undo.entries.pop().expect("trail above mark");
            undone += 1;
            match entry {
                MVarUndo::Declared {
                    id,
                    prev_decl,
                    prev_user_name,
                    added_to_scope,
                    added_readers,
                    removed_readers,
                } => {
                    if let Some((uname, prev_id)) = prev_user_name {
                        match prev_id {
                            Some(old) => {
                                self.user_names.insert(uname, old);
                            }
                            None => {
                                self.user_names.remove(&uname);
                            }
                        }
                    }
                    match prev_decl {
                        Some(decl) => {
                            if decl.kind == MetavarKind::SyntheticOpaque {
                                self.synthetic_opaque.insert(id.clone(), ());
                            } else {
                                self.synthetic_opaque.remove(&id);
                            }
                            self.decls.insert(id.clone(), decl);
                        }
                        None => {
                            self.synthetic_opaque.remove(&id);
                            self.decls.remove(&id);
                        }
                    }
                    if added_to_scope && let Some(fresh) = &mut self.assignment_scope {
                        fresh.remove(&id);
                    }
                    for read in added_readers {
                        undone += 1;
                        self.declaration_readers.remove_member(&read, &id);
                    }
                    for read in removed_readers {
                        undone += 1;
                        self.declaration_readers.insert_member(&read, &id);
                    }
                }
                MVarUndo::Assigned {
                    id,
                    prev_revision,
                    added_readers,
                } => {
                    self.assignments.remove(&id);
                    self.revision = AssignmentRevision(prev_revision);
                    for dep in added_readers {
                        undone += 1;
                        self.readers.remove_member(&dep, &id);
                    }
                }
            }
        }
        self.undo.active -= 1;
        if self.undo.active == 0 {
            self.undo.entries.clear();
        }
        undone
    }

    /// Insert a generalized dependency only into a saved scope that already
    /// contains its auto-bound anchor. Other scopes and all metavariable
    /// metadata stay intact. The caller meters the declaration/context walks.
    pub(crate) fn insert_local_before(
        &mut self,
        id: &MVarId,
        anchor: &FVarId,
        local: &LocalDecl,
    ) -> Result<bool, MetavarError> {
        debug_assert_eq!(self.undo.active, 0);
        let declaration = self
            .decls
            .get(id)
            .ok_or_else(|| MetavarError::NotDeclared { id: id.clone() })?;
        let Some(position) = declaration
            .lctx
            .decls()
            .iter()
            .position(|entry| &entry.id == anchor)
        else {
            return Ok(false);
        };
        if declaration.lctx.contains(&local.id) {
            return Ok(false);
        }
        let mut locals = declaration.lctx.decls().to_vec();
        locals.insert(position, local.clone());
        let mut lctx = LocalContext::new();
        for entry in locals {
            match entry.value {
                Some(value) => {
                    lctx.add_let(entry.id, entry.user_name, entry.type_, value);
                }
                None => {
                    lctx.add_param(entry.id, entry.user_name, entry.type_, entry.binder_info);
                }
            }
        }
        let dependencies =
            Self::collect_from(std::iter::once(&local.type_).chain(&local.value), None);
        self.change_decl(id, |declaration| declaration.lctx = lctx)?;
        for read in dependencies {
            self.declaration_readers.insert_member(&read, id);
        }
        Ok(true)
    }

    fn change_decl(
        &mut self,
        id: &MVarId,
        change: impl FnOnce(&mut MetavarDecl),
    ) -> Result<(), MetavarError> {
        self.decls
            .change(id, change)
            .ok_or_else(|| MetavarError::NotDeclared { id: id.clone() })
    }

    /// Change inference policy without replacing scope, dependencies, or assignments.
    pub(crate) fn set_kind(&mut self, id: &MVarId, kind: MetavarKind) -> Result<(), MetavarError> {
        debug_assert_eq!(self.undo.active, 0);
        self.change_decl(id, |declaration| declaration.kind = kind)?;
        if kind == MetavarKind::SyntheticOpaque {
            self.synthetic_opaque.insert(id.clone(), ());
        } else {
            self.synthetic_opaque.remove(id);
        }
        Ok(())
    }

    pub(crate) fn mark_instance_typed(&mut self, id: &MVarId) -> Result<(), MetavarError> {
        debug_assert_eq!(self.undo.active, 0);
        self.change_decl(id, |declaration| declaration.instance_typed = true)
    }

    pub(crate) fn set_scope_args(&mut self, id: &MVarId, count: usize) -> Result<(), MetavarError> {
        debug_assert_eq!(self.undo.active, 0);
        self.change_decl(id, |declaration| declaration.scope_args = Some(count))
    }

    pub fn is_declared(&self, id: &MVarId) -> bool {
        self.decls.contains_key(id)
    }

    pub fn is_assigned(&self, id: &MVarId) -> bool {
        self.assignments.contains_key(id)
    }

    pub fn get_assignment(&self, id: &MVarId) -> Option<&MetavarAssignment> {
        self.assignments.get(id)
    }

    pub fn get_assigned_expr(&self, id: &MVarId) -> Option<&Expr> {
        self.assignments.get(id).map(|a| &a.expr)
    }

    pub fn find_user_name(&self, user_name: &Name) -> Option<MVarId> {
        self.user_names.get(user_name).cloned()
    }

    /// Declare a metavariable and index its type and local context, including
    /// local let-values hidden by metadata. Replacement drops obsolete reads.
    #[allow(clippy::too_many_arguments)]
    pub fn declare(
        &mut self,
        id: MVarId,
        user_name: Name,
        type_: Expr,
        lctx: LocalContext,
        kind: MetavarKind,
        depth: u32,
        origin: Option<Name>,
    ) -> &MetavarDecl {
        self.declare_with_scope_args(id, user_name, type_, lctx, kind, depth, origin, None)
    }

    /// Declare a metavariable with an optional `scope_args` count, recording the
    /// full declaration atomically in any active speculative undo trail.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn declare_with_scope_args(
        &mut self,
        id: MVarId,
        user_name: Name,
        type_: Expr,
        lctx: LocalContext,
        kind: MetavarKind,
        depth: u32,
        origin: Option<Name>,
        scope_args: Option<usize>,
    ) -> &MetavarDecl {
        let added_to_scope = if !self.decls.contains_key(&id)
            && let Some(fresh) = &mut self.assignment_scope
        {
            fresh.insert(id.clone(), ()).is_none()
        } else {
            false
        };
        let read_mvars = Self::declaration_reads(&type_, &lctx);
        let mut removed_readers = Vec::new();
        if let Some(previous) = self.decls.get(&id) {
            for read in Self::declaration_reads(&previous.type_, &previous.lctx) {
                if !read_mvars.contains(&read) {
                    self.declaration_readers.remove_member(&read, &id);
                    if self.undo.active > 0 {
                        removed_readers.push(read);
                    }
                }
            }
        }
        let mut added_readers = Vec::new();
        for read in read_mvars {
            let inserted = self.declaration_readers.insert_member(&read, &id);
            if inserted && self.undo.active > 0 {
                added_readers.push(read);
            }
        }
        let prev_user_name = if !user_name.is_anonymous() && user_name != id.0 {
            let prev = self.user_names.insert(user_name.clone(), id.clone());
            Some((user_name.clone(), prev))
        } else {
            None
        };
        let prev_decl = self.decls.insert(
            id.clone(),
            MetavarDecl {
                id: id.clone(),
                user_name,
                type_,
                lctx,
                kind,
                instance_typed: false,
                depth,
                origin,
                delayed: None,
                scope_args,
            },
        );
        if kind == MetavarKind::SyntheticOpaque {
            self.synthetic_opaque.insert(id.clone(), ());
        } else {
            self.synthetic_opaque.remove(&id);
        }
        if self.undo.active > 0 {
            self.undo.entries.push(MVarUndo::Declared {
                id: id.clone(),
                prev_decl,
                prev_user_name,
                added_to_scope,
                added_readers,
                removed_readers,
            });
        }
        self.decls.get(&id).unwrap()
    }

    /// Check if `id` occurs after following assigned metavariables. No expanded
    /// expression is allocated merely to decide whether an assignment is cyclic.
    pub fn occurs_check(&self, id: &MVarId, expr: &Expr) -> bool {
        self.collect_mvars(expr).contains(id)
    }

    /// Assign a metavariable with justification and return all affected readers.
    /// An alias `?a := ?b` records `b -> a`, so assigning `b` later wakes readers
    /// of `a` as well. Validation precedes every mutation of either state map.
    pub fn assign(
        &mut self,
        id: MVarId,
        val: Expr,
        justification: AssignmentJustification,
    ) -> Result<HashSet<MVarId>, MetavarError> {
        let decl = self
            .decls
            .get(&id)
            .ok_or_else(|| MetavarError::NotDeclared { id: id.clone() })?;
        if !self.assignment_permitted(&id) {
            return Err(MetavarError::ReadOnly { id });
        }
        if decl.kind == MetavarKind::SyntheticOpaque
            && justification == AssignmentJustification::DirectDefEq
        {
            return Err(MetavarError::SyntheticOpaqueBlocked { id });
        }
        if self.assignments.contains_key(&id) {
            return Err(MetavarError::AlreadyAssigned { id });
        }
        // A direct alias reads the declaration even after the alias has a
        // value. Follow existing values for cycle detection only. Flattening
        // the reader edges would lose dependencies in those declarations.
        let dependencies = Self::collect_from(std::iter::once(&val), None);
        let values = dependencies
            .iter()
            .filter_map(|dep| self.get_assigned_expr(dep));
        if dependencies.contains(&id)
            || Self::collect_from(values, Some(&self.assignments)).contains(&id)
        {
            return Err(MetavarError::OccursCheckFailed { id });
        }
        let wake_ups = self.targeted_wake_up(&id);
        let mut added_readers = Vec::new();
        for dependency in dependencies {
            let inserted = self.readers.insert_member(&dependency, &id);
            if inserted && self.undo.active > 0 {
                added_readers.push(dependency);
            }
        }
        let prev_revision = self.revision.0;
        self.assignments.insert(
            id.clone(),
            MetavarAssignment {
                expr: val,
                justification,
            },
        );
        self.revision.0 = self.revision.0.saturating_add(1);
        if self.undo.active > 0 {
            self.undo.entries.push(MVarUndo::Assigned {
                id,
                prev_revision,
                added_readers,
            });
        }
        Ok(wake_ups)
    }

    /// Register a dependency: `reader` reads / depends on `read`.
    pub fn register_reader(&mut self, read: MVarId, reader: MVarId) {
        debug_assert_eq!(self.undo.active, 0);
        self.readers.insert_member(&read, &reader);
    }

    /// Return the transitive reverse-dependency closure, excluding the changed
    /// root itself. Explicit reader cycles terminate; unrelated goals stay asleep.
    /// The set is unordered: consumers must impose their stable scheduling order.
    pub fn targeted_wake_up(&self, id: &MVarId) -> HashSet<MVarId> {
        let mut affected = HashSet::new();
        let mut pending = vec![id];
        while let Some(current) = pending.pop() {
            for reader in self
                .declaration_readers
                .get(current)
                .into_iter()
                .chain(self.readers.get(current))
                .flat_map(SharedSet::keys)
            {
                if reader != id && affected.insert(reader.clone()) {
                    pending.push(reader);
                }
            }
        }
        affected
    }

    /// Instantiate assigned metavariables with an explicit postorder worklist.
    /// Every reachable input node is visited once, including through assignment
    /// chains. Rebuilt shared subterms stay shared; unchanged nodes are reused.
    ///
    /// Node addresses are local memo keys only, never ordering or persisted
    /// identity. Input roots and assignments stay borrowed for the whole walk,
    /// so an input allocation cannot disappear and have its address reused.
    ///
    /// An application whose head is an assigned metavariable is beta-reduced
    /// against its instantiated arguments, as the pin's `instantiateMVars`
    /// (`instantiate_direct_fn::visit_app`): after `apply Prod.Lex.right`, the
    /// goal `?s y (y + 1)` with `?s := fun a b => a < b` is `y < y + 1`, not a
    /// beta redex that `omega` and the goal display then see.
    #[allow(clippy::too_many_lines)]
    pub fn instantiate(&self, expr: &Expr) -> Expr {
        if self.assignments.is_empty() || !expr.has_expr_mvar() {
            return expr.clone();
        }
        // A term without unknowns is its own result, and is never entered here.
        let mut done: FastMap<*const ExprNode, Expr> = FastMap::default();
        let mut pending = vec![(expr, false)];
        while let Some((current, exit)) = pending.pop() {
            let key = std::ptr::from_ref(current.node());
            if done.contains_key(&key) {
                continue;
            }
            if !exit {
                pending.push((current, true));
                match current.node() {
                    ExprNode::MVar { id } => {
                        if let Some(assignment) = self.assignments.get(id)
                            && assignment.expr.has_expr_mvar()
                        {
                            pending.push((&assignment.expr, false));
                        }
                    }
                    _ => {
                        for child in expression_children(current).into_iter().flatten() {
                            if child.has_expr_mvar() {
                                pending.push((child, false));
                            }
                        }
                    }
                }
                continue;
            }
            let child = |input: &Expr| {
                if !input.has_expr_mvar() {
                    return input.clone();
                }
                done.get(&std::ptr::from_ref(input.node()))
                    .expect("postorder substitution finishes each child first")
                    .clone()
            };
            let result = if let ExprNode::MVar { id } = current.node() {
                self.assignments
                    .get(id)
                    .map_or_else(|| current.clone(), |assignment| child(&assignment.expr))
            } else if let Some((assignment, arguments)) =
                assigned_head(&self.assignments, current)
                // Any other head is the structural rebuild below, which keeps sharing.
                && matches!(
                    child(&assignment.expr).node(),
                    ExprNode::Lam { .. } | ExprNode::LetE { .. } | ExprNode::MData { .. }
                )
            {
                let head = child(&assignment.expr);
                let arguments: Vec<Expr> = arguments.into_iter().map(child).collect();
                // A bound-variable index past `u32` cannot be substituted; the
                // application itself is definitionally the same term.
                apply_beta(&head, &arguments)
                    .unwrap_or_else(|_| arguments.into_iter().fold(head, Expr::app))
            } else if expression_children(current)
                .into_iter()
                .flatten()
                .all(|input| std::ptr::eq(child(input).node(), input.node()))
            {
                current.clone()
            } else {
                match current.node() {
                    ExprNode::App { f, a } => Expr::app(child(f), child(a)),
                    ExprNode::Lam {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } => Expr::lam(
                        binder_name.clone(),
                        child(binder_type),
                        child(body),
                        *binder_info,
                    ),
                    ExprNode::ForallE {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } => Expr::forall_e(
                        binder_name.clone(),
                        child(binder_type),
                        child(body),
                        *binder_info,
                    ),
                    ExprNode::LetE {
                        decl_name,
                        type_,
                        value,
                        body,
                        non_dep,
                    } => Expr::let_e(
                        decl_name.clone(),
                        child(type_),
                        child(value),
                        child(body),
                        *non_dep,
                    ),
                    ExprNode::MData { data, expr } => Expr::mdata(data.clone(), child(expr)),
                    ExprNode::Proj {
                        struct_name,
                        idx,
                        expr,
                    } => Expr::proj(struct_name.clone(), *idx, child(expr)),
                    ExprNode::BVar { .. }
                    | ExprNode::FVar { .. }
                    | ExprNode::MVar { .. }
                    | ExprNode::Sort { .. }
                    | ExprNode::Const { .. }
                    | ExprNode::Lit { .. } => current.clone(),
                }
            };
            done.insert(key, result);
        }
        done.remove(&std::ptr::from_ref(expr.node()))
            .expect("postorder substitution finishes the root")
    }

    /// Collect unassigned metavariables through every expression container and
    /// assignment edge. Shared terms and repeated assignment references are
    /// scanned once, without recursion or expression expansion.
    pub fn collect_mvars(&self, expr: &Expr) -> HashSet<MVarId> {
        Self::collect_from(std::iter::once(expr), Some(&self.assignments))
    }

    /// Keep direct references stable even when an alias is assigned between
    /// declaration and replacement. Wake-up follows assignment edges separately.
    fn declaration_reads(type_: &Expr, lctx: &LocalContext) -> HashSet<MVarId> {
        let fields = lctx
            .decls()
            .iter()
            .flat_map(|local| std::iter::once(&local.type_).chain(&local.value));
        Self::collect_from(std::iter::once(type_).chain(fields), None)
    }

    fn collect_from<'a>(
        roots: impl IntoIterator<Item = &'a Expr>,
        assignments: Option<&'a SharedTable<MVarId, MetavarAssignment>>,
    ) -> HashSet<MVarId> {
        let mut mvars = HashSet::new();
        let mut visited = FastSet::default();
        let mut roots = roots.into_iter();
        let mut pending = Vec::new();
        while let Some(current) = pending.pop().or_else(|| roots.next()) {
            if !current.has_expr_mvar() || !visited.insert(std::ptr::from_ref(current.node())) {
                continue;
            }
            match current.node() {
                ExprNode::MVar { id } => {
                    if let Some(assignment) = assignments.and_then(|map| map.get(id)) {
                        pending.push(&assignment.expr);
                    } else {
                        mvars.insert(id.clone());
                    }
                }
                _ => pending.extend(expression_children(current).into_iter().flatten()),
            }
        }
        mvars
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::expr::BinderInfo;
    use fln_core::level::Level;
    use fln_core::options::KVMap;

    fn declare(store: &mut MetavarStore, name: &str) -> MVarId {
        let id = MVarId(Name::from_components([name]));
        store.declare(
            id.clone(),
            id.0.clone(),
            Expr::sort(Level::one()),
            LocalContext::new(),
            MetavarKind::Natural,
            0,
            None,
        );
        id
    }

    fn metadata(expr: Expr) -> Expr {
        Expr::mdata(KVMap::new(), expr)
    }

    #[test]
    fn generalized_locals_rebase_only_anchored_scopes_and_preserve_state() {
        let mut store = MetavarStore::new();
        let outside = declare(&mut store, "outside");
        store
            .assign(
                outside.clone(),
                Expr::sort(Level::zero()),
                AssignmentJustification::DirectDefEq,
            )
            .unwrap();
        let type_dep = declare(&mut store, "carrier_type");
        let value_dep = declare(&mut store, "carrier_value");
        let anchor = FVarId(Name::from_components(["auto"]));
        let tail = FVarId(Name::from_components(["tail"]));
        let mut scope = LocalContext::new();
        scope.add_param(
            anchor.clone(),
            anchor.0.clone(),
            Expr::sort(Level::one()),
            BinderInfo::Implicit,
        );
        scope.add_let(
            tail.clone(),
            tail.0.clone(),
            Expr::sort(Level::one()),
            Expr::sort(Level::zero()),
        );
        let inside = MVarId(Name::from_components(["inside"]));
        store.declare(
            inside.clone(),
            inside.0.clone(),
            Expr::sort(Level::one()),
            scope,
            MetavarKind::SyntheticOpaque,
            3,
            Some(Name::from_components(["origin"])),
        );
        store
            .change_decl(&inside, |declaration| {
                declaration.delayed = Some(DelayedAssignment {
                    fvars: vec![anchor.clone()],
                    val: Expr::fvar(anchor.clone()),
                });
                declaration.scope_args = Some(2);
            })
            .unwrap();
        let original_inside = store.get_decl(&inside).unwrap().clone();
        let original_outside = store.get_decl(&outside).unwrap().clone();
        let assignments = store.assignments().clone();
        let revision = store.assignment_revision();
        let carrier = LocalDecl {
            id: FVarId(Name::from_components(["carrier"])),
            user_name: Name::from_components(["carrier"]),
            type_: metadata(Expr::mvar(type_dep.clone())),
            value: Some(metadata(Expr::mvar(value_dep.clone()))),
            binder_info: BinderInfo::Default,
            index: 99,
        };
        assert!(
            !store
                .insert_local_before(&outside, &anchor, &carrier)
                .unwrap()
        );
        assert!(
            store
                .insert_local_before(&inside, &anchor, &carrier)
                .unwrap()
        );
        assert_eq!(store.get_decl(&outside), Some(&original_outside));
        let mut rebased = store.get_decl(&inside).unwrap().clone();
        assert_eq!(
            rebased
                .lctx
                .decls()
                .iter()
                .map(|local| (local.id.clone(), local.index))
                .collect::<Vec<_>>(),
            [(carrier.id.clone(), 0), (anchor, 1), (tail, 2)]
        );
        assert_eq!(
            rebased.lctx.decls()[2].value,
            original_inside.lctx.decls()[1].value
        );
        rebased.lctx = original_inside.lctx.clone();
        assert_eq!(rebased, original_inside);
        assert_eq!(store.assignments(), &assignments);
        assert_eq!(store.assignment_revision(), revision);
        assert_eq!(
            store.targeted_wake_up(&type_dep),
            HashSet::from([inside.clone()])
        );
        assert_eq!(
            store.targeted_wake_up(&value_dep),
            HashSet::from([inside.clone()])
        );
        let snapshot = store.clone();
        assert!(
            !store
                .insert_local_before(&inside, &carrier.id, &carrier)
                .unwrap()
        );
        assert_eq!(store, snapshot);
    }

    #[test]
    fn metadata_cannot_hide_a_direct_cycle_and_refusal_is_atomic() {
        let mut store = MetavarStore::new();
        let id = declare(&mut store, "m");
        let before = store.clone();
        assert_eq!(
            store.assign(
                id.clone(),
                metadata(Expr::mvar(id.clone())),
                AssignmentJustification::DirectDefEq,
            ),
            Err(MetavarError::OccursCheckFailed { id }),
        );
        assert_eq!(store, before);
    }

    #[test]
    fn metadata_cannot_hide_a_cycle_through_an_assignment() {
        let mut store = MetavarStore::new();
        let a = declare(&mut store, "a");
        let b = declare(&mut store, "b");
        store
            .assign(
                a.clone(),
                metadata(Expr::mvar(b.clone())),
                AssignmentJustification::DirectDefEq,
            )
            .unwrap();
        let before = store.clone();
        assert_eq!(
            store.assign(
                b.clone(),
                metadata(Expr::mvar(a)),
                AssignmentJustification::DirectDefEq,
            ),
            Err(MetavarError::OccursCheckFailed { id: b }),
        );
        assert_eq!(store, before);
    }

    #[test]
    fn metadata_and_unassigned_dependencies_survive_substitution() {
        let mut store = MetavarStore::new();
        let a = declare(&mut store, "a");
        let b = declare(&mut store, "b");
        store
            .assign(
                a.clone(),
                metadata(Expr::mvar(b.clone())),
                AssignmentJustification::DirectDefEq,
            )
            .unwrap();
        let input = metadata(Expr::mvar(a));
        assert_eq!(store.collect_mvars(&input), HashSet::from([b.clone()]));
        assert_eq!(
            store.instantiate(&input),
            metadata(metadata(Expr::mvar(b.clone()))),
        );
        let value = Expr::sort(Level::zero());
        store
            .assign(b, value.clone(), AssignmentJustification::DirectDefEq)
            .unwrap();
        assert_eq!(store.instantiate(&input), metadata(metadata(value)));
        assert!(store.collect_mvars(&input).is_empty());
    }

    #[test]
    fn every_expression_container_is_substituted() {
        let mut store = MetavarStore::new();
        let id = declare(&mut store, "m");
        let name = Name::from_components(["x"]);
        let build = |term: Expr| {
            Expr::let_e(
                name.clone(),
                term.clone(),
                Expr::lam(
                    name.clone(),
                    term.clone(),
                    Expr::app(term.clone(), Expr::bvar(0).unwrap()),
                    BinderInfo::Implicit,
                ),
                Expr::forall_e(
                    name.clone(),
                    term.clone(),
                    Expr::proj(name.clone(), 2, metadata(term)),
                    BinderInfo::InstImplicit,
                ),
                true,
            )
        };
        let input = build(Expr::mvar(id.clone()));
        assert_eq!(store.collect_mvars(&input), HashSet::from([id.clone()]));
        let value = Expr::sort(Level::zero());
        store
            .assign(id, value.clone(), AssignmentJustification::DirectDefEq)
            .unwrap();
        assert_eq!(store.instantiate(&input), build(value));
    }

    /// The pin's `instantiateMVars` beta-reduces an assigned head (`apply_beta` with
    /// `preserve_data = false`, `zeta = true`), and only that head.
    #[test]
    fn an_assigned_head_is_beta_reduced_against_its_arguments() {
        let constant = |name: &str| Expr::const_(Name::from_components([name]), Vec::new());
        let bvar = |index: u32| Expr::bvar(index).unwrap();
        let lam = |body: Expr| {
            Expr::lam(
                Name::from_components(["x"]),
                constant("T"),
                body,
                BinderInfo::Default,
            )
        };
        let apps = |head: Expr, arguments: &[Expr]| {
            arguments.iter().fold(head, |function, argument| {
                Expr::app(function, argument.clone())
            })
        };
        let (a, b, c) = (constant("a"), constant("b"), constant("c"));
        let reduce = |value: Expr, arguments: &[Expr]| {
            let mut store = MetavarStore::new();
            let id = declare(&mut store, "f");
            store
                .assign(id.clone(), value, AssignmentJustification::DirectDefEq)
                .unwrap();
            store.instantiate(&apps(Expr::mvar(id), arguments))
        };
        // Each lambda consumes one argument, in order.
        assert_eq!(
            reduce(
                lam(lam(apps(constant("g"), &[bvar(0), bvar(1)]))),
                &[a.clone(), b.clone()]
            ),
            apps(constant("g"), &[b.clone(), a.clone()]),
        );
        // Arguments left over are applied to the result.
        assert_eq!(
            reduce(
                lam(Expr::app(constant("g"), bvar(0))),
                &[a.clone(), b.clone()]
            ),
            apps(constant("g"), &[a.clone(), b.clone()]),
        );
        // A `let` and metadata on the spine are removed while arguments remain.
        let spine = metadata(Expr::let_e(
            Name::from_components(["z"]),
            constant("T"),
            c.clone(),
            lam(apps(constant("h"), &[bvar(1), bvar(0)])),
            false,
        ));
        assert_eq!(
            reduce(spine, std::slice::from_ref(&a)),
            apps(constant("h"), &[c, a.clone()]),
        );
        // The result is not reduced further.
        let inner = Expr::app(lam(bvar(0)), bvar(0));
        assert_eq!(
            reduce(lam(inner), std::slice::from_ref(&a)),
            Expr::app(lam(bvar(0)), a.clone()),
        );
        // A non-lambda assignment is applied as it is.
        assert_eq!(
            reduce(constant("g"), std::slice::from_ref(&a)),
            Expr::app(constant("g"), a.clone()),
        );
        // An assignment chain is followed before reducing; an unassigned head is kept.
        let mut store = MetavarStore::new();
        let f = declare(&mut store, "f");
        let g = declare(&mut store, "g");
        let open = declare(&mut store, "open");
        store
            .assign(
                f.clone(),
                Expr::mvar(g.clone()),
                AssignmentJustification::DirectDefEq,
            )
            .unwrap();
        store
            .assign(g, lam(bvar(0)), AssignmentJustification::DirectDefEq)
            .unwrap();
        assert_eq!(
            store.instantiate(&Expr::app(Expr::mvar(f.clone()), a.clone())),
            a
        );
        assert_eq!(
            store.instantiate(&Expr::app(
                Expr::mvar(open.clone()),
                Expr::app(Expr::mvar(f), b.clone())
            )),
            Expr::app(Expr::mvar(open), b),
        );
    }

    #[test]
    fn an_unaffected_open_subterm_keeps_its_identity() {
        let mut store = MetavarStore::new();
        let assigned = declare(&mut store, "assigned");
        let open = declare(&mut store, "open");
        store
            .assign(
                assigned,
                Expr::sort(Level::zero()),
                AssignmentJustification::DirectDefEq,
            )
            .unwrap();
        let input = metadata(Expr::mvar(open));
        let output = store.instantiate(&input);
        assert!(std::ptr::eq(input.node(), output.node()));
    }

    #[test]
    fn exponentially_shared_input_is_not_expanded_into_a_tree() {
        let mut store = MetavarStore::new();
        let id = declare(&mut store, "m");
        let mut input = Expr::mvar(id.clone());
        for _ in 0..60 {
            input = Expr::app(input.clone(), input);
        }
        assert_eq!(store.collect_mvars(&input), HashSet::from([id.clone()]));
        let value = Expr::sort(Level::zero());
        store
            .assign(id, value.clone(), AssignmentJustification::DirectDefEq)
            .unwrap();
        let mut output = store.instantiate(&input);
        for _ in 0..60 {
            let ExprNode::App { f, a } = output.node() else {
                panic!("shared application shape must be retained");
            };
            assert!(std::ptr::eq(f.node(), a.node()));
            output = f.clone();
        }
        assert_eq!(output, value);
    }

    #[test]
    fn deep_substitution_and_occurs_check_fit_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(|| {
                let mut store = MetavarStore::new();
                let id = declare(&mut store, "m");
                let mut input = Expr::mvar(id.clone());
                for _ in 0..20_000 {
                    input = metadata(input);
                }
                assert!(store.occurs_check(&id, &input));
                store
                    .assign(
                        id,
                        Expr::sort(Level::zero()),
                        AssignmentJustification::DirectDefEq,
                    )
                    .unwrap();
                assert!(!store.instantiate(&input).has_expr_mvar());
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn assigning_an_alias_target_wakes_transitive_readers_only() {
        let mut store = MetavarStore::new();
        let a = declare(&mut store, "a");
        let b = declare(&mut store, "b");
        let c = declare(&mut store, "c");
        let unrelated = declare(&mut store, "unrelated");
        let reader = MVarId(Name::from_components(["reader"]));
        store.declare(
            reader.clone(),
            reader.0.clone(),
            metadata(Expr::mvar(a.clone())),
            LocalContext::new(),
            MetavarKind::Natural,
            0,
            None,
        );
        store
            .assign(
                a.clone(),
                metadata(Expr::mvar(b.clone())),
                AssignmentJustification::DirectDefEq,
            )
            .unwrap();
        store
            .assign(
                b.clone(),
                Expr::mvar(c.clone()),
                AssignmentJustification::DirectDefEq,
            )
            .unwrap();
        let affected = store
            .assign(
                c,
                Expr::sort(Level::zero()),
                AssignmentJustification::DirectDefEq,
            )
            .unwrap();
        assert_eq!(affected, HashSet::from([a, b, reader]));
        assert!(!affected.contains(&unrelated));
    }

    #[test]
    fn local_types_and_let_values_participate_in_the_dependency_graph() {
        let mut store = MetavarStore::new();
        let type_dep = declare(&mut store, "type_dep");
        let value_dep = declare(&mut store, "value_dep");
        let mut lctx = LocalContext::new();
        let x = Name::from_components(["x"]);
        lctx.add_param(
            FVarId(x.clone()),
            x,
            metadata(Expr::mvar(type_dep.clone())),
            BinderInfo::Default,
        );
        let y = Name::from_components(["y"]);
        lctx.add_let(
            FVarId(y.clone()),
            y,
            Expr::sort(Level::one()),
            metadata(Expr::mvar(value_dep.clone())),
        );
        let reader = MVarId(Name::from_components(["reader"]));
        store.declare(
            reader.clone(),
            reader.0.clone(),
            Expr::sort(Level::one()),
            lctx,
            MetavarKind::Natural,
            0,
            None,
        );
        assert_eq!(
            store.targeted_wake_up(&type_dep),
            HashSet::from([reader.clone()])
        );
        assert_eq!(store.targeted_wake_up(&value_dep), HashSet::from([reader]));
    }

    #[test]
    fn replacing_a_telescope_wakes_only_the_current_constraint_readers() {
        use crate::constraint::{ConstraintKind, ConstraintQueue};

        let mut store = MetavarStore::new();
        let old_ty = declare(&mut store, "old_ty");
        let old_val = declare(&mut store, "old_val");
        let current = declare(&mut store, "current");
        let reader = declare(&mut store, "reader");
        let mut locals = LocalContext::new();
        let name = Name::from_components(["saved"]);
        locals.add_let(
            FVarId(name.clone()),
            name,
            Expr::sort(Level::one()),
            metadata(Expr::mvar(old_val.clone())),
        );
        store.declare(
            reader.clone(),
            reader.0.clone(),
            Expr::mvar(old_ty.clone()),
            locals,
            MetavarKind::Natural,
            0,
            None,
        );
        store.declare(
            reader.clone(),
            reader.0.clone(),
            metadata(Expr::mvar(current.clone())),
            LocalContext::new(),
            MetavarKind::Natural,
            0,
            None,
        );
        let mut queue = ConstraintQueue::new();
        let waiting = queue.enqueue(
            ConstraintKind::DefEq {
                lhs: Expr::mvar(reader.clone()),
                rhs: Expr::sort(Level::zero()),
            },
            HashSet::from([reader]),
            0,
        );
        for unrelated in [old_ty, old_val] {
            let woken = queue
                .assign_mvar(
                    &mut store,
                    unrelated,
                    Expr::sort(Level::zero()),
                    AssignmentJustification::DirectDefEq,
                )
                .unwrap();
            assert!(woken.is_empty());
            assert!(queue.constraints().contains_key(&waiting));
        }
        let woken = queue
            .assign_mvar(
                &mut store,
                current,
                Expr::sort(Level::zero()),
                AssignmentJustification::DirectDefEq,
            )
            .unwrap();
        assert_eq!(woken.len(), 1);
        assert_eq!(woken[0].id, waiting);
        assert!(queue.is_empty());
    }

    #[test]
    fn assignment_order_preserves_reads_in_an_already_assigned_alias_type() {
        use crate::constraint::{ConstraintKind, ConstraintQueue};

        for alias_first in [false, true] {
            let mut store = MetavarStore::new();
            let input = declare(&mut store, "input");
            let alias = declare(&mut store, "alias");
            let reader = declare(&mut store, "reader");
            store.declare(
                alias.clone(),
                alias.0.clone(),
                Expr::mvar(input.clone()),
                LocalContext::new(),
                MetavarKind::Natural,
                0,
                None,
            );
            let original = store.clone();
            let mark = store.begin_trial();
            let mut assignments = [
                (alias.clone(), Expr::sort(Level::zero())),
                (reader.clone(), metadata(Expr::mvar(alias))),
            ];
            if !alias_first {
                assignments.reverse();
            }
            for (id, value) in assignments {
                store
                    .assign(id, value, AssignmentJustification::UserGiven)
                    .unwrap();
            }
            // A ground instantiation still depends on the alias's declared type.
            let kind = ConstraintKind::DefEq {
                lhs: Expr::mvar(reader.clone()),
                rhs: Expr::sort(Level::zero()),
            };
            assert_eq!(kind.dependencies(&store), HashSet::from([input.clone()]));
            let mut queue = ConstraintQueue::new();
            let waiting = queue.enqueue(kind, HashSet::from([reader]), 0);
            let woken = queue
                .assign_mvar(
                    &mut store,
                    input,
                    Expr::sort(Level::one()),
                    AssignmentJustification::UserGiven,
                )
                .unwrap();
            assert_eq!(woken.len(), 1, "alias_first={alias_first}");
            assert_eq!(woken[0].id, waiting);
            store.rollback_trial(mark);
            assert_eq!(store, original);
        }
    }

    #[test]
    fn replacing_a_declaration_after_an_alias_assignment_removes_its_original_read() {
        for assign_first in [false, true] {
            let mut store = MetavarStore::new();
            let alias = declare(&mut store, "alias");
            let input = declare(&mut store, "input");
            let id = MVarId(Name::from_components(["reader"]));
            let assign = |store: &mut MetavarStore| {
                store
                    .assign(
                        alias.clone(),
                        Expr::mvar(input.clone()),
                        AssignmentJustification::DirectDefEq,
                    )
                    .unwrap();
            };
            if assign_first {
                assign(&mut store);
            }
            store.declare(
                id.clone(),
                id.0.clone(),
                Expr::mvar(alias.clone()),
                LocalContext::new(),
                MetavarKind::Natural,
                0,
                None,
            );
            if !assign_first {
                assign(&mut store);
            }
            assert_eq!(
                store.targeted_wake_up(&input),
                HashSet::from([alias.clone(), id])
            );
            declare(&mut store, "reader");
            assert_eq!(store.targeted_wake_up(&input), HashSet::from([alias]));
        }
    }

    #[test]
    fn overlapping_reads_survive_replacement_and_nested_trial_rollback() {
        let mut store = MetavarStore::new();
        let a = declare(&mut store, "a");
        let b = declare(&mut store, "b");
        let c = declare(&mut store, "c");
        let id = declare(&mut store, "reader");
        let replace = |store: &mut MetavarStore, input: &MVarId| {
            store.declare(
                id.clone(),
                id.0.clone(),
                Expr::mvar(input.clone()),
                LocalContext::new(),
                MetavarKind::Natural,
                0,
                None,
            );
        };
        replace(&mut store, &a);
        let original = store.clone();
        let outer = store.begin_trial();
        replace(&mut store, &b);
        assert!(store.targeted_wake_up(&a).is_empty());
        let inner = store.begin_trial();
        replace(&mut store, &c);
        store.commit_trial(inner);
        assert!(store.targeted_wake_up(&b).is_empty());
        assert_eq!(store.targeted_wake_up(&c), HashSet::from([id.clone()]));
        store.rollback_trial(outer);
        assert_eq!(store, original);

        // Each former declaration edge is still independently required.
        store.register_reader(a.clone(), id.clone());
        replace(&mut store, &b);
        store
            .assign(
                id.clone(),
                Expr::mvar(b.clone()),
                AssignmentJustification::UserGiven,
            )
            .unwrap();
        let baseline = store.clone();
        let outer = store.begin_trial();
        replace(&mut store, &c);
        let inner = store.begin_trial();
        replace(&mut store, &a);
        store.rollback_trial(inner);
        store.commit_trial(outer);
        for input in [&a, &b, &c] {
            assert_eq!(store.targeted_wake_up(input), HashSet::from([id.clone()]));
        }
        assert!(baseline.targeted_wake_up(&c).is_empty());
    }

    #[test]
    fn explicit_reader_cycles_terminate_without_waking_the_root() {
        let mut store = MetavarStore::new();
        let a = declare(&mut store, "a");
        let b = declare(&mut store, "b");
        store.register_reader(a.clone(), a.clone());
        store.register_reader(a.clone(), b.clone());
        store.register_reader(b.clone(), a.clone());
        assert_eq!(store.targeted_wake_up(&a), HashSet::from([b]));
    }

    #[test]
    fn child_assignment_dependencies_do_not_leak_into_a_snapshot() {
        let mut parent = MetavarStore::new();
        let a = declare(&mut parent, "a");
        let b = declare(&mut parent, "b");
        let mut child = parent.clone();
        child
            .assign(
                a.clone(),
                Expr::mvar(b.clone()),
                AssignmentJustification::DirectDefEq,
            )
            .unwrap();
        assert_eq!(child.targeted_wake_up(&b), HashSet::from([a.clone()]));
        assert!(parent.targeted_wake_up(&b).is_empty());
        assert!(!parent.is_assigned(&a));
    }

    #[test]
    fn trial_rollback_and_commit_preserve_exact_store_state() {
        let mut store = MetavarStore::new();
        let a = declare(&mut store, "a");
        let b = declare(&mut store, "b");
        let baseline = store.clone();

        // Outer trial with a nested rolled-back inner trial and a committed inner trial.
        let outer = store.begin_trial();
        let c = declare(&mut store, "c");
        store
            .assign(
                a.clone(),
                Expr::mvar(c.clone()),
                AssignmentJustification::DirectDefEq,
            )
            .unwrap();
        let inner = store.begin_trial();
        let d = declare(&mut store, "d");
        store
            .assign(
                b.clone(),
                Expr::mvar(d.clone()),
                AssignmentJustification::DirectDefEq,
            )
            .unwrap();
        let undone_inner = store.rollback_trial(inner);
        assert!(undone_inner >= 2);
        assert!(!store.is_assigned(&b));
        assert!(store.get_decl(&d).is_none());
        assert!(store.targeted_wake_up(&d).is_empty());
        assert!(store.is_assigned(&a));
        assert_eq!(store.targeted_wake_up(&c), HashSet::from([a.clone()]));

        // Rolling back outer restores the exact pre-trial baseline (decls, assignments, readers, revision).
        let undone_outer = store.rollback_trial(outer);
        assert!(undone_outer >= 2);
        assert_eq!(store, baseline);
        assert!(store.targeted_wake_up(&c).is_empty());
        assert!(store.targeted_wake_up(&b).is_empty());

        // Committing a trial retains its mutations identically to non-trial execution.
        let mut direct = baseline.clone();
        direct
            .assign(
                a.clone(),
                Expr::mvar(b.clone()),
                AssignmentJustification::DirectDefEq,
            )
            .unwrap();
        let mark = store.begin_trial();
        store
            .assign(
                a.clone(),
                Expr::mvar(b.clone()),
                AssignmentJustification::DirectDefEq,
            )
            .unwrap();
        store.commit_trial(mark);
        assert_eq!(store, direct);
        assert_eq!(store.targeted_wake_up(&b), HashSet::from([a]));
    }

    #[test]
    fn synthetic_opaque_index_and_mentions_id_track_kind_assignments_and_rollback() {
        let mut store = MetavarStore::new();
        let nat = Expr::const_(Name::from_components(["Nat"]), vec![]);
        let dangling = MVarId(Name::from_components(["dangling_hole"]));
        let a = MVarId(Name::from_components(["a"]));
        let b = MVarId(Name::from_components(["b"]));
        let c = MVarId(Name::from_components(["c"]));

        store.declare(
            a.clone(),
            Name::from_components(["a"]),
            Expr::mvar(dangling.clone()),
            LocalContext::new(),
            MetavarKind::SyntheticOpaque,
            0,
            None,
        );
        assert!(store.mentions_id(&a));
        assert!(store.mentions_id(&dangling));
        assert!(!store.mentions_id(&b));
        assert_eq!(
            store
                .synthetic_opaque_ids()
                .cloned()
                .collect::<HashSet<_>>(),
            HashSet::from([a.clone()])
        );

        // `set_kind` updates the `synthetic_opaque` operational index in both directions.
        store.set_kind(&a, MetavarKind::Synthetic).unwrap();
        assert!(store.synthetic_opaque_ids().next().is_none());
        store.set_kind(&a, MetavarKind::SyntheticOpaque).unwrap();
        assert_eq!(
            store
                .synthetic_opaque_ids()
                .cloned()
                .collect::<HashSet<_>>(),
            HashSet::from([a.clone()])
        );

        // Trial declaration + assignment mentioning an undeclared ID, then rollback.
        let dangling_val = MVarId(Name::from_components(["dangling_val"]));
        let mark = store.begin_trial();
        store.declare(
            b.clone(),
            Name::from_components(["b"]),
            nat.clone(),
            LocalContext::new(),
            MetavarKind::SyntheticOpaque,
            0,
            None,
        );
        store.declare(
            c.clone(),
            Name::from_components(["c"]),
            nat,
            LocalContext::new(),
            MetavarKind::Natural,
            0,
            None,
        );
        store
            .assign(
                c.clone(),
                Expr::mvar(dangling_val.clone()),
                AssignmentJustification::DirectDefEq,
            )
            .unwrap();
        assert!(store.mentions_id(&b));
        assert!(store.mentions_id(&dangling_val));
        assert_eq!(
            store
                .synthetic_opaque_ids()
                .cloned()
                .collect::<HashSet<_>>(),
            HashSet::from([a.clone(), b.clone()])
        );

        store.rollback_trial(mark);
        assert!(!store.mentions_id(&b));
        assert!(!store.mentions_id(&c));
        assert!(!store.mentions_id(&dangling_val));
        assert!(store.mentions_id(&a));
        assert!(store.mentions_id(&dangling));
        assert_eq!(
            store
                .synthetic_opaque_ids()
                .cloned()
                .collect::<HashSet<_>>(),
            HashSet::from([a])
        );
    }
}
