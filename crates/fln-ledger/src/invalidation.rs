//! §13.2 & §13.3 — True-dependency-cone invalidation, early cutoff,
//! Merkle logical-root frontier, and `fln build explain` causal chains.
//!
//! Every traversal uses deterministic `BTreeMap` / `BTreeSet` structures so
//! invalidation cones, topological orders, early-cutoff decisions, and rebuild
//! explanations are 100% schedule-independent (FL-INV-01).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_hash::domain::Digest;
use fln_hash::root::{LogicalRoot, LogicalRootBuilder};

use crate::dbsp::ZSet;
use crate::record::{
    DeclDepEdge, DeclRecordInput, DependencyEdgeKind, LedgerError, LedgerInconclusive, LedgerLimits,
};
use crate::{BodyClass, BuildExplain, CacheOutcome, ChangeClass, InvalidationCone, LedgerRecord};

/// Content digest of an inserted record plus the reverse-reference delta it produced.
type InsertedDelta = (Digest, ZSet<(Name, Name, DependencyEdgeKind)>);

/// One committed entry inside a [`LedgerGraph`], retaining the separated
/// statement/value hashes, typed dependency edges, read options, and optional
/// source-module grouping (for honest comparison against file-cone rebuilds).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LedgerGraphEntry {
    pub record: LedgerRecord,
    pub value_hash: Option<Digest>,
    pub dep_edges: Vec<DeclDepEdge>,
    pub read_options: Vec<Name>,
    pub module_name: Option<Name>,
}

/// Summary of an early-cutoff incremental recomputation pass (§13.2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EarlyCutoffReport {
    /// Records whose bodies/statements were actually re-executed.
    pub recomputed: Vec<Name>,
    /// Records whose recomputation produced identical semantic digests,
    /// halting cascade propagation to their downstream dependents.
    pub cut_off: Vec<Name>,
    /// Downstream records in the initial candidate cone that were skipped
    /// thanks to early cutoff.
    pub skipped_by_cutoff: Vec<Name>,
    /// Updated logical root of the frontier after applying all recomputations.
    pub new_logical_root: LogicalRoot,
}

/// Comparison between Reference file-cone rebuilds and Ledger native true-cone
/// rebuilds for `fln build explain` (§13.3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DualRebuildDecision {
    /// Declarations that file-granular Lake would rebuild (file + transitive file importers).
    pub reference_file_cone: Vec<Name>,
    /// Declarations that Ledger's true-dependency-cone actually invalidates.
    pub native_true_cone: Vec<Name>,
    /// Declarations saved by declaration-granular invalidation.
    pub bypassed_declarations: Vec<Name>,
    /// Detailed explanation for the requested target declaration (if affected or queried).
    pub target_explain: BuildExplain,
}

/// Deterministic Merkle DAG of content-addressed declaration records (§13.1/§13.2).
#[derive(Debug, Clone, Default)]
pub struct LedgerGraph {
    /// All committed records indexed by content digest (immutable Merkle history).
    entries: BTreeMap<Digest, LedgerGraphEntry>,
    /// Active declaration name -> current frontier record digest.
    active_by_name: BTreeMap<Name, Digest>,
    /// Active reverse edges keyed by upstream declaration `Name` so early-cutoff
    /// skipped dependents remain reachable after upstream digest updates.
    active_reverse_by_name: BTreeMap<Name, BTreeSet<(Name, DependencyEdgeKind)>>,
    /// DBSP signed Z-set view of active `(upstream, dependent, kind)` reverse
    /// reference edges, maintained incrementally in `O(|ΔD|)` on every commit.
    reverse_ref_zset: ZSet<(Name, Name, DependencyEdgeKind)>,
}

impl LedgerGraph {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn get(&self, digest: &Digest) -> Option<&LedgerGraphEntry> {
        self.entries.get(digest)
    }

    pub fn get_active(&self, name: &Name) -> Option<&LedgerGraphEntry> {
        self.active_by_name
            .get(name)
            .and_then(|d| self.entries.get(d))
    }

    pub fn active_entries(&self) -> impl Iterator<Item = &LedgerGraphEntry> {
        self.active_by_name
            .values()
            .filter_map(|d| self.entries.get(d))
    }

    /// Current DBSP Z-set of active `(upstream, dependent, kind)` reverse
    /// reference edges, isomorphic to `active_reverse_by_name`.
    pub fn reverse_ref_zset(&self) -> &ZSet<(Name, Name, DependencyEdgeKind)> {
        &self.reverse_ref_zset
    }

    /// Insert a declaration record into the Merkle DAG, verifying every direct
    /// dependency exists in the graph (no dangling Merkle edges).
    pub fn insert_input(
        &mut self,
        input: DeclRecordInput,
        module_name: Option<Name>,
    ) -> Result<Digest, LedgerError> {
        self.insert_input_with_delta(input, module_name)
            .map(|(digest, _)| digest)
    }

    /// Insert a declaration record into the Merkle DAG and return both its
    /// content digest and the exact signed DBSP reverse-reference Z-set delta
    /// `ΔR ∈ Z[(upstream, dependent, kind)]` produced by this commit.
    pub fn insert_input_with_delta(
        &mut self,
        input: DeclRecordInput,
        module_name: Option<Name>,
    ) -> Result<InsertedDelta, LedgerError> {
        let (record, dep_edges, value_hash, read_options) = input.into_record();
        let mut upstream_names: Vec<(Name, DependencyEdgeKind)> =
            Vec::with_capacity(dep_edges.len());
        for edge in &dep_edges {
            let Some(up) = self.entries.get(&edge.dependency) else {
                return Err(LedgerError::MissingDependency(edge.dependency));
            };
            upstream_names.push((up.record.name.clone(), edge.kind));
        }
        let digest = record.hash;
        let prev_digest = self.active_by_name.get(&record.name).copied();
        let mut delta: ZSet<(Name, Name, DependencyEdgeKind)> = ZSet::zero();
        if prev_digest != Some(digest) {
            if let Some(old_digest) = prev_digest {
                for (up_name, kind) in self.unlink_active_reverse_edges(&record.name, old_digest) {
                    delta.add_weight((up_name, record.name.clone(), kind), -1);
                }
            }
            let mut inserted_edges: BTreeSet<(Name, DependencyEdgeKind)> = BTreeSet::new();
            for (up_name, kind) in upstream_names {
                if inserted_edges.insert((up_name.clone(), kind)) {
                    self.active_reverse_by_name
                        .entry(up_name.clone())
                        .or_default()
                        .insert((record.name.clone(), kind));
                    delta.add_weight((up_name, record.name.clone(), kind), 1);
                }
            }
            self.reverse_ref_zset.integrate_in_place(&delta);
        }
        self.active_by_name.insert(record.name.clone(), digest);
        self.entries.insert(
            digest,
            LedgerGraphEntry {
                record,
                value_hash,
                dep_edges,
                read_options,
                module_name,
            },
        );
        Ok((digest, delta))
    }

    fn unlink_active_reverse_edges(
        &mut self,
        dependent_name: &Name,
        old_digest: Digest,
    ) -> Vec<(Name, DependencyEdgeKind)> {
        let old_upstreams: Vec<(Name, DependencyEdgeKind)> = self
            .entries
            .get(&old_digest)
            .map(|entry| {
                entry
                    .dep_edges
                    .iter()
                    .filter_map(|edge| {
                        self.entries
                            .get(&edge.dependency)
                            .map(|up| (up.record.name.clone(), edge.kind))
                    })
                    .collect()
            })
            .unwrap_or_default();
        let mut removed = Vec::new();
        for (up_name, kind) in old_upstreams {
            if let Some(set) = self.active_reverse_by_name.get_mut(&up_name)
                && set.remove(&(dependent_name.clone(), kind))
            {
                removed.push((up_name, kind));
            }
        }
        removed
    }

    /// Compute the canonical Merkle [`LogicalRoot`] of all currently active
    /// declarations in this frontier (via `fln-hash::root::LogicalRootBuilder`).
    pub fn logical_root(&self, options: Option<&KVMap>) -> LogicalRoot {
        let mut builder = LogicalRootBuilder::new();
        for (name, digest) in &self.active_by_name {
            builder.add_decl(name, *digest);
        }
        if let Some(opts) = options {
            builder.set_options(opts);
        }
        builder.finalize()
    }

    /// Compute the true-dependency [`InvalidationCone`] rooted at `root` under
    /// `change` (and optional changed option name for `ChangeClass::Options`),
    /// returning affected records in deterministic topological order.
    pub fn compute_invalidation_cone(
        &self,
        root: Digest,
        change: ChangeClass,
        changed_option: Option<&Name>,
        limits: LedgerLimits,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Result<InvalidationCone, LedgerError> {
        let Some(root_entry) = self.entries.get(&root) else {
            return Err(LedgerError::MissingDependency(root));
        };

        let mut steps = 0u64;
        let mut tick = |cancel: &mut dyn FnMut() -> bool| -> Result<(), LedgerError> {
            if cancel() {
                return Err(LedgerInconclusive::Cancelled.into());
            }
            steps = steps.saturating_add(1);
            if steps > limits.max_steps {
                return Err(LedgerInconclusive::StepLimit.into());
            }
            Ok(())
        };

        // BFS over active reverse dependency edges (keyed by declaration Name so
        // early-cutoff skipped nodes remain reachable across upstream updates).
        // Track the bitmask of propagated ChangeClasses per digest so a node
        // reached first via a weaker Body edge (`ReadsValue`) is STILL re-visited
        // if another edge reaches it with a stronger `Interface`/`EpochBump` class.
        let active_set: BTreeSet<Digest> = self.active_by_name.values().copied().collect();
        let mut affected_set: BTreeSet<Digest> = BTreeSet::new();
        let mut seen_changes: BTreeMap<Digest, u8> = BTreeMap::new();
        let mut queue: VecDeque<(Name, ChangeClass, BodyClass)> = VecDeque::new();
        affected_set.insert(root);
        seen_changes.insert(root, change_class_bit(change));
        queue.push_back((
            root_entry.record.name.clone(),
            change,
            root_entry.record.body_class,
        ));

        while let Some((cur_name, cur_change, cur_body_class)) = queue.pop_front() {
            tick(cancel)?;
            let Some(dependents) = self.active_reverse_by_name.get(&cur_name) else {
                continue;
            };
            for (dep_name, edge_kind) in dependents {
                tick(cancel)?;
                let Some(&dep_digest) = self.active_by_name.get(dep_name) else {
                    continue;
                };
                let Some(dep_entry) = self.entries.get(&dep_digest) else {
                    continue;
                };
                if !edge_propagates_change(
                    cur_change,
                    cur_body_class,
                    *edge_kind,
                    changed_option,
                    &dep_entry.read_options,
                ) {
                    continue;
                }
                if affected_set.insert(dep_digest) && affected_set.len() > limits.max_nodes {
                    return Err(LedgerInconclusive::NodeLimit.into());
                }
                // Conservative transitive propagation once a downstream node
                // is invalidated (unless cut off early during recomputation).
                // In particular, once a node is invalidated by an option
                // change, its own elaborated output may change, so its
                // downstream dependents must propagate conservatively as
                // `Interface` even if they did not directly read that option.
                let next_change = match cur_change {
                    ChangeClass::Body if *edge_kind == DependencyEdgeKind::ReadsValue => {
                        ChangeClass::Body
                    }
                    ChangeClass::EpochBump => ChangeClass::EpochBump,
                    _ => ChangeClass::Interface,
                };
                let bit = change_class_bit(next_change);
                let mask = seen_changes.entry(dep_digest).or_insert(0);
                if (*mask & bit) == 0 {
                    *mask |= bit;
                    queue.push_back((dep_name.clone(), next_change, dep_entry.record.body_class));
                }
            }
        }

        let affected = self.topo_sort_subset(&affected_set, limits, &mut steps, cancel)?;
        let bypassed = active_set
            .iter()
            .filter(|d| !affected_set.contains(d))
            .count() as u64;

        Ok(InvalidationCone {
            root,
            affected,
            bypassed,
        })
    }

    /// Drive incremental recomputation over a candidate invalidation cone with
    /// **early cutoff** (§13.2): whenever recomputing a node yields the exact
    /// same `(statement_hash, value_hash)` as before, its downstream dependents
    /// are NOT re-executed unless another of their inputs actually changed.
    #[allow(clippy::too_many_arguments)]
    pub fn recompute_with_early_cutoff<F>(
        &mut self,
        root: Digest,
        change: ChangeClass,
        changed_option: Option<&Name>,
        options: Option<&KVMap>,
        limits: LedgerLimits,
        cancel: &mut dyn FnMut() -> bool,
        mut recompute: F,
    ) -> Result<EarlyCutoffReport, LedgerError>
    where
        F: FnMut(
            &LedgerGraphEntry,
            &BTreeMap<Digest, Digest>,
        ) -> Result<DeclRecordInput, LedgerError>,
    {
        let cone = self.compute_invalidation_cone(root, change, changed_option, limits, cancel)?;
        let mut old_to_new: BTreeMap<Digest, Digest> = BTreeMap::new();
        let mut semantically_changed_names: BTreeSet<Name> = BTreeSet::new();
        let mut recomputed = Vec::new();
        let mut cut_off = Vec::new();
        let mut skipped_by_cutoff = Vec::new();

        for old_digest in cone.affected {
            if cancel() {
                return Err(LedgerInconclusive::Cancelled.into());
            }
            let Some(old_entry) = self.entries.get(&old_digest).cloned() else {
                continue;
            };
            let is_root = old_digest == root;
            let any_upstream_changed = old_entry.dep_edges.iter().any(|e| {
                self.entries
                    .get(&e.dependency)
                    .is_some_and(|up| semantically_changed_names.contains(&up.record.name))
            });
            let directly_affected_by_env = match change {
                ChangeClass::Options => match changed_option {
                    Some(opt) => old_entry.read_options.iter().any(|o| o == opt),
                    None => true,
                },
                ChangeClass::EpochBump => true,
                _ => false,
            };

            if !is_root && !any_upstream_changed && !directly_affected_by_env {
                skipped_by_cutoff.push(old_entry.record.name.clone());
                continue;
            }

            let new_input = recompute(&old_entry, &old_to_new)?;
            let new_stmt = new_input.statement_hash;
            let new_val = new_input.value_hash;
            let old_stmt = old_entry.record.statement_hash;
            let old_val = old_entry.value_hash;
            let module_name = old_entry.module_name.clone();
            let decl_name = old_entry.record.name.clone();

            let new_digest = self.insert_input(new_input, module_name)?;
            old_to_new.insert(old_digest, new_digest);
            recomputed.push(decl_name.clone());

            if new_stmt == old_stmt && new_val == old_val {
                // Early cutoff: inputs changed, semantic outputs did not!
                cut_off.push(decl_name);
            } else {
                semantically_changed_names.insert(decl_name);
            }
        }

        Ok(EarlyCutoffReport {
            recomputed,
            cut_off,
            skipped_by_cutoff,
            new_logical_root: self.logical_root(options),
        })
    }

    /// Compute the dual rebuild decision (`fln build explain <target>`, §13.3):
    /// compares what file-granular Reference Lake would rebuild vs Ledger's
    /// true dependency cone, and emits the shortest deterministic causal chain
    /// from `root` to `target`.
    pub fn explain_rebuild(
        &self,
        root: Digest,
        change: ChangeClass,
        changed_option: Option<&Name>,
        target: &Name,
        limits: LedgerLimits,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Result<DualRebuildDecision, LedgerError> {
        let cone = self.compute_invalidation_cone(root, change, changed_option, limits, cancel)?;
        let native_set: BTreeSet<Digest> = cone.affected.iter().copied().collect();
        let native_true_cone: Vec<Name> = cone
            .affected
            .iter()
            .filter_map(|d| self.entries.get(d).map(|e| e.record.name.clone()))
            .collect();

        // Compute Reference file-cone: root's entire module + all modules transitively importing it.
        let reference_file_digests = self.compute_file_cone(root);
        let reference_file_cone: Vec<Name> = reference_file_digests
            .iter()
            .filter_map(|d| self.entries.get(d).map(|e| e.record.name.clone()))
            .collect();
        let bypassed_declarations: Vec<Name> = reference_file_digests
            .iter()
            .filter(|d| !native_set.contains(d))
            .filter_map(|d| self.entries.get(d).map(|e| e.record.name.clone()))
            .collect();

        let (cache, chain) = match self.active_by_name.get(target).copied() {
            Some(target_digest) if native_set.contains(&target_digest) => {
                let chain = self.shortest_causal_chain(root, target_digest, &native_set);
                (CacheOutcome::Miss, chain)
            }
            Some(_) => (CacheOutcome::Hit, Vec::new()),
            None => (CacheOutcome::Unavailable, Vec::new()),
        };

        Ok(DualRebuildDecision {
            reference_file_cone,
            native_true_cone,
            bypassed_declarations,
            target_explain: BuildExplain {
                target: target.clone(),
                cause: change,
                chain,
                cache,
            },
        })
    }

    fn compute_file_cone(&self, root: Digest) -> Vec<Digest> {
        let Some(root_mod) = self
            .entries
            .get(&root)
            .and_then(|e| e.module_name.as_ref())
            .cloned()
        else {
            return vec![root];
        };

        // Module -> importing modules (derived from active cross-module edges).
        let mut mod_importers: BTreeMap<Name, BTreeSet<Name>> = BTreeMap::new();
        for entry in self.active_entries() {
            let Some(dep_mod) = entry.module_name.as_ref() else {
                continue;
            };
            for edge in &entry.dep_edges {
                if let Some(up_mod) = self
                    .entries
                    .get(&edge.dependency)
                    .and_then(|e| e.module_name.as_ref())
                    && up_mod != dep_mod
                {
                    mod_importers
                        .entry(up_mod.clone())
                        .or_default()
                        .insert(dep_mod.clone());
                }
            }
        }

        let mut dirty_mods: BTreeSet<Name> = BTreeSet::new();
        let mut q = VecDeque::new();
        dirty_mods.insert(root_mod.clone());
        q.push_back(root_mod);
        while let Some(m) = q.pop_front() {
            if let Some(importers) = mod_importers.get(&m) {
                for imp in importers {
                    if dirty_mods.insert(imp.clone()) {
                        q.push_back(imp.clone());
                    }
                }
            }
        }

        self.active_by_name
            .values()
            .copied()
            .filter(|d| {
                self.entries
                    .get(d)
                    .and_then(|e| e.module_name.as_ref())
                    .is_some_and(|m| dirty_mods.contains(m))
            })
            .collect()
    }

    fn shortest_causal_chain(
        &self,
        root: Digest,
        target: Digest,
        allowed: &BTreeSet<Digest>,
    ) -> Vec<Digest> {
        if root == target {
            return vec![root];
        }
        let mut parent: BTreeMap<Digest, Digest> = BTreeMap::new();
        let mut q = VecDeque::new();
        q.push_back(root);
        let mut visited = BTreeSet::new();
        visited.insert(root);

        while let Some(cur) = q.pop_front() {
            if cur == target {
                break;
            }
            let Some(cur_name) = self.entries.get(&cur).map(|e| &e.record.name) else {
                continue;
            };
            if let Some(deps) = self.active_reverse_by_name.get(cur_name) {
                for (next_name, _) in deps {
                    if let Some(&next) = self.active_by_name.get(next_name)
                        && allowed.contains(&next)
                        && visited.insert(next)
                    {
                        parent.insert(next, cur);
                        q.push_back(next);
                    }
                }
            }
        }

        let mut chain = Vec::new();
        let mut cur = target;
        chain.push(cur);
        while let Some(&prev) = parent.get(&cur) {
            chain.push(prev);
            cur = prev;
        }
        chain.reverse();
        chain
    }

    fn topo_sort_subset(
        &self,
        subset: &BTreeSet<Digest>,
        limits: LedgerLimits,
        steps: &mut u64,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Result<Vec<Digest>, LedgerError> {
        // Kahn's algorithm with deterministic BTreeSet frontier (FL-INV-01).
        let mut indegree: BTreeMap<Digest, usize> = BTreeMap::new();
        let mut adj: BTreeMap<Digest, BTreeSet<Digest>> = BTreeMap::new();
        for &d in subset {
            indegree.insert(d, 0);
        }
        for &d in subset {
            if cancel() {
                return Err(LedgerInconclusive::Cancelled.into());
            }
            *steps = steps.saturating_add(1);
            if *steps > limits.max_steps {
                return Err(LedgerInconclusive::StepLimit.into());
            }
            if let Some(entry) = self.entries.get(&d) {
                for edge in &entry.dep_edges {
                    // Resolve upstream to its active digest inside `subset` when available
                    // (preserves topo ordering across early-cutoff digest updates).
                    let resolved_dep = self
                        .entries
                        .get(&edge.dependency)
                        .and_then(|up| self.active_by_name.get(&up.record.name).copied())
                        .filter(|active_d| subset.contains(active_d))
                        .unwrap_or(edge.dependency);
                    if subset.contains(&resolved_dep)
                        && resolved_dep != d
                        && adj.entry(resolved_dep).or_default().insert(d)
                        && let Some(deg) = indegree.get_mut(&d)
                    {
                        *deg += 1;
                    }
                }
            }
        }

        let mut ready: BTreeSet<Digest> = indegree
            .iter()
            .filter_map(|(&d, &deg)| (deg == 0).then_some(d))
            .collect();
        let mut order = Vec::with_capacity(subset.len());

        while let Some(cur) = ready.pop_first() {
            if cancel() {
                return Err(LedgerInconclusive::Cancelled.into());
            }
            *steps = steps.saturating_add(1);
            if *steps > limits.max_steps {
                return Err(LedgerInconclusive::StepLimit.into());
            }
            order.push(cur);
            if let Some(nexts) = adj.get(&cur) {
                for &nxt in nexts {
                    if let Some(deg) = indegree.get_mut(&nxt) {
                        *deg = deg.saturating_sub(1);
                        if *deg == 0 {
                            ready.insert(nxt);
                        }
                    }
                }
            }
        }

        // If any cycle exists in caller data, append remaining nodes deterministically.
        if order.len() < subset.len() {
            let emitted: BTreeSet<Digest> = order.iter().copied().collect();
            for &d in subset {
                if !emitted.contains(&d) {
                    order.push(d);
                }
            }
        }

        Ok(order)
    }
}

/// The §13.2 invalidation-matrix propagation law: conservative everywhere
/// (anything not proven irrelevant propagates; `OpaqueBarrier` always propagates).
const fn change_class_bit(change: ChangeClass) -> u8 {
    match change {
        ChangeClass::Proof => 1 << 0,
        ChangeClass::Body => 1 << 1,
        ChangeClass::Interface => 1 << 2,
        ChangeClass::Options => 1 << 3,
        ChangeClass::EpochBump => 1 << 4,
    }
}

fn edge_propagates_change(
    change: ChangeClass,
    source_body_class: BodyClass,
    edge: DependencyEdgeKind,
    changed_option: Option<&Name>,
    dependent_read_options: &[Name],
) -> bool {
    if edge == DependencyEdgeKind::OpaqueBarrier {
        return true;
    }
    match change {
        // Proof bodies of theorems are proof-irrelevant: downstream typed
        // dependents never depend on which proof term inhabited a theorem.
        ChangeClass::Proof => match source_body_class {
            BodyClass::Theorem => false,
            _ => matches!(
                edge,
                DependencyEdgeKind::ReadsValue | DependencyEdgeKind::Unfolds
            ),
        },
        // Body changes only propagate out of reducible definitions along
        // value-reading / unfolding edges (not ReadsType-only edges, and not
        // out of Opaque/Theorem/Axiom declarations).
        ChangeClass::Body => match source_body_class {
            BodyClass::Opaque | BodyClass::Theorem | BodyClass::Axiom => false,
            _ => matches!(
                edge,
                DependencyEdgeKind::ReadsValue | DependencyEdgeKind::Unfolds
            ),
        },
        // Interface (statement/type) changes propagate along every dependency edge.
        ChangeClass::Interface => true,
        // Option changes propagate to nodes that declared reading the changed
        // option (or conservatively everywhere when no specific option is named).
        ChangeClass::Options => match changed_option {
            Some(opt) => dependent_read_options.iter().any(|o| o == opt),
            None => true,
        },
        // Epoch bumps invalidate transitively unless proven bridged via EpochBridge.
        ChangeClass::EpochBump => true,
    }
}
