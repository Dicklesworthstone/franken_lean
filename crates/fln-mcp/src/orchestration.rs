//! §16.3 — Transactional multi-agent orchestration: O(1) branch forking,
//! disjoint impact-region partitioning, untrusted patch proposals, kernel-check
//! admission gating, semantic conflict detection, atomic commit or full
//! rollback to `rollback_root`, and [`MissionReceipt`] emission.

use std::collections::{BTreeMap, BTreeSet};

use fln_core::name::Name;

use crate::snapshot::{SnapshotDelta, SnapshotStore, sha256, write_name};
use crate::{AgentRecord, McpError, McpInconclusive, MergeOutcome, MissionReceipt};

/// Semantic summary of one declaration inside a mission's base/merged environment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MissionDeclState {
    pub name: Name,
    pub statement_hash: [u8; 32],
    pub value_hash: Option<[u8; 32]>,
    pub reads_declarations: BTreeSet<Name>,
    pub writes_extensions: BTreeSet<Name>,
    pub reads_extensions: BTreeSet<Name>,
}

/// Disjoint impact-region assignment plus forked snapshot branch for one agent.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AgentAssignment {
    pub agent_id: String,
    pub branch_snapshot_id: u64,
    pub impact_region: BTreeSet<Name>,
}

/// An untrusted patch proposal submitted by an agent (§16.3).
///
/// Agents NEVER mutate trusted state directly: every proposal must stay inside
/// its assigned impact region, pass the kernel checker with a receipt digest,
/// and commute cleanly with all peer proposals before atomic commit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PatchProposal {
    pub agent_id: String,
    pub target_declaration: Name,
    pub new_statement_hash: [u8; 32],
    pub new_value_hash: Option<[u8; 32]>,
    pub reads_declarations: BTreeSet<Name>,
    pub writes_extensions: BTreeSet<Name>,
    pub reads_extensions: BTreeSet<Name>,
}

/// Kernel verification verdict for a single [`PatchProposal`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KernelProposalVerdict {
    Accepted { receipt_digest: [u8; 32] },
    Rejected { reason: String },
    Inconclusive(McpInconclusive),
}

/// Full outcome of executing a transactional multi-agent mission.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MissionExecutionResult {
    pub receipt: MissionReceipt,
    /// Committed merged snapshot ID in [`SnapshotStore`] (`Some` iff `MergeOutcome::Success`).
    pub committed_snapshot_id: Option<u64>,
    /// Final environment state (either merged on `Success`, or exact pre-mission `base_env` on rollback/conflict).
    pub final_env: BTreeMap<Name, MissionDeclState>,
    /// Final environment logical root (`rollback_root` on rollback/conflict).
    pub final_env_root: [u8; 32],
    /// Receipt digests for every kernel-accepted proposal (empty on rollback/conflict).
    pub accepted_receipts: BTreeMap<Name, [u8; 32]>,
}

/// Transactional multi-agent mission coordinator (§16.3).
#[derive(Debug, Clone)]
pub struct MissionCoordinator {
    mission_id: String,
    base_snapshot_id: u64,
    rollback_root: [u8; 32],
    base_env: BTreeMap<Name, MissionDeclState>,
    assignments: BTreeMap<String, AgentAssignment>,
    finalized: bool,
}

impl MissionCoordinator {
    /// Start a new transactional mission by:
    /// 1. verifying all per-agent impact regions are pairwise disjoint;
    /// 2. recording the exact pre-mission `rollback_root`;
    /// 3. forking an O(1) snapshot branch per agent in `store`.
    pub fn start_mission(
        store: &mut SnapshotStore,
        mission_id: impl Into<String>,
        base_snapshot_id: u64,
        base_env: BTreeMap<Name, MissionDeclState>,
        agent_regions: BTreeMap<String, BTreeSet<Name>>,
    ) -> Result<Self, McpError> {
        let base_stored = store.get_live(base_snapshot_id)?;
        let rollback_root = base_stored.env_root();

        // Enforce strict disjointness across all agent impact regions BEFORE forking.
        let mut owner_by_decl: BTreeMap<Name, String> = BTreeMap::new();
        let mut overlaps = Vec::new();
        for (agent_id, region) in &agent_regions {
            for decl in region {
                if let Some(prev_owner) = owner_by_decl.insert(decl.clone(), agent_id.clone()) {
                    overlaps.push(format!(
                        "overlapping impact region on `{}` between `{prev_owner}` and `{agent_id}`",
                        decl.to_display_string()
                    ));
                }
            }
        }
        if !overlaps.is_empty() {
            return Err(McpError::Conflict(overlaps));
        }

        // Fork an isolated snapshot branch per agent (deterministic BTreeMap order).
        let mut assignments: BTreeMap<String, AgentAssignment> = BTreeMap::new();
        for (agent_id, impact_region) in agent_regions {
            let branch_snapshot_id =
                match store.fork_delta(base_snapshot_id, SnapshotDelta::AdvanceJournal(1)) {
                    Ok(receipt) => receipt.snapshot_id,
                    Err(err) => {
                        for assign in assignments.values() {
                            if store.get(assign.branch_snapshot_id).is_some() {
                                let _ = store.prune_subtree(assign.branch_snapshot_id);
                            }
                        }
                        return Err(err);
                    }
                };
            assignments.insert(
                agent_id.clone(),
                AgentAssignment {
                    agent_id,
                    branch_snapshot_id,
                    impact_region,
                },
            );
        }

        Ok(Self {
            mission_id: mission_id.into(),
            base_snapshot_id,
            rollback_root,
            base_env,
            assignments,
            finalized: false,
        })
    }

    pub fn mission_id(&self) -> &str {
        &self.mission_id
    }

    pub fn rollback_root(&self) -> [u8; 32] {
        self.rollback_root
    }

    pub fn assignments(&self) -> &BTreeMap<String, AgentAssignment> {
        &self.assignments
    }

    /// Deterministically validate, kernel-check, conflict-check, and either
    /// atomically commit OR roll back all submitted [`PatchProposal`]s.
    ///
    /// Order independence (FL-INV-01): proposals are canonicalized by
    /// `(agent_id, target_declaration)` before evaluation so thread arrival
    /// order never changes verdicts, conflicts, or merged roots.
    pub fn execute_and_merge<F>(
        &mut self,
        store: &mut SnapshotStore,
        proposals: &[PatchProposal],
        mut kernel_check: F,
    ) -> Result<MissionExecutionResult, McpError>
    where
        F: FnMut(&PatchProposal, &BTreeMap<Name, MissionDeclState>) -> KernelProposalVerdict,
    {
        if self.finalized {
            return Err(McpError::PreconditionFailed(
                "mission has already been finalized".to_owned(),
            ));
        }
        self.finalized = true;

        // Canonical total order guarantees FL-INV-01 schedule independence even
        // when duplicate proposals arrive in arbitrary thread order.
        let mut ordered: Vec<&PatchProposal> = proposals.iter().collect();
        ordered.sort_by(|a, b| {
            a.agent_id
                .cmp(&b.agent_id)
                .then_with(|| a.target_declaration.cmp(&b.target_declaration))
                .then_with(|| a.new_statement_hash.cmp(&b.new_statement_hash))
                .then_with(|| a.new_value_hash.cmp(&b.new_value_hash))
        });

        let mut mod_counts: BTreeMap<String, u64> = BTreeMap::new();
        let mut agent_all_accepted: BTreeMap<String, bool> = BTreeMap::new();
        for agent_id in self.assignments.keys() {
            mod_counts.insert(agent_id.clone(), 0);
            agent_all_accepted.insert(agent_id.clone(), true);
        }

        let mut accepted_proposals: Vec<&PatchProposal> = Vec::new();
        let mut accepted_receipts: BTreeMap<Name, [u8; 32]> = BTreeMap::new();
        let mut rollback_reason: Option<String> = None;

        // Pre-scan duplicate targets BEFORE invoking `kernel_check` so duplicate
        // proposals for the same declaration never depend on arrival or check order.
        let mut seen_targets: BTreeSet<Name> = BTreeSet::new();
        let mut duplicate_targets: BTreeSet<Name> = BTreeSet::new();
        for prop in &ordered {
            if !seen_targets.insert(prop.target_declaration.clone()) {
                duplicate_targets.insert(prop.target_declaration.clone());
            }
        }

        // Phase 1: scope check + duplicate check + kernel check every proposal.
        for prop in &ordered {
            let Some(assign) = self.assignments.get(&prop.agent_id) else {
                rollback_reason.get_or_insert_with(|| {
                    format!("proposal from unassigned agent `{}`", prop.agent_id)
                });
                continue;
            };
            if !assign.impact_region.contains(&prop.target_declaration) {
                if let Some(flag) = agent_all_accepted.get_mut(&prop.agent_id) {
                    *flag = false;
                }
                rollback_reason.get_or_insert_with(|| {
                    format!(
                        "agent `{}` modified out-of-scope declaration `{}`",
                        prop.agent_id,
                        prop.target_declaration.to_display_string()
                    )
                });
                continue;
            }
            if duplicate_targets.contains(&prop.target_declaration) {
                if let Some(flag) = agent_all_accepted.get_mut(&prop.agent_id) {
                    *flag = false;
                }
                rollback_reason.get_or_insert_with(|| {
                    format!(
                        "duplicate proposal for declaration `{}` by agent `{}`",
                        prop.target_declaration.to_display_string(),
                        prop.agent_id
                    )
                });
                continue;
            }

            match kernel_check(prop, &self.base_env) {
                KernelProposalVerdict::Accepted { receipt_digest } => {
                    if let Some(cnt) = mod_counts.get_mut(&prop.agent_id) {
                        *cnt = cnt.saturating_add(1);
                    }
                    accepted_receipts.insert(prop.target_declaration.clone(), receipt_digest);
                    accepted_proposals.push(prop);
                }
                KernelProposalVerdict::Rejected { reason } => {
                    if let Some(flag) = agent_all_accepted.get_mut(&prop.agent_id) {
                        *flag = false;
                    }
                    rollback_reason.get_or_insert_with(|| {
                        format!(
                            "kernel rejected `{}` from `{}`: {reason}",
                            prop.target_declaration.to_display_string(),
                            prop.agent_id
                        )
                    });
                }
                KernelProposalVerdict::Inconclusive(reason) => {
                    if let Some(flag) = agent_all_accepted.get_mut(&prop.agent_id) {
                        *flag = false;
                    }
                    rollback_reason.get_or_insert_with(|| {
                        format!(
                            "kernel check inconclusive on `{}` from `{}`: {reason}",
                            prop.target_declaration.to_display_string(),
                            prop.agent_id
                        )
                    });
                }
            }
        }

        let agent_records = self.build_agent_records(&mod_counts, &agent_all_accepted);

        // Any scope violation or non-accepted kernel verdict rolls back ONLY this
        // mission's forked branches (leaving unrelated sibling branches intact!).
        if let Some(reason) = rollback_reason {
            self.prune_mission_branches(store);
            return Ok(MissionExecutionResult {
                receipt: MissionReceipt {
                    mission_id: self.mission_id.clone(),
                    agents: agent_records,
                    merge: MergeOutcome::RolledBack { reason },
                    rollback_root: self.rollback_root,
                },
                committed_snapshot_id: None,
                final_env: self.base_env.clone(),
                final_env_root: self.rollback_root,
                accepted_receipts: BTreeMap::new(),
            });
        }

        // Phase 2: cross-agent semantic conflict detection (read-after-write & extension collisions).
        let conflicts = detect_cross_agent_conflicts(&self.base_env, &accepted_proposals);
        if !conflicts.is_empty() {
            self.prune_mission_branches(store);
            return Ok(MissionExecutionResult {
                receipt: MissionReceipt {
                    mission_id: self.mission_id.clone(),
                    agents: agent_records,
                    merge: MergeOutcome::Conflict { conflicts },
                    rollback_root: self.rollback_root,
                },
                committed_snapshot_id: None,
                final_env: self.base_env.clone(),
                final_env_root: self.rollback_root,
                accepted_receipts: BTreeMap::new(),
            });
        }

        // Phase 3: atomic deterministic commit!
        let mut merged_env = self.base_env.clone();
        for prop in &accepted_proposals {
            merged_env.insert(
                prop.target_declaration.clone(),
                MissionDeclState {
                    name: prop.target_declaration.clone(),
                    statement_hash: prop.new_statement_hash,
                    value_hash: prop.new_value_hash,
                    reads_declarations: prop.reads_declarations.clone(),
                    writes_extensions: prop.writes_extensions.clone(),
                    reads_extensions: prop.reads_extensions.clone(),
                },
            );
        }
        let merged_root = compute_env_root(&merged_env);
        // Prune temporary speculative per-agent branches BEFORE committing so
        // (1) tight snapshot limits do not spuriously reject an otherwise valid
        // commit, and (2) even if the commit fork fails, no speculative branches leak.
        self.prune_mission_branches(store);
        let next_pos = store
            .get_live(self.base_snapshot_id)?
            .journal_position()
            .saturating_add(accepted_proposals.len() as u64 + 1);
        let committed_snapshot_id = store
            .fork_delta(
                self.base_snapshot_id,
                SnapshotDelta::SetEnvRootAndJournal {
                    env_root: merged_root,
                    journal_position: next_pos,
                },
            )?
            .snapshot_id;

        Ok(MissionExecutionResult {
            receipt: MissionReceipt {
                mission_id: self.mission_id.clone(),
                agents: agent_records,
                merge: MergeOutcome::Success,
                rollback_root: self.rollback_root,
            },
            committed_snapshot_id: Some(committed_snapshot_id),
            final_env: merged_env,
            final_env_root: merged_root,
            accepted_receipts,
        })
    }

    fn prune_mission_branches(&self, store: &mut SnapshotStore) {
        for assign in self.assignments.values() {
            if store.get(assign.branch_snapshot_id).is_some() {
                let _ = store.prune_subtree(assign.branch_snapshot_id);
            }
        }
    }

    fn build_agent_records(
        &self,
        mod_counts: &BTreeMap<String, u64>,
        agent_all_accepted: &BTreeMap<String, bool>,
    ) -> Vec<AgentRecord> {
        self.assignments
            .values()
            .map(|a| AgentRecord {
                agent_id: a.agent_id.clone(),
                impact_region: a.impact_region.iter().cloned().collect(),
                declarations_modified: mod_counts.get(&a.agent_id).copied().unwrap_or(0),
                all_accepted: agent_all_accepted.get(&a.agent_id).copied().unwrap_or(true),
            })
            .collect()
    }
}

fn detect_cross_agent_conflicts(
    base_env: &BTreeMap<Name, MissionDeclState>,
    proposals: &[&PatchProposal],
) -> Vec<String> {
    let mut conflicts: BTreeSet<String> = BTreeSet::new();

    for (i, left) in proposals.iter().enumerate() {
        let mut l_ext_writes = left.writes_extensions.clone();
        if let Some(prev) = base_env.get(&left.target_declaration) {
            l_ext_writes.extend(prev.writes_extensions.iter().cloned());
        }
        for right in &proposals[i + 1..] {
            if left.agent_id == right.agent_id {
                continue;
            }
            // Read-after-write hazards in either direction.
            if left.reads_declarations.contains(&right.target_declaration) {
                conflicts.insert(format!(
                    "read-after-write hazard: `{}` ({}) reads `{}` modified by `{}`",
                    left.target_declaration.to_display_string(),
                    left.agent_id,
                    right.target_declaration.to_display_string(),
                    right.agent_id
                ));
            }
            if right.reads_declarations.contains(&left.target_declaration) {
                conflicts.insert(format!(
                    "read-after-write hazard: `{}` ({}) reads `{}` modified by `{}`",
                    right.target_declaration.to_display_string(),
                    right.agent_id,
                    left.target_declaration.to_display_string(),
                    left.agent_id
                ));
            }

            // Extension write-write and write-read collisions across agents.
            let mut r_ext_writes = right.writes_extensions.clone();
            if let Some(prev) = base_env.get(&right.target_declaration) {
                r_ext_writes.extend(prev.writes_extensions.iter().cloned());
            }
            for ext in l_ext_writes
                .intersection(&r_ext_writes)
                .chain(l_ext_writes.intersection(&right.reads_extensions))
                .chain(left.reads_extensions.intersection(&r_ext_writes))
            {
                conflicts.insert(format!(
                    "extension conflict on `{}` between `{}` ({}) and `{}` ({})",
                    ext.to_display_string(),
                    left.target_declaration.to_display_string(),
                    left.agent_id,
                    right.target_declaration.to_display_string(),
                    right.agent_id
                ));
            }
        }
    }

    conflicts.into_iter().collect()
}

/// Deterministic canonical SHA-256 environment root over a `MissionDeclState` map.
pub fn compute_env_root(env: &BTreeMap<Name, MissionDeclState>) -> [u8; 32] {
    let mut out = Vec::new();
    out.extend_from_slice(b"fln.mcp.mission-env-root/1");
    out.extend_from_slice(&(env.len() as u64).to_le_bytes());
    for (name, decl) in env {
        write_name(&mut out, name);
        out.extend_from_slice(&decl.statement_hash);
        match decl.value_hash {
            Some(vh) => {
                out.push(1);
                out.extend_from_slice(&vh);
            }
            None => out.push(0),
        }
    }
    sha256(&out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ProofStateSnapshot;
    use crate::snapshot::{SnapshotEnvelope, SnapshotStore};

    fn dotted(s: &str) -> Name {
        Name::from_components(s.split('.'))
    }

    fn mk_region(name: &str) -> BTreeSet<Name> {
        let mut s = BTreeSet::new();
        s.insert(dotted(name));
        s
    }

    fn mk_root(snapshot_id: u64) -> SnapshotEnvelope {
        SnapshotEnvelope::from_snapshot(
            ProofStateSnapshot {
                snapshot_id,
                env_root: [0x01; 32],
                goals: Vec::new(),
                journal_position: 0,
            },
            1,
        )
    }

    #[test]
    fn start_mission_prunes_partial_branches_when_id_space_exhausted() {
        // Inserting root at u64::MAX - 1 leaves only u64::MAX available:
        // 1st agent succeeds at u64::MAX, 2nd agent fails with id exhaustion.
        let mut store = SnapshotStore::new();
        let base_id = store.insert_root(mk_root(u64::MAX - 1)).expect("root");
        let mut regions = BTreeMap::new();
        regions.insert("agent_a".to_owned(), mk_region("Foo.a"));
        regions.insert("agent_b".to_owned(), mk_region("Foo.b"));

        let err = MissionCoordinator::start_mission(
            &mut store,
            "m-cap",
            base_id,
            BTreeMap::new(),
            regions,
        )
        .expect_err("2nd agent fork must hit snapshot id space exhaustion");
        assert!(matches!(err, McpError::PreconditionFailed(_)));
        // The first agent's branch must have been cleaned up, leaving only the root.
        assert_eq!(store.len(), 1);
    }

    #[test]
    fn execute_and_merge_prunes_speculative_branches_before_commit_fork() {
        // Root at u64::MAX - 1 + 1 agent branch uses u64::MAX.
        // Pruning speculative branches before committing frees u64::MAX so commit succeeds
        // without leaking the temporary agent branch!
        let mut store = SnapshotStore::new();
        let base_id = store.insert_root(mk_root(u64::MAX - 1)).expect("root");
        let mut regions = BTreeMap::new();
        regions.insert("agent_a".to_owned(), mk_region("Foo.a"));

        let mut mission = MissionCoordinator::start_mission(
            &mut store,
            "m-exact",
            base_id,
            BTreeMap::new(),
            regions,
        )
        .expect("start");
        assert_eq!(store.len(), 2);

        let proposals = vec![PatchProposal {
            agent_id: "agent_a".to_owned(),
            target_declaration: dotted("Foo.a"),
            new_statement_hash: [0x10; 32],
            new_value_hash: Some([0x20; 32]),
            reads_declarations: BTreeSet::new(),
            writes_extensions: BTreeSet::new(),
            reads_extensions: BTreeSet::new(),
        }];
        let res = mission
            .execute_and_merge(&mut store, &proposals, |_, _| {
                KernelProposalVerdict::Accepted {
                    receipt_digest: [0x99; 32],
                }
            })
            .expect("commit should succeed after pruning speculative branch");
        assert_eq!(res.receipt.merge, MergeOutcome::Success);
        assert!(res.committed_snapshot_id.is_some());
        // Root + committed snapshot = 2 (speculative agent branch pruned).
        assert_eq!(store.len(), 2);
    }
}
