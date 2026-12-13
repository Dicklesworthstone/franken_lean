//! Work-counter, scaling-axis, reference-codec parity, rollback/expiry/ceiling,
//! idempotency/capability, and planted-mutant tests for O(1) live Envoy forks
//! (`fln-live-fork-d5ii` / `fln-live-fork-test-wyby`).
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use fln_core::expr::Expr;
use fln_core::level::Level;
use fln_core::name::Name;
use fln_core::options::DataValue;
use fln_mcp::{
    CapabilityScope, CapabilityToken, Caveat, ConsensusPolicy, EnvoyDispatcher, Goal,
    HandlerOutput, Hypothesis, MAX_TAG_DELTA_DEPTH, MacaroonSecret, McpError, McpInconclusive,
    McpLimits, McpTool, ProofStateSnapshot, ResourceFacts, SnapshotDelta, SnapshotEnvelope,
    SnapshotStore, SnapshotStoreLimits, SnapshotWork, ToolBudget, ToolRequest,
    decode_snapshot_envelope, encode_snapshot_envelope,
};

fn true_expr() -> Expr {
    Expr::const_(Name::from_components(["True"]), vec![])
}

fn nat_expr() -> Expr {
    Expr::const_(Name::from_components(["Nat"]), vec![])
}

fn build_goals(goal_count: usize, hyps_per_goal: usize) -> Vec<Goal> {
    let target = true_expr();
    let nat = nat_expr();
    let mut goals = Vec::with_capacity(goal_count);
    for idx in 0..goal_count {
        let mut hypotheses = Vec::with_capacity(hyps_per_goal);
        for h in 0..hyps_per_goal {
            hypotheses.push(Hypothesis {
                name: Name::from_components([format!("h_{h}").as_str()]),
                ty: nat.clone(),
                value: None,
            });
        }
        goals.push(Goal {
            index: idx as u32,
            target: target.clone(),
            hypotheses,
            tag: None,
        });
    }
    goals
}

fn build_envelope(
    goal_count: usize,
    hyps_per_goal: usize,
    mvar_count: usize,
    epoch: u64,
) -> SnapshotEnvelope {
    let mut env = SnapshotEnvelope::from_snapshot(
        ProofStateSnapshot {
            snapshot_id: 0,
            goals: build_goals(goal_count, hyps_per_goal),
            env_root: [0x24; 32],
            journal_position: 0,
        },
        epoch,
    );
    let nat = nat_expr();
    for m in 0..mvar_count {
        env.metavar_assignments.insert(
            Name::from_components([format!("m_{m:05}").as_str()]),
            nat.clone(),
        );
    }
    env
}

/// Assert exact bit-for-bit parity between `SnapshotStore::export_snapshot`,
/// `SnapshotStore::materialize_envelope`, and independent `encode_snapshot_envelope`
/// + `decode_snapshot_envelope`.
fn assert_export_matches_reference(store: &mut SnapshotStore, id: u64, label: &str) -> [u8; 32] {
    let (materialized, _mat_work) = store
        .materialize_envelope(id, McpLimits::default())
        .unwrap_or_else(|e| panic!("{label}: materialize failed: {e}"));
    let ref_bytes = encode_snapshot_envelope(&materialized);
    let ref_hash = materialized.content_hash();

    let exported = store
        .export_snapshot(id, McpLimits::default())
        .unwrap_or_else(|e| panic!("{label}: export failed: {e}"));
    assert_eq!(
        exported.bytes, ref_bytes,
        "{label}: streaming FLNSNP01 bytes diverged from reference encode_snapshot_envelope"
    );
    assert_eq!(
        exported.content_hash, ref_hash,
        "{label}: exported SHA-256 diverged from reference content_hash"
    );
    assert_eq!(exported.work.encoded_bytes, ref_bytes.len(), "{label}");
    assert_eq!(exported.work.hash_calls, 2, "{label}");
    assert_eq!(
        store.get(id).expect("handle").cached_content_hash(),
        Some(ref_hash),
        "{label}"
    );

    let decoded = decode_snapshot_envelope(&exported.bytes, McpLimits::default())
        .unwrap_or_else(|e| panic!("{label}: decode failed: {e}"));
    assert_eq!(decoded, materialized, "{label}: round-trip decode mismatch");
    ref_hash
}

/// Exact width matrix from `fln-live-fork-d5ii` / `fln-live-fork-test-wyby`:
/// hold store size fixed, vary goals 1 / 64 / 1024 / 4096 with sequential indices,
/// target `True`, epoch 1, no tags or assumptions. Measure untouched child,
/// position-only update, and first-goal tag separately, keeping parent alive,
/// and profile live fork vs explicit export separately.
#[test]
fn fork_work_scales_constantly_across_goal_widths_1_64_1024_4096() {
    let widths = [1usize, 64, 1024, 4096];
    let expected_encoded_lens = [168usize, 2373, 35_973, 143_493];

    for (idx, &width) in widths.iter().enumerate() {
        let mut store = SnapshotStore::new();
        store.set_current_epoch(1);
        let root_id = store
            .insert_root(build_envelope(width, 0, 0, 1))
            .expect("insert root");
        // Root insertion itself does zero eager FLNSNP01 encoding.
        assert_eq!(store.get(root_id).unwrap().cached_content_hash(), None);

        // 1. Untouched child (`SnapshotDelta::None`).
        let t0 = Instant::now();
        let untouched = store
            .fork_delta(root_id, SnapshotDelta::None)
            .expect("untouched fork");
        let untouched_us = t0.elapsed().as_micros();
        assert_eq!(untouched.work.payload_work_total(), 0, "width={width}");
        assert_eq!(untouched.work.encoded_bytes, 0, "width={width}");
        assert_eq!(untouched.work.hash_calls, 0, "width={width}");
        assert!(
            store
                .get(untouched.snapshot_id)
                .unwrap()
                .shares_payload_with(store.get(root_id).unwrap()),
            "untouched child must share payload Arc (width={width})"
        );
        assert_eq!(
            store
                .get(untouched.snapshot_id)
                .unwrap()
                .cached_content_hash(),
            None
        );

        // 2. Pure position-only increment (`SnapshotDelta::AdvanceJournal(1)`).
        let t1 = Instant::now();
        let pos_only = store
            .fork_delta(root_id, SnapshotDelta::AdvanceJournal(1))
            .expect("position-only fork");
        let pos_us = t1.elapsed().as_micros();
        assert_eq!(pos_only.work.payload_work_total(), 0, "width={width}");
        assert_eq!(pos_only.work.nodes_visited, 0, "width={width}");
        assert_eq!(pos_only.work.goals_copied, 0, "width={width}");
        assert_eq!(pos_only.work.hypotheses_copied, 0, "width={width}");
        assert_eq!(pos_only.work.mvars_copied, 0, "width={width}");
        assert_eq!(pos_only.work.nodes_allocated, 0, "width={width}");
        assert_eq!(pos_only.work.encoded_bytes, 0, "width={width}");
        assert_eq!(pos_only.work.hash_calls, 0, "width={width}");
        assert_eq!(pos_only.journal_position, 1);
        assert!(
            store
                .get(pos_only.snapshot_id)
                .unwrap()
                .shares_payload_with(store.get(root_id).unwrap()),
            "position-only child must share payload Arc (width={width})"
        );

        // 3. First-goal tag update (`SnapshotDelta::AdvanceJournalAndTagFirst`).
        let t2 = Instant::now();
        let tagged = store
            .fork_delta(
                root_id,
                SnapshotDelta::AdvanceJournalAndTagFirst {
                    delta: 1,
                    tag: Some("t0".to_owned()),
                },
            )
            .expect("first-goal tag fork");
        let tag_us = t2.elapsed().as_micros();
        assert_eq!(tagged.work.nodes_visited, 1, "width={width}");
        assert_eq!(tagged.work.nodes_allocated, 1, "width={width}");
        assert_eq!(tagged.work.goals_copied, 0, "width={width}");
        assert_eq!(tagged.work.hypotheses_copied, 0, "width={width}");
        assert_eq!(tagged.work.mvars_copied, 0, "width={width}");
        assert_eq!(tagged.work.compactions, 0, "width={width}");
        assert_eq!(tagged.work.encoded_bytes, 0, "width={width}");
        assert_eq!(tagged.work.hash_calls, 0, "width={width}");
        assert!(
            store
                .get(tagged.snapshot_id)
                .unwrap()
                .shares_goal_tree_with(store.get(root_id).unwrap()),
            "single-tag delta must share parent goal trie (width={width})"
        );
        assert_eq!(
            store
                .get(tagged.snapshot_id)
                .unwrap()
                .goal_hypotheses_ptr(0),
            store.get(root_id).unwrap().goal_hypotheses_ptr(0),
            "single-tag delta must share goal 0 hypotheses Arc"
        );
        // Parent remains alive and untagged; child has tag "t0".
        assert_eq!(
            store.get(root_id).unwrap().goal_view(0).unwrap().0.tag,
            None
        );
        assert_eq!(
            store
                .get(tagged.snapshot_id)
                .unwrap()
                .goal_view(0)
                .unwrap()
                .0
                .tag,
            Some("t0")
        );

        // 4. Separate explicit export: exact canonical FLNSNP01 bytes & expected length.
        let t3 = Instant::now();
        let pos_exported = store
            .export_snapshot(pos_only.snapshot_id, McpLimits::default())
            .expect("export pos_only");
        let export_us = t3.elapsed().as_micros();
        assert_eq!(
            pos_exported.bytes.len(),
            expected_encoded_lens[idx],
            "canonical FLNSNP01 byte length must stay exact at width={width}"
        );
        let root_hash = assert_export_matches_reference(&mut store, root_id, "root");
        let untouched_hash =
            assert_export_matches_reference(&mut store, untouched.snapshot_id, "untouched");
        let pos_hash =
            assert_export_matches_reference(&mut store, pos_only.snapshot_id, "pos_only");
        let tag_hash = assert_export_matches_reference(&mut store, tagged.snapshot_id, "tagged");
        // Every distinct handle has distinct FLNSNP01 snapshot_id/parent_id/content -> distinct hashes.
        let distinct: BTreeSet<[u8; 32]> = [root_hash, untouched_hash, pos_hash, tag_hash]
            .into_iter()
            .collect();
        assert_eq!(distinct.len(), 4, "width={width}");

        eprintln!(
            "LIVE_FORK_WIDTH_PROBE width={width} untouched_us={untouched_us} pos_us={pos_us} tag_us={tag_us} export_us={export_us} encoded_bytes={}",
            pos_exported.bytes.len()
        );
    }
}

/// Vary context size (hypotheses per goal), metavariable assignments, live branch
/// count (N), and history depth (D) independently, proving payload work stays
/// bounded and index work is tracked separately.
#[test]
fn independent_axes_context_size_assignments_branch_count_and_history_depth() {
    // Axis A: context size (hypotheses per goal = 0, 16, 256, 1024 on 64 goals).
    for hyps in [0usize, 16, 256, 1024] {
        let mut store = SnapshotStore::new();
        let root = store
            .insert_root(build_envelope(64, hyps, 0, 1))
            .expect("insert");
        let pos = store
            .fork_delta(root, SnapshotDelta::AdvanceJournal(1))
            .expect("pos");
        assert_eq!(pos.work.payload_work_total(), 0, "hyps={hyps}");
        let tagged = store
            .fork_delta(
                root,
                SnapshotDelta::SetGoalTag {
                    goal_index: 0,
                    tag: Some(format!("ctx-{hyps}")),
                },
            )
            .expect("tag");
        assert_eq!(tagged.work.hypotheses_copied, 0, "hyps={hyps}");
        assert_eq!(tagged.work.goals_copied, 0, "hyps={hyps}");
        assert_eq!(tagged.work.nodes_visited, 1, "hyps={hyps}");
        assert_eq!(tagged.work.encoded_bytes, 0, "hyps={hyps}");
        assert_eq!(
            store
                .get(tagged.snapshot_id)
                .unwrap()
                .goal_hypotheses_ptr(0),
            store.get(root).unwrap().goal_hypotheses_ptr(0),
            "hypotheses Arc must be shared across tag fork (hyps={hyps})"
        );
    }

    // Axis B: metavariable assignments (0, 64, 1024, 4096) + single-key edit O(log M).
    for mvars in [0usize, 64, 1024, 4096] {
        let mut store = SnapshotStore::new();
        let root = store
            .insert_root(build_envelope(16, 2, mvars, 1))
            .expect("insert");
        let pos = store
            .fork_delta(root, SnapshotDelta::AdvanceJournal(1))
            .expect("pos");
        assert_eq!(pos.work.payload_work_total(), 0, "mvars={mvars}");

        let edited = store
            .fork_measured(root, |ed| {
                ed.set_metavar(Name::from_components(["m_edit"]), Expr::sort(Level::zero()))
            })
            .expect("edit 1 metavar");
        assert_eq!(edited.work.encoded_bytes, 0, "mvars={mvars}");
        assert_eq!(edited.work.hash_calls, 0, "mvars={mvars}");
        assert_eq!(edited.work.goals_copied, 0, "mvars={mvars}");
        assert_eq!(edited.work.hypotheses_copied, 0, "mvars={mvars}");
        // Persistent AVL path copy touches O(log2 M) nodes (at 4096, height <= 14 -> <= 20 nodes).
        assert!(
            edited.work.nodes_visited <= 24 && edited.work.mvars_copied <= 24,
            "single metavar edit must stay O(log M) at mvars={mvars}: {:?}",
            edited.work
        );
        assert!(
            store
                .get(edited.snapshot_id)
                .unwrap()
                .shares_goal_tree_with(store.get(root).unwrap()),
            "metavar edit must share goal tree"
        );
        assert_export_matches_reference(&mut store, edited.snapshot_id, "mvar-edit");
    }

    // Axis C: live branch count N (1, 64, 512) at fixed proof size (256 goals).
    for branches in [1usize, 64, 512] {
        let mut store = SnapshotStore::new();
        let root = store
            .insert_root(build_envelope(256, 4, 32, 1))
            .expect("insert");
        for b in 0..branches {
            let r = store
                .fork_delta(root, SnapshotDelta::AdvanceJournal(b as u64 + 1))
                .expect("branch");
            assert_eq!(r.work.payload_work_total(), 0, "N={branches}");
            assert!(r.work.index_ops > 0, "index work tracked separately");
        }
        let stats = store.retention_stats();
        assert_eq!(stats.live_snapshots, branches + 1);
        assert_eq!(
            stats.unique_payloads, 1,
            "all {branches} position-only branches must share 1 payload"
        );
        assert_eq!(stats.live_children_edges, branches);
    }

    // Axis D: history depth D = 64 chained tag forks on 1024 goals (with 8 hypotheses each).
    // Verifies bounded delta depth, periodic compaction without cloning hypotheses or untouched
    // goals, bounded goal lookup cost, and exact FLNSNP01 export parity.
    let mut store = SnapshotStore::new();
    let root = store
        .insert_root(build_envelope(1024, 8, 16, 1))
        .expect("insert 1024 goals");
    let mut cur = root;
    let mut total_compactions = 0usize;
    for step in 1..=64usize {
        let target_goal = (step * 7) % 1024;
        let receipt = store
            .fork_delta(
                cur,
                SnapshotDelta::SetGoalTag {
                    goal_index: target_goal,
                    tag: Some(format!("depth-{step}")),
                },
            )
            .expect("chained tag fork");
        assert_eq!(receipt.work.hypotheses_copied, 0, "step={step}");
        assert_eq!(receipt.work.mvars_copied, 0, "step={step}");
        assert_eq!(receipt.work.encoded_bytes, 0, "step={step}");
        assert_eq!(receipt.work.hash_calls, 0, "step={step}");
        total_compactions += receipt.work.compactions;

        let handle = store.get(receipt.snapshot_id).unwrap();
        assert!(
            handle.tag_delta_depth() < MAX_TAG_DELTA_DEPTH,
            "delta depth must remain strictly bounded below {MAX_TAG_DELTA_DEPTH} at step={step}"
        );
        // Bounded lookup at depth 64: at most (MAX_TAG_DELTA_DEPTH - 1) delta checks + 3 trie hops.
        let (view, lookup_work) = handle.goal_view(target_goal).expect("goal view");
        assert_eq!(view.tag, Some(format!("depth-{step}").as_str()));
        assert!(
            lookup_work.nodes_visited <= usize::from(MAX_TAG_DELTA_DEPTH) + 4,
            "bounded lookup violated at step={step}: {lookup_work:?}"
        );
        cur = receipt.snapshot_id;
    }
    assert_eq!(
        total_compactions,
        64 / usize::from(MAX_TAG_DELTA_DEPTH),
        "expected exactly one bounded compaction every {MAX_TAG_DELTA_DEPTH} tag steps"
    );
    assert_export_matches_reference(&mut store, cur, "depth-64-leaf");
    assert_export_matches_reference(&mut store, root, "depth-64-root-still-intact");
}

/// Arbitrary legal mutations (tags, replace, push, pop, metavar insert/remove,
/// options, journal, env_root, epoch, plus tag->pop->push and tag->replace
/// shadow-hazard regressions) must match an independent `SnapshotEnvelope` mirror
/// bit-for-bit on every live branch.
#[test]
fn arbitrary_legal_mutations_match_reference_flnsnp01_on_every_branch() {
    let mut store = SnapshotStore::new();
    let root_env = build_envelope(40, 2, 12, 1);
    let root_id = store.insert_root(root_env.clone()).expect("root");
    let mut mirror_root = root_env;
    mirror_root.snapshot.snapshot_id = root_id;
    let mut mirrors: BTreeMap<u64, SnapshotEnvelope> = BTreeMap::from([(root_id, mirror_root)]);

    // Explicit regression 1: tag(last) -> pop -> push(untagged) must NOT inherit stale tag!
    let t1 = store
        .fork_delta(
            root_id,
            SnapshotDelta::SetGoalTag {
                goal_index: 39,
                tag: Some("stale-shadow".to_owned()),
            },
        )
        .expect("tag last")
        .snapshot_id;
    let mut m_t1 = mirrors[&root_id].clone();
    m_t1.parent_snapshot_id = Some(root_id);
    m_t1.snapshot.snapshot_id = t1;
    m_t1.snapshot.goals[39].tag = Some("stale-shadow".to_owned());
    mirrors.insert(t1, m_t1);

    let fresh_goal = Goal {
        index: 39,
        target: nat_expr(),
        hypotheses: Vec::new(),
        tag: None,
    };
    let t2 = store
        .fork_measured(t1, |ed| {
            let popped = ed.pop_goal().expect("pop 39");
            assert_eq!(popped.index, 39);
            ed.push_goal(fresh_goal.clone())
        })
        .expect("pop+push")
        .snapshot_id;
    let mut m_t2 = mirrors[&t1].clone();
    m_t2.parent_snapshot_id = Some(t1);
    m_t2.snapshot.snapshot_id = t2;
    m_t2.snapshot.goals.pop();
    m_t2.snapshot.goals.push(fresh_goal);
    mirrors.insert(t2, m_t2);
    assert_eq!(store.get(t2).unwrap().goal_view(39).unwrap().0.tag, None);

    // Explicit regression 2: tag(0, "old") -> replace_goal(0, tag="new") must show "new".
    let r1 = store
        .fork_delta(
            root_id,
            SnapshotDelta::SetGoalTag {
                goal_index: 0,
                tag: Some("old".to_owned()),
            },
        )
        .expect("tag 0")
        .snapshot_id;
    let mut m_r1 = mirrors[&root_id].clone();
    m_r1.parent_snapshot_id = Some(root_id);
    m_r1.snapshot.snapshot_id = r1;
    m_r1.snapshot.goals[0].tag = Some("old".to_owned());
    mirrors.insert(r1, m_r1);

    let repl_goal = Goal {
        index: 0,
        target: Expr::sort(Level::zero()),
        hypotheses: vec![Hypothesis {
            name: Name::from_components(["x"]),
            ty: nat_expr(),
            value: Some(true_expr()),
        }],
        tag: Some("new".to_owned()),
    };
    let r2 = store
        .fork_measured(r1, |ed| ed.replace_goal(0, repl_goal.clone()))
        .expect("replace 0")
        .snapshot_id;
    let mut m_r2 = mirrors[&r1].clone();
    m_r2.parent_snapshot_id = Some(r1);
    m_r2.snapshot.snapshot_id = r2;
    m_r2.snapshot.goals[0] = repl_goal;
    mirrors.insert(r2, m_r2);

    // Deterministic 50-step branching mutation fuzz against independent mirror.
    let mut rng = 0x5EED_CAFE_1234_5678u64;
    let mut next_u64 = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    let mut ids = vec![root_id, t1, t2, r1, r2];
    for step in 0..50usize {
        let parent_id = ids[(next_u64() as usize) % ids.len()];
        let op = next_u64() % 8;
        let mut expected = mirrors[&parent_id].clone();
        expected.parent_snapshot_id = Some(parent_id);

        let child_id = match op {
            0 => {
                let d = (next_u64() % 5) + 1;
                expected.snapshot.journal_position =
                    expected.snapshot.journal_position.saturating_add(d);
                store
                    .fork_delta(parent_id, SnapshotDelta::AdvanceJournal(d))
                    .expect("advance")
                    .snapshot_id
            }
            1 if !expected.snapshot.goals.is_empty() => {
                let gi = (next_u64() as usize) % expected.snapshot.goals.len();
                let new_tag = if step % 3 == 0 {
                    None
                } else {
                    Some(format!("tag-{step}"))
                };
                expected.snapshot.goals[gi].tag = new_tag.clone();
                store
                    .fork_delta(
                        parent_id,
                        SnapshotDelta::SetGoalTag {
                            goal_index: gi,
                            tag: new_tag,
                        },
                    )
                    .expect("set tag")
                    .snapshot_id
            }
            2 => {
                let g = Goal {
                    index: expected.snapshot.goals.len() as u32,
                    target: true_expr(),
                    hypotheses: Vec::new(),
                    tag: Some(format!("pushed-{step}")),
                };
                expected.snapshot.goals.push(g.clone());
                store
                    .fork_measured(parent_id, |ed| ed.push_goal(g))
                    .expect("push")
                    .snapshot_id
            }
            3 if !expected.snapshot.goals.is_empty() => {
                expected.snapshot.goals.pop();
                store
                    .fork(parent_id, |ed| {
                        let _ = ed.pop_goal();
                    })
                    .expect("pop")
            }
            4 => {
                let key = Name::from_components([format!("m_{:05}", next_u64() % 20).as_str()]);
                let val = if step % 2 == 0 {
                    true_expr()
                } else {
                    nat_expr()
                };
                expected
                    .metavar_assignments
                    .insert(key.clone(), val.clone());
                store
                    .fork_measured(parent_id, |ed| ed.set_metavar(key, val))
                    .expect("set metavar")
                    .snapshot_id
            }
            5 => {
                let key = Name::from_components([format!("m_{:05}", next_u64() % 20).as_str()]);
                expected.metavar_assignments.remove(&key);
                store
                    .fork(parent_id, |ed| {
                        let _ = ed.remove_metavar(&key);
                    })
                    .expect("remove metavar")
            }
            6 => {
                let mut kv = expected.options.clone();
                kv.insert(
                    Name::from_components(["opt", &format!("k{step}")]),
                    DataValue::OfNat(step as u64),
                );
                expected.options = kv.clone();
                store
                    .fork(parent_id, |ed| ed.set_options(kv))
                    .expect("set options")
            }
            _ => {
                let mut new_root = [0u8; 32];
                new_root[0] = step as u8;
                let new_pos = expected.snapshot.journal_position.saturating_add(3);
                expected.snapshot.env_root = new_root;
                expected.snapshot.journal_position = new_pos;
                store
                    .fork_delta(
                        parent_id,
                        SnapshotDelta::SetEnvRootAndJournal {
                            env_root: new_root,
                            journal_position: new_pos,
                        },
                    )
                    .expect("header delta")
                    .snapshot_id
            }
        };
        expected.snapshot.snapshot_id = child_id;
        mirrors.insert(child_id, expected);
        ids.push(child_id);
    }

    for (&id, expected) in &mirrors {
        let exported = store
            .export_snapshot(id, McpLimits::default())
            .expect("export");
        let expected_bytes = encode_snapshot_envelope(expected);
        assert_eq!(exported.bytes, expected_bytes, "mismatch on snapshot {id}");
        assert_eq!(
            exported.content_hash,
            expected.content_hash(),
            "hash mismatch on snapshot {id}"
        );
    }
}

/// Rollback, post-pruning retention, epoch expiry, capability denial (creating
/// no retrievable child), idempotency replay, resource ceilings, and ID exhaustion.
#[test]
fn rollback_expiry_capability_idempotency_ceilings_id_exhaustion_and_retention() {
    // 1. Export parent & surviving sibling BEFORE and AFTER rollback + retention stats.
    let mut store = SnapshotStore::new();
    store.set_current_epoch(1);
    let root = store
        .insert_root(build_envelope(128, 4, 16, 1))
        .expect("root");
    let keep_sib = store
        .fork_delta(
            root,
            SnapshotDelta::AdvanceJournalAndTagFirst {
                delta: 1,
                tag: Some("keep".to_owned()),
            },
        )
        .expect("keep")
        .snapshot_id;
    let drop_sib = store
        .fork_delta(
            root,
            SnapshotDelta::AdvanceJournalAndTagFirst {
                delta: 2,
                tag: Some("drop".to_owned()),
            },
        )
        .expect("drop")
        .snapshot_id;
    let drop_child = store
        .fork_delta(
            drop_sib,
            SnapshotDelta::SetGoalTag {
                goal_index: 5,
                tag: Some("drop-child".to_owned()),
            },
        )
        .expect("drop_child")
        .snapshot_id;

    let root_before = store.export_snapshot(root, McpLimits::default()).unwrap();
    let keep_before = store
        .export_snapshot(keep_sib, McpLimits::default())
        .unwrap();
    let stats_before = store.retention_stats();
    assert_eq!(stats_before.live_snapshots, 4);
    assert_eq!(stats_before.live_children_edges, 3);
    assert_eq!(stats_before.active_tag_delta_nodes, 3);

    assert_eq!(store.prune_subtree(drop_sib).unwrap(), 2);
    assert!(store.get(drop_sib).is_none());
    assert!(store.get(drop_child).is_none());
    let stats_after = store.retention_stats();
    assert_eq!(stats_after.live_snapshots, 2);
    assert_eq!(stats_after.live_children_edges, 1);
    assert_eq!(stats_after.active_tag_delta_nodes, 1);

    let root_after = store.export_snapshot(root, McpLimits::default()).unwrap();
    let keep_after = store
        .export_snapshot(keep_sib, McpLimits::default())
        .unwrap();
    assert_eq!(root_after.bytes, root_before.bytes);
    assert_eq!(root_after.content_hash, root_before.content_hash);
    assert_eq!(keep_after.bytes, keep_before.bytes);
    assert_eq!(keep_after.content_hash, keep_before.content_hash);

    // 2. Epoch expiry refuses fork/export and prunes cleanly.
    let mut exp_store = SnapshotStore::new();
    exp_store.set_current_epoch(5);
    let (exp_root, _) = exp_store
        .insert_root_with_expiry(build_envelope(8, 1, 2, 5), Some(5))
        .expect("exp root");
    let exp_child = exp_store
        .fork_delta(exp_root, SnapshotDelta::AdvanceJournal(1))
        .expect("alive at epoch 5")
        .snapshot_id;
    exp_store.set_current_epoch(6);
    assert!(matches!(
        exp_store.fork_delta(exp_root, SnapshotDelta::AdvanceJournal(1)),
        Err(McpError::PreconditionFailed(msg)) if msg.contains("expired")
    ));
    assert!(matches!(
        exp_store.export_snapshot(exp_child, McpLimits::default()),
        Err(McpError::PreconditionFailed(msg)) if msg.contains("expired")
    ));
    assert_eq!(exp_store.len(), 2, "expired fork created no child");
    assert_eq!(exp_store.prune_expired(6), 2);
    assert_eq!(exp_store.retention_stats().live_snapshots, 0);
    assert_eq!(exp_store.retention_stats().live_children_edges, 0);

    // 3. Capability denial creates NO retrievable child; idempotent retry replays without
    //    re-executing the fork handler or spending a new snapshot ID.
    let secret = MacaroonSecret::from_bytes([0x5A; 32]);
    let mut disp = EnvoyDispatcher::new(secret.clone(), 1, "test");
    let full_tok = CapabilityToken::mint(&secret, "tok-full", CapabilityScope::default());
    let denied_tok = full_tok.attenuate(Caveat::RestrictTools(BTreeSet::from([
        McpTool::SearchLemmas,
    ])));
    let req = ToolRequest {
        tool: McpTool::ApplyTactic,
        idempotency_key: Some("idem-fork-1".to_owned()),
        budget: ToolBudget::default(),
        snapshot_id: Some(root),
    };
    let len_before = store.len();
    assert!(matches!(
        disp.dispatch_tool_idempotent(
            &denied_tok,
            &req,
            [0x24; 32],
            [0x11; 32],
            ConsensusPolicy::Standard,
            |_| unreachable!("denied capability must never execute fork handler"),
        ),
        Err(McpError::Unauthorized(_))
    ));
    assert_eq!(
        store.len(),
        len_before,
        "denied fork must create no retrievable child"
    );

    let mut runs = 0usize;
    let first = disp
        .dispatch_tool_idempotent(
            &full_tok,
            &req,
            [0x24; 32],
            [0x11; 32],
            ConsensusPolicy::Standard,
            |_| {
                runs += 1;
                let r = store.fork_delta(root, SnapshotDelta::AdvanceJournal(1))?;
                Ok(HandlerOutput {
                    payload: format!("{{\"snapshotId\":{}}}", r.snapshot_id),
                    resources: ResourceFacts {
                        wall_ms: 0,
                        memory_bytes: 0,
                        heartbeats: 1,
                    },
                    receipt_digest: None,
                    resulting_snapshot_id: Some(r.snapshot_id),
                    resulting_env_root: None,
                })
            },
        )
        .expect("first idempotent fork");
    assert_eq!(runs, 1);
    assert!(!first.provenance.replayed_from_idempotency);
    let created_id = first.response.snapshot_id.expect("created id");
    let len_after_first = store.len();

    let replay = disp
        .dispatch_tool_idempotent(
            &full_tok,
            &req,
            [0x24; 32],
            [0x11; 32],
            ConsensusPolicy::Standard,
            |_| unreachable!("exact idempotent retry must not re-run fork handler"),
        )
        .expect("replay idempotent fork");
    assert_eq!(runs, 1);
    assert!(replay.provenance.replayed_from_idempotency);
    assert_eq!(replay.payload, first.payload);
    assert_eq!(replay.response.snapshot_id, Some(created_id));
    assert_eq!(store.len(), len_after_first);

    // Same idempotency_key with different args_digest fails closed and allocates no child.
    assert!(matches!(
        disp.dispatch_tool_idempotent(
            &full_tok,
            &req,
            [0x24; 32],
            [0x22; 32],
            ConsensusPolicy::Standard,
            |_| unreachable!(),
        ),
        Err(McpError::PreconditionFailed(_))
    ));
    assert_eq!(store.len(), len_after_first);

    // 4. Resource ceilings (max_snapshots, max_lineage_depth, max_bytes on export).
    let mut tight = SnapshotStore::with_limits(SnapshotStoreLimits {
        max_snapshots: 2,
        max_lineage_depth: 2,
        max_tag_delta_depth: 4,
        max_goals: 4,
        max_mvar_assignments: 2,
    });
    let r = tight
        .insert_root(build_envelope(2, 0, 1, 1))
        .expect("root fits");
    let c = tight
        .fork_delta(r, SnapshotDelta::AdvanceJournal(1))
        .expect("child fits")
        .snapshot_id;
    assert_eq!(
        tight
            .fork_delta(r, SnapshotDelta::AdvanceJournal(2))
            .unwrap_err(),
        McpError::Inconclusive(McpInconclusive::BudgetExceeded)
    );
    assert_eq!(tight.len(), 2);
    // Lineage depth ceiling (2 -> cannot fork child at depth 3).
    let mut deep_tight = SnapshotStore::with_limits(SnapshotStoreLimits {
        max_snapshots: 16,
        max_lineage_depth: 2,
        ..SnapshotStoreLimits::default()
    });
    let dr = deep_tight.insert_root(build_envelope(1, 0, 0, 1)).unwrap();
    let dc = deep_tight
        .fork_delta(dr, SnapshotDelta::AdvanceJournal(1))
        .unwrap()
        .snapshot_id;
    assert_eq!(
        deep_tight
            .fork_delta(dc, SnapshotDelta::AdvanceJournal(1))
            .unwrap_err(),
        McpError::Inconclusive(McpInconclusive::StepLimit)
    );
    // Export byte limit ceiling -> typed ByteLimit inconclusive.
    assert_eq!(
        tight
            .export_snapshot(
                c,
                McpLimits {
                    max_bytes: 32,
                    ..McpLimits::default()
                }
            )
            .unwrap_err(),
        McpError::Inconclusive(McpInconclusive::ByteLimit)
    );

    // 5. ID exhaustion at u64::MAX leaves store intact.
    let mut exhausted = SnapshotStore::new();
    let mut max_env = build_envelope(1, 0, 0, 1);
    max_env.snapshot.snapshot_id = u64::MAX;
    assert_eq!(exhausted.insert_root(max_env).unwrap(), u64::MAX);
    assert!(matches!(
        exhausted.fork_delta(u64::MAX, SnapshotDelta::AdvanceJournal(1)),
        Err(McpError::PreconditionFailed(msg)) if msg.contains("exhausted")
    ));
    assert_eq!(exhausted.len(), 1);
}

/// Independent mutant controls: a planted eager-clone/eager-encode fork AND a
/// planted stale-child-digest cache MUST fail their respective invariants while
/// the real `SnapshotStore` passes both.
#[test]
fn planted_eager_clone_and_stale_child_digest_mutants_fail_independently() {
    fn check_live_fork_work_invariant(work: SnapshotWork) -> Result<(), &'static str> {
        if work.encoded_bytes != 0 {
            return Err("eager FLNSNP01 encoding detected on live fork path");
        }
        if work.hash_calls != 0 {
            return Err("eager SHA-256 hashing detected on live fork path");
        }
        if work.goals_copied != 0 || work.hypotheses_copied != 0 {
            return Err("eager goal/hypothesis cloning detected on live fork path");
        }
        Ok(())
    }

    fn check_child_digest_invariant(
        parent_digest: [u8; 32],
        reported_child_digest: [u8; 32],
        reference_child_digest: [u8; 32],
    ) -> Result<(), &'static str> {
        if reported_child_digest == parent_digest {
            return Err("stale parent digest cached on changed child");
        }
        if reported_child_digest != reference_child_digest {
            return Err("child digest does not match canonical FLNSNP01 SHA-256");
        }
        Ok(())
    }

    // Real implementation passes BOTH invariants.
    let mut store = SnapshotStore::new();
    let root_env = build_envelope(64, 4, 8, 1);
    let root_id = store.insert_root(root_env).expect("root");
    let parent_digest = store
        .export_snapshot(root_id, McpLimits::default())
        .unwrap()
        .content_hash;

    let live_fork = store
        .fork_delta(
            root_id,
            SnapshotDelta::AdvanceJournalAndTagFirst {
                delta: 1,
                tag: Some("child-tag".to_owned()),
            },
        )
        .expect("live fork");
    assert_eq!(check_live_fork_work_invariant(live_fork.work), Ok(()));
    assert_eq!(
        store
            .get(live_fork.snapshot_id)
            .unwrap()
            .cached_content_hash(),
        None,
        "fresh child must not inherit parent's cached digest"
    );

    let (mat_child, _) = store
        .materialize_envelope(live_fork.snapshot_id, McpLimits::default())
        .unwrap();
    let ref_child_digest = mat_child.content_hash();
    let exported_child = store
        .export_snapshot(live_fork.snapshot_id, McpLimits::default())
        .unwrap();
    assert_eq!(
        check_child_digest_invariant(parent_digest, exported_child.content_hash, ref_child_digest),
        Ok(())
    );

    // Planted mutant 1: eager clone + eager FLNSNP01 serialize on fork (the old SnapshotStore bug).
    let (parent_env, _) = store
        .materialize_envelope(root_id, McpLimits::default())
        .unwrap();
    let mut eager_child = parent_env.clone();
    eager_child.parent_snapshot_id = Some(root_id);
    eager_child.snapshot.snapshot_id = 999;
    eager_child.snapshot.journal_position += 1;
    eager_child.snapshot.goals[0].tag = Some("child-tag".to_owned());
    let eager_bytes = encode_snapshot_envelope(&eager_child);
    let _eager_hash = eager_child.content_hash();
    let planted_eager_work = SnapshotWork {
        nodes_visited: eager_child.snapshot.goals.len(),
        goals_copied: eager_child.snapshot.goals.len(),
        hypotheses_copied: eager_child
            .snapshot
            .goals
            .iter()
            .map(|g| g.hypotheses.len())
            .sum(),
        mvars_copied: eager_child.metavar_assignments.len(),
        nodes_allocated: eager_child.snapshot.goals.len(),
        compactions: 0,
        encoded_bytes: eager_bytes.len(),
        hash_calls: 2,
        index_ops: 2,
    };
    assert!(
        check_live_fork_work_invariant(planted_eager_work).is_err(),
        "planted eager-clone/eager-encode mutant must be killed by work invariant"
    );

    // Planted mutant 2: stale parent digest reused on changed child.
    let planted_stale_digest = parent_digest;
    assert!(
        check_child_digest_invariant(parent_digest, planted_stale_digest, ref_child_digest)
            .is_err(),
        "planted stale-child-digest mutant must be killed independently"
    );
}
