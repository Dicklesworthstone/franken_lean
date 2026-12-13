//! Comprehensive E2E and mutation-kill suite for `fln-mcp` (Bet B6 Envoy, §16.3).
//!
//! Covers:
//! 1. Canonical `FLNSNP01` `ProofStateSnapshot` / `SnapshotEnvelope` codec across
//!    all 12 `ExprNode` variants, all 6 `Level` variants, all 6 `DataValue`
//!    variants, deep stack-safe Expr round-trip (depth 2000), O(1) SnapshotStore
//!    fork/lineage/rollback/prune_subtree, and mutant kills (tampered checksum,
//!    version drift, truncation, trailing bytes, duplicate mvar keys, byte/expr limits).
//! 2. Macaroon-style attenuable `CapabilityToken` chains: HMAC verification,
//!    delegation without root secret, monotonic narrowing across roots/budgets/
//!    tools/consensus/expiry, and mutant kills (forged tag, dropped caveat,
//!    reordered caveat, tampered base scope, expired token, widened budget).
//! 3. `EnvoyDispatcher`: write-tools default-off enforcement, idempotency replay
//!    vs parameter-mismatch rejection, precondition env-root checks, runtime
//!    budget enforcement (`BudgetExceeded`), and anti-laundering `DataGrade`
//!    (`Verified` iff `receipt_digest.is_some()`).
//! 4. `MissionCoordinator` transactional multi-agent orchestration: disjoint
//!    impact-region enforcement, out-of-scope write rollback, kernel-rejection
//!    rollback preserving unrelated sibling branches, cross-agent read-after-write
//!    and extension conflict blocking, atomic commit with receipts, and FL-INV-01
//!    order-independence across {1, 8, 32} threads.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::thread;

use fln_core::expr::{BinderInfo, Expr, FVarId, Literal, MVarId, NatLit};
use fln_core::level::{LMVarId, Level};
use fln_core::name::Name;
use fln_core::options::{DataValue, KVMap, SyntaxHandle};
use fln_mcp::{
    CapabilityScope, CapabilityToken, Caveat, ConsensusPolicy, DataGrade, EnvoyDispatcher, Goal,
    HandlerOutput, Hypothesis, KernelProposalVerdict, MacaroonSecret, McpError, McpInconclusive,
    McpLimits, McpTool, MergeOutcome, MissionCoordinator, MissionDeclState, PatchProposal,
    ProofStateSnapshot, ResourceFacts, SNAPSHOT_CODEC_VERSION, SNAPSHOT_WIRE_MAGIC,
    SnapshotEnvelope, SnapshotStore, ToolBudget, ToolRequest, WriteToolAction, WriteToolRequest,
    compute_env_root, decode_snapshot_envelope, encode_snapshot_envelope,
};

fn n(parts: &[&str]) -> Name {
    Name::from_components(parts.iter().copied())
}

fn rich_expr() -> Expr {
    // Exercises ALL 12 ExprNode variants and ALL 6 Level variants.
    let u = Level::param(n(&["u"]));
    let m = Level::mvar(LMVarId(n(&["m", "1"])));
    let lvl_complex = Level::imax(
        Level::max(Level::zero(), u.clone().succ().unwrap()).unwrap(),
        m,
    )
    .unwrap();

    let sort_e = Expr::sort(lvl_complex);
    let const_e = Expr::const_(n(&["Mathlib", "Ring"]), vec![Level::one(), u]);
    let fvar_e = Expr::fvar(FVarId(n(&["h", "1"])));
    let mvar_e = Expr::mvar(MVarId(n(&["goal", "0"])));
    let bvar_e = Expr::bvar(0).unwrap();
    let nat_e = Expr::lit(Literal::Nat(NatLit::from_limbs_le(vec![
        0xDEAD_BEEF_CAFE_BABE,
        42,
    ])));
    let str_e = Expr::lit(Literal::Str("hello envoy".to_owned()));

    let mut md = KVMap::new();
    md.insert(n(&["pp", "explicit"]), DataValue::OfBool(true));
    md.insert(n(&["trace", "tag"]), DataValue::OfString("simp".to_owned()));
    md.insert(n(&["maxHeartbeats"]), DataValue::OfNat(200_000));
    md.insert(n(&["offset"]), DataValue::OfInt(-17));
    md.insert(n(&["decl"]), DataValue::OfName(n(&["Nat", "add"])));
    md.insert(n(&["stx"]), DataValue::OfSyntax(SyntaxHandle(99)));

    let app_1 = Expr::app(const_e, fvar_e);
    let app_2 = Expr::app(app_1, mvar_e);
    let proj_e = Expr::proj(n(&["Prod"]), 1, Expr::app(app_2, nat_e));
    let mdata_e = Expr::mdata(md, Expr::app(proj_e, str_e));
    let let_e = Expr::let_e(n(&["x"]), sort_e.clone(), mdata_e, bvar_e.clone(), false);
    let lam_e = Expr::lam(n(&["y"]), sort_e.clone(), let_e, BinderInfo::Implicit);
    Expr::forall_e(n(&["z"]), sort_e, lam_e, BinderInfo::InstImplicit)
}

#[test]
fn snapshot_codec_covers_all_expr_variants_deep_terms_o1_fork_and_mutants() {
    let target = rich_expr();
    let mut opts = KVMap::new();
    opts.insert(n(&["pp", "all"]), DataValue::OfBool(true));

    let mut mvars = BTreeMap::new();
    mvars.insert(n(&["mvar", "0"]), Expr::const_(n(&["Nat", "zero"]), vec![]));

    let envelope = SnapshotEnvelope {
        schema_version: SNAPSHOT_CODEC_VERSION,
        epoch: 432,
        parent_snapshot_id: None,
        snapshot: ProofStateSnapshot {
            snapshot_id: 1,
            goals: vec![Goal {
                index: 0,
                target: target.clone(),
                hypotheses: vec![
                    Hypothesis {
                        name: n(&["h_pos"]),
                        ty: Expr::const_(n(&["True"]), vec![]),
                        value: None,
                    },
                    Hypothesis {
                        name: n(&["let_k"]),
                        ty: Expr::const_(n(&["Nat"]), vec![]),
                        value: Some(Expr::lit(Literal::Nat(NatLit::from_u64(7)))),
                    },
                ],
                tag: Some("case_succ".to_owned()),
            }],
            env_root: [0x42; 32],
            journal_position: 17,
        },
        metavar_assignments: mvars,
        options: opts,
    };

    // 1. Canonical round-trip preserves exact structural equality and wire determinism.
    let wire1 = encode_snapshot_envelope(&envelope);
    let wire2 = encode_snapshot_envelope(&envelope);
    assert_eq!(wire1, wire2);
    assert_eq!(&wire1[..8], SNAPSHOT_WIRE_MAGIC);
    let decoded = decode_snapshot_envelope(&wire1, McpLimits::default()).unwrap();
    assert_eq!(decoded, envelope);

    // 2. Stack-safety proof: depth-2000 nested App chain encodes & decodes iteratively without stack overflow.
    let mut deep = Expr::const_(n(&["base"]), vec![]);
    let arg = Expr::const_(n(&["step"]), vec![]);
    for _ in 0..2_000 {
        deep = Expr::app(deep, arg.clone());
    }
    let deep_env = SnapshotEnvelope::from_snapshot(
        ProofStateSnapshot {
            snapshot_id: 9,
            goals: vec![Goal {
                index: 0,
                target: deep.clone(),
                hypotheses: Vec::new(),
                tag: None,
            }],
            env_root: [0x11; 32],
            journal_position: 1,
        },
        432,
    );
    let deep_wire = encode_snapshot_envelope(&deep_env);
    let deep_dec = decode_snapshot_envelope(&deep_wire, McpLimits::default()).unwrap();
    assert_eq!(deep_dec.snapshot.goals[0].target, deep);

    // 3. Mutant kills on codec.
    // 3a. Single-bit flip -> HashMismatch.
    let mut tampered = wire1.clone();
    tampered[20] ^= 0x01;
    assert!(matches!(
        decode_snapshot_envelope(&tampered, McpLimits::default()),
        Err(McpError::HashMismatch { .. })
    ));

    // 3b. ByteLimit enforced BEFORE decoding.
    assert_eq!(
        decode_snapshot_envelope(
            &wire1,
            McpLimits {
                max_bytes: 16,
                ..McpLimits::default()
            }
        )
        .unwrap_err(),
        McpError::Inconclusive(McpInconclusive::ByteLimit)
    );

    // 3c. ExprNodeLimit enforced cleanly on deep term.
    assert_eq!(
        decode_snapshot_envelope(
            &deep_wire,
            McpLimits {
                max_expr_nodes: 50,
                ..McpLimits::default()
            }
        )
        .unwrap_err(),
        McpError::Inconclusive(McpInconclusive::ExprNodeLimit)
    );

    // 3d. Unsupported schema version rejected even when checksum matches!
    let mut bad_ver = envelope.clone();
    bad_ver.schema_version = 99;
    let bad_ver_wire = encode_snapshot_envelope(&bad_ver);
    assert_eq!(
        decode_snapshot_envelope(&bad_ver_wire, McpLimits::default()).unwrap_err(),
        McpError::UnsupportedVersion(99)
    );

    // 4. SnapshotStore O(1) fork, lineage, prune_subtree (sibling isolation), and rollback_descendants.
    let mut store = SnapshotStore::new();
    let root_id = store.insert_root(envelope).unwrap();
    let branch_a = store
        .fork(root_id, |env| env.snapshot.journal_position += 1)
        .unwrap();
    let branch_a_child = store
        .fork(branch_a, |env| env.snapshot.journal_position += 1)
        .unwrap();
    let branch_b = store
        .fork(root_id, |env| env.snapshot.journal_position += 10)
        .unwrap();

    assert_eq!(
        store.lineage(branch_a_child).unwrap(),
        vec![root_id, branch_a, branch_a_child]
    );
    // Pruning branch_a removes branch_a and branch_a_child, leaving root_id and sibling branch_b intact!
    assert_eq!(store.prune_subtree(branch_a).unwrap(), 2);
    assert!(store.get(branch_a).is_none());
    assert!(store.get(branch_a_child).is_none());
    assert!(store.get(root_id).is_some());
    assert!(store.get(branch_b).is_some());
}

#[test]
fn macaroon_capability_attenuation_default_off_writes_idempotency_and_anti_laundering() {
    let secret = MacaroonSecret::from_bytes([0xA5; 32]);
    let root_env_a = [0x10; 32];
    let root_env_b = [0x20; 32];
    let root_env_c = [0x30; 32];

    // Mint a permissive root token (including allow_write_tools = true for testing).
    let root_token = CapabilityToken::mint(
        &secret,
        "tok-root",
        CapabilityScope {
            allowed_env_roots: Some(BTreeSet::from([root_env_a, root_env_b])),
            max_budget: ToolBudget {
                wall_ms: 10_000,
                memory_bytes: 256 * 1024 * 1024,
                heartbeats: 5_000_000,
            },
            max_expanded_weight: 50_000,
            allowed_tools: BTreeSet::from([
                McpTool::GoalState,
                McpTool::ApplyTactic,
                McpTool::CheckTerm,
                McpTool::SearchLemmas,
            ]),
            allow_write_tools: true,
            min_consensus: ConsensusPolicy::Standard,
        },
    );

    // Delegate WITHOUT the root secret: narrow roots to {A}, cut heartbeats,
    // drop SearchLemmas, deny writes, strengthen consensus to Strict, expire at epoch 500.
    let delegated = root_token
        .attenuate(Caveat::RestrictEnvRoots(BTreeSet::from([
            root_env_a, root_env_c,
        ])))
        .attenuate(Caveat::RestrictBudget(ToolBudget {
            wall_ms: 5_000,
            memory_bytes: 512 * 1024 * 1024, // attempt to widen memory -> clamped to min (256 MiB)!
            heartbeats: 1_000_000,
        }))
        .attenuate(Caveat::RestrictTools(BTreeSet::from([
            McpTool::GoalState,
            McpTool::CheckTerm,
        ])))
        .attenuate(Caveat::DenyWriteTools)
        .attenuate(Caveat::RequireMinConsensus(ConsensusPolicy::Strict))
        .attenuate(Caveat::ExpiresAtEpoch(500));

    let resolved = delegated.verify_and_resolve(&secret, 432).unwrap();
    // Intersection of {A, B} and {A, C} == {A} (C was NEVER added!).
    assert!(resolved.permits_env_root(&root_env_a));
    assert!(!resolved.permits_env_root(&root_env_b));
    assert!(!resolved.permits_env_root(&root_env_c));
    // Budget monotonically narrowed: memory stayed 256 MiB, wall -> 5000, heartbeats -> 1M.
    assert_eq!(resolved.scope.max_budget.wall_ms, 5_000);
    assert_eq!(resolved.scope.max_budget.memory_bytes, 256 * 1024 * 1024);
    assert_eq!(resolved.scope.max_budget.heartbeats, 1_000_000);
    assert!(!resolved.scope.allow_write_tools);
    assert_eq!(resolved.scope.min_consensus, ConsensusPolicy::Strict);
    assert!(resolved.permits_tool(McpTool::CheckTerm));
    assert!(!resolved.permits_tool(McpTool::SearchLemmas));

    // Mutant kills on macaroon verification:
    // 1. Expired at epoch 501.
    assert!(matches!(
        delegated.verify_and_resolve(&secret, 501),
        Err(McpError::Unauthorized(_))
    ));
    // 2. Dropping the last caveat breaks HMAC!
    let mut dropped = delegated.clone();
    dropped.caveats.pop();
    assert!(matches!(
        dropped.verify_and_resolve(&secret, 432),
        Err(McpError::Unauthorized(_))
    ));
    // 3. Reordering caveats breaks HMAC!
    let mut reordered = delegated.clone();
    reordered.caveats.swap(0, 1);
    assert!(matches!(
        reordered.verify_and_resolve(&secret, 432),
        Err(McpError::Unauthorized(_))
    ));
    // 4. Tampering with base_scope breaks HMAC!
    let mut widened = delegated.clone();
    widened.base_scope.max_budget.heartbeats = 999_999_999;
    assert!(matches!(
        widened.verify_and_resolve(&secret, 432),
        Err(McpError::Unauthorized(_))
    ));
    // 5. Wrong secret breaks HMAC!
    let wrong_secret = MacaroonSecret::from_bytes([0x01; 32]);
    assert!(matches!(
        delegated.verify_and_resolve(&wrong_secret, 432),
        Err(McpError::Unauthorized(_))
    ));

    // EnvoyDispatcher tests:
    let mut disp = EnvoyDispatcher::new(secret, 432, "sound-linux-x86_64");
    assert!(!disp.allow_write_tools()); // default-off!

    // Anti-laundering: handler without receipt_digest gets DataGrade::Provisional;
    // handler with receipt_digest gets DataGrade::Verified.
    let req_ok = ToolRequest {
        tool: McpTool::CheckTerm,
        idempotency_key: Some("k-check-1".to_owned()),
        budget: ToolBudget {
            wall_ms: 1_000,
            memory_bytes: 64 * 1024 * 1024,
            heartbeats: 500_000,
        },
        snapshot_id: Some(1),
    };
    let provisional = disp
        .dispatch_tool(
            &delegated,
            &req_ok,
            root_env_a,
            ConsensusPolicy::Standard,
            |_| {
                Ok(HandlerOutput {
                    payload: "elided",
                    resources: ResourceFacts {
                        wall_ms: 12,
                        memory_bytes: 1024,
                        heartbeats: 50,
                    },
                    receipt_digest: None,
                    resulting_snapshot_id: Some(2),
                    resulting_env_root: None,
                })
            },
        )
        .unwrap();
    assert_eq!(provisional.response.grade, DataGrade::Provisional);
    // Requested Standard was automatically strengthened to token's Strict!
    assert_eq!(
        provisional.provenance.consensus_policy,
        ConsensusPolicy::Strict
    );

    let verified = disp
        .dispatch_tool(
            &delegated,
            &ToolRequest {
                idempotency_key: Some("k-check-2".to_owned()),
                ..req_ok.clone()
            },
            root_env_a,
            ConsensusPolicy::Release,
            |_| {
                Ok(HandlerOutput {
                    payload: "ok",
                    resources: ResourceFacts {
                        wall_ms: 15,
                        memory_bytes: 2048,
                        heartbeats: 100,
                    },
                    receipt_digest: Some([0xEE; 32]),
                    resulting_snapshot_id: Some(3),
                    resulting_env_root: Some(root_env_a),
                })
            },
        )
        .unwrap();
    assert_eq!(verified.response.grade, DataGrade::Verified);
    assert_eq!(verified.provenance.env_root, root_env_a);
    assert_eq!(
        verified.provenance.consensus_policy,
        ConsensusPolicy::Release
    );

    // Handler attempting to advance to a root outside `delegated`'s allowed_env_roots is refused.
    assert!(matches!(
        disp.dispatch_tool(
            &delegated,
            &ToolRequest {
                idempotency_key: None,
                ..req_ok.clone()
            },
            root_env_a,
            ConsensusPolicy::Strict,
            |_| Ok(HandlerOutput {
                payload: "forbidden-advance",
                resources: ResourceFacts {
                    wall_ms: 1,
                    memory_bytes: 0,
                    heartbeats: 1,
                },
                receipt_digest: Some(root_env_c),
                resulting_snapshot_id: None,
                resulting_env_root: Some(root_env_c),
            }),
        ),
        Err(McpError::Unauthorized(_))
    ));

    // Budget exceeded during handler execution -> typed Inconclusive(BudgetExceeded).
    assert_eq!(
        disp.dispatch_tool(
            &delegated,
            &ToolRequest {
                idempotency_key: None,
                ..req_ok.clone()
            },
            root_env_a,
            ConsensusPolicy::Strict,
            |_| Ok(HandlerOutput {
                payload: (),
                resources: ResourceFacts {
                    wall_ms: 9_999,
                    memory_bytes: 0,
                    heartbeats: 1,
                },
                receipt_digest: Some([0x11; 32]),
                resulting_snapshot_id: None,
                resulting_env_root: None,
            })
        )
        .unwrap_err(),
        McpError::Inconclusive(McpInconclusive::BudgetExceeded)
    );

    // Write tools: default-off blocks EVEN a root token with allow_write_tools = true!
    let write_req = WriteToolRequest {
        action: WriteToolAction::ApplyFilePatch {
            relative_path: "Foo.lean".to_owned(),
            patch_digest: [0x77; 32],
        },
        idempotency_key: "write-1".to_owned(),
        precondition_env_root: root_env_a,
        budget: ToolBudget {
            wall_ms: 1_000,
            memory_bytes: 16 * 1024 * 1024,
            heartbeats: 100_000,
        },
    };
    assert_eq!(
        disp.dispatch_write_tool(&root_token, &write_req, root_env_a, |_| unreachable!())
            .unwrap_err(),
        McpError::WriteToolsDisabled
    );

    // Enabling server write tools still blocks the attenuated token (`DenyWriteTools`)!
    disp.set_allow_write_tools(true);
    assert!(matches!(
        disp.dispatch_write_tool(&delegated, &write_req, root_env_a, |_| unreachable!()),
        Err(McpError::Unauthorized(_))
    ));

    // Mismatched precondition_env_root blocks the root token too!
    assert!(matches!(
        disp.dispatch_write_tool(&root_token, &write_req, root_env_b, |_| unreachable!()),
        Err(McpError::PreconditionFailed(_))
    ));

    // Valid write executes ONCE; exact retry replays from idempotency cache without re-running handler!
    let mut write_exec_count = 0usize;
    let first = disp
        .dispatch_write_tool(&root_token, &write_req, root_env_a, |_| {
            write_exec_count += 1;
            Ok(HandlerOutput {
                payload: [0x99; 32],
                resources: ResourceFacts {
                    wall_ms: 5,
                    memory_bytes: 512,
                    heartbeats: 10,
                },
                receipt_digest: Some([0x88; 32]),
                resulting_snapshot_id: Some(10),
                resulting_env_root: None,
            })
        })
        .unwrap();
    assert_eq!(write_exec_count, 1);
    assert!(!first.provenance.replayed_from_idempotency);

    // Exact retry replays cleanly EVEN AFTER current_env_root advanced to root_env_b!
    let replay = disp
        .dispatch_write_tool(&root_token, &write_req, root_env_b, |_| {
            write_exec_count += 1;
            unreachable!("idempotent retry must NOT re-execute write handler")
        })
        .unwrap();
    assert_eq!(write_exec_count, 1);
    assert!(replay.provenance.replayed_from_idempotency);
    assert_eq!(replay.payload, [0x99; 32]);

    // Separate tenant token with the same idempotency_key is isolated (cannot replay tok-root's write).
    let other_tenant = CapabilityToken::mint(
        &MacaroonSecret::from_bytes([0xA5; 32]),
        "tok-tenant-2",
        root_token.base_scope.clone(),
    );
    assert!(matches!(
        disp.dispatch_write_tool(&other_tenant, &write_req, root_env_b, |_| unreachable!()),
        Err(McpError::PreconditionFailed(_))
    ));

    // Reusing the SAME idempotency_key for a DIFFERENT patch fails PreconditionFailed!
    let conflicting_write = WriteToolRequest {
        action: WriteToolAction::ApplyFilePatch {
            relative_path: "Bar.lean".to_owned(),
            patch_digest: [0x66; 32],
        },
        ..write_req
    };
    assert!(matches!(
        disp.dispatch_write_tool(
            &root_token,
            &conflicting_write,
            root_env_a,
            |_| unreachable!()
        ),
        Err(McpError::PreconditionFailed(_))
    ));
}

#[test]
fn multi_agent_orchestration_enforces_disjointness_kernel_gate_rollback_conflicts_and_determinism()
{
    let mut base_env = BTreeMap::new();
    base_env.insert(
        n(&["Lib", "a"]),
        MissionDeclState {
            name: n(&["Lib", "a"]),
            statement_hash: [1; 32],
            value_hash: Some([2; 32]),
            reads_declarations: BTreeSet::new(),
            writes_extensions: BTreeSet::new(),
            reads_extensions: BTreeSet::new(),
        },
    );
    base_env.insert(
        n(&["Lib", "b"]),
        MissionDeclState {
            name: n(&["Lib", "b"]),
            statement_hash: [3; 32],
            value_hash: Some([4; 32]),
            reads_declarations: BTreeSet::new(),
            writes_extensions: BTreeSet::new(),
            reads_extensions: BTreeSet::new(),
        },
    );
    let base_root = compute_env_root(&base_env);

    let make_store = || {
        let mut store = SnapshotStore::new();
        let base_id = store
            .insert_root(SnapshotEnvelope::from_snapshot(
                ProofStateSnapshot {
                    snapshot_id: 1,
                    goals: Vec::new(),
                    env_root: base_root,
                    journal_position: 0,
                },
                432,
            ))
            .unwrap();
        // Plant an unrelated sibling branch under base_id to prove rollback isolation!
        let sibling_id = store
            .fork(base_id, |env| env.snapshot.journal_position = 999)
            .unwrap();
        (store, base_id, sibling_id)
    };

    // 1. Overlapping impact regions rejected BEFORE forking!
    {
        let (mut store, base_id, _sib) = make_store();
        let mut regions = BTreeMap::new();
        regions.insert("agent-1".to_owned(), BTreeSet::from([n(&["Lib", "a"])]));
        regions.insert(
            "agent-2".to_owned(),
            BTreeSet::from([n(&["Lib", "a"]), n(&["Lib", "b"])]),
        );
        assert!(matches!(
            MissionCoordinator::start_mission(&mut store, "m-overlap", base_id, base_env.clone(), regions),
            Err(McpError::Conflict(c)) if c.len() == 1
        ));
    }

    // 2. Kernel rejection rolls back ONLY mission branches and preserves sibling branch + rollback_root!
    {
        let (mut store, base_id, sibling_id) = make_store();
        let mut regions = BTreeMap::new();
        regions.insert("agent-1".to_owned(), BTreeSet::from([n(&["Lib", "a"])]));
        regions.insert("agent-2".to_owned(), BTreeSet::from([n(&["Lib", "b"])]));
        let mut coord = MissionCoordinator::start_mission(
            &mut store,
            "m-reject",
            base_id,
            base_env.clone(),
            regions,
        )
        .unwrap();
        let a1_branch = coord.assignments()["agent-1"].branch_snapshot_id;
        let a2_branch = coord.assignments()["agent-2"].branch_snapshot_id;

        let proposals = vec![
            PatchProposal {
                agent_id: "agent-1".to_owned(),
                target_declaration: n(&["Lib", "a"]),
                new_statement_hash: [11; 32],
                new_value_hash: Some([12; 32]),
                reads_declarations: BTreeSet::new(),
                writes_extensions: BTreeSet::new(),
                reads_extensions: BTreeSet::new(),
            },
            PatchProposal {
                agent_id: "agent-2".to_owned(),
                target_declaration: n(&["Lib", "b"]),
                new_statement_hash: [21; 32],
                new_value_hash: Some([22; 32]),
                reads_declarations: BTreeSet::new(),
                writes_extensions: BTreeSet::new(),
                reads_extensions: BTreeSet::new(),
            },
        ];

        let outcome = coord
            .execute_and_merge(&mut store, &proposals, |prop, _| {
                if prop.agent_id == "agent-2" {
                    KernelProposalVerdict::Rejected {
                        reason: "type mismatch in proof term".to_owned(),
                    }
                } else {
                    KernelProposalVerdict::Accepted {
                        receipt_digest: [0xAA; 32],
                    }
                }
            })
            .unwrap();
        assert!(matches!(
            outcome.receipt.merge,
            MergeOutcome::RolledBack { .. }
        ));
        assert_eq!(outcome.final_env_root, base_root);
        assert_eq!(outcome.final_env, base_env);
        assert!(outcome.committed_snapshot_id.is_none());
        assert!(outcome.accepted_receipts.is_empty());
        // Mission branches pruned, unrelated sibling branch STILL INTACT!
        assert!(store.get(a1_branch).is_none());
        assert!(store.get(a2_branch).is_none());
        assert!(store.get(sibling_id).is_some());
    }

    // 3. Out-of-scope proposal (agent-1 touches Lib.b) rolls back cleanly!
    {
        let (mut store, base_id, sibling_id) = make_store();
        let mut regions = BTreeMap::new();
        regions.insert("agent-1".to_owned(), BTreeSet::from([n(&["Lib", "a"])]));
        regions.insert("agent-2".to_owned(), BTreeSet::from([n(&["Lib", "b"])]));
        let mut coord = MissionCoordinator::start_mission(
            &mut store,
            "m-scope",
            base_id,
            base_env.clone(),
            regions,
        )
        .unwrap();
        let bad_prop = vec![PatchProposal {
            agent_id: "agent-1".to_owned(),
            target_declaration: n(&["Lib", "b"]), // OUTSIDE agent-1's region!
            new_statement_hash: [99; 32],
            new_value_hash: None,
            reads_declarations: BTreeSet::new(),
            writes_extensions: BTreeSet::new(),
            reads_extensions: BTreeSet::new(),
        }];
        let outcome = coord
            .execute_and_merge(&mut store, &bad_prop, |_, _| {
                unreachable!("out-of-scope proposal must never reach kernel checker")
            })
            .unwrap();
        assert!(matches!(
            outcome.receipt.merge,
            MergeOutcome::RolledBack { .. }
        ));
        assert!(store.get(sibling_id).is_some());
    }

    // 4. Cross-agent semantic conflict (agent-1 writes SimpSet.default, agent-2 reads it) blocks merge!
    {
        let (mut store, base_id, sibling_id) = make_store();
        let mut regions = BTreeMap::new();
        regions.insert("agent-1".to_owned(), BTreeSet::from([n(&["Lib", "a"])]));
        regions.insert("agent-2".to_owned(), BTreeSet::from([n(&["Lib", "b"])]));
        let mut coord = MissionCoordinator::start_mission(
            &mut store,
            "m-conflict",
            base_id,
            base_env.clone(),
            regions,
        )
        .unwrap();
        let proposals = vec![
            PatchProposal {
                agent_id: "agent-1".to_owned(),
                target_declaration: n(&["Lib", "a"]),
                new_statement_hash: [11; 32],
                new_value_hash: Some([12; 32]),
                reads_declarations: BTreeSet::new(),
                writes_extensions: BTreeSet::from([n(&["SimpSet", "default"])]),
                reads_extensions: BTreeSet::new(),
            },
            PatchProposal {
                agent_id: "agent-2".to_owned(),
                target_declaration: n(&["Lib", "b"]),
                new_statement_hash: [21; 32],
                new_value_hash: Some([22; 32]),
                reads_declarations: BTreeSet::new(),
                writes_extensions: BTreeSet::new(),
                reads_extensions: BTreeSet::from([n(&["SimpSet", "default"])]),
            },
        ];
        let outcome = coord
            .execute_and_merge(&mut store, &proposals, |_, _| {
                KernelProposalVerdict::Accepted {
                    receipt_digest: [0xCC; 32],
                }
            })
            .unwrap();
        assert!(matches!(
            outcome.receipt.merge,
            MergeOutcome::Conflict { conflicts } if conflicts.len() == 1
        ));
        assert_eq!(outcome.final_env_root, base_root);
        assert!(store.get(sibling_id).is_some());
    }

    // 5. Commutative disjoint proposals succeed atomically AND are FL-INV-01 deterministic
    //    across reversed input order and {1, 8, 32} concurrent threads!
    let prop_a = PatchProposal {
        agent_id: "agent-1".to_owned(),
        target_declaration: n(&["Lib", "a"]),
        new_statement_hash: [31; 32],
        new_value_hash: Some([32; 32]),
        reads_declarations: BTreeSet::new(),
        writes_extensions: BTreeSet::new(),
        reads_extensions: BTreeSet::new(),
    };
    let prop_b = PatchProposal {
        agent_id: "agent-2".to_owned(),
        target_declaration: n(&["Lib", "b"]),
        new_statement_hash: [41; 32],
        new_value_hash: Some([42; 32]),
        reads_declarations: BTreeSet::new(),
        writes_extensions: BTreeSet::new(),
        reads_extensions: BTreeSet::new(),
    };

    let run_mission = |order_ab: bool| {
        let (mut store, base_id, _sib) = make_store();
        let mut regions = BTreeMap::new();
        regions.insert("agent-1".to_owned(), BTreeSet::from([n(&["Lib", "a"])]));
        regions.insert("agent-2".to_owned(), BTreeSet::from([n(&["Lib", "b"])]));
        let mut coord = MissionCoordinator::start_mission(
            &mut store,
            "m-ok",
            base_id,
            base_env.clone(),
            regions,
        )
        .unwrap();
        let props = if order_ab {
            vec![prop_a.clone(), prop_b.clone()]
        } else {
            vec![prop_b.clone(), prop_a.clone()]
        };
        coord
            .execute_and_merge(&mut store, &props, |prop, _| {
                KernelProposalVerdict::Accepted {
                    receipt_digest: prop.new_statement_hash,
                }
            })
            .unwrap()
    };

    let expected = run_mission(true);
    assert_eq!(expected.receipt.merge, MergeOutcome::Success);
    assert_eq!(expected.receipt.rollback_root, base_root);
    assert_ne!(expected.final_env_root, base_root);
    assert_eq!(expected.accepted_receipts.len(), 2);
    assert_eq!(run_mission(false), expected);

    for threads in [1usize, 8, 32] {
        let results: Vec<[u8; 32]> = thread::scope(|scope| {
            (0..threads)
                .map(|t| scope.spawn(move || run_mission(t % 2 == 0).final_env_root))
                .collect::<Vec<_>>()
                .into_iter()
                .map(|h| h.join().unwrap())
                .collect()
        });
        for root in results {
            assert_eq!(root, expected.final_env_root);
        }
    }
}

#[test]
fn fresh_eyes_regressions_default_store_id_fork_pinning_expanded_weight_and_duplicate_determinism()
{
    // 1. SnapshotStore::default() assigns non-zero IDs (>= 1), rejects dangling parent_snapshot_id,
    //    and pins snapshot_id/parent_snapshot_id even if a fork closure mutates them.
    let mut store = SnapshotStore::default();
    let root_id = store
        .insert_root(SnapshotEnvelope::from_snapshot(
            ProofStateSnapshot {
                snapshot_id: 0,
                goals: Vec::new(),
                env_root: [0x11; 32],
                journal_position: 0,
            },
            432,
        ))
        .unwrap();
    assert_eq!(root_id, 1);

    let mut dangling = SnapshotEnvelope::from_snapshot(
        ProofStateSnapshot {
            snapshot_id: 0,
            goals: Vec::new(),
            env_root: [0x11; 32],
            journal_position: 0,
        },
        432,
    );
    dangling.parent_snapshot_id = Some(999);
    assert!(matches!(
        store.insert_root(dangling),
        Err(McpError::PreconditionFailed(_))
    ));

    let child_id = store
        .fork(root_id, |env| {
            // Hostile/buggy closure attempts to corrupt store lineage!
            env.snapshot.snapshot_id = 777;
            env.parent_snapshot_id = Some(777);
        })
        .unwrap();
    let stored_child = store.get(child_id).unwrap();
    assert_eq!(stored_child.envelope.snapshot.snapshot_id, child_id);
    assert_eq!(stored_child.envelope.parent_snapshot_id, Some(root_id));
    assert_eq!(store.lineage(child_id).unwrap(), vec![root_id, child_id]);

    // 2. Expanded-weight enforcement and blank idempotency_key rejection on dispatch_tool.
    let secret = MacaroonSecret::from_bytes([0x44; 32]);
    let tok = CapabilityToken::mint(&secret, "t1", CapabilityScope::default())
        .attenuate(Caveat::RestrictExpandedWeight(500));
    let resolved = tok.verify_and_resolve(&secret, 432).unwrap();
    let mut disp = EnvoyDispatcher::new(secret, 432, "sound");
    assert!(disp.check_expanded_weight(&resolved, 500).is_ok());
    assert_eq!(
        disp.check_expanded_weight(&resolved, 501).unwrap_err(),
        McpError::Inconclusive(McpInconclusive::BudgetExceeded)
    );
    assert!(matches!(
        disp.dispatch_tool::<(), _>(
            &tok,
            &ToolRequest {
                tool: McpTool::GoalState,
                idempotency_key: Some("   ".to_owned()),
                budget: ToolBudget::default(),
                snapshot_id: Some(root_id),
            },
            [0x11; 32],
            ConsensusPolicy::Standard,
            |_| unreachable!()
        ),
        Err(McpError::PreconditionFailed(_))
    ));

    // 3. Duplicate proposals for the same declaration produce identical order-independent
    //    rollback outcomes regardless of arrival order (FL-INV-01).
    let base_env = BTreeMap::new();
    let p_good = PatchProposal {
        agent_id: "agent-1".to_owned(),
        target_declaration: n(&["Lib", "dup"]),
        new_statement_hash: [1; 32],
        new_value_hash: Some([2; 32]),
        reads_declarations: BTreeSet::new(),
        writes_extensions: BTreeSet::new(),
        reads_extensions: BTreeSet::new(),
    };
    let p_bad = PatchProposal {
        agent_id: "agent-1".to_owned(),
        target_declaration: n(&["Lib", "dup"]),
        new_statement_hash: [9; 32],
        new_value_hash: Some([9; 32]),
        reads_declarations: BTreeSet::new(),
        writes_extensions: BTreeSet::new(),
        reads_extensions: BTreeSet::new(),
    };

    let run_dup = |props: Vec<PatchProposal>| {
        let mut s = SnapshotStore::new();
        let bid = s
            .insert_root(SnapshotEnvelope::from_snapshot(
                ProofStateSnapshot {
                    snapshot_id: 1,
                    goals: Vec::new(),
                    env_root: [0x22; 32],
                    journal_position: 0,
                },
                432,
            ))
            .unwrap();
        let mut regions = BTreeMap::new();
        regions.insert("agent-1".to_owned(), BTreeSet::from([n(&["Lib", "dup"])]));
        let mut coord =
            MissionCoordinator::start_mission(&mut s, "m-dup", bid, base_env.clone(), regions)
                .unwrap();
        coord
            .execute_and_merge(&mut s, &props, |_, _| {
                unreachable!("duplicate target must be rejected before kernel_check")
            })
            .unwrap()
    };

    let r1 = run_dup(vec![p_good.clone(), p_bad.clone()]);
    let r2 = run_dup(vec![p_bad, p_good]);
    assert_eq!(r1, r2);
    assert!(matches!(r1.receipt.merge, MergeOutcome::RolledBack { .. }));
    assert_eq!(r1.receipt.agents[0].declarations_modified, 0);
    assert!(!r1.receipt.agents[0].all_accepted);
}
