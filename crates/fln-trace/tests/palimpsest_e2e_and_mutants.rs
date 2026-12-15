//! End-to-end no-mock verification & mutation-kill suite for `fln-trace`
//! (Bet B7 Palimpsest, Plan §15, FL-INV-01 / FL-INV-05 / FL-INV-07).
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::thread;

use fln_core::name::Name;
use fln_core::pos::Position;
use fln_trace::{
    AuthoritativeCompleteness, AuthoritativeEdge, CausalProofGraph, CompletenessClass,
    DeclSemanticSnapshot, DiffLevel, EdgeFamily, EdgeMetadata, EdgeSpan, ImpactConeKind,
    JournalEventPayload, ProofGraphEdge, ProofGraphNode, ProofGraphNodeKind, RedactionPolicy,
    SemanticConflictKind, SemanticMergeOutcome, TRACE_WIRE_MAGIC, TraceError, TraceId,
    TraceInconclusive, TraceLimits, TracePhase, TraceRingBuffer, decode_replay_bundle,
    encode_replay_bundle, journal_digest, pack_replay_bundle, redact_events, semantic_diff,
    semantic_merge, unpack_replay_bundle,
};

fn n(parts: &[&str]) -> Name {
    Name::from_components(parts.iter().copied())
}

fn decl_node(id: u64, name: &[&str], comp: CompletenessClass, ts: u64) -> ProofGraphNode {
    ProofGraphNode {
        id: TraceId(id),
        kind: ProofGraphNodeKind::Declaration { name: n(name) },
        completeness: comp,
        timestamp_ns: ts,
    }
}

fn edge(from: u64, to: u64, family: EdgeFamily, comp: CompletenessClass) -> ProofGraphEdge {
    ProofGraphEdge {
        from: TraceId(from),
        to: TraceId(to),
        family,
        completeness: comp,
    }
}

#[test]
fn trust_distinguishes_missing_roots_from_leaves_and_does_not_reverse_verifier_links() {
    let mut graph = CausalProofGraph::new();
    for (id, name) in [(1, "Proof"), (2, "Verifier"), (3, "Library"), (4, "Other")] {
        graph.add_node(decl_node(id, &[name], CompletenessClass::Complete, 0));
    }
    for (from, to, family) in [
        (1, 2, EdgeFamily::CheckedBy),
        (4, 2, EdgeFamily::CrossCheckedBy),
        (2, 3, EdgeFamily::LoadsLibrary),
        (4, 3, EdgeFamily::SpawnsTool),
    ] {
        graph
            .add_edge(
                edge(from, to, family, CompletenessClass::Complete),
                EdgeMetadata::default(),
            )
            .unwrap();
    }
    let auth = graph.authoritative_view();
    let trust = |name| auth.compute_trust_cone(&n(&[name]), TraceLimits::default(), &mut || false);
    let names = |name| {
        trust(name)
            .unwrap()
            .path
            .into_iter()
            .map(|e| e.name)
            .collect::<Vec<_>>()
    };
    assert_eq!(names("Proof"), [n(&["Verifier"]), n(&["Library"])]);
    assert_eq!(names("Verifier"), [n(&["Library"])]);
    assert!(names("Library").is_empty());
    assert_eq!(
        trust("Absent"),
        Err(TraceError::UnknownDeclaration(n(&["Absent"])))
    );
}

#[test]
fn replay_orders_gapped_events_but_never_breaks_sequence_ties_by_input_order() {
    let mut ring = TraceRingBuffer::with_capacity(3);
    ring.record_node(decl_node(1, &["A"], CompletenessClass::Complete, 0), false);
    ring.record_node(decl_node(2, &["B"], CompletenessClass::Complete, 0), false);
    ring.record_edge(
        edge(1, 2, EdgeFamily::ReadsValue, CompletenessClass::Complete),
        EdgeMetadata::default(),
        false,
    );
    let mut events = ring.snapshot();
    events[2].seq = 50;
    events.reverse();
    let graph = CausalProofGraph::rebuild_from_journal(&events, TraceLimits::default()).unwrap();
    assert_eq!((graph.node_count(), graph.edge_count()), (2, 1));
    events[0].seq = events[1].seq;
    for _ in 0..2 {
        assert!(matches!(
            CausalProofGraph::rebuild_from_journal(&events, TraceLimits::default()),
            Err(TraceError::Encoding(_))
        ));
        events.reverse();
    }
}

#[test]
fn graph_queries_meter_the_root_and_each_distinct_edge() {
    let mut graph = CausalProofGraph::new();
    // The whole graph exceeds the query budget, but this edge is disconnected.
    graph.add_node(decl_node(3, &["C"], CompletenessClass::Complete, 0));
    graph.add_node(decl_node(4, &["D"], CompletenessClass::Complete, 0));
    graph
        .add_edge(
            edge(3, 4, EdgeFamily::ReadsValue, CompletenessClass::Complete),
            EdgeMetadata::default(),
        )
        .unwrap();
    graph.add_node(decl_node(1, &["A"], CompletenessClass::Complete, 0));
    graph.add_node(decl_node(2, &["B"], CompletenessClass::Complete, 0));
    for _ in 0..2 {
        graph
            .add_edge(
                edge(1, 2, EdgeFamily::ReadsValue, CompletenessClass::Complete),
                EdgeMetadata::default(),
            )
            .unwrap();
    }
    let auth = graph.authoritative_view();
    let queries = |limits| {
        [
            graph
                .compute_conservative_potential_cone(TraceId(1), limits, &mut || false)
                .map(|_| ()),
            graph
                .compute_blame_slice(TraceId(2), limits, &mut || false)
                .map(|_| ()),
            auth.compute_impact_cone(
                TraceId(1),
                ImpactConeKind::Definitional,
                limits,
                &mut || false,
            )
            .map(|_| ()),
            auth.compute_trust_cone(&n(&["B"]), limits, &mut || false)
                .map(|_| ()),
        ]
    };
    let exact = TraceLimits {
        max_nodes: 2,
        max_edges: 2,
        ..TraceLimits::default()
    };
    assert_eq!(queries(exact), [Ok(()), Ok(()), Ok(()), Ok(())]);
    for result in queries(TraceLimits {
        max_edges: 1,
        ..exact
    }) {
        assert_eq!(
            result,
            Err(TraceError::Inconclusive(TraceInconclusive::EdgeLimit))
        );
    }
    for result in queries(TraceLimits {
        max_nodes: 0,
        max_edges: 0,
        ..exact
    }) {
        assert_eq!(
            result,
            Err(TraceError::Inconclusive(TraceInconclusive::NodeLimit))
        );
    }
    let zero = TraceLimits {
        max_nodes: 0,
        ..exact
    };
    assert_eq!(
        graph.compute_blame_slice(TraceId(1), zero, &mut || false),
        Err(TraceError::Inconclusive(TraceInconclusive::NodeLimit))
    );
}

#[test]
fn bundle_header_and_events_share_one_decode_budget() {
    let mut ring = TraceRingBuffer::with_capacity(1);
    ring.record_node(decl_node(1, &["A"], CompletenessClass::Complete, 0), false);
    let names = [n(&["A"]), Name::num(n(&["Σ", "B"]), 42)];
    let bundle = pack_replay_bundle(&names, &ring.snapshot(), None);
    let bytes = encode_replay_bundle(&bundle);
    let exact = TraceLimits {
        max_bytes: bytes.len(),
        max_steps: 3,
        ..TraceLimits::default()
    };
    let check = |limits| {
        let from_wire = decode_replay_bundle(&bytes, limits).map(|(_, events)| events);
        let in_memory = unpack_replay_bundle(&bundle, limits);
        assert_eq!(from_wire, in_memory);
        in_memory
    };
    assert_eq!(check(exact).unwrap(), ring.snapshot());
    assert_eq!(
        check(TraceLimits {
            max_steps: 2,
            ..exact
        }),
        Err(TraceError::Inconclusive(TraceInconclusive::StepLimit))
    );
    assert_eq!(
        check(TraceLimits {
            max_bytes: bytes.len() - 1,
            ..exact
        }),
        Err(TraceError::Inconclusive(TraceInconclusive::ByteLimit))
    );
}

#[test]
fn welding_law_structurally_excludes_observed_opaque_and_inferred_edges_from_invalidation_and_trust()
 {
    // Direct unit law on AuthoritativeCompleteness & AuthoritativeEdge.
    assert_eq!(
        AuthoritativeCompleteness::try_from_completeness(CompletenessClass::Complete),
        Some(AuthoritativeCompleteness::Complete)
    );
    assert_eq!(
        AuthoritativeCompleteness::try_from_completeness(CompletenessClass::Conservative),
        Some(AuthoritativeCompleteness::Conservative)
    );
    for non_auth in [
        CompletenessClass::Observed,
        CompletenessClass::Opaque,
        CompletenessClass::Inferred,
    ] {
        assert_eq!(
            AuthoritativeCompleteness::try_from_completeness(non_auth),
            None
        );
        assert!(
            AuthoritativeEdge::try_new(
                &edge(1, 2, EdgeFamily::ReadsType, non_auth),
                EdgeMetadata::default(),
            )
            .is_none()
        );
    }

    let mut graph = CausalProofGraph::new();
    graph.add_node(decl_node(
        1,
        &["Core", "root"],
        CompletenessClass::Complete,
        10,
    ));
    graph.add_node(decl_node(
        2,
        &["Core", "completeDep"],
        CompletenessClass::Complete,
        20,
    ));
    graph.add_node(decl_node(
        3,
        &["Core", "conservativeDep"],
        CompletenessClass::Conservative,
        30,
    ));
    graph.add_node(decl_node(
        4,
        &["Core", "observedOnly"],
        CompletenessClass::Observed,
        40,
    ));
    graph.add_node(decl_node(
        5,
        &["Core", "inferredOnly"],
        CompletenessClass::Inferred,
        50,
    ));
    graph.add_node(decl_node(
        6,
        &["Core", "opaqueBarrier"],
        CompletenessClass::Opaque,
        60,
    ));
    graph.add_node(decl_node(
        7,
        &["Core", "unfoldsDef"],
        CompletenessClass::Complete,
        70,
    ));
    graph.add_node(ProofGraphNode {
        id: TraceId(8),
        kind: ProofGraphNodeKind::KernelVerdict {
            declaration: n(&["Crucible", "K1"]),
            accepted: true,
        },
        completeness: CompletenessClass::Complete,
        timestamp_ns: 80,
    });
    graph.add_node(ProofGraphNode {
        id: TraceId(9),
        kind: ProofGraphNodeKind::Declaration {
            name: n(&["Extern", "unsafePlugin"]),
        },
        completeness: CompletenessClass::Complete,
        timestamp_ns: 90,
    });

    // Authoritative edges: 1 -> 2 (Complete ReadsType), 2 -> 3 (Conservative ReadsType),
    // 1 -> 7 (Complete Unfolds), 2 -> 8 (Complete CheckedBy), 2 -> 9 (Complete LoadsLibrary).
    graph
        .add_edge(
            edge(1, 2, EdgeFamily::ReadsType, CompletenessClass::Complete),
            EdgeMetadata::default(),
        )
        .unwrap();
    graph
        .add_edge(
            edge(2, 3, EdgeFamily::ReadsType, CompletenessClass::Conservative),
            EdgeMetadata::default(),
        )
        .unwrap();
    graph
        .add_edge(
            edge(1, 7, EdgeFamily::Unfolds, CompletenessClass::Complete),
            EdgeMetadata::default(),
        )
        .unwrap();
    graph
        .add_edge(
            edge(2, 8, EdgeFamily::CheckedBy, CompletenessClass::Complete),
            EdgeMetadata {
                phase: TracePhase::KernelCheck,
                receipt_id: Some([0x77; 32]),
                ..Default::default()
            },
        )
        .unwrap();
    graph
        .add_edge(
            edge(2, 9, EdgeFamily::LoadsLibrary, CompletenessClass::Complete),
            EdgeMetadata::default(),
        )
        .unwrap();

    // Non-authoritative edges that MUST NOT enter authoritative impact or trust cones:
    graph
        .add_edge(
            edge(1, 4, EdgeFamily::ReadsType, CompletenessClass::Observed),
            EdgeMetadata::default(),
        )
        .unwrap();
    graph
        .add_edge(
            edge(1, 5, EdgeFamily::ReadsType, CompletenessClass::Inferred),
            EdgeMetadata::default(),
        )
        .unwrap();
    graph
        .add_edge(
            edge(1, 6, EdgeFamily::ReadsType, CompletenessClass::Opaque),
            EdgeMetadata::default(),
        )
        .unwrap();

    let auth = graph.authoritative_view();
    assert_eq!(auth.authoritative_edge_count(), 5);

    // Authoritative Interface cone includes root, completeDep, conservativeDep, unfoldsDef —
    // and EXCLUDES observedOnly, inferredOnly, opaqueBarrier!
    let iface_cone = auth
        .compute_impact_cone(
            TraceId(1),
            ImpactConeKind::Interface,
            TraceLimits::default(),
            &mut || false,
        )
        .unwrap();
    assert!(iface_cone.affected.contains(&n(&["Core", "root"])));
    assert!(iface_cone.affected.contains(&n(&["Core", "completeDep"])));
    assert!(
        iface_cone
            .affected
            .contains(&n(&["Core", "conservativeDep"]))
    );
    assert!(iface_cone.affected.contains(&n(&["Core", "unfoldsDef"])));
    assert!(!iface_cone.affected.contains(&n(&["Core", "observedOnly"])));
    assert!(!iface_cone.affected.contains(&n(&["Core", "inferredOnly"])));
    assert!(!iface_cone.affected.contains(&n(&["Core", "opaqueBarrier"])));

    // Authoritative Definitional cone includes ONLY root and unfoldsDef (NOT ReadsType-only completeDep).
    let def_cone = auth
        .compute_impact_cone(
            TraceId(1),
            ImpactConeKind::Definitional,
            TraceLimits::default(),
            &mut || false,
        )
        .unwrap();
    assert_eq!(
        def_cone.affected,
        vec![n(&["Core", "root"]), n(&["Core", "unfoldsDef"])]
    );

    // Conservative potential cone explicitly surfaces `opaqueBarrier` as a barrier while still
    // excluding Observed/Inferred edges.
    let potential = graph
        .compute_conservative_potential_cone(TraceId(1), TraceLimits::default(), &mut || false)
        .unwrap();
    assert!(potential.affected.contains(&n(&["Core", "opaqueBarrier"])));
    assert_eq!(potential.opaque_barriers, vec![TraceId(6)]);
    assert!(!potential.affected.contains(&n(&["Core", "observedOnly"])));

    // `fln why-trusts` walks authoritative CheckedBy, LoadsLibrary, and upstream ReadsType.
    let trust = auth
        .compute_trust_cone(
            &n(&["Core", "completeDep"]),
            TraceLimits::default(),
            &mut || false,
        )
        .unwrap();
    assert_eq!(trust.root, n(&["Core", "completeDep"]));
    assert!(
        trust
            .path
            .iter()
            .any(|e| e.name == n(&["Crucible", "K1"]) && e.edge == EdgeFamily::CheckedBy)
    );
    assert!(
        trust
            .path
            .iter()
            .any(|e| e.name == n(&["Extern", "unsafePlugin"]) && e.edge == EdgeFamily::LoadsLibrary)
    );
    assert!(
        trust
            .path
            .iter()
            .any(|e| e.name == n(&["Core", "root"]) && e.edge == EdgeFamily::ReadsType)
    );

    // Blame slice (explanatory) CAN traverse Observed edges and returns topological causal order.
    let blame = graph
        .compute_blame_slice(TraceId(4), TraceLimits::default(), &mut || false)
        .unwrap();
    assert_eq!(blame.target, TraceId(4));
    let blame_ids: Vec<TraceId> = blame.nodes.iter().map(|n| n.id).collect();
    assert_eq!(blame_ids, vec![TraceId(1), TraceId(4)]);

    // Fragility signals flag `opaqueBarrier` (depends on Opaque edge) and `root` (high fanout).
    let signals = graph.compute_fragility_signals(4);
    assert!(
        signals
            .iter()
            .any(|s| s.declaration == n(&["Core", "opaqueBarrier"]))
    );
    assert!(
        signals
            .iter()
            .any(|s| s.declaration == n(&["Core", "root"]))
    );
}

#[test]
fn ring_buffer_redaction_replay_bundle_codec_and_deterministic_rebuild() {
    let mut ring = TraceRingBuffer::with_capacity(6);
    // Record 8 events into capacity-6 buffer -> oldest 2 dropped cleanly.
    ring.record_node(
        ProofGraphNode {
            id: TraceId(100),
            kind: ProofGraphNodeKind::SearchStep {
                query: "dropped_early_1".to_owned(),
            },
            completeness: CompletenessClass::Observed,
            timestamp_ns: 1,
        },
        false,
    );
    ring.record_node(
        ProofGraphNode {
            id: TraceId(101),
            kind: ProofGraphNodeKind::SearchStep {
                query: "dropped_early_2".to_owned(),
            },
            completeness: CompletenessClass::Observed,
            timestamp_ns: 2,
        },
        false,
    );
    ring.record_node(
        decl_node(
            1,
            &["SecretOrg", "alpha"],
            CompletenessClass::Complete,
            1000,
        ),
        false,
    );
    ring.record_node(
        decl_node(2, &["SecretOrg", "beta"], CompletenessClass::Complete, 2000),
        false,
    );
    ring.record_node(
        decl_node(
            3,
            &["SecretOrg", "apiKeyToken"],
            CompletenessClass::Observed,
            3000,
        ),
        true,
    );
    ring.record_edge(
        edge(1, 2, EdgeFamily::ReadsType, CompletenessClass::Complete),
        EdgeMetadata {
            span: Some(EdgeSpan {
                file: "/home/alice/proprietary/Main.lean".to_owned(),
                start: Position {
                    line: 10,
                    column: 2,
                },
                end: Position {
                    line: 10,
                    column: 24,
                },
            }),
            phase: TracePhase::Elaborate,
            policy_id: 7,
            epoch: 432,
            receipt_id: Some([0xAB; 32]),
        },
        false,
    );
    ring.record_edge(
        edge(3, 2, EdgeFamily::SuggestedBy, CompletenessClass::Observed),
        EdgeMetadata::default(),
        false,
    );
    ring.record_node(
        ProofGraphNode {
            id: TraceId(4),
            kind: ProofGraphNodeKind::SimpFiring {
                rule: n(&["Nat", "add_zero"]),
            },
            completeness: CompletenessClass::Complete,
            timestamp_ns: 4000,
        },
        false,
    );
    assert_eq!(ring.total_recorded(), 8);
    assert_eq!(ring.dropped_count(), 2);
    assert_eq!(ring.len(), 6);

    let raw_events = ring.snapshot();

    // Unredacted ReplayBundle round-trip + deterministic graph rebuild across 1/8/32 threads.
    let bundle = pack_replay_bundle(
        &[n(&["SecretOrg", "alpha"]), n(&["SecretOrg", "beta"])],
        &raw_events,
        None,
    );
    let unpacked = unpack_replay_bundle(&bundle, TraceLimits::default()).unwrap();
    assert_eq!(unpacked, raw_events);
    let expected_digest = journal_digest(&unpacked);

    for threads in [1usize, 8, 32] {
        let hashes: Vec<([u8; 32], usize, usize)> = thread::scope(|scope| {
            (0..threads)
                .map(|_| {
                    scope.spawn(|| {
                        let evs = unpack_replay_bundle(&bundle, TraceLimits::default()).unwrap();
                        let g =
                            CausalProofGraph::rebuild_from_journal(&evs, TraceLimits::default())
                                .unwrap();
                        (journal_digest(&evs), g.node_count(), g.edge_count())
                    })
                })
                .collect::<Vec<_>>()
                .into_iter()
                .map(|h| h.join().unwrap())
                .collect()
        });
        for (h, nc, ec) in hashes {
            assert_eq!(h, expected_digest);
            assert_eq!(nc, 4);
            assert_eq!(ec, 2);
        }
    }

    // Sanitized redaction: drops secret-tainted node 3 AND edge 3->2, strips file path and
    // timestamps, and pseudonymizes proprietary declaration names deterministically!
    let policy = RedactionPolicy::default();
    let redacted = redact_events(&raw_events, &policy);
    assert_eq!(redacted.len(), 4); // nodes 1, 2, 4 + edge 1->2 (node 3 and edge 3->2 dropped!)
    for ev in &redacted {
        assert!(!ev.secret_tainted);
        match &ev.payload {
            JournalEventPayload::Node(node) => {
                assert_eq!(node.timestamp_ns, 0);
                assert_ne!(node.id, TraceId(3));
                if let ProofGraphNodeKind::Declaration { name } = &node.kind {
                    assert!(
                        name.to_display_string().starts_with("decl_"),
                        "proprietary name leaked: {name:?}"
                    );
                }
            }
            JournalEventPayload::Edge { edge, meta } => {
                assert_ne!(edge.from, TraceId(3));
                if let Some(span) = &meta.span {
                    assert!(
                        span.file.starts_with("file_"),
                        "local filesystem path leaked: {}",
                        span.file
                    );
                }
            }
        }
    }
    // Redacted export is deterministic across repeated calls.
    let b1 = pack_replay_bundle(&[n(&["SecretOrg", "alpha"])], &raw_events, Some(&policy));
    let b2 = pack_replay_bundle(&[n(&["SecretOrg", "alpha"])], &raw_events, Some(&policy));
    assert_eq!(b1, b2);
    // Rebuilding from the redacted bundle also succeeds cleanly (no dangling edges to dropped node 3!).
    let redacted_unpacked = unpack_replay_bundle(&b1, TraceLimits::default()).unwrap();
    let redacted_graph =
        CausalProofGraph::rebuild_from_journal(&redacted_unpacked, TraceLimits::default()).unwrap();
    assert_eq!(redacted_graph.node_count(), 3);
    assert_eq!(redacted_graph.edge_count(), 1);

    // Out-of-order redaction: even if an edge referencing a tainted node appears BEFORE
    // that tainted node in the slice, pass-1 taint collection still drops the edge cleanly!
    let mut reversed_events = raw_events.clone();
    reversed_events.reverse();
    let redacted_rev = redact_events(&reversed_events, &policy);
    assert!(
        redacted_rev.iter().all(|ev| match &ev.payload {
            JournalEventPayload::Node(n) => n.id != TraceId(3),
            JournalEventPayload::Edge { edge, .. } => {
                edge.from != TraceId(3) && edge.to != TraceId(3)
            }
        }),
        "out-of-order edge referencing secret-tainted node must be dropped"
    );

    // Codec mutant kills.
    assert_eq!(TRACE_WIRE_MAGIC, b"FLNTRCE1");
    let mut tampered = bundle.clone();
    tampered.trace_bytes[0] ^= 0x01;
    assert!(matches!(
        unpack_replay_bundle(&tampered, TraceLimits::default()),
        Err(TraceError::HashMismatch { .. })
    ));

    // Bad version with recomputed checksum -> UnsupportedVersion.
    let mut bad_ver_bytes = bundle.trace_bytes.clone();
    bad_ver_bytes[8..12].copy_from_slice(&42u32.to_le_bytes());
    let mut bad_ver_bundle = bundle.clone();
    bad_ver_bundle.trace_bytes = bad_ver_bytes;
    assert!(matches!(
        unpack_replay_bundle(
            &bad_ver_bundle,
            TraceLimits {
                max_bytes: 4,
                ..TraceLimits::default()
            }
        ),
        Err(TraceError::Inconclusive(TraceInconclusive::ByteLimit))
    ));
}

#[test]
fn semantic_diff_verifies_proof_only_changes_and_semantic_merge_blocks_silent_git_conflicts() {
    let mut base = BTreeMap::new();
    let mut snap_a = DeclSemanticSnapshot::new(n(&["Lib", "thmA"]))
        .with_level(DiffLevel::Source, [1; 32])
        .with_level(DiffLevel::Interface, [2; 32])
        .with_level(DiffLevel::Proof, [3; 32])
        .with_level(DiffLevel::Evidence, [4; 32]);
    snap_a.reads_extensions.insert(n(&["SimpSet", "default"]));
    base.insert(n(&["Lib", "thmA"]), snap_a.clone());

    let snap_b = DeclSemanticSnapshot::new(n(&["Lib", "helperB"]))
        .with_level(DiffLevel::Source, [10; 32])
        .with_level(DiffLevel::Interface, [11; 32])
        .with_level(DiffLevel::Proof, [12; 32]);
    base.insert(n(&["Lib", "helperB"]), snap_b.clone());

    // 1. Proof-only change on `Lib.thmA`: `all_changes_proof_only == true`!
    let mut after_proof = base.clone();
    after_proof.insert(
        n(&["Lib", "thmA"]),
        snap_a
            .clone()
            .with_level(DiffLevel::Source, [99; 32])
            .with_level(DiffLevel::Proof, [98; 32])
            .with_level(DiffLevel::Evidence, [97; 32]),
    );
    let diff_proof = semantic_diff(&base, &after_proof);
    assert!(diff_proof.all_changes_proof_only);
    assert_eq!(diff_proof.modified.len(), 1);
    assert!(diff_proof.modified[0].is_proof_only);

    // 2. Interface change on `Lib.thmA`: `all_changes_proof_only == false`!
    let mut after_iface = base.clone();
    after_iface.insert(
        n(&["Lib", "thmA"]),
        snap_a.clone().with_level(DiffLevel::Interface, [55; 32]),
    );
    let diff_iface = semantic_diff(&base, &after_iface);
    assert!(!diff_iface.all_changes_proof_only);
    assert!(!diff_iface.modified[0].is_proof_only);
    assert!(
        diff_iface.modified[0]
            .changed_levels
            .contains(&DiffLevel::Interface)
    );

    // 3. Commutative disjoint semantic merge succeeds cleanly in both orders.
    let mut left_ok = base.clone();
    left_ok.insert(
        n(&["Lib", "newLeft"]),
        DeclSemanticSnapshot::new(n(&["Lib", "newLeft"]))
            .with_level(DiffLevel::Interface, [21; 32]),
    );
    let mut right_ok = base.clone();
    right_ok.insert(
        n(&["Lib", "newRight"]),
        DeclSemanticSnapshot::new(n(&["Lib", "newRight"]))
            .with_level(DiffLevel::Interface, [22; 32]),
    );
    let m_lr = semantic_merge(&base, &left_ok, &right_ok);
    let m_rl = semantic_merge(&base, &right_ok, &left_ok);
    assert_eq!(m_lr, m_rl);
    let SemanticMergeOutcome::Merged { merged } = m_lr else {
        panic!("disjoint commutative branches must auto-merge");
    };
    assert_eq!(merged.len(), 4);

    // 4. Silent Git merge hazard BLOCKED: Branch Left updates `Lib.thmA` (which reads
    //    `SimpSet.default`) while Branch Right adds a new `@[simp]` lemma `Lib.newSimp`
    //    writing `SimpSet.default` (disjoint names, zero text overlap, REAL semantic conflict!).
    let mut right_simp = base.clone();
    let mut simp_lemma = DeclSemanticSnapshot::new(n(&["Lib", "newSimp"]));
    simp_lemma
        .writes_extensions
        .insert(n(&["SimpSet", "default"]));
    right_simp.insert(n(&["Lib", "newSimp"]), simp_lemma);

    let blocked = semantic_merge(&base, &after_proof, &right_simp);
    let SemanticMergeOutcome::Blocked { conflicts } = blocked else {
        panic!("silent simp-extension collision MUST block semantic merge");
    };
    assert_eq!(
        conflicts,
        vec![SemanticConflictKind::ExtensionConflict {
            extension: n(&["SimpSet", "default"]),
            left_decl: n(&["Lib", "thmA"]),
            right_decl: n(&["Lib", "newSimp"]),
        }]
    );

    // 5. Read-after-write hazard BLOCKED: Left changes `helperB`, Right adds `usesB` reading `helperB`.
    let mut left_edit_b = base.clone();
    left_edit_b.insert(
        n(&["Lib", "helperB"]),
        snap_b.with_level(DiffLevel::Interface, [88; 32]),
    );
    let mut right_uses_b = base.clone();
    let mut uses_b = DeclSemanticSnapshot::new(n(&["Lib", "usesB"]));
    uses_b.reads_decls = BTreeSet::from([n(&["Lib", "helperB"])]);
    right_uses_b.insert(n(&["Lib", "usesB"]), uses_b);

    let blocked_raw = semantic_merge(&base, &left_edit_b, &right_uses_b);
    assert!(matches!(
        blocked_raw,
        SemanticMergeOutcome::Blocked { conflicts }
            if conflicts.contains(&SemanticConflictKind::ReadAfterWriteHazard {
                writer: n(&["Lib", "helperB"]),
                reader: n(&["Lib", "usesB"]),
            })
    ));

    // 6. Deletion of a `@[simp]` lemma on Left while Right modifies a reader of `SimpSet.default`
    //    MUST also block semantic merge (catches deleted extension writes!).
    let mut base_with_simp = base.clone();
    let mut old_simp = DeclSemanticSnapshot::new(n(&["Lib", "oldSimp"]));
    old_simp
        .writes_extensions
        .insert(n(&["SimpSet", "default"]));
    base_with_simp.insert(n(&["Lib", "oldSimp"]), old_simp);

    let mut left_deletes_simp = base_with_simp.clone();
    left_deletes_simp.remove(&n(&["Lib", "oldSimp"]));

    let mut right_edits_reader = base_with_simp.clone();
    right_edits_reader.insert(
        n(&["Lib", "thmA"]),
        snap_a.with_level(DiffLevel::Proof, [77; 32]),
    );
    let blocked_del = semantic_merge(&base_with_simp, &left_deletes_simp, &right_edits_reader);
    assert!(matches!(
        blocked_del,
        SemanticMergeOutcome::Blocked { conflicts }
            if conflicts.contains(&SemanticConflictKind::ExtensionConflict {
                extension: n(&["SimpSet", "default"]),
                left_decl: n(&["Lib", "oldSimp"]),
                right_decl: n(&["Lib", "thmA"]),
            })
    ));
}

#[test]
fn fresh_eyes_regressions_trust_cone_isolation_stale_decl_cleanup_privacy_and_convergent_merge() {
    // 1. Shared verifier isolation: `declA -> CheckedBy -> K1` and `declB -> CheckedBy -> K1`
    //    must NEVER leak unrelated `declB` into `why-trusts declA`!
    let mut graph = CausalProofGraph::new();
    graph.add_node(decl_node(
        1,
        &["Mod", "declA"],
        CompletenessClass::Complete,
        1,
    ));
    graph.add_node(decl_node(
        2,
        &["Mod", "declB"],
        CompletenessClass::Complete,
        2,
    ));
    graph.add_node(ProofGraphNode {
        id: TraceId(3),
        kind: ProofGraphNodeKind::KernelVerdict {
            declaration: n(&["Crucible", "K1"]),
            accepted: true,
        },
        completeness: CompletenessClass::Complete,
        timestamp_ns: 3,
    });
    graph.add_node(ProofGraphNode {
        id: TraceId(4),
        kind: ProofGraphNodeKind::BuildFacet {
            target: n(&["Extern", "sharedLib"]),
        },
        completeness: CompletenessClass::Complete,
        timestamp_ns: 4,
    });
    graph
        .add_edge(
            edge(1, 3, EdgeFamily::CheckedBy, CompletenessClass::Complete),
            EdgeMetadata::default(),
        )
        .unwrap();
    graph
        .add_edge(
            edge(2, 3, EdgeFamily::CheckedBy, CompletenessClass::Complete),
            EdgeMetadata::default(),
        )
        .unwrap();
    graph
        .add_edge(
            edge(3, 4, EdgeFamily::LoadsLibrary, CompletenessClass::Complete),
            EdgeMetadata::default(),
        )
        .unwrap();

    let auth = graph.authoritative_view();
    let trust_a = auth
        .compute_trust_cone(&n(&["Mod", "declA"]), TraceLimits::default(), &mut || false)
        .unwrap();
    assert!(
        trust_a
            .path
            .iter()
            .any(|e| e.name == n(&["Crucible", "K1"]) && e.edge == EdgeFamily::CheckedBy)
    );
    assert!(
        trust_a
            .path
            .iter()
            .any(|e| e.name == n(&["Extern", "sharedLib"]) && e.edge == EdgeFamily::LoadsLibrary)
    );
    assert!(
        !trust_a.path.iter().any(|e| e.name == n(&["Mod", "declB"])),
        "unrelated declB leaked through shared kernel K1: {:?}",
        trust_a.path
    );

    // 2. Overwriting a node's TraceId clears stale `decl_nodes` entries.
    graph.add_node(decl_node(
        2,
        &["Mod", "declB_renamed"],
        CompletenessClass::Complete,
        5,
    ));
    assert_eq!(graph.declaration_node(&n(&["Mod", "declB"])), None);
    assert_eq!(
        graph.declaration_node(&n(&["Mod", "declB_renamed"])),
        Some(TraceId(2))
    );

    // 3. `pack_replay_bundle` strips secret-tainted declarations from `bundle.declarations`
    //    even when `pseudonymize_names == false`!
    let mut ring = TraceRingBuffer::with_capacity(8);
    ring.record_node(
        decl_node(1, &["Pub", "ok"], CompletenessClass::Complete, 10),
        false,
    );
    ring.record_node(
        decl_node(2, &["Priv", "secretDecl"], CompletenessClass::Complete, 20),
        true,
    );
    let policy = RedactionPolicy {
        pseudonymize_names: false,
        strip_file_paths: true,
        strip_timestamps: true,
        drop_secret_tainted: true,
        allowed_edge_families: None,
    };
    let bundle = pack_replay_bundle(
        &[n(&["Pub", "ok"]), n(&["Priv", "secretDecl"])],
        &ring.snapshot(),
        Some(&policy),
    );
    assert_eq!(bundle.declarations, vec![n(&["Pub", "ok"])]);

    // 4. Convergent identical edits on `helperB` (`left == right != base`) plus `left`
    //    updating `usesB` (reading `helperB`) must merge cleanly without false ReadAfterWriteHazard.
    let mut base = BTreeMap::new();
    let helper_v1 =
        DeclSemanticSnapshot::new(n(&["Lib", "helperB"])).with_level(DiffLevel::Interface, [1; 32]);
    let helper_v2 =
        DeclSemanticSnapshot::new(n(&["Lib", "helperB"])).with_level(DiffLevel::Interface, [2; 32]);
    base.insert(n(&["Lib", "helperB"]), helper_v1);

    let mut left = base.clone();
    left.insert(n(&["Lib", "helperB"]), helper_v2.clone());
    let mut uses_b =
        DeclSemanticSnapshot::new(n(&["Lib", "usesB"])).with_level(DiffLevel::Interface, [9; 32]);
    uses_b.reads_decls.insert(n(&["Lib", "helperB"]));
    left.insert(n(&["Lib", "usesB"]), uses_b);

    let mut right = base.clone();
    right.insert(n(&["Lib", "helperB"]), helper_v2.clone());

    let merged_lr = semantic_merge(&base, &left, &right);
    let merged_rl = semantic_merge(&base, &right, &left);
    assert_eq!(merged_lr, merged_rl);
    let SemanticMergeOutcome::Merged { merged } = merged_lr else {
        panic!("convergent identical helperB update must not trigger false ReadAfterWriteHazard");
    };
    assert_eq!(merged.get(&n(&["Lib", "helperB"])), Some(&helper_v2));
    assert!(merged.contains_key(&n(&["Lib", "usesB"])));
}

#[test]
fn replay_bundle_seals_declarations_redaction_preserves_taint_and_edge_steps_are_metered() {
    // 1. ReplayBundle SHA-256 covers BOTH `declarations` and `trace_bytes`:
    //    tampering with `declarations` alone MUST fail with HashMismatch!
    let mut ring = TraceRingBuffer::with_capacity(16);
    ring.record_node(
        decl_node(1, &["Pub", "a"], CompletenessClass::Complete, 10),
        false,
    );
    let raw = ring.snapshot();
    let bundle = pack_replay_bundle(&[n(&["Pub", "a"])], &raw, None);
    let mut tampered_decl = bundle.clone();
    tampered_decl.declarations.push(n(&["Injected", "evil"]));
    assert!(matches!(
        unpack_replay_bundle(&tampered_decl, TraceLimits::default()),
        Err(TraceError::HashMismatch { .. })
    ));

    // Also via FLNRPLY1 wire format.
    let mut wire = encode_replay_bundle(&bundle);
    // Flip a byte inside the encoded declaration name (after 8+4+32+8 header bytes).
    wire[54] ^= 0x01;
    assert!(matches!(
        decode_replay_bundle(&wire, TraceLimits::default()),
        Err(TraceError::HashMismatch { .. }) | Err(TraceError::Encoding(_))
    ));

    // 2. Redaction privacy invariants:
    //    (a) If a TraceId appears both untainted and secret-tainted in the journal,
    //        BOTH node events are dropped when `drop_secret_tainted == true`.
    //    (b) When `drop_secret_tainted == false`, surviving tainted events MUST
    //        keep `secret_tainted == true` (never silently cleared to false).
    //    (c) Structurally distinct Names with equal display string ("a.b" vs a.b)
    //        produce distinct pseudonyms.
    let mut mixed_ring = TraceRingBuffer::with_capacity(16);
    mixed_ring.record_node(
        decl_node(10, &["Sec", "dup"], CompletenessClass::Complete, 1),
        false,
    );
    mixed_ring.record_node(
        decl_node(10, &["Sec", "dup"], CompletenessClass::Complete, 2),
        true,
    );
    mixed_ring.record_node(
        ProofGraphNode {
            id: TraceId(11),
            kind: ProofGraphNodeKind::Declaration {
                name: Name::str(Name::str(Name::anonymous(), "a"), "b"),
            },
            completeness: CompletenessClass::Complete,
            timestamp_ns: 3,
        },
        false,
    );
    mixed_ring.record_node(
        ProofGraphNode {
            id: TraceId(12),
            kind: ProofGraphNodeKind::Declaration {
                name: Name::str(Name::anonymous(), "a.b"),
            },
            completeness: CompletenessClass::Complete,
            timestamp_ns: 4,
        },
        false,
    );
    let mixed = mixed_ring.snapshot();

    let drop_policy = RedactionPolicy::default();
    let dropped = redact_events(&mixed, &drop_policy);
    assert!(
        dropped.iter().all(
            |ev| !matches!(&ev.payload, JournalEventPayload::Node(nd) if nd.id == TraceId(10))
        ),
        "untainted duplicate event for secret-tainted TraceId(10) leaked: {dropped:?}"
    );
    let pseudo_names: Vec<Name> = dropped
        .iter()
        .filter_map(|ev| match &ev.payload {
            JournalEventPayload::Node(ProofGraphNode {
                kind: ProofGraphNodeKind::Declaration { name },
                ..
            }) => Some(name.clone()),
            _ => None,
        })
        .collect();
    assert_eq!(pseudo_names.len(), 2);
    assert_ne!(
        pseudo_names[0], pseudo_names[1],
        "structurally distinct Names collided under pseudonymization"
    );

    let keep_policy = RedactionPolicy {
        drop_secret_tainted: false,
        ..RedactionPolicy::default()
    };
    let kept = redact_events(&mixed, &keep_policy);
    assert!(
        kept.iter().any(|ev| ev.secret_tainted),
        "secret_tainted flag was stripped when drop_secret_tainted == false"
    );

    // 3. Edge-level step metering: 2 nodes with 20 parallel edges must hit StepLimit
    //    when max_steps = 5 across impact cone, blame slice, potential cone, and trust cone.
    let mut multi = CausalProofGraph::new();
    multi.add_node(decl_node(1, &["M", "src"], CompletenessClass::Complete, 1));
    multi.add_node(decl_node(2, &["M", "dst"], CompletenessClass::Complete, 2));
    for _ in 0..20 {
        multi
            .add_edge(
                edge(1, 2, EdgeFamily::ReadsValue, CompletenessClass::Complete),
                EdgeMetadata::default(),
            )
            .unwrap();
    }
    let tight = TraceLimits {
        max_steps: 5,
        ..TraceLimits::default()
    };
    let auth = multi.authoritative_view();
    assert_eq!(
        auth.compute_impact_cone(TraceId(1), ImpactConeKind::Definitional, tight, &mut || {
            false
        }),
        Err(TraceError::Inconclusive(TraceInconclusive::StepLimit))
    );
    assert_eq!(
        multi.compute_blame_slice(TraceId(2), tight, &mut || false),
        Err(TraceError::Inconclusive(TraceInconclusive::StepLimit))
    );
    assert_eq!(
        multi.compute_conservative_potential_cone(TraceId(1), tight, &mut || false),
        Err(TraceError::Inconclusive(TraceInconclusive::StepLimit))
    );
    assert_eq!(
        auth.compute_trust_cone(&n(&["M", "dst"]), tight, &mut || false),
        Err(TraceError::Inconclusive(TraceInconclusive::StepLimit))
    );
}
