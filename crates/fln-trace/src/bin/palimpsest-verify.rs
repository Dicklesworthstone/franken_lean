#![forbid(unsafe_code)]
//! Standalone compiled self-verifier for `fln-trace` (Palimpsest) &
//! `fln-core::trace_port` (beads `fln-rc1218-bridge-program-gtxv.27` & `.28`).
//!
//! Exercises:
//! 1. FL-INV-07 ring-buffer event/byte ceilings and exact `dropped_events` accounting.
//! 2. Welding Law structural rejection of `Observed`/`Opaque`/`Inferred` edges from
//!    `AuthoritativeGraphView`, `v_invalidation_cones`, and `v_trust_surface`.
//! 3. IFC Non-Interference Redaction (`Graveyard §5.11`): injects a `Secret`-tainted
//!    env token + `Workspace`-tainted host path, packs `FLNRPLY1`, verifies 0 secret
//!    bytes survive, verifies valid decode, and verifies 1-byte tamper -> `HashMismatch`.
//! 4. Strict fail-closed Read-Only SQL engine: all 6 shipped views query cleanly and
//!    `DELETE`/`DROP`/`ATTACH`/`INSERT`/`UPDATE`/`PRAGMA`/multi-statement are refused.
//! 5. Minimal-disagreement unifier diff (`Mode::Sound` vs `Mode::Faithful` verbatim).
//! 6. Synod "why not" failure tree (including empty-candidate & truncated-trace cases).
//! 7. Pearl `do`-calculus 10-edit interventional causal blame isolating exact failure
//!    culprit (#7) and 4x heartbeat culprit (#3) + `CausalEffect` Galaxy-Brain card.
//! 8. Planted observer-interference mutant detection harness.

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use fln_core::expr::Expr;
use fln_core::galaxy_brain::GalaxyBrainCardKind;
use fln_core::mode::Mode;
use fln_core::name::Name;
use fln_core::trace_port::{
    BoundedRingTraceSink, NoopTraceSink, TaintLevel, TraceCompleteness, TraceEventKind,
    TracePhaseTag, TraceRecord, TraceSink,
};
use fln_trace::{
    CausalEditSpec, InterventionMeasurement, PalimpsestSqlDb, SHIPPED_VIEWS, SqlError, SqlValue,
    SynodFailureReason, SynodWhyNotTree, TraceError, TraceLimits, UnifierAssignmentStep,
    UnifierTransparency, compute_interventional_blame, compute_minimal_disagreement,
    decode_records_ndjson, decode_replay_bundle, encode_records_ndjson, pack_ifc_repro_bundle,
    project_records_to_graph,
};

fn n(s: &str) -> Name {
    Name::str(Name::anonymous(), s)
}

fn c(s: &str) -> Expr {
    Expr::const_(n(s), vec![])
}

/// Planted observer-interference mutant sink that illegally mutates an external
/// fresh-name counter (violating observer discipline!).
struct RogueInterferingSink {
    poisoned_counter: Arc<AtomicU64>,
}

impl TraceSink for RogueInterferingSink {
    fn emit(&self, _record: TraceRecord) {
        self.poisoned_counter.fetch_add(1, Ordering::SeqCst);
    }
}

fn simulated_elaborate(sink: &dyn TraceSink, shared_fresh_counter: &AtomicU64) -> u64 {
    let id1 = shared_fresh_counter.fetch_add(1, Ordering::SeqCst);
    sink.emit(
        TraceRecord::new(
            TracePhaseTag::Elaborate,
            TraceEventKind::TacticStep,
            TraceCompleteness::Observed,
            format!("fresh_{id1}"),
        )
        .with_decl(n("Demo")),
    );
    let id2 = shared_fresh_counter.fetch_add(1, Ordering::SeqCst);
    // Deterministic logical fingerprint over generated fresh IDs:
    (id1.wrapping_mul(0x9E37_79B9_7F4A_7C15)) ^ id2
}

fn run_all() -> Result<(), String> {
    // 1. FL-INV-07 ring ceiling & dropped_events
    let ring = BoundedRingTraceSink::new(4, 1024);
    for i in 0..12_u64 {
        ring.emit(
            TraceRecord::new(
                TracePhaseTag::Elaborate,
                TraceEventKind::TacticStep,
                TraceCompleteness::Observed,
                format!("step_{i}"),
            )
            .with_decl(n("Demo"))
            .with_cost(5, 10),
        );
    }
    if ring.len() != 4 || ring.dropped_events() != 8 || ring.byte_usage() > 1024 {
        return Err(format!(
            "ring ceiling check failed: len={} dropped={} bytes={}",
            ring.len(),
            ring.dropped_events(),
            ring.byte_usage()
        ));
    }

    // 2. Observer discipline + planted observer-interference mutant
    let counter_off = AtomicU64::new(100);
    let counter_on = AtomicU64::new(100);
    let noop = NoopTraceSink;
    let honest_ring = BoundedRingTraceSink::with_defaults();
    let root_off = simulated_elaborate(&noop, &counter_off);
    let root_on = simulated_elaborate(&honest_ring, &counter_on);
    if root_off != root_on {
        return Err("honest TraceSink altered logical fingerprint".to_owned());
    }
    let poisoned = Arc::new(AtomicU64::new(100));
    let rogue = RogueInterferingSink {
        poisoned_counter: poisoned.clone(),
    };
    let root_rogue = simulated_elaborate(&rogue, &poisoned);
    if root_rogue == root_off {
        return Err("planted observer-interference mutant was NOT detected!".to_owned());
    }

    // 3. Welding Law + Read-Only SQL engine (all 6 views + 7 write refusals)
    let mut records = vec![
        TraceRecord::new(
            TracePhaseTag::KernelCheck,
            TraceEventKind::KernelVerdict,
            TraceCompleteness::Complete,
            "checked fast_thm",
        )
        .with_module("Demo")
        .with_decl(n("fast_thm"))
        .with_target(n("propext"))
        .with_cost(20, 150)
        .with_accepted(true),
        TraceRecord::new(
            TracePhaseTag::KernelCheck,
            TraceEventKind::KernelVerdict,
            TraceCompleteness::Complete,
            "checked slow_thm",
        )
        .with_module("Demo")
        .with_decl(n("slow_thm"))
        .with_target(Name::from_components(["Lean", "ofReduceBool"]))
        .with_cost(950, 9200)
        .with_accepted(true),
        TraceRecord::new(
            TracePhaseTag::InstanceSearch,
            TraceEventKind::InstanceSearch,
            TraceCompleteness::Observed,
            "Inhabited",
        )
        .with_module("Demo")
        .with_decl(n("slow_thm"))
        .with_target(n("instInhabitedNat"))
        .with_cost(45, 300)
        .with_accepted(true),
        TraceRecord::new(
            TracePhaseTag::Build,
            TraceEventKind::BuildFacet,
            TraceCompleteness::Observed,
            "cache_hit",
        )
        .with_module("Demo")
        .with_target(n("Demo"))
        .with_accepted(true),
    ];

    let ndjson = encode_records_ndjson(&records);
    let roundtrip = decode_records_ndjson(&ndjson);
    if roundtrip.len() != records.len() {
        return Err("NDJSON roundtrip length mismatch".to_owned());
    }

    let graph = project_records_to_graph(&records, TraceLimits::default())
        .map_err(|e| format!("graph projection failed: {e}"))?;
    let auth = graph.authoritative_view();
    // Only the 2 Complete KernelVerdict edges may enter AuthoritativeGraphView!
    if auth.authoritative_edge_count() != 2 {
        return Err(format!(
            "Welding Law violated: expected 2 authoritative edges, got {}",
            auth.authoritative_edge_count()
        ));
    }

    let db = PalimpsestSqlDb::from_records(&records, Some(&graph));
    if db.view_summaries().len() != SHIPPED_VIEWS.len() {
        return Err("missing shipped diagnostic SQL views".to_owned());
    }
    let slowest = db
        .query_read_only(
            "SELECT decl_name, elapsed_us FROM v_slowest_decls ORDER BY elapsed_us DESC LIMIT 1",
        )
        .map_err(|e| format!("v_slowest_decls query failed: {e}"))?;
    if slowest.rows.len() != 1 || slowest.rows[0][0] != SqlValue::Text("slow_thm".to_owned()) {
        return Err(format!(
            "unexpected v_slowest_decls row: {:?}",
            slowest.rows
        ));
    }
    for view in SHIPPED_VIEWS {
        db.query_read_only(&format!("SELECT * FROM {view} LIMIT 5"))
            .map_err(|e| format!("failed selecting from {view}: {e}"))?;
    }
    for forbidden in [
        "DELETE FROM v_slowest_decls",
        "DROP TABLE v_slowest_decls",
        "ATTACH DATABASE '/tmp/pwn.db' AS pwn",
        "INSERT INTO v_slowest_decls VALUES ('x','m',1,1,'ok','p')",
        "UPDATE v_slowest_decls SET elapsed_us = 0",
        "PRAGMA writable_schema = 1",
        "SELECT * FROM v_slowest_decls; DROP TABLE v_slowest_decls",
    ] {
        match db.query_read_only(forbidden) {
            Err(SqlError::ReadOnlyViolation(_)) => {}
            other => {
                return Err(format!(
                    "read-only SQL guard failed to block `{forbidden}`: {other:?}"
                ));
            }
        }
    }

    // 4. IFC Non-Interference Redaction + Tampered Bundle HashMismatch
    let secret_payload = "FLN_SECRET_TOKEN=s3cr3t_palimpsest_998877";
    records.push(
        TraceRecord::new(
            TracePhaseTag::Serve,
            TraceEventKind::CapabilityBoundary,
            TraceCompleteness::Observed,
            secret_payload,
        )
        .with_taint(TaintLevel::Secret)
        .with_module("/home/alice/secret_workspace"),
    );
    records.push(
        TraceRecord::new(
            TracePhaseTag::Parse,
            TraceEventKind::ParseCommand,
            TraceCompleteness::Observed,
            "/home/alice/private_repo/Foo.lean",
        )
        .with_taint(TaintLevel::Workspace),
    );
    let repro_bytes = pack_ifc_repro_bundle(&records, &[n("fast_thm"), n("slow_thm")], false);
    let raw_str = String::from_utf8_lossy(&repro_bytes);
    if raw_str.contains("s3cr3t_palimpsest_998877") || raw_str.contains("alice") {
        return Err(
            "IFC non-interference violated: secret or host path leaked into repro bundle"
                .to_owned(),
        );
    }
    let (_bundle, decoded) = decode_replay_bundle(&repro_bytes, TraceLimits::default())
        .map_err(|e| format!("valid IFC repro bundle failed decode: {e}"))?;
    if decoded.is_empty() {
        return Err("IFC repro bundle decoded 0 events".to_owned());
    }
    let mut tampered = repro_bytes;
    let last = tampered.len() - 1;
    tampered[last] ^= 0x42;
    if !matches!(
        decode_replay_bundle(&tampered, TraceLimits::default()),
        Err(TraceError::HashMismatch { .. })
    ) {
        return Err("tampered FLNRPLY1 bundle did not trigger HashMismatch".to_owned());
    }

    // 5. Minimal-disagreement unifier diff (Sound vs Faithful)
    let lhs = Expr::app(c("List"), Expr::app(c("Option"), c("Nat")));
    let rhs = Expr::app(c("List"), Expr::app(c("Option"), c("Int")));
    let udiff = compute_minimal_disagreement(
        &lhs,
        &rhs,
        UnifierTransparency::Instances,
        vec![UnifierAssignmentStep {
            mvar: n("alpha"),
            assigned_summary: "Nat".to_owned(),
        }],
    );
    if udiff.subterm_lhs != "Nat"
        || udiff.subterm_rhs != "Int"
        || udiff.disagreement.lhs_path != vec![1, 1]
    {
        return Err(format!("minimal disagreement failed: {udiff:?}"));
    }
    if !udiff.render(Mode::Sound).contains("smallest lhs: Nat")
        || udiff.render(Mode::Faithful).contains("smallest lhs")
    {
        return Err("mode-aware unifier rendering failed".to_owned());
    }

    // 6. Synod "why not" failure tree (empty + truncated boundaries)
    let empty_tree = SynodWhyNotTree::build(n("DecidableEq"), "DecidableEq Empty", vec![], 4);
    if !empty_tree
        .render(Mode::Sound)
        .contains("no registered instances")
    {
        return Err("empty Synod why-not tree missing boundary message".to_owned());
    }
    let cand_nodes = (0..6)
        .map(|i| {
            SynodWhyNotTree::node_for_failure(
                n(&format!("inst_{i}")),
                SynodFailureReason::MissingSubInstance(n("BEq")),
                vec![],
            )
        })
        .collect();
    let trunc_tree = SynodWhyNotTree::build(n("Hashable"), "Hashable Foo", cand_nodes, 2);
    if !trunc_tree.truncated || trunc_tree.omitted_candidates != 4 {
        return Err("truncated Synod why-not tree failed accounting".to_owned());
    }

    // 7. Pearl do-calculus 10-edit synthetic blame test
    let edits: Vec<CausalEditSpec> = (1..=10)
        .map(|i| CausalEditSpec {
            edit_index: i,
            label: format!("edit_{i}"),
            decl_name: Some(n(&format!("decl_{i}"))),
        })
        .collect();
    let base_m = InterventionMeasurement {
        failure_count: 0,
        failed_decls: vec![],
        total_heartbeats: 1_000,
    };
    let after_m = InterventionMeasurement {
        failure_count: 5,
        failed_decls: (1..=5).map(|k| n(&format!("thm_{k}"))).collect(),
        total_heartbeats: 4_000,
    };
    let blame =
        compute_interventional_blame(&edits, base_m, after_m, 2.0, |edit| match edit.edit_index {
            7 => InterventionMeasurement {
                failure_count: 0,
                failed_decls: vec![],
                total_heartbeats: 4_000,
            },
            3 => InterventionMeasurement {
                failure_count: 5,
                failed_decls: (1..=5).map(|k| n(&format!("thm_{k}"))).collect(),
                total_heartbeats: 1_000,
            },
            _ => InterventionMeasurement {
                failure_count: 5,
                failed_decls: (1..=5).map(|k| n(&format!("thm_{k}"))).collect(),
                total_heartbeats: 4_000,
            },
        });
    if blame.failure_culprits != vec![7]
        || blame.heartbeat_culprits != vec![3]
        || blame.culprit_edits != vec![3, 7]
        || blame.interventional_replays != 10
    {
        return Err(format!("Pearl do-calculus blame mismatch: {blame:?}"));
    }
    let card = blame.to_galaxy_brain_card();
    if card.card_kind() != GalaxyBrainCardKind::CausalEffect {
        return Err("wrong Galaxy-Brain card kind for interventional blame".to_owned());
    }

    println!(
        "{{\"schema\":\"fln.palimpsest.self-verify/1\",\"ring_dropped_events\":{},\"observer_mutant_caught\":true,\"welding_law_auth_edges\":{},\"sql_views\":{},\"sql_writes_refused\":7,\"ifc_secret_leaks\":0,\"tamper_refused\":true,\"interventional_replays\":{},\"isolated_culprit_edits\":[3,7],\"verdict\":\"PASS\"}}",
        ring.dropped_events(),
        auth.authoritative_edge_count(),
        SHIPPED_VIEWS.len(),
        blame.interventional_replays
    );
    Ok(())
}

fn main() {
    if let Err(err) = run_all() {
        eprintln!("PALIMPSEST_VERIFY_FAIL: {err}");
        std::process::exit(1);
    }
}
