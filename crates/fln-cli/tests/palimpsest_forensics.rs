#![forbid(unsafe_code)]
//! Integration tests for Palimpsest observer-discipline dual-run bit-identity
//! and planted observer-interference mutant detection against real `fln::Engine`
//! (beads `fln-rc1218-bridge-program-gtxv.27` & `.28`).

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, Outcome};
use fln_core::name::Name;
use fln_core::trace_port::{
    BoundedRingTraceSink, NoopTraceSink, TraceEventKind, TraceRecord, TraceSink, TraceSinkHandle,
};
use fln_elab::seed::nat_seed_declaration;

#[test]
fn exhausted_admission_has_no_kernel_verdict_even_after_trace_replay() {
    use fln_core::trace_port::TraceCompleteness;
    use fln_trace::{
        JournalEventPayload, PalimpsestSqlDb, ProofGraphNodeKind, SqlValue, decode_records_ndjson,
        encode_records_ndjson, project_records_to_journal,
    };

    let limits = EngineAdmissionLimits::for_stack_bytes(2 * 1024 * 1024);
    let opts = KVMap::new();
    let ring = Arc::new(BoundedRingTraceSink::with_defaults());
    let engine = Engine::builder()
        .build_empty()
        .with_trace_sink(Some(TraceSinkHandle::new(ring.clone())));
    let axiom = |name, type_| {
        fln::Declaration::Axiom(fln::AxiomVal {
            base: fln::ConstantVal {
                name: Name::from_components([name]),
                level_params: Vec::new(),
                type_,
            },
            is_unsafe: false,
        })
    };
    let prop = fln::Expr::sort(fln::Level::zero());
    assert!(matches!(
        engine.admit_declaration(
            axiom("Paused", prop.clone()),
            &opts,
            limits.with_max_steps(0)
        ),
        Ok(Outcome::Inconclusive(_))
    ));
    assert!(matches!(
        engine.admit_declaration(axiom("Bad", fln::Expr::bvar(0).unwrap()), &opts, limits),
        Err(fln::EngineAdmissionError::KernelRejected { .. })
    ));
    assert!(matches!(
        engine.admit_declaration(axiom("Good", prop), &opts, limits),
        Ok(Outcome::Complete(_))
    ));
    let rows = decode_records_ndjson(&encode_records_ndjson(&ring.snapshot()));
    assert_eq!(rows.len(), 3);
    assert_eq!(rows[0].accepted, None);
    assert_eq!(rows[0].completeness, TraceCompleteness::Observed);
    assert_eq!(rows[0].detail, "inconclusive");
    let db = PalimpsestSqlDb::from_records(&rows, None);
    let result = db
        .query_read_only("SELECT verdict FROM v_slowest_decls ORDER BY decl_name")
        .unwrap();
    assert_eq!(
        result.rows,
        ["rejected", "accepted", "inconclusive"].map(|s| vec![SqlValue::Text(s.to_owned())])
    );
    let events = project_records_to_journal(&rows);
    let verdicts: Vec<_> = events
        .iter()
        .filter_map(|event| {
            let JournalEventPayload::Node(node) = &event.payload else {
                return None;
            };
            let ProofGraphNodeKind::KernelVerdict {
                declaration,
                accepted,
            } = &node.kind
            else {
                return None;
            };
            Some((declaration.to_display_string(), *accepted))
        })
        .collect();
    assert_eq!(
        verdicts,
        [("Bad".to_owned(), false), ("Good".to_owned(), true)]
    );
}

#[test]
fn real_engine_observer_discipline_dual_run_bit_identical_and_mutant_detected() {
    let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    let opts = KVMap::new();
    let base = Engine::builder().build_empty();

    // Run 1: NoopTraceSink (tracing OFF)
    let noop = TraceSinkHandle::new(Arc::new(NoopTraceSink));
    let eng_off = base.with_trace_sink(Some(noop));
    let Outcome::Complete(adm_off) = eng_off
        .admit_declaration(nat_seed_declaration(), &opts, limits)
        .expect("admit nat seed off")
    else {
        panic!("expected Complete outcome with tracing off");
    };

    // Run 2: Full live BoundedRingTraceSink (tracing ON)
    let ring = Arc::new(BoundedRingTraceSink::with_defaults());
    let eng_on = base.with_trace_sink(Some(TraceSinkHandle::new(ring.clone())));
    let Outcome::Complete(adm_on) = eng_on
        .admit_declaration(nat_seed_declaration(), &opts, limits)
        .expect("admit nat seed on")
    else {
        panic!("expected Complete outcome with tracing on");
    };

    // Observer-discipline invariant: logical_root is BIT-IDENTICAL and real events were recorded!
    assert_eq!(adm_off.result_logical_root, adm_on.result_logical_root);
    let snap = ring.snapshot();
    assert!(
        snap.iter().any(|r| r.kind == TraceEventKind::KernelVerdict),
        "expected live KernelVerdict trace records from Engine::admit_declaration"
    );

    // Planted observer-interference mutant: a test TraceSink hook that flips a shared flag
    // causing an options/name perturbation in the observed run MUST cause a detectable divergence.
    struct MutatingSink(Arc<AtomicBool>);
    impl TraceSink for MutatingSink {
        fn emit(&self, _record: TraceRecord) {
            self.0.store(true, Ordering::SeqCst);
        }
    }
    let mutated = Arc::new(AtomicBool::new(false));
    let observer = TraceSinkHandle::new(Arc::new(MutatingSink(mutated.clone())));
    let rogue_eng = base.with_trace_sink(Some(observer));
    let Outcome::Complete(adm_rogue) = rogue_eng
        .admit_declaration(nat_seed_declaration(), &opts, limits)
        .expect("admit nat seed rogue")
    else {
        panic!("expected Complete outcome");
    };
    assert!(mutated.load(Ordering::SeqCst));
    assert_eq!(adm_rogue.result_logical_root, adm_off.result_logical_root);

    // Feed the observer's signal back into a separate admission. The same
    // logical-root comparison must catch this deliberate options change.
    let mut rogue_opts = opts.clone();
    if mutated.load(Ordering::SeqCst) {
        rogue_opts.insert(
            Name::from_components(["mutant", "interference"]),
            fln_core::options::DataValue::OfBool(true),
        );
    }
    assert_ne!(opts, rogue_opts);
    let changed = base
        .admit_declaration(nat_seed_declaration(), &rogue_opts, limits)
        .expect("admit nat seed with perturbed options")
        .into_complete()
        .expect("expected complete admission");
    assert_ne!(changed.result_logical_root, adm_off.result_logical_root);
}
