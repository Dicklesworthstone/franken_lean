//! Compiled zero-mock verification binary for `native_decide` Tier-1 Replay
//! Receipts and Tier-2 Trace-Guided Kernel Replay discharging `Lean.ofReduceBool`
//! over real pinned `v4.36.0` `Init.Prelude.olean` + user Lean definitions
//! (beads `gtxv.37` & `gtxv.38`).

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

use fln::native_decide_replay::{
    ExecutionTraceWitness, Tier2ReplayError, TraceStep, discharge_native_decide_tier2,
};
use fln::{
    EngineAdmissionLimits, EngineBuilder, KVMap, OleanCheckLimits, Outcome, SourceCheckLimits,
};
use fln_core::expr::{Expr, Literal, NatLit};
use fln_core::mode::Mode;
use fln_core::name::Name;
use fln_kernel::verdict::Budget;

const STACK_BYTES: usize = 64 * 1024 * 1024;

fn n(s: &str) -> Name {
    Name::from_components(s.split('.'))
}

fn nat(v: u64) -> Expr {
    Expr::lit(Literal::Nat(NatLit::from_u64(v)))
}

fn app2(f: &str, a: Expr, b: Expr) -> Expr {
    Expr::app(Expr::app(Expr::const_(n(f), vec![]), a), b)
}

fn app1(f: &str, a: Expr) -> Expr {
    Expr::app(Expr::const_(n(f), vec![]), a)
}

fn run_verification() -> Result<String, String> {
    let t0 = Instant::now();
    let prelude_path = PathBuf::from(
        "/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.36.0/lib/lean/Init/Prelude.olean",
    );
    let pub_bytes = fs::read(&prelude_path).map_err(|e| format!("read Prelude: {e}"))?;
    let srv_bytes = fs::read(prelude_path.with_extension("olean.server")).ok();
    let priv_bytes = fs::read(prelude_path.with_extension("olean.private")).ok();
    let total = pub_bytes.len()
        + srv_bytes.as_ref().map_or(0, Vec::len)
        + priv_bytes.as_ref().map_or(0, Vec::len)
        + 1024;

    let budget = Budget::for_stack_bytes(STACK_BYTES);
    let base_engine = EngineBuilder::new().build_empty();
    let prelude_engine = match base_engine
        .check_olean_artifact_parts(
            &pub_bytes,
            srv_bytes.as_deref(),
            priv_bytes.as_deref(),
            &KVMap::new(),
            OleanCheckLimits::new(total, budget),
        )
        .map_err(|e| format!("admit Prelude: {e:?}"))?
    {
        Outcome::Complete(c) => c.engine,
        other => return Err(format!("Prelude non-complete: {other:?}")),
    };

    // Admit real user definitions via live fln-elab + K1 + fln-checker!
    let user_src = b"def ndDouble (n : Nat) : Nat := n * 2\ndef ndInc2 (n : Nat) : Nat := n + 2\ndef ndAnswer : Nat := 6 * 7\n";
    let user_engine = match prelude_engine
        .check_source_files(
            &[user_src],
            &KVMap::new(),
            SourceCheckLimits::new(EngineAdmissionLimits::new(budget)),
        )
        .map_err(|e| format!("check_source_files: {e:?}"))?
    {
        Outcome::Complete(c) => c.engine,
        other => return Err(format!("user defs non-complete: {other:?}")),
    };

    let mut env = user_engine.environment().clone();

    // 20 diverse positive closed decidable propositions discharged via Tier-2 kernel replay!
    let mut positive_cases: Vec<(String, Expr, Vec<TraceStep>)> = Vec::new();
    for i in 0..10u64 {
        let lhs = app2("Nat.add", nat(i + 3), nat(i * 2 + 1));
        let rhs = nat(3 * i + 4);
        positive_cases.push((
            format!("NativeDecide.add_eq_{i}"),
            app2("Nat.beq", lhs, rhs),
            vec![
                TraceStep::NatPrimOp {
                    op: "Nat.add".to_owned(),
                },
                TraceStep::NatPrimOp {
                    op: "Nat.beq".to_owned(),
                },
                TraceStep::FinalBool { value: true },
            ],
        ));
    }
    for i in 0..5u64 {
        let lhs = app1("ndDouble", nat(i + 4));
        let rhs = nat((i + 4) * 2);
        positive_cases.push((
            format!("NativeDecide.double_eq_{i}"),
            app2("Nat.beq", lhs, rhs),
            vec![
                TraceStep::DeltaUnfold {
                    name: n("ndDouble"),
                },
                TraceStep::NatPrimOp {
                    op: "Nat.mul".to_owned(),
                },
                TraceStep::NatPrimOp {
                    op: "Nat.beq".to_owned(),
                },
                TraceStep::FinalBool { value: true },
            ],
        ));
    }
    for i in 0..5u64 {
        let lhs = app1("ndInc2", nat(i * 5));
        let rhs = nat(i * 5 + 2);
        let cond = app2(
            "Bool.and",
            app2("Nat.beq", lhs, rhs),
            app2("Nat.beq", Expr::const_(n("ndAnswer"), vec![]), nat(42)),
        );
        positive_cases.push((
            format!("NativeDecide.compound_bool_{i}"),
            cond,
            vec![
                TraceStep::DeltaUnfold { name: n("ndInc2") },
                TraceStep::DeltaUnfold {
                    name: n("ndAnswer"),
                },
                TraceStep::BoolPrimOp {
                    op: "Bool.and".to_owned(),
                },
                TraceStep::FinalBool { value: true },
            ],
        ));
    }

    let mut discharged_count = 0usize;
    let mut zero_of_reduce_bool = true;
    let mut zero_axioms_count = 0usize;
    let mut tier1_integrity_count = 0usize;

    for (name_s, expr, steps) in positive_cases {
        let witness = ExecutionTraceWitness::build(steps, true);
        let cert = discharge_native_decide_tier2(
            &env,
            n(&name_s),
            expr,
            &witness,
            Mode::Sound,
            "release",
            budget,
        )
        .map_err(|e| format!("positive case {name_s} failed: {e:?}"))?;
        if cert.kernel_admitted {
            discharged_count += 1;
        }
        if cert.uses_of_reduce_bool {
            zero_of_reduce_bool = false;
        }
        if cert.transitive_axioms.is_empty() {
            zero_axioms_count += 1;
        }
        if cert.tier1_receipt.verify_integrity() {
            tier1_integrity_count += 1;
        }
        env = cert.published_env;
    }

    // Negative Control 1: Mutated execution trace claiming `2 + 2 == 5` is `true` -> MUST BE REJECTED by Crucible K1!
    let forged_arith = app2("Nat.beq", app2("Nat.add", nat(2), nat(2)), nat(5));
    let forged_witness = ExecutionTraceWitness::build(
        vec![
            TraceStep::NatPrimOp {
                op: "Nat.add".to_owned(),
            },
            TraceStep::FinalBool { value: true },
        ],
        true,
    );
    let neg1_rejected = matches!(
        discharge_native_decide_tier2(
            &env,
            n("NativeDecide.forged_2_plus_2_eq_5"),
            forged_arith,
            &forged_witness,
            Mode::Sound,
            "release",
            budget,
        ),
        Err(Tier2ReplayError::KernelRejectedMutatedTrace { .. })
    );

    // Negative Control 2: Mutated execution trace claiming `ndDouble 6 == 13` -> MUST BE REJECTED by Crucible K1!
    let forged_delta = app2("Nat.beq", app1("ndDouble", nat(6)), nat(13));
    let neg2_rejected = matches!(
        discharge_native_decide_tier2(
            &env,
            n("NativeDecide.forged_double_6_eq_13"),
            forged_delta,
            &forged_witness,
            Mode::Sound,
            "release",
            budget,
        ),
        Err(Tier2ReplayError::KernelRejectedMutatedTrace { .. })
    );

    // Negative Control 3: 1-byte tampered witness digest -> MUST BE REJECTED (`TamperedWitness`)!
    let mut tampered =
        ExecutionTraceWitness::build(vec![TraceStep::FinalBool { value: true }], true);
    tampered.witness_digest.0[0] ^= 0x01;
    let neg3_rejected = matches!(
        discharge_native_decide_tier2(
            &env,
            n("NativeDecide.tampered_witness"),
            Expr::const_(n("Bool.true"), vec![]),
            &tampered,
            Mode::Sound,
            "release",
            budget,
        ),
        Err(Tier2ReplayError::TamperedWitness)
    );

    // Negative Control 4: 1-byte tampered Tier-1 receipt fails `verify_integrity()`!
    let mut sample_cert = discharge_native_decide_tier2(
        &env,
        n("NativeDecide.receipt_tamper_probe"),
        Expr::const_(n("Bool.true"), vec![]),
        &ExecutionTraceWitness::build(vec![TraceStep::FinalBool { value: true }], true),
        Mode::Sound,
        "release",
        budget,
    )
    .map_err(|e| format!("tamper probe failed: {e:?}"))?;
    sample_cert.tier1_receipt.vm_steps += 1;
    let neg4_rejected = !sample_cert.tier1_receipt.verify_integrity();

    let ok = discharged_count == 20
        && zero_of_reduce_bool
        && zero_axioms_count == 20
        && tier1_integrity_count == 20
        && neg1_rejected
        && neg2_rejected
        && neg3_rejected
        && neg4_rejected;

    Ok(format!(
        "{{\"schema\":\"fln.native-decide-replay/1\",\"discharged_theorems\":{discharged_count},\"uses_of_reduce_bool\":{},\"zero_axiom_theorems\":{zero_axioms_count},\"tier1_receipts_verified\":{tier1_integrity_count},\"mutated_arith_trace_rejected_by_k1\":{neg1_rejected},\"mutated_delta_trace_rejected_by_k1\":{neg2_rejected},\"tampered_witness_rejected\":{neg3_rejected},\"tampered_tier1_receipt_rejected\":{neg4_rejected},\"elapsed_ms\":{},\"verdict\":\"{}\"}}",
        !zero_of_reduce_bool,
        t0.elapsed().as_millis(),
        if ok { "PASS" } else { "FAIL" }
    ))
}

fn main() -> ExitCode {
    let worker = std::thread::Builder::new()
        .name("native-decide-replay-verify".to_owned())
        .stack_size(STACK_BYTES)
        .spawn(run_verification);
    match worker {
        Ok(h) => match h.join() {
            Ok(Ok(json)) => {
                let ok = json.contains("\"verdict\":\"PASS\"");
                println!("{json}");
                if ok {
                    ExitCode::SUCCESS
                } else {
                    ExitCode::from(1)
                }
            }
            Ok(Err(e)) => {
                eprintln!("native-decide-replay-verify ERROR: {e}");
                ExitCode::from(1)
            }
            Err(_) => {
                eprintln!("native-decide-replay-verify PANICKED");
                ExitCode::from(4)
            }
        },
        Err(e) => {
            eprintln!("spawn failed: {e}");
            ExitCode::from(3)
        }
    }
}
