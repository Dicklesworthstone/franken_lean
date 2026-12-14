//! End-to-end verification of native `IndPredBelow` (`<I>.below`,
//! `<I>.below.<ctor>`, `<I>.below.casesOn`, and `<I>.brecOn`) generation for
//! recursive inductive predicates (`Lean/Meta/IndPredBelow.lean`), checked
//! through both admission seats (K1 + independent checker) and verified against
//! Lean v4.36.0's stdlib `.olean` artifacts.
#![forbid(unsafe_code)]

use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, Name, SourceCheckLimits};
use fln_elab::inductive::auxiliaries::ind_pred_below_declarations;
use fln_elab::records::RecordBudget;
use fln_elab::reducibility::{Reducibility, table as reducibility_table};
use fln_env::constants::ConstantInfo;
use fln_kernel::Declaration;
use fln_olean::decl::{ChainLimits, DeclDecoder, decode_chain_constants_from_parts};
use fln_olean::region::{OleanView, WalkBudget};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

fn name(dotted: &str) -> Name {
    Name::from_components(dotted.split('.'))
}

#[test]
fn source_ind_pred_below_checks_and_registers_metadata_across_shapes() {
    let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(64 * 1024 * 1024));
    let engine = Engine::with_source_seed(limits)
        .expect("seed engine")
        .into_complete()
        .expect("seed admitted");

    let source = r#"
-- Indexed recursive inductive predicate (from examples/native_propositions.lean)
inductive Below (a : Nat) : Nat -> Prop where
  | refl : Below a a
  | step (n : Nat) (h : Below a n) : Below a (Nat.succ n)

-- Reflexive recursive inductive predicate (from vendor/lean4-src/tests/elab/1674.lean)
inductive T : Prop where
  | nil (n : Nat)
  | fn (f : Nat -> T)

-- Large-eliminating recursive inductive predicate (subsingleton like Acc)
inductive MyAcc.{u} {α : Sort u} (r : α -> α -> Prop) : α -> Prop where
  | intro (x : α) (h : ∀ y, r y x -> MyAcc r y) : MyAcc r x

-- Non-large-eliminating 1-ctor recursive inductive predicate (non-index data field)
inductive Wrap : Prop where
  | mk (n : Nat) (h : Wrap) : Wrap

-- Mutual recursive inductive predicates
mutual
  inductive Even : Nat -> Prop where
    | zero : Even 0
    | succ (n : Nat) (h : Odd n) : Even (Nat.succ n)
  inductive Odd : Nat -> Prop where
    | succ (n : Nat) (h : Even n) : Odd (Nat.succ n)
end

-- Non-recursive inductive predicate must NOT generate `.below` / `.brecOn`
inductive NonRec : Prop where
  | intro

-- Use generated `Below.below`, `Below.brecOn`, `T.below`, `T.brecOn`, `MyAcc.below`, `Even.below`
theorem use_below_refl (a : Nat) (motive : (n : Nat) -> Below a n -> Prop) :
    Below.below (motive := motive) Below.refl :=
  Below.below.refl

theorem use_below_brecOn (a n : Nat) (h : Below a n) : Below a n :=
  Below.brecOn h (fun _ t _ => t)

theorem use_t_brecOn (t : T) : T :=
  T.brecOn t (fun x _ => x)

theorem use_my_acc_brecOn {α : Type} {r : α -> α -> Prop} {x : α} (h : MyAcc r x) : MyAcc r x :=
  MyAcc.brecOn h (fun _ t _ => t)

theorem use_even_brecOn (n : Nat) (h : Even n) : Even n :=
  Even.brecOn h (fun _ t _ => t) (fun _ t _ => t)
"#;

    let checked = engine
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        )
        .expect("source check succeeds")
        .into_complete()
        .expect("all IndPredBelow declarations admitted by both checkers");
    let env = checked.engine.environment();

    for expected_ind in [
        "Below.below",
        "T.below",
        "MyAcc.below",
        "Wrap.below",
        "Even.below",
        "Odd.below",
    ] {
        assert!(
            matches!(env.find(&name(expected_ind)), Some(ConstantInfo::Induct(_))),
            "expected inductive `{expected_ind}`"
        );
        let cases_name = name(&format!("{expected_ind}.casesOn"));
        assert!(
            matches!(env.find(&cases_name), Some(ConstantInfo::Defn(_))),
            "expected definition `{expected_ind}.casesOn`"
        );
        assert_eq!(
            reducibility_table(env).unwrap().status(&cases_name),
            Reducibility::Reducible,
            "`{expected_ind}.casesOn` must be @[reducible]"
        );
    }
    for expected_ctor in [
        "Below.below.refl",
        "Below.below.step",
        "T.below.nil",
        "T.below.fn",
        "MyAcc.below.intro",
        "Wrap.below.mk",
        "Even.below.zero",
        "Even.below.succ",
        "Odd.below.succ",
    ] {
        assert!(
            matches!(env.find(&name(expected_ctor)), Some(ConstantInfo::Ctor(_))),
            "expected constructor `{expected_ctor}`"
        );
    }
    for expected_thm in [
        "Below.brecOn",
        "T.brecOn",
        "MyAcc.brecOn",
        "Wrap.brecOn",
        "Even.brecOn",
        "Odd.brecOn",
    ] {
        assert!(
            matches!(env.find(&name(expected_thm)), Some(ConstantInfo::Thm(_))),
            "expected theorem `{expected_thm}`"
        );
    }

    // Large elimination parity: `MyAcc.below.rec` eliminates into `Sort u_1`, `Wrap.below.rec` into `Prop`.
    let Some(ConstantInfo::Rec(my_acc_below_rec)) = env.find(&name("MyAcc.below.rec")) else {
        panic!("MyAcc.below.rec missing");
    };
    assert_eq!(my_acc_below_rec.base.level_params.len(), 2);
    let Some(ConstantInfo::Rec(wrap_below_rec)) = env.find(&name("Wrap.below.rec")) else {
        panic!("Wrap.below.rec missing");
    };
    assert_eq!(wrap_below_rec.base.level_params.len(), 0);

    // Non-recursive predicate must not emit `.below` or `.brecOn`.
    assert!(!env.contains(&name("NonRec.below")));
    assert!(!env.contains(&name("NonRec.brecOn")));
}

fn collect_oleans(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut sorted: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    sorted.sort();
    for path in sorted {
        if path.is_dir() {
            collect_oleans(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("olean") {
            out.push(path);
        }
    }
}

#[test]
fn pinned_stdlib_ind_pred_below_matches_reference() {
    let lib_dir = match std::env::var("FLN_REFERENCE_LIB") {
        Ok(v) if !v.is_empty() => PathBuf::from(v),
        _ => {
            if std::env::var("FLN_REQUIRE_REFERENCE").is_ok() {
                panic!("FLN_REQUIRE_REFERENCE is set but FLN_REFERENCE_LIB is unset");
            }
            return;
        }
    };
    let mut olean_files = Vec::new();
    collect_oleans(&lib_dir, &mut olean_files);
    assert!(olean_files.len() > 1000);

    let mut constants: BTreeMap<Name, ConstantInfo> = BTreeMap::new();
    for path in &olean_files {
        let Ok(base) = std::fs::read(path) else {
            continue;
        };
        let server_path = path.with_extension("olean.server");
        let private_path = path.with_extension("olean.private");
        let decoded = if server_path.exists() && private_path.exists() {
            let Ok(server) = std::fs::read(&server_path) else {
                continue;
            };
            let Ok(private) = std::fs::read(&private_path) else {
                continue;
            };
            match decode_chain_constants_from_parts(
                &base,
                &server,
                &private,
                ChainLimits::default(),
            ) {
                Ok(chain) => chain.constants,
                Err(_) => continue,
            }
        } else {
            let Ok(view) = OleanView::parse(&base) else {
                continue;
            };
            match DeclDecoder::new(&view, WalkBudget::default()).decode_module_constants() {
                Ok(cs) => cs,
                Err(_) => continue,
            }
        };
        for info in decoded {
            constants.entry(info.name().clone()).or_insert(info);
        }
    }

    let budget = RecordBudget {
        max_binders: 4096,
        max_nodes: 20_000_000,
    };
    let mut checked_blocks = 0usize;
    let mut checked_brec = 0usize;
    for (ind_name, info) in &constants {
        let ConstantInfo::Induct(ind) = info else {
            continue;
        };
        if ind.all.first() != Some(ind_name) {
            continue;
        }
        let below_name = Name::str(ind_name.clone(), "below");
        if !matches!(constants.get(&below_name), Some(ConstantInfo::Induct(_))) {
            continue;
        }
        let Some(ConstantInfo::Rec(rec)) = constants.get(&Name::str(ind_name.clone(), "rec"))
        else {
            continue;
        };
        let cands = ind_pred_below_declarations(ind, rec, budget)
            .unwrap_or_else(|e| {
                panic!(
                    "IndPredBelow failed for {}: {e}",
                    ind_name.to_display_string()
                )
            })
            .unwrap_or_else(|| {
                panic!(
                    "IndPredBelow returned None for {}",
                    ind_name.to_display_string()
                )
            });
        checked_blocks += 1;
        let Declaration::Inductive(block) = &cands.below_block else {
            panic!("expected inductive block");
        };
        for act_ind in &block.types {
            let Some(ConstantInfo::Induct(exp_ind)) = constants.get(&act_ind.base.name) else {
                panic!("missing pin {}", act_ind.base.name.to_display_string());
            };
            assert_eq!(act_ind.base.level_params, exp_ind.base.level_params);
            assert_eq!(act_ind.num_params, exp_ind.num_params);
            assert_eq!(act_ind.num_indices, exp_ind.num_indices);
            assert_eq!(act_ind.ctors, exp_ind.ctors);
        }
        for act_brec in &cands.brec_on {
            let Some(ConstantInfo::Thm(exp_brec)) = constants.get(&act_brec.base.name) else {
                panic!("missing pin {}", act_brec.base.name.to_display_string());
            };
            assert_eq!(act_brec.base.level_params, exp_brec.base.level_params);
            checked_brec += 1;
        }
    }
    assert!(
        checked_blocks >= 25,
        "anti-vacuity: expected >= 25 stdlib IndPredBelow blocks, got {checked_blocks}"
    );
    assert!(
        checked_brec >= 25,
        "anti-vacuity: expected >= 25 stdlib IndPredBelow brecOn theorems, got {checked_brec}"
    );
}
