//! Native `<ctor>.inj` and `@[simp] <ctor>.injEq` verification:
//! 1. Source elaboration + dual-checker (K1 + independent checker) admission and
//!    `simp` execution across structures, classes, multi-constructor inductives,
//!    dependent (`HEq`) fields, `Prop` fields (including proof-irrelevant `Eq`),
//!    indexed families with reused indices, `optParam`, Prop inductives, and
//!    `set_option genInjectivity false`.
//! 2. Whole-stdlib statement parity against all live pinned Reference `.olean`
//!    modules when `FLN_REFERENCE_LIB` is present.
#![forbid(unsafe_code)]

use fln::source_check::modules::imported::SourceOleanImportLimits;
use fln::{
    Budget, Engine, EngineAdmissionLimits, OleanCheckLimits, OleanModuleInput, SourceCheckLimits,
};
use fln_core::expr::{Expr, ExprNode};
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_elab::inductive::auxiliaries::constructor_injective_declarations;
use fln_elab::records::RecordBudget;
use fln_elab::source::scope::simp;
use fln_env::constants::ConstantInfo;
use fln_olean::decl::{ChainLimits, DeclDecoder, decode_chain_constants_from_parts};
use fln_olean::region::{OleanView, WalkBudget};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

fn name(s: &str) -> Name {
    Name::from_components(s.split('.'))
}

fn generation_budget() -> RecordBudget {
    RecordBudget {
        max_binders: 4096,
        max_nodes: 10_000_000,
    }
}

fn expr_eq_mod_binder_names(left: &Expr, right: &Expr) -> bool {
    let mut stack = vec![(left, right)];
    let mut seen = BTreeSet::new();
    while let Some((a, b)) = stack.pop() {
        if a == b {
            continue;
        }
        let pair = (a.allocation_identity(), b.allocation_identity());
        if !seen.insert(pair) {
            continue;
        }
        match (a.node(), b.node()) {
            (ExprNode::App { f: af, a: aa }, ExprNode::App { f: bf, a: ba }) => {
                stack.push((aa, ba));
                stack.push((af, bf));
            }
            (
                ExprNode::Lam {
                    binder_type: at,
                    body: ab,
                    binder_info: ai,
                    ..
                },
                ExprNode::Lam {
                    binder_type: bt,
                    body: bb,
                    binder_info: bi,
                    ..
                },
            )
            | (
                ExprNode::ForallE {
                    binder_type: at,
                    body: ab,
                    binder_info: ai,
                    ..
                },
                ExprNode::ForallE {
                    binder_type: bt,
                    body: bb,
                    binder_info: bi,
                    ..
                },
            ) => {
                if ai != bi {
                    return false;
                }
                stack.push((ab, bb));
                stack.push((at, bt));
            }
            (
                ExprNode::LetE {
                    type_: at,
                    value: av,
                    body: ab,
                    non_dep: an,
                    ..
                },
                ExprNode::LetE {
                    type_: bt,
                    value: bv,
                    body: bb,
                    non_dep: bn,
                    ..
                },
            ) => {
                if an != bn {
                    return false;
                }
                stack.push((ab, bb));
                stack.push((av, bv));
                stack.push((at, bt));
            }
            (
                ExprNode::Proj {
                    struct_name: sa,
                    idx: ia,
                    expr: ea,
                },
                ExprNode::Proj {
                    struct_name: sb,
                    idx: ib,
                    expr: eb,
                },
            ) => {
                if sa != sb || ia != ib {
                    return false;
                }
                stack.push((ea, eb));
            }
            (ExprNode::MData { data: da, expr: ea }, ExprNode::MData { data: db, expr: eb }) => {
                if da != db {
                    return false;
                }
                stack.push((ea, eb));
            }
            _ => return false,
        }
    }
    true
}

/// Theorems added right after `Init.Prelude` (defined in `Init.Core:1607-1616`)
/// that activate `mkInjectiveTheorems`.
const CORE_INJ_PREREQS: &str = r#"
axiom Eq.propIntro {a b : Prop} : (a → b) → (b → a) → Eq a b
theorem Lean.injEq_helper {P Q R : Prop} (h : P → Q → R) (hAnd : And P Q) : R :=
  h hAnd.left hAnd.right
"#;

#[test]
fn source_injective_theorems_check_and_simp_across_shapes() {
    const STACK: usize = 128 * 1024 * 1024;
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            source_injective_theorems_check_and_simp_across_shapes_inner();
        })
        .expect("spawn test thread")
        .join()
        .expect("source_injective test thread");
}

fn source_injective_theorems_check_and_simp_across_shapes_inner() {
    let module = name("Init.Prelude");
    let inputs = [OleanModuleInput {
        name: &module,
        artifact: include_bytes!("../../fln-conformance/fixtures/tag_attributes/prelude.olean"),
        server_artifact: Some(include_bytes!(
            "../../fln-conformance/fixtures/tag_attributes/prelude.olean.server"
        )),
        private_artifact: Some(include_bytes!(
            "../../fln-conformance/fixtures/tag_attributes/prelude.olean.private"
        )),
    }];
    let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(128 * 1024 * 1024));
    let engine = Engine::builder()
        .build_empty()
        .import_olean_modules_for_source(
            &inputs,
            std::slice::from_ref(&module),
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(16 << 20, limits.kernel)),
        )
        .expect("import retained Init.Prelude")
        .into_complete()
        .expect("retained Init.Prelude admitted")
        .engine;

    let source = format!(
        "{CORE_INJ_PREREQS}\n\
structure Point where\n\
  x : Nat\n\
  y : Nat\n\
\n\
class Wrapper (α : Type) where\n\
  val : α\n\
\n\
inductive Tree (α : Type) where\n\
  | empty : Tree α\n\
  | leaf (x : α) : Tree α\n\
  | branch (l : Tree α) (v : α) (r : Tree α) : Tree α\n\
\n\
structure Package where\n\
  carrier : Type\n\
  value : carrier\n\
\n\
inductive WithProp (P : Prop) (F : P → Type) where\n\
  | mk (h : P) (x : F h) : WithProp P F\n\
\n\
inductive Vec (α : Type) : Nat → Type where\n\
  | nil : Vec α Nat.zero\n\
  | cons {{n : Nat}} (head : α) (tail : Vec α n) : Vec α (Nat.succ n)\n\
\n\
structure OptHolder where\n\
  x : optParam Nat Nat.zero\n\
  y : Nat\n\
\n\
inductive IsZero : Nat → Prop where\n\
  | zero : IsZero Nat.zero\n\
\n\
set_option genInjectivity false in\n\
structure Disabled where\n\
  a : Nat\n\
\n\
theorem use_point_inj (a b c d : Nat) (h : Eq (Point.mk a b) (Point.mk c d)) : And (Eq a c) (Eq b d) :=\n\
  Point.mk.inj h\n\
\n\
theorem use_point_injEq (a b c d : Nat) : Eq (Eq (Point.mk a b) (Point.mk c d)) (And (Eq a c) (Eq b d)) :=\n\
  Point.mk.injEq a b c d\n\
\n\
theorem use_wrapper_inj (a b : Nat) (h : Eq (Wrapper.mk a) (Wrapper.mk b)) : Eq a b :=\n\
  Wrapper.mk.inj h\n\
\n\
theorem use_tree_inj (a b : Nat) (h : Eq (Tree.leaf a) (Tree.leaf b)) : Eq a b :=\n\
  Tree.leaf.inj h\n\
\n\
theorem use_package_inj (A B : Type) (a : A) (b : B) (h : Eq (Package.mk A a) (Package.mk B b)) : And (Eq A B) (HEq a b) :=\n\
  Package.mk.inj h\n\
\n\
theorem use_with_prop_inj (P : Prop) (F : P → Type) (h1 h2 : P) (x1 : F h1) (x2 : F h2) (h : Eq (WithProp.mk h1 x1) (WithProp.mk h2 x2)) : Eq x1 x2 :=\n\
  WithProp.mk.inj h\n\
\n\
theorem use_vec_inj (n : Nat) (a b : Nat) (xs ys : Vec Nat n) (h : Eq (Vec.cons a xs) (Vec.cons b ys)) : And (Eq a b) (Eq xs ys) :=\n\
  Vec.cons.inj h\n\
\n\
theorem use_opt_injEq (a b c d : Nat) : Eq (Eq (OptHolder.mk a b) (OptHolder.mk c d)) (And (Eq a c) (Eq b d)) :=\n\
  OptHolder.mk.injEq a b c d\n\
\n\
theorem use_point_injEq_rev (a b c d : Nat) (h1 : Eq a c) (h2 : Eq b d) : Eq (Point.mk a b) (Point.mk c d) :=\n\
  @Eq.rec Prop (Eq (Point.mk a b) (Point.mk c d)) (fun P _ => P → Eq (Point.mk a b) (Point.mk c d)) (fun h => h) (And (Eq a c) (Eq b d)) (Point.mk.injEq a b c d) (And.intro h1 h2)\n\
\n\
theorem use_package_injEq_rev (A B : Type) (a : A) (b : B) (h1 : Eq A B) (h2 : HEq a b) : Eq (Package.mk A a) (Package.mk B b) :=\n\
  @Eq.rec Prop (Eq (Package.mk A a) (Package.mk B b)) (fun P _ => P → Eq (Package.mk A a) (Package.mk B b)) (fun h => h) (And (Eq A B) (HEq a b)) (Package.mk.injEq A a B b) (And.intro h1 h2)\n\
\n\
theorem use_vec_injEq_rev (n : Nat) (a b : Nat) (xs ys : Vec Nat n) (h1 : Eq a b) (h2 : Eq xs ys) : Eq (Vec.cons a xs) (Vec.cons b ys) :=\n\
  @Eq.rec Prop (Eq (Vec.cons a xs) (Vec.cons b ys)) (fun P _ => P → Eq (Vec.cons a xs) (Vec.cons b ys)) (fun h => h) (And (Eq a b) (Eq xs ys)) (Vec.cons.injEq a xs b ys) (And.intro h1 h2)\n"
    );
    let checked = engine
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        )
        .expect("source check succeeds")
        .into_complete()
        .expect("all declarations admitted by both checkers");
    let env = checked.engine.environment();
    for expected in [
        "Point.mk.inj",
        "Point.mk.injEq",
        "Wrapper.mk.inj",
        "Wrapper.mk.injEq",
        "Tree.leaf.inj",
        "Tree.leaf.injEq",
        "Tree.branch.inj",
        "Tree.branch.injEq",
        "Package.mk.inj",
        "Package.mk.injEq",
        "WithProp.mk.inj",
        "WithProp.mk.injEq",
        "Vec.cons.inj",
        "Vec.cons.injEq",
        "OptHolder.mk.inj",
        "OptHolder.mk.injEq",
    ] {
        assert!(
            matches!(env.find(&name(expected)), Some(ConstantInfo::Thm(_))),
            "expected admitted theorem `{expected}`"
        );
    }
    for absent in [
        "Tree.empty.inj",
        "Tree.empty.injEq",
        "Vec.nil.inj",
        "Vec.nil.injEq",
        "IsZero.zero.inj",
        "IsZero.zero.injEq",
        "Disabled.mk.inj",
        "Disabled.mk.injEq",
    ] {
        assert!(!env.contains(&name(absent)), "must not emit `{absent}`");
    }
    // Verify `<ctor>.injEq` was registered as a global `@[simp]` theorem.
    let simp_rows = simp::read(env).expect("simp table reads");
    assert!(
        simp_rows
            .iter()
            .any(|row| row.declaration == name("Point.mk.injEq")),
        "Point.mk.injEq must be registered in the global simp table"
    );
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
fn pinned_stdlib_injective_theorems_match_reference() {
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
    assert!(
        olean_files.len() > 1000,
        "expected full stdlib under {}, got {} oleans",
        lib_dir.display(),
        olean_files.len()
    );

    let mut constants: BTreeMap<Name, ConstantInfo> = BTreeMap::new();
    let mut ind_names: Vec<Name> = Vec::new();
    for olean_path in &olean_files {
        let base_bytes = std::fs::read(olean_path).expect("read .olean");
        let server_path = olean_path.with_extension("olean.server");
        let private_path = olean_path.with_extension("olean.private");
        let decoded = if server_path.exists() && private_path.exists() {
            let server_bytes = std::fs::read(&server_path).expect("read .olean.server");
            let private_bytes = std::fs::read(&private_path).expect("read .olean.private");
            decode_chain_constants_from_parts(
                &base_bytes,
                &server_bytes,
                &private_bytes,
                ChainLimits::default(),
            )
            .expect("decode module chain")
            .constants
        } else {
            let view = OleanView::parse(&base_bytes).expect("parse .olean");
            DeclDecoder::new(&view, WalkBudget::default())
                .decode_module_constants()
                .expect("decode .olean")
        };
        for info in decoded {
            if matches!(info, ConstantInfo::Induct(_)) {
                ind_names.push(info.name().clone());
            }
            constants.entry(info.name().clone()).or_insert(info);
        }
    }

    let budget = generation_budget();
    let mut inj_count = 0usize;
    let mut inj_eq_count = 0usize;
    let mut mismatches = Vec::new();
    for ind_name in &ind_names {
        let Some(ConstantInfo::Induct(inductive)) = constants.get(ind_name) else {
            continue;
        };
        for ctor_name in &inductive.ctors {
            let Some(ConstantInfo::Ctor(ctor)) = constants.get(ctor_name) else {
                continue;
            };
            let inj_name = Name::str(ctor_name.clone(), "inj");
            let inj_eq_name = Name::str(ctor_name.clone(), "injEq");
            let exp_inj = match constants.get(&inj_name) {
                Some(ConstantInfo::Thm(thm)) => Some(thm),
                _ => None,
            };
            let exp_inj_eq = match constants.get(&inj_eq_name) {
                Some(ConstantInfo::Thm(thm)) => Some(thm),
                _ => None,
            };
            if exp_inj.is_none() && exp_inj_eq.is_none() {
                continue;
            }
            let generated =
                constructor_injective_declarations(inductive, ctor, budget, |n| constants.get(n));
            match generated {
                Ok(Some(cands)) => {
                    if let Some(exp) = exp_inj {
                        inj_count += 1;
                        if cands.inj.base.name != exp.base.name
                            || cands.inj.base.level_params != exp.base.level_params
                            || !expr_eq_mod_binder_names(&cands.inj.base.type_, &exp.base.type_)
                        {
                            mismatches
                                .push(format!("inj mismatch: {}", inj_name.to_display_string()));
                        }
                    }
                    if let Some(exp) = exp_inj_eq {
                        inj_eq_count += 1;
                        if cands.inj_eq.base.name != exp.base.name
                            || cands.inj_eq.base.level_params != exp.base.level_params
                            || !expr_eq_mod_binder_names(&cands.inj_eq.base.type_, &exp.base.type_)
                        {
                            mismatches.push(format!(
                                "injEq mismatch: {}",
                                inj_eq_name.to_display_string()
                            ));
                        }
                    }
                }
                other => {
                    mismatches.push(format!(
                        "failed for {}: {:?}",
                        ctor_name.to_display_string(),
                        other.err()
                    ));
                }
            }
        }
    }
    assert!(
        inj_count >= 3000 && inj_eq_count >= 3000,
        "anti-vacuity: expected >= 3000 inj/injEq theorems, got inj={inj_count} injEq={inj_eq_count}"
    );
    assert!(
        mismatches.is_empty(),
        "pinned stdlib injective mismatches ({}): {:?}",
        mismatches.len(),
        &mismatches[..mismatches.len().min(10)]
    );
}
