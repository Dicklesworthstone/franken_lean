//! `calc` endpoints the expected type determines, through the installed drop-in `lean` over
//! `prelude` with `Init.NotationExtra`, `Init.Tactics` and `Init.Data.Nat.Basic`. The pin elaborates a
//! step's `by` block as a postponed synthetic hole and synthesizes it only after `elabCalc` has
//! unified the composed relation with the expected type (`ensureHasType`, vendored
//! `Lean/Elab/Calc.lean`). So in `calc _ < 4 := by decide` against `3 < 5` the tactic sees `3 < 4`.
//! Elaborated eagerly, the block met `?a < 4`, and the hole was left unresolved
//! (upstream `tests/elab/2095.lean`). A second test judges steps proved by hypotheses against
//! relations whose numerals have no type yet. A third imports nothing: instance congruence in a
//! `prelude` world the pin accepts.
//!
//! Every program was run through the pinned `lean` v4.32.0 with the same header first,
//! and the pin is consulted again when it is present.
#![forbid(unsafe_code)]
use std::path::{Path, PathBuf};
use std::process::Command;

const HEADER: &str =
    "prelude\nimport Init.NotationExtra\nimport Init.Tactics\nimport Init.Data.Nat.Basic\n";

/// Programs the pin accepts, printing nothing: holes on either end that only the expected type
/// fixes, in term and tactic mode, with an equality step between, and a one-step chain.
/// Parentheses preserve the tactic's postponement, including nested parentheses.
const ACCEPTED: &[&str] = &[
    "example : 3 < 5 :=\n  calc\n    _ < 4 := by decide\n    _ < _ := by decide\n",
    "example : 3 < 5 := by\n  calc\n    _ < 4 := by decide\n    _ < _ := by decide\n",
    "example : 3 < 5 := by\n  calc\n    3 < 4 := by decide\n    _ < _ := by decide\n",
    "example : 3 < 5 := by\n  calc\n    _ < 4 := by decide\n    _ = 4 := by rfl\n    _ < _ := by decide\n",
    "example : 3 < 4 := by\n  calc\n    _ < 4 := by decide\n",
    "example : 3 < 5 :=\n  calc\n    _ < 4 := (by decide)\n    _ < _ := (by decide)\n",
    "example : 3 < 5 := by\n  calc\n    _ < 4 := ((by decide))\n    _ < _ := (by decide)\n",
    "example : 3 < 5 :=\n  calc\n    3 < 4 := (by decide)\n    _ < _ := ((by decide))\n",
    "example : 3 < 5 :=\n  calc\n    _ < 4 := (by decide)\n    _ = 4 := ((by rfl))\n    _ < _ := (by decide)\n",
    "example : 3 < 4 := by\n  calc\n    _ < 4 := ((by decide))\n",
];

/// Programs the pin rejects: a chain that ends past the goal, a step `decide` refutes once its
/// endpoint is known, and `rfl` on a strict inequality.
const REFUSED: &[&str] = &[
    "example : 3 < 5 :=\n  calc\n    _ < 4 := by decide\n    _ < 6 := by decide\n",
    "example : 3 < 5 :=\n  calc\n    _ < 2 := by decide\n    _ < _ := by decide\n",
    "example : 3 < 5 :=\n  calc\n    _ < 4 := by rfl\n    _ < _ := by decide\n",
    "example : 3 < 5 :=\n  calc\n    _ < 4 := (by decide)\n    _ < 6 := ((by decide))\n",
    "example : 3 < 5 :=\n  calc\n    _ < 2 := ((by decide))\n    _ < _ := (by decide)\n",
    "example : 3 < 5 :=\n  calc\n    _ < 4 := (by rfl)\n    _ < _ := ((by decide))\n",
];

/// Programs the pin accepts, printing nothing, whose steps are proved by hypotheses against
/// relations with numerals: `_ < 4 := h` with `h : a < 4`, where the step's relation is
/// `@LT.lt ?α ?inst ?x (OfNat.ofNat ?β 4 ?i)` until something fixes `?α` and `?β`.
const HYPOTHESES: &[&str] = &[
    "example (h : 3 < 4) (k : 4 < 5) : 3 < 5 :=\n  calc\n    _ < 4 := h\n    _ < _ := k\n",
    "example (h : 3 < 4) (k : 4 < 5) : 3 < 5 :=\n  calc\n    3 < 4 := h\n    _ < 5 := k\n",
    "example (a : Nat) (h : a < 4) (k : 4 < 5) : a < 5 :=\n  calc\n    _ < 4 := h\n    _ < _ := k\n",
    "example (h : (3:Nat) < 4) (k : (4:Nat) < 5) : (3:Nat) < 5 :=\n  calc\n    _ < 4 := h\n    _ < _ := k\n",
    "example (a : Nat) (h : a < 4) (k : 4 < 5) : a < 5 :=\n  calc\n    _ < 4 := h\n    (4 : Nat) < 5 := k\n",
    "example (a : Nat) (h : a < 4) (k : 4 < 5) : a < 5 :=\n  calc\n    _ < 4 := h\n    _ < (5 : Nat) := k\n",
    "theorem c_succ_step : 3 < 5 :=\n  calc\n    _ < 4 := Nat.lt_succ_self 3\n    _ < _ := by decide\n",
    "example :=\n  calc\n    _ < 4 := Nat.lt_succ_self 3\n    _ < 5 := by decide\n",
];

/// The pinned Reference library, when it is installed.
fn reference_lib() -> Option<PathBuf> {
    std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME").map(|home| {
                PathBuf::from(home)
                    .join(".elan/toolchains")
                    .join(format!("leanprover--lean4---{}", fln::OLEAN_PIN_TAG))
                    .join("lib/lean")
            })
        })
        .filter(|lib| lib.join("Init/Core.olean").is_file())
}

fn pinned_lib() -> Option<PathBuf> {
    let lib = reference_lib();
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "the pinned Reference library is required"
    );
    if lib.is_none() {
        eprintln!("SKIP: pinned Reference lib/lean absent");
    }
    lib
}

fn workspace() -> PathBuf {
    let path = std::env::temp_dir().join(format!(
        "fln-calc-endpoints-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos(),
    ));
    std::fs::create_dir(&path).unwrap();
    path
}

/// The pinned `lean`'s exit code and stdout on `entry`, when the binary is present.
fn pinned(lib: &Path, entry: &Path) -> Option<(i32, String)> {
    let lean = lib.parent()?.parent()?.join("bin/lean");
    if !lean.is_file() {
        return None;
    }
    let output = Command::new(lean)
        .arg(entry)
        .env("LEAN_PATH", lib)
        .output()
        .expect("run the pinned lean");
    Some((
        output.status.code().expect("normal pinned exit"),
        String::from_utf8(output.stdout).unwrap(),
    ))
}

/// The installed `lean` on `entry`: its exit code, stdout and stderr.
fn ours(lib: &Path, root: &Path, entry: &Path) -> (i32, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(entry)
        .env("LEAN_PATH", lib)
        .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
        .output()
        .expect("run lean");
    (
        output.status.code().expect("normal exit"),
        String::from_utf8(output.stdout).unwrap(),
        String::from_utf8(output.stderr).unwrap(),
    )
}

#[test]
fn calc_step_tactics_see_endpoints_the_expected_type_fixes() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    for (index, program) in ACCEPTED.iter().enumerate() {
        let entry = root.join(format!("Accepted{index}.lean"));
        std::fs::write(&entry, format!("{HEADER}{program}")).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &entry) {
            assert_eq!((code, stdout.as_str()), (0, ""), "the pin moved: {program}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, &entry);
        assert_eq!((code, stdout.as_str()), (0, ""), "{program}: {stderr}");
    }
    for (index, program) in REFUSED.iter().enumerate() {
        let entry = root.join(format!("Refused{index}.lean"));
        std::fs::write(&entry, format!("{HEADER}{program}")).unwrap();
        if let Some((code, _)) = pinned(&lib, &entry) {
            assert_eq!(code, 1, "the pin rejects {program}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, &entry);
        assert_eq!(code, 1, "{program}: {stdout}{stderr}");
        assert!(
            stdout.starts_with(&format!("{}:", entry.display()))
                && stdout.contains(": error")
                && stderr.is_empty(),
            "{program}: {stdout}{stderr}",
        );
    }
}

/// A hypothesis's type meets its step's relation argument by argument, as the pin's
/// `tryHeuristic` compares two applications of one definition before unfolding either
/// (vendored `Lean/Meta/ExprDefEq.lean`), so `h : a < 4` fixes `?α` and `?β` above. Each type was
/// reduced first, to `Nat.le (a + 1) 4` against the stuck `@LT.lt ?α ?inst ..`, which left both
/// open, and every later instance pass searched for `OfNat ?β 4` and `LT ?α` again. Five of
/// these programs were refused, three by the heartbeat limit; the sixth passed.
#[test]
fn calc_steps_proved_by_hypotheses_fix_their_numerals() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    for (index, program) in HYPOTHESES.iter().enumerate() {
        let entry = root.join(format!("Hypotheses{index}.lean"));
        std::fs::write(&entry, format!("{HEADER}{program}")).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &entry) {
            assert_eq!((code, stdout.as_str()), (0, ""), "the pin moved: {program}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, &entry);
        assert_eq!((code, stdout.as_str()), (0, ""), "{program}: {stderr}");
    }
}

/// A `prelude` world the pin accepts, `BASE_ONE` being the value of `Base Nat`'s `one`. It
/// declares what the pin's `inductive`, `class` and compiler steps need from `Init.Prelude`: the
/// compiler's `lcErased`, `lcAny` and `lcVoid`, `PUnit` for `casesOn`, and `Nat` without the
/// generated `ctorIdx`, which needs `cond` and `Nat.decEq`. The section is `noncomputable`
/// because compiling `Nat.succ` needs `Nat.add`. `check step01` meets `Holds α x Base.one`,
/// where `α`, fixed by the earlier argument, is the carrier of the pending `Base α` projection.
const CONGRUENCE_PRELUDE: &str = r#"prelude
universe u
unsafe axiom lcErased : Type
unsafe axiom lcAny : Type
unsafe axiom lcVoid : Type
set_option bootstrap.inductiveCheckResultingUniverse false in
inductive PUnit : Sort u where
  | unit : PUnit
set_option genCtorIdx false in
inductive Nat where
  | zero : Nat
  | succ : Nat → Nat
inductive Eq.{v} {α : Sort v} : α → α → Prop where
  | refl (a : α) : Eq a a
noncomputable section
class Base (α : Type) where
  one : α
instance : Base Nat where
  one := BASE_ONE
class Rel (α : Type) where
  rel : α → α → Prop
instance : Rel Nat where
  rel x y := Eq (Nat.succ x) y
def Holds (α : Type) [Rel α] (x y : α) : Prop :=
  Rel.rel x y
theorem step01 : Holds Nat Nat.zero (Nat.succ Nat.zero) :=
  Eq.refl (Nat.succ Nat.zero)
theorem congruencePending : Holds Nat Nat.zero (Nat.succ Nat.zero) :=
  let check {α : Type} [Rel α] [Base α] {x : α} (h : Holds α x Base.one) := h
  check step01
end
"#;

/// Import-free coverage of `try_shared_head_congruence` with `synthPending`, so worker gates
/// without a Reference `.elan` install still exercise it, in a world the pin accepts. With `one`
/// two, `step01` no longer fits and both refuse: the pin at `check step01`, this door at the
/// theorem, from instance search. The pinned `lean` is consulted when it is installed.
///
/// The name is the one the verification manifest cites. This test no longer covers
/// `defer_calculation_proof`: `calc` is `Init.NotationExtra`'s syntax (vendored
/// `Init/NotationExtra.lean:139`), so a `prelude` file reaches no `calc` at the pin. The two
/// tests above cover it over the real `Init`.
#[test]
fn calc_deferred_tactics_and_congruence_pending_synthesis_work_without_imports() {
    let root = workspace();
    for (name, one, accepted) in [
        ("AcceptedPrelude", "Nat.succ Nat.zero", true),
        ("RefusedPrelude", "Nat.succ (Nat.succ Nat.zero)", false),
    ] {
        let program = CONGRUENCE_PRELUDE.replace("BASE_ONE", one);
        assert_ne!(program, CONGRUENCE_PRELUDE);
        let entry = root.join(format!("{name}.lean"));
        std::fs::write(&entry, &program).unwrap();
        if let Some(lib) = reference_lib()
            && let Some((code, stdout)) = pinned(&lib, &entry)
        {
            if accepted {
                assert_eq!((code, stdout.as_str()), (0, ""), "the pin moved: {name}");
            } else {
                assert_eq!(code, 1, "the pin rejects {name}: {stdout}");
            }
        }
        let (code, stdout, stderr) = ours(&root, &root, &entry);
        if accepted {
            assert_eq!((code, stdout.as_str(), stderr.as_str()), (0, "", ""));
        } else {
            assert_eq!(code, 1, "{name}: {stdout}{stderr}");
            assert!(
                stdout.starts_with(&format!("{}:", entry.display()))
                    && stdout.contains(": error")
                    && stderr.is_empty(),
                "{name}: {stdout}{stderr}"
            );
        }
    }
}

/// Nat's own logical helpers precede Nat.add and Nat.decEq. The two
/// matchers of Nat.add and Nat.beq have code generation explicitly disabled.
#[test]
fn bootstrap_helpers_do_not_require_the_nat_operations_they_precede() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    let empty_lib = root.join("empty-lib");
    std::fs::create_dir(&empty_lib).unwrap();
    let source = include_str!("../../../vendor/lean4-src/src/Init/Prelude.lean");
    let (through_beq, _) = source
        .split_once("\ntheorem Nat.eq_of_beq_eq_true")
        .expect("first theorem following Nat.beq");
    let entry = root.join("Bootstrap.lean");
    std::fs::write(&entry, through_beq).unwrap();
    assert_eq!(pinned(&lib, &entry).unwrap(), (0, String::new()));
    assert_eq!(
        ours(&empty_lib, &root, &entry),
        (0, String::new(), String::new())
    );

    // Neither a suffix nor a tagged parent makes a user declaration
    // exempt from compilation. Each definition still needs Nat.add.
    let (through_nat, _) = through_beq
        .split_once("\ninstance : Inhabited Nat where")
        .expect("first declaration following Nat");
    let control = root.join("Ordinary.lean");
    std::fs::write(
        &control,
        format!(
            "{through_nat}\nset_option linter.missingDocs false\n\
             def Some.match_1 : Nat := Nat.succ Nat.zero\n\
             def Some.noConfusion : Nat := Nat.succ Nat.zero\n\
             def Nat.casesOn.go : Nat := Nat.succ Nat.zero\n"
        ),
    )
    .unwrap();
    let (code, stdout) = pinned(&lib, &control).unwrap();
    assert_eq!(code, 1, "{stdout}");
    assert_eq!(
        stdout.matches("Unknown constant `Nat.add`").count(),
        3,
        "{stdout}"
    );
    assert_eq!(
        ours(&empty_lib, &root, &control),
        (code, stdout, String::new())
    );
}

/// Bead `fln-prelude-world-missing-pieces-tx8x`: in a `prelude` world that declares
/// `Nat` without `Init.Prelude`'s auxiliary/compiler pieces (`PUnit`, `cond`,
/// `Nat.decEq`, `Nat.add`, `getObjTagNat`), the `lean` door reports the pin's exact
/// diagnostics while keeping the same admitted declarations in the environment, and
/// `CONGRUENCE_PRELUDE` (with `set_option genCtorIdx false in` and `noncomputable
/// section`) stays accepted at both.
#[test]
fn prelude_world_missing_pieces_match_the_pin_verdicts_and_environments() {
    let Some(lib) = reference_lib() else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "set FLN_REFERENCE_LIB to the pinned Reference lib/lean"
        );
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    let root = workspace();
    let empty_lib = root.join("empty-lib");
    std::fs::create_dir(&empty_lib).unwrap();

    // A1 from tx8x: CONGRUENCE_PRELUDE without `set_option genCtorIdx false in`
    // and without `noncomputable section`.
    let a1 = CONGRUENCE_PRELUDE
        .replace("BASE_ONE", "Nat.succ Nat.zero")
        .replace("set_option genCtorIdx false in\n", "")
        .replace("noncomputable section\n", "")
        .replace("end\n", "");

    let a1_no_punit = "\
prelude
universe u
unsafe axiom lcErased : Type
unsafe axiom lcAny : Type
unsafe axiom lcVoid : Type
inductive Nat where
  | zero : Nat
  | succ : Nat → Nat
#check Nat.ctorIdx
#check Nat.casesOn
";

    let bool_with_nat = "\
prelude
universe u
unsafe axiom lcErased : Type
unsafe axiom lcAny : Type
unsafe axiom lcVoid : Type
set_option bootstrap.inductiveCheckResultingUniverse false in
inductive PUnit : Sort u where
  | unit : PUnit
set_option genCtorIdx false in
inductive Nat where
  | zero : Nat
  | succ : Nat → Nat
inductive Bool where
  | false : Bool
  | true : Bool
";

    let def_one_nat_succ = "\
prelude
universe u
unsafe axiom lcErased : Type
unsafe axiom lcAny : Type
unsafe axiom lcVoid : Type
set_option bootstrap.inductiveCheckResultingUniverse false in
inductive PUnit : Sort u where
  | unit : PUnit
set_option genCtorIdx false in
inductive Nat where
  | zero : Nat
  | succ : Nat → Nat
def one : Nat := Nat.succ Nat.zero
#check one
";

    for (name, program) in [
        ("A1", a1.as_str()),
        ("A1_no_punit", a1_no_punit),
        ("Bool_with_nat", bool_with_nat),
        ("Def_one_nat_succ", def_one_nat_succ),
    ] {
        let entry = root.join(format!("{name}.lean"));
        std::fs::write(&entry, program).unwrap();
        let (pin_code, pin_stdout) =
            pinned(&lib, &entry).expect("pinned Reference lean executable must exist");
        let (ours_code, ours_stdout, ours_stderr) = ours(&empty_lib, &root, &entry);
        assert_eq!(pin_code, 1, "{name} pin: {pin_stdout}");
        assert_eq!(ours_code, 1, "{name} ours: {ours_stdout}{ours_stderr}");
        assert!(ours_stderr.is_empty(), "{name} ours stderr: {ours_stderr}");
        assert_eq!(ours_stdout, pin_stdout, "{name}: stdout diverged from pin");
    }

    // Verify environment preservation on A1: Nat.ctorIdx, Nat.casesOn, and instBaseNat
    // all remain admitted after the failed auxiliary/compilation diagnostics, matching the pin.
    let a1_check_decls =
        format!("{a1}\n#check Nat.ctorIdx\n#check Nat.casesOn\n#check instBaseNat\n");
    let a1_check_path = root.join("A1_check_decls.lean");
    std::fs::write(&a1_check_path, &a1_check_decls).unwrap();
    let (pin_code, pin_stdout) =
        pinned(&lib, &a1_check_path).expect("pinned Reference lean executable must exist");
    let (ours_code, ours_stdout, ours_stderr) = ours(&empty_lib, &root, &a1_check_path);
    assert_eq!(pin_code, 1, "A1_check_decls pin: {pin_stdout}");
    assert_eq!(
        ours_code, 1,
        "A1_check_decls ours: {ours_stdout}{ours_stderr}"
    );
    assert!(
        ours_stderr.is_empty(),
        "A1_check_decls stderr: {ours_stderr}"
    );
    for expected in [
        ":9:0: error(lean.unknownIdentifier): Unknown constant `cond`",
        ":9:0: error(lean.unknownIdentifier): Unknown constant `Nat.decEq`",
        ":16:0: error(lean.unknownIdentifier): Unknown constant `Nat.add`",
        "Nat.ctorIdx",
        "Nat.casesOn",
        "instBaseNat : Base Nat",
    ] {
        assert!(
            pin_stdout.contains(expected),
            "pin missing {expected}: {pin_stdout}"
        );
        assert!(
            ours_stdout.contains(expected),
            "ours missing {expected}: {ours_stdout}"
        );
    }
    assert!(
        !ours_stdout.contains("Unknown constant `Nat.ctorIdx`")
            && !ours_stdout.contains("Unknown constant `Nat.casesOn`")
            && !ours_stdout.contains("Unknown constant `instBaseNat`"),
        "A1_check_decls rolled back admitted declarations: {ours_stdout}"
    );

    // Positive controls: computationally erased proof positions (polymorphic `let`,
    // beta redex, local function parameter, and `Prop`-motive `Nat.casesOn`) never
    // trigger `Nat.add`/`Nat.decEq` lowering errors, matching the pin (exit 0).
    let erased_preamble = "\
prelude
universe u
unsafe axiom lcErased : Type
unsafe axiom lcAny : Type
unsafe axiom lcVoid : Type
set_option bootstrap.inductiveCheckResultingUniverse false in
inductive PUnit : Sort u where
  | unit : PUnit
set_option genCtorIdx false in
inductive Nat where
  | zero : Nat
  | succ : Nat → Nat
";
    for (name, suffix) in [
        (
            "Poly_prop_let",
            "def f (P : Prop) (h : P) : Nat :=\n  let _q : P := (fun (_ : Nat) => h) (Nat.succ Nat.zero)\n  Nat.zero\n",
        ),
        (
            "Poly_prop_beta",
            "def f (P : Prop) (h : P) : Nat :=\n  (fun (_ : P) => Nat.zero) ((fun (_ : Nat) => h) (Nat.succ Nat.zero))\n",
        ),
        (
            "Poly_prop_fn_arg",
            "def f (P : Prop) (g : P → Nat) (h : P) : Nat :=\n  g ((fun (_ : Nat) => h) (Nat.succ Nat.zero))\n",
        ),
        (
            "Nat_cases_prop",
            "inductive True : Prop where\n  | intro : True\ndef f (n : Nat) : Nat :=\n  (fun (_ : True) => n) (Nat.casesOn (motive := fun _ => True) n True.intro (fun _ => True.intro))\n",
        ),
    ] {
        let entry = root.join(format!("{name}.lean"));
        std::fs::write(&entry, format!("{erased_preamble}{suffix}")).unwrap();
        let (pin_code, pin_stdout) =
            pinned(&lib, &entry).expect("pinned Reference lean executable must exist");
        let (ours_code, ours_stdout, ours_stderr) = ours(&empty_lib, &root, &entry);
        assert_eq!(pin_code, 0, "{name} pin: {pin_stdout}");
        assert_eq!(ours_code, 0, "{name} ours: {ours_stdout}{ours_stderr}");
        assert!(ours_stderr.is_empty(), "{name} ours stderr: {ours_stderr}");
        assert_eq!(ours_stdout, pin_stdout, "{name}: stdout diverged from pin");
    }

    // Negative control: `-o` on A1 must fail and publish no `.olean` artifact.
    let a1_path = root.join("A1.lean");
    let olean_out = root.join("A1.olean");
    let compile = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg("-o")
        .arg(&olean_out)
        .arg(&a1_path)
        .env("LEAN_PATH", &empty_lib)
        .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
        .output()
        .expect("run installed lean -o");
    assert_eq!(compile.status.code(), Some(1), "A1 -o: {compile:?}");
    assert!(
        !olean_out.exists(),
        "failed prelude constructions must not emit an .olean artifact"
    );
}
