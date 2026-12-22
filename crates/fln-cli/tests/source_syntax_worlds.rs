//! `#guard`, `guard_target` and `fail_if_success` exist only where their declaring module is
//! imported. Each is syntax a module adds, a `ParserDescr` constant named after its kind:
//! - `Lean.Parser.Command.guardCmd` and `Lean.Parser.Tactic.guardTarget` from `Init/Guard.lean`;
//! - `Lean.Parser.Tactic.failIfSuccess` from `Init/Tactics.lean`.
//!
//! In a world whose imports do not reach that module, the pin reads `#guard` as an unknown token
//! and the tactics as unknown tactics. The rule is the one `#guard_msgs` and the tactic `sorry`
//! follow (fln-guard-msgs-lls1). Every program here was run through the pinned `lean` v4.32.0
//! with the same header first (2026-10-11), with the same verdict.
#![forbid(unsafe_code)]
use std::path::{Path, PathBuf};
use std::process::Command;

fn pinned_lib() -> Option<PathBuf> {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME").map(|home| {
                PathBuf::from(home)
                    .join(".elan/toolchains")
                    .join(format!("leanprover--lean4---{}", fln::OLEAN_PIN_TAG))
                    .join("lib/lean")
            })
        })
        .filter(|lib| lib.join("Init/Guard.olean").is_file());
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
        "fln-syntax-worlds-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos(),
    ));
    std::fs::create_dir(&path).unwrap();
    path
}

/// The drop-in `lean` on `header` + `program`: its exit code.
fn lean(lib: &Path, root: &Path, name: &str, header: &str, program: &str) -> i32 {
    let entry = root.join(format!("{name}.lean"));
    std::fs::write(&entry, format!("{header}{program}")).unwrap();
    Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&entry)
        .env("LEAN_PATH", lib)
        .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
        .output()
        .expect("run the installed lean")
        .status
        .code()
        .expect("normal process exit")
}

#[test]
fn guard_syntax_exists_where_its_module_is_imported() {
    let Some(lib) = pinned_lib() else { return };
    let root = workspace();
    for (name, header, program, accepted) in [
        (
            "guard_core",
            "prelude\nimport Init.Core\n",
            "#guard 1 + 1 == 2\n",
            false,
        ),
        (
            "guard_guard",
            "prelude\nimport Init.Guard\n",
            "#guard 1 + 1 == 2\n",
            true,
        ),
        (
            "target_core",
            "prelude\nimport Init.Core\n",
            "theorem t : 1 = 1 := by\n  guard_target = 1 = 1\n  rfl\n",
            false,
        ),
        (
            "target_prelude",
            "prelude\nimport Init.Prelude\n",
            "theorem t : True := by\n  guard_target = True\n  exact True.intro\n",
            false,
        ),
        // `Tactic.elabTerm` synthesizes the guard's numerals, defaults included, before comparing.
        (
            "target_guard",
            "prelude\nimport Init.Guard\n",
            "theorem t : 1 = 1 := by\n  guard_target = 1 = 1\n  rfl\n",
            true,
        ),
        (
            "target_guard_syntactic",
            "prelude\nimport Init.Guard\n",
            "theorem t : 2 + 3 = 5 := by\n  guard_target =ₛ 2 + 3 = 5\n  rfl\n",
            true,
        ),
        (
            "target_guard_mismatch",
            "prelude\nimport Init.Guard\n",
            "theorem t : 2 + 3 = 5 := by\n  guard_target =ₛ 5 = 5\n  rfl\n",
            false,
        ),
        (
            "target_guard_defeq",
            "prelude\nimport Init.Guard\n",
            "theorem t : 2 + 3 = 5 := by\n  guard_target =~ 5 = 5\n  rfl\n",
            true,
        ),
        (
            "fail_if_success_prelude",
            "prelude\nimport Init.Prelude\n",
            "theorem t : True := by\n  fail_if_success exact False.elim\n  exact True.intro\n",
            false,
        ),
        (
            "fail_if_success_core",
            "prelude\nimport Init.Core\n",
            "theorem t : True := by\n  fail_if_success exact False.elim\n  exact True.intro\n",
            true,
        ),
    ] {
        let code = lean(&lib, &root, name, header, program);
        assert_eq!(code == 0, accepted, "{name}: {header}{program}");
    }
}

/// Operators and `∃` are notations of `Init.Notation` and `Init.NotationExtra`, whose tokens a
/// `prelude` file sees only through its imports: where they are not imported the pin reads `+`
/// as "unexpected token '+'" and `∃` as "expected token". Each program was run through the
/// pinned `lean` v4.32.0 with the same header first (2026-10-22), with the same verdict.
#[test]
fn a_prelude_file_reads_only_the_notation_its_imports_declare() {
    let Some(lib) = pinned_lib() else { return };
    let root = workspace();
    let plus = "theorem two_plus_two : 2 + 2 = 4 := rfl\n";
    let exists = "theorem t : ∃ n : Nat, n = n := ⟨0, rfl⟩\n";
    for (name, header, program, accepted) in [
        (
            "plus_prelude",
            "prelude\nimport Init.Prelude\n",
            plus,
            false,
        ),
        ("plus_core", "prelude\nimport Init.Core\n", plus, true),
        ("exists_core", "prelude\nimport Init.Core\n", exists, false),
        (
            "exists_extra",
            "prelude\nimport Init.NotationExtra\n",
            exists,
            true,
        ),
    ] {
        let code = lean(&lib, &root, name, header, program);
        assert_eq!(code == 0, accepted, "{name}: {header}{program}");
    }
}

/// `[a, b]` is `Init.Data.List.Notation`'s syntax and `xs[i]` is `Init.GetElem`'s. Over
/// `prelude` + `import Init.Core` neither is in scope, and the pin reads a `[` in a term only as
/// an instance binder of an arrow, `[C α] → β` (`Term.depArrow`). Each program's verdict is the
/// pinned v4.32.0's (2026-10-23).
#[test]
fn list_and_index_brackets_read_only_where_their_module_is_imported() {
    let Some(lib) = pinned_lib() else { return };
    let root = workspace();
    let core = "prelude\nimport Init.Core\n";
    let list = "def l : List Nat := [1, 2]\n";
    let index = "def g (xs : List Nat) (h : 0 < xs.length) : Nat := xs[0]\n";
    let pattern = "def p3 : List Nat → Nat\n  | x@(y :: ys) => 0\n  | [] => 1\n";
    for (name, header, program, accepted) in [
        ("list_core", core, list, false),
        (
            "list_notation",
            "prelude\nimport Init.Data.List.Notation\n",
            list,
            true,
        ),
        ("index_core", core, index, false),
        (
            "index_getelem",
            "prelude\nimport Init.GetElem\n",
            index,
            true,
        ),
        ("pattern_core", core, pattern, false),
        (
            "pattern_notation",
            "prelude\nimport Init.Data.List.Notation\n",
            pattern,
            true,
        ),
        (
            "instance_arrow_core",
            core,
            "def f (g : [Inhabited Nat] → Nat) : Nat := g\n",
            true,
        ),
    ] {
        let code = lean(&lib, &root, name, header, program);
        assert_eq!(code == 0, accepted, "{name}: {header}{program}");
    }
}

/// The `·` tactic is `Init.NotationExtra`'s syntax (`syntax (name := cdot) cdotTk
/// tacticSeqIndentGt : tactic`), while `focus` is `Init.Tactics`', which `Init.Core` already
/// imports. Over `prelude` + `import Init.SimpLemmas` the pin ends the `by` block at the first `·`
/// ("unexpected token '·'; expected command") and reports the goals left open. Each program's
/// verdict is the pinned v4.32.0's (2026-10-23).
#[test]
fn the_cdot_tactic_reads_only_where_its_module_is_imported() {
    let Some(lib) = pinned_lib() else { return };
    let root = workspace();
    let dot = "example {A : Prop} (h : A) : A ∧ A := by\n  constructor\n  · exact h\n  · exact h\n";
    let focus = "example {A : Prop} (h : A) : A ∧ A := by\n  constructor\n  focus exact h\n  focus exact h\n";
    for (name, header, program, accepted) in [
        (
            "cdot_simp_lemmas",
            "prelude\nimport Init.SimpLemmas\n",
            dot,
            false,
        ),
        (
            "cdot_notation_extra",
            "prelude\nimport Init.NotationExtra\n",
            dot,
            true,
        ),
        (
            "focus_simp_lemmas",
            "prelude\nimport Init.SimpLemmas\n",
            focus,
            true,
        ),
        ("focus_core", "prelude\nimport Init.Core\n", focus, true),
    ] {
        let code = lean(&lib, &root, name, header, program);
        assert_eq!(code == 0, accepted, "{name}: {header}{program}");
    }
}

/// Beads `fln-prelude-zero-import-grammar-beqx` and `fln-bare-prelude-init-commands-a1oz`:
/// at the drop-in `lean` door, a zero-import `prelude` file parses with the pin's empty
/// import closure (builtin-only tokens and syntax), and `calc` (term, tactic, conv) is
/// read only where `Init.NotationExtra` is in the import closure.
#[test]
fn zero_import_prelude_uses_builtin_grammar_and_calc_requires_notation_extra() {
    let Some(lib) = pinned_lib() else { return };
    let pinned = lib.parent().unwrap().parent().unwrap().join("bin/lean");
    assert!(pinned.is_file(), "missing pinned oracle: {pinned:?}");
    let root = workspace();
    let empty_lib = root.join("empty-lib");
    std::fs::create_dir(&empty_lib).unwrap();
    let records = root.join("records");

    let run_both = |name: &str, lean_path: &Path, source: &str| {
        let entry = root.join(format!("{name}.lean"));
        std::fs::write(&entry, source).unwrap();
        let pin = Command::new(&pinned)
            .arg(&entry)
            .env("LEAN_PATH", lean_path)
            .env("LEAN_BACKTRACE", "0")
            .output()
            .expect("run pinned lean");
        let ours = Command::new(env!("CARGO_BIN_EXE_lean"))
            .arg(&entry)
            .env("LEAN_PATH", lean_path)
            .env("FLN_IMPORT_REUSE_DIR", &records)
            .output()
            .expect("run installed lean");
        (pin, ours)
    };

    // G1 from beqx: `[L.nil]` is NOT a list literal in bare `prelude`; both pin and ours
    // refuse it with the exact same parse diagnostic on stdout.
    let (pin_g1, ours_g1) = run_both(
        "beqx_G1_list",
        &empty_lib,
        "prelude\ninductive L where\n  | nil : L\ndef y := [L.nil]\n",
    );
    assert_eq!(pin_g1.status.code(), Some(1), "{pin_g1:?}");
    assert_eq!(ours_g1.status.code(), Some(1), "{ours_g1:?}");
    assert!(ours_g1.stderr.is_empty(), "{ours_g1:?}");
    assert_eq!(
        String::from_utf8_lossy(&ours_g1.stdout),
        String::from_utf8_lossy(&pin_g1.stdout),
        "G1 stdout diverged from pin"
    );

    // G2 from beqx: bare `prelude` has neither `calc` nor `=`; neither pin nor ours accepts.
    let (pin_g2, ours_g2) = run_both(
        "beqx_G2_calc",
        &empty_lib,
        "prelude\ninductive Eq.{v} {α : Sort v} : α → α → Prop where\n  | refl (a : α) : Eq a a\ninductive L where\n  | nil : L\ntheorem t : Eq L.nil L.nil :=\n  calc\n    L.nil = L.nil := Eq.refl L.nil\n",
    );
    assert_ne!(pin_g2.status.code(), Some(0), "pin G2: {pin_g2:?}");
    assert_ne!(ours_g2.status.code(), Some(0), "ours G2: {ours_g2:?}");

    // `calc` term in `Init.Core` (lacking `Init.NotationExtra`) matches the pin byte-for-byte.
    let (pin_calc_core, ours_calc_core) = run_both(
        "beqx_calc_core",
        &lib,
        "prelude\nimport Init.Core\ntheorem t : 1 = 1 :=\n  calc\n    1 = 1 := rfl\n",
    );
    assert_eq!(pin_calc_core.status.code(), Some(1), "{pin_calc_core:?}");
    assert_eq!(ours_calc_core.status.code(), Some(1), "{ours_calc_core:?}");
    assert!(ours_calc_core.stderr.is_empty(), "{ours_calc_core:?}");
    assert_eq!(
        String::from_utf8_lossy(&ours_calc_core.stdout),
        String::from_utf8_lossy(&pin_calc_core.stdout),
        "calc_core stdout diverged from pin"
    );

    // `calc` term, tactic, and conv controls: refused without `Init.NotationExtra`,
    // accepted at both pin and ours when importing `Init.NotationExtra`.
    for (name, header, program, accepted) in [
        (
            "calc_tactic_core",
            "prelude\nimport Init.Core\n",
            "theorem t : 1 = 1 := by\n  calc\n    1 = 1 := rfl\n",
            false,
        ),
        (
            "calc_conv_core",
            "prelude\nimport Init.Conv\n",
            "theorem t : 1 = 1 := by\n  conv =>\n    lhs\n    calc\n      1 = 1 := rfl\n",
            false,
        ),
        (
            "calc_term_extra",
            "prelude\nimport Init.NotationExtra\n",
            "theorem t : 1 = 1 :=\n  calc\n    1 = 1 := rfl\n",
            true,
        ),
        (
            "calc_tactic_extra",
            "prelude\nimport Init.NotationExtra\n",
            "theorem t : 1 = 1 := by\n  calc\n    1 = 1 := rfl\n",
            true,
        ),
        (
            "calc_conv_extra",
            "prelude\nimport Init.NotationExtra\n",
            "theorem t : 1 = 1 := by\n  conv =>\n    lhs\n    calc\n      1 = 1 := rfl\n",
            true,
        ),
    ] {
        let (pin, ours) = run_both(name, &lib, &format!("{header}{program}"));
        assert_eq!(pin.status.success(), accepted, "{name} pin: {pin:?}");
        assert_eq!(ours.status.success(), accepted, "{name} ours: {ours:?}");
    }

    // a1oz: `#reduce` and `#guard` are Init syntax (`Init.Notation` and `Init.Guard`),
    // NOT builtin commands. In bare `prelude` neither is accepted or elaborated as a
    // command, while builtin `#check Prop` succeeds identically to the pin.
    for (name, source) in [
        ("a1oz_reduce_bare", "prelude\n#reduce Prop\n"),
        ("a1oz_guard_bare", "prelude\n#guard Prop\n"),
    ] {
        let (pin, ours) = run_both(name, &empty_lib, source);
        assert_eq!(pin.status.code(), Some(1), "{name} pin: {pin:?}");
        assert_ne!(ours.status.code(), Some(0), "{name} ours: {ours:?}");
        let combined = format!(
            "{}{}",
            String::from_utf8_lossy(&ours.stdout),
            String::from_utf8_lossy(&ours.stderr)
        );
        assert!(
            !combined.contains("not_def_eq") && combined.trim() != "Prop",
            "{name} must not elaborate Init command in bare prelude: {combined}"
        );
    }

    let (pin_check, ours_check) = run_both("a1oz_check_bare", &empty_lib, "prelude\n#check Prop\n");
    assert_eq!(pin_check.status.code(), Some(0), "{pin_check:?}");
    assert_eq!(ours_check.status.code(), Some(0), "{ours_check:?}");
    assert_eq!(
        String::from_utf8_lossy(&ours_check.stdout),
        String::from_utf8_lossy(&pin_check.stdout)
    );

    // `#reduce` is rejected in `Init.Prelude` and accepted in `Init.Core`.
    let (pin_red_pre, ours_red_pre) = run_both(
        "a1oz_reduce_prelude",
        &lib,
        "prelude\nimport Init.Prelude\n#reduce Prop\n",
    );
    assert_eq!(pin_red_pre.status.code(), Some(1), "{pin_red_pre:?}");
    assert_ne!(ours_red_pre.status.code(), Some(0), "{ours_red_pre:?}");
    let (pin_red_core, ours_red_core) = run_both(
        "a1oz_reduce_core",
        &lib,
        "prelude\nimport Init.Core\n#reduce Prop\n",
    );
    assert_eq!(pin_red_core.status.code(), Some(0), "{pin_red_core:?}");
    assert_eq!(ours_red_core.status.code(), Some(0), "{ours_red_core:?}");
    assert_eq!(
        String::from_utf8_lossy(&ours_red_core.stdout),
        String::from_utf8_lossy(&pin_red_core.stdout)
    );
}

/// Bead `fln-imported-scoped-syntax-not-activated-lr35`: imported `scoped syntax`
/// activates on every `open` form (`open`, `open ... in`, `open scoped`,
/// `open scoped ... in`, `open ... hiding`, `namespace`, relative `open`), agrees
/// with pinned Lean `v4.36.0` on supported expansions (`Std.Do.SPred.Notation`,
/// `List`, `Array`, `Int`, `Rat`, `BitVec`), and reports FL-INV-07 exit-5 capability
/// nonanswers (never exit-1 trailing-input or metavariable rejections) for unexpanded
/// scoped syntax (`Std.Do.PostCond`, `Lean.Order`) and `#check` queries.
#[test]
fn imported_scoped_syntax_activates_on_open_and_never_falsely_rejects() {
    let Some(lib) = pinned_lib() else { return };
    let pinned = lib.parent().unwrap().parent().unwrap().join("bin/lean");
    assert!(pinned.is_file(), "missing pinned oracle: {pinned:?}");
    let root = workspace();
    let records = root.join("records");
    let run_both = |name: &str, source: &str| {
        let entry = root.join(format!("{name}.lean"));
        std::fs::write(&entry, source).unwrap();
        let pin = Command::new(&pinned)
            .arg(&entry)
            .env("LEAN_PATH", &lib)
            .env("LEAN_BACKTRACE", "0")
            .output()
            .expect("run pinned lean");
        let ours = Command::new(env!("CARGO_BIN_EXE_lean"))
            .arg(&entry)
            .env("LEAN_PATH", &lib)
            .env("FLN_IMPORT_REUSE_DIR", &records)
            .output()
            .expect("run installed lean");
        (pin, ours)
    };

    // 1. Every `open` form activating `Std.Do` scoped syntax agrees with pin (exit 0).
    for (name, source) in [
        (
            "lr35_open_simple",
            "import Std.Do.SPred.Notation\nopen Std.Do\ndef p : SPred [] := ⌜True⌝\n",
        ),
        (
            "lr35_open_in",
            "import Std.Do.SPred.Notation\nopen Std.Do in\ndef p : Std.Do.SPred [] := ⌜True⌝\n",
        ),
        (
            "lr35_open_scoped",
            "import Std.Do.SPred.Notation\nopen scoped Std.Do\ndef p : Std.Do.SPred [] := ⌜True⌝\n",
        ),
        (
            "lr35_open_scoped_in",
            "import Std.Do.SPred.Notation\nopen scoped Std.Do in\ndef p : Std.Do.SPred [] := ⌜True⌝\n",
        ),
        (
            "lr35_open_hiding",
            "import Std.Do.SPred.Notation\nopen Std.Do hiding SPred\ndef p : Std.Do.SPred [] := ⌜True⌝\n",
        ),
        (
            "lr35_namespace",
            "import Std.Do.SPred.Notation\nnamespace Std.Do\ndef p : SPred [] := ⌜True⌝\nend Std.Do\n",
        ),
        (
            "lr35_open_relative",
            "import Std.Do.SPred.Notation\nopen Std\nopen Do\ndef p : SPred [] := ⌜True⌝\n",
        ),
        (
            "lr35_spred_full",
            "import Std.Do.SPred.Notation\n\
             open Std.Do\n\
             variable (P Q : SPred [])\n\
             variable (h : P ⊢ₛ Q)\n\
             def e1 : Prop := P ⊢ₛ Q\n\
             def e2 : Prop := ⊢ₛ P\n\
             def e3 : Prop := P ⊣⊢ₛ Q\n\
             def s1 : SPred [] := spred(P ∧ Q)\n\
             def s2 : SPred [] := spred(P ∨ Q)\n\
             def s3 : SPred [] := spred(¬ P)\n\
             def s4 : SPred [] := spred(P → Q)\n\
             def s5 : SPred [] := spred(P ↔ Q)\n\
             def s6 : SPred [] := spred(∀ _ : Nat, P)\n\
             def s7 : SPred [] := spred(∀ (_ x : Nat), P)\n\
             def s8 : SPred [] := spred(∃ (_ : Nat), P)\n\
             def s9 : SPred [] := spred(term(P))\n\
             example (h : P ⊢ₛ Q) : P ⊢ₛ Q := h\n",
        ),
        (
            "lr35_init_scoped",
            "open List in\ndef p1 : Prop := [1] <+ [1, 2]\n\
             open List in\ndef p2 : Prop := [1] ~ [1]\n\
             open Array in\ndef p3 : Prop := #[1] ~ #[1]\n\
             open Int in\ndef p4 : Int := -[0+1]\n\
             open Rat in\ndef p5 : Rat := (1 : Int) /. (2 : Nat)\n\
             open BitVec in\ndef p6 : BitVec 2 := (1 : Nat)#'(by decide : 1 < 2 ^ 2)\n",
        ),
    ] {
        let (pin, ours) = run_both(name, source);
        assert_eq!(pin.status.code(), Some(0), "{name} pin: {pin:?}");
        assert_eq!(ours.status.code(), Some(0), "{name} ours: {ours:?}");
        assert!(ours.stderr.is_empty(), "{name} stderr: {ours:?}");
    }

    // 2. Pin-rejected `spred(∀ ...)` edge shapes stay rejected at both pin and ours.
    for (name, source) in [
        (
            "lr35_spred_forall_lone_paren_hole",
            "import Std.Do.SPred.Notation\nopen Std.Do\nvariable (P : SPred [])\ndef s : SPred [] := spred(∀ (_ : Nat), P)\n",
        ),
        (
            "lr35_spred_forall_ident_then_hole",
            "import Std.Do.SPred.Notation\nopen Std.Do\nvariable (P : SPred [])\ndef s : SPred [] := spred(∀ (x _ : Nat), P)\n",
        ),
    ] {
        let (pin, ours) = run_both(name, source);
        assert_eq!(pin.status.code(), Some(1), "{name} pin: {pin:?}");
        assert_eq!(ours.status.code(), Some(1), "{name} ours: {ours:?}");
    }

    // 3. The native expansions also work in queries whose implicit parameters
    //    remain unknown. The query is checked parametrically and prints its type.
    for (name, source) in [
        (
            "lr35_row1_check_pure",
            "import Std.Do.SPred.Notation\nopen Std.Do\n#check ⌜True⌝\n",
        ),
        (
            "lr35_row2_check_pure_in",
            "import Std.Do.SPred.Notation\nopen Std.Do in\n#check ⌜True⌝\n",
        ),
        (
            "lr35_row4_check_entails",
            "import Std.Do.SPred.Notation\nopen Std.Do\nvariable (P Q : SPred [])\n#check P ⊢ₛ Q\n",
        ),
        // `⌜…⌝` and `⊢ₛ` as their unexpanders print them: the tautology form, both
        // precedences, a bare `fun` operand, and the applications they decline.
        (
            "lr35_spred_printing",
            "import Std.Do.SPred.Notation\n\
             open Std.Do\n\
             variable (P Q : SPred []) (R : SPred [Nat]) (p : Prop)\n\
             #check ⊢ₛ P\n\
             #check (P ⊢ₛ Q) → p\n\
             #check p → (P ⊢ₛ Q)\n\
             #check ¬ (P ⊢ₛ Q)\n\
             #check p ∧ (⊢ₛ Q)\n\
             #check ⌜p ∧ 1 = 1⌝ ⊢ₛ P\n\
             #check (⌜p⌝ : SPred [Nat]) 3\n\
             #check (R ⊢ₛ fun _ => ⌜p⌝) ∧ p\n\
             #check (fun x => ⌜x = 3⌝ : SPred [Nat])\n\
             #check @SPred.pure\n\
             #check SPred.entails P\n\
             set_option pp.notation false in\n\
             #check P ⊢ₛ Q\n",
        ),
    ] {
        let (pin, ours) = run_both(name, source);
        assert_eq!(pin.status.code(), Some(0), "{name} pin: {pin:?}");
        assert_eq!(ours.status.code(), Some(0), "{name} ours: {ours:?}");
        assert!(ours.stderr.is_empty(), "{name} stderr: {ours:?}");
        assert!(!ours.stdout.is_empty(), "{name} stdout: {ours:?}");
        assert_eq!(
            String::from_utf8_lossy(&ours.stdout),
            String::from_utf8_lossy(&pin.stdout),
            "{name}"
        );
    }

    // An imported macro without a native expansion is still a capability nonanswer.
    let (pin, ours) = run_both(
        "lr35_unexpanded_postcond_entails",
        "import Std.Do.PostCond\nopen Std.Do\nvariable (P Q : PostCond Nat (.arg Nat .pure))\n#check P ⊢ₚ Q\n",
    );
    assert_eq!(pin.status.code(), Some(0), "pin: {pin:?}");
    assert_eq!(ours.status.code(), Some(5), "ours: {ours:?}");
    assert!(ours.stdout.is_empty(), "stdout: {ours:?}");
    assert!(
        String::from_utf8_lossy(&ours.stderr).contains("lean: capability:"),
        "stderr: {ours:?}"
    );

    // 4. Scoped syntax is NOT active without `open`, under `open (only)`, `open renaming`,
    //    or after `open ... in` expires.
    for (name, source) in [
        (
            "lr35_no_open",
            "import Std.Do.SPred.Notation\n#check ⌜True⌝\n",
        ),
        (
            "lr35_open_only",
            "import Std.Do.SPred.Notation\nopen Std.Do (SPred)\n#check ⌜True⌝\n",
        ),
        (
            "lr35_open_in_expires",
            "import Std.Do.SPred.Notation\nopen Std.Do in\ndef p : Std.Do.SPred [] := ⌜True⌝\ndef q : Std.Do.SPred [] := ⌜True⌝\n",
        ),
    ] {
        let (pin, ours) = run_both(name, source);
        assert_eq!(pin.status.code(), Some(1), "{name} pin: {pin:?}");
        assert_ne!(ours.status.code(), Some(0), "{name} ours: {ours:?}");
    }
}
