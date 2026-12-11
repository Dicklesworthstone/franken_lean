//! A file's own notation, end to end: declared, parsed in the commands after it, expanded with
//! the pin's hygiene, elaborated and kernel-checked (bead `franken_lean-z8j.1.10`, stage 4).
//!
//! The original programs' verdicts were taken from the pinned `lean` (v4.32.0) on
//! 2026-10-09 first. Later native regression cells identify their scope below.
#![forbid(unsafe_code)]
use fln::{
    Budget, Engine, EngineAdmissionLimits, EngineExecutionLimits, KVMap, SourceCheckError,
    SourceCheckLimits, VmExit,
};

fn check(source: &str) -> Result<usize, SourceCheckError> {
    let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    let engine = Engine::with_source_seed(limits)
        .unwrap()
        .into_complete()
        .unwrap();
    engine
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        )
        .map(|outcome| outcome.into_complete().unwrap().theorems)
}

fn accepted(source: &str) {
    let theorems = check(source).unwrap_or_else(|error| panic!("{source}\n{error:?}"));
    assert_eq!(theorems, 1, "{source}");
}

fn refused(source: &str) -> SourceCheckError {
    match check(source) {
        Ok(_) => panic!("the pin refuses this program:\n{source}"),
        Err(error) => error,
    }
}

const ADD: &str = "def myAdd (a b : Nat) : Nat := Nat.add a b\n";

/// Native regression: a whole syntax sequence may end in a bounded term,
/// not only a single-symbol/single-argument prefix. No fresh oracle run claimed.
#[test]
fn multi_argument_macro_sequences_reach_checked_elaboration() {
    for declaration in [
        "macro \"combine \" x:term:max y:term:max : term => `(Nat.add $x $y)",
        "macro \"combine \" x:term:max \" and \" y:term:max : term => `(Nat.add $x $y)",
    ] {
        let call = if declaration.contains(" and ") {
            "combine (4 : Nat) and (5 : Nat)"
        } else {
            "combine (4 : Nat) (5 : Nat)"
        };
        accepted(&format!(
            "{declaration}\ntheorem result : ({call}) + 6 = 15 := rfl\n"
        ));
        assert!(
            check(&format!(
                "{declaration}\ntheorem wrong : ({call}) = 8 := rfl\n"
            ))
            .is_err()
        );
        assert!(
            check(&format!(
                "{declaration}\ndef missing : Nat := combine (4 : Nat)\n"
            ))
            .is_err()
        );
    }
}

/// Native regression: a missing function coercion on the source seed cannot
/// prove that one syntax reading is impossible in the pin's environment.
#[test]
fn overloaded_notation_does_not_guess_when_a_function_reading_is_undetermined() {
    for declarations in [
        "notation \"pickFn\" => Nat.zero\nnotation \"pickFn\" => Nat.succ\n",
        "notation \"pickFn\" => Nat.succ\nnotation \"pickFn\" => Nat.zero\n",
    ] {
        let error = check(&format!("{declarations}def picked : Nat := pickFn 4\n"))
            .expect_err("an incomplete coercion search cannot resolve a choice");
        assert!(
            format!("{error:?}").contains("SyntaxChoiceUndetermined"),
            "{error:?}"
        );
    }
}

#[test]
fn equal_successful_syntax_readings_are_still_ambiguous() {
    let error = refused(
        "notation \"ambiguous!\" => Nat.zero\n\
         notation \"ambiguous!\" => Nat.zero\n\
         def picked : Nat := ambiguous!\n",
    );
    assert!(
        format!("{error:?}").contains("AmbiguousSyntax"),
        "{error:?}"
    );
}

#[test]
fn an_undetermined_syntax_reading_cannot_be_silently_discarded() {
    // The source seed lacks the pin's imported coercion instances. A type
    // mismatch on that seed is not evidence that the other reading fails
    // in Lean's environment, just as for an overloaded identifier.
    let error = check(
        "notation \"maybeNat!\" => Nat.zero\n\
         notation \"maybeNat!\" => True\n\
         def picked : Nat := maybeNat!\n",
    )
    .expect_err("the seed cannot rule out a coercion from another syntax reading");
    assert!(
        format!("{error:?}").contains("SyntaxChoiceUndetermined"),
        "{error:?}"
    );
}

/// `infixl`, `prefix` and a bracketed `notation`: accepted at the pin (exit 0).
#[test]
fn declared_notation_elaborates_through_its_expansion() {
    accepted(&format!(
        "{ADD}infixl:65 \" +++ \" => myAdd\ntheorem t : (2 : Nat) +++ 3 = 5 := rfl\n"
    ));
    accepted(
        "def neg2 (a : Nat) : Nat := Nat.add a a\nprefix:max \"√\" => neg2\n\
         theorem p : √(2 : Nat) = 4 := rfl\n",
    );
    accepted("notation \"⟪\" x \"⟫\" => Nat.add x x\ntheorem d : ⟪(3 : Nat)⟫ = 6 := rfl\n");
}

/// An operator with both spellings (`unicode(" ⊕⊕ ", " +|+ ")`, as Init/Notation.lean declares `≤`
/// and `∧`): either spelling is the notation (the pin accepts both), and the expansion is still
/// checked (the pin: "Not a definitional equality").
#[test]
fn a_unicode_operator_elaborates_under_both_spellings() {
    let declared = format!("{ADD}infixl:65 unicode(\" ⊕⊕ \", \" +|+ \") => myAdd\n");
    accepted(&format!(
        "{declared}theorem t : (2 : Nat) ⊕⊕ 3 = 5 := rfl\n"
    ));
    accepted(&format!(
        "{declared}theorem t : (2 : Nat) +|+ 3 = 5 := rfl\n"
    ));
    refused(&format!(
        "{declared}theorem t : (2 : Nat) +|+ 3 = 6 := rfl\n"
    ));
}

/// A template's name means what it meant where the notation was declared: the theorem's binder
/// `myAdd` does not capture it (the pin accepts, with an unused-variable warning).
#[test]
fn a_template_name_is_not_captured_by_a_binder_at_the_use() {
    accepted(&format!(
        "{ADD}infixl:65 \" +++ \" => myAdd\n\
         theorem t (myAdd : Nat → Nat → Nat) : (2 : Nat) +++ 3 = 5 := rfl\n"
    ));
}

/// The expansion is checked like any term: a false equation is refused (the pin: "Not a
/// definitional equality").
#[test]
fn an_expanded_false_equation_is_refused() {
    refused(&format!(
        "{ADD}infixl:65 \" +++ \" => myAdd\ntheorem t : (2 : Nat) +++ 3 = 6 := rfl\n"
    ));
}

/// The quotation precheck: the pin refuses `infixl … => nope` at the declaration ("Unknown
/// identifier `nope` at quotation precheck"), used or not.
#[test]
fn an_unknown_template_name_is_refused_at_the_declaration() {
    let error = refused("infixl:65 \" +++ \" => nope\ntheorem x : (1 : Nat) = 1 := rfl\n");
    assert!(
        matches!(&error, SourceCheckError::Command { command: 0, .. }),
        "{error:?}"
    );
}

/// `scoped` notation is active inside its namespace and gone after its `end` (the pin refuses
/// the use outside: "unexpected token '+'").
#[test]
fn scoped_notation_lives_in_its_namespace() {
    accepted(
        "namespace Foo\nscoped infixl:65 \" +++ \" => Nat.add\n\
         theorem s : (2 : Nat) +++ 3 = 5 := rfl\nend Foo\n",
    );
    refused(
        "namespace Foo\nscoped infixl:65 \" +++ \" => Nat.add\nend Foo\n\
         theorem s : (2 : Nat) +++ 3 = 5 := rfl\n",
    );
}

/// The pin-accepted binding template now goes through lexical pre-resolution,
/// hygienic expansion and the same theorem admission path as nonbinding notation.
#[test]
fn a_template_that_binds_names_is_checked_and_admitted() {
    accepted(
        "notation \"⟪\" x \"⟫\" => (fun y => Nat.add y y) x\ntheorem w : ⟪(2 : Nat)⟫ = 4 := rfl\n",
    );
}

/// A token the file declares is one in the commands after it, on the execute path (`lean`'s) too:
/// the pin prints 42.
#[test]
fn a_declared_token_lexes_in_the_commands_after_it_when_executing() {
    let limits = EngineExecutionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    let engine = Engine::with_source_seed(EngineAdmissionLimits::new(limits.kernel))
        .unwrap()
        .into_complete()
        .unwrap();
    let completed = engine
        .execute_source_commands_with_checks(
            "def double (n : Nat) : Nat := 2 * n\nnotation \"⟪\" n \"⟫\" => double n\n#eval ⟪21⟫\n"
                .as_bytes(),
            &KVMap::new(),
            limits,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let VmExit::Returned(returned) = &completed.batch.executions.last().unwrap().exit else {
        panic!("VM return")
    };
    assert_eq!(
        fln_vm::interpreter::nat_decimal(&returned.value).as_deref(),
        Some("42")
    );
}

/// Before its declaration the token is none: the pin refuses the use ("expected token") at the
/// first command.
#[test]
fn a_use_before_the_declaration_is_refused() {
    let error =
        refused("theorem early : ⟪(2 : Nat)⟫ = 4 := rfl\nnotation \"⟪\" n \"⟫\" => Nat.add n n\n");
    assert!(
        matches!(&error, SourceCheckError::Command { command: 0, .. }),
        "{error:?}"
    );
}

/// Only the file's own syntax is entered here: Init's `{}` notation is not, so `{}` is still the
/// structure instance beside a declared notation (the pin accepts, resolving its `choice`).
#[test]
fn a_structure_instance_reads_as_before_beside_a_declared_notation() {
    let source = "structure C where\n  x : Nat := 3\nnotation \"⟪\" n \"⟫\" => Nat.add n n\n\
                  def c : C := {}\ntheorem t : c.x = 3 := rfl\ntheorem u : ⟪(2 : Nat)⟫ = 4 := rfl\n";
    let theorems = check(source).unwrap_or_else(|error| panic!("{source}\n{error:?}"));
    assert_eq!(theorems, 2, "{source}");
}

/// A template's names mean what they meant where the notation was declared (the quotation's
/// pre-resolution): `X` is `A.foo` after `end A`, a root `foo` notwithstanding. The pin refuses
/// `X = 2` ("Not a definitional equality") and accepts `X = 1`.
#[test]
fn a_template_name_keeps_the_declaration_it_named_where_declared() {
    let prefix =
        "namespace A\ndef foo : Nat := 1\nnotation \"X\" => foo\nend A\ndef foo : Nat := 2\n";
    refused(&format!("{prefix}theorem t : X = 2 := rfl\n"));
    accepted(&format!("{prefix}theorem t : X = 1 := rfl\n"));
}

/// A `macro`, a tactic `macro`, and `syntax` with its `macro_rules` expand where they are used,
/// as at the pin (which accepts all three theorems).
#[test]
fn macros_expand_where_they_are_used() {
    let source = "def myAdd (a b : Nat) : Nat := Nat.add a b\n\
                  macro \"dbl \" x:term:max : term => `(myAdd $x $x)\n\
                  theorem t : dbl (3 : Nat) = 6 := rfl\n\
                  macro \"my_rfl\" : tactic => `(tactic| rfl)\n\
                  theorem u : (2 : Nat) = 2 := by my_rfl\n\
                  syntax \"trip \" term:max : term\n\
                  macro_rules | `(trip $x) => `(myAdd $x (myAdd $x $x))\n\
                  theorem v : trip (2 : Nat) = 6 := rfl\n";
    let theorems = check(source).unwrap_or_else(|error| panic!("{source}\n{error:?}"));
    assert_eq!(theorems, 3, "{source}");
    refused(
        "def myAdd (a b : Nat) : Nat := Nat.add a b\n\
         macro \"dbl \" x:term:max : term => `(myAdd $x $x)\n\
         theorem t : dbl (3 : Nat) = 7 := rfl\n",
    );
}

/// A macro's names are not prechecked (the pin accepts an unused `nope`, and refuses it where
/// it is used), and they are pre-resolved where the macro is declared (the pin refuses `X = 2`:
/// `X` is `A.foo`).
#[test]
fn macro_names_are_resolved_where_declared_and_checked_where_used() {
    accepted("macro \"foo\" : term => `(nope)\ntheorem x : True := True.intro\n");
    refused("macro \"use_foo\" : term => `(nope)\ntheorem x : use_foo = 1 := rfl\n");
    refused(
        "namespace A\ndef foo : Nat := 1\nmacro \"X\" : term => `(foo)\nend A\n\
         def foo : Nat := 2\ntheorem t : X = 2 := rfl\n",
    );
}

/// The pin tries a kind's rules newest first: the second registration gives 6.
/// Reject the old result rather than treating both expansions as valid.
#[test]
fn a_second_rule_for_one_kind_takes_precedence_over_the_first() {
    let source = r#"
def myAdd (a b : Nat) : Nat := Nat.add a b
syntax "trip " term:max : term
macro_rules | `(trip $x) => `(myAdd $x $x)
macro_rules | `(trip $x) => `(myAdd $x (myAdd $x $x))
theorem v : trip (2 : Nat) = 6 := rfl
"#;
    accepted(source);
    refused(&source.replace("= 6 := rfl", "= 4 := rfl"));
}

#[test]
fn macro_bodies_compose_returned_captures_and_monadic_quotations() {
    let source = r#"
macro "pass! " x:term : term => return x
macro "increment! " x:term : term => do
  let saved := x
  let result ← `(Nat.add $saved 1)
  return result
macro "twice! " x:term : term => do
  let result := `(Nat.add $x $x)
  result
def constructed : Nat := increment! (twice! (pass! 20))
theorem value : constructed = 41 := rfl
"#;
    accepted(source);
    refused(&source.replace("constructed = 41", "constructed = 42"));
    let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    let engine = Engine::with_source_seed(limits)
        .unwrap()
        .into_complete()
        .unwrap();
    let source = format!("{source}\n#eval constructed");
    let result = engine
        .execute_source_commands_with_checks(
            source.as_bytes(),
            &KVMap::new(),
            EngineExecutionLimits::new(limits.kernel),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let VmExit::Returned(value) = &result.batch.executions.last().unwrap().exit else {
        panic!("compiled macro result did not return");
    };
    assert_eq!(
        fln_vm::interpreter::nat_decimal(&value.value).as_deref(),
        Some("41")
    );
}

#[test]
fn constructed_macro_values_keep_shadowing_and_generated_binder_hygiene() {
    accepted(
        r#"
macro "bindAndUse! " x:term : term => do
  let saved := x
  let x ← `(Nat.add $x 1)
  let output ← `(let saved : Nat := $x; Nat.add saved $saved)
  return output
def saved : Nat := 20
theorem value : (bindAndUse! saved) = 41 := rfl
"#,
    );
    accepted(
        r#"
syntax "chooseBody! " term : term
macro_rules | `(chooseBody! $x) => do { let output := x; return output }
macro_rules | `(chooseBody! 0) => do { let output ← `(42); return output }
theorem value : Nat.add (chooseBody! 0) (chooseBody! 1) = 43 := rfl
"#,
    );
}

#[test]
fn malformed_or_effectful_macro_bodies_cannot_replace_an_existing_meaning() {
    for body in [
        "return `(Nat.add $x 1)",
        "do { let y ← x; return y }",
        "do { let y := `(Nat.add $x 1); return y }",
        "do { Lean.Macro.throwUnsupported; return x }",
        "do { let mut y := x; return y }",
        "do { let y ← (do { let privateValue := x; return privateValue }); return privateValue }",
    ] {
        refused(&format!(
            "syntax \"blockedBody! \" term : term\n\
             macro_rules | `(blockedBody! $x) => `($x)\n\
             macro_rules | `(blockedBody! $x) => {body}\n\
             theorem mustNotKeepOldMeaning : blockedBody! (42 : Nat) = 42 := rfl"
        ));
    }
    refused(
        r#"
def pure (n : Nat) : Nat := n
macro "shadowedPure! " x:term : term => pure x
theorem mustNotRunBuiltinPure : shadowedPure! (42 : Nat) = 42 := rfl
"#,
    );
    accepted(
        r#"macro "recoveredBody! " x:term : term => do { let y := x; return y }
theorem recovered : recoveredBody! (42 : Nat) = 42 := rfl"#,
    );
}
