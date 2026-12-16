//! Differential and behavioral tests for `cases_eliminator`, `induction_eliminator`
//! and `elab_as_elim` (beads `fln-custom-eliminator-attributes-bvun` and
//! `fln-custom-eliminator-attributes-test-lw3j`).
#![forbid(unsafe_code)]
use fln::source_check::SourceFileCheck;
use fln::source_check::modules::persisted::{PersistedModules, SourceModuleKey, SourceModuleStore};
use fln::source_check::modules::reuse::CheckerIdentity;
use fln::source_check::modules::{
    SourceModuleCacheLimits, SourceModuleCheckLimits, SourceModuleSession,
};
use fln::{
    Budget, ConstantInfo, Engine, EngineAdmissionLimits, Expr, ExprNode, KVMap, Name,
    OleanWriteBudget, Outcome, SourceCheckError, SourceCheckLimits, SourceModuleInput,
};
use std::cell::RefCell;
use std::collections::{BTreeMap, HashSet};

fn limits() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
}

fn base() -> Engine {
    Engine::with_source_seed(limits())
        .unwrap()
        .into_complete()
        .unwrap()
}

fn checked(engine: &Engine, source: &str) -> SourceFileCheck {
    engine
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .unwrap()
}

fn check(source: &str) -> SourceFileCheck {
    checked(&base(), source)
}

fn reject_in(engine: &Engine, source: &str) -> SourceCheckError {
    let options = KVMap::new();
    let before = engine.logical_root(&options);
    let before_custom = fln_elab::custom_eliminators::read(engine.environment()).unwrap();
    let before_elab = fln_elab::eliminator_tags::read(
        engine.environment(),
        fln_elab::eliminator_tags::TagKind::ElabAsElim,
    )
    .unwrap();
    let error = engine
        .check_source_files(
            &[source.as_bytes()],
            &options,
            SourceCheckLimits::new(limits()),
        )
        .unwrap_err();
    assert_eq!(before, engine.logical_root(&options));
    assert_eq!(
        before_custom,
        fln_elab::custom_eliminators::read(engine.environment()).unwrap()
    );
    assert_eq!(
        before_elab,
        fln_elab::eliminator_tags::read(
            engine.environment(),
            fln_elab::eliminator_tags::TagKind::ElabAsElim,
        )
        .unwrap()
    );
    error
}

fn expr_mentions_const(root: &Expr, target: &Name) -> bool {
    let mut stack = vec![root];
    let mut seen = HashSet::new();
    while let Some(expr) = stack.pop() {
        if !seen.insert(expr.allocation_identity()) {
            continue;
        }
        match expr.node() {
            ExprNode::Const { name, .. } if name == target => return true,
            ExprNode::App { f, a } => stack.extend([f, a]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => stack.extend([binder_type, body]),
            ExprNode::LetE {
                type_, value, body, ..
            } => stack.extend([type_, value, body]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => stack.push(expr),
            _ => {}
        }
    }
    false
}

fn decl_body<'a>(engine: &'a Engine, name: &str) -> &'a Expr {
    let n = Name::from_components(name.split('.'));
    match engine
        .environment()
        .find(&n)
        .unwrap_or_else(|| panic!("missing declaration {name}"))
    {
        ConstantInfo::Defn(def) => &def.value,
        ConstantInfo::Thm(thm) => &thm.value,
        other => panic!("expected def or thm for {name}, got {other:?}"),
    }
}

fn n(name: &str) -> Name {
    Name::from_components(name.split('.'))
}

#[test]
fn the_six_observed_prelude_cases_and_decidable_tactics_match_the_pin() {
    let prelude = include_str!("../../../vendor/lean4-src/src/Init/Prelude.lean");
    let doc_and_decl = "/--\nThe default eliminator for `Decidable`, using `isFalse` and `isTrue`.\n-/\n@[cases_eliminator, induction_eliminator, elab_as_elim]\nabbrev Decidable.falseTrueCases {p : Prop} {motive : Decidable p → Sort u}\n    (isFalse : ∀ h, motive (isFalse h)) (isTrue : ∀ h, motive (isTrue h))\n    (t : Decidable p) : motive t :=\n  t.casesOn fun x => x.casesOn isFalse isTrue";
    let start = prelude
        .find(doc_and_decl)
        .expect("pinned Prelude Decidable.falseTrueCases");
    let end = start + doc_and_decl.len();
    let prefix = &prelude[..start];
    let body_only = doc_and_decl
        .strip_prefix("/--\nThe default eliminator for `Decidable`, using `isFalse` and `isTrue`.\n-/\n@[cases_eliminator, induction_eliminator, elab_as_elim]\n")
        .unwrap();

    let run_prelude = |source: &str| {
        let mod_name = n("Init.Prelude");
        Engine::builder()
            .build_empty()
            .check_source_modules(
                &[SourceModuleInput {
                    name: &mod_name,
                    source: source.as_bytes(),
                }],
                &mod_name,
                &KVMap::new(),
                SourceModuleCheckLimits::new(SourceCheckLimits::new(limits())),
            )
            .unwrap_or_else(|error| panic!("prelude variant failed: {error:?}"))
            .into_complete()
            .unwrap()
    };

    // Case 1: 47808-byte prefix immediately before Decidable.falseTrueCases.
    let prefix_checked = run_prelude(prefix);
    assert!(
        !prefix_checked
            .checked
            .engine
            .environment()
            .contains(&n("Decidable.falseTrueCases"))
    );

    // Case 2: Original three tags together, plus actual cases/induction/option/dependent uses.
    let all_three_source = format!(
        "{}\n\
         def useCases (p : Prop) (d : Decidable p) : Bool := by\n  cases d with\n  | isFalse _ => exact false\n  | isTrue _ => exact true\n\
         def useInd (p : Prop) (d : Decidable p) : Bool := by\n  induction d with\n  | isFalse _ => exact false\n  | isTrue _ => exact true\n\
         set_option tactic.customEliminators false in\n\
         def useDefaultCases (p : Prop) (d : Decidable p) : Bool := by\n  cases d with\n  | intro b _ => exact b\n\
         def useElabAsElim (p : Prop) (d : Decidable p) : (match d with | .isFalse _ => Bool | .isTrue _ => Unit) :=\n  Decidable.falseTrueCases (fun _ => false) (fun _ => ()) d\n",
        &prelude[..end]
    );
    let all_three = run_prelude(&all_three_source);
    let env = all_three.checked.engine.environment();
    assert!(env.contains(&n("Decidable.falseTrueCases")));
    assert!(
        fln_elab::eliminator_tags::read(env, fln_elab::eliminator_tags::TagKind::ElabAsElim)
            .unwrap()
            .contains(&n("Decidable.falseTrueCases"))
    );
    assert_eq!(
        fln_elab::custom_eliminators::lookup(
            env,
            &all_three.checked.scope.custom_eliminator_scopes,
            false,
            &[n("Decidable")]
        )
        .unwrap(),
        Some(n("Decidable.falseTrueCases"))
    );
    assert_eq!(
        fln_elab::custom_eliminators::lookup(
            env,
            &all_three.checked.scope.custom_eliminator_scopes,
            true,
            &[n("Decidable")]
        )
        .unwrap(),
        Some(n("Decidable.falseTrueCases"))
    );
    assert!(expr_mentions_const(
        decl_body(&all_three.checked.engine, "useCases"),
        &n("Decidable.falseTrueCases")
    ));
    assert!(expr_mentions_const(
        decl_body(&all_three.checked.engine, "useInd"),
        &n("Decidable.falseTrueCases")
    ));
    assert!(!expr_mentions_const(
        decl_body(&all_three.checked.engine, "useDefaultCases"),
        &n("Decidable.falseTrueCases")
    ));
    // Verify no extra axioms or sorry were introduced in the Decidable.falseTrueCases delta.
    let prefix_axioms: HashSet<_> = prefix_checked
        .checked
        .engine
        .environment()
        .constants()
        .filter_map(|(name, info)| matches!(info, ConstantInfo::Axiom(_)).then_some(name.clone()))
        .collect();
    let after_axioms: HashSet<_> = env
        .constants()
        .filter_map(|(name, info)| matches!(info, ConstantInfo::Axiom(_)).then_some(name.clone()))
        .collect();
    assert_eq!(prefix_axioms, after_axioms);
    assert!(!expr_mentions_const(
        decl_body(&all_three.checked.engine, "Decidable.falseTrueCases"),
        &n("sorryAx")
    ));

    // Case 3: `@[cases_eliminator]` in isolation.
    let cases_only = run_prelude(&format!("{prefix}@[cases_eliminator]\n{body_only}\n"));
    let env = cases_only.checked.engine.environment();
    assert_eq!(
        fln_elab::custom_eliminators::lookup(
            env,
            &cases_only.checked.scope.custom_eliminator_scopes,
            false,
            &[n("Decidable")]
        )
        .unwrap(),
        Some(n("Decidable.falseTrueCases"))
    );
    assert_eq!(
        fln_elab::custom_eliminators::lookup(
            env,
            &cases_only.checked.scope.custom_eliminator_scopes,
            true,
            &[n("Decidable")]
        )
        .unwrap(),
        None
    );
    assert!(
        !fln_elab::eliminator_tags::read(env, fln_elab::eliminator_tags::TagKind::ElabAsElim)
            .unwrap()
            .contains(&n("Decidable.falseTrueCases"))
    );

    // Case 4: `@[induction_eliminator]` in isolation.
    let ind_only = run_prelude(&format!("{prefix}@[induction_eliminator]\n{body_only}\n"));
    let env = ind_only.checked.engine.environment();
    assert_eq!(
        fln_elab::custom_eliminators::lookup(
            env,
            &ind_only.checked.scope.custom_eliminator_scopes,
            false,
            &[n("Decidable")]
        )
        .unwrap(),
        None
    );
    assert_eq!(
        fln_elab::custom_eliminators::lookup(
            env,
            &ind_only.checked.scope.custom_eliminator_scopes,
            true,
            &[n("Decidable")]
        )
        .unwrap(),
        Some(n("Decidable.falseTrueCases"))
    );

    // Case 5: `@[elab_as_elim]` in isolation.
    let elab_only = run_prelude(&format!("{prefix}@[elab_as_elim]\n{body_only}\n"));
    let env = elab_only.checked.engine.environment();
    assert!(
        fln_elab::eliminator_tags::read(env, fln_elab::eliminator_tags::TagKind::ElabAsElim)
            .unwrap()
            .contains(&n("Decidable.falseTrueCases"))
    );
    assert!(fln_elab::custom_eliminators::read(env).unwrap().is_empty());

    // Case 6: Untagged body.
    let untagged = run_prelude(&format!("{prefix}{body_only}\n"));
    let env = untagged.checked.engine.environment();
    assert!(env.contains(&n("Decidable.falseTrueCases")));
    assert!(fln_elab::custom_eliminators::read(env).unwrap().is_empty());
    assert!(
        !fln_elab::eliminator_tags::read(env, fln_elab::eliminator_tags::TagKind::ElabAsElim)
            .unwrap()
            .contains(&n("Decidable.falseTrueCases"))
    );
}

#[test]
fn second_type_custom_branch_order_kernel_terms_subgoals_and_option_control() {
    let source = r#"
inductive Tri where
  | first
  | second
  | third

def Tri.revCases {motive : Tri → Sort u}
    (gamma : motive .third) (alpha : motive .first) (beta : motive .second)
    (t : Tri) : motive t :=
  t.casesOn alpha beta gamma

def Tri.altInd {motive : Tri → Sort u}
    (mid : motive .second) (end_ : motive .third) (start : motive .first)
    (t : Tri) : motive t :=
  t.casesOn start mid end_

-- Default rules before any custom eliminator registration.
def defaultCases (t : Tri) : Nat := by
  cases t with
  | first => exact 1
  | second => exact 2
  | third => exact 3

attribute [cases_eliminator] Tri.revCases
attribute [induction_eliminator] Tri.altInd

-- Custom `cases` rule with custom names and custom branch order.
def customCasesNamed (t : Tri) : Nat := by
  cases t with
  | gamma => exact 30
  | alpha => exact 10
  | beta => exact 20

-- Unscoped `cases` exposes subgoals strictly in custom eliminator parameter order (gamma, alpha, beta).
def customCasesUnscoped (t : Tri) : Nat := by
  cases t
  · exact 300
  · exact 100
  · exact 200

theorem customCasesUnscoped_third : customCasesUnscoped .third = 300 := by rfl
theorem customCasesUnscoped_first : customCasesUnscoped .first = 100 := by rfl
theorem customCasesUnscoped_second : customCasesUnscoped .second = 200 := by rfl

-- Dependent hypothesis reversion + equation binder `cases eq : t`.
theorem customCasesDepHyp (P : Tri → Prop) (t : Tri) (h : P t) : P t := by
  cases t with
  | gamma => exact h
  | alpha => exact h
  | beta => exact h

theorem customCasesDep (t : Tri) : t = .third ∨ t = .first ∨ t = .second := by
  cases eq : t with
  | gamma => exact Or.inl rfl
  | alpha => exact Or.inr (Or.inl rfl)
  | beta => exact Or.inr (Or.inr rfl)

-- Custom `induction` rule uses `Tri.altInd` independently of `Tri.revCases`.
def customIndUnscoped (t : Tri) : Nat := by
  induction t
  · exact 22
  · exact 33
  · exact 11

theorem customIndUnscoped_second : customIndUnscoped .second = 22 := by rfl
theorem customIndUnscoped_third : customIndUnscoped .third = 33 := by rfl
theorem customIndUnscoped_first : customIndUnscoped .first = 11 := by rfl

-- Disabled option restores default recursor/casesOn for both tactics.
set_option tactic.customEliminators false in
def disabledCases (t : Tri) : Nat := by
  cases t with
  | first => exact 1
  | second => exact 2
  | third => exact 3

set_option tactic.customEliminators false in
theorem disabledInd (t : Tri) : t = t := by
  induction t with
  | first => exact rfl
  | second => exact rfl
  | third => exact rfl

-- Side-condition alternative (`proves_motive = false`) does not receive reverted locals.
inductive Duo where | a | b
@[cases_eliminator]
def Duo.withSide {motive : Duo → Sort u}
    (side : True) (ca : motive .a) (cb : motive .b) (d : Duo) : motive d :=
  d.casesOn ca cb

theorem duoSideDep (P : Duo → Prop) (ha : P .a) (hb : P .b) (d : Duo) (h : d = d) : P d := by
  cases d with
  | side => exact True.intro
  | ca => exact ha
  | cb => exact hb

-- Alias target matches alias head without unfolding to underlying type.
abbrev TriAlias := Tri
@[cases_eliminator]
def TriAlias.onlyAlias {motive : TriAlias → Sort u}
    (x1 : motive .first) (x2 : motive .second) (x3 : motive .third)
    (t : TriAlias) : motive t :=
  t.casesOn x1 x2 x3

def aliasCases (t : TriAlias) : Nat := by
  cases t with
  | x1 => exact 1
  | x2 => exact 2
  | x3 => exact 3

def underlyingStillUsesRev (t : Tri) : Nat := by
  cases t with
  | gamma => exact 3
  | alpha => exact 1
  | beta => exact 2
"#;
    let checked = check(source);
    let eng = &checked.engine;

    assert!(expr_mentions_const(
        decl_body(eng, "defaultCases"),
        &n("Tri.rec")
    ));
    assert!(!expr_mentions_const(
        decl_body(eng, "defaultCases"),
        &n("Tri.revCases")
    ));

    assert!(expr_mentions_const(
        decl_body(eng, "customCasesNamed"),
        &n("Tri.revCases")
    ));
    assert!(expr_mentions_const(
        decl_body(eng, "customCasesUnscoped"),
        &n("Tri.revCases")
    ));
    assert!(expr_mentions_const(
        decl_body(eng, "customCasesDepHyp"),
        &n("Tri.revCases")
    ));
    assert!(expr_mentions_const(
        decl_body(eng, "customCasesDep"),
        &n("Tri.revCases")
    ));

    assert!(expr_mentions_const(
        decl_body(eng, "customIndUnscoped"),
        &n("Tri.altInd")
    ));
    assert!(!expr_mentions_const(
        decl_body(eng, "customIndUnscoped"),
        &n("Tri.revCases")
    ));

    assert!(!expr_mentions_const(
        decl_body(eng, "disabledCases"),
        &n("Tri.revCases")
    ));
    assert!(expr_mentions_const(
        decl_body(eng, "disabledCases"),
        &n("Tri.rec")
    ));
    assert!(!expr_mentions_const(
        decl_body(eng, "disabledInd"),
        &n("Tri.altInd")
    ));
    assert!(expr_mentions_const(
        decl_body(eng, "disabledInd"),
        &n("Tri.rec")
    ));
    assert!(expr_mentions_const(
        decl_body(eng, "duoSideDep"),
        &n("Duo.withSide")
    ));

    assert!(expr_mentions_const(
        decl_body(eng, "aliasCases"),
        &n("TriAlias.onlyAlias")
    ));
    assert!(expr_mentions_const(
        decl_body(eng, "underlyingStillUsesRev"),
        &n("Tri.revCases")
    ));

    // Control: with `tactic.customEliminators false`, custom alt names fail.
    reject_in(
        eng,
        "set_option tactic.customEliminators false in\n\
         def badDisabled (t : Tri) : Nat := by\n  cases t with\n  | gamma => exact 3\n  | alpha => exact 1\n  | beta => exact 2",
    );
    // Control: qualified alt names on a custom eliminator fail (matches pin).
    reject_in(
        eng,
        "def badQualified (t : Tri) : Nat := by\n  cases t with\n  | Tri.gamma => exact 3\n  | Tri.alpha => exact 1\n  | Tri.beta => exact 2",
    );
}

#[test]
fn dependent_motive_is_inferred_only_with_elab_as_elim() {
    let decls = r#"
inductive Switch where
  | off
  | on

def Switch.elim {motive : Switch → Sort u}
    (onCase : motive .on) (offCase : motive .off) (s : Switch) : motive s :=
  s.casesOn offCase onCase
"#;
    let dep_use = r#"
theorem depSelfEq (s : Switch) : s = s :=
  Switch.elim rfl rfl s
"#;
    let untagged = check(decls);
    // Without `@[elab_as_elim]`, dependent motive inference fails (matches live pin).
    reject_in(&untagged.engine, dep_use);

    // Inline `@[elab_as_elim]` enables dependent motive inference.
    let inline_src = format!(
        "{}\n{dep_use}",
        decls.replace("def Switch.elim", "@[elab_as_elim]\ndef Switch.elim")
    );
    let inline_ok = check(&inline_src);
    assert!(
        fln_elab::eliminator_tags::read(
            inline_ok.engine.environment(),
            fln_elab::eliminator_tags::TagKind::ElabAsElim
        )
        .unwrap()
        .contains(&n("Switch.elim"))
    );

    // Standalone `attribute [elab_as_elim]` (including idempotent repeat) in same module works.
    let standalone = check(&format!(
        "{decls}\nattribute [elab_as_elim] Switch.elim\nattribute [elab_as_elim] Switch.elim\n{dep_use}"
    ));
    assert!(
        fln_elab::eliminator_tags::read(
            standalone.engine.environment(),
            fln_elab::eliminator_tags::TagKind::ElabAsElim
        )
        .unwrap()
        .contains(&n("Switch.elim"))
    );
}

#[test]
fn conflicting_override_local_and_scoped_lifetimes_match_the_pin() {
    let setup = r#"
inductive Bit where | zero | one
def e1 {m : Bit → Sort u} (o : m .one) (z : m .zero) (b : Bit) : m b := b.casesOn z o
def e2 {m : Bit → Sort u} (a : m .zero) (b : m .one) (x : Bit) : m x := x.casesOn a b
def e3 {m : Bit → Sort u} (hi : m .one) (lo : m .zero) (x : Bit) : m x := x.casesOn lo hi
"#;
    let source = format!(
        r#"{setup}
attribute [cases_eliminator] e1
def useE1 (x : Bit) : Bit := by
  cases x with
  | o => exact .one
  | z => exact .zero

attribute [cases_eliminator] e2
def useE2 (x : Bit) : Bit := by
  cases x with
  | a => exact .zero
  | b => exact .one

-- Re-registering e1 globally overrides e2 again (last-registered wins).
attribute [cases_eliminator] e1
def useE1Again (x : Bit) : Bit := by
  cases x with
  | o => exact .one
  | z => exact .zero

-- Local override in a section ends at `end`, restoring global e1.
section
  attribute [local cases_eliminator] e2
  def useLocalE2 (x : Bit) : Bit := by
    cases x with
    | a => exact .zero
    | b => exact .one
end
def afterLocalRestoresE1 (x : Bit) : Bit := by
  cases x with
  | o => exact .one
  | z => exact .zero

-- Scoped rule activates inside namespace and on `open scoped`, restoring on `end`.
namespace ScopedRules
  attribute [scoped cases_eliminator] e3
  def insideNs (x : Bit) : Bit := by
    cases x with
    | hi => exact .one
    | lo => exact .zero
end ScopedRules

def outsideNsStillE1 (x : Bit) : Bit := by
  cases x with
  | o => exact .one
  | z => exact .zero

section
  open scoped ScopedRules
  def openedScopedUsesE3 (x : Bit) : Bit := by
    cases x with
    | hi => exact .one
    | lo => exact .zero
end

def afterOpenScopedRestoresE1 (x : Bit) : Bit := by
  cases x with
  | o => exact .one
  | z => exact .zero
"#
    );
    let result = check(&source);
    let eng = &result.engine;
    assert!(expr_mentions_const(decl_body(eng, "useE1"), &n("e1")));
    assert!(expr_mentions_const(decl_body(eng, "useE2"), &n("e2")));
    assert!(expr_mentions_const(decl_body(eng, "useE1Again"), &n("e1")));
    assert!(expr_mentions_const(decl_body(eng, "useLocalE2"), &n("e2")));
    assert!(expr_mentions_const(
        decl_body(eng, "afterLocalRestoresE1"),
        &n("e1")
    ));
    assert!(expr_mentions_const(
        decl_body(eng, "ScopedRules.insideNs"),
        &n("e3")
    ));
    assert!(expr_mentions_const(
        decl_body(eng, "outsideNsStillE1"),
        &n("e1")
    ));
    assert!(expr_mentions_const(
        decl_body(eng, "openedScopedUsesE3"),
        &n("e3")
    ));
    assert!(expr_mentions_const(
        decl_body(eng, "afterOpenScopedRestoresE1"),
        &n("e1")
    ));

    // Local inline rule must not leak across source files.
    let local_file = format!(
        "{setup}\n@[local cases_eliminator]\ndef eLocal {{m : Bit → Sort u}} (p : m .one) (q : m .zero) (b : Bit) : m b := b.casesOn q p\n"
    );
    let second_file = "def crossFile (b : Bit) : Bit := by\n  cases b with\n  | p => exact .one\n  | q => exact .zero";
    let cross = base().check_source_files(
        &[local_file.as_bytes(), second_file.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    );
    assert!(matches!(
        cross,
        Err(SourceCheckError::Command { file: 1, .. })
    ));
}

#[test]
fn invalid_shapes_erasure_scope_errors_and_atomicity() {
    let producer = check(
        r#"
abbrev optParam (α : Sort u) (_ : α) : Sort u := α
inductive Bit where | zero | one
def good {m : Bit → Sort u} (o : m .one) (z : m .zero) (b : Bit) : m b := b.casesOn z o
def badRet (b : Bit) : Bit := b
def badZeroMotive {m : Sort u} (a : m) : m := a
def badVarTarget {α : Type} {m : α → Sort u} (a : ∀ x, m x) (x : α) : m x := a x
def badOptParam {m : Bit → Sort u} (a : m .zero) (b : m .one) (n : Nat := 0) (x : Bit) : m x := x.casesOn a b
"#,
    );

    // Imported target refused for `elab_as_elim`, accepted for `cases_eliminator`.
    reject_in(&producer.engine, "attribute [elab_as_elim] good");
    let imported_cases = checked(
        &producer.engine,
        "attribute [cases_eliminator] good\ndef ok (b : Bit) : Bit := by\n  cases b with\n  | o => exact .one\n  | z => exact .zero",
    );
    assert!(expr_mentions_const(
        decl_body(&imported_cases.engine, "ok"),
        &n("good")
    ));

    // Malformed shapes, invalid scopes, erasure, and atomic partial failures.
    for bad in [
        "attribute [cases_eliminator] badRet",
        "attribute [induction_eliminator] badRet",
        "attribute [cases_eliminator] badVarTarget",
        "@[elab_as_elim] def badZeroLocal {m : Sort u} (a : m) : m := a",
        "@[elab_as_elim] def badOptLocal {m : Bit → Sort u} (a : m .zero) (b : m .one) (n : Nat := 0) (x : Bit) : m x := x.casesOn a b",
        "@[local elab_as_elim] def locElab {m : Bit → Sort u} (a : m .zero) (b : m .one) (x : Bit) : m x := x.casesOn a b",
        "namespace N\n@[scoped elab_as_elim] def scElab {m : Bit → Sort u} (a : m .zero) (b : m .one) (x : Bit) : m x := x.casesOn a b\nend N",
        "attribute [-cases_eliminator] good",
        "attribute [-induction_eliminator] good",
        "attribute [-elab_as_elim] good",
        "attribute [scoped cases_eliminator] good",
        // Atomic failure: `good` must not persist when `badRet` fails in the same attribute command.
        "attribute [cases_eliminator] good badRet",
        // Failed declaration body must leave zero registration behind.
        "@[cases_eliminator, induction_eliminator, elab_as_elim]\ndef broken {m : Bit → Sort u} (o : m .one) (z : m .zero) (b : Bit) : m b := o",
    ] {
        reject_in(&producer.engine, bad);
    }

    // Kernel-budget exhaustion leaves zero rule behind; retry with normal budget succeeds.
    let options = KVMap::new();
    let root = producer.engine.logical_root(&options);
    let mut starved = limits();
    starved.kernel.steps = 0;
    let decl = "@[cases_eliminator, induction_eliminator, elab_as_elim]\ndef retryElim {m : Bit → Sort u} (o : m .one) (z : m .zero) (b : Bit) : m b := b.casesOn z o";
    let outcome = producer
        .engine
        .check_source_files(
            &[decl.as_bytes()],
            &options,
            SourceCheckLimits::new(starved),
        )
        .map(|o| o.map_complete(|_| ()));
    assert!(
        matches!(outcome, Ok(Outcome::Inconclusive(_))),
        "{outcome:?}"
    );
    assert_eq!(root, producer.engine.logical_root(&options));
    assert!(
        fln_elab::custom_eliminators::read(producer.engine.environment())
            .unwrap()
            .is_empty()
    );
    let retried = checked(&producer.engine, decl);
    assert_eq!(
        fln_elab::custom_eliminators::lookup(
            retried.engine.environment(),
            &retried.scope.custom_eliminator_scopes,
            false,
            &[n("Bit")]
        )
        .unwrap(),
        Some(n("retryElim"))
    );
}

#[test]
fn module_private_export_and_persisted_consumer_reimport() {
    #[derive(Default)]
    struct MemoryStore(RefCell<BTreeMap<SourceModuleKey, Vec<u8>>>);
    impl SourceModuleStore for MemoryStore {
        fn load(&self, key: SourceModuleKey) -> Result<Option<Vec<u8>>, String> {
            Ok(self.0.borrow().get(&key).cloned())
        }
        fn save(&self, key: SourceModuleKey, bytes: &[u8]) -> Result<(), String> {
            self.0.borrow_mut().insert(key, bytes.to_vec());
            Ok(())
        }
    }

    // This session starts empty. The polymorphic eliminators require the
    // compiler markers normally provided by Init.Prelude.
    let provider = r#"module
prelude
public unsafe axiom lcAny : Type
public unsafe axiom lcErased : Type
public inductive Eq.{u} {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq a a

public inductive Bit where
  | zero
  | one

@[cases_eliminator, induction_eliminator, elab_as_elim]
public abbrev pubElim {m : Bit → Sort u} (hi : m .one) (lo : m .zero) (b : Bit) : m b :=
  match b with
  | .zero => lo
  | .one => hi

@[cases_eliminator]
private def privElim {m : Bit → Sort u} (p1 : m .one) (p0 : m .zero) (b : Bit) : m b :=
  match b with
  | .zero => p0
  | .one => p1

@[elab_as_elim]
private def privElab {m : Bit → Sort u} (p1 : m .one) (p0 : m .zero) (b : Bit) : m b :=
  match b with
  | .zero => p0
  | .one => p1

namespace AltScope
  @[scoped cases_eliminator]
  public abbrev scopedElim {m : Bit → Sort u} (s0 : m .zero) (s1 : m .one) (b : Bit) : m b :=
    match b with
    | .zero => s0
    | .one => s1
end AltScope
"#;

    let consumer = r#"module
prelude
public import Provider

public def fromPubCases (b : Bit) : Bit := by
  cases b with
  | hi => exact .one
  | lo => exact .zero

public def fromPubInd (b : Bit) : Bit := by
  induction b with
  | hi => exact .one
  | lo => exact .zero

public theorem fromPubElab (b : Bit) : Eq b b :=
  pubElim (Eq.refl Bit.one) (Eq.refl Bit.zero) b

section
  open scoped AltScope
  public def fromScopedCases (b : Bit) : Bit := by
    cases b with
    | s0 => exact .zero
    | s1 => exact .one
end
"#;

    let store = MemoryStore::default();
    let identity = CheckerIdentity::of_executable(b"custom-eliminator-persisted-replay");
    let prov_name = n("Provider");
    let cons_name = n("Consumer");
    let mods = [
        SourceModuleInput {
            name: &prov_name,
            source: provider.as_bytes(),
        },
        SourceModuleInput {
            name: &cons_name,
            source: consumer.as_bytes(),
        },
    ];

    // Cold session: elaborates Provider + Consumer and persists records.
    let mut cold_session = SourceModuleSession::new(
        Engine::builder().build_empty(),
        KVMap::new(),
        SourceModuleCheckLimits::new(SourceCheckLimits::new(limits())),
        SourceModuleCacheLimits::default(),
    );
    let cold = cold_session
        .compile_with_records(
            &mods,
            &cons_name,
            OleanWriteBudget::default(),
            Some(PersistedModules {
                checker: identity,
                store: &store,
            }),
            None,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let env = cold.checked.checked.engine.environment();
    assert!(expr_mentions_const(
        decl_body(&cold.checked.checked.engine, "fromPubCases"),
        &n("pubElim")
    ));
    assert!(expr_mentions_const(
        decl_body(&cold.checked.checked.engine, "fromPubInd"),
        &n("pubElim")
    ));
    assert!(expr_mentions_const(
        decl_body(&cold.checked.checked.engine, "fromScopedCases"),
        &n("AltScope.scopedElim")
    ));
    let priv_name = Name::num(n("_private.Provider"), 0).append_core(&n("privElim"));
    assert!(!env.contains(&priv_name));
    assert!(
        fln_elab::custom_eliminators::read(env)
            .unwrap()
            .iter()
            .all(|entry| entry.eliminator.elim_name != priv_name)
    );
    let priv_elab = Name::num(n("_private.Provider"), 0).append_core(&n("privElab"));
    assert!(
        !fln_elab::eliminator_tags::read(env, fln_elab::eliminator_tags::TagKind::ElabAsElim)
            .unwrap()
            .contains(&priv_elab)
    );

    // Warm persisted session: reuses persisted Provider record and checks a fresh consumer.
    let consumer2 = r#"module
prelude
public import Provider
public def reimportedCases (b : Bit) : Bit := by
  cases b with
  | hi => exact .one
  | lo => exact .zero
public theorem reimportedElab (b : Bit) : Eq b b :=
  pubElim (Eq.refl Bit.one) (Eq.refl Bit.zero) b
"#;
    let cons2_name = n("Consumer2");
    let mods2 = [
        SourceModuleInput {
            name: &prov_name,
            source: provider.as_bytes(),
        },
        SourceModuleInput {
            name: &cons2_name,
            source: consumer2.as_bytes(),
        },
    ];
    let mut warm_session = SourceModuleSession::new(
        Engine::builder().build_empty(),
        KVMap::new(),
        SourceModuleCheckLimits::new(SourceCheckLimits::new(limits())),
        SourceModuleCacheLimits::default(),
    );
    let warm = warm_session
        .compile_with_records(
            &mods2,
            &cons2_name,
            OleanWriteBudget::default(),
            Some(PersistedModules {
                checker: identity,
                store: &store,
            }),
            None,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(
        (warm.elaborated_modules, warm.persisted_modules),
        (1, 1),
        "expected Provider to replay from persisted module record: {:?}",
        warm.modules
    );
    assert!(expr_mentions_const(
        decl_body(&warm.checked.checked.engine, "reimportedCases"),
        &n("pubElim")
    ));
    assert!(store.0.borrow().len() >= 2);
}
