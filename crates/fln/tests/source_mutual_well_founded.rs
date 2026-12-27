//! Mutually recursive `def`s with explicit and inferred measures, judged against the pin.
//!
//! The pin (`Lean/Elab/PreDefinition/WF/Main.lean`, `Mutual.lean`, `PackMutual.lean`)
//! packs a recursive group's varying arguments into a right-nested `PSum` of each
//! member's `PSigma` pack, in SCC order, defines `<first>._mutual` by one
//! checked fixpoint (`WellFounded.Nat.fix` for the canonical Nat relation),
//! and makes each member an `@[irreducible]` wrapper
//! `fun xs => <first>._mutual fixed (PSum.inl ⟨xs⟩)` etc. Every program below is
//! first run through the pinned `lean`; its exit code is the verdict to match.
#![forbid(unsafe_code)]
use fln::source_check::modules::imported::SourceOleanImportLimits;
use fln::{
    Budget, ClosedVmValue, Engine, EngineAdmissionLimits, EngineExecutionLimits, KVMap, Name,
    OleanCheckLimits, OleanDecodeLimits, OleanModuleInput, SourceCheckLimits, olean_module_imports,
};
use fln_core::expr::{Expr, ExprNode};
use fln_core::level::Level;
use fln_elab::reducibility::{Reducibility, table};
use fln_env::constants::{ConstantInfo, DefinitionSafety};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

const STACK: usize = 256 * 1024 * 1024;

// The pin's `tests/elab/psumAtWF.lean`: α auto-binds an arbitrary Sort,
// and the members have different varying-argument telescopes.
const AUTO_UNIVERSE: &str = "mutual
def fn (f : α → α) (a : α) (n : Nat) : α :=
  match n with
  | 0 => a
  | n+1 => gn f (f (f a)) (f a) n
termination_by n
def gn (f : α → α) (a b : α) (n : Nat) : α :=
  match n with
  | 0 => b
  | n+1 => fn f (f b) n
termination_by n
end
";

fn n(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn limits() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK))
}

fn pinned_lib() -> Option<PathBuf> {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME").map(|home| {
                PathBuf::from(home).join(".elan/toolchains/leanprover--lean4---v4.36.0/lib/lean")
            })
        })
        .filter(|lib| lib.is_dir());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "FLN_REQUIRE_REFERENCE is set but the pinned Reference lib/lean is absent"
    );
    lib
}

fn import_closure(lib: &Path, modules: &[&str]) -> Engine {
    let roots: Vec<_> = modules.iter().map(|module| n(module)).collect();
    let mut pending = roots.clone();
    let mut seen = BTreeSet::new();
    let mut names = Vec::new();
    let mut parts = Vec::new();
    while let Some(module) = pending.pop() {
        if !seen.insert(module.clone()) {
            continue;
        }
        let base = module
            .to_display_string()
            .split('.')
            .fold(lib.to_path_buf(), |path, part| path.join(part))
            .with_extension("olean");
        let exported = std::fs::read(&base).expect("pinned exported artifact");
        pending.extend(
            olean_module_imports(&exported, OleanDecodeLimits::new(exported.len()))
                .expect("pinned module imports"),
        );
        parts.push([
            exported,
            std::fs::read(base.with_extension("olean.server")).expect("pinned server artifact"),
            std::fs::read(base.with_extension("olean.private")).expect("pinned private artifact"),
        ]);
        names.push(module);
    }
    let inputs: Vec<_> = names
        .iter()
        .zip(&parts)
        .map(|(name, [exported, server, private])| OleanModuleInput {
            name,
            artifact: exported,
            server_artifact: Some(server),
            private_artifact: Some(private),
        })
        .collect();
    Engine::builder()
        .build_empty()
        .import_olean_modules_for_source(
            &inputs,
            &roots,
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(256 * 1024 * 1024, limits().kernel)),
        )
        .expect("the imported library passes both checkers")
        .into_complete()
        .expect("the import finishes")
        .engine
}

/// The pinned `lean` binary next to the pinned library, or None (a SKIP).
fn reference() -> Option<&'static Path> {
    static REFERENCE: OnceLock<Option<PathBuf>> = OnceLock::new();
    REFERENCE
        .get_or_init(|| {
            let executable = pinned_lib()?.parent()?.parent()?.join("bin/lean");
            executable.is_file().then_some(executable)
        })
        .as_deref()
}

/// Run the pinned `lean` on `source`; assert its exit code and return its output.
fn oracle(source: &str, accepted: bool) -> String {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let reference = reference().expect("callers check for the pin first");
    let dir = std::env::temp_dir().join(format!("fln-mutual-wf-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{}.lean", NEXT.fetch_add(1, Ordering::Relaxed)));
    std::fs::write(&path, source).unwrap();
    // Container CPU quotas can be much smaller than the advertised hardware
    // concurrency. One reference worker preserves the verdict without an
    // oversized task pool for every differential example.
    let output = Command::new(reference)
        .arg("-j1")
        .arg(&path)
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        output.status.code(),
        Some(if accepted { 0 } else { 1 }),
        "Reference verdict differs from the expectation for:\n{source}\n{text}"
    );
    text
}

/// One shared import of the closure the single-function suite uses for omega and
/// the default decreasing tactic. Built on a large stack, then shared read-only.
fn load_base(modules: &'static [&'static str]) -> Option<Engine> {
    let Some(lib) = pinned_lib() else {
        eprintln!("SKIP: pinned Reference lib/lean absent (set FLN_REQUIRE_REFERENCE=1 to fail)");
        return None;
    };
    reference()?;
    let started = std::time::Instant::now();
    let engine = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || import_closure(&lib, modules))
        .expect("spawn import thread")
        .join()
        .expect("the import closure loads");
    eprintln!("imported {modules:?} in {:?}", started.elapsed());
    Some(engine)
}

fn base() -> Option<&'static Engine> {
    static BASE: OnceLock<Option<Engine>> = OnceLock::new();
    BASE.get_or_init(|| load_base(&["Init.WFTactics", "Init.Omega", "Init.WFComputable"]))
        .as_ref()
}

fn on_large_stack(test: impl FnOnce(&'static Engine) + Send + 'static) {
    on_stack(base(), test);
}

/// Explicit proofs need only the checked fixpoint library. Keep the Omega
/// closure for the existing tactic regressions instead of importing it for
/// every focused general-relation test run.
fn on_generic_stack(test: impl FnOnce(&'static Engine) + Send + 'static) {
    static BASE: OnceLock<Option<Engine>> = OnceLock::new();
    on_stack(
        BASE.get_or_init(|| load_base(&["Init.WFComputable"]))
            .as_ref(),
        test,
    );
}

fn on_stack(base: Option<&'static Engine>, test: impl FnOnce(&'static Engine) + Send + 'static) {
    let Some(base) = base else {
        return;
    };
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || test(base))
        .expect("spawn checking thread")
        .join()
        .expect("checks finish");
}

fn check(base: &Engine, source: &str) -> Engine {
    base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    )
    .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
    .into_complete()
    .expect("both checkers complete")
    .engine
}

/// A refusal is a semantic answer here, never a resource stop or a fault, and it
/// leaves the predecessor unchanged.
fn refuse(base: &Engine, source: &str) -> String {
    let root = base.logical_root(&KVMap::new());
    let error = base
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .err()
        .unwrap_or_else(|| panic!("the pin refuses this program, so must we:\n{source}"));
    assert!(
        !matches!(
            error.disposition().0,
            "resource" | "inconclusive" | "internal-fault"
        ),
        "a refusal, not a stop: {error:?}"
    );
    assert_eq!(base.logical_root(&KVMap::new()), root);
    format!("{error:?}")
}

fn evaluate(engine: &Engine, query: &str) -> ClosedVmValue {
    let result = engine
        .execute_source_definitions(
            &[query.as_bytes()],
            &KVMap::new(),
            EngineExecutionLimits::new(limits().kernel),
        )
        .unwrap_or_else(|error| panic!("{query}: {error:?}"))
        .into_complete()
        .expect("the evaluation finishes");
    let [execution] = result.executions.as_slice() else {
        panic!("one execution for {query}");
    };
    fln::closed_vm_value(&execution.exit)
        .expect("a normal VM exit")
        .expect("a closed value")
}

/// A compact, binder-name-free rendering: constants by name, every argument
/// (implicit ones included) in application order, bound variables by de Bruijn
/// index. Enough to compare a wrapper's packing with the pin's `#print`.
fn shape(expr: &Expr) -> String {
    match expr.node() {
        ExprNode::BVar { idx } => format!("#{idx}"),
        ExprNode::Const { name, .. } => name.to_display_string(),
        ExprNode::App { .. } => {
            let mut arguments = Vec::new();
            let mut head = expr;
            while let ExprNode::App { f, a } = head.node() {
                arguments.push(shape(a));
                head = f;
            }
            arguments.reverse();
            format!("({} {})", shape(head), arguments.join(" "))
        }
        ExprNode::Lam { body, .. } => format!("(fun {})", shape(body)),
        ExprNode::Proj {
            struct_name,
            idx,
            expr,
        } => format!(
            "({}.{idx} {})",
            struct_name.to_display_string(),
            shape(expr)
        ),
        _ => "?".to_owned(),
    }
}

fn definition(engine: &Engine, name: &str) -> fln_env::constants::DefinitionVal {
    match engine.environment().find(&n(name)) {
        Some(ConstantInfo::Defn(definition)) => definition.clone(),
        other => panic!("{name} is a definition: {other:?}"),
    }
}

fn assert_member(engine: &Engine, name: &str, all: &[&str], wrapper: &str) {
    let member = definition(engine, name);
    assert_eq!(member.safety, DefinitionSafety::Safe);
    assert_eq!(
        member.all,
        all.iter().map(|name| n(name)).collect::<Vec<_>>()
    );
    assert_eq!(shape(&member.value), wrapper, "{name}'s wrapper");
    assert_eq!(
        table(engine.environment()).unwrap().status(&n(name)),
        Reducibility::Irreducible,
        "{name} is @[irreducible] at the pin"
    );
}

fn assert_auxiliary(engine: &Engine, name: &str) {
    assert_auxiliary_fix(engine, name, "WellFounded.Nat.fix");
}

fn assert_auxiliary_fix(engine: &Engine, name: &str, fix: &str) {
    let auxiliary = definition(engine, name);
    assert_eq!(auxiliary.safety, DefinitionSafety::Safe);
    assert_eq!(auxiliary.all, vec![n(name)]);
    assert_ne!(
        table(engine.environment()).unwrap().status(&n(name)),
        Reducibility::Irreducible,
        "{name} stays semireducible at the pin"
    );
    let mut body = &auxiliary.value;
    while let ExprNode::Lam { body: next, .. } = body.node() {
        body = next;
    }
    assert!(
        shape(body).starts_with(&format!("({fix} ")),
        "{name} uses {fix}: {}",
        shape(body)
    );
    if fix == "WellFounded.fix" {
        assert!(
            shape(body).contains("Lean.opaqueId"),
            "the well-founded proof stays opaque, as at the pin"
        );
    }
    // `fun x a => PSum.casesOn (motive := …) x alt₀ … a`, as the pin prints it.
    let ExprNode::App { a: functional, .. } = body.node() else {
        panic!("{name} applies the fixpoint to its functional");
    };
    let ExprNode::Lam {
        body: functional, ..
    } = functional.node()
    else {
        panic!("{name}'s functional binds the packed argument");
    };
    let ExprNode::Lam {
        body: functional, ..
    } = functional.node()
    else {
        panic!("{name}'s functional binds the continuation");
    };
    let rendered = shape(functional);
    assert!(
        rendered.starts_with("(PSum.casesOn ") && rendered.ends_with(" #0)"),
        "{name}'s functional cases on the packed argument and passes the continuation: {rendered}"
    );
}

/// `partial def <member>._unsafe_rec`, the pin's executable companions
/// (`addAndCompileUnsafe`), one Partial group naming each other.
fn assert_companions(engine: &Engine, members: &[&str]) {
    let group: Vec<_> = members
        .iter()
        .map(|member| n(&format!("{member}._unsafe_rec")))
        .collect();
    for (member, companion) in members.iter().zip(&group) {
        let executable = definition(engine, &companion.to_display_string());
        assert_eq!(executable.safety, DefinitionSafety::Partial);
        assert_eq!(executable.all, group);
        assert_eq!(executable.base.type_, definition(engine, member).base.type_);
    }
}

const EVEN_ODD: &str = "mutual
def ev (n : Nat) : Bool := if h : n = 0 then true else od (n - 1)
termination_by n
decreasing_by omega
def od (n : Nat) : Bool := if h : n = 0 then false else ev (n - 1)
termination_by n
decreasing_by omega
end
";

#[test]
fn decreasing_by_members_pack_into_one_nat_fix() {
    on_large_stack(|base| {
        let printed = oracle(
            &format!("{EVEN_ODD}#print ev\n#print od\n#eval ev 7\n#print ev._unsafe_rec\n"),
            true,
        );
        assert!(
            printed.contains("fun n => ev._mutual (PSum.inl n)"),
            "{printed}"
        );
        assert!(printed.contains("partial def ev._unsafe_rec"), "{printed}");
        assert!(
            printed.contains("fun n => ev._mutual (PSum.inr n)"),
            "{printed}"
        );
        assert!(
            printed.contains("\nfalse\n") || printed.starts_with("false\n"),
            "{printed}"
        );
        let engine = check(base, EVEN_ODD);
        assert_member(
            &engine,
            "ev",
            &["ev", "od"],
            "(fun (ev._mutual (PSum.inl Nat Nat #0)))",
        );
        assert_member(
            &engine,
            "od",
            &["ev", "od"],
            "(fun (ev._mutual (PSum.inr Nat Nat #0)))",
        );
        assert_auxiliary(&engine, "ev._mutual");
        assert_companions(&engine, &["ev", "od"]);
        // Bool.false is constructor 0.
        assert_eq!(evaluate(&engine, "#eval ev 7"), ClosedVmValue::Scalar(0));
        assert_eq!(evaluate(&engine, "#eval od 7"), ClosedVmValue::Scalar(1));
    });
}

#[test]
fn the_default_decreasing_tactic_proves_each_call() {
    let source = EVEN_ODD.replace("decreasing_by omega\n", "");
    on_large_stack(move |base| {
        oracle(&source, true);
        let engine = check(base, &source);
        assert_auxiliary(&engine, "ev._mutual");
        assert_eq!(evaluate(&engine, "#eval ev 10"), ClosedVmValue::Scalar(1));
    });
}

/// The pin looks for the names of the induction principles whatever makes a recursion end.
#[test]
fn a_measured_function_whose_induction_principle_is_taken_is_refused() {
    const F: &str =
        "def f (n : Nat) : Nat := if h : 0 < n then f (n - 1) else 0\ntermination_by n\n";
    const PAIR: &str = "mutual
def a (n : Nat) : Nat := if h : 0 < n then b (n - 1) else 0
termination_by n
def b (n : Nat) : Nat := if h : 0 < n then a (n - 1) else 1
termination_by n
end
";
    on_large_stack(|base| {
        for (source, declaration, taken) in [
            (format!("def f.induct : Nat := 1\n{F}"), "f", "f.induct"),
            (
                format!("def f.mutual_induct : Nat := 1\n{F}"),
                "f",
                "f.mutual_induct",
            ),
            // Its own local function, which is declared before it.
            (format!("{F}  where induct : Nat := 1\n"), "f", "f.induct"),
            (format!("def b.induct : Nat := 1\n{PAIR}"), "b", "b.induct"),
        ] {
            let message = format!(
                "failed to declare `{declaration}` because `{taken}` has already been declared"
            );
            let printed = oracle(&source, false);
            assert!(printed.contains(&message), "{source}\n{printed}");
            let error = base
                .check_source_files(
                    &[source.as_bytes()],
                    &KVMap::new(),
                    SourceCheckLimits::new(limits()),
                )
                .err()
                .unwrap_or_else(|| panic!("the pin refuses this program:\n{source}"));
            assert!(error.to_string().contains(&message), "{source}\n{error}");
        }
        for source in [
            format!("def g.induct : Nat := 1\n{F}"),
            format!("{F}  where other : Nat := 1\n"),
            // A group has one principle for all, under the name of its first function.
            format!("def b.mutual_induct : Nat := 1\n{PAIR}"),
        ] {
            oracle(&source, true);
            check(base, &source);
        }
    });
}

/// `vendor/lean4-src/tests/elab/mutwf2.lean`: equations and termination_by only.
const EX1: &str = "namespace Ex1
mutual
  def isEven : Nat → Bool
    | 0 => true
    | n+1 => isOdd n
  termination_by n => n
  def isOdd : Nat → Bool
    | 0 => false
    | n+1 => isEven n
  termination_by n => n
end
end Ex1
";

#[test]
fn upstream_mutwf2_equation_members() {
    on_large_stack(|base| {
        let printed = oracle(&format!("{EX1}#print Ex1.isEven\n#print Ex1.isOdd\n"), true);
        assert!(
            printed.contains("fun a => Ex1.isEven._mutual (PSum.inl a)"),
            "{printed}"
        );
        let engine = check(base, EX1);
        assert_member(
            &engine,
            "Ex1.isEven",
            &["Ex1.isEven", "Ex1.isOdd"],
            "(fun (Ex1.isEven._mutual (PSum.inl Nat Nat #0)))",
        );
        assert_member(
            &engine,
            "Ex1.isOdd",
            &["Ex1.isEven", "Ex1.isOdd"],
            "(fun (Ex1.isEven._mutual (PSum.inr Nat Nat #0)))",
        );
        assert_auxiliary(&engine, "Ex1.isEven._mutual");
        assert_eq!(
            evaluate(&engine, "#eval Ex1.isOdd 9"),
            ClosedVmValue::Scalar(1)
        );
    });
}

const ABC: &str = "mutual
def a (n : Nat) : Nat := if h : n = 0 then 0 else c (n - 1)
termination_by n
decreasing_by omega
def b (n : Nat) : Nat := if h : n = 0 then 1 else a (n - 1)
termination_by n
decreasing_by omega
def c (n : Nat) : Nat := if h : n = 0 then 2 else b (n - 1)
termination_by n
decreasing_by omega
end
";

/// The PSum positions follow the pin's Tarjan order over first-occurrence call
/// edges (a, c, b here), not the source order (a, b, c).
#[test]
fn members_are_packed_in_strongly_connected_component_order() {
    on_large_stack(|base| {
        let printed = oracle(&format!("{ABC}#print b\n#print c\n#eval a 5\n"), true);
        assert!(
            printed.contains("fun n => a._mutual (PSum.inr (PSum.inr n))"),
            "{printed}"
        );
        assert!(
            printed.contains("fun n => a._mutual (PSum.inr (PSum.inl n))"),
            "{printed}"
        );
        let engine = check(base, ABC);
        let order = ["a", "c", "b"];
        assert_member(
            &engine,
            "a",
            &order,
            "(fun (a._mutual (PSum.inl Nat (PSum Nat Nat) #0)))",
        );
        assert_member(
            &engine,
            "c",
            &order,
            "(fun (a._mutual (PSum.inr Nat (PSum Nat Nat) (PSum.inl Nat Nat #0))))",
        );
        assert_member(
            &engine,
            "b",
            &order,
            "(fun (a._mutual (PSum.inr Nat (PSum Nat Nat) (PSum.inr Nat Nat #0))))",
        );
        assert_auxiliary(&engine, "a._mutual");
        assert_companions(&engine, &["a", "c", "b"]);
        // a 5 = c 4 = b 3 = a 2 = c 1 = b 0 = 1, as the pin prints.
        assert!(printed.ends_with("1\n"), "{printed}");
        assert_eq!(evaluate(&engine, "#eval a 5"), ClosedVmValue::Scalar(1));
    });
}

#[test]
fn a_nonrecursive_member_is_published_after_its_recursive_component() {
    let source = format!(
        "{}def d (n : Nat) : Bool := ev n && od n\nend\n",
        EVEN_ODD.trim_end().trim_end_matches("end")
    );
    on_large_stack(move |base| {
        let printed = oracle(&format!("{source}#print d\n#eval d 4\n"), true);
        assert!(printed.contains("def d : Nat → Bool"), "{printed}");
        let engine = check(base, &source);
        let d = definition(&engine, "d");
        assert_eq!(d.all, vec![n("d")]);
        assert_ne!(
            table(engine.environment()).unwrap().status(&n("d")),
            Reducibility::Irreducible
        );
        assert_member(
            &engine,
            "ev",
            &["ev", "od"],
            "(fun (ev._mutual (PSum.inl Nat Nat #0)))",
        );
        // ev 4 && od 4 = true && false.
        assert_eq!(evaluate(&engine, "#eval d 4"), ClosedVmValue::Scalar(0));
    });
}

/// The pin only warns ("unused `termination_by`, function is not recursive")
/// for a hint on a member outside every recursive component.
#[test]
fn hints_on_nonrecursive_members_are_ignored() {
    let source = "mutual
def p (n : Nat) : Nat := q n
termination_by n
def q (n : Nat) : Nat := n
end
";
    on_large_stack(move |base| {
        let printed = oracle(source, true);
        assert!(printed.contains("unused `termination_by`"), "{printed}");
        let engine = check(base, source);
        assert_eq!(definition(&engine, "p").all, vec![n("p")]);
        assert_ne!(
            table(engine.environment()).unwrap().status(&n("p")),
            Reducibility::Irreducible
        );
        assert!(!engine.environment().contains(&n("p._mutual")));
    });
}

#[test]
fn a_call_that_does_not_decrease_is_refused() {
    let source = "mutual
def a (n : Nat) : Nat := if h : n = 0 then 0 else b (n + 2)
termination_by n
def b (n : Nat) : Nat := if h : n = 0 then 1 else a (n - 1)
termination_by n
end
";
    on_large_stack(move |base| {
        let printed = oracle(source, false);
        assert!(printed.contains("failed to prove termination"), "{printed}");
        assert!(printed.contains("⊢ n + 2 < n"), "{printed}");
        let refusal = refuse(base, source);
        eprintln!("non-decreasing call: {refusal}");
        assert!(!base.environment().contains(&n("a")));
        assert!(!base.environment().contains(&n("a._mutual")));
    });
}

/// `vendor/lean4-src/tests/elab_fail/mutwftypemismatch.lean`, both namespaces.
#[test]
fn measures_of_different_types_are_refused() {
    let first = "namespace Ex1
mutual
def foo : Nat → Nat
 | 0   => 1
 | n+1 => bar n
termination_by n => n

def bar : Nat → Nat
 | 0   => 1
 | n+1 => foo n
termination_by n => n > 2
end
end Ex1
";
    let second = "namespace Ex2
mutual
def foo (fixed : Nat) : Nat → Nat
 | 0   => 1
 | n+1 => bar fixed n
termination_by n => n

def bar (fixed : Nat) : Nat → Nat
 | 0   => 1
 | n+1 => foo fixed n
termination_by n => (⟨n, sorry⟩ : Fin fixed)
end
end Ex2
";
    on_large_stack(move |base| {
        for source in [first, second] {
            let printed = oracle(source, false);
            assert!(
                printed.contains(
                    "The termination measures of mutually recursive functions must have the same return type"
                ),
                "{printed}"
            );
            let refusal = refuse(base, source);
            eprintln!("measure type mismatch: {refusal}");
        }
    });
}

#[test]
fn generic_mutual_measures_prove_and_execute_both_lexicographic_coordinates() {
    let source = r#"mutual
def lexLeft (n m : Nat) : Nat :=
  if hm : 0 < m then lexRight n (m - 1) + 1
  else if hn : 0 < n then lexRight (n - 1) 2 + 1 else 0
termination_by (n, m)
decreasing_by
  exact Prod.Lex.right n (Nat.sub_lt hm (Nat.succ_pos 0))
  exact Prod.Lex.left 2 m (Nat.sub_lt hn (Nat.succ_pos 0))
def lexRight (n m : Nat) : Nat :=
  if hm : 0 < m then lexLeft n (m - 1) + 1
  else if hn : 0 < n then lexLeft (n - 1) 2 + 1 else 0
termination_by (n, m)
decreasing_by
  exact Prod.Lex.right n (Nat.sub_lt hm (Nat.succ_pos 0))
  exact Prod.Lex.left 2 m (Nat.sub_lt hn (Nat.succ_pos 0))
end
"#;
    on_generic_stack(move |base| {
        let printed = oracle(
            &format!("{source}\n#eval lexLeft 3 4\n#eval lexRight 2 5"),
            true,
        );
        assert_eq!(printed, "13\n11\n");
        let engine = check(base, source);
        assert_auxiliary_fix(&engine, "lexLeft._mutual", "WellFounded.fix");
        assert_companions(&engine, &["lexLeft", "lexRight"]);
        for (query, expected) in [("lexLeft 3 4", 13), ("lexRight 2 5", 11)] {
            assert_eq!(
                evaluate(&engine, &format!("#eval {query}")),
                ClosedVmValue::Scalar(expected),
            );
        }
        // The wrappers must not acquire structural recursion's reducibility.
        let proof = "example : lexLeft 0 0 = 0 := rfl";
        oracle(&format!("{source}\n{proof}"), false);
        refuse(&engine, proof);
    });
}

#[test]
fn generic_mutual_nat_measures_honor_a_custom_well_founded_relation() {
    let source = r#"local instance : WellFoundedRelation Nat :=
  invImage (fun n : Nat => 2 - n) Nat.lt_wfRel
mutual
def growLeft (n : Nat) : Nat :=
  if h : 0 < 2 - n then growRight 2 + 20 else 0
termination_by n
decreasing_by exact h
def growRight (n : Nat) : Nat :=
  if h : 0 < 2 - n then growLeft 2 + 22 else 0
termination_by n
decreasing_by exact h
end
"#;
    on_generic_stack(move |base| {
        assert_eq!(
            oracle(
                &format!("{source}\n#eval growLeft 0\n#eval growRight 0"),
                true
            ),
            "20\n22\n"
        );
        let engine = check(base, source);
        assert_auxiliary_fix(&engine, "growLeft._mutual", "WellFounded.fix");
        for (query, expected) in [("growLeft 0", 20), ("growRight 0", 22)] {
            assert_eq!(
                evaluate(&engine, &format!("#eval {query}")),
                ClosedVmValue::Scalar(expected),
            );
        }
    });
}

#[test]
fn generic_mutual_measure_types_may_depend_on_fixed_parameters() {
    let source = r#"local instance (bound : Nat) : WellFoundedRelation (Fin bound) :=
  invImage (fun p : Fin bound => p.val) Nat.lt_wfRel
mutual
def finLeft (bound : Nat) (p : Fin (Nat.succ bound)) : Nat :=
  if h : 0 < p.val then finRight bound (Fin.mk 0 (Nat.succ_pos bound)) + 20 else 0
termination_by p
decreasing_by exact h
def finRight (bound : Nat) (p : Fin (Nat.succ bound)) : Nat :=
  if h : 0 < p.val then finLeft bound (Fin.mk 0 (Nat.succ_pos bound)) + 22 else 0
termination_by p
decreasing_by exact h
end
"#;
    on_generic_stack(move |base| {
        assert_eq!(
            oracle(
                &format!(
                    "{source}\n#eval finLeft 7 (Fin.mk 3 (by decide))\n#eval finRight 4 (Fin.mk 2 (by decide))"
                ),
                true,
            ),
            "20\n22\n"
        );
        let engine = check(base, source);
        assert_auxiliary_fix(&engine, "finLeft._mutual", "WellFounded.fix");
        for (query, expected) in [
            ("finLeft 7 (Fin.mk 3 (by decide))", 20),
            ("finRight 4 (Fin.mk 2 (by decide))", 22),
        ] {
            assert_eq!(
                evaluate(&engine, &format!("#eval {query}")),
                ClosedVmValue::Scalar(expected),
            );
        }
    });
}

#[test]
fn generic_mutual_relations_use_fixed_instance_parameters() {
    let source = r#"mutual
def fixedDictLeft [r : WellFoundedRelation Nat]
    (step : ∀ n, 0 < 2 - n → r.rel 2 n) (n : Nat) : Nat :=
  if h : 0 < 2 - n then fixedDictRight step 2 + 20 else 0
termination_by n
decreasing_by exact step n h
def fixedDictRight [r : WellFoundedRelation Nat]
    (step : ∀ n, 0 < 2 - n → r.rel 2 n) (n : Nat) : Nat :=
  if h : 0 < 2 - n then fixedDictLeft step 2 + 22 else 0
termination_by n
decreasing_by exact step n h
end
"#;
    on_generic_stack(move |base| {
        let arguments = "(invImage (fun n : Nat => 2 - n) Nat.lt_wfRel) (fun n h => by change 0 < 2 - n; exact h) 0";
        let left = format!("#eval @fixedDictLeft {arguments}");
        let right = format!("#eval @fixedDictRight {arguments}");
        assert_eq!(
            oracle(&format!("{source}\n{left}\n{right}"), true),
            "20\n22\n"
        );
        let engine = check(base, source);
        assert_auxiliary_fix(&engine, "fixedDictLeft._mutual", "WellFounded.fix");
        assert_eq!(evaluate(&engine, &left), ClosedVmValue::Scalar(20));
        assert_eq!(evaluate(&engine, &right), ClosedVmValue::Scalar(22));
    });
}

#[test]
fn generic_mutual_relations_ignore_unused_section_instances() {
    let source = r#"section
variable [r : WellFoundedRelation Nat]
mutual
def scopeLeft (n : Nat) : Nat := if h : n = 0 then 0 else scopeRight (n - 1) + 1
termination_by n
decreasing_by exact Nat.sub_lt (Nat.pos_of_ne_zero h) (Nat.succ_pos 0)
def scopeRight (n : Nat) : Nat := if h : n = 0 then 1 else scopeLeft (n - 1) + 2
termination_by n
decreasing_by exact Nat.sub_lt (Nat.pos_of_ne_zero h) (Nat.succ_pos 0)
end
end
"#;
    on_generic_stack(move |base| {
        assert_eq!(oracle(&format!("{source}\n#eval scopeLeft 2"), true), "3\n");
        let engine = check(base, source);
        assert_auxiliary(&engine, "scopeLeft._mutual");
        assert_eq!(
            evaluate(&engine, "#eval scopeLeft 2"),
            ClosedVmValue::Scalar(3)
        );
    });
}

#[test]
fn generic_mutual_measure_types_cannot_depend_on_varying_parameters() {
    let source = r#"mutual
def badLeft (n : Nat) (p : Fin (Nat.succ n)) : Nat :=
  badRight (n + 1) (Fin.mk 0 (Nat.succ_pos (n + 1)))
termination_by p
def badRight (n : Nat) (p : Fin (Nat.succ n)) : Nat :=
  badLeft (n + 1) (Fin.mk 0 (Nat.succ_pos (n + 1)))
termination_by p
end
"#;
    on_generic_stack(move |base| {
        let printed = oracle(source, false);
        assert!(printed.contains("varying parameters"), "{printed}");
        let refusal = refuse(base, source);
        assert!(refusal.contains("varying parameters"), "{refusal}");
        for name in [
            "badLeft",
            "badRight",
            "badLeft._mutual",
            "badLeft._unsafe_rec",
        ] {
            assert!(!base.environment().contains(&n(name)));
        }
    });
}

#[test]
fn inferred_mutual_nat_measures_use_one_checked_fixpoint() {
    let source = r#"mutual
def descendLeft (n : Nat) : Nat :=
  if h : n = 0 then 7 else descendRight (n - 1)
def descendRight (n : Nat) : Nat :=
  if h : n = 0 then 9 else descendLeft (n - 1)
end
"#;
    on_large_stack(move |base| {
        assert_eq!(
            oracle(
                &format!("{source}#eval descendLeft 4\n#eval descendLeft 5\n"),
                true,
            ),
            "7\n9\n",
        );
        let engine = check(base, source);
        assert_auxiliary(&engine, "descendLeft._mutual");
        assert_companions(&engine, &["descendLeft", "descendRight"]);
        for name in ["descendLeft", "descendRight"] {
            assert_eq!(
                table(engine.environment()).unwrap().status(&n(name)),
                Reducibility::Irreducible,
            );
            assert_eq!(definition(&engine, name).safety, DefinitionSafety::Safe);
        }
        assert_eq!(
            evaluate(&engine, "#eval descendLeft 4"),
            ClosedVmValue::Scalar(7)
        );
        assert_eq!(
            evaluate(&engine, "#eval descendLeft 5"),
            ClosedVmValue::Scalar(9)
        );
    });
}

#[test]
fn inferred_mutual_measures_try_later_and_nonuniform_parameter_positions() {
    let source = r#"mutual
def accLeft (a n : Nat) : Nat :=
  if h : n = 0 then a else accRight (a + 1) (n - 1)
def accRight (a n : Nat) : Nat :=
  if h : n = 0 then a else accLeft (a + 2) (n - 1)
end
mutual
def swappedLeft (n a : Nat) : Nat :=
  if h : n = 0 then a else swappedRight (a + 1) (n - 1)
def swappedRight (a n : Nat) : Nat :=
  if h : n = 0 then a else swappedLeft (n - 1) (a + 2)
end
"#;
    on_large_stack(move |base| {
        assert_eq!(
            oracle(
                &format!("{source}#eval accLeft 10 5\n#eval swappedLeft 5 10\n"),
                true,
            ),
            "17\n17\n",
        );
        let engine = check(base, source);
        for expression in ["#eval accLeft 10 5", "#eval swappedLeft 5 10"] {
            assert_eq!(evaluate(&engine, expression), ClosedVmValue::Scalar(17));
        }
        assert_auxiliary(&engine, "accLeft._mutual");
        assert_auxiliary(&engine, "swappedLeft._mutual");
    });
}

#[test]
fn inferred_mutual_measures_retain_fixed_prefixes_and_decreasing_scripts() {
    let source = r#"mutual
def proofLeft (offset n : Nat) : Nat :=
  if h : n = 0 then offset else proofRight offset (n - 1)
decreasing_by omega
def proofRight (offset n : Nat) : Nat :=
  if h : n = 0 then offset + 1 else proofLeft offset (n - 1)
decreasing_by omega
end
"#;
    on_large_stack(move |base| {
        assert_eq!(
            oracle(&format!("{source}#eval proofLeft 8 5\n"), true),
            "9\n"
        );
        let engine = check(base, source);
        assert_auxiliary(&engine, "proofLeft._mutual");
        assert_eq!(
            evaluate(&engine, "#eval proofLeft 8 5"),
            ClosedVmValue::Scalar(9)
        );
    });
}

#[test]
fn inferred_mutual_lexicographic_measures_allow_resets_and_reordered_arguments() {
    let uniform = r#"mutual
def inferLexLeft (n m : Nat) : Nat :=
  if hm : 0 < m then inferLexRight n (m - 1) + 1
  else if hn : 0 < n then inferLexRight (n - 1) 2 + 1 else 0
def inferLexRight (n m : Nat) : Nat :=
  if hm : 0 < m then inferLexLeft n (m - 1) + 1
  else if hn : 0 < n then inferLexLeft (n - 1) 2 + 1 else 0
end
"#;
    // Both uniform columns already fail in the left member. Querying the right
    // member for either would reach `repeat skip` and must exhaust its budget,
    // never silently fall back. The aligned columns and final tuple are proved
    // by decreasing_tactic, and the right member's call order is reversed.
    let reordered = r#"mutual
def inferLexLeft (n m : Nat) : Nat :=
  if hm : 0 < m then inferLexRight (m - 1) n + 1
  else if hn : 0 < n then inferLexRight 2 (n - 1) + 1 else 0
def inferLexRight (m n : Nat) : Nat :=
  if hm : m = 0 then
    if hn : 0 < n then inferLexLeft (n - 1) 2 + 1 else 0
  else inferLexLeft n (m - 1) + 1
decreasing_by all_goals first | decreasing_tactic | repeat skip
end
"#;
    on_large_stack(move |base| {
        for (source, right) in [
            (uniform, "#eval inferLexRight 2 5"),
            (reordered, "#eval inferLexRight 5 2"),
        ] {
            assert_eq!(
                oracle(&format!("{source}#eval inferLexLeft 3 4\n{right}\n"), true),
                "13\n11\n",
            );
            let engine = check(base, source);
            assert_auxiliary_fix(&engine, "inferLexLeft._mutual", "WellFounded.fix");
            assert_companions(&engine, &["inferLexLeft", "inferLexRight"]);
            assert!(
                shape(&definition(&engine, "inferLexLeft._mutual").value)
                    .contains("Prod.mk Nat Nat"),
                "the checked fixpoint must retain the inferred tuple"
            );
            assert_eq!(
                evaluate(&engine, "#eval inferLexLeft 3 4"),
                ClosedVmValue::Scalar(13)
            );
            assert_eq!(evaluate(&engine, right), ClosedVmValue::Scalar(11));
        }
    });
}

#[test]
fn inferred_mutual_lexicographic_measures_refuse_uncovered_and_increasing_cycles() {
    let uncovered = r#"mutual
def badTupleLeft (n m : Nat) : Nat :=
  if h : 0 < n then badTupleRight (n - 1) (m + 1) else badTupleRight n m
def badTupleRight (n m : Nat) : Nat := badTupleLeft n m
end
"#;
    let increasing = r#"mutual
def badTupleLeft (n m : Nat) : Nat :=
  if h : 0 < n then badTupleRight (n - 1) (m + 1) else 0
def badTupleRight (n m : Nat) : Nat :=
  if h : 0 < m then badTupleLeft (n + 1) (m - 1) else 0
end
"#;
    on_large_stack(move |base| {
        for source in [uncovered, increasing] {
            oracle(source, false);
            refuse(base, source);
            for name in [
                "badTupleLeft",
                "badTupleRight",
                "badTupleLeft._mutual",
                "badTupleLeft._unsafe_rec",
                "badTupleRight._unsafe_rec",
            ] {
                assert!(!base.environment().contains(&n(name)));
            }
        }
        let recovered = check(base, "def afterFailedTuple : Nat := 17");
        assert_eq!(
            evaluate(&recovered, "#eval afterFailedTuple"),
            ClosedVmValue::Scalar(17)
        );
    });
}

#[test]
fn inferred_mutual_measures_ignore_constant_size_functions() {
    let source = r#"mutual
def measureHop (f : Nat → Nat) (n : Nat) : Nat :=
  if h : n = 0 then f 0 else measureSkip (fun x => f (x + 1)) (n - 1)
def measureSkip (f : Nat → Nat) (n : Nat) : Nat :=
  if h : n = 0 then f 0 else measureHop (fun x => f (x + 2)) (n - 1)
end
"#;
    on_large_stack(move |base| {
        assert_eq!(
            oracle(
                &format!(
                    "{source}#eval measureHop (fun x => x) 4\n#eval measureHop (fun x => x) 5\n"
                ),
                true,
            ),
            "6\n7\n",
        );
        let engine = check(base, source);
        assert_auxiliary(&engine, "measureHop._mutual");
        for (query, expected) in [
            ("#eval measureHop (fun x => x) 4", 6),
            ("#eval measureHop (fun x => x) 5", 7),
        ] {
            assert_eq!(evaluate(&engine, query), ClosedVmValue::Scalar(expected));
        }
    });
}

#[test]
fn inferred_mutual_measures_ignore_type_and_proof_parameters() {
    let source = r#"mutual
def typedLeft (α : Type) (n : Nat) : Nat :=
  if h : n = 0 then 2 else typedRight (α × α) (n - 1)
def typedRight (α : Type) (n : Nat) : Nat :=
  if h : n = 0 then 3 else typedLeft (α × α) (n - 1)
end
mutual
def erasedLeft (n : Nat) (_h : True) : Nat :=
  if he : n = 0 then 4 else erasedRight (n - 1) True.intro
def erasedRight (n : Nat) (_h : True) : Nat :=
  if he : n = 0 then 5 else erasedLeft (n - 1) True.intro
end
"#;
    on_large_stack(move |base| {
        assert_eq!(
            oracle(
                &format!(
                    "{source}#eval typedLeft Nat 4\n#eval typedLeft Nat 5\n#eval erasedLeft 4 True.intro\n#eval erasedLeft 5 True.intro\n"
                ),
                true,
            ),
            "2\n3\n4\n5\n",
        );
        let engine = check(base, source);
        for (query, expected) in [
            ("#eval typedLeft Nat 4", 2),
            ("#eval typedLeft Nat 5", 3),
            ("#eval erasedLeft 4 True.intro", 4),
            ("#eval erasedLeft 5 True.intro", 5),
        ] {
            assert_eq!(evaluate(&engine, query), ClosedVmValue::Scalar(expected));
        }
    });
}

#[test]
fn inferred_mutual_measures_use_a_nonconstant_size_of_instance() {
    let source = r#"structure MeasureBox where
  value : Nat
mutual
def boxLeft : MeasureBox → Nat
  | ⟨0⟩ => 7
  | ⟨n+1⟩ => boxRight ⟨n⟩
def boxRight : MeasureBox → Nat
  | ⟨0⟩ => 9
  | ⟨n+1⟩ => boxLeft ⟨n⟩
end
"#;
    on_large_stack(move |base| {
        assert_eq!(
            oracle(
                &format!("{source}#eval boxLeft ⟨4⟩\n#eval boxLeft ⟨5⟩\n"),
                true,
            ),
            "7\n9\n",
        );
        let engine = check(base, source);
        assert_auxiliary(&engine, "boxLeft._mutual");
        assert_companions(&engine, &["boxLeft", "boxRight"]);
        assert!(
            shape(&definition(&engine, "boxLeft._mutual").value)
                .contains("SizeOf.sizeOf MeasureBox"),
            "the inferred measure must retain its selected SizeOf application"
        );
        assert_eq!(
            evaluate(&engine, "#eval boxLeft ⟨4⟩"),
            ClosedVmValue::Scalar(7)
        );
        assert_eq!(
            evaluate(&engine, "#eval boxLeft ⟨5⟩"),
            ClosedVmValue::Scalar(9)
        );
    });
}

#[test]
fn inferred_size_of_measures_do_not_accept_nondecreasing_mutual_calls() {
    let source = r#"structure BadMeasureBox where
  value : Nat
mutual
def badBoxLeft (x : BadMeasureBox) : Nat := badBoxRight ⟨x.value + 1⟩
def badBoxRight (x : BadMeasureBox) : Nat := badBoxLeft x
end
"#;
    on_large_stack(move |base| {
        oracle(source, false);
        refuse(base, source);
        for name in ["badBoxLeft", "badBoxRight", "badBoxLeft._mutual"] {
            assert!(!base.environment().contains(&n(name)));
        }
    });
}

#[test]
fn inferred_mutual_measures_refuse_nondecreasing_calls_and_recover() {
    let source = r#"mutual
def badLeft (n : Nat) : Nat := badRight (n + 1)
def badRight (n : Nat) : Nat := badLeft n
end
"#;
    on_large_stack(move |base| {
        oracle(source, false);
        refuse(base, source);
        for name in [
            "badLeft",
            "badRight",
            "badLeft._mutual",
            "badLeft._unsafe_rec",
        ] {
            assert!(!base.environment().contains(&n(name)));
        }
        let recovery = "mutual\ndef badLeft (n : Nat) : Nat := if h : n = 0 then 3 else badRight (n - 1)\ndef badRight (n : Nat) : Nat := if h : n = 0 then 5 else badLeft (n - 1)\nend\n";
        oracle(recovery, true);
        let engine = check(base, recovery);
        assert_eq!(
            evaluate(&engine, "#eval badLeft 1"),
            ClosedVmValue::Scalar(5)
        );
    });
}

/// The pin reports "incomplete set of termination hints" (exit 1) and then still
/// defines the group by GuessLex. The source transaction refuses the whole group.
#[test]
fn a_member_without_a_measure_is_refused() {
    let source = "mutual
def a (n : Nat) : Nat := if h : n = 0 then 0 else b (n - 1)
termination_by n
def b (n : Nat) : Nat := if h : n = 0 then 1 else a (n - 1)
end
";
    on_large_stack(move |base| {
        let printed = oracle(source, false);
        assert!(
            printed.contains("incomplete set of termination hints"),
            "{printed}"
        );
        let refusal = refuse(base, source);
        eprintln!("incomplete hints: {refusal}");
        assert!(!base.environment().contains(&n("a")));
    });
}

/// `vendor/lean4-src/tests/elab/955.lean`: measures that are themselves `match`es.
#[test]
fn upstream_955_match_measures() {
    let source = "namespace Ex2
mutual
  def isEven : Nat → Bool
    | 0 => true
    | n+1 => isOdd n
  termination_by n =>
    match n with
    | _ => n

  def isOdd : Nat → Bool
    | 0 => false
    | n+1 => isEven n
  termination_by n =>
    match n with
    | _ => n
end
end Ex2
";
    on_large_stack(move |base| {
        oracle(source, true);
        let engine = check(base, source);
        assert_member(
            &engine,
            "Ex2.isOdd",
            &["Ex2.isEven", "Ex2.isOdd"],
            "(fun (Ex2.isEven._mutual (PSum.inr Nat Nat #0)))",
        );
        assert_auxiliary(&engine, "Ex2.isEven._mutual");
        assert_eq!(
            evaluate(&engine, "#eval Ex2.isEven 6"),
            ClosedVmValue::Scalar(1)
        );
    });
}

/// `vendor/lean4-src/tests/elab/issue2925.lean`: member types that are
/// definitions unfolding to function types, and a member with two varying
/// arguments packed as a `PSigma`.
#[test]
fn upstream_issue2925_function_type_definitions() {
    let source = "def FunType := Nat → Nat
def Fun2Type := Nat → Nat → Nat

mutual
def foo : FunType
  | .zero => 0
  | .succ n => bar n
termination_by n => n
def bar : Nat → Nat
  | .zero => 0
  | .succ n => baz n 0
termination_by n => n
def baz : Fun2Type
  | .zero, m => 0
  | .succ n, m => foo n
termination_by n _ => n
end
";
    on_large_stack(move |base| {
        let printed = oracle(&format!("{source}#print baz\n"), true);
        assert!(
            printed.contains("fun a a_1 => foo._mutual (PSum.inr (PSum.inr ⟨a, a_1⟩))"),
            "{printed}"
        );
        let engine = check(base, source);
        let order = ["foo", "bar", "baz"];
        assert_member(
            &engine,
            "bar",
            &order,
            "(fun (foo._mutual (PSum.inr Nat (PSum Nat (PSigma Nat (fun Nat))) (PSum.inl Nat (PSigma Nat (fun Nat)) #0))))",
        );
        assert_member(
            &engine,
            "baz",
            &order,
            "(fun (fun (foo._mutual (PSum.inr Nat (PSum Nat (PSigma Nat (fun Nat))) (PSum.inr Nat (PSigma Nat (fun Nat)) (PSigma.mk Nat (fun Nat) #1 #0))))))",
        );
        assert_auxiliary(&engine, "foo._mutual");
        assert_companions(&engine, &order);
        assert_eq!(evaluate(&engine, "#eval foo 5"), ClosedVmValue::Scalar(0));
    });
}

#[test]
fn section_captures_flow_through_measures_and_acyclic_peers() {
    let source = "section\nvariable (unused : String) (offset : Nat)\nmutual\n\
        def wfCapturedLeft (n : Nat) : Nat := if h : n = 0 then wfCapturedHelper 0 else wfCapturedRight (n-1) + 1\n\
        termination_by n + offset\ndecreasing_by omega\n\
        def wfCapturedRight (n : Nat) : Nat := if h : n = 0 then wfCapturedHelper 1 else wfCapturedLeft (n-1) + 2\n\
        termination_by n + offset\ndecreasing_by omega\n\
        def wfCapturedHelper (n : Nat) : Nat := offset + n\nend\nend\n";
    on_large_stack(move |base| {
        let printed = oracle(
            &format!("{source}#eval wfCapturedLeft 7 2\n#eval wfCapturedRight 7 2\n"),
            true,
        );
        for expected in ["10", "11"] {
            assert!(printed.lines().any(|line| line == expected), "{printed}");
        }
        let engine = check(base, source);
        assert_member(
            &engine,
            "wfCapturedLeft",
            &["wfCapturedLeft", "wfCapturedRight"],
            "(fun (fun (wfCapturedLeft._mutual #1 (PSum.inl Nat Nat #0))))",
        );
        assert_auxiliary(&engine, "wfCapturedLeft._mutual");
        assert_companions(&engine, &["wfCapturedLeft", "wfCapturedRight"]);
        assert_eq!(
            evaluate(&engine, "#eval wfCapturedLeft 7 2"),
            ClosedVmValue::Scalar(10)
        );
        assert_eq!(
            evaluate(&engine, "#eval wfCapturedRight 7 2"),
            ClosedVmValue::Scalar(11)
        );
    });
}

#[test]
fn section_captures_preserve_polymorphic_values_and_instance_dictionaries() {
    let values = "universe u\nsection\nvariable (A : Type u) (left right : A)\nmutual\n\
        def wfPickLeft (n : Nat) : A := if h : n = 0 then left else wfPickRight (n-1)\n\
        termination_by n\ndecreasing_by omega\n\
        def wfPickRight (n : Nat) : A := if h : n = 0 then right else wfPickLeft (n-1)\n\
        termination_by n\ndecreasing_by omega\nend\nend\n";
    let instance = "universe u\nsection\nvariable {A : Type u} [Inhabited A]\nmutual\n\
        def wfDefaultLeft (n : Nat) : A := if h : n = 0 then default else wfDefaultRight (n-1)\n\
        termination_by n\ndecreasing_by omega\n\
        def wfDefaultRight (n : Nat) : A := if h : n = 0 then default else wfDefaultLeft (n-1)\n\
        termination_by n\ndecreasing_by omega\nend\nend\n";
    on_large_stack(move |base| {
        for (source, member, peer, query, expected) in [
            (
                values,
                "wfPickLeft",
                "wfPickRight",
                "#eval wfPickLeft Nat 7 13 3",
                13,
            ),
            (
                instance,
                "wfDefaultLeft",
                "wfDefaultRight",
                "#eval (wfDefaultRight 3 : Nat)",
                0,
            ),
        ] {
            oracle(&format!("{source}{query}\n"), true);
            let engine = check(base, source);
            let definition = definition(&engine, member);
            assert_eq!(definition.base.level_params, vec![n("u")]);
            assert!(!definition.base.type_.has_fvar());
            assert!(!definition.value.has_fvar());
            assert_eq!(
                table(engine.environment()).unwrap().status(&n(member)),
                Reducibility::Irreducible
            );
            assert_companions(&engine, &[member, peer]);
            assert_eq!(evaluate(&engine, query), ClosedVmValue::Scalar(expected));
        }
    });
}

#[test]
fn section_captures_preserve_shadowed_parameters_and_measure_aliases() {
    let source = "section\nvariable (value : Nat)\nmutual\n\
        def wfShadow (value : Nat) : Nat := match value with\n\
        | 0 => 0\n| n+1 => wfPeer n\ntermination_by value\n\
        def wfPeer : Nat -> Nat\n| 0 => value\n| n+1 => wfShadow n\n\
        termination_by n => n\nend\nend\n";
    on_large_stack(move |base| {
        oracle(
            &format!("{source}#eval wfShadow 7 3\n#eval wfPeer 7 3\n"),
            true,
        );
        let engine = check(base, source);
        assert_companions(&engine, &["wfShadow", "wfPeer"]);
        assert_eq!(
            evaluate(&engine, "#eval wfShadow 7 3"),
            ClosedVmValue::Scalar(7)
        );
        assert_eq!(
            evaluate(&engine, "#eval wfPeer 7 3"),
            ClosedVmValue::Scalar(0)
        );
    });
}

#[test]
fn section_captures_exclude_hint_only_variables_and_nondecreasing_calls() {
    let measure_only = "section\nvariable (offset : Nat)\nmutual\n\
        def measureLeft (n : Nat) : Nat := if h : n = 0 then 0 else measureRight (n-1) + 1\n\
        termination_by n + offset\ndecreasing_by omega\n\
        def measureRight (n : Nat) : Nat := if h : n = 0 then 1 else measureLeft (n-1) + 2\n\
        termination_by n + offset\ndecreasing_by omega\nend\nend\n";
    let unused_measure_value = "section\nvariable (offset : Nat)\nmutual\n\
        def measureLeft (n : Nat) : Nat := if h : n = 0 then 0 else measureRight (n-1) + 1\n\
        termination_by let unused := offset; n\ndecreasing_by omega\n\
        def measureRight (n : Nat) : Nat := if h : n = 0 then 1 else measureLeft (n-1) + 2\n\
        termination_by n\ndecreasing_by omega\nend\nend\n";
    let nondecreasing = "section\nvariable (offset : Nat)\nmutual\n\
        def wfBadLeft (n : Nat) : Nat := if h : n = 0 then offset else wfBadRight n\n\
        termination_by n\ndecreasing_by omega\n\
        def wfBadRight (n : Nat) : Nat := wfBadLeft n\n\
        termination_by n\ndecreasing_by omega\nend\nend\n";
    let proof_only = "section\nvariable (secret : Nat)\nmutual\n\
        def proofScopeLeft (n : Nat) : Nat := if h : n = 0 then 0 else proofScopeRight (n-1) + 1\n\
        termination_by n\ndecreasing_by\n  let unused := secret\n  omega\n\
        def proofScopeRight (n : Nat) : Nat := if h : n = 0 then 1 else proofScopeLeft (n-1) + 2\n\
        termination_by n\ndecreasing_by omega\nend\nend\n";
    on_large_stack(move |base| {
        for source in [
            measure_only,
            unused_measure_value,
            nondecreasing,
            proof_only,
        ] {
            oracle(source, false);
            refuse(base, source);
            assert!(!base.environment().contains(&n("measureLeft")));
            assert!(!base.environment().contains(&n("wfBadLeft")));
        }
        let recovery = proof_only.replace("  let unused := secret\n", "");
        let printed = oracle(&format!("{recovery}#eval proofScopeLeft 2\n"), true);
        assert!(printed.lines().any(|line| line == "3"), "{printed}");
        let engine = check(base, &recovery);
        assert_eq!(
            evaluate(&engine, "#eval proofScopeLeft 2"),
            ClosedVmValue::Scalar(3)
        );
    });
}

#[test]
fn auto_bound_mutual_universes_preserve_checked_interfaces_and_execution() {
    on_generic_stack(move |base| {
        let source = format!(
            "{AUTO_UNIVERSE}\
             example : True := fn (fun (_ : True) => True.intro) True.intro 4\n\
             def higherUniverse : Type := fn (fun (A : Type) => A) Nat 2\n"
        );
        let printed = oracle(
            &format!(
                "{source}\
                 #eval fn (fun (n : Nat) => n + 1) 4 7\n\
                 #eval gn (fun (n : Nat) => n + 1) 0 5 4\n"
            ),
            true,
        );
        for expected in ["11", "9"] {
            assert!(printed.lines().any(|line| line == expected), "{printed}");
        }
        let engine = check(base, &source);
        let levels = definition(&engine, "fn").base.level_params;
        assert_eq!(levels.len(), 1, "α ranges over Sort u, including Prop");
        for name in ["fn", "gn", "fn._unsafe_rec", "gn._unsafe_rec"] {
            let member = definition(&engine, name);
            assert_eq!(member.base.level_params, levels, "{name}");
            let ExprNode::ForallE { binder_type, .. } = member.base.type_.node() else {
                panic!("{name} binds α");
            };
            assert_eq!(binder_type, &Expr::sort(Level::param(levels[0].clone())));
            assert!(!member.base.type_.has_level_mvar());
            assert!(!member.value.has_level_mvar());
        }
        assert_auxiliary(&engine, "fn._mutual");
        assert_eq!(definition(&engine, "fn._mutual").base.level_params, levels);
        assert_companions(&engine, &["fn", "gn"]);
        assert_eq!(
            evaluate(&engine, "#eval fn (fun (n : Nat) => n + 1) 4 7"),
            ClosedVmValue::Scalar(11)
        );
        assert_eq!(
            evaluate(&engine, "#eval gn (fun (n : Nat) => n + 1) 0 5 4"),
            ClosedVmValue::Scalar(9)
        );
    });
}

#[test]
fn auto_bound_mutual_measures_support_independent_universes_and_lambda_aliases() {
    let independent = "mutual
def universeLeft (f : α → β) (a : α) (n : Nat) : β :=
  match n with
  | 0 => f a
  | n+1 => universeRight f a n
termination_by n
def universeRight (f : α → β) (a : α) (n : Nat) : β :=
  match n with
  | 0 => f a
  | n+1 => universeLeft f a n
termination_by n
end
";
    let lambdas = "mutual
def lambdaLeft (f : α → α) (a : α) : Nat → α := fun n =>
  match n with
  | 0 => a
  | n+1 => lambdaRight f (f a) n
termination_by n => n
def lambdaRight (f : α → α) (a : α) : Nat → α := fun n =>
  match n with
  | 0 => a
  | n+1 => lambdaLeft f (f a) n
termination_by n => n
end
";
    on_generic_stack(move |base| {
        for (source, member, peer, universes, query, expected) in [
            (
                independent,
                "universeLeft",
                "universeRight",
                2,
                "#eval universeLeft (fun (n : Nat) => n + 7) 3 5",
                10,
            ),
            (
                lambdas,
                "lambdaLeft",
                "lambdaRight",
                1,
                "#eval lambdaLeft (fun (n : Nat) => n + 1) 3 5",
                8,
            ),
        ] {
            let printed = oracle(&format!("{source}{query}\n"), true);
            assert!(
                printed.lines().any(|line| line == expected.to_string()),
                "{printed}"
            );
            let engine = check(base, source);
            let levels = definition(&engine, member).base.level_params;
            assert_eq!(levels.len(), universes);
            assert_eq!(definition(&engine, peer).base.level_params, levels);
            assert_auxiliary(&engine, &format!("{member}._mutual"));
            assert_companions(&engine, &[member, peer]);
            assert_eq!(evaluate(&engine, query), ClosedVmValue::Scalar(expected));
        }
    });
}

#[test]
fn auto_bound_mutual_universes_reject_bad_bodies_and_preserve_resource_stops() {
    on_generic_stack(move |base| {
        for source in [
            AUTO_UNIVERSE.replace("gn f (f (f a)) (f a) n", "gn f (f (f a)) (f a) (n+1)"),
            AUTO_UNIVERSE.replace("| 0 => a", "| 0 => true"),
            AUTO_UNIVERSE.replace("termination_by n", "termination_by missingMeasure"),
        ] {
            oracle(&source, false);
            refuse(base, &source);
            assert!(!base.environment().contains(&n("fn")));
            assert!(!base.environment().contains(&n("fn._mutual")));
        }
        let before = base.logical_root(&KVMap::new());
        let mut low = limits();
        low.kernel.steps = 1;
        match base.check_source_files(
            &[AUTO_UNIVERSE.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(low),
        ) {
            Err(error) => assert!(
                matches!(error.disposition().0, "resource" | "inconclusive"),
                "exhaustion is not a semantic refusal: {error:?}"
            ),
            Ok(fln::Outcome::Inconclusive(_)) => {}
            Ok(_) => panic!("a one-step budget cannot publish the mutual group"),
        }
        assert_eq!(base.logical_root(&KVMap::new()), before);
        let recovered = check(base, AUTO_UNIVERSE);
        assert_eq!(
            evaluate(&recovered, "#eval fn (fun (n : Nat) => n + 1) 4 7"),
            ClosedVmValue::Scalar(11)
        );
    });
}

/// Outside the supported slice a group stays a typed refusal: never a resource
/// stop, a fault, or a partial publication.
#[test]
fn shapes_outside_the_slice_stay_typed_refusals() {
    // `vendor/lean4-src/tests/elab_fail/mutwf1.lean`: the pin refuses both groups.
    let failing = "namespace Ex2
mutual
  def f : Nat → Bool → Nat
    | n, true  => 2 * f n false
    | 0, false => 1
    | n, false => n + g (n+1) -- Error
  termination_by n b => (n, if b then 2 else 1)

  def g (n : Nat) : Nat :=
    if h : n ≠ 0 then
      f (n-1) true
    else
      n
  termination_by (n, 0)
end
end Ex2
";
    on_large_stack(move |base| {
        oracle(failing, false);
        refuse(base, failing);
    });
}

/// Acceptance criterion for `fln-mutual-definitions-cayv`: structural vs well-founded
/// mutual selection matches the pin, and reducibility is observable via both `rfl` and
/// `decide` (accepted for structural members only, refused for well-founded wrappers).
#[test]
fn structural_and_well_founded_mutual_reducibility_matches_pin_for_rfl_and_decide() {
    let structural = r#"mutual
  def structEven : Nat → Bool
    | 0 => true
    | n+1 => structOdd n
  def structOdd : Nat → Bool
    | 0 => false
    | n+1 => structEven n
end
"#;
    let well_founded = r#"mutual
  def wfEven (n : Nat) : Bool :=
    match n with
    | 0 => true
    | k+1 => wfOdd k
  termination_by n
  def wfOdd (n : Nat) : Bool :=
    match n with
    | 0 => false
    | k+1 => wfEven k
  termination_by n
end
"#;
    on_generic_stack(move |base| {
        let structural_proofs = format!(
            "{structural}\nexample : structEven 4 = true := rfl\nexample : structOdd 3 = true := by decide\n"
        );
        oracle(&structural_proofs, true);
        let struct_engine = check(base, &structural_proofs);
        assert_ne!(
            table(struct_engine.environment())
                .unwrap()
                .status(&n("structEven")),
            Reducibility::Irreducible,
            "structural mutual members must remain reducible, unlike WF wrappers"
        );
        assert_eq!(
            evaluate(&struct_engine, "#eval structEven 10"),
            ClosedVmValue::Scalar(1),
        );

        let wf_eval = format!("{well_founded}\n#eval wfEven 10");
        assert_eq!(oracle(&wf_eval, true), "true\n");
        let wf_engine = check(base, well_founded);
        assert_eq!(
            table(wf_engine.environment()).unwrap().status(&n("wfEven")),
            Reducibility::Irreducible,
            "well-founded mutual wrappers must stay @[irreducible]"
        );
        assert_auxiliary(&wf_engine, "wfEven._mutual");
        assert_companions(&wf_engine, &["wfEven", "wfOdd"]);
        assert_eq!(
            evaluate(&wf_engine, "#eval wfEven 10"),
            ClosedVmValue::Scalar(1),
        );
        for proof in [
            "example : wfEven 0 = true := rfl",
            "example : wfEven 0 = true := by decide",
            "example : wfEven 0 = true := by with_reducible decide",
        ] {
            oracle(&format!("{well_founded}\n{proof}"), false);
            refuse(&wf_engine, proof);
        }
        for proof in [
            "example : wfEven 0 = true := by with_unfolding_all decide",
            "example : wfEven 2 = true := by with_unfolding_all decide",
        ] {
            oracle(&format!("{well_founded}\n{proof}"), true);
            check(&wf_engine, proof);
        }
    });
}

#[test]
fn well_founded_and_mutual_reserved_and_auxiliary_names_match_pin() {
    let wf = "def wf (n : Nat) : Nat :=\n  match n with\n  | 0 => 0\n  | k + 1 => wf k\ntermination_by n\n";
    let manual_wf =
        "def manualWf (n : Nat) : Nat :=\n  WellFounded.fix Nat.lt_wfRel.wf (fun k _ => k) n\n";
    let mut_wf = "mutual\n  def mwfA (n : Nat) : Nat :=\n    match n with\n    | 0 => 0\n    | k + 1 => mwfB k\n  termination_by n\n  def mwfB (n : Nat) : Nat :=\n    match n with\n    | 0 => 1\n    | k + 1 => mwfA k\n  termination_by n\nend\n";
    on_generic_stack(move |base| {
        let wf_engine = check(base, wf);
        let manual_engine = check(base, manual_wf);
        let mut_wf_engine = check(base, mut_wf);
        for (prefix, engine, decl, expected) in [
            (
                wf,
                &wf_engine,
                "def wf.induct : Nat := 1\n",
                "`wf.induct` is a reserved name",
            ),
            (
                wf,
                &wf_engine,
                "def wf.induct_unfolding : Nat := 1\n",
                "`wf.induct_unfolding` is a reserved name",
            ),
            (
                wf,
                &wf_engine,
                "def wf._unsafe_rec : Nat := 1\n",
                "`wf._unsafe_rec` has already been declared",
            ),
            (
                mut_wf,
                &mut_wf_engine,
                "def mwfA.mutual_induct : Nat := 1\n",
                "`mwfA.mutual_induct` is a reserved name",
            ),
            (
                mut_wf,
                &mut_wf_engine,
                "def mwfA.mutual_induct_unfolding : Nat := 1\n",
                "`mwfA.mutual_induct_unfolding` is a reserved name",
            ),
            (
                mut_wf,
                &mut_wf_engine,
                "def mwfA.induct : Nat := 1\n",
                "`mwfA.induct` is a reserved name",
            ),
            (
                mut_wf,
                &mut_wf_engine,
                "def mwfB.induct : Nat := 1\n",
                "`mwfB.induct` is a reserved name",
            ),
            (
                mut_wf,
                &mut_wf_engine,
                "def mwfB._unsafe_rec : Nat := 1\n",
                "`mwfB._unsafe_rec` has already been declared",
            ),
        ] {
            let pin_msg = oracle(&format!("{prefix}{decl}"), false);
            assert!(pin_msg.contains(expected), "{prefix}{decl}\n{pin_msg}");
            let error = engine
                .check_source_files(
                    &[decl.as_bytes()],
                    &KVMap::new(),
                    SourceCheckLimits::new(limits()),
                )
                .expect_err(decl)
                .to_string();
            assert!(error.contains(expected), "{decl}\n{error}");
        }
        for (prefix, engine, decl) in [
            (wf, &wf_engine, "def wf.mutual_induct : Nat := 1\n"),
            (wf, &wf_engine, "def wf._sunfold : Nat := 1\n"),
            (wf, &wf_engine, "def wf._f : Nat := 1\n"),
            (
                manual_wf,
                &manual_engine,
                "def manualWf.induct : Nat := 1\n",
            ),
            (
                mut_wf,
                &mut_wf_engine,
                "def mwfB.mutual_induct : Nat := 1\n",
            ),
            (mut_wf, &mut_wf_engine, "def mwfA._sunfold : Nat := 1\n"),
            (mut_wf, &mut_wf_engine, "def mwfB._f : Nat := 1\n"),
        ] {
            oracle(&format!("{prefix}{decl}"), true);
            check(engine, decl);
        }
    });
}
