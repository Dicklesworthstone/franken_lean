//! Preparing theorems on other threads changes nothing a program can show (FL-INV-01, bead
//! `franken_lean-feo`).
//!
//! `fln::look_ahead` elaborates and checks theorems before the command loop reaches them and lets
//! the loop publish a result only where doing the work again would give the same. This suite writes
//! files in which later theorems use, shadow, repeat and break earlier ones, in namespaces and
//! sections that decide which one a name means, and runs each at several thread counts. Everything
//! the run returns, its messages and the final environment's root must be those of the run without
//! workers. The files are complete `prelude` worlds, so each runs in milliseconds.
#![forbid(unsafe_code)]

use fln::source_check::modules::execution::{SourceProgramExecution, SourceProgramLimits};
use fln::source_check::modules::imported::SourceOleanImport;
use fln::{
    Budget, EngineExecutionLimits, EvaluationPresentation, KVMap, Name, Outcome, SourceModuleInput,
};
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::sync::{Mutex, MutexGuard, PoisonError};

const WORKERS: [usize; 3] = [1, 8, 32];

/// The count of prepared theorems is the process's, so one test runs at a time.
fn alone() -> MutexGuard<'static, ()> {
    static ALONE: Mutex<()> = Mutex::new(());
    ALONE.lock().unwrap_or_else(PoisonError::into_inner)
}

const WORLD: &str = "prelude
inductive And (a b : Prop) : Prop where
  | intro (left : a) (right : b) : And a b
inductive Or (a b : Prop) : Prop where
  | inl (h : a) : Or a b
  | inr (h : b) : Or a b
";

/// With these a theorem whose proof fails is reported and still declared, as under `Init`.
const RECOVERY: &str = "inductive Bool : Type where
  | false : Bool
  | true : Bool
inductive Lean.Name : Type where
  | anonymous : Lean.Name
axiom sorryAx (α : Sort u) (synthetic : Bool) : α
";

/// What it takes for a `match` to get a helper declaration of its own.
const MATCHERS: &str = "prelude
unsafe axiom lcErased : Type
unsafe axiom lcAny : Type
unsafe axiom lcVoid : Type
set_option bootstrap.inductiveCheckResultingUniverse false in
inductive PUnit : Sort u where
  | unit : PUnit
inductive Unit : Type where
  | unit : Unit
inductive Bool : Type where
  | false : Bool
  | true : Bool
";

/// Everything one run shows.
#[derive(Debug, PartialEq, Eq)]
struct Shown {
    /// The messages of the last completed prefix; all of them when the file has no fatal error.
    messages: String,
    /// Each admission with its declaration, verdicts and environment roots, or the error.
    result: Result<Vec<String>, String>,
}

impl Shown {
    /// An error in a theorem is a message; the rest of the file still runs.
    fn is_accepted(&self) -> bool {
        self.result.is_ok() && !self.messages.contains("CommandError")
    }
}

/// Engines are left out: they print their tables in no particular order, and the roots stand for
/// what is in them.
fn admissions(program: &SourceProgramExecution, options: &KVMap) -> Vec<String> {
    let mut shown = Vec::new();
    for module in &program.modules {
        let batch = &module.commands.batch;
        shown.push(format!(
            "{:?}: {:?} to {:?}, {:?}, {} executions at {:?}",
            module.module,
            batch.base_logical_root,
            batch.result_logical_root,
            batch.engine.logical_root(options),
            batch.executions.len(),
            batch.source_execution_command_indices,
        ));
        for command in &batch.source_admissions {
            for admission in &command.admission.admissions {
                shown.push(format!(
                    "{}: {:?} {:?} {:?} to {:?}",
                    command.command_index,
                    admission.declaration,
                    admission.checker,
                    admission.base_logical_root,
                    admission.result_logical_root,
                ));
            }
        }
    }
    shown
}

fn run(source: &str, workers: usize) -> Shown {
    let entry = Name::from_components(["Main"]);
    let options = KVMap::new();
    let mut limits = SourceProgramLimits::new(EngineExecutionLimits::new(Budget::for_stack_bytes(
        2 * 1024 * 1024,
    )));
    limits.execution.proof_workers = workers;
    let mut messages = String::new();
    let result = SourceOleanImport::empty(&options)
        .execute_lean_source_modules_with_observer_and_validation(
            &[SourceModuleInput {
                name: &entry,
                source: source.as_bytes(),
            }],
            None,
            &entry,
            &options,
            limits,
            None,
            EvaluationPresentation::Lean,
            &mut |_, seen| {
                messages = format!(
                    "{} commands\n{:?}\n{:?}\n{:?}\n{:?}\n{:?}",
                    seen.command_count,
                    seen.outputs,
                    seen.checks,
                    seen.guards,
                    seen.warnings,
                    seen.traces
                );
            },
            &mut |_, _| Ok::<(), std::convert::Infallible>(()),
        );
    Shown {
        messages,
        result: match &result {
            Ok(Outcome::Complete(program)) => Ok(admissions(program, &options)),
            stopped => Err(format!("{stopped:?}")),
        },
    }
}

/// Runs `source` without workers and at every count; the runs must agree. Returns the first.
fn agree(label: &str, source: &str) -> Shown {
    let serial = run(source, 0);
    // With no workers again: what is compared does not vary by itself.
    for workers in [0].into_iter().chain(WORKERS) {
        let ahead = run(source, workers);
        assert!(
            ahead == serial,
            "{label} with {workers} workers\n{source}\n--- serial\n{serial:#?}\n--- ahead\n{ahead:#?}"
        );
    }
    serial
}

/// A small deterministic generator (xorshift64*).
struct Random(u64);

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        let word = self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33;
        usize::try_from(word).unwrap() % bound
    }

    fn one_in(&mut self, bound: usize) -> bool {
        self.below(bound) == 0
    }

    fn pick<'a>(&mut self, values: &[&'a str]) -> &'a str {
        values[self.below(values.len())]
    }
}

/// Few names in few namespaces: a name often means another theorem than the one before, one that
/// comes later, or none.
const SHORT: [&str; 7] = ["a", "b", "c", "d", "e", "f", "g"];
const SPACES: [&str; 3] = ["N", "M", "N.M"];

fn reference(random: &mut Random) -> String {
    let short = random.pick(&SHORT);
    match random.below(4) {
        0 => format!("{}.{short}", random.pick(&SPACES)),
        1 => format!("_root_.{short}"),
        _ => short.to_owned(),
    }
}

/// A name for a declaration inside the `open` namespaces. One already taken there ends the file,
/// so it is given only now and then.
fn fresh(random: &mut Random, open: &[&str], taken: &mut BTreeSet<String>) -> String {
    loop {
        let name = if random.one_in(6) {
            format!("{}.{}", random.pick(&SPACES), random.pick(&SHORT))
        } else {
            random.pick(&SHORT).to_owned()
        };
        let full: String = open
            .iter()
            .filter(|space| !space.is_empty())
            .flat_map(|space| [*space, "."])
            .chain([name.as_str()])
            .collect();
        if taken.insert(full) || random.one_in(60) {
            return name;
        }
    }
}

fn theorem(random: &mut Random, name: &str, source: &mut String) {
    let modifier = match random.below(12) {
        0 => "private ",
        1 => "protected ",
        2 => "/-- A documented one. -/ ",
        _ => "",
    };
    let swap = "And.rec (motive := fun _ => And q p) (fun l r => And.intro r l) h";
    let (statement, proof) = match random.below(6) {
        0 => ("(p : Prop) (h : p) : p", "h".to_owned()),
        1 => (
            "(p : Prop) (h : p) : p",
            format!("{} p h", reference(random)),
        ),
        2 => ("(p q : Prop) (h : And p q) : And q p", swap.to_owned()),
        3 => (
            "(p q : Prop) (h : And p q) : And q p",
            format!("{} p q h", reference(random)),
        ),
        4 => (
            "(p q : Prop) (h : And p q) : And p q",
            format!("{} q p ({} p q h)", reference(random), reference(random)),
        ),
        // Wrong as written: `h` proves something else.
        _ => ("(p q : Prop) (h : And p q) : And q p", "h".to_owned()),
    };
    let proof = if random.one_in(3) {
        format!("by exact {proof}")
    } else {
        proof
    };
    writeln!(source, "{modifier}theorem {name} {statement} := {proof}").unwrap();
}

fn generated(seed: u64) -> String {
    let mut random = Random(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    // The first outputs for neighbouring seeds are alike; draw past them.
    for _ in 0..8 {
        random.below(2);
    }
    let mut source = WORLD.to_owned();
    if random.one_in(2) {
        source.push_str(RECOVERY);
    }
    let mut open = Vec::new();
    let mut taken = BTreeSet::new();
    for _ in 0..30 {
        match random.below(16) {
            0 => {
                let space = random.pick(&SPACES);
                writeln!(source, "namespace {space}").unwrap();
                open.push(space);
            }
            1 => {
                source.push_str("section\n");
                open.push("");
            }
            2 | 3 => {
                if let Some(space) = open.pop() {
                    writeln!(source, "end {space}").unwrap();
                }
            }
            4 => writeln!(source, "open {}", random.pick(&SPACES)).unwrap(),
            5 => {
                let name = fresh(&mut random, &open, &mut taken);
                writeln!(source, "def {name} (p : Prop) (h : p) : p := h").unwrap();
            }
            _ => {
                let name = fresh(&mut random, &open, &mut taken);
                theorem(&mut random, &name, &mut source);
            }
        }
    }
    while let Some(space) = open.pop() {
        writeln!(source, "end {space}").unwrap();
    }
    source
}

/// The same file with the module system. Either all of it is public or only what says so. A public
/// theorem is elaborated both for those who import it and for the file itself, and the two see
/// different constants.
fn as_module(source: &str, seed: u64) -> String {
    let mut random = Random(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    for _ in 0..8 {
        random.below(2);
    }
    let mut module = String::from("module\nprelude\n");
    let all = random.one_in(2);
    if all {
        module.push_str("public section\n");
    }
    for line in source.strip_prefix("prelude\n").unwrap().lines() {
        let is_public = match line.split(' ').next() {
            Some("inductive" | "axiom") => true,
            Some("theorem" | "protected" | "def") => random.one_in(2),
            _ => false,
        };
        if is_public && !all {
            module.push_str("public ");
        }
        writeln!(module, "{line}").unwrap();
    }
    module
}

#[test]
fn files_of_interdependent_theorems_show_the_same_at_every_thread_count() {
    let _alone = alone();
    let before = fln::look_ahead::used();
    compare_generated(generated);
    // Workers did prepare some.
    let used = fln::look_ahead::used() - before;
    assert!(used >= 200, "{used} theorems prepared");
}

#[test]
fn modules_of_interdependent_theorems_show_the_same_at_every_thread_count() {
    let _alone = alone();
    let before = fln::look_ahead::used();
    let file = |seed| as_module(&generated(seed), seed);
    compare_generated(file);
    // These theorems are so short that the loop is often as fast as the draft ahead of it.
    let used = (0..200).any(|seed| {
        run(&file(seed), 8);
        fln::look_ahead::used() > before
    });
    assert!(used, "no theorem of a module was prepared");
}

fn compare_generated(file: impl Fn(u64) -> String) {
    let (mut admitted, mut errors) = (0, 0);
    for seed in 0..60 {
        let shown = agree(&format!("seed {seed}"), &file(seed));
        admitted += shown.result.map_or(0, |admissions| admissions.len());
        errors += shown.messages.matches("CommandError").count();
    }
    // The files are worth comparing: theorems of both kinds occur.
    assert!(
        admitted >= 500 && errors >= 200,
        "{admitted} admissions, {errors} errors"
    );
}

/// Each of these is a theorem prepared in a world in which it means something else than where it
/// stands. The proof is right only in one of them.
#[test]
fn what_an_earlier_theorem_changes_is_seen() {
    let _alone = alone();
    let swap = "(p q : Prop) (h : And p q) : And q p := And.rec (motive := fun _ => And q p) (fun l r => And.intro r l) h";
    let id = "(p q : Prop) (h : And p q) : And p q := h";
    let filler: String = (0..12)
        .map(|index| format!("theorem filler{index} {id}\n"))
        .collect();
    for (label, file, accepted) in [
        (
            // `N.a` appears while `use` is being prepared, and shadows `a`.
            "a nearer name appears",
            format!(
                "theorem a {id}\nnamespace N\n{filler}theorem N.a {swap}\ntheorem a {swap}\ntheorem use (p q : Prop) (h : And p q) : And q p := a p q h\nend N\n"
            ),
            true,
        ),
        (
            "a nearer name appears and is wrong",
            format!(
                "theorem a {swap}\nnamespace N\n{filler}theorem a {id}\ntheorem use (p q : Prop) (h : And p q) : And q p := a p q h\nend N\n"
            ),
            false,
        ),
        (
            "the name appears in time",
            format!(
                "{filler}theorem late {swap}\ntheorem use (p q : Prop) (h : And p q) : And q p := late p q h\n"
            ),
            true,
        ),
        (
            "the name appears too late",
            format!(
                "{filler}theorem use (p q : Prop) (h : And p q) : And q p := late p q h\ntheorem late {swap}\n"
            ),
            false,
        ),
        (
            "a second theorem of the name",
            format!("{filler}theorem twice {id}\ntheorem twice {id}\n"),
            false,
        ),
        (
            "a chain of lemmas",
            (0..20).fold(format!("theorem l0 {id}\n"), |file, index| {
                format!(
                    "{file}theorem l{} (p q : Prop) (h : And p q) : And p q := l{index} p q h\n",
                    index + 1
                )
            }),
            true,
        ),
    ] {
        let file = format!("{WORLD}{file}");
        let shown = agree(label, &file);
        assert_eq!(shown.is_accepted(), accepted, "{label}: {shown:#?}");
        let module = file.replacen("prelude\n", "module\nprelude\npublic section\n", 1);
        let shown = agree(label, &module);
        assert_eq!(
            shown.is_accepted(),
            accepted,
            "{label}, a module: {shown:#?}"
        );
    }
}

/// The workers ahead of a draft take it that an attribute is of no concern to what comes after it.
/// Here it is: from there on another instance is the one that is found.
#[test]
fn an_attribute_that_changes_what_comes_after_it_is_seen() {
    let _alone = alone();
    let world = "inductive And (a b : Prop) : Prop where
  | intro (left : a) (right : b) : And a b
class Has (a : Prop) : Type where
  out : Prop
instance first (a : Prop) : Has a := Has.mk a
def second (a : Prop) : Has a := Has.mk (And a a)
def third (a : Prop) : Has a := Has.mk (And a (And a a))
";
    let filler = (0..3).map(|index| {
        format!("theorem filler{index} (p : Prop) (h : p) : Has.out p := (fun (x : p) => x) h\n")
    });
    let filler: String = filler.collect();
    // The workers begin when `first` is the only instance. The wrong uses are right there.
    for (label, uses, accepted) in [
        (
            "what they mean",
            [
                "And p p := stated p h",
                "defined p := And.intro h (And.intro h h)",
            ],
            true,
        ),
        (
            "what the draft guesses",
            ["p := stated p h", "defined p := h"],
            false,
        ),
    ] {
        let [of_statement, of_definition] = uses;
        let file = format!(
            "{MATCHERS}{world}{filler}attribute [instance] second
theorem stated (p : Prop) (h : p) : Has.out p := And.intro h h
theorem after_stated (p : Prop) (h : p) : {of_statement}
attribute [instance] third
def defined (p : Prop) : Prop := Has.out p
theorem after_defined (p : Prop) (h : p) : {of_definition}
"
        );
        let module = file.replacen("prelude\n", "module\nprelude\npublic section\n", 1);
        let exposed = module.replace("\ndef ", "\n@[expose] def ");
        for (form, source) in [
            ("alone", &file),
            ("a module", &module),
            ("exposed", &exposed),
        ] {
            // Now and then the draft is too slow to have a guess.
            for _ in 0..8 {
                let shown = agree(label, source);
                assert_eq!(shown.is_accepted(), accepted, "{label}, {form}: {shown:#?}");
            }
        }
    }
}

/// A theorem's statement declares a helper for its `match`, and every later statement with the same
/// `match` uses that one. Nothing in a statement names the helper, so all of these are prepared
/// before the first has declared it, and only what the elaborator looked up tells that they are out
/// of date.
#[test]
fn a_helper_no_theorem_names_is_still_shared() {
    let _alone = alone();
    let statement = "(p : Prop) (b : Bool) (k : p) (h : match b with | Bool.true => p | Bool.false => p) : p := k";
    let other = "(p : Prop) (b : Bool) (k : p) (h : match b with | Bool.false => p | Bool.true => p) : p := k";
    let file: String = (0..6)
        .map(|index| format!("theorem t{index} {statement}\ntheorem u{index} {other}\n"))
        .collect();
    let shown = agree("a shared helper", &format!("{MATCHERS}{file}"));
    assert!(shown.is_accepted(), "{shown:#?}");
    let helpers: BTreeSet<String> = shown
        .result
        .unwrap()
        .iter()
        .flat_map(|admission| admission.split('"'))
        .filter(|part| part.starts_with("match_"))
        .map(str::to_owned)
        .collect();
    assert_eq!(helpers, BTreeSet::from(["match_1".to_owned()]));
}

/// A definition uses the matcher of an earlier one again if both match alike, though its text does
/// not name it. A draft in which it got a matcher of its own would be of no use from there on.
#[test]
fn a_draft_goes_on_after_definitions_that_share_a_matcher() {
    let _alone = alone();
    let world = MATCHERS.strip_prefix("prelude\n").unwrap();
    let mut file = format!("module\nprelude\npublic section\n{world}end\n");
    let proof = (0..40).fold("h".to_owned(), |proof, _| {
        format!("(fun k : p => k) ({proof})")
    });
    for index in 0..8 {
        let (one, other) = [("true", "false"), ("false", "true")][index % 2];
        writeln!(
            file,
            "def f{index} (b : Bool) : Bool := match b with | Bool.{one} => b | Bool.{other} => Bool.true
theorem t{index} (p : Prop) (h : p) : p := {proof}"
        )
        .unwrap();
    }
    let shown = agree("matchers shared by definitions", &file);
    assert!(shown.is_accepted(), "{shown:#?}");
    // Both orders of the alternatives occur, so there are two matchers for eight definitions.
    let result = shown.result.unwrap();
    let is_matcher = |admission: &&String| {
        let name = admission.split("level_params").next();
        name.is_some_and(|name| name.contains("\"match_1\""))
    };
    assert_eq!(result.iter().filter(is_matcher).count(), 2, "{result:#?}");
    let goes_on = (0..200).any(|_| {
        let before = fln::look_ahead::used();
        run(&file, 8);
        fln::look_ahead::used() - before >= 12
    });
    assert!(goes_on, "every draft ended early");
}

/// The binders a notation writes are numbered through the file, and the numbers are part of what is
/// declared. A theorem that uses one is prepared with the numbers it will have, also when only some
/// of the theorems before it use one, or use several.
#[test]
fn a_theorem_whose_notation_numbers_its_binders_is_prepared_too() {
    let _alone = alone();
    let world =
        "prelude\nnotation \"both(\" p \", \" q \")\" => forall (r : Prop), (p -> q -> r) -> r\n";
    let numbered = [
        "(p q : Prop) (h : both(p, q)) : both(p, q) := h",
        "(p q s : Prop) (h : both(both(p, q), s)) : both(both(p, q), s) := h",
        "(p q : Prop) (a : p) (b : q) : both(p, q) := fun r k => k a b",
    ];
    let file = |lines: &[&str]| {
        let mut file = String::from(world);
        for (index, line) in lines.iter().cycle().take(40).enumerate() {
            writeln!(file, "theorem t{index} {line}").unwrap();
        }
        file
    };
    let [one, nested, proof] = numbered;
    let plain = "(p : Prop) (h : p) : p := h";
    let shown = agree(
        "numbered binders",
        &file(&[one, plain, nested, plain, proof]),
    );
    assert!(shown.is_accepted(), "{shown:#?}");
    // The loop does itself what no worker has begun, so a run may use nothing that was prepared.
    let (file, before) = (file(&numbered), fln::look_ahead::used());
    let used = (0..200).any(|_| {
        run(&file, 8);
        fln::look_ahead::used() > before
    });
    assert!(used, "no theorem with numbered binders was prepared");
}

/// A theorem that uses the one before it is prepared only once that is declared, but the numbers of
/// the theorems after it depend on how many it takes. One that fails has taken its numbers too, and
/// one proved by `rfl` is declared by another route.
#[test]
fn numbers_are_right_after_theorems_that_wait_fail_or_go_another_way() {
    let _alone = alone();
    let world = format!(
        "{WORLD}{RECOVERY}notation \"both(\" p \", \" q \")\" => forall (r : Prop), (p -> q -> r) -> r
inductive Eq {{α : Sort u}} : α → α → Prop where
  | refl (a : α) : Eq a a
def rfl {{α : Sort u}} {{a : α}} : Eq a a := Eq.refl a
"
    );
    let numbered = "(p q : Prop) (h : both(p, q)) : both(p, q)";
    let mut chain = String::new();
    let mut mixed = String::new();
    for index in 0..30 {
        let before = match index {
            0 => "h".to_owned(),
            _ => format!("t{} p q h", index - 1),
        };
        writeln!(chain, "theorem t{index} {numbered} := {before}").unwrap();
        match index % 5 {
            // Uses the last numbered one, some theorems back.
            0 => writeln!(mixed, "theorem t{index} {numbered} := {}", match index {
                0 => "h".to_owned(),
                _ => format!("t{} p q h", index - 5),
            }),
            1 => writeln!(mixed, "theorem t{index} (p : Prop) : Eq p p := rfl"),
            // The proof is of something else.
            2 => writeln!(mixed, "theorem t{index} {numbered} := Eq.refl p"),
            3 => writeln!(mixed, "theorem t{index} (p : Prop) (h : p) : p := h"),
            _ => writeln!(
                mixed,
                "theorem t{index} (p q s : Prop) (h : both(both(p, q), s)) : both(both(p, q), s) := h"
            ),
        }
        .unwrap();
    }
    let shown = agree("a chain of numbered binders", &format!("{world}{chain}"));
    assert!(shown.is_accepted(), "{shown:#?}");
    let mixed = format!("{world}{mixed}");
    let before = fln::look_ahead::used();
    let shown = agree("numbered binders among others", &mixed);
    assert_eq!(
        shown.messages.matches("CommandError").count(),
        6,
        "{shown:#?}"
    );
    let used = (0..200).any(|_| fln::look_ahead::used() > before || run(&mixed, 8).result.is_err());
    assert!(used, "no theorem was prepared");
}
