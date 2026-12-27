//! A file that is run again after each change of its text shows what a new run would show.
//!
//! [`Document`] keeps what the commands of a file found and begins the next run with the first one
//! that changed. Here files are changed at random, one command or a few characters at a time, and
//! after each change all of these must agree: the messages that were kept together with the new
//! ones, those of a document that has never seen the file, those of the ordinary run of `lean`,
//! and at every `#check` the root of the environment. The files are complete `prelude` worlds, so
//! each run takes milliseconds.
#![forbid(unsafe_code)]

use fln::source_check::modules::document::{Document, DocumentRun};
use fln::source_check::modules::execution::SourceProgramLimits;
use fln::source_check::modules::imported::SourceOleanImport;
use fln::source_check::modules::{SourceModuleCacheLimits, SourceModuleSession};
use fln::{
    Budget, CancellationProbe, EngineExecutionLimits, EvaluationPresentation, KVMap, Name, Outcome,
    SourceCheck, SourceCommandObservation, SourceModuleInput,
};
use fln_core::outcome::InconclusiveCause;
use std::sync::atomic::{AtomicUsize, Ordering};

fn limits(workers: usize) -> SourceProgramLimits {
    let mut limits = SourceProgramLimits::new(EngineExecutionLimits::new(Budget::for_stack_bytes(
        2 * 1024 * 1024,
    )));
    limits.execution.proof_workers = workers;
    limits
}

fn session() -> SourceModuleSession {
    let options = KVMap::new();
    SourceModuleSession::from_lean_imports(
        SourceOleanImport::empty(&options),
        options,
        limits(0).modules,
        SourceModuleCacheLimits::default(),
    )
}

/// What each command shows that shows anything, with its number. An output's place in the tables of
/// its run is left out, and so is the text of the whole file, which is that of the version in which
/// the command was run.
fn shown(seen: SourceCommandObservation<'_>) -> Vec<(usize, String)> {
    (0..seen.command_count)
        .map(|index| (index, seen.of_commands(index..index + 1)))
        .filter(|(_, command)| !command.is_silent())
        .map(|(index, command)| {
            let outputs: Vec<_> = command.outputs.iter().map(|output| output.at()).collect();
            let check = |check: &SourceCheck| {
                let mut scope = check.scope.clone();
                scope.source_site = None;
                format!(
                    "{:?}\n{:?}\n{:?}\n{:?}\n{scope:?}",
                    check.parsed, check.declaration, check.checked_type, check.environment_root
                )
            };
            let checks: Vec<_> = command.checks.iter().map(check).collect();
            let text = format!(
                "{outputs:?}\n{checks:?}\n{:?}\n{:?}\n{:?}",
                command.guards, command.warnings, command.traces
            );
            (index, text)
        })
        .collect()
}

/// A text as an editor has it: what was observed of its commands, whenever that was.
#[derive(Default)]
struct Open {
    document: Document,
    shown: Vec<(usize, String)>,
}

#[derive(Debug, PartialEq, Eq)]
struct State {
    shown: Vec<(usize, String)>,
    result: String,
    commands: usize,
    theorems: usize,
}

impl Open {
    fn run(
        &mut self,
        session: &SourceModuleSession,
        modules: &[SourceModuleInput<'_>],
        workers: usize,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> (State, DocumentRun) {
        let mut new = Vec::new();
        let run = session.execute_document(
            &mut self.document,
            modules,
            modules[0].name,
            limits(workers),
            cancellation,
            &mut |seen| new = shown(seen),
        );
        self.shown.retain(|(index, _)| *index < run.first_command);
        self.shown.append(&mut new);
        let state = State {
            shown: self.shown.clone(),
            result: format!("{:?}", run.result),
            commands: run.commands,
            theorems: run.theorems,
        };
        (state, run)
    }

    fn check(&mut self, session: &SourceModuleSession, source: &str) -> (State, DocumentRun) {
        let name = Name::from_components(["Main"]);
        let main = SourceModuleInput {
            name: &name,
            source: source.as_bytes(),
        };
        self.run(session, &[main], 0, None)
    }
}

/// The messages of the run that `lean` makes, or its error.
fn ordinary(source: &str) -> (Vec<(usize, String)>, Option<String>) {
    let (name, options) = (Name::from_components(["Main"]), KVMap::new());
    let mut seen = Vec::new();
    let result = SourceOleanImport::empty(&options)
        .execute_lean_source_modules_with_observer_and_validation(
            &[SourceModuleInput {
                name: &name,
                source: source.as_bytes(),
            }],
            None,
            &name,
            &options,
            limits(0),
            None,
            EvaluationPresentation::Lean,
            &mut |_, commands| seen = shown(commands),
            &mut |_, _| Ok::<(), std::convert::Infallible>(()),
        );
    let stopped = match &result {
        Ok(Outcome::Complete(_)) => None,
        stopped => Some(format!("{stopped:?}")),
    };
    (seen, stopped)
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
}

const WORLD: &str = "inductive And (a b : Prop) : Prop where
  | intro (left : a) (right : b) : And a b
inductive Bool : Type where
  | false : Bool
  | true : Bool
inductive Lean.Name : Type where
  | anonymous : Lean.Name
axiom sorryAx (α : Sort u) (synthetic : Bool) : α
";

/// Commands that use each other's names, change what a name or a piece of syntax means, show
/// something, are wrong, or are wrong because of the first token of the one that follows.
const COMMANDS: [&str; 44] = [
    "theorem a (p : Prop) (h : p) : p := h",
    "theorem a (p q : Prop) (h : p) (_ : q) : p := h",
    "theorem b (p q : Prop) (h : And p q) : p := And.rec (motive := fun _ => p) (fun l _ => l) h",
    "theorem c (p : Prop) (h : p) : p := by trace_state; exact h",
    "theorem d (p : Prop) (h : p) : p := a p h",
    "theorem bad (p q : Prop) (h : p) : q := h",
    "theorem unknown (p : Prop) : p := nothing",
    "theorem incomplete (p : Prop) (h : p) : p := by",
    "theorem unused (p q : Prop) (h : p) (k : q) : p := h",
    "private theorem g (p : Prop) (h : p) : p := h",
    "theorem uses_g (p : Prop) (h : p) : p := g p h",
    "theorem uses_e (p : Prop) (h : p) : p := e p h",
    "def same {A : Sort u} (x : A) : A := x",
    "def same2 {A : Sort v} (x : A) : A := same x",
    "namespace N",
    "end N",
    "namespace N.M",
    "end N.M",
    "section",
    "end",
    "open N",
    "variable (r : Prop)",
    "variable {s : Prop} (k : s)",
    "universe v",
    "theorem e : r → r := fun h => h",
    "theorem e (p : Prop) (h : p) : p := h",
    "notation \"⟪\" x \"⟫\" => And x x",
    "notation:max \"⟪\" x \" ; \" y \"⟫\" => And x y",
    "theorem f (p : Prop) (h : ⟪p⟫) : p := b p p h",
    "local notation \"⟪\" x \"⟫\" => x",
    "set_option autoImplicit true",
    "set_option pp.all true",
    "#check a",
    "#check N.a",
    "#check @same",
    "#check (a",
    "#print And",
    "#print axioms bad",
    "example (p : Prop) (h : p) : p := by trace_state; exact h",
    "/-- info: a (p : Prop) (h : p) : p -/\n#guard_msgs in\n#check a",
    "/-- A documented theorem. -/\ntheorem documented (p : Prop) (h : p) : p := h",
    "structure S where\n  field : Prop",
    "inductive T : Type where\n  | one | two (t : T)",
    "-- a comment\n/- and\n  another -/",
];

/// One change that an editor could make.
fn change(random: &mut Random, commands: &mut Vec<String>) {
    let any = |random: &mut Random| COMMANDS[random.below(COMMANDS.len())].to_owned();
    let at = random.below(commands.len() + 1);
    let of = |random: &mut Random, commands: &[String]| random.below(commands.len());
    match random.below(10) {
        0..=2 => commands.insert(at, any(random)),
        3 | 4 if !commands.is_empty() => {
            commands.remove(of(random, commands));
        }
        5 if !commands.is_empty() => {
            let (a, b) = (of(random, commands), of(random, commands));
            commands.swap(a, b);
        }
        6 if !commands.is_empty() => {
            // Only the place of what follows changes.
            let index = of(random, commands);
            commands[index].insert_str(0, "\n -- c\n");
        }
        7 if !commands.is_empty() => {
            // As far as it has been typed.
            let index = of(random, commands);
            let kept = commands[index]
                .chars()
                .count()
                .saturating_sub(1 + random.below(4));
            commands[index] = commands[index].chars().take(kept).collect();
        }
        _ => {
            let new = any(random);
            match commands.get_mut(at) {
                Some(command) => *command = new,
                None => commands.push(new),
            }
        }
    }
}

fn text(header: &str, commands: &[String]) -> String {
    format!("{header}\n{WORLD}{}\n#check And\n", commands.join("\n"))
}

#[test]
fn a_changed_file_shows_what_a_new_one_does() {
    let session = session();
    let (mut runs, mut resumed, mut skipped, mut stopped, mut erred) = (0, 0, 0, 0, 0);
    for seed in 1..=24_u64 {
        let mut random = Random(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let header = ["prelude", "module\nprelude"][usize::from(seed % 4 == 0)];
        let mut commands: Vec<String> = (0..12)
            .map(|_| COMMANDS[random.below(COMMANDS.len())].to_owned())
            .collect();
        let mut open = Open::default();
        let mut earlier = Vec::new();
        for step in 0..24 {
            let source = text(header, &commands);
            let (state, run) = open.check(&session, &source);
            let (fresh, new_run) = Open::default().check(&session, &source);
            assert_eq!(state, fresh, "seed {seed}, step {step}\n{source}");
            assert_eq!(
                run.result.is_err(),
                new_run.result.is_err(),
                "seed {seed}, step {step}\n{source}"
            );
            let (messages, error) = ordinary(&source);
            // One that stops hands out nothing.
            if error.is_none() {
                assert_eq!(state.shown, messages, "seed {seed}, step {step}\n{source}");
            }
            assert_eq!(
                run.result.is_err(),
                error.is_some(),
                "seed {seed}, step {step}\n{source}\n{error:?}\n{:?}",
                run.result
            );
            runs += 1;
            // Four commands are the world, which no change is in.
            resumed += usize::from(run.first_command > 4);
            skipped += run.first_command;
            stopped += usize::from(run.result.is_err());
            erred += usize::from(state.shown.iter().any(|(_, text)| text.contains("Error")));
            earlier.push(commands.clone());
            if random.below(8) == 0 {
                // Back to an earlier text, as an undo does.
                commands = earlier[random.below(earlier.len())].clone();
            } else {
                change(&mut random, &mut commands);
            }
        }
    }
    // Otherwise what is compared above is one new run with another.
    assert!(resumed * 2 > runs, "{resumed} of {runs} runs began later");
    assert!(skipped > runs * 4, "{skipped} commands were not run again");
    assert!(stopped > 0 && stopped < runs / 2, "{stopped} of {runs}");
    assert!(erred * 2 > runs, "{erred} of {runs} runs had an error");
}

/// The number of workers changes nothing either, wherever the run begins.
#[test]
fn a_changed_file_shows_the_same_with_workers() {
    let session = session();
    let mut commands: Vec<String> = (0..24)
        .map(|n| match n % 4 {
            0 => format!("theorem t{n} (p : Prop) (h : p) : p := h"),
            1 => format!("theorem t{n} (p : Prop) (h : p) : p := t{} p h", n - 1),
            2 => format!("theorem t{n} (p q : Prop) (h : p) : q := t{} p h", n - 1),
            _ => format!("theorem t{n} (p : Prop) (h : p) : p := by trace_state; exact t1 p h"),
        })
        .collect();
    let mut open = [Open::default(), Open::default(), Open::default()];
    let name = Name::from_components(["Main"]);
    for changed in [0, 9, 17, 22, 1, 23] {
        commands[changed].push_str("\n-- changed");
        let source = text("prelude", &commands);
        let main = SourceModuleInput {
            name: &name,
            source: source.as_bytes(),
        };
        let states: Vec<_> = std::iter::zip(&mut open, [0, 2, 8])
            .map(|(open, workers)| open.run(&session, &[main], workers, None).0)
            .collect();
        assert_eq!(states[0], states[1]);
        assert_eq!(states[0], states[2]);
    }
}

/// A run that stops at a command says so again each time, and shows the messages of all commands
/// before it, also of those that were not run again.
#[test]
fn a_run_that_stopped_begins_there_again() {
    let session = session();
    let mut open = Open::default();
    let commands = |last: &str| {
        text(
            "module\nprelude",
            &[
                "theorem unknown (p : Prop) : p := nothing".to_owned(),
                "section".to_owned(),
                "#check And".to_owned(),
                last.to_owned(),
                "#check Bool".to_owned(),
            ],
        )
    };
    // Such a file has no notations here.
    let stop = "notation \"both\" => And";
    let (first, run) = open.check(&session, &commands(stop));
    assert!(run.result.is_err(), "{run:?}");
    assert_eq!(first.shown.len(), 2, "{first:#?}");
    let at = commands(stop).find(stop).unwrap();
    assert_eq!(run.stopped_at, Some(at));
    let (again, run) = open.check(&session, &commands(stop));
    assert_eq!(first, again);
    assert_eq!(run.stopped_at, Some(at));
    assert!(run.first_command >= 5, "{run:?}");
    let (repaired, run) = open.check(&session, &commands("end"));
    assert!(run.result.is_ok(), "{run:?}");
    assert_eq!(repaired.shown.len(), 4, "{repaired:#?}");
    assert_eq!(run.stopped_at, None);
}

/// Says that it is cancelled when it has been asked a number of times.
struct After(AtomicUsize);

impl CancellationProbe for After {
    fn is_cancelled(&self) -> bool {
        self.0
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |left| {
                Some(left.saturating_sub(1))
            })
            .unwrap()
            == 0
    }
}

/// The next key is often pressed before the check has ended. What a cancelled run has done is kept
/// if it was seen.
#[test]
fn a_cancelled_run_leaves_nothing_wrong_behind() {
    let session = session();
    let source = text(
        "prelude",
        &COMMANDS
            .into_iter()
            // Without `Init`, `#guard_msgs` is no token.
            .filter(|command| {
                !(command.starts_with("end")
                    || *command == "#check (a"
                    || command.contains("#guard_msgs"))
            })
            .map(str::to_owned)
            .collect::<Vec<_>>(),
    );
    let name = Name::from_components(["Main"]);
    let main = SourceModuleInput {
        name: &name,
        source: source.as_bytes(),
    };
    let (whole, run) = Open::default().check(&session, &source);
    assert!(run.result.is_ok(), "{run:?}");
    let (mut cancelled, mut kept) = (0, 0);
    for asked in 0..200 {
        let mut open = Open::default();
        let probe = After(AtomicUsize::new(asked));
        let (_, run) = open.run(&session, &[main], 0, Some(&probe));
        if let Ok(Outcome::Inconclusive(reason)) = &run.result {
            assert!(matches!(reason.cause, InconclusiveCause::Cancelled { .. }));
            cancelled += 1;
        }
        let (state, run) = open.check(&session, &source);
        assert_eq!(state, whole, "cancelled after {asked}");
        kept += run.first_command;
    }
    assert!(cancelled > 20, "{cancelled}");
    assert!(kept > cancelled, "{kept} commands were kept in {cancelled}");
}

/// A module that the file imports as source is run again only if it changed, and then so is the
/// file.
#[test]
fn a_file_is_run_again_when_an_import_changes() {
    let session = session();
    let names = ["Main", "Middle", "First"].map(|name| Name::from_components([name]));
    let main =
        "prelude\nimport Middle\ntheorem last (p : Prop) (h : p) : p := middle p h\n#check middle";
    let middle = "prelude\nimport First\ntheorem middle (p : Prop) (h : p) : p := first p h";
    let first = "prelude\ntheorem first (p : Prop) (h : p) : p := h";
    let mut open = Open::default();
    let mut check = |sources: [&str; 3]| {
        let modules: Vec<_> = std::iter::zip(&names, sources)
            .map(|(name, source)| SourceModuleInput {
                name,
                source: source.as_bytes(),
            })
            .collect();
        let (state, run) = open.run(&session, &modules, 0, None);
        let (fresh, _) = Open::default().run(&session, &modules, 0, None);
        assert_eq!(state, fresh);
        assert_eq!(run.files, 3);
        (
            state.theorems,
            run.elaborated_modules,
            run.reused_modules,
            run.replayed_declarations > 0,
        )
    };
    assert_eq!(check([main, middle, first]), (3, 3, 0, true));
    assert_eq!(check([main, middle, first]), (3, 0, 3, false));
    let more = format!("{main}\ntheorem more (p : Prop) (h : p) : p := last p h");
    assert_eq!(check([&more, middle, first]), (4, 1, 2, false));
    let other = format!("{first}\ntheorem second (p : Prop) (h : p) : p := h");
    assert_eq!(check([&more, middle, &other]), (5, 3, 0, true));
    let changed = middle.replace("first p h", "second p h");
    assert_eq!(check([&more, &changed, &other]), (5, 2, 1, true));
    // Its error is not in the file.
    let wrong = middle.replace("first p h", "third p h");
    let result = check([&more, &wrong, &other]);
    assert_eq!((result.1, result.2), (0, 1), "{result:?}");
    assert_eq!(check([&more, middle, &other]).0, 5);
}

/// What is kept belongs to the imports it was run with.
#[test]
fn a_document_begins_anew_in_another_session() {
    let source = text("prelude", &[COMMANDS[3].to_owned()]);
    let mut open = Open::default();
    let (first, _) = open.check(&session(), &source);
    let (second, run) = open.check(&session(), &source);
    assert_eq!(first, second);
    assert_eq!((run.first_command, run.elaborated_modules), (0, 1));
}
