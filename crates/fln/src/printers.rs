//! The printer of a type, compiled once and kept for the values after it.
//!
//! `#eval v` runs `repr v`: a small expression of the user's and the library's printer for its
//! type. Compiled together they cost the printer again for every command. Here `v` is one program
//! and `fun x => repr x` another, which is run on the first one's result and kept.
//!
//! The whole declaration has passed both checkers before anything is split, and the split changes
//! no answer:
//!
//! * A printer is used only for a type that holds nothing but data, because a function value names
//!   code of the program that made it (`Preparation::holds_only_data`). Both programs lay the type
//!   out from the same declarations.
//! * The printer reads its argument. One that does not could be compiled without the value, and
//!   whether the value is then computed is the whole program's decision.
//! * A kept printer is used again only while everything its compilation learned of the environment
//!   is still so ([`fln_env::observation`]).
//!
//! Whatever does not fit is left to the whole program, which also reports every error.
use super::*;
use crate::runtime_imports::RuntimeEnvironment;
use fln_comp::flbc::{FunctionId, Instruction};
use fln_env::observation::Observations;
use fln_vm::interpreter::{CompletedExecution, ExecutionUsage, ReadyProgram};
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Arc;

/// How many printers a thread keeps. A file prints values of a few types.
const KEPT: usize = 16;

pub(crate) struct Printed {
    pub runtime_type: Expr,
    /// The value's program.
    pub flbc_artifact: Vec<u8>,
    pub exit: Outcome<VmExit>,
}

struct Printer {
    program: ReadyProgram,
    function: FunctionId,
    runtime_type: Expr,
}

struct Kept {
    printer: Expr,
    limits: EngineExecutionLimits,
    /// What the printer was compiled in, or a later environment that answers as that one did.
    runtime: RuntimeEnvironment,
    observations: Arc<Observations>,
    /// None if this printer has to be compiled with its value.
    compiled: Option<Rc<Printer>>,
}

thread_local! {
    static PRINTERS: RefCell<Vec<Kept>> = const { RefCell::new(Vec::new()) };
}

/// `printer value`, taken apart.
struct Split {
    value: Expr,
    type_: Expr,
    printer: Expr,
}

impl Split {
    /// Of the two forms an evaluation's printer has: `repr v`, or the text of `toString v`.
    fn of(expression: &Expr) -> Option<Self> {
        let applied = |expression: &Expr| match expression.node() {
            ExprNode::App { f, a } => Some((f.clone(), a.clone())),
            _ => None,
        };
        let is = |expression: &Expr, label: &str| {
            matches!(expression.node(), ExprNode::Const { name, .. }
                if *name == spelled::name(label))
        };
        let (outer, inner) = applied(expression)?;
        let (text, shown) = if is(&outer, "Std.Format.text") {
            (Some(outer), inner)
        } else {
            (None, expression.clone())
        };
        let (function, value) = applied(&shown)?;
        let (head, instance) = applied(&function)?;
        let (class, type_) = applied(&head)?;
        let expected = match text {
            Some(_) => "ToString.toString",
            None => "repr",
        };
        if !is(&class, expected) || instance.has_loose_bvars() || type_.has_loose_bvars() {
            return None;
        }
        let mut body = Expr::app(function, Expr::bvar(0).ok()?);
        if let Some(text) = text {
            body = Expr::app(text, body);
        }
        Some(Self {
            value,
            printer: Expr::lam(
                Name::from_components(["x"]),
                type_.clone(),
                body,
                BinderInfo::Default,
            ),
            type_,
        })
    }
}

/// Run an evaluation's value and then its printer. None leaves the evaluation to the caller.
pub(crate) fn execute(
    engine: &Engine,
    declaration: &Declaration,
    options: &KVMap,
    limits: EngineExecutionLimits,
) -> Option<Printed> {
    let Declaration::Defn(definition) = declaration else {
        return None;
    };
    if definition.safety == DefinitionSafety::Partial || !definition.base.level_params.is_empty() {
        return None;
    }
    let split = Split::of(&definition.value)?;
    // Neither part can name the evaluation itself, whose name is fresh, so both are compiled in
    // the environment it was elaborated in.
    let runtime = engine.runtime_environment(limits.ingress).ok()?;
    if runtime.environment.contains(&definition.base.name) {
        return None;
    }
    let printer = kept(&runtime, &split, definition, limits)?;
    let (_, flbc_artifact, executable) =
        compile(&runtime, definition, &split.value, &split.type_, limits).ok()?;
    let exit = match execute_golem_with_options(&executable, options, limits.vm) {
        Outcome::Complete(VmExit::Returned(CompletedExecution { value, usage })) => {
            let mut left = limits.vm;
            left.max_steps = left.max_steps.saturating_sub(usage.steps);
            let printed = printer.program.execute_function(
                printer.function,
                vec![value],
                left,
                CommandExecutionContext::from_options(options),
            );
            match printed {
                Outcome::Complete(exit) => Outcome::Complete(after(usage, exit)),
                stopped => stopped,
            }
        }
        other => other,
    };
    Some(Printed {
        runtime_type: printer.runtime_type.clone(),
        flbc_artifact,
        exit,
    })
}

/// `exit`, with what ran before it counted in.
fn after(before: ExecutionUsage, exit: VmExit) -> VmExit {
    let total = |usage: ExecutionUsage| ExecutionUsage {
        steps: before.steps.saturating_add(usage.steps),
        system_polls: before.system_polls.saturating_add(usage.system_polls),
        peak_stack_depth: before.peak_stack_depth.max(usage.peak_stack_depth),
    };
    match exit {
        VmExit::Returned(CompletedExecution { value, usage }) => {
            VmExit::Returned(CompletedExecution {
                value,
                usage: total(usage),
            })
        }
        VmExit::Panicked { message, usage } => VmExit::Panicked {
            message,
            usage: total(usage),
        },
        VmExit::Refused { refusal, usage } => VmExit::Refused {
            refusal,
            usage: total(usage),
        },
    }
}

/// Whether the compiler would read in `environment` what it read when it compiled `kept`. Every
/// `def` records its own reducibility; that says nothing about the constants a printer is made of.
fn still_stands(kept: &Kept, environment: &Environment) -> bool {
    let anchor = &kept.runtime.environment;
    environment.answers_as_vouched(anchor, &kept.observations, |journal| {
        fln_elab::reducibility::only_new_declarations_since(environment, anchor, journal)
    })
}

/// The printer kept for this one, or this one, now kept.
fn kept(
    runtime: &RuntimeEnvironment,
    split: &Split,
    definition: &DefinitionVal,
    limits: EngineExecutionLimits,
) -> Option<Rc<Printer>> {
    let same = |left: &Arc<BTreeSet<Name>>, right: &Arc<BTreeSet<Name>>| {
        Arc::ptr_eq(left, right) || left == right
    };
    let found = PRINTERS.with_borrow_mut(|printers| {
        let index = printers.iter().position(|kept| {
            kept.limits == limits
                && kept.printer == split.printer
                && same(
                    &kept.runtime.executable_opaques,
                    &runtime.executable_opaques,
                )
                && same(
                    &kept.runtime.runtime_initializers,
                    &runtime.runtime_initializers,
                )
                && still_stands(kept, &runtime.environment)
        })?;
        let mut kept = printers.remove(index);
        kept.runtime.environment = runtime.environment.observed().0;
        let compiled = kept.compiled.clone();
        printers.insert(0, kept);
        Some(compiled)
    });
    if let Some(compiled) = found {
        return compiled;
    }
    let (environment, observations) = runtime.environment.observed();
    let observed = RuntimeEnvironment {
        environment,
        ..runtime.clone()
    };
    let compiled = compile_printer(&observed, split, definition, limits).map(Rc::new);
    PRINTERS.with_borrow_mut(|printers| {
        printers.truncate(KEPT - 1);
        printers.insert(
            0,
            Kept {
                printer: split.printer.clone(),
                limits,
                // Not `observed`: comparing with the anchor must not add to the printer's record.
                runtime: RuntimeEnvironment {
                    environment: runtime.environment.observed().0,
                    ..runtime.clone()
                },
                observations,
                compiled: compiled.clone(),
            },
        );
    });
    compiled
}

fn compile_printer(
    runtime: &RuntimeEnvironment,
    split: &Split,
    definition: &DefinitionVal,
    limits: EngineExecutionLimits,
) -> Option<Printer> {
    if !runtime
        .preparation(limits)
        .holds_only_data(&split.type_)
        .ok()?
    {
        return None;
    }
    let format = definition.base.type_.clone();
    let runtime_type = runtime.preparation(limits).normalize_type(&format).ok()?;
    let type_ = Expr::forall_e(
        Name::from_components(["x"]),
        split.type_.clone(),
        format,
        BinderInfo::Default,
    );
    let (_, _, program) = compile(runtime, definition, &split.printer, &type_, limits).ok()?;
    let entry = program.function(program.entry())?;
    let [
        Instruction::Closure {
            dst,
            function,
            captures,
            ..
        },
        Instruction::Return { src },
    ] = &entry.code[..]
    else {
        return None;
    };
    if dst != src || !captures.is_empty() {
        return None;
    }
    let function = *function;
    let code = program.function(function)?;
    if code.arity != 1 || !code.reads_parameter(0) {
        return None;
    }
    Some(Printer {
        function,
        program: ReadyProgram::new(program, limits.vm),
        runtime_type,
    })
}

/// Compile `value` at `type_` as `definition` would be if it were declared so. Both come from the
/// checked declaration: its own argument, or its printer with the argument left open.
fn compile(
    runtime: &RuntimeEnvironment,
    definition: &DefinitionVal,
    value: &Expr,
    type_: &Expr,
    limits: EngineExecutionLimits,
) -> Result<(Expr, Vec<u8>, ValidatedProgram), EngineExecutionError> {
    let mut view = definition.clone();
    view.base.type_ = type_.clone();
    view.value = value.clone();
    let mut preparation = runtime.preparation(limits);
    let runtime_type = preparation
        .normalize_type(type_)
        .map_err(EngineExecutionError::Ingress)?;
    let fir = lower_checked_value(
        &runtime.environment,
        &mut preparation,
        &view,
        value,
        (type_, &runtime_type),
        limits,
    )?;
    let (artifact, executable) = executable_program(&fir, limits)?;
    Ok((runtime_type, artifact, executable))
}

#[cfg(test)]
mod tests {
    use super::*;

    const SURFACE: &str = r#"
inductive Std.Format.FlattenBehavior where
  | allOrNone
  | fill

inductive Std.Format where
  | nil
  | line
  | align (force : Bool)
  | text (value : String)
  | nest (indent : Nat) (doc : Std.Format)
  | append (left right : Std.Format)
  | group (doc : Std.Format) (behavior : Std.Format.FlattenBehavior)
  | tag (id : Nat) (doc : Std.Format)

class Repr (α : Type) where
  reprPrec : α → Nat → Std.Format

def repr {α : Type} [Repr α] (a : α) : Std.Format :=
  Repr.reprPrec a 0

class ToString (α : Type) where
  toString : α → String

def digit (n : Nat) : Std.Format :=
  Std.Format.text (match n with | 0 => "0" | 1 => "1" | 2 => "2" | _ => "many")

instance : Repr Nat where
  reprPrec n _ := digit n

inductive Colour where
  | red
  | green

instance : Repr Colour where
  reprPrec c _ := Std.Format.text (match c with | Colour.red => "red" | Colour.green => "green")

structure Box where
  count : Nat
  colour : Colour
  more : List Nat

instance : Repr Box where
  reprPrec b _ := Std.Format.append (repr b.colour) (digit (match b.more with | [] => b.count | x :: _ => x))

inductive Tree where
  | leaf (count : Nat)
  | node (left right : Tree)

def Tree.leftmost : Tree → Nat
  | Tree.leaf n => n
  | Tree.node l _ => l.leftmost

instance : ToString Tree where
  toString t := match t.leftmost with | 0 => "zero" | _ => "more"

structure Step where
  apply : Nat → Nat

instance : Repr Step where
  reprPrec s _ := digit (s.apply 1)

structure Hidden where
  count : Nat

instance : Repr Hidden where
  reprPrec _ _ := Std.Format.text "hidden"
"#;

    fn admission() -> EngineAdmissionLimits {
        EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
    }

    fn engine() -> Engine {
        Engine::with_source_seed(admission())
            .unwrap()
            .into_complete()
            .unwrap()
            .execute_source_commands_with_checks(
                SURFACE.as_bytes(),
                &KVMap::new(),
                EngineExecutionLimits::for_user_program(admission().kernel),
            )
            .unwrap()
            .into_complete()
            .unwrap()
            .batch
            .engine
    }

    /// The text in a `Std.Format` made of `text` and `append`.
    fn text(format: &fln_rt::obj::Obj) -> String {
        if let Ok(Some(ClosedVmValue::String(text))) = closed_obj_value(format) {
            return text;
        }
        (0..2)
            .filter_map(|child| format.try_ctor_child(child))
            .map(|child| text(&child))
            .collect()
    }

    /// The text of every evaluation in `source`, and the engine after it.
    fn shown(engine: &Engine, source: &str, kept_printers: bool) -> (Vec<String>, Engine) {
        let mut limits = EngineExecutionLimits::for_user_program(admission().kernel);
        limits.kept_printers = kept_printers;
        let completed = engine
            .execute_source_commands_with_presentation(
                source.as_bytes(),
                &KVMap::new(),
                limits,
                EvaluationPresentation::Lean,
            )
            .unwrap()
            .into_complete()
            .unwrap();
        let texts = completed
            .batch
            .executions
            .iter()
            .filter(|execution| execution.evaluation_presentation().is_some())
            .map(|execution| match &execution.exit {
                VmExit::Returned(done) => text(&done.value),
                other => panic!("{other:?}"),
            })
            .collect();
        (texts, completed.batch.engine)
    }

    /// The printers this thread keeps, the last one used first: whether each could be split off,
    /// and which compilation it is.
    fn kept_now() -> Vec<Option<*const Printer>> {
        PRINTERS.with_borrow(|printers| {
            printers
                .iter()
                .map(|kept| kept.compiled.as_ref().map(Rc::as_ptr))
                .collect()
        })
    }

    #[test]
    fn a_kept_printer_prints_what_the_whole_program_prints() {
        let engine = engine();
        let source = "\
#eval 1
#eval 2
#eval Colour.green
#eval ({ count := 1, colour := Colour.red, more := [] } : Box)
#eval ({ count := 1, colour := Colour.green, more := [2, 1] } : Box)
#eval Tree.node (Tree.leaf 0) (Tree.leaf 1)
#eval Tree.leaf 2
#eval 0
";
        let (whole, _) = shown(&engine, source, false);
        assert!(kept_now().is_empty());
        let (split, _) = shown(&engine, source, true);
        assert_eq!(split, whole);
        assert_eq!(
            whole,
            ["1", "2", "green", "red1", "green2", "zero", "more", "0"]
        );
        let kept = kept_now();
        assert_eq!(kept.len(), 4);
        assert!(kept.iter().all(Option::is_some));
    }

    #[test]
    fn a_function_inside_or_a_value_unread_is_left_to_the_whole_program() {
        let engine = engine();
        let source = "\
#eval ({ apply := fun n => n } : Step)
#eval ({ apply := fun _ => 2 } : Step)
#eval ({ count := 1 } : Hidden)
";
        let (whole, _) = shown(&engine, source, false);
        let (split, _) = shown(&engine, source, true);
        assert_eq!(split, whole);
        assert_eq!(whole, ["1", "2", "hidden"]);
        assert_eq!(kept_now(), [None, None]);
    }

    #[test]
    fn a_printer_is_kept_until_something_it_was_compiled_from_changes() {
        let engine = engine();
        let (_, engine) = shown(&engine, "#eval 1", true);
        let first = kept_now();
        // Unrelated declarations leave it alone.
        let (_, engine) = shown(
            &engine,
            "def other (n : Nat) : Nat := n\n@[simp] theorem same (n : Nat) : other n = n := rfl\n#eval other 2",
            true,
        );
        assert_eq!(kept_now(), first);
        // So does a declaration that records a status of its own.
        let (texts, engine) = shown(
            &engine,
            "@[reducible] def another (n : Nat) : Nat := n\n#eval another 1",
            true,
        );
        assert_eq!(texts, ["1"]);
        assert_eq!(kept_now(), first);
        // A replacement rule could apply inside any printer, so it is compiled again.
        let (texts, engine) = shown(
            &engine,
            "def digitFast (n : Nat) : Std.Format := digit n\n@[csimp] theorem fast : digit = digitFast := rfl\n#eval 2",
            true,
        );
        assert_eq!(texts, ["2"]);
        let second = kept_now();
        assert_eq!(second.len(), 2);
        assert_ne!(second[0], first[0]);
        // Another instance is another printer.
        let source =
            "instance : Repr Nat where\n  reprPrec _ _ := Std.Format.text \"new\"\n#eval 2";
        assert_eq!(shown(&engine, source, true).0, ["new"]);
        assert_eq!(shown(&engine, source, false).0, ["new"]);
    }
}
