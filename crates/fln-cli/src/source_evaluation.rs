//! Present checked evaluation payloads without executing deferred values.
use super::*;

#[derive(Debug)]
pub(super) enum Error {
    Value(SourceValueProjectionError),
    Format(fln::source_format::Error),
    Io(fln::IoEvaluationProjectionError),
    OutputLimit {
        limit: usize,
        observed: usize,
    },
    OutputAllocation,
    InvalidIoPresentation,
    /// `#guard e` evaluated to `false` (the pin: "Expression … did not evaluate to `true`").
    GuardFalse,
    /// `#guard e`'s checked `Bool` did not come back as the scalar 0 or 1.
    InvalidGuardResult,
    InvalidUnit,
    InvalidException,
    Raised {
        message: String,
        steps: u64,
        system_polls: u64,
        peak_stack_depth: u64,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Value(error) => error.fmt(f),
            Self::Format(error) => error.fmt(f),
            Self::Io(error) => error.fmt(f),
            Self::OutputLimit { limit, observed } => write!(
                f,
                "formatted source output limit {limit} exceeded by {observed} bytes"
            ),
            Self::OutputAllocation => f.write_str("could not allocate formatted source output"),
            Self::InvalidIoPresentation => {
                f.write_str("selected IO presentation did not retain a checked IO result")
            }
            Self::GuardFalse => f.write_str("#guard: the expression did not evaluate to `true`"),
            Self::InvalidGuardResult => f.write_str("#guard result is not the Bool scalar 0 or 1"),
            Self::InvalidUnit => f.write_str("IO unit result has an invalid representation"),
            Self::InvalidException => {
                f.write_str("IO exception disagrees with its admitted constructor layout")
            }
            Self::Raised {
                message,
                steps,
                system_polls,
                peak_stack_depth,
            } => write!(
                f,
                "IO exception: {message}; execution used {steps} steps, {system_polls} system polls, peak stack {peak_stack_depth}"
            ),
        }
    }
}

impl Error {
    pub(super) fn disposition(&self) -> (&'static str, bool, u8) {
        match self {
            Self::Format(error) => error.disposition(),
            Self::OutputLimit { .. } | Self::OutputAllocation => ("resource", false, 3),
            Self::Raised { .. } => ("io-exception", true, 1),
            Self::GuardFalse => ("execution", true, 1),
            Self::Value(SourceValueProjectionError::Shaped(
                fln::ClosedShapedValueError::TooLarge { .. },
            )) => ("resource", false, 3),
            _ => ("internal-fault", false, 4),
        }
    }

    pub(super) fn failure(
        &self,
        command: usize,
        presentation: SourcePresentation,
    ) -> MultiplexerOutput {
        let (class, authority, exit) = self.disposition();
        source_failure(
            class,
            &format!("evaluation command {command}: {self}"),
            authority,
            presentation,
            exit,
        )
    }
}

fn constant(type_: &fln::Expr, components: &[&str]) -> bool {
    matches!(type_.node(), fln::ExprNode::Const { name, levels }
        if name == &fln::Name::from_components(components.iter().copied()) && levels.is_empty())
}

fn unit_type(type_: &fln::Expr) -> bool {
    constant(type_, &["Unit"])
        || matches!(type_.node(), fln::ExprNode::Const { name, levels }
            if name == &fln::Name::from_components(["PUnit"])
                && levels.as_slice() == [fln::Level::one()])
}

trait EvaluationConstants {
    fn constant(&self, name: &fln::Name) -> Option<&fln::ConstantInfo>;
}

impl EvaluationConstants for fln::SourceEvaluationObservation<'_> {
    fn constant(&self, name: &fln::Name) -> Option<&fln::ConstantInfo> {
        self.constant(name)
    }
}

#[cfg(test)]
impl EvaluationConstants for &fln::Environment {
    fn constant(&self, name: &fln::Name) -> Option<&fln::ConstantInfo> {
        self.find(name)
    }
}

/// Imported Unit retains the admitted PUnit constructor's logical layout.
/// The native ABI's scalar Unit is not that boxed, zero-field constructor.
fn unit_payload(
    execution: impl EvaluationConstants,
    runtime_type: &fln::Expr,
    exit: &fln::VmExit,
) -> Result<(), Error> {
    if !unit_type(runtime_type) {
        return Err(Error::InvalidUnit);
    }
    let family_name = fln::Name::from_components(["PUnit"]);
    let ctor_name = fln::Name::from_components(["PUnit", "unit"]);
    if constant(runtime_type, &["Unit"]) {
        let Some(fln::ConstantInfo::Defn(alias)) =
            execution.constant(&fln::Name::from_components(["Unit"]))
        else {
            return Err(Error::InvalidUnit);
        };
        if alias.safety != fln::DefinitionSafety::Safe
            || !alias.base.level_params.is_empty()
            || alias.base.type_ != fln::Expr::sort(fln::Level::one())
            || alias.value != fln::Expr::const_(family_name.clone(), vec![fln::Level::one()])
        {
            return Err(Error::InvalidUnit);
        }
    }
    let Some(fln::ConstantInfo::Induct(family)) = execution.constant(&family_name) else {
        return Err(Error::InvalidUnit);
    };
    let [universe] = family.base.level_params.as_slice() else {
        return Err(Error::InvalidUnit);
    };
    let level = fln::Level::param(universe.clone());
    if family.is_unsafe
        || family.num_params != 0
        || family.num_indices != 0
        || family.num_nested != 0
        || family.is_rec
        || family.is_reflexive
        || family.all.as_slice() != [family_name.clone()]
        || family.ctors.as_slice() != [ctor_name.clone()]
        || family.base.type_ != fln::Expr::sort(level.clone())
    {
        return Err(Error::InvalidUnit);
    }
    let Some(fln::ConstantInfo::Ctor(ctor)) = execution.constant(&ctor_name) else {
        return Err(Error::InvalidUnit);
    };
    if ctor.is_unsafe
        || ctor.induct != family_name
        || ctor.cidx != 0
        || ctor.num_params != 0
        || ctor.num_fields != 0
        || ctor.base.level_params != family.base.level_params
        || ctor.base.type_ != fln::Expr::const_(family_name, vec![level])
    {
        return Err(Error::InvalidUnit);
    }
    let fln::VmExit::Returned(returned) = exit else {
        return Err(Error::InvalidUnit);
    };
    if returned.value.is_scalar()
        || u32::from(returned.value.header().tag) != ctor.cidx
        || returned.value.header().other != 0
        // A zero-field logical constructor contains only the pinned ABI header.
        || returned.value.byte_size() != 8
    {
        return Err(Error::InvalidUnit);
    }
    Ok(())
}

/// Read only the admitted exception constructor. The userError tag is taken
/// from the checked family, never from a pinned numeric tag. Other exceptions
/// retain their constructor name rather than guessing IO.Error.toString.
fn exception_message(
    execution: impl EvaluationConstants,
    runtime_type: &fln::Expr,
    exit: fln::VmExit,
) -> Result<String, Error> {
    if !constant(runtime_type, &["IO", "Error"]) {
        return Err(Error::InvalidException);
    }
    let fln::VmExit::Returned(mut returned) = exit else {
        return Err(Error::InvalidException);
    };
    let family_name = fln::Name::from_components(["IO", "Error"]);
    let Some(fln::ConstantInfo::Induct(family)) = execution.constant(&family_name) else {
        return Err(Error::InvalidException);
    };
    if family.is_unsafe || family.num_params != 0 || !family.base.level_params.is_empty() {
        return Err(Error::InvalidException);
    }
    let tag = if returned.value.is_scalar() {
        returned.value.unbox()
    } else {
        usize::from(returned.value.header().tag)
    };
    let Some(ctor_name) = family.ctors.get(tag) else {
        return Err(Error::InvalidException);
    };
    let Some(fln::ConstantInfo::Ctor(ctor)) = execution.constant(ctor_name) else {
        return Err(Error::InvalidException);
    };
    if ctor.is_unsafe
        || ctor.induct != family_name
        || ctor.cidx as usize != tag
        || ctor.num_params != 0
        || !ctor.base.level_params.is_empty()
        || (returned.value.is_scalar() && ctor.num_fields != 0)
    {
        return Err(Error::InvalidException);
    }
    if ctor_name != &fln::Name::from_components(["IO", "Error", "userError"]) {
        return Ok(ctor_name.to_display_string());
    }
    let fln::ExprNode::ForallE {
        binder_type, body, ..
    } = ctor.base.type_.node()
    else {
        return Err(Error::InvalidException);
    };
    if ctor.num_fields != 1
        || !constant(binder_type, &["String"])
        || !constant(body, &["IO", "Error"])
        || returned.value.is_scalar()
        || returned.value.header().other != 1
    {
        return Err(Error::InvalidException);
    }
    returned.value = returned
        .value
        .try_ctor_child(0)
        .ok_or(Error::InvalidException)?;
    match fln::closed_vm_value(&fln::VmExit::Returned(returned))
        .map_err(|error| Error::Value(SourceValueProjectionError::Runtime(error)))?
    {
        Some(fln::ClosedVmValue::String(message)) => Ok(message),
        _ => Err(Error::InvalidException),
    }
}

pub(super) fn raised<'a>(
    execution: impl Into<fln::SourceEvaluationObservation<'a>>,
    runtime_type: &fln::Expr,
    exit: fln::VmExit,
) -> Error {
    let execution = execution.into();
    let fln::VmExit::Returned(returned) = &exit else {
        return Error::InvalidException;
    };
    let usage = returned.usage;
    match exception_message(execution, runtime_type, exit) {
        Ok(message) => Error::Raised {
            message,
            steps: usage.steps,
            system_polls: usage.system_polls,
            peak_stack_depth: usage.peak_stack_depth,
        },
        Err(error) => error,
    }
}

/// Validate every execution before rendering any output, including evaluations
/// in dependencies. A later successful command cannot hide an IO exception.
pub(super) fn check<'a>(
    execution: impl Into<fln::SourceEvaluationObservation<'a>>,
) -> Result<(), Error> {
    let execution = execution.into();
    match execution.io_evaluation_outcome().map_err(Error::Io)? {
        Some(fln::IoEvaluationOutcome::Raised { runtime_type, exit }) => {
            Err(raised(execution, &runtime_type, exit))
        }
        _ => Ok(()),
    }
}

/// Completed stream messages up to the first failed execution. This is used
/// only when validation has already found an IO exception; the exception still
/// prevents publication and dependent-module execution.
pub(super) fn output_before_failure(
    executions: &[fln::DefinitionExecution],
) -> Result<String, Error> {
    let mut output = String::new();
    let mut budget = FormattedOutputBudget::new(16 * 1024 * 1024);
    for execution in executions {
        if let Some(text) = execution
            .evaluation_output()
            .filter(|text| !text.is_empty())
        {
            budget.append(text, &mut output, None)?;
        }
        if check(execution).is_err() {
            break;
        }
    }
    Ok(output)
}

#[derive(Debug)]
pub(super) enum PresentedEvaluation {
    Text(String),
    IoUnit,
}

/// Only the source adapter's retained intent authorizes Lean presentation.
/// The runtime type or constructor of an ordinary result supplies no marker.
pub(super) fn has_checked_presentation<'a>(
    execution: impl Into<fln::SourceEvaluationObservation<'a>>,
) -> bool {
    let execution = execution.into();
    matches!(
        execution.evaluation_presentation(),
        Some(
            fln::EvaluationResultPresentation::Format { .. }
                | fln::EvaluationResultPresentation::Expr { .. }
                | fln::EvaluationResultPresentation::IoFormat { .. }
                | fln::EvaluationResultPresentation::IoExpr { .. }
                | fln::EvaluationResultPresentation::IoUnit
                | fln::EvaluationResultPresentation::Guard
        )
    )
}

#[derive(Clone, Copy)]
enum IoKind {
    Unit,
    Format(usize),
    Expr(usize),
}

/// Project the result of the already-run action. Neither reading its outcome
/// nor rendering its Format executes the action or calls its printer again.
fn io_formatted<'a>(
    execution: impl Into<fln::SourceEvaluationObservation<'a>>,
    kind: IoKind,
) -> Result<PresentedEvaluation, Error> {
    let execution = execution.into();
    match execution.io_evaluation_outcome().map_err(Error::Io)? {
        Some(fln::IoEvaluationOutcome::Returned { runtime_type, exit }) => match kind {
            IoKind::Format(width) => execution
                .render_format_presentation(
                    &runtime_type,
                    &exit,
                    width,
                    fln::source_format::Limits::default(),
                )
                .map(PresentedEvaluation::Text)
                .map_err(Error::Format),
            IoKind::Expr(width) => execution
                .render_expr_presentation(
                    &runtime_type,
                    &exit,
                    width,
                    fln::source_format::Limits::default(),
                )
                .map(PresentedEvaluation::Text)
                .map_err(Error::Format),
            IoKind::Unit => {
                unit_payload(execution, &runtime_type, &exit)?;
                Ok(PresentedEvaluation::IoUnit)
            }
        },
        Some(fln::IoEvaluationOutcome::Raised { runtime_type, exit }) => {
            Err(raised(execution, &runtime_type, exit))
        }
        None => Err(Error::InvalidIoPresentation),
    }
}

/// A selected Lean printer returns an admitted Format or Expr, either directly or in
/// a checked IO result. The private execution marker selects the projection;
/// any refusal remains a refusal and never retries the scalar presentation.
pub(super) fn formatted<'a>(
    execution: impl Into<fln::SourceEvaluationObservation<'a>>,
) -> Result<Option<PresentedEvaluation>, Error> {
    let execution = execution.into();
    match execution.evaluation_presentation() {
        None => Ok(None),
        Some(fln::EvaluationResultPresentation::Format { width }) => execution
            .render_format_presentation(
                execution.runtime_type(),
                execution.exit(),
                width,
                fln::source_format::Limits::default(),
            )
            .map(PresentedEvaluation::Text)
            .map(Some)
            .map_err(Error::Format),
        Some(fln::EvaluationResultPresentation::Expr { width }) => execution
            .render_expr_presentation(
                execution.runtime_type(),
                execution.exit(),
                width,
                fln::source_format::Limits::default(),
            )
            .map(PresentedEvaluation::Text)
            .map(Some)
            .map_err(Error::Format),
        Some(fln::EvaluationResultPresentation::IoFormat { width }) => {
            io_formatted(execution, IoKind::Format(width)).map(Some)
        }
        Some(fln::EvaluationResultPresentation::IoExpr { width }) => {
            io_formatted(execution, IoKind::Expr(width)).map(Some)
        }
        Some(fln::EvaluationResultPresentation::IoUnit) => {
            io_formatted(execution, IoKind::Unit).map(Some)
        }
        Some(fln::EvaluationResultPresentation::Guard) => {
            match fln::closed_vm_value(execution.exit()) {
                Ok(Some(fln::ClosedVmValue::Scalar(1))) => Ok(Some(PresentedEvaluation::IoUnit)),
                Ok(Some(fln::ClosedVmValue::Scalar(0))) => Err(Error::GuardFalse),
                Ok(_) => Err(Error::InvalidGuardResult),
                Err(error) => Err(Error::Value(SourceValueProjectionError::Runtime(error))),
            }
        }
    }
}

/// One cumulative bound for marked printer output, including text retained
/// by guards. The document renderer's own limit resets for each evaluation.
pub(super) struct FormattedOutputBudget {
    bytes: usize,
    limit: usize,
}

impl FormattedOutputBudget {
    pub(super) fn new(limit: usize) -> Self {
        Self { bytes: 0, limit }
    }

    /// Reserve the destination before mutating its text or message table.
    /// The caller discards the entire pending presentation on any failure.
    pub(super) fn append(
        &mut self,
        text: &str,
        stdout: &mut String,
        guarded: Option<&mut Vec<String>>,
    ) -> Result<(), Error> {
        let prefix = if text.starts_with('\n') {
            "info:"
        } else {
            "info: "
        };
        self.append_with_prefix(text, stdout, guarded, prefix)
    }

    /// Raw tactic traces have their own guard severity. Plain output is unchanged.
    pub(super) fn append_trace(
        &mut self,
        text: &str,
        stdout: &mut String,
        guarded: Option<&mut Vec<String>>,
    ) -> Result<(), Error> {
        let prefix = if text.starts_with('\n') {
            "trace:"
        } else {
            "trace: "
        };
        self.append_with_prefix(text, stdout, guarded, prefix)
    }

    fn append_with_prefix(
        &mut self,
        text: &str,
        stdout: &mut String,
        guarded: Option<&mut Vec<String>>,
        prefix: &'static str,
    ) -> Result<(), Error> {
        // SerialMessage.toString and GuardMsgs.messageToString retain the
        // printer's line endings, adding a newline only when one is absent.
        let needs_newline = !text.ends_with('\n');
        let prefix = if guarded.is_some() { prefix } else { "" };
        let required = text
            .len()
            .checked_add(prefix.len())
            .and_then(|bytes| bytes.checked_add(usize::from(needs_newline)));
        let observed = required.and_then(|bytes| self.bytes.checked_add(bytes));
        let Some((required, observed)) = required.zip(observed) else {
            return Err(Error::OutputLimit {
                limit: self.limit,
                observed: usize::MAX,
            });
        };
        if observed > self.limit {
            return Err(Error::OutputLimit {
                limit: self.limit,
                observed,
            });
        }
        if let Some(messages) = guarded {
            messages
                .try_reserve(1)
                .map_err(|_| Error::OutputAllocation)?;
            let mut message = String::new();
            message
                .try_reserve(required)
                .map_err(|_| Error::OutputAllocation)?;
            message.push_str(prefix);
            message.push_str(text);
            if needs_newline {
                message.push('\n');
            }
            messages.push(message);
        } else {
            stdout
                .try_reserve(required)
                .map_err(|_| Error::OutputAllocation)?;
            stdout.push_str(text);
            if needs_newline {
                stdout.push('\n');
            }
        }
        self.bytes = observed;
        Ok(())
    }
}

pub(super) fn value<'a>(
    execution: impl Into<fln::SourceEvaluationObservation<'a>>,
) -> Result<Option<SourceFinalValue>, Error> {
    let execution = execution.into();
    match execution.io_evaluation_outcome().map_err(Error::Io)? {
        Some(fln::IoEvaluationOutcome::Returned { runtime_type, exit }) => {
            // IO returns Type-valued PUnit (the normalized Unit alias). The
            // pin suppresses that result line; the raw JSON door retains it.
            if unit_type(&runtime_type) {
                unit_payload(execution, &runtime_type, &exit)?;
                return Ok(Some(SourceFinalValue::IoUnit));
            }
            closed_source_cli_value(&runtime_type, &exit).map_err(Error::Value)
        }
        Some(fln::IoEvaluationOutcome::Raised { runtime_type, exit }) => {
            Err(raised(execution, &runtime_type, exit))
        }
        None => closed_source_cli_value(execution.runtime_type(), execution.exit())
            .map_err(Error::Value),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_rt::obj::Obj;

    fn execute(source: &str) -> fln::DefinitionExecution {
        let limits = fln::EngineExecutionLimits::new(fln::Budget::for_stack_bytes(
            SOURCE_RUN_KERNEL_STACK_BYTES,
        ));
        let engine = fln::Engine::with_source_seed(limits.admission())
            .unwrap()
            .into_complete()
            .unwrap();
        let mut result = engine
            .execute_source_commands_with_checks(source.as_bytes(), &fln::KVMap::new(), limits)
            .unwrap()
            .into_complete()
            .unwrap();
        result.batch.executions.pop().unwrap()
    }

    fn unit_execution() -> fln::DefinitionExecution {
        execute(
            "def Unit := PUnit.{1}\ndef Unit.unit : Unit := PUnit.unit.{1}\ndef ordinaryUnit : Unit := ()",
        )
    }

    #[test]
    fn raw_evaluations_never_select_a_format_printer() {
        for (source, expected) in [
            ("#eval 42", "42\n"),
            ("#eval true", "true\n"),
            ("#eval \"raw λ\"", "\"raw λ\"\n"),
        ] {
            let execution = execute(source);
            assert!(execution.evaluation_format_width().is_none());
            assert!(!has_checked_presentation(&execution));
            assert!(formatted(&execution).unwrap().is_none());
            let value = value(&execution).unwrap().unwrap();
            assert_eq!(lean_evaluation_line(0, &value).unwrap(), expected);
        }

        // A familiar type name is ordinary source data. It cannot acquire
        // the private marker that authorizes instance-directed presentation.
        let named_format = execute(
            "inductive Std.Format where\n  | text (value : String)\n#eval Std.Format.text \"ordinary data\"",
        );
        assert!(named_format.evaluation_format_width().is_none());
        assert!(!has_checked_presentation(&named_format));
        assert!(formatted(&named_format).unwrap().is_none());
    }

    #[test]
    fn ordinary_unit_and_scalar_values_do_not_supply_an_io_presentation() {
        for execution in [unit_execution(), execute("#eval 42")] {
            assert!(!has_checked_presentation(&execution));
            assert!(formatted(&execution).unwrap().is_none());
            for kind in [IoKind::Unit, IoKind::Format(120), IoKind::Expr(120)] {
                let error = io_formatted(&execution, kind).unwrap_err();
                assert!(matches!(error, Error::InvalidIoPresentation));
                let refusal = error.failure(7, SourcePresentation::Lean);
                assert_eq!(refusal.exit_code, 4);
                assert!(refusal.stdout.is_empty());
                assert!(refusal.stderr.starts_with("lean: internal-fault: "));
            }
        }
    }

    #[test]
    fn formatted_output_charges_plain_and_guarded_utf8_before_publication() {
        let mut budget = FormattedOutputBudget::new(13);
        let mut stdout = String::new();
        let mut messages = Vec::new();
        budget.append("λ", &mut stdout, None).unwrap();
        budget
            .append("\"x\"", &mut stdout, Some(&mut messages))
            .unwrap();
        assert_eq!(stdout, "λ\n");
        assert_eq!(messages, ["info: \"x\"\n"]);

        // These two messages exactly consume thirteen UTF-8 bytes, including
        // line endings and guard severity. A later message cannot reset it.
        let error = budget.append("z", &mut stdout, None).unwrap_err();
        assert!(matches!(
            error,
            Error::OutputLimit {
                limit: 13,
                observed: 15,
            }
        ));
        assert_eq!(stdout, "λ\n", "the refused append changes no text");
        assert_eq!(messages, ["info: \"x\"\n"]);
        let refusal = error.failure(7, SourcePresentation::Lean);
        assert_eq!(refusal.exit_code, 3);
        assert!(
            refusal.stdout.is_empty(),
            "pending prior text is not published"
        );
        assert!(refusal.stderr.starts_with("lean: resource: "));
        assert!(refusal.stderr.contains("evaluation command 7"));

        let mut newline = FormattedOutputBudget::new(9);
        let mut messages = Vec::new();
        newline
            .append("\nλ\n", &mut String::new(), Some(&mut messages))
            .unwrap();
        assert_eq!(messages, [guard_message("info", "\nλ\n")]);
        assert!(matches!(
            newline.append("", &mut String::new(), Some(&mut messages)),
            Err(Error::OutputLimit { .. })
        ));
        assert_eq!(
            messages.len(),
            1,
            "guard storage is also bounded atomically"
        );
    }

    #[test]
    fn formatted_output_preserves_existing_line_endings_and_meters_only_insertions() {
        for (text, plain, guarded) in [
            ("", "\n", "info: \n"),
            ("x", "x\n", "info: x\n"),
            ("x\n", "x\n", "info: x\n"),
            ("x\n\n", "x\n\n", "info: x\n\n"),
            ("\nλ\n\n", "\nλ\n\n", "info:\nλ\n\n"),
        ] {
            let mut budget = FormattedOutputBudget::new(plain.len());
            let mut stdout = String::new();
            budget.append(text, &mut stdout, None).unwrap();
            assert_eq!(stdout, plain, "plain text {text:?}");
            assert_eq!(budget.bytes, plain.len());
            assert!(matches!(
                budget.append("", &mut stdout, None),
                Err(Error::OutputLimit { .. })
            ));
            assert_eq!(stdout, plain, "refusal preserves plain text {text:?}");

            let mut budget = FormattedOutputBudget::new(guarded.len());
            let mut messages = Vec::new();
            budget
                .append(text, &mut String::new(), Some(&mut messages))
                .unwrap();
            assert_eq!(messages, [guarded], "guarded text {text:?}");
            assert_eq!(budget.bytes, guarded.len());
            assert!(matches!(
                budget.append("", &mut String::new(), Some(&mut messages)),
                Err(Error::OutputLimit { .. })
            ));
            assert_eq!(
                messages,
                [guarded],
                "refusal preserves guarded text {text:?}"
            );
        }
    }

    #[test]
    fn checked_unit_payload_is_its_logical_boxed_constructor() {
        let execution = unit_execution();
        assert_eq!(
            execution.checker.ground,
            fln::CheckerAdmissionGround::BodyCheckedAgainstDeclaredType
        );
        assert!(execution.io_evaluation_outcome().unwrap().is_none());
        for type_ in [
            execution.runtime_type.clone(),
            fln::Expr::const_(fln::Name::from_components(["Unit"]), vec![]),
        ] {
            unit_payload(execution.engine.environment(), &type_, &execution.exit).unwrap();
        }
        let fln::VmExit::Returned(returned) = &execution.exit else {
            panic!("the checked Unit definition must return");
        };
        assert!(!returned.value.is_scalar());
        assert_eq!(returned.value.header().other, 0);
    }

    #[test]
    fn unit_payload_rejects_scalar_tags_fields_and_scalar_storage() {
        let mut execution = unit_execution();
        for value in [
            Obj::mk_nat(0),
            Obj::mk_ctor(1, vec![], &[]),
            Obj::mk_ctor(0, vec![Obj::mk_nat(0)], &[]),
            Obj::mk_ctor(0, vec![], &[0]),
            Obj::mk_ctor(0, vec![], &[0; 8]),
        ] {
            let fln::VmExit::Returned(returned) = &mut execution.exit else {
                panic!("a returned Unit fixture");
            };
            returned.value = value;
            assert!(matches!(
                unit_payload(
                    execution.engine.environment(),
                    &execution.runtime_type,
                    &execution.exit,
                ),
                Err(Error::InvalidUnit)
            ));
        }
    }

    #[test]
    fn unit_payload_requires_the_exact_type_universe_and_checked_alias() {
        let execution = unit_execution();
        for levels in [
            vec![],
            vec![fln::Level::zero()],
            vec![fln::Level::one().succ().unwrap()],
            vec![fln::Level::one(), fln::Level::one()],
        ] {
            let type_ = fln::Expr::const_(fln::Name::from_components(["PUnit"]), levels);
            assert!(!unit_type(&type_));
            assert!(matches!(
                unit_payload(execution.engine.environment(), &type_, &execution.exit),
                Err(Error::InvalidUnit)
            ));
        }
        let wrong_alias = execute("def Unit := Nat\ndef value : Unit := Nat.zero");
        let unit = fln::Expr::const_(fln::Name::from_components(["Unit"]), vec![]);
        assert!(matches!(
            unit_payload(wrong_alias.engine.environment(), &unit, &execution.exit),
            Err(Error::InvalidUnit)
        ));
    }

    #[test]
    fn a_familiar_unit_constructor_name_does_not_authorize_different_metadata() {
        let execution = unit_execution();
        let family_name = fln::Name::from_components(["PUnit"]);
        let ctor_name = fln::Name::from_components(["PUnit", "unit"]);
        let environment = execution.engine.environment();
        for mutation in 0..4 {
            let family = environment.find(&family_name).unwrap().clone();
            let mut info = environment.find(&ctor_name).unwrap().clone();
            let fln::ConstantInfo::Ctor(ctor) = &mut info else {
                panic!("the checked PUnit constructor");
            };
            match mutation {
                0 => ctor.cidx = 1,
                1 => ctor.num_fields = 1,
                2 => ctor.induct = fln::Name::from_components(["OtherUnit"]),
                3 => ctor.base.type_ = fln::Expr::sort(fln::Level::one()),
                _ => unreachable!(),
            }
            // A forged metadata control is never submitted for execution.
            let changed = fln::Environment::new()
                .add_decl(family)
                .unwrap()
                .add_decl(info)
                .unwrap();
            assert!(matches!(
                unit_payload(&changed, &execution.runtime_type, &execution.exit),
                Err(Error::InvalidUnit)
            ));
        }
    }

    #[test]
    fn user_error_messages_follow_checked_constructor_indices_and_string_fields() {
        let execution = execute(
            "inductive IO.Error where\n  | other (code : Nat)\n  | userError (message : String)\ndef failure : IO.Error := IO.Error.userError \"expected λ failure\"",
        );
        let Some(fln::ConstantInfo::Ctor(ctor)) = execution
            .engine
            .environment()
            .find(&fln::Name::from_components(["IO", "Error", "userError"]))
        else {
            panic!("checked constructor missing");
        };
        assert_eq!(ctor.cidx, 1, "this fixture deliberately uses another tag");
        assert!(execution.io_evaluation_outcome().unwrap().is_none());
        assert_eq!(
            exception_message(
                execution.engine.environment(),
                &execution.runtime_type,
                execution.exit,
            )
            .unwrap(),
            "expected λ failure"
        );
    }

    #[test]
    fn other_exceptions_retain_their_checked_constructor_identity() {
        let execution = execute(
            "inductive IO.Error where\n  | custom\n  | userError (message : String)\ndef failure : IO.Error := IO.Error.custom",
        );
        assert_eq!(
            exception_message(
                execution.engine.environment(),
                &execution.runtime_type,
                execution.exit,
            )
            .unwrap(),
            "IO.Error.custom"
        );
    }

    #[test]
    fn a_familiar_exception_name_does_not_authorize_a_different_payload_layout() {
        let execution = execute(
            "inductive IO.Error where\n  | userError (number : Nat)\ndef failure : IO.Error := IO.Error.userError 42",
        );
        assert!(matches!(
            exception_message(
                execution.engine.environment(),
                &execution.runtime_type,
                execution.exit,
            ),
            Err(Error::InvalidException)
        ));
    }

    #[test]
    fn trace_output_uses_its_own_prefix_and_exact_utf8_budget() {
        for (text, plain, guarded) in [
            ("", "\n", "trace: \n"),
            ("x", "x\n", "trace: x\n"),
            ("x\n\n", "x\n\n", "trace: x\n\n"),
            ("λ", "λ\n", "trace: λ\n"),
            ("\nλ\n\n", "\nλ\n\n", "trace:\nλ\n\n"),
        ] {
            let mut stdout = String::new();
            let mut messages = Vec::new();
            let mut budget = FormattedOutputBudget::new(guarded.len() - 1);
            assert!(matches!(
                budget.append_trace(text, &mut stdout, Some(&mut messages)),
                Err(Error::OutputLimit { .. })
            ));
            assert!(stdout.is_empty() && messages.is_empty());
            assert_eq!(budget.bytes, 0);

            let mut budget = FormattedOutputBudget::new(guarded.len());
            budget
                .append_trace(text, &mut stdout, Some(&mut messages))
                .unwrap();
            assert_eq!(messages, [guarded]);
            assert_eq!(budget.bytes, guarded.len());
            assert!(stdout.is_empty());
            assert!(
                budget
                    .append_trace("", &mut stdout, Some(&mut messages))
                    .is_err()
            );
            assert_eq!(messages, [guarded], "a refusal must not publish a prefix");

            let mut budget = FormattedOutputBudget::new(plain.len());
            budget.append_trace(text, &mut stdout, None).unwrap();
            assert_eq!(stdout, plain);
            assert_eq!(budget.bytes, plain.len());
        }
    }

    #[test]
    fn trace_and_evaluation_messages_share_one_cumulative_output_bound() {
        let mut stdout = String::new();
        let mut messages = Vec::new();
        let mut budget = FormattedOutputBudget::new(19);
        budget
            .append("λ", &mut stdout, Some(&mut messages))
            .unwrap();
        budget
            .append_trace("λ", &mut stdout, Some(&mut messages))
            .unwrap();
        assert_eq!(messages, ["info: λ\n", "trace: λ\n"]);
        assert_eq!(budget.bytes, 19);
        assert!(matches!(
            budget.append_trace("x", &mut stdout, None),
            Err(Error::OutputLimit {
                limit: 19,
                observed: 21,
            })
        ));
        assert!(stdout.is_empty());
        assert_eq!(messages, ["info: λ\n", "trace: λ\n"]);
    }
}
