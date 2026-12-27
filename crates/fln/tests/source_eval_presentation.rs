//! End-to-end engine and elaborator acceptance tests for `#eval` presentation,
//! `Lean.MessageData` + `Lean.ToExpr` / `Repr` / `ToString` priority, formatting
//! options (`format.width`, `pp.oneline`, `eval.type`, `eval.pp`), consumed-work
//! accounting on failed printing, and `#guard_msgs` non-leakage (GitHub issue #9).
#![forbid(unsafe_code)]

use fln::{
    Budget, Engine, EngineAdmissionLimits, EngineExecutionError, EngineExecutionLimits,
    EvaluationPresentation, EvaluationResultPresentation, KVMap, Name, SourceGuard, SourceSeverity,
};
use fln_core::options::DataValue;
use fln_elab::source::{SourceInferenceError, evaluation::PrintingError};

fn admission() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
}

fn execution_limits() -> EngineExecutionLimits {
    EngineExecutionLimits::for_user_program(admission().kernel)
}

fn name(path: &str) -> Name {
    Name::from_components(path.split('.'))
}

fn inner_error(error: &EngineExecutionError) -> &EngineExecutionError {
    match error {
        EngineExecutionError::BatchCommand { error, .. } => inner_error(error),
        other => other,
    }
}

fn printing_error(error: &EngineExecutionError) -> &PrintingError {
    match inner_error(error) {
        EngineExecutionError::Frontend(fln::NatDefinitionFrontendError::Elaborate(
            fln_elab::NatDefinitionElabError::Inference(SourceInferenceError::EvaluationPrinting(
                reason,
            )),
        )) => reason,
        other => panic!("expected EvaluationPrinting error, got {other:?}"),
    }
}

/// Self-contained Lean-compatible presentation surface matching the real `Std.Format`,
/// `Repr`, `ToString`, `Lean.MessageData`, `Lean.Expr`, and `Lean.ToExpr` contracts.
const PRESENTATION_SURFACE: &str = r#"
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

inductive Lean.Name where
  | anonymous
  | str (pre : Lean.Name) (s : String)
  | num (pre : Lean.Name) (i : Nat)

inductive Lean.Level where
  | zero
  | succ (u : Lean.Level)

inductive Lean.Literal where
  | natVal (val : Nat)
  | strVal (val : String)

inductive Lean.BinderInfo where
  | default
  | implicit
  | strictImplicit
  | instImplicit

inductive Lean.Expr where
  | bvar (deBruijnIndex : Nat)
  | fvar (fvarId : Lean.Name)
  | mvar (mvarId : Lean.Name)
  | sort (u : Lean.Level)
  | const (declName : Lean.Name) (us : List Lean.Level)
  | app (fn arg : Lean.Expr)
  | lam (binderName : Lean.Name) (binderType body : Lean.Expr) (binderInfo : Lean.BinderInfo)
  | forallE (binderName : Lean.Name) (binderType body : Lean.Expr) (binderInfo : Lean.BinderInfo)
  | letE (declName : Lean.Name) (type value body : Lean.Expr) (nondep : Bool)
  | lit (v : Lean.Literal)
  | mdata (d : Nat) (expr : Lean.Expr)
  | proj (typeName : Lean.Name) (idx : Nat) (struct : Lean.Expr)

inductive Lean.MessageData where
  | ofFormat (fmt : Std.Format)
  | ofExpr (e : Lean.Expr)

class Lean.ToExpr (α : Type) where
  toExpr : α → Lean.Expr
  toTypeExpr : Lean.Expr

def natName (s : String) : Lean.Name :=
  Lean.Name.str Lean.Name.anonymous s

def exprConst (s : String) : Lean.Expr :=
  Lean.Expr.const (natName s) List.nil

def exprStr (s : String) : Lean.Expr :=
  Lean.Expr.lit (Lean.Literal.strVal s)

def exprNat (n : Nat) : Lean.Expr :=
  Lean.Expr.lit (Lean.Literal.natVal n)

instance : Repr Nat where
  reprPrec n _ := Std.Format.text (match n with | 0 => "0" | 1 => "1" | 4 => "4" | 42 => "42" | _ => "nat")

instance : Repr Bool where
  reprPrec b _ := Std.Format.text (if b then "true" else "false")

instance : Lean.ToExpr Nat where
  toExpr n := exprNat n
  toTypeExpr := exprConst "Nat"

inductive AllThree where
  | mk

instance : Lean.ToExpr AllThree where
  toExpr _ := exprStr "from-toExpr"
  toTypeExpr := exprConst "AllThree"

instance : Repr AllThree where
  reprPrec _ _ := Std.Format.text "from-repr"

instance : ToString AllThree where
  toString _ := "from-toString"

inductive ReprAndToString where
  | mk

instance : Repr ReprAndToString where
  reprPrec _ _ := Std.Format.text "repr-wins"

instance : ToString ReprAndToString where
  toString _ := "toString-loses"

inductive OnlyToString where
  | mk

instance : ToString OnlyToString where
  toString _ := "only-toString"

inductive AbsentPrinter where
  | mk

inductive LongValue where
  | mk

def longChain : Lean.Expr :=
  Lean.Expr.app
    (Lean.Expr.app (exprConst "LongValue.mk") (exprNat 1111111111))
    (Lean.Expr.app (exprConst "LongValue.mk") (exprNat 2222222222))

instance : Lean.ToExpr LongValue where
  toExpr _ := longChain
  toTypeExpr := exprConst "LongValue"

instance : Repr LongValue where
  reprPrec _ _ := Std.Format.text "LongValue.mk-repr"

def longArrowFn : Nat → Nat → Nat → Nat → Nat := fun a _ _ _ => a

instance : Repr (Nat → Nat → Nat → Nat → Nat) where
  reprPrec _ _ := Std.Format.text "<fn>"
"#;

fn seeded_presentation_engine() -> Engine {
    let seed = Engine::with_source_seed(admission())
        .unwrap()
        .into_complete()
        .unwrap();
    let batch = seed
        .execute_source_commands_with_checks(
            PRESENTATION_SURFACE.as_bytes(),
            &KVMap::new(),
            execution_limits(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    batch.batch.engine
}

fn execute_eval(
    engine: &Engine,
    source: &str,
    options: &KVMap,
) -> fln::SourceCommandBatchExecution {
    let original_root = engine.logical_root(&KVMap::new());
    let completed = engine
        .execute_source_commands_with_presentation(
            source.as_bytes(),
            options,
            execution_limits(),
            EvaluationPresentation::Lean,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(
        completed.batch.engine.logical_root(&KVMap::new()),
        original_root,
        "presentation must never mutate the admitted environment"
    );
    completed
}

fn render_eval_expr(
    engine: &Engine,
    source: &str,
    options: &KVMap,
) -> (EvaluationResultPresentation, String) {
    let completed = execute_eval(engine, source, options);
    let execution = completed.batch.executions.last().unwrap();
    let presentation = execution.evaluation_presentation().unwrap();
    assert!(
        matches!(presentation, EvaluationResultPresentation::Expr { .. }),
        "expected Expr presentation for {source}, got {presentation:?}"
    );
    let EvaluationResultPresentation::Expr { width } = presentation else {
        unreachable!();
    };
    let observation = fln::SourceEvaluationObservation::from(execution);
    let rendered = observation
        .render_expr_presentation(
            observation.runtime_type(),
            observation.exit(),
            width,
            fln::source_format::Limits::default(),
        )
        .unwrap();
    (presentation, rendered)
}

fn declaration_mentions(decl: &fln::Declaration, target: &Name) -> bool {
    let fln::Declaration::Defn(defn) = decl else {
        return false;
    };
    let mut stack = vec![&defn.value];
    while let Some(expr) = stack.pop() {
        match expr.node() {
            fln::ExprNode::Const { name, .. } if name == target => return true,
            fln::ExprNode::App { f, a } => {
                stack.push(f);
                stack.push(a);
            }
            fln::ExprNode::Lam {
                binder_type, body, ..
            }
            | fln::ExprNode::ForallE {
                binder_type, body, ..
            } => {
                stack.push(binder_type);
                stack.push(body);
            }
            fln::ExprNode::LetE {
                type_, value, body, ..
            } => {
                stack.push(type_);
                stack.push(value);
                stack.push(body);
            }
            fln::ExprNode::MData { expr, .. } | fln::ExprNode::Proj { expr, .. } => {
                stack.push(expr);
            }
            _ => {}
        }
    }
    false
}

#[test]
fn acceptance_1_message_data_to_expr_repr_to_string_priority_and_absent_printer() {
    let engine = seeded_presentation_engine();

    // Numeric `#eval` in a Lean-importing (MessageData + ToExpr) world selects `ToExpr`
    // by default (`eval.pp = true`) and falls back to `Repr` when `eval.pp = false`.
    let (pres_pp, text_pp) = render_eval_expr(&engine, "#eval 42", &KVMap::new());
    assert_eq!(pres_pp, EvaluationResultPresentation::Expr { width: 120 });
    assert_eq!(text_pp, "42");

    let no_pp = execute_eval(
        &engine,
        "set_option eval.pp false in\n#eval 42",
        &KVMap::new(),
    );
    let no_pp_exec = no_pp.batch.executions.last().unwrap();
    assert_eq!(
        no_pp_exec.evaluation_presentation(),
        Some(EvaluationResultPresentation::Format { width: 120 })
    );
    assert!(declaration_mentions(&no_pp_exec.declaration, &name("repr")));
    assert!(!declaration_mentions(
        &no_pp_exec.declaration,
        &name("Lean.ToExpr.toExpr")
    ));

    // Overlapping printers: ToExpr > Repr > ToString when `eval.pp = true`;
    // `eval.pp = false` bypasses ToExpr and selects Repr.
    let (pres_all, text_all) = render_eval_expr(&engine, "#eval AllThree.mk", &KVMap::new());
    assert_eq!(pres_all, EvaluationResultPresentation::Expr { width: 120 });
    assert_eq!(text_all, "\"from-toExpr\"");

    let all_no_pp = execute_eval(
        &engine,
        "set_option eval.pp false in\n#eval AllThree.mk",
        &KVMap::new(),
    );
    let all_no_pp_exec = all_no_pp.batch.executions.last().unwrap();
    assert_eq!(
        all_no_pp_exec.evaluation_presentation(),
        Some(EvaluationResultPresentation::Format { width: 120 })
    );
    assert!(declaration_mentions(
        &all_no_pp_exec.declaration,
        &name("repr")
    ));
    assert!(!declaration_mentions(
        &all_no_pp_exec.declaration,
        &name("Lean.ToExpr.toExpr")
    ));

    // Repr beats ToString when no ToExpr exists.
    let repr_batch = execute_eval(&engine, "#eval ReprAndToString.mk", &KVMap::new());
    let repr_exec = repr_batch.batch.executions.last().unwrap();
    assert_eq!(
        repr_exec.evaluation_presentation(),
        Some(EvaluationResultPresentation::Format { width: 120 })
    );
    assert!(declaration_mentions(&repr_exec.declaration, &name("repr")));
    assert!(!declaration_mentions(
        &repr_exec.declaration,
        &name("ToString.toString")
    ));

    // ToString fallback when neither ToExpr nor Repr exists.
    let str_batch = execute_eval(&engine, "#eval OnlyToString.mk", &KVMap::new());
    let str_exec = str_batch.batch.executions.last().unwrap();
    assert_eq!(
        str_exec.evaluation_presentation(),
        Some(EvaluationResultPresentation::Format { width: 120 })
    );
    assert!(declaration_mentions(
        &str_exec.declaration,
        &name("ToString.toString")
    ));
    assert!(declaration_mentions(
        &str_exec.declaration,
        &name("Std.Format.text")
    ));

    // Absent printer produces an explicit typed refusal and leaves environment untouched.
    let original_root = engine.logical_root(&KVMap::new());
    let missing = engine
        .execute_source_commands_with_presentation(
            b"set_option eval.derive.repr false in\n#eval AbsentPrinter.mk",
            &KVMap::new(),
            execution_limits(),
            EvaluationPresentation::Lean,
        )
        .unwrap_err();
    // This world has `Lean.MessageData.ofFormat`, so the pin's `mkMessageData` reports it. It
    // declares every class the pin searches, so the program is wrong rather than unsupported.
    let PrintingError::NoInstance(found) = printing_error(&missing) else {
        panic!("{missing:?}");
    };
    assert_eq!(
        found.message("AbsentPrinter"),
        "Could not synthesize a `ToExpr`, `Repr`, or `ToString` instance for type\n  AbsentPrinter"
    );
    assert_eq!(
        fln::source_check::classify(&missing),
        ("elaboration", false, 1)
    );
    assert_eq!(engine.logical_root(&KVMap::new()), original_root);
}

#[test]
fn acceptance_2_proposition_proof_type_value_widths_eval_type_and_work_accounting() {
    let engine = seeded_presentation_engine();

    // Proposition decides to Bool and prints `true : Bool` under `eval.type = true`.
    let seed = Engine::with_source_seed(admission())
        .unwrap()
        .into_complete()
        .unwrap();
    let prop_completed = seed
        .execute_source_commands_with_presentation(
            b"set_option eval.type true in\n#eval 1 + 1 = 2",
            &KVMap::new(),
            execution_limits(),
            EvaluationPresentation::PreferRaw,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let prop_exec = prop_completed.batch.executions.last().unwrap();
    assert_eq!(
        fln::closed_vm_value(&prop_exec.exit).unwrap(),
        Some(fln::ClosedVmValue::Scalar(1))
    );
    assert_eq!(
        fln::SourceEvaluationObservation::from(prop_exec)
            .render_scalar_with_eval_type("true")
            .unwrap()
            .as_deref(),
        Some("true : Bool")
    );

    // Proof and Type are explicitly refused with Lean's exact elaboration messages.
    let proof_err = engine
        .execute_source_commands_with_presentation(
            b"#eval (rfl : 1 = 1)",
            &KVMap::new(),
            execution_limits(),
            EvaluationPresentation::Lean,
        )
        .unwrap_err();
    assert_eq!(printing_error(&proof_err), &PrintingError::Proof);
    assert_eq!(
        fln::source_check::classify(&proof_err),
        ("elaboration", false, 1)
    );
    assert!(
        proof_err
            .to_string()
            .contains("Cannot evaluate, proofs are not computationally relevant")
    );

    let type_err = engine
        .execute_source_commands_with_presentation(
            b"#eval Nat",
            &KVMap::new(),
            execution_limits(),
            EvaluationPresentation::Lean,
        )
        .unwrap_err();
    assert_eq!(printing_error(&type_err), &PrintingError::Type);
    assert_eq!(
        fln::source_check::classify(&type_err),
        ("elaboration", false, 1)
    );
    assert!(
        type_err
            .to_string()
            .contains("Cannot evaluate, types are not computationally relevant")
    );

    // Varied `format.width` + `pp.oneline` + `eval.type`:
    // Without `pp.oneline`, Lean's MessageData renders at defWidth=120 even when `format.width` is small.
    let (_, full_val) = render_eval_expr(
        &engine,
        "set_option format.width 12 in\nset_option eval.type true in\n#eval LongValue.mk",
        &KVMap::new(),
    );
    assert!(full_val.contains("LongValue.mk"), "{full_val}");
    assert!(full_val.ends_with(" : LongValue"), "{full_val}");
    assert!(!full_val.contains("[...]"), "{full_val}");

    // With `pp.oneline = true`, `format.width` actively truncates long pretty-printed ToExpr
    // values and types with `" [...]"`, while a large `format.width` keeps the full line.
    let (_, oneline_narrow) = render_eval_expr(
        &engine,
        "set_option pp.oneline true in\nset_option format.width 12 in\nset_option eval.type true in\n#eval LongValue.mk",
        &KVMap::new(),
    );
    assert!(
        oneline_narrow.contains("[...] : LongValue"),
        "expected narrow oneline truncation of value, got: {oneline_narrow}"
    );
    let (_, oneline_wide) = render_eval_expr(
        &engine,
        "set_option pp.oneline true in\nset_option format.width 200 in\nset_option eval.type true in\n#eval LongValue.mk",
        &KVMap::new(),
    );
    assert!(!oneline_wide.contains("[...]"), "{oneline_wide}");
    assert!(oneline_wide.ends_with(" : LongValue"), "{oneline_wide}");

    // `pp.oneline` + `format.width` also truncates long `eval.type` types independently.
    let typed_arrow = execute_eval(
        &engine,
        "set_option pp.oneline true in\nset_option format.width 12 in\nset_option eval.type true in\n#eval longArrowFn",
        &KVMap::new(),
    );
    let typed_arrow_exec = typed_arrow.batch.executions.last().unwrap();
    let rendered_type = fln::SourceEvaluationObservation::from(typed_arrow_exec)
        .render_scalar_with_eval_type("<fn>")
        .unwrap()
        .unwrap();
    assert!(
        rendered_type.starts_with("<fn> : ") && rendered_type.ends_with("[...]"),
        "expected truncated function type under pp.oneline + format.width 12, got: {rendered_type}"
    );
    let typed_arrow_wide = execute_eval(
        &engine,
        "set_option pp.oneline true in\nset_option format.width 200 in\nset_option eval.type true in\n#eval longArrowFn",
        &KVMap::new(),
    );
    let typed_arrow_wide_exec = typed_arrow_wide.batch.executions.last().unwrap();
    let rendered_type_wide = fln::SourceEvaluationObservation::from(typed_arrow_wide_exec)
        .render_scalar_with_eval_type("<fn>")
        .unwrap()
        .unwrap();
    assert_eq!(rendered_type_wide, "<fn> : Nat → Nat → Nat → Nat → Nat");

    // Consumed work accounting: failed printing (MissingPrinter, UnsupportedOption) must
    // preserve and accumulate `heartbeats_consumed` rather than refunding spent work.
    let parsed = fln_parse::parse_source_command(b"#eval AbsentPrinter.mk").unwrap();
    let mut scope = fln_elab::source::scope::SourceScope::default();
    let mut prepared = fln_elab::source::evaluation::PreparedEvaluation::new(
        parsed.syntax(),
        Name::num(Name::anonymous(), 1),
        engine.environment(),
        admission().kernel,
        &scope,
    )
    .unwrap();
    let before_print = prepared.heartbeats_consumed();
    assert!(before_print > 0, "elaboration must charge nonzero work");
    let Err(err) = prepared.format() else {
        panic!("expected MissingPrinter refusal");
    };
    assert!(matches!(
        err,
        fln_elab::NatDefinitionElabError::Inference(SourceInferenceError::EvaluationPrinting(
            PrintingError::NoInstance(_)
        ))
    ));
    let after_failed_print = prepared.heartbeats_consumed();
    assert!(
        after_failed_print > before_print,
        "failed printer resolution must keep and add spent work ({before_print} -> {after_failed_print})"
    );

    // Mistyped `format.width` also preserves spent elaboration work on failure.
    scope.options.insert(
        name("format.width"),
        DataValue::OfString("not-a-nat".to_owned()),
    );
    let mut prepared_bad_opt = fln_elab::source::evaluation::PreparedEvaluation::new(
        parsed.syntax(),
        Name::num(Name::anonymous(), 2),
        engine.environment(),
        admission().kernel,
        &scope,
    )
    .unwrap();
    let before_opt_fail = prepared_bad_opt.heartbeats_consumed();
    assert!(before_opt_fail > 0);
    let Err(opt_err) = prepared_bad_opt.format() else {
        panic!("expected UnsupportedOption(format.width) refusal");
    };
    assert!(matches!(
        opt_err,
        fln_elab::NatDefinitionElabError::Inference(
            SourceInferenceError::EvaluationPrinting(PrintingError::UnsupportedOption(ref opt))
        ) if opt == &name("format.width")
    ));
    assert!(prepared_bad_opt.heartbeats_consumed() >= before_opt_fail);
}

#[test]
fn acceptance_3_guard_msgs_diff_option_and_no_declaration_or_proof_leakage() {
    let engine = seeded_presentation_engine();
    let original_root = engine.logical_root(&KVMap::new());
    let source = concat!(
        "/-- error: Cannot evaluate, proofs are not computationally relevant -/\n",
        "#guard_msgs in\n",
        "#eval (rfl : 1 = 1)\n",
        "set_option guard_msgs.diff false in\n",
        "/-- error: Cannot evaluate, types are not computationally relevant -/\n",
        "#guard_msgs in\n",
        "#eval Nat\n",
        "/-- error: Unknown identifier `phantomProof` -/\n",
        "#guard_msgs in\n",
        "example : 1 = 2 := phantomProof\n",
    );
    let completed = engine
        .execute_source_commands_with_presentation(
            source.as_bytes(),
            &KVMap::new(),
            execution_limits(),
            EvaluationPresentation::Lean,
        )
        .unwrap()
        .into_complete()
        .unwrap();

    // Exact recorded guard metadata (including `guard_msgs.diff` toggle).
    let guard_places: Vec<_> = source
        .match_indices("#guard_msgs in")
        .map(|(at, _)| fln_parse::BytePos(at))
        .collect();
    assert_eq!(
        completed.guards,
        [
            SourceGuard {
                command_index: 0,
                at: guard_places[0],
                expected: "error: Cannot evaluate, proofs are not computationally relevant"
                    .to_owned(),
                spec: Default::default(),
                diff: true,
            },
            SourceGuard {
                command_index: 1,
                at: guard_places[1],
                expected: "error: Cannot evaluate, types are not computationally relevant"
                    .to_owned(),
                spec: Default::default(),
                diff: false,
            },
            SourceGuard {
                command_index: 2,
                at: guard_places[2],
                expected: "error: Unknown identifier `phantomProof`".to_owned(),
                spec: Default::default(),
                diff: true,
            },
        ]
    );

    // Every failed guarded command logged its exact error, executed nothing, and
    // left the engine environment bit-identical (zero leaked declarations or proofs).
    assert_eq!(completed.warnings.len(), 3);
    assert!(
        completed
            .warnings
            .iter()
            .all(|warning| warning.severity == SourceSeverity::Error)
    );
    assert!(completed.batch.executions.is_empty());
    assert_eq!(
        completed.batch.engine.logical_root(&KVMap::new()),
        original_root
    );

    // A guarded failing proof never confers proof acceptance for a subsequent theorem.
    let follow_up = completed.batch.engine.execute_source_commands_with_checks(
        b"theorem bogus : 1 = 2 := rfl\n",
        &KVMap::new(),
        execution_limits(),
    );
    assert!(follow_up.is_err());
}
