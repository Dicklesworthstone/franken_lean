//! A quoted repetition can forward its raw carrier and append fixed syntax.
use super::*;
use crate::imported_ir::IrExecutionLimits;
use crate::imported_macros::{MacroLimits, MacroResult};
use fln_syntax::source::{BytePos, ByteSpan, SourceInfo, SourceText};
use fln_syntax::tree::{Preresolved, Syntax};

const PROVIDER: &str = r#"module
prelude
public import Init.Notation
public meta import Init.Notation
public section
namespace Exported
syntax (name := tailManyRead) "tailManyRead![" term:max* "]" : term
macro_rules
  | `(tailManyRead![$a $b $c]) => `(Nat.add (Nat.add $a $b) $c)
  | `(tailManyRead![$a $b]) => `(Nat.add $a $b)
  | `(tailManyRead![$a]) => `($a)
  | `(tailManyRead![$_rest*]) => `(7)
syntax (name := tailSepRead) "tailSepRead![" term,* "]" : term
macro_rules
  | `(tailSepRead![$a, $b, $c]) => `(Nat.add (Nat.add $a $b) $c)
  | `(tailSepRead![$a, $b]) => `(Nat.add $a $b)
  | `(tailSepRead![$a]) => `($a)
  | `(tailSepRead![$_rest,*]) => `(7)
syntax (name := tailSemiRead) "tailSemiRead![" sepBy(term:max, ";") "]" : term
macro_rules
  | `(tailSemiRead![$a; $b; $c]) => `(Nat.add (Nat.add $a $b) $c)
  | `(tailSemiRead![$a; $b]) => `(Nat.add $a $b)
  | `(tailSemiRead![$a]) => `($a)
  | `(tailSemiRead![$_rest;*]) => `(7)
macro (name := tailMany) "tailMany![" xs:term:max* "]" : term => `(tailManyRead![$xs* 9])
syntax (name := tailSep) "tailSep![" term,* "]" : term
macro_rules | `(tailSep![$xs,*]) => `(tailSepRead![$xs,*, 9])
syntax (name := tailSemi) "tailSemi![" sepBy(term:max, ";") "]" : term
macro_rules | `(tailSemi![$xs;*]) => `(tailSemiRead![$xs;*; 9])
macro (name := tailScalar) "tailScalar! " last:term:max "[" xs:term:max* "]" : term => `(tailManyRead![$xs* $last])
macro (name := tailHygiene) "tailHygiene![" xs:term:max* "]" : term => `(let x := 99; tailManyRead![$xs* x])
macro (name := tailShared) "tailShared![" xs:term:max* "]" : term => `(Nat.add (tailManyRead![$xs* 9]) (tailManyRead![$xs*]))
syntax (name := tailNested) "tailNested! " term:max : term
macro_rules
  | `(tailNested! (tailSep![$xs,*])) => `(tailSepRead![$xs,*, 9])
  | `(tailNested! $_other) => `(99)
end Exported
"#;

const CONSUMER: &str = r#"module
prelude
public import Exported
public section
theorem tailManyEmpty : Eq (tailMany![]) 9 := Eq.refl 9
theorem tailManyOne : Eq (tailMany![4]) 13 := Eq.refl 13
theorem tailManyTwo : Eq (tailMany![4 2]) 15 := Eq.refl 15
theorem tailSepEmpty : Eq (tailSep![]) 7 := Eq.refl 7
theorem tailSepOne : Eq (tailSep![4]) 13 := Eq.refl 13
theorem tailSepTwo : Eq (tailSep![4, 2]) 15 := Eq.refl 15
theorem tailSemiEmpty : Eq (tailSemi![]) 7 := Eq.refl 7
theorem tailSemiTwo : Eq (tailSemi![4; 2]) 15 := Eq.refl 15
theorem tailScalarEmpty : Eq (tailScalar! 3 []) 3 := Eq.refl 3
theorem tailScalarTwo : Eq (tailScalar! 3 [4 2]) 9 := Eq.refl 9
theorem tailCaller (x : Nat) : Eq (tailHygiene![x]) (Nat.add x 99) := Eq.refl (Nat.add x 99)
theorem tailSharedResult : Eq (tailShared![4 2]) 21 := Eq.refl 21
theorem tailNestedWorks : Eq (tailNested! (tailSep![4, 2])) 15 := Eq.refl 15
theorem tailNestedFallback : Eq (tailNested! 3) 99 := Eq.refl 99
"#;

const KINDS: &[&str] = &[
    "tailManyRead",
    "tailSepRead",
    "tailSemiRead",
    "tailMany",
    "tailSep",
    "tailSemi",
    "tailScalar",
    "tailHygiene",
    "tailShared",
    "tailNested",
];

fn status<T, E: std::fmt::Debug>(outcome: &crate::Outcome<Result<T, E>>) -> String {
    match outcome {
        crate::Outcome::Complete(Ok(_)) => "complete success".to_owned(),
        crate::Outcome::Complete(Err(error)) => format!("refused: {error:?}"),
        crate::Outcome::Inconclusive(reason) => format!("inconclusive: {reason:?}"),
        crate::Outcome::InternalFault(reason) => format!("internal fault: {reason:?}"),
    }
}

// Execute the emitted owners directly as well as through a source consumer.
// This exposes cases ordinary parser input cannot create: raw malformed
// separators, arbitrary carrier kinds, missing slots, and non-node captures.
fn check_raw_tails(code: &IrModule) {
    let partition = partition();
    let owners = code.decls.iter().map(|decl| decl.name().clone()).collect();
    let source = SourceText::from_utf8(b"tail! x").unwrap();
    let caller_info = SourceInfo::Synthetic {
        pos: BytePos(6),
        end_pos: BytePos(7),
        canonical: true,
    };
    let caller = Syntax::Ident {
        info: caller_info,
        raw_val: ByteSpan::new(BytePos(6), BytePos(7)).unwrap().into(),
        val: fln_syntax::hygiene::add_macro_scope(&name("Caller"), &name("x"), 37).unwrap(),
        preresolved: vec![Preresolved::Decl {
            name: name("Caller.original"),
            fields: Vec::new(),
        }],
    };
    let raw = vec![
        caller.clone(),
        Syntax::atom(caller_info, "not-a-separator"),
        Syntax::Missing,
    ];
    let payloads = [
        Syntax::node(name("null"), Vec::new()),
        Syntax::node(name("null"), vec![caller.clone()]),
        Syntax::node(name("null"), raw.clone()),
        Syntax::node(
            name("null"),
            vec![caller.clone(), Syntax::atom(caller_info, ",")],
        ),
        Syntax::node(name("Other.carrier"), raw),
        Syntax::Missing,
        Syntax::atom(SourceInfo::None, "null"),
        caller,
    ];
    let context = MacroContext {
        quotation_context: name("FixedTailConsumer"),
        current_macro_scope: 41,
        current_recursion_depth: 2,
        max_recursion_depth: 128,
    };
    let state = MacroState {
        macro_scope: 103,
        trace_messages: vec![(name("trace.kept"), "retained".into())],
        expanded_macro_declarations: vec![name("Previous.macro")],
    };
    let info = SourceInfo::Synthetic {
        pos: BytePos(0),
        end_pos: BytePos(7),
        canonical: false,
    };
    for (kind, separator) in [
        ("tailMany", None),
        ("tailSep", Some(",")),
        ("tailSemi", Some(";")),
    ] {
        let compiled = crate::imported_macros::compile(
            std::slice::from_ref(code),
            &owner(kind),
            &partition,
            &owners,
            IrExecutionLimits::default(),
        )
        .unwrap();
        let mut tail = Vec::new();
        if let Some(separator) = separator {
            tail.push(Syntax::atom(info, separator));
        }
        tail.push(Syntax::Node {
            info,
            kind: name("num"),
            args: vec![Syntax::atom(info, "9")],
        });
        for payload in payloads.iter().map(Some).chain([None]) {
            let input = Syntax::Node {
                info: SourceInfo::Synthetic {
                    pos: BytePos(0),
                    end_pos: BytePos(7),
                    canonical: true,
                },
                kind: name(&format!("Exported.{kind}")),
                args: payload
                    .map_or_else(Vec::new, |payload| vec![Syntax::Missing, payload.clone()]),
            };
            let report = compiled.execute(
                &input,
                &source,
                &context,
                &state,
                MacroLimits::default(),
                None,
            );
            let crate::Outcome::Complete(Ok(MacroResult::Expanded {
                syntax,
                state: actual,
            })) = &report.outcome
            else {
                panic!("raw fixed tail {kind}: {}", status(&report.outcome))
            };
            assert_eq!(actual, &state);
            let Syntax::Node { args, .. } = syntax else {
                panic!("quoted target node")
            };
            let mut expected = match payload {
                Some(Syntax::Node { args, .. }) => args.clone(),
                _ => Vec::new(),
            };
            expected.extend(tail.iter().cloned());
            assert_eq!(
                args[1],
                Syntax::Node {
                    info,
                    kind: name("null"),
                    args: expected
                },
                "{kind}: {payload:?}"
            );
        }
    }
}

#[test]
fn fixed_tail_sequences_execute_after_physical_reimport_and_in_the_pin() {
    if notation_fixture().is_none() {
        return;
    }
    std::thread::Builder::new().stack_size(STACK).spawn(|| {
        let (artifact, ir, code) = build_source(PROVIDER);
        let expected: Vec<_> = KINDS.iter().map(|kind| MacroEntry {
            key: name(&format!("Exported.{kind}")), declaration: owner(kind), scope: None,
        }).collect();
        let companions = artifact.companions.as_ref().unwrap();
        for bytes in [&artifact.bytes, &companions.server, &companions.private] {
            let blocks = OleanView::parse(bytes).unwrap().extension_payloads(OleanWalkBudget::default(), 32 << 20).unwrap();
            assert_eq!(source_extensions::macros::decode(&blocks, Default::default()).unwrap(), expected);
            let metadata = source_extensions::decode(&blocks, Default::default()).unwrap();
            let embedded = fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap();
            for row in &expected {
                assert!(metadata.meta.contains(&row.declaration));
                assert!(embedded.decls.iter().any(|decl| decl.name() == &row.declaration));
            }
        }
        check_raw_tails(&code);
        let refused = "module\nprelude\npublic import Exported\npublic section\ntheorem wrongTail : Eq (tailSep![]) 9 := Eq.refl 9\n";
        if let Some(lean) = reference() {
            let directory = reference_directory();
            write_artifact(&directory, &artifact, &ir);
            std::fs::write(directory.join("NativeFixedTailProvider.lean"), PROVIDER).unwrap();
            run(&lean, &directory, "NativeFixedTailProvider.lean", true);
            std::fs::write(directory.join("FixedTailConsumer.lean"), CONSUMER).unwrap();
            run(&lean, &directory, "FixedTailConsumer.lean", true);
            std::fs::write(directory.join("RefusedFixedTail.lean"), refused).unwrap();
            run(&lean, &directory, "RefusedFixedTail.lean", false);
        }
        let mut imported = load(&[&artifact], &name("Exported"));
        imported.enable_imported_syntax(&[name("Exported")], ParserRegistryLimits::default()).unwrap();
        let before = imported.engine.logical_root(&KVMap::new());
        let consumer = name("FixedTailConsumer");
        let evaluation = format!("{CONSUMER}\n#eval (tailMany![])\n#eval (tailMany![4])\n#eval (tailMany![4 2])\n#eval (tailSep![])\n#eval (tailSep![4])\n#eval (tailSep![4, 2])\n#eval (tailSemi![])\n#eval (tailSemi![4; 2])\n#eval (tailScalar! 3 [])\n#eval (tailScalar! 3 [4 2])\n#eval (tailHygiene![4])\n#eval (tailShared![4 2])\n#eval (tailNested! (tailSep![4, 2]))\n#eval (tailNested! 3)\n");
        let executed = imported.execute_source_modules_with_deferred_imported_macros(
            &[SourceModuleInput { name: &consumer, source: evaluation.as_bytes() }], &consumer, &KVMap::new(),
            SourceProgramLimits::new(EngineExecutionLimits::new(Budget::for_stack_bytes(STACK))),
            macro_inputs(&code), None, EvaluationPresentation::Raw,
        );
        assert!(executed.states.is_some(), "fixed-tail execution after {} attempts: {}", executed.attempts.len(), status(&executed.outcome));
        assert!(executed.completed_vm_usage.steps > 0);
        assert!(executed.attempts.iter().all(|attempt| attempt.vm_usage.is_some()));
        assert_eq!(executed.attempts.iter().map(|attempt| attempt.declaration.clone()).collect::<BTreeSet<_>>(), KINDS.iter().map(|kind| owner(kind)).collect());
        let executed = executed.outcome.into_complete().unwrap().unwrap();
        let batch = &executed.modules.last().unwrap().commands.batch;
        for theorem in ["tailManyEmpty", "tailManyOne", "tailManyTwo", "tailSepEmpty", "tailSepOne", "tailSepTwo", "tailSemiEmpty", "tailSemiTwo", "tailScalarEmpty", "tailScalarTwo", "tailCaller", "tailSharedResult", "tailNestedWorks", "tailNestedFallback"] {
            assert!(matches!(batch.engine.environment().find(&name(theorem)), Some(ConstantInfo::Thm(_))));
        }
        assert_eq!(batch.source_evaluation_indices.iter().map(|index| crate::closed_vm_value(&batch.executions[*index].exit).unwrap()).collect::<Vec<_>>(), [9, 13, 15, 7, 13, 15, 7, 15, 3, 9, 103, 21, 15, 99].map(|value| Some(crate::ClosedVmValue::Scalar(value))));
        let rejected = imported.check_source_modules_with_deferred_imported_macros(
            &[SourceModuleInput { name: &consumer, source: refused.as_bytes() }], &consumer, &KVMap::new(), limits(), macro_inputs(&code), None,
        );
        assert!(rejected.states.is_none(), "incorrect empty-separator normalization: {}", status(&rejected.outcome));
        assert!(rejected.outcome.into_complete().unwrap().is_err());
        let mut exhausted = macro_inputs(&code);
        exhausted.limits.dispatch.execution.vm.max_steps = 0;
        let stopped = imported.check_source_modules_with_deferred_imported_macros(
            &[SourceModuleInput { name: &consumer, source: CONSUMER.as_bytes() }], &consumer, &KVMap::new(), limits(), exhausted, None,
        );
        assert!(stopped.states.is_none());
        assert!(matches!(stopped.outcome, crate::Outcome::Inconclusive(_)), "{}", status(&stopped.outcome));
        assert_eq!(imported.engine.logical_root(&KVMap::new()), before);
    }).unwrap().join().unwrap();
}
