//! The substitution boundary. What programs answer is compared with the pinned
//! compiler by the ordinary programs of `fln-cli`.

use super::*;
use crate::source_intrinsics::words::{emptied, environment, replace};

const STACK: usize = 64 << 20;

fn word() -> Expr {
    c("UInt64")
}

fn with_words(test: impl FnOnce(&Environment) + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            if let Some(environment) = environment() {
                test(&environment);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

fn call(
    preparation: &mut Preparation<'_>,
    method: &str,
    arguments: &[Expr],
) -> Result<Option<Expr>, IngressError> {
    let head = Expr::const_(Name::str(name("UInt64"), method), Vec::new());
    preparation.word_call(&head, arguments)
}

fn mentions(source: &Expr, wanted: &str) -> bool {
    let mut constants = BTreeSet::new();
    collect_executable_constants(source, &mut constants, &mut 0, IngressLimits::default()).unwrap();
    constants
        .iter()
        .any(|label| label.to_display_string() == wanted)
}

#[test]
fn a_pinned_word_is_a_number_without_fields() {
    with_words(|environment| {
        let mut preparation = Preparation::new(environment, IngressLimits::default());
        assert_eq!(
            preparation.value_type(&word()).unwrap(),
            Some(ValueType::UInt64)
        );
        assert!(preparation.record_shape(&word()).unwrap().is_none());
        assert!(preparation.word_record_forbidden(&name("UInt64")).unwrap());
        // The structures inside it are ordinary, and so is a word of another name.
        for other in ["BitVec", "Fin", "Nat"] {
            assert!(!preparation.word_record_forbidden(&name(other)).unwrap());
        }
        let nested = Name::str(name("Mine"), "UInt64");
        assert!(!preparation.word_record_forbidden(&nested).unwrap());
    });
}

#[test]
fn every_operation_reaches_its_own_native_row() {
    with_words(|environment| {
        let mut preparation = Preparation::new(environment, IngressLimits::default());
        let number = Expr::lit(Literal::Nat(NatLit::from_u64(5)));
        let made = call(&mut preparation, "ofNat", std::slice::from_ref(&number))
            .unwrap()
            .unwrap();
        for (method, arity) in [
            ("add", 2),
            ("sub", 2),
            ("mul", 2),
            ("div", 2),
            ("mod", 2),
            ("land", 2),
            ("lor", 2),
            ("xor", 2),
            ("shiftLeft", 2),
            ("shiftRight", 2),
            ("complement", 1),
            ("neg", 1),
            ("log2", 1),
            ("toNat", 1),
        ] {
            // Also with some or all of its arguments still to come.
            for supplied in 0..=arity {
                let result = call(&mut preparation, method, &vec![made.clone(); supplied])
                    .unwrap()
                    .unwrap_or_else(|| panic!("{method} is native"));
                assert!(mentions(
                    &result,
                    &format!("_fln_runtime_word.UInt64.{method}")
                ));
            }
        }
        for (binding, _) in preparation.words.bindings.values() {
            assert_eq!(binding.effect, EffectClass::Pure);
            assert_eq!(binding.arguments.len(), binding.argument_ownership.len());
            let LeafView::Str(method) = binding.name.leaf_view() else {
                panic!("a native row has a name");
            };
            assert_eq!(binding.row, format!("extern:UInt64.{method}"));
        }
        // The bound of a number is a proof, which nobody evaluates.
        let bounded = call(
            &mut preparation,
            "ofNatLT",
            &[number, c("Nat.this_proof_does_not_exist")],
        )
        .unwrap()
        .unwrap();
        assert_eq!(bounded, made);
        assert_eq!(
            call(&mut preparation, "decLt", &[made.clone(), made]).unwrap(),
            None,
            "a decision has a constructor around its answer"
        );
        for decision in ["decEq", "decLt", "decLe"] {
            let requested = Name::str(name("UInt64"), decision);
            let target = preparation
                .native_natural_decision_target(&requested)
                .unwrap()
                .expect("a pinned comparison is native");
            assert_eq!(
                preparation
                    .native_natural_decision_target(&requested)
                    .unwrap(),
                Some(target.clone())
            );
            let adapter = preparation.specialized_definition(&target).unwrap();
            assert!(mentions(
                &adapter.value,
                &format!("_fln_runtime_word.UInt64.{decision}")
            ));
        }
    });
}

#[test]
fn a_changed_operation_keeps_its_body_and_a_changed_word_its_fields() {
    with_words(|environment| {
        let attributes = |changed: Environment| {
            // `replace` copies declarations only.
            crate::source_intrinsics::words::registered(&changed, None)
        };
        let changed = attributes(replace(environment, "UInt64.add", emptied));
        let mut preparation = Preparation::new(&changed, IngressLimits::default());
        let value = c("somewhere");
        let pair = [value.clone(), value.clone()];
        assert_eq!(call(&mut preparation, "add", &pair), Ok(None));
        assert!(call(&mut preparation, "sub", &pair).unwrap().is_some());

        let changed = attributes(replace(environment, "UInt64.ofBitVec", |info| {
            let ConstantInfo::Ctor(mut constructor) = info else {
                panic!("a constructor");
            };
            constructor.base.type_ = function(&[c("Nat")], word());
            ConstantInfo::Ctor(constructor)
        }));
        let mut preparation = Preparation::new(&changed, IngressLimits::default());
        assert!(!preparation.word_record_forbidden(&name("UInt64")).unwrap());
        assert_eq!(call(&mut preparation, "sub", &pair), Ok(None));
        assert_eq!(
            preparation.native_natural_decision_target(&name("UInt64.decEq")),
            Ok(None)
        );
    });
}

#[test]
fn a_word_and_its_bits_convert_both_ways_once() {
    with_words(|environment| {
        let mut preparation = Preparation::new(environment, IngressLimits::default());
        let source = c("the_only_mention");
        let occurrences = |mut pending: Vec<Expr>| {
            let mut count = 0;
            while let Some(expression) = pending.pop() {
                match expression.node() {
                    ExprNode::Const { .. } if expression == source => count += 1,
                    ExprNode::App { f, a } => pending.extend([f.clone(), a.clone()]),
                    ExprNode::Proj { expr, .. } => pending.push(expr.clone()),
                    _ => {}
                }
            }
            count
        };
        for method in ["ofBitVec", "toBitVec"] {
            let converted = call(&mut preparation, method, std::slice::from_ref(&source))
                .unwrap()
                .unwrap();
            assert_eq!(occurrences(vec![converted]), 1, "{method}");
            assert!(call(&mut preparation, method, &[]).unwrap().is_some());
        }
        assert!(
            preparation
                .word_projection_factory(&name("UInt64"), 0)
                .unwrap()
                .is_some()
        );
        assert!(
            preparation
                .word_projection_factory(&name("UInt64"), 1)
                .is_err()
        );
        assert_eq!(
            preparation.word_projection_factory(&name("BitVec"), 0),
            Ok(None)
        );
    });
}
