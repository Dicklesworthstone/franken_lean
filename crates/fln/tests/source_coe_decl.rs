//! Owned coercion-declaration tags follow checked source admission.
#![forbid(unsafe_code)]

use fln::{Budget, ConstantInfo, Engine, EngineAdmissionLimits, KVMap, Name, SourceCheckLimits};
use fln_core::expr::ExprNode;
use fln_elab::coe_decl;
use std::collections::BTreeSet;

fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn limits() -> SourceCheckLimits {
    SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(2 << 20)))
}

fn checked(base: &Engine, source: &str) -> Engine {
    base.check_source_files(&[source.as_bytes()], &KVMap::new(), limits())
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .expect("both checkers admit the declarations before their tags")
        .engine
}

fn refused(base: &Engine, source: &str) -> String {
    let root = base.logical_root(&KVMap::new());
    let tags = coe_decl::read(base.environment()).unwrap();
    let error = base
        .check_source_files(&[source.as_bytes()], &KVMap::new(), limits())
        .expect_err("invalid tag registration must be refused");
    assert_eq!(base.logical_root(&KVMap::new()), root);
    assert_eq!(coe_decl::read(base.environment()).unwrap(), tags);
    error.to_string()
}

#[test]
fn inline_and_standalone_tags_preserve_owned_constants_and_coercion_projections() {
    let base = Engine::builder().build_empty();
    let root = base.logical_root(&KVMap::new());
    let result = checked(
        &base,
        r#"
@[coe_decl] axiom A : Type
axiom a : A
@[coe_decl] def identity (x : A) : A := x
@[coe_decl] theorem evidence (P : Prop) (h : P) : P := h
@[coe_decl] inductive Token where | mk
class Coe (α : Sort u) (β : Sort v) where
  coe : α → β
attribute [coe_decl] Coe.coe
attribute [coe_decl] identity a Token.mk
attribute [coe_decl] Coe.coe identity
"#,
    );
    let expected: BTreeSet<_> = [
        "A", "a", "identity", "evidence", "Token", "Token.mk", "Coe.coe",
    ]
    .into_iter()
    .map(name)
    .collect();
    assert_eq!(coe_decl::read(result.environment()).unwrap(), expected);
    assert_eq!(
        result
            .environment()
            .extension(&coe_decl::journal_name())
            .unwrap()
            .len(),
        expected.len(),
        "repeated attributes do not append duplicate tag rows"
    );
    assert!(!coe_decl::has_tag(result.environment(), &name("Coe")).unwrap());
    assert!(!coe_decl::has_tag(result.environment(), &name("Token.rec")).unwrap());
    assert_eq!(base.logical_root(&KVMap::new()), root);
    assert!(coe_decl::read(base.environment()).unwrap().is_empty());
}

#[test]
fn imported_targets_cannot_be_retagged_even_in_a_mixed_command() {
    let base = checked(&Engine::builder().build_empty(), "axiom Imported : Type");
    for source in [
        "attribute [coe_decl] Imported",
        "axiom Fresh : Type\nattribute [coe_decl] Fresh Imported",
    ] {
        let error = refused(&base, source);
        assert!(error.contains("imported declarations"), "{error}");
    }
}

#[test]
fn malformed_scoped_erased_and_unchecked_registrations_do_not_publish_tags() {
    let base = Engine::builder().build_empty();
    for source in [
        "axiom A : Type\nattribute [local coe_decl] A",
        "axiom A : Type\nattribute [scoped coe_decl] A",
        "axiom A : Type\nattribute [coe_decl 10] A",
        "axiom A : Type\nattribute [coe_decl extra] A",
        "axiom A : Type\nattribute [-coe_decl] A",
        "attribute [coe_decl] Missing",
        "@[local coe_decl] axiom A : Type",
        "@[coe_decl 10] axiom A : Type",
        "@[coe_decl] theorem wrong (P Q : Prop) (h : P) : Q := h",
    ] {
        refused(&base, source);
    }
}

#[test]
fn tagged_source_bridges_expand_without_unfolding_the_untagged_conversion() {
    let base = Engine::with_coercion_seed(limits().admission)
        .unwrap()
        .into_complete()
        .unwrap();
    for tagged in [false, true] {
        let attribute = if tagged { "@[coe_decl] " } else { "" };
        let source = format!(
            "structure Wrapped where\n  val : Nat\nabbrev conversion (x : Wrapped) : Nat := x.val\n{attribute}abbrev User.bridge (x : Wrapped) : Nat := conversion x\ninstance wrappedToNat : Coe Wrapped Nat := Coe.mk User.bridge\ndef use (x : Wrapped) : Nat := x"
        );
        let result = checked(&base, &source);
        let Some(ConstantInfo::Defn(definition)) = result.environment().find(&name("use")) else {
            panic!("the coerced declaration was not admitted");
        };
        let mut constants = BTreeSet::new();
        let mut pending = vec![&definition.value];
        while let Some(term) = pending.pop() {
            match term.node() {
                ExprNode::Const { name, .. } => {
                    constants.insert(name.clone());
                }
                ExprNode::App { f, a } => pending.extend([f, a]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => pending.extend([binder_type, body]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => pending.extend([type_, value, body]),
                ExprNode::Proj { expr, .. } | ExprNode::MData { expr, .. } => pending.push(expr),
                _ => {}
            }
        }
        assert_eq!(
            constants.contains(&name("User.bridge")),
            !tagged,
            "{constants:?}"
        );
        assert_eq!(
            constants.contains(&name("conversion")),
            tagged,
            "{constants:?}"
        );
        for projection in ["Coe.coe", "CoeT.coe", "CoeTC.coe", "CoeHTCT.coe"] {
            assert!(!constants.contains(&name(projection)), "{constants:?}");
        }
    }
}
