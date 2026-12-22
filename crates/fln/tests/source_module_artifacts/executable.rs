//! Executable metadata crosses source/artifact boundaries without changing logic.
#![cfg(test)]
#![forbid(unsafe_code)]
use super::*;
use fln_elab::externs::{ExternEntry, ExternTable};
use fln_elab::implemented_by::ImplementedByTable;

const META_MARKERS: &str = "module\nprelude\npublic section
/-- Category tokens. -/
meta structure Token
namespace Token
/-- One category. -/
meta def first : Token := {}
meta def second : Token := Token.mk
end Token
";

#[test]
fn meta_markers_tag_the_generated_index_without_compiling_it() {
    // PUnit enables casesOn generation, then Nat enables the index.
    let base = "module\nprelude\npublic section
axiom lcAny : Type
axiom lcErased : Type
set_option bootstrap.inductiveCheckResultingUniverse false in
inductive PUnit.{u} : Sort u where | unit : PUnit
set_option genCtorIdx false in
inductive Nat where | zero | succ (n : Nat)";
    let main = "module\nprelude\npublic import Base\npublic section\nmeta structure Badge\nmeta def token : Badge := Badge.mk";
    let mut built = compiled(&[("Base", base), ("Main", main)]);
    let artifact = &mut built.artifacts[1];
    let ir = artifact
        .compile_ir(executable_ir_limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let tags = metadata(&artifact.bytes).meta;
    assert!(tags.contains(&name("Badge.ctorIdx")), "{tags:?}");
    let module = decode_executable_ir(&ir.bytes);
    assert_eq!(module.decls.len(), 1);
    assert_eq!(module.decls[0].name(), &name("token"));
}

#[test]
fn meta_markers_restrict_runtime_uses_without_reexporting_imports() {
    use fln::source_check::modules::SourceModuleIrError;

    for value in ["Token.first", "Token.mk"] {
        let client = format!(
            "module\nprelude\npublic import Base\npublic section\ndef leak : Token := {value}"
        );
        let mut built = compiled(&[("Base", META_MARKERS), ("Main", &client)]);
        let main = &mut built.artifacts[1];
        assert!(metadata(&main.bytes).meta.is_empty());
        let error = main.compile_ir(executable_ir_limits()).unwrap_err();
        assert!(
            matches!(&error, SourceModuleIrError::Compile { declaration, error, .. }
            if declaration == &name("leak") && matches!(error.as_ref(),
                fln::ir::DefinitionCompileError::Ir(fln::ir::CompileError::Unsupported {
                    what: "runtime definition depends on compile-time parser data",
                })
            )),
            "{error:?}"
        );
    }
}

#[test]
fn meta_markers_require_checked_nullary_constructor_values() {
    for unsupported in [
        "meta structure Box where\n  value : Type",
        "meta structure Box (A : Type)",
        "structure Box\naxiom other : Box\nmeta def value : Box := other",
        "structure Box\nmeta def identity (x : Box) : Box := x",
    ] {
        let source = format!("module\nprelude\npublic section\n{unsupported}");
        let error = build(
            &Engine::builder().build_empty(),
            &[("Main", &source)],
            OleanWriteBudget::default(),
        )
        .unwrap_err();
        assert!(
            matches!(error, SourceModuleBuildError::Check(_)),
            "{error:?}"
        );
    }
}

#[test]
fn meta_markers_export_phase_tags_and_only_the_checked_values_as_code() {
    use std::collections::BTreeSet;
    let mut built = compiled(&[("Main", META_MARKERS)]);
    let artifact = &mut built.artifacts[0];
    let ir = artifact
        .compile_ir(executable_ir_limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let values = BTreeSet::from([name("Token.first"), name("Token.second")]);
    let mut tags = values.clone();
    tags.extend([name("Token"), name("Token.mk")]);
    let parts = artifact.companions.as_ref().unwrap();
    let regions = [
        artifact.bytes.as_slice(),
        parts.server.as_slice(),
        parts.private.as_slice(),
    ];
    for (index, region) in regions.iter().enumerate() {
        let view = fln_olean::region::OleanView::parse_with_dependencies(region, &regions[..index])
            .unwrap();
        let blocks = view
            .extension_payloads(Default::default(), 4 << 20)
            .unwrap();
        let rows = source_extensions::decode(&blocks, Default::default()).unwrap();
        assert_eq!(rows.meta.len(), tags.len());
        assert_eq!(rows.meta.into_iter().collect::<BTreeSet<_>>(), tags);
        if index == 2 {
            assert_eq!(rows.decl_meta.into_iter().collect::<BTreeSet<_>>(), values);
        } else {
            assert!(rows.decl_meta.is_empty());
        }
    }
    for bytes in [&artifact.bytes, &ir.bytes] {
        let module = decode_executable_ir(bytes);
        assert_eq!(module.decls.len(), 2);
        use fln_olean::ir::{IrDecl, IrExpr, IrStmt, IrType};
        for decl in &module.decls {
            assert!(
                matches!(decl, IrDecl::Function { params, result: IrType::Tagged, body, .. }
                if params.is_empty() && matches!(body.stmts.as_slice(),
                    [IrStmt::VDecl { ty: IrType::Tagged, expr: IrExpr::Ctor { info, args }, .. }]
                    if info.name == name("Token.mk") && args.is_empty()
                ))
            );
        }
        assert_eq!(
            module
                .decls
                .iter()
                .map(|d| d.name().clone())
                .collect::<BTreeSet<_>>(),
            values
        );
    }
}

const BASE: &str = r##"prelude
import Init.Prelude
def right.{v} (A : Sort v) (x y : A) : A := y
@[implemented_by right] def logical.{u} (A : Sort u) (x y : A) : A := x
@[extern c inline "#1" cpp "foreign_λ"] axiom foreign.{u} : (A : Sort u) -> A -> A
"##;

const MAIN: &str = r#"prelude
import Left
import Right
def left.{u} (A : Sort u) (x y : A) : A := x
@[implemented_by right, implemented_by left] def final.{v} (A : Sort v) (x y : A) : A := y
@[extern "old", extern "last"] axiom last.{u} : (A : Sort u) -> A -> A
@[extern] axiom adhoc.{u} : (A : Sort u) -> A -> A
"#;

const UNBOX_BASE: &str = r#"prelude
import Init.Prelude
namespace Boxing
structure Prod (A : Type) (B : Type) where
  /-- The constructor spelling used by Init.Prelude. -/
  mk ::
  fst : A
  snd : B
attribute [unbox] Prod Prod
@[unbox] structure Inline (A : Type) where
  value : A
@[unbox] inductive Choice (A : Type) where
  | none
  | some (value : A)
structure Untagged (A : Type) where
  value : A
end Boxing
"#;

const ANONYMOUS_CONSTRUCTOR_BASE: &str = r#"prelude
import Init.Prelude
namespace Tagging
@[pp_using_anonymous_constructor] structure Pair (A : Type) where
  first : A
  second : A
@[pp_using_anonymous_constructor] structure Nested (A : Type) where
  pair : Pair A
  last : A
@[pp_using_anonymous_constructor] structure Empty where
@[pp_using_anonymous_constructor] inductive Atom where | mk
@[pp_using_anonymous_constructor] inductive Phantom (A : Type) where | mk
@[pp_using_anonymous_constructor] inductive Recursive where | stop | next (tail : Recursive)
structure Plain (A : Type) where
  value : A
attribute [pp_using_anonymous_constructor] Plain.mk
@[pp_using_anonymous_constructor] def identity (A : Type) (x : A) : A := x
@[pp_using_anonymous_constructor] axiom arbitrary : Type
attribute [pp_using_anonymous_constructor] Pair Pair identity
@[pp_nodot] def Plain.read {A : Type} (p : Plain A) : A := p.value
attribute [pp_nodot] identity identity
end Tagging
"#;

#[test]
fn coercion_functions_survive_metadata_only_modules_and_diamond_imports() {
    use fln_elab::delaborator_tags::{CoeFnInfo, CoeFnKind, DelaboratorTags};

    let built = compiled(&[
        COMPILER_PRELUDE,
        ("Main", "prelude\nimport Left\nimport Right"),
        (
            "Left",
            "prelude\nimport Base\nattribute [coe] Coercion.later",
        ),
        (
            "Right",
            "prelude\nimport Base\nattribute [coe] Coercion.later",
        ),
        (
            "Base",
            r#"prelude
import Init.Prelude
namespace Coercion
inductive A where | mk
def a : A := A.mk
@[coe] def custom (x : A) : A := x
@[coe] def generic {X : Type} (x : X) : X := x
@[coe] def toFunction (x : A) : A -> A := fun y => y
def later (x : A) : A := x
def ordinary (x : A) : A := x
end Coercion
"#,
        ),
    ]);
    let before = DelaboratorTags::read(built.checked.checked.engine.environment()).unwrap();
    for (target, num_args, coercee) in [
        ("Coercion.custom", 1, 0),
        ("Coercion.generic", 2, 1),
        ("Coercion.toFunction", 1, 0),
        ("Coercion.later", 1, 0),
    ] {
        assert_eq!(
            before.coercion(&name(target)),
            Some(&CoeFnInfo {
                num_args,
                coercee,
                kind: CoeFnKind::Coe,
            })
        );
    }
    assert!(before.coercion(&name("Coercion.ordinary")).is_none());
    let receipt = imported(&built);
    assert_eq!(
        before,
        DelaboratorTags::read(receipt.engine.environment()).unwrap()
    );
    let constant = |text| fln::Expr::const_(name(text), Vec::new());
    let value = constant("Coercion.a");
    for environment in [
        built.checked.checked.engine.environment(),
        receipt.engine.environment(),
    ] {
        let mut printer = fln::pretty::Printer::new(environment);
        for (function, args, expected) in [
            ("Coercion.custom", vec![value.clone()], "↑Coercion.a"),
            ("Coercion.later", vec![value.clone()], "↑Coercion.a"),
            (
                "Coercion.generic",
                vec![constant("Coercion.A"), value.clone()],
                "↑Coercion.a",
            ),
            (
                "Coercion.toFunction",
                vec![value.clone(), value.clone()],
                "↑Coercion.a Coercion.a",
            ),
            (
                "Coercion.ordinary",
                vec![value.clone()],
                "Coercion.ordinary Coercion.a",
            ),
        ] {
            let application = args.into_iter().fold(constant(function), fln::Expr::app);
            assert_eq!(printer.expr(&application, 0).unwrap(), expected);
        }
    }
    aliases::reference_import_stdout(
        &library_only(built),
        r#"prelude
import Lean
import Main
run_cmd do
  for decl in [`Coercion.custom, `Coercion.toFunction, `Coercion.later] do
    let some info ← Lean.Elab.Command.liftCoreM (Lean.Meta.getCoeFnInfo? decl)
      | throwError "missing coercion registration: {decl}"
    unless info.numArgs == 1 && info.coercee == 0 && info.type == .coe do
      throwError "incorrect coercion registration: {decl}"
  let some info ← Lean.Elab.Command.liftCoreM (Lean.Meta.getCoeFnInfo? `Coercion.generic)
    | throwError "missing generic coercion registration"
  unless info.numArgs == 2 && info.coercee == 1 && info.type == .coe do
    throwError "incorrect generic coercion registration"
#check Coercion.custom Coercion.a
#check Coercion.later Coercion.a
#check Coercion.generic Coercion.a
#check Coercion.toFunction Coercion.a Coercion.a
#check Coercion.ordinary Coercion.a
"#,
        true,
        Some(
            "↑Coercion.a : Coercion.A\n↑Coercion.a : Coercion.A\n↑Coercion.a : Coercion.A\n↑Coercion.a Coercion.a : Coercion.A\nCoercion.ordinary Coercion.a : Coercion.A\n",
        ),
    );
}

#[test]
fn pre_notation_coe_attribute_registers_coercion() {
    use fln_elab::delaborator_tags::{CoeFnInfo, CoeFnKind, DelaboratorTags};

    // Mirrors `Init/Data/Cast.lean`: a `module` + `prelude` file with imports that do not
    // include `Init.Notation`, so `fln-parse` reads `@[coe]` as `Attr.simple("coe", [])`.
    let built = compiled(&[
        (
            "Main",
            r#"module
prelude
public import Init.Prelude
public section
class CastBox (R : Type) where
  protected castBox : Nat → R
@[coe, expose, reducible, match_pattern, inherit_doc CastBox]
protected def Nat.castVal {R : Type} [CastBox R] : Nat → R :=
  CastBox.castBox
"#,
        ),
        (
            "Init.Prelude",
            r#"module
prelude
public section
axiom lcAny : Type
axiom lcErased : Type
inductive Nat where
  | zero
  | succ (n : Nat)
"#,
        ),
    ]);
    let tags = DelaboratorTags::read(built.checked.checked.engine.environment()).unwrap();
    assert_eq!(
        tags.coercion(&name("Nat.castVal")),
        Some(&CoeFnInfo {
            num_args: 3,
            coercee: 2,
            kind: CoeFnKind::Coe,
        })
    );
}

#[test]
fn anonymous_constructor_tags_survive_owned_artifacts_and_diamond_imports() {
    let built = compiled(&[
        COMPILER_PRELUDE,
        ("Main", "prelude\nimport Left\nimport Right"),
        ("Left", "prelude\nimport Base"),
        ("Right", "prelude\nimport Base"),
        ("Base", ANONYMOUS_CONSTRUCTOR_BASE),
    ]);
    let before = fln_elab::delaborator_tags::DelaboratorTags::read(
        built.checked.checked.engine.environment(),
    )
    .unwrap();
    for target in [
        "Pair",
        "Nested",
        "Empty",
        "Atom",
        "Phantom",
        "Recursive",
        "Plain.mk",
        "identity",
        "arbitrary",
    ] {
        assert!(before.anonymous_constructor(&name(&format!("Tagging.{target}"))));
    }
    assert!(!before.anonymous_constructor(&name("Tagging.Plain")));
    assert!(before.nodot(&name("Tagging.Plain.read")));
    assert!(before.nodot(&name("Tagging.identity")));
    assert!(!before.nodot(&name("Tagging.Pair")));
    assert_eq!(
        built
            .artifacts
            .iter()
            .map(|artifact| metadata(&artifact.bytes).pp_nodot.len())
            .collect::<Vec<_>>(),
        [0, 2, 0, 0, 0]
    );
    assert_eq!(
        built
            .artifacts
            .iter()
            .map(|artifact| metadata(&artifact.bytes).pp_anonymous_constructor.len())
            .collect::<Vec<_>>(),
        [0, 9, 0, 0, 0]
    );
    let receipt = imported(&built);
    let after =
        fln_elab::delaborator_tags::DelaboratorTags::read(receipt.engine.environment()).unwrap();
    assert_eq!(before, after);
    assert_eq!(
        receipt
            .modules
            .iter()
            .map(|report| report.pp_anonymous_constructor)
            .collect::<Vec<_>>(),
        [0, 9, 0, 0, 0]
    );
    // Both nullary paths use the admitted structure table after physical import.
    let mut printer = fln::pretty::Printer::new(receipt.engine.environment());
    for (constructor, expected) in [
        ("Tagging.Empty.mk", "⟨⟩"),
        ("Tagging.Atom.mk", "Tagging.Atom.mk"),
    ] {
        assert_eq!(
            printer
                .expr(&fln::Expr::const_(name(constructor), Vec::new()), 0)
                .unwrap(),
            expected
        );
    }
    aliases::reference_import_stdout(
        &library_only(built),
        r#"prelude
import Lean
import Main
run_cmd do
  let env ← Lean.getEnv
  for decl in [`Tagging.Pair, `Tagging.Nested, `Tagging.Empty, `Tagging.Atom,
      `Tagging.Phantom, `Tagging.Recursive, `Tagging.Plain.mk, `Tagging.identity, `Tagging.arbitrary] do
    unless Lean.hasPPUsingAnonymousConstructorAttribute env decl do
      throwError "missing anonymous-constructor tag: {decl}"
  if Lean.hasPPUsingAnonymousConstructorAttribute env `Tagging.Plain then
    throwError "a constructor tag was incorrectly transferred to its type"
  for decl in [`Tagging.Plain.read, `Tagging.identity] do
    unless Lean.hasPPNoDotAttribute env decl do
      throwError "missing no-dot tag: {decl}"
  if Lean.hasPPNoDotAttribute env `Tagging.Pair then
    throwError "an anonymous-constructor tag was read as pp_nodot"
#check (Tagging.Pair.mk (A := Nat) 1 2)
#check (Tagging.Nested.mk (A := Nat) (Tagging.Pair.mk 1 2) 3)
#check (Tagging.Empty.mk : Tagging.Empty)
#check (Tagging.Atom.mk : Tagging.Atom)
#check (Tagging.Plain.mk (A := Nat) 4)
"#,
        true,
        Some(
            "⟨1, 2⟩ : Tagging.Pair Nat\n⟨⟨1, 2⟩, 3⟩ : Tagging.Nested Nat\n⟨⟩ : Tagging.Empty\nTagging.Atom.mk : Tagging.Atom\n{ value := 4 } : Tagging.Plain Nat\n",
        ),
    );
}

#[test]
fn anonymous_constructor_tags_follow_target_visibility_in_a_private_section() {
    let built = compiled(&[
        COMPILER_PRELUDE,
        (
            "Main",
            r#"module
prelude
public import Init.Prelude
public structure Visible (A : Type) where
  value : A
structure Hidden (A : Type) where
  value : A
attribute [unbox, pp_using_anonymous_constructor] Visible Hidden
public def visible (A : Type) (x : A) : A := x
def hidden (A : Type) (x : A) : A := x
attribute [pp_using_anonymous_constructor] visible hidden
@[pp_using_anonymous_constructor] public axiom visibleA : Type
@[pp_using_anonymous_constructor] axiom hiddenA : Type
"#,
        ),
    ]);
    let exported: std::collections::BTreeSet<_> = metadata(&built.artifacts[1].bytes)
        .pp_anonymous_constructor
        .into_iter()
        .collect();
    assert_eq!(
        exported,
        std::collections::BTreeSet::from([name("Visible"), name("visible"), name("visibleA")])
    );
    assert_eq!(metadata(&built.artifacts[1].bytes).unbox, [name("Visible")]);
    let before = fln_elab::delaborator_tags::DelaboratorTags::read(
        built.checked.checked.engine.environment(),
    )
    .unwrap();
    assert_eq!(
        fln_elab::delaborator_tags::source_names(
            built.checked.checked.engine.environment(),
            fln_elab::delaborator_tags::SourceTag::AnonymousConstructor,
        )
        .unwrap()
        .len(),
        6
    );
    assert_eq!(
        before,
        fln_elab::delaborator_tags::DelaboratorTags::read(imported(&built).engine.environment())
            .unwrap()
    );
    aliases::reference_import_stdout(
        &library_only(built),
        r#"prelude
import Lean
import Main
run_cmd do
  let env ← Lean.getEnv
  for decl in [`Visible, `visible, `visibleA] do
    unless Lean.hasPPUsingAnonymousConstructorAttribute env decl do
      throwError "public tag was lost in a private section: {decl}"
"#,
        true,
        Some(""),
    );
}

#[test]
fn executable_attribute_misses_require_a_closed_registry() {
    let engine = Engine::builder().build_empty();
    let root = engine.logical_root(&KVMap::new());
    let probe = |imports: &str, attr: &str| {
        let source = format!(
            "prelude\n{imports}axiom A : Type\nattribute [pp_using_anonymous_constructor, {attr}] A"
        );
        let mut inputs = vec![("Main", source.as_str())];
        if !imports.is_empty() {
            inputs.push(("Base", "prelude\naxiom Other : Type"));
        }
        let err = build(&engine, &inputs, OleanWriteBudget::default()).unwrap_err();
        assert_eq!(engine.logical_root(&KVMap::new()), root);
        err
    };
    let unknown = probe("", "notRegistered");
    assert_eq!(unknown.disposition(), ("elaboration", false, 1));
    assert!(unknown.to_string().contains("notRegistered"));
    for err in [
        probe("", "unknown_parser"),
        probe("", "My.extension"),
        probe("", "inline"),
        probe("import Base\n", "notRegistered"),
    ] {
        assert_eq!(err.disposition(), ("capability", false, 5), "{err:?}");
    }
}

#[test]
fn invalid_anonymous_constructor_attribute_forms_and_imported_retagging_are_refused() {
    let engine = Engine::builder().build_empty();
    let root = engine.logical_root(&KVMap::new());
    for source in [
        "prelude\n@[local pp_using_anonymous_constructor] axiom A : Type",
        "prelude\n@[scoped pp_using_anonymous_constructor] structure S where",
        "prelude\n@[pp_using_anonymous_constructor argument] structure S where",
        "prelude\naxiom A : Type\nattribute [local pp_using_anonymous_constructor] A",
        "prelude\naxiom A : Type\nattribute [scoped pp_using_anonymous_constructor] A",
        "prelude\naxiom A : Type\nattribute [pp_using_anonymous_constructor argument] A",
        "prelude\naxiom A : Type\nattribute [-pp_using_anonymous_constructor] A",
        "prelude\nattribute [pp_using_anonymous_constructor] missing",
        "prelude\naxiom A : Type\nattribute [pp_using_anonymous_constructor, unknown] A",
        "prelude\n@[local pp_nodot] axiom A : Type",
        "prelude\naxiom A : Type\nattribute [scoped pp_nodot] A",
        "prelude\naxiom A : Type\nattribute [pp_nodot argument] A",
        "prelude\naxiom A : Type\nattribute [-pp_nodot] A",
        "prelude\nattribute [pp_nodot] missing",
    ] {
        let error = build(&engine, &[("Main", source)], OleanWriteBudget::default()).unwrap_err();
        assert_eq!(error.disposition().2, 1, "{source}: {error:?}");
        assert_eq!(engine.logical_root(&KVMap::new()), root);
    }
    for (tag, target) in [
        ("pp_using_anonymous_constructor", "Tagging.Pair"),
        ("pp_using_anonymous_constructor", "Tagging.Plain"),
        ("pp_nodot", "Tagging.identity"),
        ("pp_nodot", "Tagging.Plain"),
    ] {
        let source = format!("prelude\nimport Base\nattribute [{tag}] {target}");
        let error = build(
            &engine,
            &[
                COMPILER_PRELUDE,
                ("Main", &source),
                ("Base", ANONYMOUS_CONSTRUCTOR_BASE),
            ],
            OleanWriteBudget::default(),
        )
        .unwrap_err();
        assert!(
            error
                .to_string()
                .contains("cannot modify imported declarations"),
            "{error:?}"
        );
        assert_eq!(engine.logical_root(&KVMap::new()), root);
    }
}

#[test]
fn unbox_tags_survive_artifacts_and_diamond_imports_without_reexporting_inherited_tags() {
    let built = compiled(&[
        COMPILER_PRELUDE,
        ("Main", "prelude\nimport Left\nimport Right"),
        ("Left", "prelude\nimport Base"),
        ("Right", "prelude\nimport Base"),
        ("Base", UNBOX_BASE),
    ]);
    let expected = std::collections::BTreeSet::from([
        name("Boxing.Prod"),
        name("Boxing.Inline"),
        name("Boxing.Choice"),
    ]);
    assert_eq!(
        fln_elab::unbox::read(built.checked.checked.engine.environment()).unwrap(),
        expected
    );
    assert_eq!(
        built
            .artifacts
            .iter()
            .map(|artifact| metadata(&artifact.bytes).unbox.len())
            .collect::<Vec<_>>(),
        [0, 3, 0, 0, 0]
    );
    let receipt = imported(&built);
    assert_eq!(
        fln_elab::unbox::read(receipt.engine.environment()).unwrap(),
        expected
    );
    assert_eq!(
        receipt
            .modules
            .iter()
            .map(|report| report.unbox)
            .collect::<Vec<_>>(),
        [0, 3, 0, 0, 0]
    );
    let probe = "theorem first (A B : Type) (a : A) (b : B) (P : A -> Prop) (h : P a) :\n\
        P ((Boxing.Prod.mk a b).fst) := h";
    receipt
        .engine
        .check_source_files(&[probe.as_bytes()], &KVMap::new(), limits().source)
        .unwrap()
        .into_complete()
        .unwrap();
    // The pin reads the serialized tag extension itself, not our native journal.
    aliases::reference_import_stdout(
        &library_only(built),
        r#"prelude
import Lean
import Main
run_cmd do
  let env ← Lean.getEnv
  for decl in [`Boxing.Prod, `Boxing.Inline, `Boxing.Choice] do
    unless Lean.IR.UnboxResult.hasUnboxAttr env decl do
      throwError "missing unbox tag: {decl}"
  for decl in [`Boxing.Untagged, `Boxing.Prod.mk, `Boxing.Prod.fst] do
    if Lean.IR.UnboxResult.hasUnboxAttr env decl then
      throwError "unexpected unbox tag: {decl}"
example (A B : Type) (a : A) (b : B) : (Boxing.Prod.mk a b).fst = a := rfl
"#,
        true,
        Some(""),
    );
}

#[test]
fn invalid_unbox_attributes_and_imported_target_updates_are_refused_atomically() {
    let engine = Engine::builder().build_empty();
    let root = engine.logical_root(&KVMap::new());
    for source in [
        "prelude\naxiom A : Type\nattribute [unbox] A",
        "prelude\n@[unbox] axiom A : Type",
        "prelude\ninductive Loop where | stop | step (tail : Loop)\nattribute [unbox] Loop",
        "prelude\n@[unbox] inductive Loop where | stop | step (tail : Loop)",
        "prelude\nstructure Box where\nattribute [unbox] Box.mk",
        "prelude\n@[local unbox] structure Box where",
        "prelude\n@[scoped unbox] inductive Box where | mk",
        "prelude\nstructure Box where\nattribute [local unbox] Box",
        "prelude\nstructure Box where\nattribute [scoped unbox] Box",
        "prelude\n@[unbox argument] structure Box where",
        "prelude\nstructure Box where\nattribute [unbox argument] Box",
        "prelude\nstructure Box where\nattribute [-unbox] Box",
        "prelude\nstructure Box where\nattribute [unbox] missing",
        "prelude\nstructure Box where\nattribute [unbox, unknown] Box",
    ] {
        let error = build(&engine, &[("Main", source)], OleanWriteBudget::default()).unwrap_err();
        assert_eq!(error.disposition().2, 1, "{source}: {error:?}");
        assert_eq!(engine.logical_root(&KVMap::new()), root);
    }
    for target in ["Boxing.Prod", "Boxing.Untagged"] {
        let source = format!("prelude\nimport Base\nattribute [unbox] {target}");
        let error = build(
            &engine,
            &[COMPILER_PRELUDE, ("Main", &source), ("Base", UNBOX_BASE)],
            OleanWriteBudget::default(),
        )
        .unwrap_err();
        assert_eq!(error.disposition().2, 1, "{source}: {error:?}");
        assert!(
            error
                .to_string()
                .contains("cannot modify imported declarations"),
            "{error:?}"
        );
        assert_eq!(engine.logical_root(&KVMap::new()), root);
    }
}

#[test]
fn unbox_export_follows_target_visibility_for_a_mixed_private_section_command() {
    let built = compiled(&[
        COMPILER_PRELUDE,
        (
            "Main",
            "module\nprelude\n\
         public import Init.Prelude\n\
         public structure Visible (A : Type) where\n  value : A\n\
         structure Hidden (A : Type) where\n  value : A\n\
         attribute [unbox] Visible Hidden\n\
         @[unbox] public structure InlineVisible (A : Type) where\n  value : A\n\
         @[unbox] structure InlineHidden (A : Type) where\n  value : A\n",
        ),
    ]);
    let exported: std::collections::BTreeSet<_> = metadata(&built.artifacts[1].bytes)
        .unbox
        .into_iter()
        .collect();
    assert_eq!(
        exported,
        std::collections::BTreeSet::from([name("Visible"), name("InlineVisible")])
    );
    let tags = fln_elab::unbox::read(built.checked.checked.engine.environment()).unwrap();
    assert_eq!(tags.len(), 4);
    assert!(tags.contains(&name("Visible")));
    assert!(tags.contains(&name("InlineVisible")));
    assert_eq!(
        fln_elab::unbox::read(imported(&built).engine.environment()).unwrap(),
        tags
    );
    aliases::reference_import_stdout(
        &library_only(built),
        r#"prelude
import Lean
import Main
run_cmd do
  let env ← Lean.getEnv
  unless Lean.IR.UnboxResult.hasUnboxAttr env `Visible &&
      Lean.IR.UnboxResult.hasUnboxAttr env `InlineVisible do
    throwError "public unbox metadata was lost in a private section"
"#,
        true,
        Some(""),
    );
}

#[test]
fn executable_attributes_export_owned_final_maps_across_a_diamond() {
    let built = compiled(&[
        COMPILER_PRELUDE,
        ("Main", MAIN),
        ("Left", "prelude\nimport Base"),
        ("Right", "prelude\nimport Base"),
        ("Base", BASE),
    ]);
    let before = built.checked.checked.engine.environment();
    let receipt = imported(&built);
    let after = receipt.engine.environment();
    let implementations = ImplementedByTable::read(after).unwrap();
    assert_eq!(ImplementedByTable::read(before).unwrap(), implementations);
    assert_eq!(implementations.get(&name("logical")), Some(&name("right")));
    assert_eq!(implementations.get(&name("final")), Some(&name("left")));
    let externs = ExternTable::read(after).unwrap();
    assert_eq!(ExternTable::read(before).unwrap(), externs);
    assert_eq!(
        externs.get(&name("last")),
        Some(
            [ExternEntry::Standard {
                backend: name("all"),
                symbol: "last".into(),
            }]
            .as_slice()
        )
    );
    assert_eq!(
        externs.get(&name("adhoc")),
        Some(
            [ExternEntry::Adhoc {
                backend: name("all"),
            }]
            .as_slice()
        )
    );
    assert_eq!(
        externs.get(&name("foreign")),
        Some(
            [
                ExternEntry::Inline {
                    backend: name("c"),
                    pattern: "#1".into()
                },
                ExternEntry::Standard {
                    backend: name("cpp"),
                    symbol: "foreign_λ".into()
                },
            ]
            .as_slice()
        )
    );
    let counts: Vec<_> = built
        .artifacts
        .iter()
        .map(|artifact| {
            let metadata = metadata(&artifact.bytes);
            (
                artifact.name.clone(),
                metadata.implemented_by.len(),
                metadata.externs.len(),
            )
        })
        .collect();
    assert_eq!(
        counts,
        [
            (name("Init.Prelude"), 0, 0),
            (name("Base"), 1, 1),
            (name("Left"), 0, 0),
            (name("Right"), 0, 0),
            (name("Main"), 1, 2),
        ]
    );
    aliases::reference_import_stdout(
        &library_only(built),
        r##"prelude
import Lean
import Main
example (A : Type) (x y : A) : logical A x y = x := rfl
example (A : Type) (x y : A) : final A x y = y := rfl
run_cmd do
  let env ← Lean.getEnv
  unless Lean.Compiler.getImplementedBy? env `logical == some `right do
    throwError "logical executable replacement changed"
  unless Lean.Compiler.getImplementedBy? env `final == some `left do
    throwError "last implemented_by attribute did not win"
  unless (Lean.externAttr.getParam? env `foreign).map (·.entries) ==
      some [.inline `c "#1", .standard `cpp "foreign_λ"] do
    throwError "extern entry kinds, backends, text, or order changed"
  unless (Lean.externAttr.getParam? env `last).map (·.entries) ==
      some [.standard `all "last"] do
    throwError "last extern attribute did not win"
  unless (Lean.externAttr.getParam? env `adhoc).map (·.entries) ==
      some [.adhoc `all] do
    throwError "empty extern syntax lost its adhoc entry"
"##,
        true,
        Some(""),
    );
}

#[test]
fn public_opaque_implemented_by_keeps_private_targets_and_imported_validation() {
    let built = compiled(&[
        (
            "Main",
            "module\n\
             prelude\n\
             public import Base\n\
             public section\n\
             namespace Second\n\
             private unsafe def runtime.{u} (A : Sort u) (x y : A) : A := x\n\
             @[implemented_by runtime] opaque logical.{u} (A : Sort u) (x y : A) : A := y\n\
             end Second\n",
        ),
        (
            "Base",
            "module\n\
             prelude\n\
             public section\n\
             axiom lcAny : Type\naxiom lcErased : Type\n\
             namespace First\n\
             private unsafe def runtime.{u} (A : Sort u) (x y : A) : A := y\n\
             @[implemented_by runtime] opaque logical.{u} (A : Sort u) (x y : A) : A := x\n\
             end First\n",
        ),
    ]);
    let receipt = imported(&built);
    let consumer = name("Consumer");
    let projected = receipt
        .check_source_modules(
            &[SourceModuleInput {
                name: &consumer,
                source: b"module\nprelude\npublic import Main\n",
            }],
            &consumer,
            &KVMap::new(),
            limits(),
            None,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let environment = projected.checked.engine.environment();
    let before = ImplementedByTable::read(built.checked.checked.engine.environment()).unwrap();
    let after = ImplementedByTable::read(environment).unwrap();
    for owner in ["First.logical", "Second.logical"] {
        let target = before
            .get(&name(owner))
            .expect("private replacement retained");
        assert_eq!(after.get(&name(owner)), Some(target));
        assert!(fln_elab::source::scope::SourceScope::is_private_name(
            target
        ));
        assert!(!environment.contains(target));
        assert!(matches!(
            environment.find(&name(owner)),
            Some(fln_env::constants::ConstantInfo::Axiom(axiom)) if !axiom.is_unsafe
        ));
    }
    for artifact in &built.artifacts {
        assert_eq!(metadata(&artifact.bytes).implemented_by.len(), 1);
        assert!(artifact.companions.is_some());
    }

    // Exact imported rows keep their private validation witness. Appending a
    // byte-identical row is a new registration and must validate visibly again.
    let journal = fln_elab::implemented_by::journal_name();
    let copied = environment
        .extension(&journal)
        .unwrap()
        .entries()
        .last()
        .unwrap();
    let appended = environment
        .push_extension_entry(&journal, std::sync::Arc::clone(&copied.payload))
        .unwrap();
    assert!(matches!(
        ImplementedByTable::read(&appended),
        Err(fln_elab::implemented_by::ImplementedByError::UnknownDeclaration(_))
    ));
}

#[test]
fn public_opaque_private_implementation_errors_preserve_visibility_and_atomicity() {
    let engine = Engine::builder().build_empty();
    let root = engine.logical_root(&KVMap::new());
    for (index, body) in [
        // Resolving the private implementation does not relax exact type checks.
        "private unsafe def runtime (A : Type) (x : A) : A := x\n\
         @[implemented_by runtime] opaque logical (A : Type) (x y : A) : A := x",
        "private unsafe def runtime.{u,v} (A : Sort u) (B : Sort v) (x y : A) : A := y\n\
         @[implemented_by runtime] opaque logical.{u} (A : Sort u) (B : Sort u) (x y : A) : A := x",
        "@[implemented_by missing] opaque logical (A : Type) (x : A) : A := x",
        "@[implemented_by logical] opaque logical (A : Type) (x : A) : A := x",
        // The owner's type and ordinary definition bodies retain public visibility.
        "private axiom Secret : Type\n\
         private unsafe def runtime (x : Secret) : Secret := x\n\
         @[implemented_by runtime] opaque logical (x : Secret) : Secret := x",
        "private unsafe def runtime (A : Type) (x y : A) : A := y\n\
         @[implemented_by runtime] opaque logical (A : Type) (x y : A) : A := x\n\
         @[expose] unsafe def leak (A : Type) (x y : A) : A := runtime A x y",
    ]
    .into_iter()
    .enumerate()
    {
        let source = format!(
            "module\nprelude\npublic section\naxiom lcAny : Type\naxiom lcErased : Type\n{body}\n"
        );
        let error = build(&engine, &[("Main", &source)], OleanWriteBudget::default()).unwrap_err();
        assert_eq!(error.disposition().2, 1, "{source}: {error:?}");
        if index < 2 {
            assert!(
                format!("{error:?}").contains("InvalidSignature"),
                "{error:?}"
            );
        }
        assert_eq!(engine.logical_root(&KVMap::new()), root);
        assert!(engine.environment().is_empty());
    }

    let base = "module\nprelude\n\
        public axiom lcAny : Type\npublic axiom lcErased : Type\n\
        unsafe def hidden (A : Type) (x y : A) : A := y\n\
        public section\n\
        @[implemented_by hidden] opaque original (A : Type) (x y : A) : A := x\n";
    let main = "module\nprelude\nimport Base\npublic section\n\
        @[implemented_by hidden] opaque other (A : Type) (x y : A) : A := x\n";
    let error = build(
        &engine,
        &[("Main", main), ("Base", base)],
        OleanWriteBudget::default(),
    )
    .unwrap_err();
    assert_eq!(error.disposition().2, 1, "{error:?}");
    assert_eq!(engine.logical_root(&KVMap::new()), root);

    // withoutExporting permits a target present in the selected private source
    // world; it does not make a normal import behave like import all.
    let all = main.replace("import Base", "import all Base");
    let built = compiled(&[("Main", &all), ("Base", base)]);
    let receipt = imported(&built);
    let table = ImplementedByTable::read(receipt.engine.environment()).unwrap();
    let target = table.get(&name("original")).unwrap();
    assert_eq!(table.get(&name("other")), Some(target),);
    assert!(
        fln_elab::source::scope::SourceScope::is_private_name(target),
        "import all resolves the original private implementation identity",
    );
}

#[test]
fn invalid_executable_attributes_and_post_compilation_updates_are_refused_atomically() {
    use std::io::Write;
    use std::process::{Command, Stdio};

    let engine = Engine::builder().build_empty();
    let root = engine.logical_root(&KVMap::new());
    let pin = aliases::pinned_lean();
    let check = |source: &str, accepted_by_pin: bool| {
        if let Some(pin) = &pin {
            let mut child = Command::new(pin)
                .arg("--stdin")
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            child
                .stdin
                .take()
                .unwrap()
                .write_all(source.as_bytes())
                .unwrap();
            let output = child.wait_with_output().unwrap();
            assert_eq!(
                output.status.code(),
                Some(if accepted_by_pin { 0 } else { 1 }),
                "{source}: {output:?}",
            );
        }
        let error = build(&engine, &[("Main", source)], OleanWriteBudget::default()).unwrap_err();
        if accepted_by_pin {
            // The final journal cannot reconstruct prior compilation decisions.
            // An unsupported update must not be reported as a Lean rejection.
            assert_eq!(
                error.disposition(),
                ("capability", false, 5),
                "{source}: {error:?}"
            );
        } else {
            assert_eq!(error.disposition().2, 1, "{source}: {error:?}");
        }
        assert_eq!(engine.logical_root(&KVMap::new()), root);
    };
    let with_markers = |source: &str| {
        source.replacen(
            "prelude\n",
            "prelude\naxiom lcAny : Type\naxiom lcErased : Type\n",
            1,
        )
    };
    for source in [
        "prelude\n@[implemented_by missing] def f (A : Type) (x : A) : A := x",
        "prelude\n@[implemented_by f] def f (A : Type) (x : A) : A := x",
        "prelude\ndef target (A : Type) (x : A) : A := x\n@[implemented_by target] def f (A : Type) : Type := A",
        "prelude\ndef target (A : Type) (x : A) : A := x\n@[local implemented_by target] def f (A : Type) (x : A) : A := x",
        "prelude\n@[scoped extern \"symbol\"] axiom f : Type",
    ] {
        check(source, false);
        check(&with_markers(source), false);
    }
    // Without the compiler markers these stop at the first polymorphic
    // definition. With them the pin accepts all three later updates.
    for source in [
        "prelude\ndef target (A : Type) (x : A) : A := x\ndef f (A : Type) (x : A) : A := x\nattribute [implemented_by target] f",
        "prelude\ndef target (A : Type) (x : A) : A := x\naxiom f : (A : Type) -> A -> A\nattribute [implemented_by target] f\nattribute [implemented_by target] f",
        "prelude\ndef f (A : Type) (x : A) : A := x\nattribute [extern \"symbol\"] f",
    ] {
        check(source, false);
        check(&with_markers(source), true);
    }
    // ExternAttr.afterSet selects when to compile, not when the
    // attribute is legal. These are accepted even in a bare prelude.
    for source in [
        "prelude\naxiom f : Type\nattribute [extern \"symbol\"] f",
        "prelude\ninductive UnitP : Prop where | intro : UnitP\nstructure PropBox where\n  proof : UnitP\nattribute [extern \"symbol\"] PropBox.proof",
        "prelude\ninductive N : Type where | z : N\nstructure Box where\n  mk ::\n  val : N\nattribute [extern \"first\"] Box.mk\nattribute [extern \"second\"] Box.mk",
    ] {
        check(source, true);
        check(&with_markers(source), true);
    }

    // Positive control: initial standalone `attribute [extern ...]` on a
    // structure constructor and generated non-theorem projection succeeds and
    // round-trips through exported .olean artifacts (`UInt8.ofBitVec` / `UInt8.toBitVec`).
    let built = build(
        &engine,
        &[(
            "Main",
            "prelude\n\
             inductive N : Type where | z : N\n\
             structure Box where\n\
               mk ::\n\
               val : N\n\
             attribute [extern \"box_mk\"] Box.mk\n\
             attribute [extern \"box_val\"] Box.val\n",
        )],
        OleanWriteBudget::default(),
    )
    .expect("standalone extern on structure ctor and projection succeeds")
    .into_complete()
    .expect("standalone extern build completes");
    let receipt = imported(&built);
    let externs = ExternTable::read(receipt.engine.environment()).unwrap();
    assert_eq!(
        externs.get(&name("Box.mk")),
        Some(
            [ExternEntry::Standard {
                backend: name("all"),
                symbol: "box_mk".into(),
            }]
            .as_slice()
        )
    );
    assert_eq!(
        externs.get(&name("Box.val")),
        Some(
            [ExternEntry::Standard {
                backend: name("all"),
                symbol: "box_val".into(),
            }]
            .as_slice()
        )
    );
}

#[test]
fn private_decl_bridges_private_proofs_without_leaking_private_types() {
    let engine = Engine::builder().build_empty();
    let root = engine.logical_root(&KVMap::new());

    // Positive control: inside an `@[expose]` public definition in a `module`,
    // `private_decl%` can call a private helper theorem (`isValidChar_UInt32`
    // shape from `Init/Prelude.lean:2855`), exposing only a checked public
    // auxiliary signature while retaining the checked private definition in the
    // private artifact.
    let built = build(
        &engine,
        &[(
            "Main",
            "module\n\
             prelude\n\
             public section\n\
             axiom lcAny : Type\naxiom lcErased : Type\n\
             inductive N : Type where | z : N | s : N -> N\n\
             inductive P : N -> Prop where | ok (n : N) : P n\n\
             inductive Q : N -> Prop where | ok (n : N) : Q n\n\
             structure Box where\n\
               val : N\n\
               proof : Q val\n\
             private theorem pToQ (n : N) (h : P n) : Q n := Q.ok n\n\
             private theorem inferQ {m n : N} (_g : P m) (_h : P n) : Q n := Q.ok n\n\
             private def stepN (n : N) : N := N.s n\n\
             private axiom privAx : N\n\
             @[expose] def mkBox (n : N) (h : P n) : Box :=\n\
               Box.mk n (private_decl% pToQ n h)\n\
             @[expose] def inferred (n : N) (h : P n) : Box :=\n\
               Box.mk n (private_decl% inferQ h h)\n\
             @[expose] def explicit (n : N) (h : P n) : Box :=\n\
               Box.mk n (private_decl% @inferQ h h)\n\
             @[expose] def pubStep (n : N) : N :=\n\
               private_decl% stepN n\n\
             @[expose] noncomputable def pubNoncomp : N :=\n\
               private_decl% privAx\n\
             @[extern \"ext_pdecl\"] def nonExposeExtern : N :=\n\
               private_decl% privAx\n\
             theorem pubThm : P N.z :=\n\
               let x := private_decl% privAx\n\
               P.ok N.z\n\
             private def nonExporting (n : N) (h : P n) : Q n :=\n\
               private_decl% pToQ n h\n",
        )],
        OleanWriteBudget::default(),
    )
    .expect("private_decl% in exposed public definition succeeds")
    .into_complete()
    .expect("private_decl% build completes");
    let view = fln_olean::region::OleanView::parse(&built.artifacts[0].bytes).unwrap();
    let public = fln_olean::decl::DeclDecoder::new(&view, fln::OleanWalkBudget::default())
        .decode_module_constants()
        .unwrap();
    let private = built.checked.checked.engine.environment();
    let rows = metadata(&built.artifacts[0].bytes).inline;
    for auxiliary in [
        "mkBox._private_1",
        "pubStep._private_1",
        "inferred._private_1",
        "explicit._private_1",
    ] {
        let owner = name(auxiliary);
        assert!(matches!(
            public.iter().find(|info| info.name() == &owner),
            Some(fln::ConstantInfo::Axiom(axiom)) if !axiom.is_unsafe
        ));
        assert!(matches!(
            private.find(&owner),
            Some(fln::ConstantInfo::Defn(_))
        ));
        assert!(
            fln_elab::macro_inline::read_inline(private)
                .unwrap()
                .contains(&owner)
        );
        assert!(
            !fln_elab::macro_inline::read(private)
                .unwrap()
                .contains(&owner)
        );
        assert!(rows.contains(&fln_olean::source_extensions::InlineEntry {
            declaration: owner,
            kind: fln_olean::source_extensions::InlineKind::Inline,
        }));
    }
    // With @ the private head retains its own implicit telescope. Otherwise
    // the two inferred arguments become explicit closure parameters.
    use fln_core::expr::{BinderInfo, ExprNode};
    for (owner, expected) in [
        ("inferred._private_1", BinderInfo::Default),
        ("explicit._private_1", BinderInfo::Implicit),
    ] {
        let Some(fln::ConstantInfo::Defn(def)) = private.find(&name(owner)) else {
            panic!("missing checked private definition {owner}");
        };
        let mut ty = &def.base.type_;
        let mut value = &def.value;
        for _ in 0..2 {
            let ExprNode::ForallE {
                binder_info, body, ..
            } = ty.node()
            else {
                panic!("missing closure parameter in {owner}");
            };
            assert_eq!(*binder_info, expected);
            ty = body;
            if expected == BinderInfo::Default {
                let ExprNode::Lam {
                    binder_info, body, ..
                } = value.node()
                else {
                    panic!("missing closure lambda in {owner}");
                };
                assert_eq!(*binder_info, expected);
                value = body;
            }
        }
        if expected == BinderInfo::Implicit {
            assert!(matches!(value.node(), ExprNode::Const { .. }));
        }
    }
    let receipt = imported(&built);
    assert!(receipt.engine.environment().contains(&name("mkBox")));
    assert!(
        receipt
            .engine
            .environment()
            .contains(&name("mkBox._private_1"))
    );
    assert!(receipt.engine.environment().contains(&name("pubStep")));
    assert!(
        receipt
            .engine
            .environment()
            .contains(&name("pubStep._private_1"))
    );

    // Negative controls: `private_decl%` must never leak a private type into the
    // exported public world, and must refuse noncomputable private data inside a
    // computable exposed definition.
    for bad in [
        "module\n\
         prelude\n\
         public section\n\
         private inductive Secret : Type where | mk : Secret\n\
         private def secretVal : Secret := Secret.mk\n\
         inductive UnitT : Type where | u : UnitT\n\
         @[expose] def leak : UnitT :=\n\
           (fun (_ : _) => UnitT.u) (private_decl% secretVal)\n",
        "module\n\
         prelude\n\
         public section\n\
         inductive N : Type where | z : N\n\
         private axiom privAx : N\n\
         @[expose] def badNoncomp : N := private_decl% privAx\n",
        "module\n\
         prelude\n\
         public section\n\
         inductive N : Type where | z : N\n\
         private axiom privAx : N\n\
         @[expose, extern \"ext_bad\"] def badExposeExtern : N := private_decl% privAx\n",
        "module\n\
         prelude\n\
         public section\n\
         inductive N : Type where | z : N\n\
         inductive P : N -> Prop where | ok (n : N) : P n\n\
         private axiom privAx : N\n\
         class PropCls : Prop where ok : P N.z\n\
         @[expose] instance : PropCls := let x := private_decl% privAx; PropCls.mk (P.ok N.z)\n",
    ] {
        let err = build(&engine, &[("Main", bad)], OleanWriteBudget::default()).unwrap_err();
        assert_eq!(err.disposition().2, 1, "{bad}: {err:?}");
        assert_eq!(engine.logical_root(&KVMap::new()), root);
    }
}

#[test]
fn tagged_return_requires_extern_and_non_scalar_return_type() {
    let engine = Engine::builder().build_empty();
    let root = engine.logical_root(&KVMap::new());

    let built = build(
        &engine,
        &[(
            "Main",
            "prelude\n\
             inductive Tr : Prop where | ok : Tr\n\
             inductive N : Type where | z : N | s : N -> N\n\
             inductive One : Type where | unit : One\n\
             structure UInt8 where val : N\n\
             structure PairU8 where\n  a : UInt8\n  b : UInt8\n\
             @[extern \"tr_after\", tagged_return] def trAfter (n : N) : N := n\n\
             @[tagged_return, extern \"tr_before\"] def trBefore (n : N) : N := n\n\
             @[extern \"tr_opaque\", tagged_return] opaque trOpaque (n : N) : N := N.z\n\
             @[extern \"tr_standalone\"] def trStandalone (n : N) : N := n\n\
             attribute [tagged_return] trStandalone\n\
             def nonExternStandalone (n : N) : N := n\n\
             attribute [tagged_return] nonExternStandalone\n\
             @[tagged_return] theorem thmNoExtern : Tr := Tr.ok\n\
             @[tagged_return] noncomputable def noncompNoExtern (n : N) : N := n\n\
             @[extern \"tr_one\", tagged_return] def trOne (x : One) : One := x\n\
             @[extern \"tr_pair\", tagged_return] def trPair (x : PairU8) : PairU8 := x\n",
        )],
        OleanWriteBudget::default(),
    )
    .expect("valid @[tagged_return] declarations succeed")
    .into_complete()
    .expect("tagged_return build completes");
    let receipt = imported(&built);
    for decl in [
        "trAfter",
        "trBefore",
        "trOpaque",
        "trStandalone",
        "nonExternStandalone",
        "thmNoExtern",
        "noncompNoExtern",
        "trOne",
        "trPair",
    ] {
        assert!(
            receipt.engine.environment().contains(&name(decl)),
            "missing {decl}"
        );
    }

    for bad in [
        "prelude\n\
         inductive N : Type where | z : N | s : N -> N\n\
         @[tagged_return] def nonExtern (n : N) : N := n\n",
        "prelude\n\
         inductive N : Type where | z : N | s : N -> N\n\
         @[tagged_return] opaque nonExternOpaque (n : N) : N := N.z\n",
        "prelude\n\
         inductive N : Type where | z : N | s : N -> N\n\
         @[extern \"tr_loc\"] def f (n : N) : N := n\n\
         attribute [local tagged_return] f\n",
        "prelude\n\
         inductive Two : Type where | a : Two | b : Two\n\
         @[extern \"tr_enum\", tagged_return] def scalarEnum (x : Two) : Two := x\n",
        "prelude\n\
         inductive N : Type where | z : N\n\
         structure UInt8 where val : N\n\
         @[extern \"tr_u8\", tagged_return] def scalarU8 (x : UInt8) : UInt8 := x\n",
        "prelude\n\
         inductive N : Type where | z : N\n\
         structure Int8 where val : N\n\
         @[extern \"tr_i8\", tagged_return] def scalarI8 (x : Int8) : Int8 := x\n",
        "prelude\n\
         inductive N : Type where | z : N\n\
         structure UInt8 where val : N\n\
         abbrev MyU8 := UInt8\n\
         @[extern \"tr_abbrev\", tagged_return] def scalarAbbrev (x : MyU8) : MyU8 := x\n",
        "prelude\n\
         inductive Tr : Prop where | ok : Tr\n\
         inductive N : Type where | z : N\n\
         structure UInt8 where val : N\n\
         structure WrapU8 where\n  val : UInt8\n  h : Tr\n\
         @[extern \"tr_wrap\", tagged_return] def scalarWrap (x : WrapU8) : WrapU8 := x\n",
    ] {
        let err = build(&engine, &[("Main", bad)], OleanWriteBudget::default()).unwrap_err();
        assert_eq!(err.disposition().2, 1, "{bad}: {err:?}");
        assert_eq!(engine.logical_root(&KVMap::new()), root);
    }
}

#[test]
fn unsafe_opaque_declarations_follow_pinned_safety_and_visibility_rules() {
    let engine = Engine::builder().build_empty();
    let root = engine.logical_root(&KVMap::new());

    let built = build(
        &engine,
        &[(
            "Main",
            "module\n\
             prelude\n\
             public section\n\
             axiom lcAny : Type\naxiom lcErased : Type\n\
             inductive N : Type where | z : N | s : N -> N\n\
             class Inhabited (α : Type) where default : α\n\
             export Inhabited (default)\n\
             instance : Inhabited N where default := N.z\n\
             @[extern \"uo_body\"] unsafe opaque withBody (n : N) : N := n\n\
             @[extern \"uo_default\"] unsafe opaque withDefault {α : Type} [@&Inhabited α] (n : N) : α\n\
             unsafe opaque recOpaque (n : N) : N := recOpaque n\n\
             noncomputable unsafe opaque noncompOpaque (n : N) : N := n\n\
             unsafe def caller (n : N) : N := withBody (withDefault n)\n",
        )],
        OleanWriteBudget::default(),
    )
    .expect("valid unsafe opaque declarations succeed")
    .into_complete()
    .expect("unsafe opaque build completes");
    let receipt = imported(&built);
    for decl in [
        "withBody",
        "withDefault",
        "recOpaque",
        "noncompOpaque",
        "caller",
    ] {
        assert!(
            receipt.engine.environment().contains(&name(decl)),
            "missing {decl}"
        );
    }

    for bad in [
        // Safe def cannot reference an unsafe opaque.
        "prelude\n\
         inductive N : Type where | z : N\n\
         unsafe opaque u : N := N.z\n\
         def safeCaller : N := u\n",
        // Pinned kernel `add_opaque` checks unsafe opaque bodies in safe mode.
        "prelude\n\
         inductive N : Type where | z : N\n\
         unsafe axiom uAx : N\n\
         unsafe opaque badBody : N := uAx\n",
        // `partial` + `unsafe` remains refused.
        "prelude\n\
         inductive N : Type where | z : N\n\
         unsafe partial opaque badMod (n : N) : N := n\n",
    ] {
        let err = build(&engine, &[("Main", bad)], OleanWriteBudget::default()).unwrap_err();
        assert_eq!(err.disposition().2, 1, "{bad}: {err:?}");
        assert_eq!(engine.logical_root(&KVMap::new()), root);
    }
}

#[test]
fn native_producer_replacements_execute_in_fresh_native_and_pinned_consumers() {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(std::path::PathBuf::from)
        .filter(|path| path.is_dir());
    let Some(lib) = lib else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the actual pinned Prelude and runtime oracle are required",
        );
        eprintln!("SKIP: pinned v4.32.0 lib/lean is unavailable");
        return;
    };
    const STACK: usize = 64 * 1024 * 1024;
    std::thread::Builder::new().stack_size(STACK).spawn(move || {
        let path = lib.join("Init/Prelude.olean");
        let exported = std::fs::read(&path).unwrap();
        let server = std::fs::read(path.with_extension("olean.server")).unwrap();
        let private = std::fs::read(path.with_extension("olean.private")).unwrap();
        let prelude = name("Init.Prelude");
        let prelude_input = OleanModuleInput {
            name: &prelude,
            artifact: &exported,
            server_artifact: Some(&server),
            private_artifact: Some(&private),
        };
        let import_limits = SourceOleanImportLimits::new(OleanCheckLimits::new(
            STACK, Budget::for_stack_bytes(STACK),
        ));
        let producer = Engine::builder().build_empty()
            .import_olean_modules_for_source(
                &[prelude_input],
                std::slice::from_ref(&prelude),
                &KVMap::new(),
                import_limits,
            ).unwrap().into_complete().unwrap().engine;
        let source = r#"prelude
import Init.Prelude
@[implemented_by Nat.succ] def replaced (n : Nat) : Nat := 0
@[implemented_by replaced] def chained (n : Nat) : Nat := 0
axiom late : Nat -> Nat
attribute [implemented_by Nat.succ] late
@[extern "franken_lean_missing_callable"] def blocked (n : Nat) : Nat := 99
@[extern "franken_lean_missing_poly"] def blockedPoly.{u} (A : Type u) (x : A) : A := x
@[extern "franken_lean_missing_pair"] def blockedPair : Nat × Nat := (99, 100)
@[extern "franken_lean_missing_lift"] def blockedLift (n : Nat) : ULift.{0,0} Nat := ULift.up n
@[reducible, extern "franken_lean_missing_dictionary"] def blockedDefault : Inhabited Nat := ⟨99⟩
"#;
        let built = build(&producer, &[("Main", source)], OleanWriteBudget::default())
            .unwrap().into_complete().unwrap();
        let mut inputs = vec![OleanModuleInput {
            name: &prelude,
            artifact: &exported,
            server_artifact: Some(&server),
            private_artifact: Some(&private),
        }];
        inputs.extend(built.artifacts.iter().map(|artifact| OleanModuleInput {
            name: &artifact.name,
            artifact: &artifact.bytes,
            server_artifact: None,
            private_artifact: None,
        }));
        let engine = Engine::builder().build_empty()
            .import_olean_modules_for_source(
                &inputs,
                &[name("Main")],
                &KVMap::new(),
                SourceOleanImportLimits::new(OleanCheckLimits::new(
                    STACK, Budget::for_stack_bytes(STACK),
                )),
            ).unwrap().into_complete().unwrap().engine;
        let logical = "example (n : Nat) : replaced n = 0 := rfl\nexample (n : Nat) : chained n = 0 := rfl\n";
        engine.check_source_files(
            &[logical.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK))),
        ).unwrap().into_complete().unwrap();
        let queries = concat!(
            "#eval replaced 5\n#eval chained 11\n#eval late 19\n",
            "#eval (fun (f : Nat -> Nat -> Nat) => f 10 13) Nat.add\n",
            "#eval @default Nat ⟨41⟩\n",
        );
        let bounded = fln::EngineExecutionLimits::new(Budget::for_stack_bytes(STACK));
        let run = engine.execute_source_commands_with_checks(
            queries.as_bytes(), &KVMap::new(), bounded,
        ).unwrap().into_complete().unwrap();
        let values: Vec<_> = run.batch.executions.iter()
            .map(|execution| fln::closed_vm_value(&execution.exit).unwrap()).collect();
        assert_eq!(values, [
            Some(fln::ClosedVmValue::Scalar(6)),
            Some(fln::ClosedVmValue::Scalar(12)),
            Some(fln::ClosedVmValue::Scalar(20)),
            Some(fln::ClosedVmValue::Scalar(23)),
            Some(fln::ClosedVmValue::Scalar(41)),
        ]);
        assert_eq!(
            ExternTable::read(engine.environment()).unwrap().get(&name("blocked")),
            Some([ExternEntry::Standard {
                backend: name("all"),
                symbol: "franken_lean_missing_callable".into(),
            }].as_slice()),
        );
        for query in [
            "#eval blocked 4",
            "#eval blockedPoly Nat 7",
            "#eval blockedPair.fst",
            "#eval (blockedLift 4).down",
            "#eval @default Nat blockedDefault",
        ] {
            let error = match engine.execute_source_commands_with_checks(
                query.as_bytes(), &KVMap::new(), bounded,
            ) {
                Err(error) => error,
                Ok(_) => panic!("{query}: an unknown extern executed its logical default"),
            };
            assert!(format!("{error:?}").contains("native extern attribute does not match the supported ABI"), "{query}: {error:?}");
        }
        // Nat.succ already has the pin's compiled code. Owned implementation
        // bodies requiring an IR/LCNF facet are not claimed by this test.
        aliases::reference_import_stdout(
            &built,
            &format!("import Main\n{logical}{queries}"),
            true,
            Some("6\n12\n20\n23\n41\n"),
        );
        aliases::reference_import(&built, "import Main\n#eval blocked 4", false);
    }).unwrap().join().unwrap();
}

pub(super) fn executable_ir_limits() -> fln::source_check::modules::SourceModuleIrLimits {
    fln::source_check::modules::SourceModuleIrLimits::new(fln::EngineExecutionLimits::new(
        limits().source.admission.kernel,
    ))
}

pub(super) fn decode_executable_ir(bytes: &[u8]) -> fln_olean::ir::IrModule {
    let view = fln_olean::region::OleanView::parse(bytes).unwrap();
    let blocks = view
        .extension_payloads(fln::OleanWalkBudget::default(), 16 << 20)
        .unwrap();
    fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap()
}

fn decode_executable_ir_file(path: &std::path::Path) -> fln_olean::ir::IrModule {
    let ir_bytes = std::fs::read(path).unwrap();
    let sig_path = path.with_extension("ir.sig");
    let sig_bytes = sig_path.is_file().then(|| std::fs::read(sig_path).unwrap());
    fln::imported_ir::decode_ir_artifact_with_sig(&ir_bytes, sig_bytes.as_deref(), 16 << 20)
        .unwrap()
}

fn executable_companions(
    artifact: &fln::source_check::modules::SourceModuleArtifact,
) -> (Vec<u8>, Vec<u8>, Vec<u8>) {
    let companions = artifact.companions.as_ref().unwrap();
    (
        artifact.bytes.clone(),
        companions.server.clone(),
        companions.private.clone(),
    )
}

#[test]
fn parallel_compilers_drain_sparse_modules_and_partial_rounds() {
    use std::fmt::Write;

    let base = "module\nprelude\npublic inductive Value where | left | right\n";
    let mut source = String::from("module\nprelude\npublic import Base\n");
    // Enough constants to start every worker, even with no executable jobs.
    for i in 0..128 {
        writeln!(source, "public axiom marker{i} : Value").unwrap();
    }
    for count in 0..=5 {
        if count > 0 {
            writeln!(source, "public def pick{count} (x : Value) : Value := x").unwrap();
        }
        let built = compiled(&[("Base", base), ("Main", &source)]);
        let mut serial = built.artifacts[1].clone();
        let expected = serial
            .compile_ir_for_c(executable_ir_limits())
            .unwrap()
            .into_complete()
            .unwrap();
        for i in 1..=count {
            let entry = name(&format!("pick{i}"));
            assert!(expected.1.decls.iter().any(|decl| decl.name() == &entry));
        }
        for jobs in [2, 3, 4] {
            let mut limits = executable_ir_limits();
            limits.jobs = std::num::NonZeroUsize::new(jobs).unwrap();
            let mut parallel = built.artifacts[1].clone();
            let actual = parallel
                .compile_ir_for_c(limits)
                .unwrap()
                .into_complete()
                .unwrap();
            assert_eq!(actual, expected, "{count} definitions, {jobs} jobs");
            assert_eq!(
                executable_companions(&parallel),
                executable_companions(&serial)
            );
        }
    }
}

#[test]
fn parallel_standalone_writers_preserve_bytes_and_ordered_budget_failures() {
    use fln::source_check::modules::{SourceModuleArtifact, SourceModuleIrError};
    use std::fmt::Write;

    let mut source = String::from("module\nprelude\npublic inductive Value where | left | right\n");
    for i in 0..64 {
        writeln!(
            source,
            "@[expose] public def pick{i} (x : Value) : Value := x"
        )
        .unwrap();
    }
    source.push_str("private def hidden (x : Value) : Value := x\n");
    let built = compiled(&[("Main", &source)]);
    let original = &built.artifacts[0];
    let reports = |artifact: &SourceModuleArtifact| {
        let parts = artifact.companions.as_ref().unwrap();
        [artifact.report, parts.server_report, parts.private_report]
    };
    let mut serial = original.clone();
    let expected = serial
        .compile_ir_for_c(executable_ir_limits())
        .unwrap()
        .into_complete()
        .unwrap();
    assert!(expected.1.decls.len() >= 64);
    let [public, server, private] = reports(&serial);
    assert_eq!(public, server);
    assert!(private.constants > public.constants);
    let distance = |artifact: &SourceModuleArtifact| {
        let base = |bytes: &[u8]| {
            fln_olean::region::OleanView::parse(bytes)
                .unwrap()
                .header
                .base_addr
        };
        base(&artifact.companions.as_ref().unwrap().private) - base(&artifact.bytes)
    };
    assert!(private.file_bytes <= distance(&serial));
    let mut exact = OleanWriteBudget {
        max_bytes: expected.0.report.file_bytes,
        max_objects: expected.0.report.runtime_objects,
    };
    for report in reports(&serial) {
        exact.max_bytes += report.file_bytes;
        exact.max_objects += report.runtime_objects;
    }
    // A successful exact fit can require more than half for one writer.
    for budget in [OleanWriteBudget::default(), exact] {
        for jobs in [2, 3] {
            let mut parallel = executable_ir_limits();
            parallel.jobs = std::num::NonZeroUsize::new(jobs).unwrap();
            parallel.writer.container = budget;
            let mut artifact = original.clone();
            let result = artifact
                .compile_ir_for_c(parallel)
                .unwrap()
                .into_complete()
                .unwrap();
            assert_eq!(result, expected);
            assert_eq!(
                executable_companions(&artifact),
                executable_companions(&serial)
            );
            assert_eq!(reports(&artifact), reports(&serial));
        }
    }
    for budget in [
        OleanWriteBudget {
            max_bytes: expected.0.report.file_bytes - 1,
            ..exact
        },
        OleanWriteBudget {
            max_bytes: exact.max_bytes - 1,
            ..exact
        },
        OleanWriteBudget {
            max_objects: exact.max_objects - 1,
            ..exact
        },
    ] {
        let mut single = executable_ir_limits();
        single.writer.container = budget;
        let reference = original.clone().compile_ir(single).unwrap_err();
        assert_eq!(reference.disposition().0, "resource");
        assert_eq!(
            matches!(reference, SourceModuleIrError::Encode { .. }),
            budget.max_bytes < expected.0.report.file_bytes
        );
        for jobs in [2, 3] {
            let mut parallel = single;
            parallel.jobs = std::num::NonZeroUsize::new(jobs).unwrap();
            let mut artifact = original.clone();
            let error = artifact.compile_ir(parallel).unwrap_err();
            assert_eq!(error.disposition(), reference.disposition());
            assert_eq!(error.to_string(), reference.to_string());
            assert_eq!(
                executable_companions(&artifact),
                executable_companions(original)
            );
            assert_eq!(reports(&artifact), reports(original));
        }
    }

    // The private name alone spans the public and server address ranges.
    // Relocation from the provisional public base must fall back to encoding.
    let padding = "p".repeat(distance(&serial) as usize);
    writeln!(source, "private axiom {padding} : Value").unwrap();
    let built = compiled(&[("Main", &source)]);
    let mut serial = built.artifacts[0].clone();
    let mut parallel = serial.clone();
    let expected = serial
        .compile_ir(executable_ir_limits())
        .unwrap()
        .into_complete()
        .unwrap();
    assert!(reports(&serial)[2].file_bytes > distance(&serial));
    let mut limits = executable_ir_limits();
    limits.jobs = std::num::NonZeroUsize::new(3).unwrap();
    let actual = parallel
        .compile_ir(limits)
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(actual, expected);
    assert_eq!(
        executable_companions(&parallel),
        executable_companions(&serial)
    );
    assert_eq!(reports(&parallel), reports(&serial));
}

pub(super) fn execute_native_ir(
    module: &fln_olean::ir::IrModule,
    entry: &Name,
    arguments: &[u64],
) -> fln::ClosedVmValue {
    let partition_path = std::env::var_os("FLN_BUILTIN_PARTITION")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| {
            fln_core::checked_workspace_root!().join("contracts/builtin_partition.tsv")
        });
    let partition = fln::imported_ir::VerifiedPartition::from_pinned_tsv(
        &std::fs::read_to_string(partition_path).unwrap(),
    )
    .unwrap();
    let users = module
        .decls
        .iter()
        .map(|declaration| declaration.name().clone())
        .collect();
    let arguments: Vec<_> = arguments
        .iter()
        .map(|value| fln::imported_ir::EntryArgument::Nat(fln::imported_ir::IrNat::Small(*value)))
        .collect();
    let executable = fln::imported_ir::compile(
        std::slice::from_ref(module),
        entry,
        &arguments,
        &partition,
        &users,
        Default::default(),
    )
    .unwrap();
    let exit = executable
        .execute(executable_ir_limits().execution.vm, None)
        .outcome
        .into_complete()
        .unwrap();
    fln::closed_vm_value(&exit).unwrap().unwrap()
}

#[test]
fn unused_unary_exports_keep_the_pins_void_entry_and_boxed_adapter() {
    use fln_olean::ir::{IrDecl, IrType};

    let source = r#"prelude
axiom lcVoid : Type
axiom lcErased : Type
inductive Bool where | false | true
inductive Choice where | no | yes
def discard (_x : Choice) : Choice := Choice.yes
def erased (_A : Type) : Choice := Choice.no
def keep (x : Choice) : Choice := x
"#;
    let mut built = compiled(&[("Main", source)]);
    built.artifacts[0]
        .compile_embedded_ir(executable_ir_limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let ir = decode_executable_ir(&built.artifacts[0].bytes);
    for (owner, expected) in [("discard", 1), ("erased", 0)] {
        let reduced = name(&format!("{owner}._redArg"));
        let boxed = Name::str(reduced.clone(), "_boxed");
        for (entry, argument, output) in [
            (&reduced, IrType::Void, IrType::UInt8),
            (&boxed, IrType::Tagged, IrType::Tagged),
        ] {
            assert!(
                ir.decls.iter().any(|decl| matches!(
                    decl,
                    IrDecl::Function { name, params, result, .. }
                        if name == entry && result == &output
                            && matches!(params.as_slice(), [p] if p.ty == argument && !p.borrow)
                )),
                "{entry:?}"
            );
        }
        assert_eq!(
            execute_native_ir(&ir, &boxed, &[0]),
            fln::ClosedVmValue::Scalar(expected),
        );
    }
    for absent in ["keep._redArg", "keep._redArg._boxed"] {
        assert!(!ir.decls.iter().any(|d| d.name() == &name(absent)));
    }
}

#[test]
fn private_unsafe_definitions_export_checked_ir_without_changing_logical_safety() {
    use fln_env::constants::{ConstantInfo, DefinitionSafety};
    use fln_olean::ir::{IrDecl, IrType};

    let mut built = compiled(&[(
        "Main",
        "module\nprelude\n\
         public inductive Value where | left | right\n\
         private unsafe def runtime (_ignored : Value) (actual : Value) : Value := actual\n",
    )]);
    let original = built
        .checked
        .checked
        .engine
        .environment()
        .constants()
        .find_map(|(_, constant)| match constant {
            ConstantInfo::Defn(definition) if definition.safety == DefinitionSafety::Unsafe => {
                Some(constant.clone())
            }
            _ => None,
        })
        .unwrap();
    let target = original.name().clone();
    assert!(fln_elab::source::scope::SourceScope::is_private_name(
        &target
    ));
    let mut compile_only = executable_ir_limits();
    compile_only.execution.vm.max_steps = 0;
    let encoded = built.artifacts[0]
        .compile_ir(compile_only)
        .unwrap()
        .into_complete()
        .unwrap();
    let module = decode_executable_ir(&encoded.bytes);
    let IrDecl::Function { params, result, .. } = module
        .decls
        .iter()
        .find(|declaration| declaration.name() == &target)
        .unwrap()
    else {
        panic!("unsafe source definition has an executable entry");
    };
    assert_eq!(params.len(), 2);
    assert!(params.iter().all(|parameter| parameter.ty == IrType::UInt8));
    assert_eq!(*result, IrType::UInt8);
    assert_eq!(
        execute_native_ir(&module, &target, &[0, 1]),
        fln::ClosedVmValue::Scalar(1)
    );
    assert_eq!(
        execute_native_ir(&module, &Name::str(target.clone(), "_redArg"), &[1]),
        fln::ClosedVmValue::Scalar(1)
    );

    let receipt = imported(&built);
    let consumer = name("Consumer");
    let projected = receipt
        .check_source_modules(
            &[SourceModuleInput {
                name: &consumer,
                source: b"module\nprelude\nimport Main\n",
            }],
            &consumer,
            &KVMap::new(),
            limits(),
            None,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert!(!projected.checked.engine.environment().contains(&target));
    let complete = receipt
        .check_source_modules(
            &[SourceModuleInput {
                name: &consumer,
                source: b"module\nprelude\nimport all Main\n",
            }],
            &consumer,
            &KVMap::new(),
            limits(),
            None,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(
        complete.checked.engine.environment().find(&target),
        Some(&original),
        "physical reimport preserves the checked unsafe declaration"
    );

    let published = executable_companions(&built.artifacts[0]);
    let mut exhausted = executable_ir_limits();
    exhausted.compiler.max_work = 0;
    let error = built.artifacts[0].compile_ir(exhausted).unwrap_err();
    assert_eq!(error.disposition().0, "resource");
    assert_eq!(executable_companions(&built.artifacts[0]), published);
}

const REPLACEMENT_IR_SOURCE: &str = concat!(
    "module\nprelude\n",
    "public inductive Bridge.Value where | left | right\n",
    "namespace Bridge\n",
    "private unsafe def runtime (_ignored : Value) (actual : Value) : Value := actual\n",
    "public section\n",
    "@[implemented_by runtime] def logical (x y : Value) : Value := x\n",
    "@[implemented_by runtime] opaque logicalOpaque (x y : Value) : Value := x\n",
    "@[implemented_by logical] def chained (x y : Value) : Value := x\n",
    "@[implemented_by runtime] noncomputable def marked (x y : Value) : Value := x\n",
    "def result : Value := logical Value.left Value.right\n",
    "def opaqueResult : Value := logicalOpaque Value.left Value.right\n",
    "def chainedResult : Value := chained Value.left Value.right\n",
    "end\nend Bridge\n",
);

const EXPOSED_REPLACEMENT_IR_SOURCE: &str = concat!(
    "module\nprelude\n",
    "public inductive Exposed.Value where | left | right\n",
    "namespace Exposed\n",
    "private unsafe def runtime (_ignored actual : Value) : Value := actual\n",
    "@[expose, implemented_by runtime] public def logical (x y : Value) : Value := x\n",
    "@[implemented_by runtime, expose] public abbrev abbreviated (x y : Value) : Value := x\n",
    "@[expose, implemented_by runtime] public opaque logicalOpaque (x y : Value) : Value := x\n",
    "@[expose, implemented_by runtime] public unsafe def unsafeLogical (x y : Value) : Value := x\n",
    "@[expose, implemented_by runtime] public unsafe def unsafeRecursive (x y : Value) : Value := unsafeRecursive x y\n",
    "public def result : Value := logical Value.left Value.right\n",
    "public def abbrevResult : Value := abbreviated Value.left Value.right\n",
    "public def opaqueResult : Value := logicalOpaque Value.left Value.right\n",
    "public unsafe def unsafeResult : Value := unsafeLogical Value.left Value.right\n",
    "public unsafe def unsafeRecursiveResult : Value := unsafeRecursive Value.left Value.right\n",
    "end Exposed\n",
);

#[test]
fn exposed_private_replacements_execute_through_exported_ir() {
    let mut built = compiled(&[("Main", EXPOSED_REPLACEMENT_IR_SOURCE)]);
    let encoded = built.artifacts[0]
        .compile_ir(executable_ir_limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let module = decode_executable_ir(&encoded.bytes);
    for entry in [
        "Exposed.result",
        "Exposed.abbrevResult",
        "Exposed.opaqueResult",
        "Exposed.unsafeResult",
        "Exposed.unsafeRecursiveResult",
    ] {
        assert_eq!(
            execute_native_ir(&module, &name(entry), &[]),
            fln::ClosedVmValue::Scalar(1),
            "{entry} must use the private implementation, which returns the second argument"
        );
    }
}

#[test]
fn exposed_public_bodies_keep_private_executable_replacements_through_artifacts() {
    let built = compiled(&[("Main", EXPOSED_REPLACEMENT_IR_SOURCE)]);
    let target = ImplementedByTable::read(built.checked.checked.engine.environment())
        .unwrap()
        .implementation(&name("Exposed.logical"))
        .unwrap()
        .clone();
    assert!(fln_elab::source::scope::SourceScope::is_private_name(
        &target
    ));
    let receipt = imported(&built);
    let consumer = name("Consumer");
    // These dependent proofs use only the exposed logical bodies, which return
    // the first argument. Selecting the runtime replacement in logical checking
    // would make both statements ill-typed.
    let source = concat!(
        "module\nprelude\npublic import Main\n",
        "public def logicalBody (P : Exposed.Value -> Prop) (h : P Exposed.Value.left) : ",
        "P (Exposed.logical Exposed.Value.left Exposed.Value.right) := h\n",
        "public def abbrevBody (P : Exposed.Value -> Prop) (h : P Exposed.Value.left) : ",
        "P (Exposed.abbreviated Exposed.Value.left Exposed.Value.right) := h\n",
        "public unsafe def unsafeUse : Exposed.Value := ",
        "Exposed.unsafeLogical Exposed.Value.left Exposed.Value.right\n",
        "public unsafe def recursiveUse : Exposed.Value := ",
        "Exposed.unsafeRecursive Exposed.Value.left Exposed.Value.right\n",
    );
    let projected = receipt
        .check_source_modules(
            &[SourceModuleInput {
                name: &consumer,
                source: source.as_bytes(),
            }],
            &consumer,
            &KVMap::new(),
            limits(),
            None,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let environment = projected.checked.engine.environment();
    assert!(!environment.contains(&target));
    for owner in ["Exposed.logical", "Exposed.abbreviated"] {
        assert!(matches!(
            environment.find(&name(owner)),
            Some(fln_env::constants::ConstantInfo::Defn(_))
        ));
    }
    for owner in ["Exposed.unsafeLogical", "Exposed.unsafeRecursive"] {
        assert!(matches!(
            environment.find(&name(owner)),
            Some(fln_env::constants::ConstantInfo::Defn(definition))
                if definition.safety == fln_env::constants::DefinitionSafety::Unsafe
        ));
    }
    let replacements = ImplementedByTable::read(environment).unwrap();
    for owner in [
        "Exposed.logical",
        "Exposed.abbreviated",
        "Exposed.logicalOpaque",
        "Exposed.unsafeLogical",
        "Exposed.unsafeRecursive",
    ] {
        assert_eq!(replacements.implementation(&name(owner)), Some(&target));
    }
    let before = receipt.engine.logical_root(&KVMap::new());
    // Unsafe consumers isolate visibility failures from the target's safety.
    // Safe consumers separately prove that replacement metadata cannot make an
    // exported unsafe owner usable by a safe logical definition.
    for (safety, requested) in [
        ("unsafe ", "Exposed.runtime".to_owned()),
        ("unsafe ", target.to_display_string()),
        ("", "Exposed.unsafeLogical".to_owned()),
        ("", "Exposed.unsafeRecursive".to_owned()),
    ] {
        let source = format!(
            "module\nprelude\npublic import Main\n\
             public {safety}def leak : Exposed.Value := \
             {requested} Exposed.Value.left Exposed.Value.right\n"
        );
        let error = receipt
            .check_source_modules(
                &[SourceModuleInput {
                    name: &consumer,
                    source: source.as_bytes(),
                }],
                &consumer,
                &KVMap::new(),
                limits(),
                None,
            )
            .unwrap_err();
        assert_eq!(error.disposition().2, 1, "{requested}: {error:?}");
        assert_eq!(receipt.engine.logical_root(&KVMap::new()), before);
    }
}

#[test]
fn exposed_private_replacements_preserve_signature_and_logical_visibility_checks() {
    let engine = Engine::builder().build_empty();
    let before = engine.logical_root(&KVMap::new());
    for safety in ["", "unsafe "] {
        for (body, signature_error) in [
            (
                format!(
                    "private unsafe def runtime (A : Type) (x : A) : A := x\n\
                     @[expose, implemented_by runtime] public {safety}def logical \
                     (A : Type) (x y : A) : A := x\n"
                ),
                true,
            ),
            (
                format!(
                    "private unsafe def runtime.{{u,v}} (A : Sort u) (B : Sort v) (x y : A) : A := y\n\
                     @[expose, implemented_by runtime] public {safety}def logical.{{u}} \
                     (A : Sort u) (B : Sort u) (x y : A) : A := x\n"
                ),
                true,
            ),
            (
                format!(
                    "private def hidden (A : Type) (x y : A) : A := y\n\
                     private unsafe def runtime (A : Type) (x y : A) : A := y\n\
                     @[expose, implemented_by runtime] public {safety}def logical \
                     (A : Type) (x y : A) : A := hidden A x y\n"
                ),
                false,
            ),
        ] {
            let source = format!(
                "module\nprelude\npublic axiom lcAny : Type\npublic axiom lcErased : Type\n{body}"
            );
            let error =
                build(&engine, &[("Main", &source)], OleanWriteBudget::default()).unwrap_err();
            assert_eq!(error.disposition().2, 1, "{source}: {error:?}");
            if signature_error {
                assert!(
                    format!("{error:?}").contains("InvalidSignature"),
                    "{error:?}"
                );
            }
            assert_eq!(engine.logical_root(&KVMap::new()), before);
            assert!(engine.environment().is_empty());
        }
    }
}

#[test]
fn executable_replacements_schedule_private_targets_and_preserve_logical_interfaces() {
    use fln_olean::ir::IrDecl;

    let mut built = compiled(&[("Main", REPLACEMENT_IR_SOURCE)]);
    let before = fln::decode_olean_artifact(
        &built.artifacts[0].bytes,
        fln::OleanDecodeLimits::new(4 << 20),
    )
    .unwrap()
    .constants;
    let registrations = metadata(&built.artifacts[0].bytes).implemented_by;
    let target = ImplementedByTable::read(built.checked.checked.engine.environment())
        .unwrap()
        .implementation(&name("Bridge.logical"))
        .unwrap()
        .clone();
    let encoded = built.artifacts[0]
        .compile_ir(executable_ir_limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let module = decode_executable_ir(&encoded.bytes);
    for owner in [
        "Bridge.logical",
        "Bridge.logicalOpaque",
        "Bridge.chained",
        "Bridge.marked",
    ] {
        for suffix in ["", "._boxed", "._redArg", "._redArg._boxed"] {
            let omitted = name(&format!("{owner}{suffix}"));
            assert!(
                module.decls.iter().all(|entry| entry.name() != &omitted),
                "a replaced logical owner has no executable entry: {omitted:?}"
            );
        }
    }
    assert_eq!(
        module
            .decls
            .iter()
            .filter(|entry| entry.name() == &target)
            .count(),
        1,
        "shared implementation targets are compiled once"
    );
    let reduced = Name::str(target.clone(), "_redArg");
    let IrDecl::Function { params, .. } = module
        .decls
        .iter()
        .find(|entry| entry.name() == &reduced)
        .unwrap()
    else {
        panic!("implementation reduced-argument entry");
    };
    assert_eq!(params.len(), 1);
    for entry in [
        "Bridge.result",
        "Bridge.opaqueResult",
        "Bridge.chainedResult",
    ] {
        assert_eq!(
            execute_native_ir(&module, &name(entry), &[]),
            fln::ClosedVmValue::Scalar(1),
            "{entry} must execute the replacement, not its different logical body"
        );
    }
    assert_eq!(
        execute_native_ir(&module, &target, &[0, 1]),
        fln::ClosedVmValue::Scalar(1)
    );
    assert_eq!(
        execute_native_ir(&module, &reduced, &[1]),
        fln::ClosedVmValue::Scalar(1)
    );
    assert_eq!(
        fln::decode_olean_artifact(
            &built.artifacts[0].bytes,
            fln::OleanDecodeLimits::new(4 << 20),
        )
        .unwrap()
        .constants,
        before
    );
    assert_eq!(
        metadata(&built.artifacts[0].bytes).implemented_by,
        registrations,
        "code generation does not flatten or rewrite logical attributes"
    );

    let receipt = imported(&built);
    let consumer = name("Consumer");
    let projected = receipt
        .check_source_modules(
            &[SourceModuleInput {
                name: &consumer,
                source: b"module\nprelude\npublic import Main\n",
            }],
            &consumer,
            &KVMap::new(),
            limits(),
            None,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let environment = projected.checked.engine.environment();
    assert!(!environment.contains(&target));
    assert_eq!(
        ImplementedByTable::read(environment)
            .unwrap()
            .implementation(&name("Bridge.chained")),
        Some(&target)
    );
}

const EXTERN_IR_SOURCE: &str = r##"module
prelude
public inductive ExternalValue where | left | right
public inductive ExternalProof : Prop where | intro
public section
axiom logicalFallback : ExternalValue
@[extern "fln_foreign_axiom"] axiom foreignAxiom : ExternalValue -> ExternalValue
@[extern "old", extern c inline "#1" cpp "foreign_λ"]
def foreignBody (_unused actual : ExternalValue) : ExternalValue := logicalFallback
@[extern] opaque foreignOpaque (value : ExternalValue) : ExternalValue := value
@[extern "fln_foreign_nullary"] opaque foreignNullary : ExternalValue := ExternalValue.left
@[extern "fln_foreign_proof"] axiom foreignProof : ExternalProof
@[extern "fln_foreign_former"] def foreignFormer : Type := ExternalValue
@[extern "fln_foreign_noncomputable"]
noncomputable def foreignNoncomputable (value : ExternalValue) : ExternalValue := value
end
@[extern "fln_private_foreign"] private axiom privateForeign : ExternalValue -> ExternalValue
"##;

#[test]
fn extern_exports_use_checked_headers_without_compiling_or_evaluating_fallbacks() {
    use fln_env::constants::ConstantInfo;
    use fln_olean::ir::{IrDecl, IrExpr, IrExternEntry, IrStmt, IrType};

    let mut built = compiled(&[("Main", EXTERN_IR_SOURCE)]);
    let original_constants = fln::decode_olean_artifact(
        &built.artifacts[0].bytes,
        fln::OleanDecodeLimits::new(4 << 20),
    )
    .unwrap()
    .constants;
    let original_metadata = metadata(&built.artifacts[0].bytes);
    let private_name = built
        .checked
        .checked
        .engine
        .environment()
        .constants()
        .find_map(|(_, constant)| {
            (matches!(constant, ConstantInfo::Axiom(_))
                && fln_elab::source::scope::SourceScope::is_private_name(constant.name()))
            .then(|| constant.name().clone())
        })
        .unwrap();
    let mut compile_only = executable_ir_limits();
    compile_only.execution.vm.max_steps = 0;
    let encoded = built.artifacts[0]
        .compile_ir(compile_only)
        .unwrap()
        .into_complete()
        .unwrap();
    let module = decode_executable_ir(&encoded.bytes);
    for (declaration, arity, entries) in [
        (
            name("foreignAxiom"),
            1,
            vec![IrExternEntry::Standard {
                backend: name("all"),
                function: "fln_foreign_axiom".into(),
            }],
        ),
        (
            name("foreignBody"),
            2,
            vec![
                IrExternEntry::Inline {
                    backend: name("c"),
                    pattern: "#1".into(),
                },
                IrExternEntry::Standard {
                    backend: name("cpp"),
                    function: "foreign_λ".into(),
                },
            ],
        ),
        (
            name("foreignOpaque"),
            1,
            vec![IrExternEntry::Adhoc {
                backend: name("all"),
            }],
        ),
        (
            name("foreignNullary"),
            0,
            vec![IrExternEntry::Standard {
                backend: name("all"),
                function: "fln_foreign_nullary".into(),
            }],
        ),
        (
            private_name.clone(),
            1,
            vec![IrExternEntry::Standard {
                backend: name("all"),
                function: "fln_private_foreign".into(),
            }],
        ),
    ] {
        let IrDecl::Extern {
            params,
            result,
            entries: actual,
            ..
        } = module
            .decls
            .iter()
            .find(|candidate| candidate.name() == &declaration)
            .unwrap_or_else(|| panic!("missing native extern {declaration:?}"))
        else {
            panic!("extern body was compiled instead of retaining its native binding");
        };
        assert_eq!(params.len(), arity, "{declaration:?}");
        assert!(
            params
                .iter()
                .all(|parameter| parameter.ty == IrType::UInt8 && !parameter.borrow),
            "{declaration:?}: {params:?}"
        );
        assert_eq!(*result, IrType::UInt8, "{declaration:?}");
        assert_eq!(actual, &entries, "{declaration:?}");
        assert!(
            !module.decls.iter().any(|candidate| {
                candidate.name() == &Name::str(declaration.clone(), "_redArg")
            }),
            "extern arguments are fixed by their header, even when the fallback ignores them"
        );
        let boxed = Name::str(declaration.clone(), "_boxed");
        let wrapper = module
            .decls
            .iter()
            .find(|candidate| candidate.name() == &boxed);
        if arity == 0 {
            assert!(wrapper.is_none(), "the pin has no nullary boxed adapter");
        } else {
            let Some(IrDecl::Function {
                params,
                result,
                body,
                ..
            }) = wrapper
            else {
                panic!("a non-nullary extern requires an owned boxed adapter");
            };
            assert_eq!(params.len(), arity);
            assert!(
                params
                    .iter()
                    .all(|parameter| parameter.ty == IrType::Tagged && !parameter.borrow)
            );
            assert_eq!(*result, IrType::Tagged);
            assert!(body.stmts.iter().any(|statement| {
                matches!(statement,
                    IrStmt::VDecl { expr: IrExpr::Fap { function, .. }, .. }
                        if function == &declaration)
            }));
        }
        let artifact = &built.artifacts[0];
        let companions = artifact.companions.as_ref().unwrap();
        for (bytes, includes_private) in [
            (artifact.bytes.as_slice(), false),
            (companions.server.as_slice(), false),
            (companions.private.as_slice(), true),
        ] {
            let logical_ir = decode_executable_ir(bytes);
            for expected in module
                .decls
                .iter()
                .filter(|candidate| candidate.name() == &declaration || candidate.name() == &boxed)
            {
                let actual = logical_ir
                    .decls
                    .iter()
                    .find(|candidate| candidate.name() == expected.name());
                if declaration == private_name && !includes_private {
                    assert!(
                        actual.is_none(),
                        "private extern leaked into public compiler metadata"
                    );
                } else {
                    assert_eq!(
                        actual,
                        Some(expected),
                        "extern interface or boxed body was lost in a logical companion"
                    );
                }
            }
        }
    }
    for omitted in [
        "logicalFallback",
        "foreignProof",
        "foreignFormer",
        "foreignNoncomputable",
    ] {
        assert!(
            module.decls.iter().all(|declaration| {
                declaration.name() != &name(omitted)
                    && declaration.name() != &name(&format!("{omitted}._boxed"))
            }),
            "{omitted} must remain logically available without executable code"
        );
    }
    assert_eq!(
        fln::decode_olean_artifact(
            &built.artifacts[0].bytes,
            fln::OleanDecodeLimits::new(4 << 20),
        )
        .unwrap()
        .constants,
        original_constants
    );
    assert_eq!(
        metadata(&built.artifacts[0].bytes).externs,
        original_metadata.externs
    );
    let receipt = imported(&built);
    let consumer = name("Consumer");
    let projected = receipt
        .check_source_modules(
            &[SourceModuleInput {
                name: &consumer,
                source: b"module\nprelude\nimport Main\n",
            }],
            &consumer,
            &KVMap::new(),
            limits(),
            None,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let environment = projected.checked.engine.environment();
    assert!(
        !environment.contains(&private_name),
        "compiler signatures do not expose private logical declarations"
    );
    assert!(matches!(
        environment.find(&name("foreignAxiom")),
        Some(ConstantInfo::Axiom(_))
    ));
}

#[test]
fn extern_precedence_preserves_the_owner_and_its_independent_replacement_target() {
    use fln_olean::ir::{IrDecl, IrExternEntry, IrType};

    let source = concat!(
        "module\nprelude\n",
        "public inductive Value where | left | right\n",
        "private unsafe def runtime (x y : Value) : Value := y\n",
        "@[extern \"foreign_logical\", implemented_by runtime] ",
        "public def logical (x y : Value) : Value := x\n",
    );
    let mut built = compiled(&[("Main", source)]);
    let target = ImplementedByTable::read(built.checked.checked.engine.environment())
        .unwrap()
        .implementation(&name("logical"))
        .unwrap()
        .clone();
    let before = metadata(&built.artifacts[0].bytes);
    let mut compile_only = executable_ir_limits();
    compile_only.execution.vm.max_steps = 0;
    let encoded = built.artifacts[0]
        .compile_ir(compile_only)
        .unwrap()
        .into_complete()
        .unwrap();
    let module = decode_executable_ir(&encoded.bytes);
    let IrDecl::Extern {
        params,
        result,
        entries,
        ..
    } = module
        .decls
        .iter()
        .find(|declaration| declaration.name() == &name("logical"))
        .unwrap()
    else {
        panic!("extern selection must precede implemented_by");
    };
    assert_eq!(params.len(), 2);
    assert!(params.iter().all(|parameter| parameter.ty == IrType::UInt8));
    assert_eq!(*result, IrType::UInt8);
    assert_eq!(
        entries,
        &[IrExternEntry::Standard {
            backend: name("all"),
            function: "foreign_logical".into(),
        }]
    );
    assert!(module.decls.iter().any(|declaration| {
        matches!(declaration, IrDecl::Function { name, .. } if name == &target)
    }));
    assert!(module.decls.iter().any(|declaration| {
        matches!(declaration, IrDecl::Function { name: declaration, .. }
            if declaration == &name("logical._boxed"))
    }));
    let after = metadata(&built.artifacts[0].bytes);
    assert_eq!(after.implemented_by, before.implemented_by);
    assert_eq!(after.externs, before.externs);
}

#[test]
fn unsupported_extern_abis_and_exhaustion_leave_all_companions_unchanged() {
    let mut unsupported = compiled(&[(
        "Main",
        "module\nprelude\n\
         public axiom lcAny : Type\npublic axiom lcErased : Type\n\
         @[extern \"foreign_dependent\"] public axiom dependent (A : Type) : A -> A\n",
    )]);
    let before = executable_companions(&unsupported.artifacts[0]);
    let error = unsupported.artifacts[0]
        .compile_ir(executable_ir_limits())
        .unwrap_err();
    assert_eq!(error.disposition().0, "unsupported", "{error}");
    assert_eq!(executable_companions(&unsupported.artifacts[0]), before);

    let mut built = compiled(&[("Main", EXTERN_IR_SOURCE)]);
    let before = executable_companions(&built.artifacts[0]);
    let mut work = executable_ir_limits();
    work.compiler.max_work = 0;
    let mut entries = executable_ir_limits();
    entries.writer.max_entries = 1;
    for exhausted in [work, entries] {
        let error = built.artifacts[0].compile_ir(exhausted).unwrap_err();
        assert_eq!(error.disposition().0, "resource", "{error}");
        assert_eq!(executable_companions(&built.artifacts[0]), before);
    }
    // Resource exhaustion never replaces the original checked compiler input.
    built.artifacts[0]
        .compile_ir(executable_ir_limits())
        .unwrap()
        .into_complete()
        .unwrap();
}

#[test]
fn extern_abi_retains_borrows_erased_slots_and_tagged_return_contracts() {
    use fln_olean::ir::{IrDecl, IrExpr, IrStmt, IrType};

    let mut built = compiled(&[(
        "Main",
        "module\nprelude\n\
         public axiom lcAny : Type\npublic axiom lcErased : Type\n\
         public inductive Value where | left | right\n\
         public inductive Proof : Prop where | intro\n\
         public inductive Packet where | empty | pair (first second : Packet) \
         | taggedPair (first second : Packet)\n\
         @[extern \"foreign_borrowed\"] public axiom borrowed (value : @&Packet) : Packet\n\
         @[extern \"foreign_erased\"] public axiom erased (A : Type) \
         (proof : Proof) (value : Value) : Value\n\
         @[extern \"foreign_tagged\", tagged_return] public def tagged \
         (value : Packet) : Packet := value\n\
         @[extern \"foreign_late\"] public def late (value : Packet) : Packet := value\n\
         attribute [tagged_return] late\n\
         @[extern \"foreign_late_scalar\"] public def lateScalar (value : Value) : Value := value\n\
         attribute [tagged_return] lateScalar\n\
         attribute [extern \"foreign_pair\", tagged_return] Packet.pair\n\
         attribute [tagged_return, extern \"foreign_tagged_pair\"] Packet.taggedPair\n",
    )]);
    let mut compile_only = executable_ir_limits();
    compile_only.execution.vm.max_steps = 0;
    let encoded = built.artifacts[0]
        .compile_ir(compile_only)
        .unwrap()
        .into_complete()
        .unwrap();
    let module = decode_executable_ir(&encoded.bytes);
    for (declaration, parameter_types, borrows, result_type) in [
        (
            "borrowed",
            vec![IrType::TObject],
            vec![true],
            IrType::TObject,
        ),
        (
            "erased",
            vec![IrType::Erased, IrType::Erased, IrType::UInt8],
            vec![false, false, false],
            IrType::UInt8,
        ),
        ("tagged", vec![IrType::TObject], vec![false], IrType::Tagged),
        ("late", vec![IrType::TObject], vec![false], IrType::TObject),
        (
            "lateScalar",
            vec![IrType::UInt8],
            vec![false],
            IrType::UInt8,
        ),
        (
            "Packet.pair",
            vec![IrType::TObject, IrType::TObject],
            vec![false, false],
            IrType::TObject,
        ),
        (
            "Packet.taggedPair",
            vec![IrType::TObject, IrType::TObject],
            vec![false, false],
            IrType::Tagged,
        ),
    ] {
        let IrDecl::Extern { params, result, .. } = module
            .decls
            .iter()
            .find(|candidate| candidate.name() == &name(declaration))
            .unwrap()
        else {
            panic!("missing checked extern ABI for {declaration}");
        };
        assert_eq!(
            params
                .iter()
                .map(|parameter| parameter.ty.clone())
                .collect::<Vec<_>>(),
            parameter_types,
            "{declaration}"
        );
        assert_eq!(
            params
                .iter()
                .map(|parameter| parameter.borrow)
                .collect::<Vec<_>>(),
            borrows,
            "{declaration}"
        );
        assert_eq!(*result, result_type, "{declaration}");
        let IrDecl::Function { params, body, .. } = module
            .decls
            .iter()
            .find(|candidate| candidate.name() == &name(&format!("{declaration}._boxed")))
            .unwrap()
        else {
            panic!("missing owned adapter for {declaration}");
        };
        assert!(params.iter().all(|parameter| !parameter.borrow));
        assert!(body.stmts.iter().any(|statement| {
            matches!(statement,
                IrStmt::VDecl { expr: IrExpr::Fap { function, .. }, .. }
                    if function == &name(declaration))
        }));
    }
}

/// Never read a companion left by an earlier invocation with the same PID.
fn consumer_directory() -> fln_core::scratch::ScratchRoot {
    fln_core::scratch::ScratchRoot::suite("ir-consumer").unwrap()
}

#[test]
fn the_pin_compiles_fresh_consumers_of_native_extern_ir() {
    use fln_olean::ir::{IrDecl, IrExpr, IrStmt};
    use std::path::Path;
    use std::process::Command;

    let Some(lean) =
        std::env::var_os("FLN_REFERENCE_LEAN").or_else(|| std::env::var_os("FLN_REFERENCE_BIN"))
    else {
        assert_ne!(std::env::var("FLN_REQUIRE_REFERENCE").as_deref(), Ok("1"));
        eprintln!("SKIP: native extern consumer requires the exact pin");
        return;
    };
    let identity = Command::new(&lean).arg("--githash").output().unwrap();
    assert!(identity.status.success(), "{identity:?}");
    assert_eq!(
        String::from_utf8(identity.stdout).unwrap().trim(),
        fln::OLEAN_PIN_COMMIT
    );
    let source = concat!(
        "module\nprelude\n",
        "public inductive Value where | left | right\n",
        "private unsafe def runtime (_ignored actual : Value) : Value := actual\n",
        "@[extern \"fln_foreign_value\"] ",
        "public def logical (x y : Value) : Value := x\n",
        // Combining `@[extern]` and `@[implemented_by]` still records an
        // `IrDecl::Extern` in `Main.ir`, while Lean's LCNF `SimpValue` rewrites
        // consumer calls to `implemented_by` first. Test both forms explicitly.
        "@[extern \"fln_foreign_value\", implemented_by runtime] ",
        "public def logicalWithImpl (x y : Value) : Value := x\n",
    );
    let directory = consumer_directory();
    let compile = |directory: &Path, file: &str, emit_c: bool| {
        let output_name = file.replace(".lean", ".olean");
        let mut command = Command::new(&lean);
        command
            .current_dir(directory)
            .env("LEAN_PATH", directory)
            .args(["-j", "1", "-o", &output_name]);
        if emit_c {
            command.args(["-c", &file.replace(".lean", ".c")]);
        }
        let output = command.arg(file).output().unwrap();
        assert!(output.status.success(), "{file}: {output:?}");
        assert!(output.stderr.is_empty(), "{file}: {output:?}");
    };
    let reference = directory.join("reference");
    std::fs::create_dir_all(&reference).unwrap();
    std::fs::write(reference.join("Main.lean"), source).unwrap();
    compile(&reference, "Main.lean", false);
    let reference_ir = decode_executable_ir_file(&reference.join("Main.ir"));

    let mut built = compiled(&[("Main", source)]);
    let mut compile_only = executable_ir_limits();
    compile_only.execution.vm.max_steps = 0;
    let encoded = built.artifacts[0]
        .compile_ir(compile_only)
        .unwrap()
        .into_complete()
        .unwrap();
    let native_ir = decode_executable_ir(&encoded.bytes);
    let extern_shape = |module: &fln_olean::ir::IrModule, target: &str| {
        let IrDecl::Extern {
            params,
            result,
            entries,
            ..
        } = module
            .decls
            .iter()
            .find(|declaration| declaration.name() == &name(target))
            .unwrap()
        else {
            panic!("the external entry must take precedence over its logical replacement");
        };
        (
            params
                .iter()
                .map(|parameter| (parameter.ty.clone(), parameter.borrow))
                .collect::<Vec<_>>(),
            result.clone(),
            entries.clone(),
        )
    };
    assert_eq!(
        extern_shape(&native_ir, "logical"),
        extern_shape(&reference_ir, "logical")
    );
    assert_eq!(
        extern_shape(&native_ir, "logicalWithImpl"),
        extern_shape(&reference_ir, "logicalWithImpl")
    );
    let native = directory.join("native");
    std::fs::create_dir_all(&native).unwrap();
    let artifact = &built.artifacts[0];
    let companions = artifact.companions.as_ref().unwrap();
    std::fs::write(native.join("Main.olean"), &artifact.bytes).unwrap();
    std::fs::write(native.join("Main.olean.server"), &companions.server).unwrap();
    std::fs::write(native.join("Main.olean.private"), &companions.private).unwrap();
    let ir_sig = fln::source_check::modules::empty_ir_sig_bytes(&artifact.name, 1 << 20).unwrap();
    std::fs::write(native.join("Main.ir.sig"), ir_sig).unwrap();
    std::fs::write(native.join("Main.ir"), &encoded.bytes).unwrap();

    // No provider source exists in the native directory. The consumer must
    // obtain its calling conventions from the emitted logical/IR artifact family.
    let consumer = concat!(
        "module\npublic import Main\n",
        "public def direct (x y : Value) : Value := logical x y\n",
        "@[noinline] public def applyValue (f : Value -> Value) ",
        "(x : Value) : Value := f x\n",
        "public def partialCall (x : Value) : Value := ",
        "applyValue (logical Value.left) x\n",
    );
    for directory in [&reference, &native] {
        std::fs::write(directory.join("Consumer.lean"), consumer).unwrap();
        compile(directory, "Consumer.lean", true);
        let consumer_ir = decode_executable_ir_file(&directory.join("Consumer.ir"));
        let IrDecl::Function { body, .. } = consumer_ir
            .decls
            .iter()
            .find(|declaration| declaration.name() == &name("direct"))
            .unwrap()
        else {
            panic!("fresh consumer must compile the direct call");
        };
        assert!(body.bodies().into_iter().any(|body| {
            body.stmts.iter().any(|statement| {
                matches!(statement,
                    IrStmt::VDecl { expr: IrExpr::Fap { function, args }, .. }
                        if function == &name("logical") && args.len() == 2)
            })
        }));
        let emitted_c = std::fs::read_to_string(directory.join("Consumer.c")).unwrap();
        assert!(
            emitted_c.lines().any(|line| {
                line.contains("= fln_foreign_value(")
                    || line.trim_start().starts_with("return fln_foreign_value(")
            }),
            "fresh C emission must contain an external call, not merely its prototype"
        );
    }
}

#[test]
fn unsupported_replacement_exports_leave_all_companions_unchanged() {
    let cases = [
        (
            concat!(
                "module\nprelude\n",
                "public inductive Value where | left | right\n",
                "private unsafe def runtime (x y : Value) : Value := y\n",
                "@[implemented_by runtime] private unsafe def middle (x y : Value) : Value := x\n",
                "@[implemented_by middle] public def logical (x y : Value) : Value := x\n",
            )
            .to_owned(),
            "private intermediate executable replacement is not exported",
        ),
        (
            format!(
                "{REPLACEMENT_IR_SOURCE}\
                 public def unsupported (_f : Bridge.Value -> Bridge.Value) \
                 (x : Bridge.Value) : Bridge.Value := x\n"
            ),
            "unused higher-order source parameter",
        ),
    ];
    for (source, expected) in cases {
        let mut built = compiled(&[("Main", &source)]);
        let before = executable_companions(&built.artifacts[0]);
        let error = built.artifacts[0]
            .compile_ir(executable_ir_limits())
            .unwrap_err();
        assert_eq!(error.disposition().0, "unsupported", "{error}");
        assert!(error.to_string().contains(expected), "{error}");
        assert_eq!(executable_companions(&built.artifacts[0]), before);
    }
}

#[test]
fn the_pin_compiles_consumers_of_private_native_replacement_ir() {
    use fln_olean::ir::{IrArg, IrBody, IrDecl, IrExpr, IrLit, IrNat, IrStmt, IrTerminal};
    use std::path::Path;
    use std::process::Command;

    let Some(lean) =
        std::env::var_os("FLN_REFERENCE_LEAN").or_else(|| std::env::var_os("FLN_REFERENCE_BIN"))
    else {
        assert_ne!(std::env::var("FLN_REQUIRE_REFERENCE").as_deref(), Ok("1"));
        eprintln!("SKIP: executable replacement consumer requires the exact pin");
        return;
    };
    let identity = Command::new(&lean).arg("--githash").output().unwrap();
    assert!(identity.status.success(), "{identity:?}");
    assert_eq!(
        String::from_utf8(identity.stdout).unwrap().trim(),
        fln::OLEAN_PIN_COMMIT
    );
    let directory = consumer_directory();
    let compile = |directory: &Path, file: &str| {
        let output_name = file.replace(".lean", ".olean");
        let output = Command::new(&lean)
            .current_dir(directory)
            .env("LEAN_PATH", directory)
            .args(["-j", "1", "-o", &output_name, file])
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
    };
    let reference = directory.join("reference");
    std::fs::create_dir_all(&reference).unwrap();
    std::fs::write(reference.join("Main.lean"), REPLACEMENT_IR_SOURCE).unwrap();
    compile(&reference, "Main.lean");

    let mut built = compiled(&[("Main", REPLACEMENT_IR_SOURCE)]);
    let target = ImplementedByTable::read(built.checked.checked.engine.environment())
        .unwrap()
        .implementation(&name("Bridge.logical"))
        .unwrap()
        .clone();
    let encoded = built.artifacts[0]
        .compile_ir(executable_ir_limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let native = directory.join("native");
    std::fs::create_dir_all(&native).unwrap();
    let artifact = &built.artifacts[0];
    let companions = artifact.companions.as_ref().unwrap();
    std::fs::write(native.join("Main.olean"), &artifact.bytes).unwrap();
    std::fs::write(native.join("Main.olean.server"), &companions.server).unwrap();
    std::fs::write(native.join("Main.olean.private"), &companions.private).unwrap();
    let ir_sig = fln::source_check::modules::empty_ir_sig_bytes(&artifact.name, 1 << 20).unwrap();
    std::fs::write(native.join("Main.ir.sig"), ir_sig).unwrap();
    std::fs::write(native.join("Main.ir"), &encoded.bytes).unwrap();

    // Compile a genuinely new downstream module. Its full and partial calls
    // require the private target's public compiler signatures; no source body
    // for Main is available in the native directory.
    let consumer = concat!(
        "module\npublic import Main\n",
        "public def direct : Bridge.Value := Bridge.logical Bridge.Value.left Bridge.Value.right\n",
        "@[noinline] public def applyValue (f : Bridge.Value -> Bridge.Value) ",
        "(x : Bridge.Value) : Bridge.Value := f x\n",
        "public def partialResult : Bridge.Value := ",
        "applyValue (Bridge.logical Bridge.Value.left) Bridge.Value.right\n",
        "public def chainResult : Bridge.Value := Bridge.chained Bridge.Value.left Bridge.Value.right\n",
        "public def opaqueResult : Bridge.Value := Bridge.logicalOpaque Bridge.Value.left Bridge.Value.right\n",
        "public def markedResult : Bridge.Value := Bridge.marked Bridge.Value.left Bridge.Value.right\n",
    );
    let driver = concat!(
        "import Lean.Environment\nimport Lean.ImportingFlag\nimport Consumer\n",
        "private unsafe def observe (value : Bridge.Value) : Nat := unsafeCast value\n",
        "private unsafe def fetch (A : Type) (env : Lean.Environment) (n : Lean.Name) : IO A :=\n",
        "  match env.evalConst A {} n (checkMeta := false) with\n",
        "  | .error message => throw (IO.userError message)\n",
        "  | .ok value => pure value\n",
        "unsafe def main : IO Unit := do\n",
        "  Lean.enableInitializersExecution\n",
        "  let env ← Lean.importModules #[{ module := `Consumer, isMeta := true }] {} (loadExts := true)\n",
        "  for n in [`direct, `partialResult, `chainResult, `opaqueResult, `markedResult] do\n",
        "    let value ← fetch Bridge.Value env n\n",
        "    IO.println (observe value)\n",
    );
    let run = |directory: &Path, expected: &str| {
        std::fs::write(directory.join("Consumer.lean"), consumer).unwrap();
        compile(directory, "Consumer.lean");
        std::fs::write(directory.join("Driver.lean"), driver).unwrap();
        let output = Command::new(&lean)
            .current_dir(directory)
            .env("LEAN_PATH", directory)
            .args(["-j", "1", "--run", "Driver.lean"])
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert_eq!(String::from_utf8(output.stdout).unwrap(), expected);
    };
    run(&reference, "1\n1\n1\n1\n1\n");
    run(&native, "1\n1\n1\n1\n1\n");

    // Change only the implementation's executable entries. A fresh compiler
    // and loader must observe this mutation through every logical owner.
    let mut mutant = decode_executable_ir(&encoded.bytes);
    let reduced = Name::str(target.clone(), "_redArg");
    let mut changed = 0;
    for declaration in &mut mutant.decls {
        if declaration.name() != &target && declaration.name() != &reduced {
            continue;
        }
        let IrDecl::Function {
            params,
            result,
            body,
            ..
        } = declaration
        else {
            panic!("replacement executable entry");
        };
        let value = params.iter().map(|parameter| parameter.x).max().unwrap() + 1;
        *body = IrBody {
            stmts: vec![IrStmt::VDecl {
                x: value,
                ty: result.clone(),
                expr: IrExpr::Lit(IrLit::Num(IrNat::Small(0))),
            }],
            terminal: Box::new(IrTerminal::Ret(IrArg::Var(value))),
        };
        changed += 1;
    }
    assert_eq!(changed, 2);
    let names: Vec<_> = mutant
        .decls
        .iter()
        .map(|declaration| declaration.name().clone())
        .collect();
    let view = fln_olean::region::OleanView::parse(&encoded.bytes).unwrap();
    let changed = fln_olean::ir::write::encode_ir(
        fln_olean::ir::write::IrWriteInput {
            module: fln::OleanModuleWriteInput {
                is_module: true,
                imports: &[],
                constants: &[],
                extra_const_names: &names,
            },
            declarations: &mutant.decls,
            initializers: &[],
            additional_extensions: &[],
        },
        fln::OleanWriteHeader {
            version: fln::OLEAN_ACCEPTED_VERSIONS[0],
            flags: 1,
            lean_version: fln::OLEAN_PIN_TAG
                .strip_prefix('v')
                .unwrap_or(fln::OLEAN_PIN_TAG),
            githash: fln::OLEAN_PIN_COMMIT,
            base_addr: view.header.base_addr,
        },
        Default::default(),
    )
    .unwrap();
    std::fs::write(native.join("Main.ir"), changed.bytes).unwrap();
    run(&native, "0\n0\n0\n0\n0\n");
}

#[test]
fn imported_private_replacements_require_visible_chains_and_compiler_signatures() {
    for (target, expected) in [
        (
            "middle",
            "private intermediate executable replacement is not exported",
        ),
        (
            "runtime",
            "imported private executable replacement requires compiler signature provenance",
        ),
    ] {
        let main = format!(
            "module\nprelude\npublic import Base\nimport all Base\n\
             @[implemented_by {target}] public def logical (x y : Value) : Value := x\n"
        );
        let mut built = compiled(&[
            ("Main", &main),
            (
                "Base",
                "module\nprelude\n\
                 public inductive Value where | left | right\n\
                 private unsafe def runtime (x y : Value) : Value := y\n\
                 @[implemented_by runtime] private unsafe def middle (x y : Value) : Value := x\n",
            ),
        ]);
        let artifact = built
            .artifacts
            .iter_mut()
            .find(|artifact| artifact.name == name("Main"))
            .unwrap();
        let before = executable_companions(artifact);
        let error = artifact.compile_ir(executable_ir_limits()).unwrap_err();
        assert_eq!(error.disposition().0, "unsupported");
        assert!(error.to_string().contains(expected), "{error}");
        assert_eq!(executable_companions(artifact), before);
    }
}

#[test]
fn imported_public_implementations_keep_their_original_module_ownership() {
    let mut built = compiled(&[
        (
            "Main",
            "module\nprelude\npublic import Base\n\
             @[implemented_by runtime] public def logical (x y : Value) : Value := x\n",
        ),
        (
            "Base",
            "module\nprelude\n\
             public inductive Value where | left | right\n\
             public unsafe def runtime (_ignored : Value) (actual : Value) : Value := actual\n",
        ),
    ]);
    for artifact in &mut built.artifacts {
        let encoded = artifact
            .compile_ir(executable_ir_limits())
            .unwrap()
            .into_complete()
            .unwrap();
        let module = decode_executable_ir(&encoded.bytes);
        if artifact.name == name("Base") {
            assert_eq!(
                execute_native_ir(&module, &name("runtime"), &[0, 1]),
                fln::ClosedVmValue::Scalar(1)
            );
        } else {
            assert_eq!(artifact.name, name("Main"));
            assert!(module.decls.is_empty());
        }
    }
}
