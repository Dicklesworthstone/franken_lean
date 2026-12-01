use super::*;

fn fixture() -> Engine {
    let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    Engine::with_source_seed(limits)
        .unwrap()
        .into_complete()
        .unwrap()
        .check_source_files(
            &[br#"
def compileTimeValue : Nat := 7
axiom compileTimeProof : compileTimeValue = compileTimeValue

def withProof (_h : compileTimeValue = compileTimeValue) (n : Nat) : Nat := n
def annotationOnly (_h : compileTimeValue = compileTimeValue) : Nat := 42
def proofArgument : Nat := withProof compileTimeProof 42
def constructedProofArgument : Nat := withProof (Eq.refl compileTimeValue) 42
def proofLet : Nat :=
  let h : compileTimeValue = compileTimeValue := compileTimeProof
  42
def withType (P : Prop) (n : Nat) : Nat := n
def typeArgument : Nat := withType (compileTimeValue = compileTimeValue) 42
def dataArgument : Nat := Nat.add compileTimeValue 1
def capturedCallback : Nat -> Nat := fun n => Nat.add compileTimeValue n
def dependentLocal (P : Prop) (h : P) (n : Nat) : Nat :=
  let q : Prop := P
  let proof : q := h
  n

inductive StaticBox (index : Nat) where
  | mk : Nat -> StaticBox index
def boxParameter : StaticBox compileTimeValue := @StaticBox.mk compileTimeValue 42
def boxField : StaticBox 42 := @StaticBox.mk 42 compileTimeValue
inductive TypeBox (alpha : Type) where
  | mk : Nat -> TypeBox alpha
def boxType : TypeBox (StaticBox compileTimeValue) :=
  @TypeBox.mk (StaticBox compileTimeValue) 42
"#],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine
}

fn dependencies(
    engine: &Engine,
    declaration: &str,
    limits: IngressLimits,
) -> Result<(BTreeSet<Name>, usize), IngressError> {
    let Some(ConstantInfo::Defn(definition)) = engine.environment.find(&name(declaration)) else {
        panic!("missing checked phase fixture {declaration}");
    };
    Preparation::runtime_phase_dependencies(
        &engine.environment,
        &definition.value,
        &definition.base.type_,
        limits,
    )
}

#[test]
fn erased_annotations_proofs_and_type_arguments_do_not_create_runtime_edges() {
    let engine = fixture();
    for declaration in [
        "annotationOnly",
        "proofArgument",
        "constructedProofArgument",
        "proofLet",
        "typeArgument",
        "withProof",
    ] {
        let (names, _) = dependencies(&engine, declaration, IngressLimits::default()).unwrap();
        assert!(!names.contains(&name("compileTimeValue")), "{declaration}");
        assert!(!names.contains(&name("compileTimeProof")), "{declaration}");
    }
    let (names, _) = dependencies(&engine, "proofArgument", IngressLimits::default()).unwrap();
    assert!(names.contains(&name("withProof")));
}

#[test]
fn constructor_data_parameters_and_fields_remain_edges_but_type_parameters_erase() {
    let engine = fixture();
    let (parameter, _) = dependencies(&engine, "boxParameter", IngressLimits::default()).unwrap();
    assert!(parameter.contains(&name("StaticBox.mk")));
    assert!(parameter.contains(&name("compileTimeValue")));
    let (field, _) = dependencies(&engine, "boxField", IngressLimits::default()).unwrap();
    assert!(field.contains(&name("compileTimeValue")));
    let (type_parameter, _) = dependencies(&engine, "boxType", IngressLimits::default()).unwrap();
    assert!(type_parameter.contains(&name("TypeBox.mk")));
    assert!(!type_parameter.contains(&name("compileTimeValue")));
}

#[test]
fn computational_arguments_and_callbacks_keep_their_original_constant_identity() {
    let engine = fixture();
    for declaration in ["dataArgument", "capturedCallback"] {
        let (names, _) = dependencies(&engine, declaration, IngressLimits::default()).unwrap();
        assert!(names.contains(&name("compileTimeValue")), "{declaration}");
        assert!(names.contains(&name("Nat.add")), "{declaration}");
    }
}

#[test]
fn phase_queries_preserve_lexical_scopes_and_report_typed_bounds() {
    let engine = fixture();
    let root = engine.logical_root(&KVMap::new());
    let (names, required) =
        dependencies(&engine, "dependentLocal", IngressLimits::default()).unwrap();
    assert!(names.is_empty());
    assert!(required > 1);
    for max_nodes in [0, required - 1] {
        assert!(matches!(
            dependencies(
                &engine,
                "dependentLocal",
                IngressLimits {
                    max_nodes,
                    ..IngressLimits::default()
                }
            ),
            Err(IngressError::ResourceLimit {
                resource: IngressResource::Nodes,
                limit,
                ..
            }) if limit == max_nodes
        ));
    }
    assert!(matches!(
        dependencies(
            &engine,
            "dependentLocal",
            IngressLimits {
                max_context_depth: 0,
                ..IngressLimits::default()
            }
        ),
        Err(IngressError::ResourceLimit {
            resource: IngressResource::ContextDepth,
            limit: 0,
            ..
        })
    ));
    assert_eq!(engine.logical_root(&KVMap::new()), root);
}
