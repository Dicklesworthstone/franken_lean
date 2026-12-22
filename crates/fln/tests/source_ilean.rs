//! Native source metadata is compared with the actual pinned `.ilean` producer.
#![forbid(unsafe_code)]
use fln::source_check::inspect::SourceIleanLimits;
use fln::source_check::modules::{
    SourceModuleCacheLimits, SourceModuleCheckError, SourceModuleCheckLimits, SourceModuleSession,
    imported::{SourceOleanImport, SourceOleanImportLimits},
};
use fln::{Ilean, IleanBudget, IleanRefIdent, Name, Outcome, SourceModuleInput};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

const BASIC: &str = "prelude\naxiom T : Type\naxiom first : T\nnoncomputable def identity (x : T) : T := x\nnoncomputable def result : T := identity first\nnoncomputable def shadow (first : T) : T := first\n";
const TACTICS: &str = "prelude\nimport Init.Tactics\naxiom P : Prop\naxiom Q : Prop\naxiom witness : P\naxiom conclude : P → Q\ntheorem direct : P := by exact witness\ntheorem applied : Q := by\n  apply conclude\n  exact witness\ntheorem refined : Q := by\n  refine conclude ?_\n  exact witness\ntheorem introduced : P → P := by\n  intro h\n  exact h\ntheorem assumed : P → P := by\n  intros h\n  assumption\ntheorem nested : P := by exact (by exact witness)\ntheorem shadow (witness : P) : P := by exact witness\ntheorem grouped : P := by (exact witness)\ntheorem bracketed : P := by { exact witness }\n";
const BRANCHES: &str = "prelude\nimport Init.Tactics\naxiom P : Prop\naxiom Q : Prop\naxiom witness : P\naxiom wrong : Q\ntheorem selected : P := by\n  first\n  | exact wrong\n  | exact witness\ntheorem tried : P := by\n  try exact wrong\n  exact witness\ntheorem ignored : P := by\n  first\n  | exact witness\n  | exact wrong\ntheorem nested : P := by\n  first\n  | first\n    | exact wrong\n    | exact wrong\n  | exact witness\ntheorem rollback : P → P := by\n  first\n  | intro temporary\n    exact wrong\n  | intro witness\n    exact witness\ntheorem retried : P → P := by\n  try (intro temporary; exact wrong)\n  intro witness\n  exact witness\ntheorem annotated : P → P := by\n  first\n  | intro (h : Q)\n  | intro h\n    exact h\ntheorem tryAnnotated : P → P := by\n  try intro (h : Q)\n  intro h\n  exact h\n";

fn metadata(
    sources: &[(&str, &str)],
    entry: &str,
    limits: SourceIleanLimits,
) -> Result<Outcome<Ilean>, SourceModuleCheckError> {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn_scoped(scope, || {
                let names: Vec<_> = sources
                    .iter()
                    .map(|(name, _)| Name::from_components([*name]))
                    .collect();
                let inputs: Vec<_> = names
                    .iter()
                    .zip(sources)
                    .map(|(name, (_, source))| SourceModuleInput {
                        name,
                        source: source.as_bytes(),
                    })
                    .collect();
                let admission =
                    fln::EngineAdmissionLimits::new(fln::Budget::for_stack_bytes(16 * 1024 * 1024));
                let mut session = SourceModuleSession::from_lean_imports(
                    SourceOleanImport::empty(&fln::KVMap::new()),
                    fln::KVMap::new(),
                    SourceModuleCheckLimits::new(fln::SourceCheckLimits::new(admission)),
                    SourceModuleCacheLimits::default(),
                );
                session.ilean(&inputs, &Name::from_components([entry]), limits)
            })
            .unwrap()
            .join()
            .unwrap()
    })
}

fn complete(sources: &[(&str, &str)], entry: &str) -> Ilean {
    match metadata(sources, entry, SourceIleanLimits::default()).expect("checked native metadata") {
        Outcome::Complete(metadata) => metadata,
        stopped => panic!("metadata did not complete: {stopped:?}"),
    }
}

const ENUM: &str = concat!(
    "module\nprelude\nnamespace N\n",
    "public inductive Flag where\r\n  | off\r\n  | «on😀»\r\n",
    "@[expose] public def chosen : Flag := Flag.«on😀»\nend N\n"
);

#[test]
fn fieldless_inductives_record_type_and_constructor_definitions() {
    let data = complete(&[("Enums", ENUM)], "Enums");
    if let Some(reference) = reference() {
        assert_eq!(data, Fixture::new().oracle(&reference, "Enums", ENUM));
    }

    for (name, line, column, end) in [
        ("N.Flag", 3, 17, 21),
        ("N.Flag.off", 4, 4, 7),
        ("N.Flag.«on😀»", 5, 4, 10),
    ] {
        let reference = &data.references[&IleanRefIdent::Const {
            module: "Enums".into(),
            name: name.into(),
        }];
        let def = reference.definition.as_ref().unwrap();
        assert_eq!(def.parent_decl.as_deref(), Some("N.Flag"));
        assert_eq!(
            (
                def.start_line,
                def.start_character,
                def.end_line,
                def.end_character
            ),
            (line, column, line, end),
            "{name}"
        );
    }
    assert!(data.decls.contains_key("N.Flag"));
    assert!(!data.decls.contains_key("N.Flag.off"));
    let used = &data.references[&IleanRefIdent::Const {
        module: "Enums".into(),
        name: "N.Flag.«on😀»".into(),
    }]
        .usages;
    assert_eq!(used.len(), 1);
    assert_eq!(used[0].parent_decl.as_deref(), Some("N.chosen"));
    assert!(
        !data
            .references
            .keys()
            .any(|key| matches!(key, IleanRefIdent::Const { name, .. } if name == "N.Flag.rec"))
    );
}

const RECORDS: &str = concat!(
    "module\r\nprelude\r\npublic section\r\nnamespace N\r\n",
    "axiom T : Type\r\n",
    "structure Pair where\r\n  first : T\r\n  «two😀» : T\r\n",
    "structure Named (T : Type) where\r\n  build ::\r\n  value : T\r\n",
    "def both (t : T) : Pair := Pair.mk t t\r\nend N\r\n",
);

#[test]
fn record_fields_have_definition_sites_and_implicit_constructors_only_have_uses() {
    let data = complete(&[("Records", RECORDS)], "Records");
    let site = |name: &str| {
        &data.references[&IleanRefIdent::Const {
            module: "Records".into(),
            name: name.into(),
        }]
    };
    let implicit = site("N.Pair.mk");
    assert!(implicit.definition.is_none());
    assert_eq!(implicit.usages.len(), 1);
    assert_eq!(implicit.usages[0].parent_decl.as_deref(), Some("N.both"));
    for (name, owner) in [
        ("N.Pair.first", "N.Pair"),
        ("N.Pair.«two😀»", "N.Pair"),
        ("N.Named.build", "N.Named"),
        ("N.Named.value", "N.Named"),
    ] {
        assert_eq!(
            site(name)
                .definition
                .as_ref()
                .unwrap()
                .parent_decl
                .as_deref(),
            Some(owner)
        );
        assert!(!data.decls.contains_key(name));
    }
    assert_eq!(site("N.T").usages.len(), 3);

    let bounded = [(
        "Bounded",
        "prelude\nstructure Box (T : Type) where\n  val : T\n",
    )];
    for (limit, complete) in [(1, false), (2, true)] {
        let result = metadata(
            &bounded,
            "Bounded",
            SourceIleanLimits {
                max_references: limit,
                ..Default::default()
            },
        );
        assert_eq!(
            matches!(result, Ok(Outcome::Complete(_))),
            complete,
            "{result:?}"
        );
    }
}

const TREES: &str = concat!(
    "module\r\nprelude\r\npublic section\r\nnamespace N\r\n",
    "inductive Flag where | off | on\r\n",
    "inductive Tree (α : Type) : Type where\r\n",
    "  | «end😀» (tag : Flag)\r\n",
    "  | more (value : α) (rest : Tree α)\r\n",
    "def first (x : Tree Flag) : Flag := match x with\r\n",
    "  | .«end😀» x => x\r\n",
    "  | Tree.more flag _ => flag\r\n",
    "end N\r\n"
);

#[test]
fn constructor_fields_and_match_heads_use_checked_names_and_original_ranges() {
    let plain = "prelude\ninductive Data (T : Type) where | item (value : T)\n";
    let fields = complete(&[("Fields", plain)], "Fields");
    assert_eq!(fields.references.len(), 2);
    let data = complete(&[("Trees", TREES)], "Trees");
    let uses = |name: &str| {
        &data.references[&IleanRefIdent::Const {
            module: "Trees".into(),
            name: name.into(),
        }]
            .usages
    };
    assert_eq!(uses("N.Tree").len(), 2);
    assert_eq!(uses("N.Tree")[0].parent_decl.as_deref(), Some("N.Tree"));
    assert_eq!(uses("N.Flag").len(), 3);
    assert_eq!(uses("N.Tree.more").len(), 1);
    let head = &uses("N.Tree.«end😀»")[0];
    assert_eq!(
        (head.start_line, head.start_character, head.end_character),
        (9, 4, 12)
    );
    assert_eq!(head.parent_decl.as_deref(), Some("N.first"));
    let count = data
        .references
        .values()
        .map(|r| r.usages.len() + 1)
        .sum::<usize>();
    let bounded = |max_references| {
        metadata(
            &[("Trees", TREES)],
            "Trees",
            SourceIleanLimits {
                max_references,
                ..Default::default()
            },
        )
    };
    assert_eq!(bounded(count).unwrap().into_complete().unwrap(), data);
    assert!(!matches!(bounded(count - 1), Ok(Outcome::Complete(_))));
}

const ORDERED: &str = concat!(
    "prelude\naxiom T : Type\naxiom witness : T\nnamespace N\n",
    "noncomputable def earlier : T := witness\n",
    "axiom witness : T\nnoncomputable def later : T := witness\nend N\n",
    "noncomputable def outside : T := witness\n",
);

#[test]
fn command_order_resolves_shadowing_and_keeps_the_complete_module_warm() {
    let name = Name::from_components(["Ordered"]);
    let inputs = [SourceModuleInput {
        name: &name,
        source: ORDERED.as_bytes(),
    }];
    let admission = fln::EngineAdmissionLimits::new(fln::Budget::for_stack_bytes(2 * 1024 * 1024));
    let mut session = SourceModuleSession::from_lean_imports(
        SourceOleanImport::empty(&fln::KVMap::new()),
        fln::KVMap::new(),
        SourceModuleCheckLimits::new(fln::SourceCheckLimits::new(admission)),
        SourceModuleCacheLimits::default(),
    );
    let mut previous = None;
    for _ in 0..2 {
        let metadata = session
            .ilean(&inputs, &name, SourceIleanLimits::default())
            .unwrap()
            .into_complete()
            .unwrap();
        let users = |name: &str| {
            metadata.references[&IleanRefIdent::Const {
                module: "Ordered".into(),
                name: name.into(),
            }]
                .usages
                .iter()
                .map(|usage| usage.parent_decl.as_deref().unwrap())
                .collect::<Vec<_>>()
        };
        assert_eq!(users("witness"), ["N.earlier", "outside"]);
        assert_eq!(users("N.witness"), ["N.later"]);
        if let Some(prior) = previous.replace(metadata) {
            assert_eq!(previous.as_ref(), Some(&prior));
        }
        let warm = session
            .check(&inputs, &name)
            .unwrap()
            .into_complete()
            .unwrap();
        assert_eq!((warm.reused_modules, warm.elaborated_modules), (1, 0));
    }
}

#[test]
fn cold_prefixes_and_warm_replay_preserve_bytes_and_error_precedence() {
    let name = Name::from_components(["Main"]);
    let inputs = [SourceModuleInput {
        name: &name,
        source: b"module\r\nprelude\r\npublic axiom P : Prop\r\nprivate axiom hidden : P\r\npublic theorem checked : P := hidden\r\n",
    }];
    let admission = fln::EngineAdmissionLimits::new(fln::Budget::for_stack_bytes(2 * 1024 * 1024));
    let base = SourceModuleSession::from_lean_imports(
        SourceOleanImport::empty(&fln::KVMap::new()),
        fln::KVMap::new(),
        SourceModuleCheckLimits::new(fln::SourceCheckLimits::new(admission)),
        SourceModuleCacheLimits::default(),
    );
    let mut warm = base.editor_session();
    warm.check(&inputs, &name).unwrap().into_complete().unwrap();
    let encode = |session: &mut SourceModuleSession| {
        let metadata = session
            .ilean(&inputs, &name, Default::default())
            .unwrap()
            .into_complete()
            .unwrap();
        assert!(metadata.decls.contains_key("checked"));
        fln::encode_ilean(&metadata, Default::default()).unwrap()
    };
    assert_eq!(encode(&mut base.editor_session()), encode(&mut warm));

    // A zero reference budget stops observation at the first axiom. Its
    // checked origin and parent name both take precedence over that stop.
    let references = SourceIleanLimits {
        max_references: 0,
        ..Default::default()
    };
    let mut syntax = references;
    syntax.source.max_syntax_nodes = 1;
    let names = SourceIleanLimits {
        max_name_bytes: "Main".len(),
        ..references
    };
    for (limits, expected) in [
        (references, "ilean references"),
        (names, "ilean name bytes"),
        (syntax, "document symbol syntax"),
    ] {
        for session in [&mut base.editor_session(), &mut warm] {
            assert!(matches!(
                session.ilean(&inputs, &name, limits),
                Err(SourceModuleCheckError::Limit { resource, .. }) if resource == expected
            ));
            let check = session
                .check(&inputs, &name)
                .unwrap()
                .into_complete()
                .unwrap();
            assert_eq!((check.reused_modules, check.elaborated_modules), (1, 0));
        }
    }
    // In an axiom signature autoImplicit binds Missing. The same identifier
    // in a definition body must fail admission before metadata limits apply.
    let implicit = [SourceModuleInput {
        name: &name,
        source: b"prelude\naxiom P : Prop\naxiom bad : Missing\n",
    }];
    let invalid = [SourceModuleInput {
        name: &name,
        source: b"prelude\naxiom P : Prop\ndef bad : Prop := Missing\n",
    }];
    for session in [&mut base.editor_session(), &mut warm] {
        let metadata = session
            .ilean(&implicit, &name, Default::default())
            .unwrap()
            .into_complete()
            .unwrap();
        assert!(metadata.decls.contains_key("bad"));
        assert!(matches!(
            session.ilean(&implicit, &name, names),
            Err(SourceModuleCheckError::Limit {
                resource: "ilean name bytes",
                limit,
            }) if limit == names.max_name_bytes
        ));
        assert!(matches!(
            session.ilean(&invalid, &name, names),
            Err(SourceModuleCheckError::Source {
                error: fln::source_check::SourceCheckError::Command { command: 1, .. },
                ..
            })
        ));
    }
}

#[test]
fn cold_origin_projection_preserves_constructor_charges_and_original_spans() {
    use fln_syntax::tree::Syntax;
    let commands = [
        "public inductive T where\r\n  | left\r\n  | right",
        "private def hidden (x : T) : T := x",
        "@[expose] public def «keep😀» (x : T) : T :=\r\n  x",
    ];
    // The reference pass visits each node once. The origin pass additionally
    // visits each written constructor for its own definition range. A budget
    // one below this total still admits the entire speculative observation.
    let ctor = Name::from_components(["Lean", "Parser", "Command", "ctor"]);
    let mut nodes = 0;
    let mut children = 0;
    for command in commands {
        let parsed = fln_parse::parse_source_command(command.as_bytes()).unwrap();
        let mut stack = vec![(parsed.syntax(), false)];
        while let Some((node, inside)) = stack.pop() {
            let inside = inside || node.kind() == Some(&ctor);
            nodes += 1;
            children += usize::from(inside);
            if let Syntax::Node { args, .. } = node {
                stack.extend(args.iter().map(|child| (child, inside)));
            }
        }
    }
    assert!(children > 1);
    let source = format!("module\r\nprelude\r\n{}\r\n", commands.join("\r\n"));
    let name = Name::from_components(["Spans"]);
    let inputs = [SourceModuleInput {
        name: &name,
        source: source.as_bytes(),
    }];
    let admission = fln::EngineAdmissionLimits::new(fln::Budget::for_stack_bytes(2 * 1024 * 1024));
    let base = SourceModuleSession::from_lean_imports(
        SourceOleanImport::empty(&fln::KVMap::new()),
        fln::KVMap::new(),
        SourceModuleCheckLimits::new(fln::SourceCheckLimits::new(admission)),
        SourceModuleCacheLimits::default(),
    );
    let mut replay = base.editor_session();
    replay
        .check(&inputs, &name)
        .unwrap()
        .into_complete()
        .unwrap();
    let mut limits = SourceIleanLimits::default();
    limits.source.max_syntax_nodes = nodes + children;
    let read = |session: &mut SourceModuleSession| {
        session
            .ilean(&inputs, &name, limits)
            .unwrap()
            .into_complete()
            .unwrap()
    };
    let cold = read(&mut base.editor_session());
    assert_eq!(cold, read(&mut replay));
    let span = cold.decls["«keep😀»"];
    assert_eq!((span.selection_start_line, span.selection_end_line), (6, 6));
    assert_eq!(
        (span.selection_start_character, span.selection_end_character),
        (21, 29)
    );
    assert_eq!((span.range_end_line, span.range_end_character), (7, 3));
    limits.source.max_syntax_nodes -= 1;
    for session in [&mut base.editor_session(), &mut replay] {
        assert!(matches!(
            session.ilean(&inputs, &name, limits),
            Err(SourceModuleCheckError::Limit {
                resource: "document symbol syntax",
                limit,
            }) if limit == nodes + children - 1
        ));
    }
}

#[test]
fn editor_batch_preserves_visible_origin_costs_and_command_limit_order() {
    fn nodes(tree: &fln_syntax::tree::Syntax) -> usize {
        match tree {
            fln_syntax::tree::Syntax::Node { args, .. } => {
                1 + args.iter().map(nodes).sum::<usize>()
            }
            _ => 1,
        }
    }
    let base = Name::from_components(["Base"]);
    let top = Name::from_components(["Top"]);
    let inputs = [
        SourceModuleInput {
            name: &base,
            source: b"module\r\nprelude\r\npublic axiom T : Type\r\nprivate axiom hidden : T\r\n",
        },
        SourceModuleInput {
            name: &top,
            source: b"module\r\nprelude\r\npublic import Base\r\npublic axiom first : T\r\n",
        },
    ];
    // All three commands count. Only the two visible declarations contribute
    // syntax to the outline of Top, measured directly on the parser's trees.
    let visible = [
        b"public axiom T : Type".as_slice(),
        b"public axiom first : T",
    ]
    .iter()
    .map(|command| nodes(fln_parse::parse_source_command(command).unwrap().syntax()))
    .sum::<usize>();
    let admission = fln::EngineAdmissionLimits::new(fln::Budget::for_stack_bytes(2 * 1024 * 1024));
    let mut ordinary = SourceModuleSession::from_lean_imports(
        SourceOleanImport::empty(&fln::KVMap::new()),
        fln::KVMap::new(),
        SourceModuleCheckLimits::new(fln::SourceCheckLimits::new(admission)),
        SourceModuleCacheLimits::default(),
    );
    let mut editor = ordinary.editor_session();
    let mut limits = SourceIleanLimits::default();
    limits.source.max_commands = 3;
    limits.source.max_syntax_nodes = visible;
    // A checked entry hit has no observations, so its origin walk must parse
    // every command. Compare the cold imported projection with that replay.
    let mut replay = ordinary.editor_session();
    replay
        .check(&inputs, &top)
        .unwrap()
        .into_complete()
        .unwrap();
    let expected = replay
        .ilean(&inputs, &top, limits)
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(
        ordinary
            .ilean(&inputs, &top, limits)
            .unwrap()
            .into_complete()
            .unwrap(),
        expected
    );
    let use_site = &expected.references[&IleanRefIdent::Const {
        module: "Base".into(),
        name: "T".into(),
    }]
        .usages[0];
    assert_eq!((use_site.start_line, use_site.start_character), (3, 21));
    assert_eq!(
        editor
            .ilean(&inputs, &top, limits)
            .unwrap()
            .into_complete()
            .unwrap(),
        expected
    );
    limits.source.max_syntax_nodes -= 1;
    let mut cold = ordinary.editor_session();
    for session in [&mut ordinary, &mut editor, &mut cold] {
        assert!(matches!(
            session.ilean(&inputs, &top, limits),
            Err(SourceModuleCheckError::Limit {
                resource: "document symbol syntax",
                limit,
            }) if limit == visible - 1
        ));
        let mut both = limits;
        both.source.max_commands = 2;
        assert!(matches!(
            session.ilean(&inputs, &top, both),
            Err(SourceModuleCheckError::Limit {
                resource: "document symbol commands",
                limit: 2,
            })
        ));
    }
}

#[test]
fn origin_limit_does_not_replace_checked_dependencies_with_header_prefixes() {
    let dep = Name::from_components(["Dep"]);
    let entry = Name::from_components(["Main"]);
    let inputs = [
        SourceModuleInput {
            name: &dep,
            source: b"prelude\naxiom T : Type\naxiom source : T\n",
        },
        SourceModuleInput {
            name: &entry,
            source: b"prelude\nimport Dep\nnoncomputable def copy : T := source\n",
        },
    ];
    let admission = fln::EngineAdmissionLimits::new(fln::Budget::for_stack_bytes(2 * 1024 * 1024));
    let mut session = SourceModuleSession::from_lean_imports(
        SourceOleanImport::empty(&fln::KVMap::new()),
        fln::KVMap::new(),
        SourceModuleCheckLimits::new(fln::SourceCheckLimits::new(admission)),
        SourceModuleCacheLimits::default(),
    );
    let mut limits = SourceIleanLimits::default();
    // Refuse during the dependency's origin walk, before the final observation
    // could re-elaborate the rest of the closure and mask a cache eviction.
    limits.source.max_commands = 0;
    assert!(matches!(
        session.ilean(&inputs, &entry, limits),
        Err(SourceModuleCheckError::Limit {
            resource: "document symbol commands",
            limit: 0
        })
    ));
    let warm = session
        .check(&inputs, &entry)
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!((warm.reused_modules, warm.elaborated_modules), (2, 0));
}

#[test]
fn resolved_references_roundtrip_and_exclude_shadowed_locals() {
    let metadata = complete(&[("Native", BASIC)], "Native");
    let first = &metadata.references[&IleanRefIdent::Const {
        module: "Native".into(),
        name: "first".into(),
    }];
    assert_eq!(first.usages.len(), 1);
    assert_eq!(first.usages[0].parent_decl.as_deref(), Some("result"));
    assert_eq!(
        first.definition.as_ref().unwrap().parent_decl.as_deref(),
        Some("first")
    );
    assert!(
        metadata.references[&IleanRefIdent::Const {
            module: "Native".into(),
            name: "identity".into()
        }]
            .definition
            .as_ref()
            .unwrap()
            .parent_decl
            .is_none()
    );
    let encoded = fln::encode_ilean(&metadata, IleanBudget::default()).unwrap();
    assert_eq!(
        fln::decode_ilean(&encoded, IleanBudget::default()).unwrap(),
        metadata
    );
    assert!(
        !metadata
            .references
            .keys()
            .any(|key| matches!(key, IleanRefIdent::FVar { .. }))
    );
}

fn assert_tactic_references_exclude_local_hypotheses(data: &Ilean) {
    let usages = |name: &str| {
        data.references[&IleanRefIdent::Const {
            module: "Tactics".into(),
            name: name.into(),
        }]
            .usages
            .iter()
            .map(|usage| usage.parent_decl.as_deref().unwrap())
            .collect::<Vec<_>>()
    };
    assert_eq!(
        usages("witness"),
        [
            "direct",
            "applied",
            "refined",
            "nested",
            "grouped",
            "bracketed"
        ]
    );
    assert_eq!(usages("conclude"), ["applied", "refined"]);
    assert!(
        !data
            .references
            .keys()
            .any(|key| matches!(key, IleanRefIdent::FVar { .. }))
    );
    let encoded = fln::encode_ilean(data, IleanBudget::default()).unwrap();
    assert_eq!(
        &fln::decode_ilean(&encoded, IleanBudget::default()).unwrap(),
        data
    );
}

#[test]
fn local_let_references_distinguish_global_values_from_shadowing_binders() {
    let source = concat!(
        "prelude\naxiom T : Type\naxiom seed : T\n",
        "noncomputable def copy : T := let seed : T := seed; seed\n",
        "noncomputable def nested : T := let x := copy; let seed := x; seed\n",
    );
    let data = complete(&[("Bindings", source)], "Bindings");
    for (name, parent) in [("seed", "copy"), ("copy", "nested")] {
        let references = &data.references[&IleanRefIdent::Const {
            module: "Bindings".into(),
            name: name.into(),
        }];
        assert_eq!(references.usages.len(), 1, "{name}");
        assert_eq!(references.usages[0].parent_decl.as_deref(), Some(parent));
    }
    if let Some(reference) = reference() {
        assert_eq!(data, Fixture::new().oracle(&reference, "Bindings", source));
    }
}

#[test]
fn metadata_limits_and_unsupported_forms_never_return_partial_success() {
    for limits in [
        SourceIleanLimits {
            max_references: 0,
            ..Default::default()
        },
        SourceIleanLimits {
            max_name_bytes: 1,
            ..Default::default()
        },
    ] {
        assert!(!matches!(
            metadata(&[("Bounded", BASIC)], "Bounded", limits),
            Ok(Outcome::Complete(_))
        ));
    }
    let source =
        "prelude\naxiom P : Prop\naxiom proof : P\ntheorem t : P := by focus exact proof\n";
    let error = metadata(
        &[("Unsupported", source)],
        "Unsupported",
        SourceIleanLimits::default(),
    )
    .unwrap_err();
    assert_eq!(error.disposition().2, 5, "{error}");
}

static NEXT: AtomicU64 = AtomicU64::new(0);
struct Fixture(PathBuf);
impl Fixture {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "fln-source-ilean-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }
    fn oracle(&self, reference: &Path, name: &str, source: &str) -> Ilean {
        std::fs::write(self.0.join(format!("{name}.lean")), source).unwrap();
        let result = std::process::Command::new(reference)
            .current_dir(&self.0)
            .env("LEAN_PATH", &self.0)
            .args(["-i", &format!("{name}.ilean"), &format!("{name}.lean")])
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{name}: {}{}",
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr)
        );
        fln::decode_ilean(
            &std::fs::read(self.0.join(format!("{name}.ilean"))).unwrap(),
            IleanBudget::default(),
        )
        .unwrap()
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn reference() -> Option<PathBuf> {
    let Some(reference) = std::env::var_os("FLN_REFERENCE_LEAN").map(PathBuf::from) else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "FLN_REQUIRE_REFERENCE requires FLN_REFERENCE_LEAN"
        );
        eprintln!("SKIP: set FLN_REFERENCE_LEAN for pinned .ilean production");
        return None;
    };
    let pin = include_str!("../../../SUITE.lock")
        .lines()
        .find(|line| line.starts_with("reference leanprover/lean4 "))
        .and_then(|line| {
            line.split_whitespace()
                .find_map(|word| word.strip_prefix("commit="))
        })
        .expect("SUITE.lock Reference commit");
    let identity = std::process::Command::new(&reference)
        .arg("--githash")
        .output()
        .expect("Reference identity");
    assert!(identity.status.success());
    assert_eq!(
        String::from_utf8_lossy(&identity.stdout).trim(),
        pin,
        "configured Reference differs from SUITE.lock"
    );
    Some(reference)
}

#[test]
fn actual_reference_metadata_matches_native_positions_names_and_source_imports() {
    let Some(reference) = reference() else {
        return;
    };
    let fixture = Fixture::new();
    for (name, source) in [
        ("Native", BASIC),
        ("OnlyHeader", "prelude\n"),
        ("Ordered", ORDERED),
        (
            "Unicode",
            "prelude\r\naxiom «a.b» : Type\r\naxiom «c😀» : «a.b»\r\nnoncomputable def «δ😀» : «a.b» := «c😀»\r\n",
        ),
        (
            "Private",
            "prelude\naxiom T : Type\nnamespace N\nprivate axiom hidden : T\nnoncomputable def visible : T := hidden\nend N\n",
        ),
        (
            "Public",
            "module\nprelude\npublic axiom P : Prop\nprivate axiom hidden : P\npublic theorem checked : P := hidden\n",
        ),
        (
            "Bare",
            "prelude\nnoncomputable def poly (T : Type) (x : T) := x\n",
        ),
    ] {
        assert_eq!(
            complete(&[(name, source)], name),
            fixture.oracle(&reference, name, source),
            "{name} .ilean differs from Reference"
        );
    }
    let dependency = "prelude\naxiom T : Type\naxiom source : T\n";
    std::fs::write(fixture.0.join("Dep.lean"), dependency).unwrap();
    let compiled = std::process::Command::new(&reference)
        .current_dir(&fixture.0)
        .args(["-o", "Dep.olean", "Dep.lean"])
        .output()
        .unwrap();
    assert!(
        compiled.status.success(),
        "{}{}",
        String::from_utf8_lossy(&compiled.stdout),
        String::from_utf8_lossy(&compiled.stderr)
    );
    let root = "-- Library root\r\nprelude\r\nimport Dep\r\n";
    assert_eq!(
        complete(&[("Facade", root), ("Dep", dependency)], "Facade"),
        fixture.oracle(&reference, "Facade", root),
    );
    assert!(matches!(
        metadata(&[("Facade", root)], "Facade", SourceIleanLimits::default()),
        Err(SourceModuleCheckError::MissingModule { .. })
    ));
    let entry = "prelude\nimport Dep\nnoncomputable def copy : T := source\n";
    assert_eq!(
        complete(&[("Main", entry), ("Dep", dependency)], "Main"),
        fixture.oracle(&reference, "Main", entry)
    );
    let public = "module\nprelude\npublic axiom P : Prop\npublic axiom p : P\n";
    let private = "module\nprelude\npublic axiom Q : Prop\npublic axiom q : Q\n";
    for (name, source) in [("PubDep", public), ("PrivDep", private)] {
        std::fs::write(fixture.0.join(format!("{name}.lean")), source).unwrap();
        let compiled = std::process::Command::new(&reference)
            .current_dir(&fixture.0)
            .args(["-o", &format!("{name}.olean"), &format!("{name}.lean")])
            .output()
            .unwrap();
        assert!(
            compiled.status.success(),
            "{}{}",
            String::from_utf8_lossy(&compiled.stdout),
            String::from_utf8_lossy(&compiled.stderr)
        );
    }
    let modern = "module\nprelude\npublic import PubDep\nimport all PrivDep\npublic theorem visible : P := p\nprivate theorem hidden : Q := q\n";
    assert_eq!(
        complete(
            &[
                ("Imports", modern),
                ("PubDep", public),
                ("PrivDep", private)
            ],
            "Imports"
        ),
        fixture.oracle(&reference, "Imports", modern),
        "module-system import flags and worlds"
    );
}

#[test]
fn actual_reference_tactic_metadata_matches_checked_imports_and_private_proofs() {
    let Some(reference) = reference() else {
        return;
    };
    let library = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| reference.parent().unwrap().join("../lib/lean"));
    const STACK: usize = 256 * 1024 * 1024;
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            // `prelude` alone does not install the pin's tactic elaborators.
            // Both producers import the actual complete Init.Tactics closure.
            let names: Vec<_> = ["Init.Prelude", "Init.Coe", "Init.Notation", "Init.Tactics"]
                .into_iter()
                .map(|name| Name::from_components(name.split('.')))
                .collect();
            let parts: Vec<[Vec<u8>; 3]> = names
                .iter()
                .map(|name| {
                    let path = library
                        .join(name.to_display_string().replace('.', "/"))
                        .with_extension("olean");
                    [
                        std::fs::read(&path).unwrap(),
                        std::fs::read(path.with_extension("olean.server")).unwrap(),
                        std::fs::read(path.with_extension("olean.private")).unwrap(),
                    ]
                })
                .collect();
            let inputs: Vec<_> = names
                .iter()
                .zip(&parts)
                .map(|(name, [public, server, private])| fln::OleanModuleInput {
                    name,
                    artifact: public,
                    server_artifact: Some(server),
                    private_artifact: Some(private),
                })
                .collect();
            let options = fln::KVMap::new();
            let admission = fln::EngineAdmissionLimits::new(fln::Budget::for_stack_bytes(STACK));
            let imported = fln::Engine::builder()
                .build_empty()
                .import_olean_modules_for_source(
                    &inputs,
                    &[Name::from_components(["Init", "Tactics"])],
                    &options,
                    SourceOleanImportLimits::new(fln::OleanCheckLimits::new(
                        STACK,
                        admission.kernel,
                    )),
                )
                .unwrap()
                .into_complete()
                .unwrap();
            let mut session = SourceModuleSession::from_lean_imports(
                imported,
                options,
                SourceModuleCheckLimits::new(fln::SourceCheckLimits::new(admission)),
                SourceModuleCacheLimits::default(),
            );
            let mut native = |sources: &[(&str, &str)], entry: &str, limits| {
                let names: Vec<_> = sources
                    .iter()
                    .map(|(name, _)| Name::from_components([*name]))
                    .collect();
                let inputs: Vec<_> = names
                    .iter()
                    .zip(sources)
                    .map(|(name, (_, source))| SourceModuleInput {
                        name,
                        source: source.as_bytes(),
                    })
                    .collect();
                session.ilean(&inputs, &Name::from_components([entry]), limits)
            };
            let fixture = Fixture::new();
            // Lean's generated match declarations require PProd and lcAny.
            let trees = TREES.replace("public section", "public import Init.Prelude\r\npublic section");
            let actual = native(&[("Trees", &trees)], "Trees", SourceIleanLimits::default())
                .unwrap()
                .into_complete()
                .unwrap();
            assert_eq!(actual, fixture.oracle(&reference, "Trees", &trees));
            // Lean needs lcAny when compiling the generated projections.
            let records = RECORDS.replace("public section", "public import Init.Prelude\r\npublic section");
            let actual = native(&[("Records", &records)], "Records", SourceIleanLimits::default())
                .unwrap()
                .into_complete()
                .unwrap();
            assert_eq!(actual, fixture.oracle(&reference, "Records", &records));
            let tactics = native(&[("Tactics", TACTICS)], "Tactics", SourceIleanLimits::default())
                .unwrap()
                .into_complete()
                .unwrap();
            assert_tactic_references_exclude_local_hypotheses(&tactics);
            assert_eq!(
                tactics,
                fixture.oracle(&reference, "Tactics", TACTICS),
                "direct, refining and nested tactics differ from Reference"
            );
            assert!(!matches!(
                native(
                    &[("Tactics", TACTICS)],
                    "Tactics",
                    SourceIleanLimits {
                        max_references: 1,
                        ..Default::default()
                    }
                ),
                Ok(Outcome::Complete(_))
            ));
            let branches = native(
                &[("Branches", BRANCHES)],
                "Branches",
                SourceIleanLimits::default(),
            )
            .unwrap()
            .into_complete()
            .unwrap();
            for (name, expected) in [
                ("witness", vec!["selected", "tried", "ignored", "nested"]),
                (
                    "wrong",
                    vec!["selected", "tried", "nested", "nested", "rollback", "retried"],
                ),
                ("Q", vec!["wrong", "annotated", "tryAnnotated"]),
            ] {
                let usages = &branches.references[&IleanRefIdent::Const {
                    module: "Branches".into(),
                    name: name.into(),
                }]
                    .usages;
                assert_eq!(
                    usages
                        .iter()
                        .map(|usage| usage.parent_decl.as_deref().unwrap())
                        .collect::<Vec<_>>(),
                    expected,
                    "failed branches retain observations; unvisited branches and locals do not"
                );
            }
            assert_eq!(
                branches,
                fixture.oracle(&reference, "Branches", BRANCHES),
                "nested first/try observations differ from Reference"
            );
            let reference_count = branches
                .references
                .values()
                .map(|reference| reference.usages.len() + usize::from(reference.definition.is_some()))
                .sum::<usize>();
            assert!(!matches!(
                native(
                    &[("Branches", BRANCHES)],
                    "Branches",
                    SourceIleanLimits {
                        max_references: reference_count - 1,
                        ..Default::default()
                    }
                ),
                Ok(Outcome::Complete(_))
            ));
            // Failed field terms and typed introductions have real field-only
            // references. Neither local nor outer tactic rollback may erase
            // the native collector's refusal or publish incomplete metadata.
            for (name, source) in [
                (
                    "Unobserved",
                    "prelude\nimport Init.Tactics\ndef field (b : Prod Nat Bool) : Bool := by\n  first\n  | exact b.fst\n  | exact true\n",
                ),
                (
                    "UnobservedIntro",
                    "prelude\nimport Init.Tactics\ndef fieldAnnotation (b : Prod Type Type) : Bool → Bool := by\n  first\n  | intro (h : b.fst)\n  | intro h\n    exact h\n",
                ),
            ] {
                let oracle = fixture.oracle(&reference, name, source);
                assert!(oracle.references.keys().any(|key| {
                    matches!(key, IleanRefIdent::Const { name, .. } if name == "Prod.fst")
                }));
                let error = native(&[(name, source)], name, SourceIleanLimits::default())
                    .unwrap_err();
                assert_eq!(error.disposition().2, 5, "{error}");
                assert!(error.to_string().contains("field notation"), "{error}");
            }
            for (name, source) in [
                (
                    "TacticPublic",
                    "module\nprelude\npublic import Init.Tactics\npublic axiom P : Prop\nprivate axiom hidden : P\npublic theorem checked : P := by exact hidden\n",
                ),
                (
                    "TacticUnicode",
                    "prelude\r\nimport Init.Tactics\r\naxiom «P😀» : Prop\r\naxiom «p😀» : «P😀»\r\ntheorem «δ😀» : «P😀» := by exact «p😀»\r\n",
                ),
            ] {
                assert_eq!(
                    native(&[(name, source)], name, SourceIleanLimits::default())
                        .unwrap()
                        .into_complete()
                        .unwrap(),
                    fixture.oracle(&reference, name, source),
                    "{name} tactic .ilean differs from Reference"
                );
            }
            let dependency = "prelude\naxiom T : Type\naxiom source : T\n";
            std::fs::write(fixture.0.join("Dep.lean"), dependency).unwrap();
            let compiled = std::process::Command::new(&reference)
                .current_dir(&fixture.0)
                .args(["-o", "Dep.olean", "Dep.lean"])
                .output()
                .unwrap();
            assert!(
                compiled.status.success(),
                "{}{}",
                String::from_utf8_lossy(&compiled.stdout),
                String::from_utf8_lossy(&compiled.stderr)
            );
            let entry = "prelude\nimport Init.Tactics\nimport Dep\nnoncomputable def copy : T := by exact source\n";
            assert_eq!(
                native(
                    &[("TacticMain", entry), ("Dep", dependency)],
                    "TacticMain",
                    SourceIleanLimits::default()
                )
                .unwrap()
                .into_complete()
                .unwrap(),
                fixture.oracle(&reference, "TacticMain", entry),
                "tactic references preserve imported declaration owners"
            );
        })
        .unwrap()
        .join()
        .unwrap();
}
