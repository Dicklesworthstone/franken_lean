//! End-to-end and mutant-killing verification for `fln-wasm` browser Judge
//! surfaces: RFC 6962 transparency-log proofs, bounded paginated declaration
//! browsing and dependency-graph slices over real `.flnpack` capsules, OQ-12
//! offline package integrity, two-seat consensus, and service-worker cache
//! generation guarding (plan §16.4b, bead `fln-wasm-judge-browser-kvj`).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::io::Write as _;
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::thread;

use fln::capsule::{CapsuleLimits, PINNED_EPOCH, SCHEMA_OLEAN_CAPSULE, seal_olean_capsule};
use fln::{
    AxiomVal, BinderInfo, Budget, ConstantInfo, ConstantVal, ConstructorVal, ContentRoot,
    DefinitionSafety, DefinitionVal, Expr, InductiveVal, KVMap, Level, Mode, Name,
    OLEAN_ACCEPTED_VERSIONS, OLEAN_PIN_COMMIT, OLEAN_PIN_TAG, OLEAN_REGION_ALIGN,
    OleanModuleImport, OleanModuleInput, OleanModuleWriteInput, OleanWriteBudget, OleanWriteHeader,
    Outcome, RecursorRule, RecursorVal, ReducibilityHints, ReproducibilityProfile, TheoremVal,
    encode_olean_module,
};
use fln_core::mode::EpochId;
use fln_hash::canon::{CanonWriter, Canonical};
use fln_hash::cartridge::{
    CartridgeBuilderV1, CartridgeObjectKindV1, ObjectPortabilityV1, ObjectRequirementV1,
};
use fln_hash::domain::Digest;
use fln_wasm::{
    BrowseError, BrowseQuery, CacheAuditDecision, CacheGenerationError, CapsuleError,
    ConsensusVerdict, ConsistencyProof, DEFAULT_MAX_DEP_SLICE_DEPTH, DEFAULT_MAX_DEP_SLICE_NODES,
    DeclarationKind, EngineSeat, InclusionProof, LogCheckpoint, MAX_BROWSE_PAGE_SIZE,
    MAX_MERKLE_PROOF_DEPTH, OfflineCacheGenerationGuard, PackageAssetRole, PackageAssetSpec,
    PackageError, PackageManifestV1, ReceiptAttestation, ReceiptClaim, TransparencyError,
    TransparencyLogTree, UntrustedUiHint, Verdict, VerificationBudget, empty_tree_root,
    inspect_flnpack_capsule, reconcile_two_seat_verdicts, tlog_leaf_hash, verify_consistency_proof,
    verify_flnpack_capsule, verify_inclusion_proof, verify_receipt_attestation,
};

fn n(name: &str) -> Name {
    Name::from_components(name.split('.'))
}

fn b(index: u32) -> Expr {
    Expr::bvar(index).unwrap()
}

fn pi(binders: &[(&str, BinderInfo, Expr)], body: Expr) -> Expr {
    binders
        .iter()
        .rev()
        .fold(body, |body, (name, style, type_)| {
            Expr::forall_e(n(name), type_.clone(), body, *style)
        })
}

fn lam(binders: &[(&str, BinderInfo, Expr)], body: Expr) -> Expr {
    binders
        .iter()
        .rev()
        .fold(body, |body, (name, style, type_)| {
            Expr::lam(n(name), type_.clone(), body, *style)
        })
}

fn simple_axiom(name: &str) -> ConstantInfo {
    ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name: n(name),
            level_params: vec![],
            type_: Expr::sort(Level::zero()),
        },
        is_unsafe: false,
    })
}

fn proposition_alias(name: &str, target: &str) -> ConstantInfo {
    ConstantInfo::Defn(DefinitionVal {
        base: ConstantVal {
            name: n(name),
            level_params: vec![],
            type_: Expr::sort(Level::zero()),
        },
        value: Expr::const_(n(target), vec![]),
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Safe,
        all: vec![n(name)],
    })
}

fn generic_theorem(name: &str, forged: bool) -> ConstantInfo {
    let binders = [
        (
            n("A"),
            Expr::sort(Level::param(n("u"))),
            BinderInfo::Implicit,
        ),
        (
            n("P"),
            Expr::forall_e(n("x"), b(0), Expr::sort(Level::zero()), BinderInfo::Default),
            BinderInfo::Default,
        ),
        (n("a"), b(1), BinderInfo::Default),
        (n("h"), Expr::app(b(1), b(0)), BinderInfo::Default),
    ];
    let mut type_ = Expr::app(b(2), b(1));
    let mut value = b(u32::from(forged));
    for (binder_name, domain, style) in binders.into_iter().rev() {
        type_ = Expr::forall_e(binder_name.clone(), domain.clone(), type_, style);
        value = Expr::lam(binder_name, domain, value, style);
    }
    ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: n(name),
            level_params: vec![n("u")],
            type_,
        },
        value,
        all: vec![n(name)],
    })
}

fn unit_inductive(name: &str) -> Vec<ConstantInfo> {
    use BinderInfo::{Default, Implicit};
    let family = n(name);
    let constructor = n(&format!("{name}.unit"));
    let ty = || Expr::const_(family.clone(), vec![]);
    let unit = || Expr::const_(constructor.clone(), vec![]);
    let motive = pi(&[("t", Default, ty())], Expr::sort(Level::param(n("u"))));
    let minor = Expr::app(b(0), unit());
    vec![
        ConstantInfo::Induct(InductiveVal {
            base: ConstantVal {
                name: family.clone(),
                level_params: vec![],
                type_: Expr::sort(Level::one()),
            },
            num_params: 0,
            num_indices: 0,
            all: vec![family.clone()],
            ctors: vec![constructor.clone()],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }),
        ConstantInfo::Ctor(ConstructorVal {
            base: ConstantVal {
                name: constructor.clone(),
                level_params: vec![],
                type_: ty(),
            },
            induct: family.clone(),
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        }),
        ConstantInfo::Rec(RecursorVal {
            base: ConstantVal {
                name: n(&format!("{name}.rec")),
                level_params: vec![n("u")],
                type_: pi(
                    &[
                        ("motive", Implicit, motive.clone()),
                        ("unit", Default, minor.clone()),
                        ("t", Default, ty()),
                    ],
                    Expr::app(b(2), b(0)),
                ),
            },
            all: vec![family],
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 1,
            rules: vec![RecursorRule {
                ctor: constructor,
                nfields: 0,
                rhs: lam(
                    &[("motive", Default, motive), ("unit", Default, minor)],
                    b(0),
                ),
            }],
            k: false,
            is_unsafe: false,
        }),
    ]
}

fn encode_module(constants: &[ConstantInfo], imports: &[&str], region: u64) -> Vec<u8> {
    let imports: Vec<_> = imports
        .iter()
        .map(|name| OleanModuleImport {
            module: n(name),
            import_all: false,
            is_exported: true,
            is_meta: false,
        })
        .collect();
    encode_olean_module(
        OleanModuleWriteInput {
            is_module: false,
            imports: &imports,
            constants,
            extra_const_names: &[],
        },
        OleanWriteHeader {
            version: OLEAN_ACCEPTED_VERSIONS[0],
            flags: 1,
            lean_version: OLEAN_PIN_TAG.trim_start_matches('v'),
            githash: OLEAN_PIN_COMMIT,
            base_addr: region * OLEAN_REGION_ALIGN as u64,
        },
        OleanWriteBudget::default(),
    )
    .expect("encode olean")
    .bytes
}

fn untrusted_module_capsule(modules: &[(&str, &[u8], u64)]) -> Vec<u8> {
    let mut builder = CartridgeBuilderV1::new(PINNED_EPOCH, ContentRoot::new([0u8; 32]));
    let mut modules = modules.to_vec();
    modules.sort_by_key(|(name, _, _)| n(name));
    let objects: Vec<_> = modules
        .iter()
        .map(|(_, bytes, _)| {
            builder.add_object(
                CartridgeObjectKindV1::Declaration,
                ObjectRequirementV1::Required,
                ObjectPortabilityV1::EpochBound,
                bytes.to_vec(),
            )
        })
        .collect();
    let mut profile = CanonWriter::new();
    profile.schema(SCHEMA_OLEAN_CAPSULE);
    profile.u64(PINNED_EPOCH.get() as u64);
    profile.u64((PINNED_EPOCH.get() >> 64) as u64);
    profile.u8(Mode::Sound.tag());
    profile.u8(ReproducibilityProfile::Standard.tag());
    profile.str(OLEAN_PIN_TAG);
    profile.str(OLEAN_PIN_COMMIT);
    KVMap::new().write_body(&mut profile);
    profile.digest(&Digest([0; 32]));
    profile.digest(&Digest([0; 32]));
    profile.u64(modules.len() as u64);
    for ((name, _, declarations), object) in modules.iter().zip(objects) {
        n(name).write_body(&mut profile);
        profile.digest(&object.digest());
        profile.bool(false);
        profile.digest(&Digest([0; 32]));
        profile.digest(&Digest([0; 32]));
        profile.u64(*declarations);
    }
    let receipt = builder.add_object(
        CartridgeObjectKindV1::Receipt,
        ObjectRequirementV1::Required,
        ObjectPortabilityV1::EpochBound,
        profile.into_bytes(),
    );
    builder.add_root_receipt(receipt);
    builder
        .build()
        .expect("valid transport")
        .to_canonical_bytes()
        .expect("encode transport")
}

fn erased_theorem(info: &ConstantInfo) -> ConstantInfo {
    let ConstantInfo::Thm(theorem) = info else {
        panic!("expected theorem");
    };
    ConstantInfo::Axiom(AxiomVal {
        base: theorem.base.clone(),
        is_unsafe: false,
    })
}

fn seal_rich_two_module_capsule() -> Vec<u8> {
    let mut base_consts = vec![
        simple_axiom("Base.P"),
        proposition_alias("Base.Q", "Base.P"),
        generic_theorem("Base.ok", false),
    ];
    base_consts.extend(unit_inductive("Base.Unit"));

    let top_consts = vec![
        proposition_alias("Top.chain", "Base.Q"),
        generic_theorem("Top.ok", false),
    ];

    let base_bytes = encode_module(&base_consts, &[], 2);
    let top_bytes = encode_module(&top_consts, &["Base"], 3);
    let base_name = n("Base");
    let top_name = n("Top");
    let inputs = [
        OleanModuleInput {
            name: &base_name,
            artifact: &base_bytes,
            server_artifact: None,
            private_artifact: None,
        },
        OleanModuleInput {
            name: &top_name,
            artifact: &top_bytes,
            server_artifact: None,
            private_artifact: None,
        },
    ];
    let limits = CapsuleLimits::new(16 * 1024 * 1024, Budget::for_stack_bytes(2 * 1024 * 1024));
    match seal_olean_capsule(&inputs, &KVMap::new(), PINNED_EPOCH, limits).expect("seal capsule") {
        Outcome::Complete(sealed) => sealed.bytes,
        other => panic!("expected Complete sealed capsule, got {other:?}"),
    }
}

fn ill_typed_def(name: &str) -> ConstantInfo {
    ConstantInfo::Defn(DefinitionVal {
        base: ConstantVal {
            name: n(name),
            level_params: vec![],
            type_: Expr::sort(Level::zero()),
        },
        value: Expr::sort(Level::zero()),
        hints: ReducibilityHints::Opaque,
        safety: DefinitionSafety::Safe,
        all: vec![n(name)],
    })
}

fn build_forged_two_module_capsule() -> Vec<u8> {
    let base_consts = vec![simple_axiom("Base.P"), generic_theorem("Base.ok", false)];
    let top_consts = vec![ill_typed_def("Top.bad")];
    let base_bytes = encode_module(&base_consts, &[], 2);
    let top_bytes = encode_module(&top_consts, &["Base"], 3);
    untrusted_module_capsule(&[("Base", &base_bytes, 2), ("Top", &top_bytes, 1)])
}

#[test]
fn real_capsule_inspect_browse_deps_and_transparency_end_to_end() {
    let capsule_bytes = seal_rich_two_module_capsule();
    let budget = VerificationBudget::default();

    let direct_verdict = verify_flnpack_capsule(&capsule_bytes, budget);
    let report = inspect_flnpack_capsule(&capsule_bytes, budget);
    assert_eq!(report.verdict, direct_verdict);
    assert_eq!(report.verdict, Verdict::Accepted { declarations: 8 });

    let binding = report.binding.expect("decoded capsule binding");
    assert_eq!(binding.declaration_count, 8);
    let browser = report.browser.expect("capsule browser");
    assert!(browser.is_verified_accepted());
    assert_eq!(browser.modules().len(), 2);
    assert_eq!(browser.modules()[0].name, n("Base"));
    assert_eq!(browser.modules()[1].name, n("Top"));
    assert_eq!(browser.modules()[1].imports, vec![n("Base")]);
    assert_eq!(browser.declaration_count(), 8);

    // Paginate through all 8 declarations with page_size = 3 -> 3 + 3 + 2.
    let mut seen_names = Vec::new();
    let mut offset = 0;
    loop {
        let page = browser.browse_declarations(&BrowseQuery {
            offset,
            page_size: 3,
            module_filter: None,
            name_prefix: None,
            kind_filter: None,
        });
        assert_eq!(page.verdict_status, "accepted");
        assert!(page.accepted);
        assert_eq!(page.total_matching, 8);
        assert_eq!(page.page_size, 3);
        let json = page.to_json();
        assert!(json.contains("\"schema\":\"fln.wasm-judge-browse/1\""));
        assert!(json.contains("\"accepted\":true"));
        seen_names.extend(page.items.iter().map(|d| d.name.clone()));
        if !page.has_more {
            break;
        }
        offset += page.items.len();
    }
    assert_eq!(seen_names.len(), 8);
    let mut sorted_names = seen_names.clone();
    sorted_names.sort();
    assert_eq!(seen_names, sorted_names);

    // Clamp extreme page_size bounds (0 -> 1, 9999 -> MAX_BROWSE_PAGE_SIZE).
    let zero_page = browser.browse_declarations(&BrowseQuery {
        page_size: 0,
        ..BrowseQuery::default()
    });
    assert_eq!(zero_page.page_size, 1);
    assert_eq!(zero_page.items.len(), 1);

    let huge_page = browser.browse_declarations(&BrowseQuery {
        page_size: 9_999,
        ..BrowseQuery::default()
    });
    assert_eq!(huge_page.page_size, MAX_BROWSE_PAGE_SIZE);
    assert_eq!(huge_page.items.len(), 8);

    // Filter by module, kind, and prefix.
    let top_defs = browser.browse_declarations(&BrowseQuery {
        offset: 0,
        page_size: 10,
        module_filter: Some(n("Top")),
        name_prefix: Some("Top.".to_owned()),
        kind_filter: Some(DeclarationKind::Definition),
    });
    assert_eq!(top_defs.total_matching, 1);
    assert_eq!(top_defs.items[0].name, n("Top.chain"));
    assert_eq!(top_defs.items[0].direct_dependencies, vec![n("Base.Q")]);

    // Bounded dependency closure from Top.chain -> Base.Q -> Base.P (axiom).
    let slice = browser
        .dependency_closure(
            &n("Top.chain"),
            DEFAULT_MAX_DEP_SLICE_NODES,
            DEFAULT_MAX_DEP_SLICE_DEPTH,
        )
        .expect("dependency closure");
    assert_eq!(slice.verdict_status, "accepted");
    assert!(slice.accepted);
    assert_eq!(slice.max_depth_reached, 2);
    assert_eq!(slice.nodes.len(), 3);
    assert_eq!(slice.axioms_in_slice, vec![n("Base.P")]);
    assert!(slice.external_references.is_empty());
    assert_eq!(
        slice.edges,
        vec![(n("Base.Q"), n("Base.P")), (n("Top.chain"), n("Base.Q"))]
    );
    let deps_json = slice.to_json();
    assert!(deps_json.contains("\"schema\":\"fln.wasm-judge-deps/1\""));
    assert!(deps_json.contains("\"axioms_in_slice\":[\"Base.P\"]"));

    // Recursor captures both inductive family and constructor edges.
    let rec_slice = browser
        .dependency_closure(&n("Base.Unit.rec"), 32, 8)
        .expect("recursor closure");
    let rec_names: Vec<_> = rec_slice
        .nodes
        .iter()
        .map(|node| node.name.clone())
        .collect();
    assert!(rec_names.contains(&n("Base.Unit")));
    assert!(rec_names.contains(&n("Base.Unit.unit")));

    // FL-INV-07 fail-closed budget enforcement on dependency closure.
    assert!(matches!(
        browser.dependency_closure(&n("Top.chain"), 2, 8),
        Err(BrowseError::BudgetExceeded { max_nodes: 2, .. })
    ));
    assert!(matches!(
        browser.dependency_closure(&n("Top.chain"), 16, 1),
        Err(BrowseError::BudgetExceeded { max_depth: 1, .. })
    ));
    assert_eq!(
        browser.dependency_closure(&n("Top.chain"), 0, 8),
        Err(BrowseError::InvalidBudget)
    );
    assert_eq!(
        browser.dependency_closure(&n("Does.Not.Exist"), 16, 8),
        Err(BrowseError::UnknownDeclaration(n("Does.Not.Exist")))
    );

    // Bind the real capsule receipt into an append-only transparency log and verify
    // both RFC 6962 inclusion and consistency from a prior checkpoint.
    let mut tlog = TransparencyLogTree::new();
    tlog.append_entry(b"genesis-receipt-0");
    tlog.append_entry(b"prior-receipt-1");
    tlog.append_entry(b"prior-receipt-2");
    let prior_cp = tlog.checkpoint("fln.tlog.primary/1");

    let claim = binding.to_receipt_claim();
    let leaf_index = tlog.append_receipt(&claim);
    tlog.append_entry(b"later-receipt-4");
    tlog.append_entry(b"later-receipt-5");
    tlog.append_entry(b"later-receipt-6");
    let current_cp = tlog.checkpoint("fln.tlog.primary/1");
    let inclusion = tlog.inclusion_proof(leaf_index).expect("inclusion proof");
    let consistency = tlog
        .consistency_proof(prior_cp.tree_size)
        .expect("consistency proof");

    let attestation = ReceiptAttestation {
        claim: claim.clone(),
        checkpoint: current_cp,
        inclusion,
        prior_consistency: Some((prior_cp, consistency)),
    };
    let verified = verify_receipt_attestation(&attestation, &claim).expect("verified attestation");
    assert_eq!(verified.tree_size, 7);
    assert_eq!(verified.leaf_index, 3);
    assert_eq!(verified.consistency_verified_from, Some(3));
    let tlog_json = verified.to_json();
    assert!(tlog_json.contains("\"schema\":\"fln.wasm-judge-transparency/1\""));
    assert!(tlog_json.contains("\"verified\":true"));
    assert!(tlog_json.contains("\"consistency_verified_from\":3"));
}

#[test]
fn forged_or_malformed_capsules_never_masquerade_as_accepted_in_browser() {
    let forged_bytes = build_forged_two_module_capsule();
    let forged_report = inspect_flnpack_capsule(&forged_bytes, VerificationBudget::default());
    assert_eq!(
        forged_report.verdict,
        Verdict::Rejected {
            first_rejection: n("Top.bad"),
            rejection_count: 1,
        }
    );
    let browser = forged_report.browser.expect("decoded rejected browser");
    assert!(!browser.is_verified_accepted());
    let page = browser.browse_declarations(&BrowseQuery::default());
    assert_eq!(page.verdict_status, "rejected");
    assert!(!page.accepted);
    assert!(page.to_json().contains("\"accepted\":false"));

    // Corrupt archive yields Malformed and exposes no browser/binding.
    let corrupt_report = inspect_flnpack_capsule(b"not-a-cartridge", VerificationBudget::default());
    assert!(matches!(corrupt_report.verdict, Verdict::Malformed(_)));
    assert!(corrupt_report.binding.is_none());
    assert!(corrupt_report.browser.is_none());

    // Tiny step budget yields Inconclusive (FL-INV-07).
    let valid_bytes = seal_rich_two_module_capsule();
    let tight = VerificationBudget {
        max_steps: 2,
        ..VerificationBudget::default()
    };
    let inc_report = inspect_flnpack_capsule(&valid_bytes, tight);
    assert!(matches!(inc_report.verdict, Verdict::Inconclusive { .. }));
    assert!(!inc_report.verdict.is_accepted());

    // Regression: when importer `Alpha` sorts before defining module `Zeta` and
    // repeats `Zeta.ok` as a compatible erased axiom, topological indexing must
    // attribute `Zeta.ok` to `Zeta` as `Theorem` (not `Alpha` as `Axiom`).
    let zeta_thm = generic_theorem("Zeta.ok", false);
    let zeta_bytes = encode_module(std::slice::from_ref(&zeta_thm), &[], 2);
    let alpha_bytes = encode_module(&[erased_theorem(&zeta_thm)], &["Zeta"], 3);
    let repeat_capsule =
        untrusted_module_capsule(&[("Alpha", &alpha_bytes, 1), ("Zeta", &zeta_bytes, 1)]);
    let repeat_report = inspect_flnpack_capsule(&repeat_capsule, VerificationBudget::default());
    assert_eq!(repeat_report.verdict, Verdict::Accepted { declarations: 2 });
    let repeat_browser = repeat_report.browser.expect("repeat browser");
    let indexed = repeat_browser
        .get_declaration(&n("Zeta.ok"))
        .expect("Zeta.ok indexed");
    assert_eq!(indexed.module, n("Zeta"));
    assert_eq!(indexed.kind, DeclarationKind::Theorem);
}

#[test]
fn rfc6962_inclusion_and_consistency_exhaustive_sizes_and_mutant_kills() {
    assert_ne!(empty_tree_root(), tlog_leaf_hash(&[]));

    // Exhaustively check all inclusion proofs for tree sizes 1..=17 and all
    // consistency proofs for 1 <= first <= second <= 17.
    let mut tree = TransparencyLogTree::new();
    let mut historical_roots: Vec<Digest> = Vec::new();
    for size in 1u64..=17 {
        let entry = format!("entry-{size}");
        tree.append_entry(entry.as_bytes());
        let root = tree.root();
        historical_roots.push(root);

        for leaf_idx in 0..size {
            let leaf_hash = tlog_leaf_hash(format!("entry-{}", leaf_idx + 1).as_bytes());
            let proof = tree.inclusion_proof(leaf_idx).expect("inclusion");
            verify_inclusion_proof(leaf_hash, &proof, root).expect("valid inclusion");
        }

        for first in 1u64..=size {
            let consistency = tree.consistency_proof(first).expect("consistency");
            let first_root = historical_roots[(first - 1) as usize];
            assert_eq!(tree.root_at(first).unwrap(), first_root);
            verify_consistency_proof(first_root, root, &consistency).expect("valid consistency");
        }
    }

    // Mutant kills on inclusion verification.
    let valid_proof = tree.inclusion_proof(5).unwrap();
    let leaf5 = tlog_leaf_hash(b"entry-6");
    let root17 = tree.root();

    // 1. Bit-flipped leaf hash fails.
    let mut flipped_leaf = leaf5;
    flipped_leaf.0[0] ^= 0x01;
    assert!(matches!(
        verify_inclusion_proof(flipped_leaf, &valid_proof, root17),
        Err(TransparencyError::RootMismatch { .. })
    ));

    // 2. Wrong leaf_index fails.
    let mut wrong_idx = valid_proof.clone();
    wrong_idx.leaf_index = 4;
    assert!(matches!(
        verify_inclusion_proof(leaf5, &wrong_idx, root17),
        Err(TransparencyError::RootMismatch { .. })
    ));

    // 3. Trailing junk sibling hash fails (ProofTooLong).
    let mut trailing = valid_proof.clone();
    trailing.audit_path.push(Digest([0xaa; 32]));
    assert_eq!(
        verify_inclusion_proof(leaf5, &trailing, root17),
        Err(TransparencyError::ProofTooLong)
    );

    // 4. Truncated proof fails (ProofTooShort).
    let mut truncated = valid_proof.clone();
    truncated.audit_path.pop();
    assert_eq!(
        verify_inclusion_proof(leaf5, &truncated, root17),
        Err(TransparencyError::ProofTooShort)
    );

    // 5. Out-of-range index, empty tree, and depth overflow fail.
    assert!(matches!(
        verify_inclusion_proof(
            leaf5,
            &InclusionProof {
                leaf_index: 17,
                tree_size: 17,
                audit_path: vec![],
            },
            root17
        ),
        Err(TransparencyError::LeafIndexOutOfRange { .. })
    ));
    assert_eq!(
        verify_inclusion_proof(
            leaf5,
            &InclusionProof {
                leaf_index: 0,
                tree_size: 0,
                audit_path: vec![],
            },
            root17
        ),
        Err(TransparencyError::EmptyTree)
    );
    assert!(matches!(
        verify_inclusion_proof(
            leaf5,
            &InclusionProof {
                leaf_index: 0,
                tree_size: 2,
                audit_path: vec![Digest([0u8; 32]); MAX_MERKLE_PROOF_DEPTH + 1],
            },
            root17
        ),
        Err(TransparencyError::ProofDepthExceeded { .. })
    ));

    // Mutant kills on consistency verification: forked history rewrite!
    let mut forked = TransparencyLogTree::new();
    for size in 1u64..=17 {
        let entry = if size == 2 {
            "REWRITTEN-HISTORY-2".to_owned()
        } else {
            format!("entry-{size}")
        };
        forked.append_entry(entry.as_bytes());
    }
    let forked_consistency = forked.consistency_proof(5).unwrap();
    let original_root_5 = historical_roots[4];
    assert!(matches!(
        verify_consistency_proof(original_root_5, forked.root(), &forked_consistency),
        Err(TransparencyError::PriorRootMismatch { .. })
    ));

    // Invalid consistency sizes & same-size trailing hashes.
    assert!(matches!(
        verify_consistency_proof(
            original_root_5,
            root17,
            &ConsistencyProof {
                first_size: 0,
                second_size: 5,
                proof_hashes: vec![],
            }
        ),
        Err(TransparencyError::InvalidConsistencySizes { .. })
    ));
    assert!(matches!(
        verify_consistency_proof(
            original_root_5,
            root17,
            &ConsistencyProof {
                first_size: 6,
                second_size: 5,
                proof_hashes: vec![],
            }
        ),
        Err(TransparencyError::InvalidConsistencySizes { .. })
    ));
    assert_eq!(
        verify_consistency_proof(
            original_root_5,
            original_root_5,
            &ConsistencyProof {
                first_size: 5,
                second_size: 5,
                proof_hashes: vec![Digest([1u8; 32])],
            }
        ),
        Err(TransparencyError::ProofTooLong)
    );

    // Mutant kills on ReceiptAttestation binding.
    let claim_a = ReceiptClaim::pinned(Digest([1u8; 32]), Digest([2u8; 32]), Digest([3u8; 32]), 8);
    let mut claim_b = claim_a.clone();
    claim_b.result_root = Digest([9u8; 32]);

    let mut log = TransparencyLogTree::new();
    let idx = log.append_receipt(&claim_a);
    let cp = log.checkpoint("log-main");
    let att = ReceiptAttestation {
        claim: claim_a.clone(),
        checkpoint: cp.clone(),
        inclusion: log.inclusion_proof(idx).unwrap(),
        prior_consistency: None,
    };
    assert_eq!(
        verify_receipt_attestation(&att, &claim_b),
        Err(TransparencyError::CapsuleBindingMismatch {
            field: "result_root"
        })
    );

    let mut bad_pin_att = att.clone();
    bad_pin_att.claim.epoch = EpochId::new(999);
    assert_eq!(
        verify_receipt_attestation(&bad_pin_att, &claim_a),
        Err(TransparencyError::PinMismatch)
    );

    let mut bad_origin_att = att.clone();
    bad_origin_att.prior_consistency = Some((
        LogCheckpoint {
            log_id: "different-log".to_owned(),
            tree_size: 1,
            root_hash: cp.root_hash,
        },
        ConsistencyProof {
            first_size: 1,
            second_size: 1,
            proof_hashes: vec![],
        },
    ));
    assert!(matches!(
        verify_receipt_attestation(&bad_origin_att, &claim_a),
        Err(TransparencyError::LogOriginMismatch { .. })
    ));

    // Blank/whitespace checkpoint log_id must be rejected.
    let mut blank_origin_att = att;
    blank_origin_att.checkpoint.log_id = "   ".to_owned();
    assert_eq!(
        verify_receipt_attestation(&blank_origin_att, &claim_a),
        Err(TransparencyError::EmptyLogOrigin)
    );
}

#[test]
fn oq12_package_manifest_two_seat_consensus_and_cache_guard_mutant_kills() {
    let wasm_bytes = b"\0asm\x01\x00\x00\x00fake-core-wasm-payload";
    let worker_bytes = b"self.onmessage = () => {};";
    let ui_bytes = b"<!doctype html><title>FrankenLean Judge</title>";
    let fixture_bytes = b"FLN-FIXTURE-BUNDLE";

    let manifest = PackageManifestV1::pinned(
        1,
        vec![
            PackageAssetSpec::from_bytes("judge.wasm", PackageAssetRole::CoreWasm, wasm_bytes),
            PackageAssetSpec::from_bytes("worker.js", PackageAssetRole::WorkerScript, worker_bytes),
            PackageAssetSpec::from_bytes("index.html", PackageAssetRole::UiShell, ui_bytes),
            PackageAssetSpec::from_bytes(
                "fixtures/sample.flnpack",
                PackageAssetRole::FixtureBundle,
                fixture_bytes,
            ),
        ],
    );

    let mut files: BTreeMap<String, &[u8]> = BTreeMap::new();
    files.insert("judge.wasm".to_owned(), wasm_bytes.as_slice());
    files.insert("worker.js".to_owned(), worker_bytes.as_slice());
    files.insert("index.html".to_owned(), ui_bytes.as_slice());
    files.insert(
        "fixtures/sample.flnpack".to_owned(),
        fixture_bytes.as_slice(),
    );

    let verified_v1 = manifest.verify_bundle(&files).expect("valid v1 bundle");
    assert_eq!(verified_v1.generation, 1);
    assert_eq!(verified_v1.asset_count, 4);
    assert!(
        verified_v1
            .to_json()
            .contains("\"schema\":\"fln.wasm-judge-package/1\"")
    );

    // Mutant 1: single flipped byte in CoreWasm fails DigestMismatch.
    let mut tampered_wasm = wasm_bytes.to_vec();
    tampered_wasm[8] ^= 0xff;
    let mut bad_files = files.clone();
    bad_files.insert("judge.wasm".to_owned(), tampered_wasm.as_slice());
    assert!(matches!(
        manifest.verify_bundle(&bad_files),
        Err(PackageError::DigestMismatch { path, .. }) if path == "judge.wasm"
    ));

    // Mutant 2: length drift fails SizeMismatch.
    let mut short_files = files.clone();
    short_files.insert("worker.js".to_owned(), b"short".as_slice());
    assert!(matches!(
        manifest.verify_bundle(&short_files),
        Err(PackageError::SizeMismatch { path, .. }) if path == "worker.js"
    ));

    // Mutant 3: unmanifested extra file fails UnmanifestedAsset.
    let mut extra_files = files.clone();
    extra_files.insert("smuggled.js".to_owned(), b"evil()".as_slice());
    assert_eq!(
        manifest.verify_bundle(&extra_files),
        Err(PackageError::UnmanifestedAsset("smuggled.js".to_owned()))
    );

    // Mutant 4: unknown manifest version fails UnsupportedVersion.
    let mut bad_ver = manifest.clone();
    bad_ver.version = 2;
    assert_eq!(
        bad_ver.verify_bundle(&files),
        Err(PackageError::UnsupportedVersion(2))
    );

    // Mutant 5: missing required role fails MissingRequiredRole.
    let mut missing_worker = manifest.clone();
    missing_worker
        .assets
        .retain(|a| a.role != PackageAssetRole::WorkerScript);
    assert_eq!(
        missing_worker.verify_bundle(&files),
        Err(PackageError::MissingRequiredRole(
            PackageAssetRole::WorkerScript
        ))
    );

    // Mutant 6: unsafe relative path fails InvalidAssetPath.
    let mut traversal = manifest.clone();
    traversal.assets[0].path = "../escape.wasm".to_owned();
    assert!(matches!(
        traversal.verify_bundle(&files),
        Err(PackageError::InvalidAssetPath(_))
    ));

    // Mutant 7: generation 0 fails InvalidGeneration.
    let mut gen0 = manifest.clone();
    gen0.generation = 0;
    assert_eq!(
        gen0.verify_bundle(&files),
        Err(PackageError::InvalidGeneration)
    );

    // Mutant 8: pin drift fails PinMismatch.
    let mut bad_pin = manifest.clone();
    bad_pin.pin_tag = "v4.99.0".to_owned();
    assert_eq!(
        bad_pin.verify_bundle(&files),
        Err(PackageError::PinMismatch)
    );

    // Mutant 9: CoreWasm lacking the WebAssembly v1 binary header fails InvalidAssetContent.
    let fake_wasm = b"not-a-wasm-module";
    let bad_wasm_manifest = PackageManifestV1::pinned(
        1,
        vec![
            PackageAssetSpec::from_bytes("judge.wasm", PackageAssetRole::CoreWasm, fake_wasm),
            PackageAssetSpec::from_bytes("worker.js", PackageAssetRole::WorkerScript, worker_bytes),
            PackageAssetSpec::from_bytes("index.html", PackageAssetRole::UiShell, ui_bytes),
        ],
    );
    let mut bad_wasm_files: BTreeMap<String, &[u8]> = BTreeMap::new();
    bad_wasm_files.insert("judge.wasm".to_owned(), fake_wasm.as_slice());
    bad_wasm_files.insert("worker.js".to_owned(), worker_bytes.as_slice());
    bad_wasm_files.insert("index.html".to_owned(), ui_bytes.as_slice());
    assert!(matches!(
        bad_wasm_manifest.verify_bundle(&bad_wasm_files),
        Err(PackageError::InvalidAssetContent { path, .. }) if path == "judge.wasm"
    ));

    // Mutant 10: empty required WorkerScript fails InvalidAssetContent.
    let empty_worker = b"";
    let empty_worker_manifest = PackageManifestV1::pinned(
        1,
        vec![
            PackageAssetSpec::from_bytes("judge.wasm", PackageAssetRole::CoreWasm, wasm_bytes),
            PackageAssetSpec::from_bytes("worker.js", PackageAssetRole::WorkerScript, empty_worker),
            PackageAssetSpec::from_bytes("index.html", PackageAssetRole::UiShell, ui_bytes),
        ],
    );
    let mut empty_worker_files: BTreeMap<String, &[u8]> = BTreeMap::new();
    empty_worker_files.insert("judge.wasm".to_owned(), wasm_bytes.as_slice());
    empty_worker_files.insert("worker.js".to_owned(), empty_worker.as_slice());
    empty_worker_files.insert("index.html".to_owned(), ui_bytes.as_slice());
    assert!(matches!(
        empty_worker_manifest.verify_bundle(&empty_worker_files),
        Err(PackageError::InvalidAssetContent { path, .. }) if path == "worker.js"
    ));

    // Two-seat consensus mutant kills.
    let acc5 = Verdict::Accepted { declarations: 5 };
    let acc4 = Verdict::Accepted { declarations: 4 };
    let rej = Verdict::Rejected {
        first_rejection: n("Bad.thm"),
        rejection_count: 1,
    };
    let inc = Verdict::Inconclusive {
        verified_so_far: 3,
        reason: "step limit".to_owned(),
    };
    let mal = Verdict::Malformed(CapsuleError::BadMagic);

    // UntrustedUiHint exists for display only and cannot enter reconcile_two_seat_verdicts.
    let _hint = UntrustedUiHint {
        label: "cached-preview".to_owned(),
        suggested_accepted: true,
        note: "never authoritative".to_owned(),
    };

    let ok = reconcile_two_seat_verdicts(Some(&acc5), Some(&acc5));
    assert_eq!(ok, ConsensusVerdict::Accepted { declarations: 5 });
    assert!(ok.is_accepted());
    assert!(
        ok.to_json()
            .contains("\"schema\":\"fln.wasm-judge-consensus/1\"")
    );

    // Disagreement MUST halt (never outvote).
    let halt_rej = reconcile_two_seat_verdicts(Some(&acc5), Some(&rej));
    assert!(halt_rej.is_disagreement_halt());
    assert!(!halt_rej.is_accepted());

    let halt_count = reconcile_two_seat_verdicts(Some(&acc5), Some(&acc4));
    assert!(halt_count.is_disagreement_halt());

    let halt_mal = reconcile_two_seat_verdicts(Some(&acc5), Some(&mal));
    assert!(halt_mal.is_disagreement_halt());

    let halt_rej_mal = reconcile_two_seat_verdicts(Some(&rej), Some(&mal));
    assert!(halt_rej_mal.is_disagreement_halt());

    // Skipped seat fails closed.
    assert!(matches!(
        reconcile_two_seat_verdicts(Some(&acc5), None),
        ConsensusVerdict::SeatMissing { missing_seats, .. }
            if missing_seats == vec![EngineSeat::IndependentChecker]
    ));
    assert!(matches!(
        reconcile_two_seat_verdicts(None, Some(&acc5)),
        ConsensusVerdict::SeatMissing { missing_seats, .. }
            if missing_seats == vec![EngineSeat::K1Kernel]
    ));

    // Inconclusive NEVER promotes to acceptance or rejection (FL-INV-07).
    assert!(matches!(
        reconcile_two_seat_verdicts(Some(&acc5), Some(&inc)),
        ConsensusVerdict::Inconclusive { .. }
    ));
    assert!(matches!(
        reconcile_two_seat_verdicts(Some(&rej), Some(&inc)),
        ConsensusVerdict::Inconclusive { .. }
    ));
    assert!(matches!(
        reconcile_two_seat_verdicts(Some(&rej), Some(&rej)),
        ConsensusVerdict::Rejected { .. }
    ));
    assert!(matches!(
        reconcile_two_seat_verdicts(Some(&mal), Some(&mal)),
        ConsensusVerdict::Malformed { .. }
    ));

    // Service-worker offline cache generation guard mutant kills.
    let mut guard = OfflineCacheGenerationGuard::from_verified_bundle(&verified_v1);
    assert_eq!(
        guard.audit_cache_state(&[(1, verified_v1.bundle_digest)]),
        CacheAuditDecision::Healthy {
            generation: 1,
            bundle_digest: verified_v1.bundle_digest,
        }
    );

    // Build verified v2 bundle.
    let wasm_v2 = b"\0asm\x01\x00\x00\x00fake-core-wasm-payload-v2";
    let manifest_v2 = PackageManifestV1::pinned(
        2,
        vec![
            PackageAssetSpec::from_bytes("judge.wasm", PackageAssetRole::CoreWasm, wasm_v2),
            PackageAssetSpec::from_bytes("worker.js", PackageAssetRole::WorkerScript, worker_bytes),
            PackageAssetSpec::from_bytes("index.html", PackageAssetRole::UiShell, ui_bytes),
        ],
    );
    let mut files_v2: BTreeMap<String, &[u8]> = BTreeMap::new();
    files_v2.insert("judge.wasm".to_owned(), wasm_v2.as_slice());
    files_v2.insert("worker.js".to_owned(), worker_bytes.as_slice());
    files_v2.insert("index.html".to_owned(), ui_bytes.as_slice());
    let verified_v2 = manifest_v2.verify_bundle(&files_v2).expect("valid v2");

    // Mixed generations (including a rogue gen 99) enter quarantine and stay
    // quarantined until atomic activation, which must evict BOTH gen 1 and 99.
    assert!(matches!(
        guard.audit_cache_state(&[
            (1, verified_v1.bundle_digest),
            (99, verified_v2.bundle_digest),
        ]),
        CacheAuditDecision::Quarantined { .. }
    ));
    assert!(guard.is_quarantined());
    assert!(matches!(
        guard.audit_cache_state(&[(1, verified_v1.bundle_digest)]),
        CacheAuditDecision::Quarantined { .. }
    ));

    // Atomic upgrade to gen-2 evicts gen-1 and rogue gen-99, marks quarantined
    // cache clear, and restores Healthy state.
    let plan = guard
        .activate_verified_bundle(&verified_v2)
        .expect("upgrade to gen 2");
    assert_eq!(plan.active_generation, 2);
    assert_eq!(plan.evict_generations, vec![1, 99]);
    assert!(plan.clear_quarantined_cache);
    assert!(!guard.is_quarantined());
    assert_eq!(
        guard.audit_cache_state(&[(2, verified_v2.bundle_digest)]),
        CacheAuditDecision::Healthy {
            generation: 2,
            bundle_digest: verified_v2.bundle_digest,
        }
    );

    // Rollback to gen-1 is refused.
    assert_eq!(
        guard.activate_verified_bundle(&verified_v1),
        Err(CacheGenerationError::RollbackRefused {
            active_generation: 2,
            requested_generation: 1,
        })
    );

    // Same-generation digest drift is refused.
    let mut drifted_v2 = verified_v2.clone();
    drifted_v2.bundle_digest.0[0] ^= 0x55;
    assert!(matches!(
        guard.activate_verified_bundle(&drifted_v2),
        Err(CacheGenerationError::SameGenerationDigestDrift { generation: 2, .. })
    ));

    // Generation 0 is reserved and refused.
    let mut gen0_bundle = verified_v2;
    gen0_bundle.generation = 0;
    assert_eq!(
        guard.activate_verified_bundle(&gen0_bundle),
        Err(CacheGenerationError::InvalidGeneration)
    );
}

#[test]
fn fl_inv_01_parallel_determinism_across_1_8_32_threads() {
    let capsule = Arc::new(seal_rich_two_module_capsule());

    let run_once = |bytes: &[u8]| -> (String, String, String, String) {
        let report = inspect_flnpack_capsule(bytes, VerificationBudget::default());
        let verdict_json = report.verdict.to_json();
        let browser = report.browser.expect("browser");
        let browse_json = browser
            .browse_declarations(&BrowseQuery {
                offset: 0,
                page_size: 4,
                ..BrowseQuery::default()
            })
            .to_json();
        let deps_json = browser
            .dependency_closure(&n("Top.chain"), 64, 16)
            .expect("deps")
            .to_json();
        let claim = browser.binding().to_receipt_claim();
        let mut tlog = TransparencyLogTree::new();
        tlog.append_entry(b"seed-0");
        let idx = tlog.append_receipt(&claim);
        let cp = tlog.checkpoint("fln.tlog/1");
        let att = ReceiptAttestation {
            claim: claim.clone(),
            checkpoint: cp,
            inclusion: tlog.inclusion_proof(idx).unwrap(),
            prior_consistency: None,
        };
        let tlog_json = verify_receipt_attestation(&att, &claim).unwrap().to_json();
        (verdict_json, browse_json, deps_json, tlog_json)
    };

    let baseline = run_once(&capsule);
    for &threads in &[1usize, 8, 32] {
        let handles: Vec<_> = (0..threads)
            .map(|_| {
                let bytes = Arc::clone(&capsule);
                thread::spawn(move || run_once(&bytes))
            })
            .collect();
        for handle in handles {
            let observed = handle.join().expect("thread join");
            assert_eq!(observed, baseline, "FL-INV-01 drift at {threads} threads");
        }
    }
}

#[test]
fn fln_wasm_judge_cli_browse_and_deps_wire_real_capsule_and_enforce_fl_inv_07() {
    let run_cli = |args: &[&str], input: &[u8]| -> std::process::Output {
        let mut child = Command::new(env!("CARGO_BIN_EXE_fln-wasm-judge"))
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn fln-wasm-judge");
        child
            .stdin
            .as_mut()
            .expect("stdin")
            .write_all(input)
            .expect("write capsule");
        child.wait_with_output().expect("wait fln-wasm-judge")
    };

    let capsule = seal_rich_two_module_capsule();

    // --browse emits fln.wasm-judge-browse/1 and exits 0 on accepted capsule.
    let browse_out = run_cli(
        &[
            "--browse",
            "--page-size",
            "2",
            "--module",
            "Top",
            "--prefix",
            "Top.",
        ],
        &capsule,
    );
    assert_eq!(browse_out.status.code(), Some(0));
    let browse_stdout = String::from_utf8(browse_out.stdout).expect("utf8");
    assert!(browse_stdout.contains("\"schema\":\"fln.wasm-judge-browse/1\""));
    assert!(browse_stdout.contains("\"accepted\":true"));
    assert!(browse_stdout.contains("\"Top.chain\""));

    // --deps emits fln.wasm-judge-deps/1 with axioms_in_slice and exits 0.
    let deps_out = run_cli(&["--deps", "Top.chain", "--max-nodes", "16"], &capsule);
    assert_eq!(deps_out.status.code(), Some(0));
    let deps_stdout = String::from_utf8(deps_out.stdout).expect("utf8");
    assert!(deps_stdout.contains("\"schema\":\"fln.wasm-judge-deps/1\""));
    assert!(deps_stdout.contains("\"axioms_in_slice\":[\"Base.P\"]"));

    // Tight --max-nodes fails closed with FL-INV-07 exit code 3 (Inconclusive).
    let deps_budget = run_cli(&["--deps", "Top.chain", "--max-nodes", "1"], &capsule);
    assert_eq!(deps_budget.status.code(), Some(3));
    assert!(deps_budget.stdout.is_empty());

    // Forged capsule under --browse exits 1 (Rejected) and marks accepted:false.
    let forged = build_forged_two_module_capsule();
    let forged_browse = run_cli(&["--browse"], &forged);
    assert_eq!(forged_browse.status.code(), Some(1));
    let forged_stdout = String::from_utf8(forged_browse.stdout).expect("utf8");
    assert!(forged_stdout.contains("\"verdict_status\":\"rejected\",\"accepted\":false"));

    // Mutually exclusive / invalid flag combinations exit 2.
    let bad_combo = run_cli(&["--browse", "--deps", "Top.chain"], &[]);
    assert_eq!(bad_combo.status.code(), Some(2));
    let bad_olean = run_cli(&["--olean", "--browse"], &[]);
    assert_eq!(bad_olean.status.code(), Some(2));
    let dup_kind = run_cli(&["--browse", "--kind", "axiom", "--kind", "theorem"], &[]);
    assert_eq!(dup_kind.status.code(), Some(2));

    // --browse --kind axiom returns strictly the axiom declarations.
    let axioms_out = run_cli(&["--browse", "--kind", "axiom"], &capsule);
    assert_eq!(axioms_out.status.code(), Some(0));
    let axioms_stdout = String::from_utf8(axioms_out.stdout).expect("utf8");
    assert!(axioms_stdout.contains("\"total_matching\":1"));
    assert!(axioms_stdout.contains("\"Base.P\""));
}

#[test]
fn inductive_dependency_closure_traces_constructor_field_axioms() {
    use BinderInfo::{Default, Implicit};

    // axiom SecretAxiom : Type
    // inductive Wrapper : Type | mk : SecretAxiom -> Wrapper
    // def usesWrapper : Type := Wrapper
    // Soundness check: `usesWrapper` mentions `Wrapper` (never `Wrapper.mk` or
    // `SecretAxiom` syntactically), yet `dependency_closure("usesWrapper")`
    // MUST reach `Wrapper -> Wrapper.mk -> SecretAxiom` and expose `SecretAxiom`
    // in `axioms_in_slice`.
    let secret = ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name: n("Trust.SecretAxiom"),
            level_params: vec![],
            type_: Expr::sort(Level::one()),
        },
        is_unsafe: false,
    });
    let wrapper_name = n("Trust.Wrapper");
    let mk_name = n("Trust.Wrapper.mk");
    let secret_ty = || Expr::const_(n("Trust.SecretAxiom"), vec![]);
    let wrapper_ty = || Expr::const_(wrapper_name.clone(), vec![]);
    let motive = pi(
        &[("t", Default, wrapper_ty())],
        Expr::sort(Level::param(n("u"))),
    );
    let minor = pi(
        &[("x", Default, secret_ty())],
        Expr::app(b(1), Expr::app(Expr::const_(mk_name.clone(), vec![]), b(0))),
    );
    let constants = vec![
        secret,
        ConstantInfo::Induct(InductiveVal {
            base: ConstantVal {
                name: wrapper_name.clone(),
                level_params: vec![],
                type_: Expr::sort(Level::one()),
            },
            num_params: 0,
            num_indices: 0,
            all: vec![wrapper_name.clone()],
            ctors: vec![mk_name.clone()],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }),
        ConstantInfo::Ctor(ConstructorVal {
            base: ConstantVal {
                name: mk_name.clone(),
                level_params: vec![],
                type_: pi(&[("x", Default, secret_ty())], wrapper_ty()),
            },
            induct: wrapper_name.clone(),
            cidx: 0,
            num_params: 0,
            num_fields: 1,
            is_unsafe: false,
        }),
        ConstantInfo::Rec(RecursorVal {
            base: ConstantVal {
                name: n("Trust.Wrapper.rec"),
                level_params: vec![n("u")],
                type_: pi(
                    &[
                        ("motive", Implicit, motive.clone()),
                        ("mk", Default, minor.clone()),
                        ("t", Default, wrapper_ty()),
                    ],
                    Expr::app(b(2), b(0)),
                ),
            },
            all: vec![wrapper_name.clone()],
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 1,
            rules: vec![RecursorRule {
                ctor: mk_name.clone(),
                nfields: 1,
                rhs: lam(
                    &[
                        ("motive", Default, motive),
                        ("mk", Default, minor),
                        ("x", Default, secret_ty()),
                    ],
                    Expr::app(b(1), b(0)),
                ),
            }],
            k: false,
            is_unsafe: false,
        }),
        ConstantInfo::Defn(DefinitionVal {
            base: ConstantVal {
                name: n("Trust.usesWrapper"),
                level_params: vec![],
                type_: Expr::sort(Level::one()),
            },
            value: wrapper_ty(),
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: vec![n("Trust.usesWrapper")],
        }),
    ];

    let bytes = encode_module(&constants, &[], 2);
    let mod_name = n("Trust");
    let inputs = [OleanModuleInput {
        name: &mod_name,
        artifact: &bytes,
        server_artifact: None,
        private_artifact: None,
    }];
    let limits = CapsuleLimits::new(16 * 1024 * 1024, Budget::for_stack_bytes(2 * 1024 * 1024));
    let capsule = match seal_olean_capsule(&inputs, &KVMap::new(), PINNED_EPOCH, limits)
        .expect("seal trust capsule")
    {
        Outcome::Complete(sealed) => sealed.bytes,
        other => panic!("expected Complete capsule, got {other:?}"),
    };

    let report = inspect_flnpack_capsule(&capsule, VerificationBudget::default());
    assert_eq!(report.verdict, Verdict::Accepted { declarations: 5 });
    let browser = report.browser.expect("browser");
    let slice = browser
        .dependency_closure(&n("Trust.usesWrapper"), 32, 8)
        .expect("closure");
    assert_eq!(slice.axioms_in_slice, vec![n("Trust.SecretAxiom")]);
    assert!(slice.edges.contains(&(wrapper_name, mk_name.clone())));
    assert!(slice.edges.contains(&(mk_name, n("Trust.SecretAxiom"))));
}

#[test]
fn fln_hash_transparency_log_proofs_verify_bit_for_bit_in_wasm_judge() {
    use fln_core::mode::{ContentRoot, Mode};
    use fln_hash::domain::Digest;
    use fln_hash::transparency::{
        TransparencyLogV1, TransparencyStorageLimits, empty_tree_root as hash_empty_root,
        tlog_leaf_hash as hash_leaf, tlog_node_hash as hash_node,
    };
    use fln_wasm::transparency::{
        ConsistencyProof as WasmConsistencyProof, InclusionProof as WasmInclusionProof,
        empty_tree_root as wasm_empty_root, tlog_leaf_hash as wasm_leaf,
        tlog_node_hash as wasm_node, verify_consistency_proof as wasm_verify_consistency,
        verify_inclusion_proof as wasm_verify_inclusion,
    };

    // 1. Exact bit-for-bit primitive domain-hash parity between fln-hash and fln-wasm.
    assert_eq!(hash_empty_root(), wasm_empty_root());
    assert_eq!(hash_leaf(b"parity-entry"), wasm_leaf(b"parity-entry"));
    assert_eq!(
        hash_node(Digest([0x11; 32]), Digest([0x22; 32])),
        wasm_node(Digest([0x11; 32]), Digest([0x22; 32]))
    );

    // 2. Append 11 receipt roots in fln-hash::transparency::TransparencyLogV1,
    //    export inclusion & consistency proofs, and verify every single one
    //    independently via fln-wasm::transparency!
    let mut log =
        TransparencyLogV1::new("fln.cross-crate.tlog", TransparencyStorageLimits::default())
            .expect("create log");
    let mut roots_by_size = vec![log.root_hash()];
    let mut leaf_hashes = Vec::new();
    for i in 0u8..11 {
        let entry = log
            .append(
                Digest([i + 1; 32]),
                PINNED_EPOCH,
                Mode::Sound,
                ContentRoot::new([i + 0x40; 32]),
                &mut || false,
            )
            .into_complete()
            .unwrap()
            .unwrap();
        leaf_hashes.push(entry.leaf_hash());
        roots_by_size.push(log.root_hash());
    }

    // Verify inclusion for EVERY leaf at size 11 inside fln-wasm.
    let root_11 = roots_by_size[11];
    for idx in 0u64..11 {
        let h_proof = log.inclusion_proof(idx, 11).expect("hash inclusion proof");
        let w_proof = WasmInclusionProof {
            leaf_index: h_proof.leaf_index,
            tree_size: h_proof.tree_size,
            audit_path: h_proof.audit_path,
        };
        assert_eq!(
            wasm_verify_inclusion(leaf_hashes[idx as usize], &w_proof, root_11),
            Ok(()),
            "fln-wasm failed to verify fln-hash inclusion proof for leaf {idx}"
        );
    }

    // Verify consistency for EVERY (old, 11) pair inside fln-wasm.
    for old_size in 1u64..=11 {
        let h_cons = log
            .consistency_proof(old_size, 11)
            .expect("hash consistency proof");
        let w_cons = WasmConsistencyProof {
            first_size: h_cons.old_size,
            second_size: h_cons.new_size,
            proof_hashes: h_cons.proof_hashes,
        };
        assert_eq!(
            wasm_verify_consistency(roots_by_size[old_size as usize], root_11, &w_cons),
            Ok(()),
            "fln-wasm failed to verify fln-hash consistency proof ({old_size} -> 11)"
        );
    }
}
