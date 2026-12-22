//! End-to-end qualification suite for the independently consumable offline
//! proof-capsule judge (`fln-wasm::consumer`, `fln-wasm-judge --qualify`,
//! `wasm32-wasip1`, and pinned upstream Lean `v4.36.0` differential).
//!
//! Covers all acceptance criteria of issue #7 (FrankenOS §26.9):
//! 1. Real family of proof capsules verified across native library, native CLI,
//!    offline `wasm32-wasip1` (`node:wasi` + browser worker shim), native
//!    two-seat `fln::capsule::verify_olean_capsule`, and independent upstream
//!    Lean `v4.36.0` checkers (`leanchecker`, `leanexport` + `nanoda_bin`).
//! 2. Mutations of proofs, dependency digests, logical roots, declarations,
//!    universe constraints, and archive/manifest/profile/`.olean`/pin versions
//!    always yield `Reject` or `Unsupported` — never `Accept` from a producer
//!    label.
//! 3. Exhaustion of time, memory, reduction, step, and declaration budgets
//!    yields `Inconclusive`, can never satisfy a gate (FL-INV-07), and requires
//!    zero filesystem, network, or fallback compiler access.
#![forbid(unsafe_code)]

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

use fln::capsule::{
    CapsuleLimits, CapsuleVerification, PINNED_EPOCH, SCHEMA_OLEAN_CAPSULE, seal_olean_capsule,
    verify_olean_capsule,
};
use fln::{
    AxiomVal, BinderInfo, Budget, ConstantInfo, ConstantVal, ConstructorVal, ContentRoot,
    DataValue, DefinitionSafety, DefinitionVal, Expr, InductiveVal, KVMap, Level, Mode, Name,
    OLEAN_ACCEPTED_VERSIONS, OLEAN_PIN_COMMIT, OLEAN_PIN_TAG, OLEAN_REGION_ALIGN,
    OleanModuleImport, OleanModuleInput, OleanModuleWriteInput, OleanWriteBudget, OleanWriteHeader,
    Outcome, QuotKind, QuotVal, RecursorRule, RecursorVal, ReducibilityHints,
    ReproducibilityProfile, TheoremVal, encode_olean_module,
};
use fln_hash::canon::{
    CanonWriter, Canonical, SCHEMA_CARTRIDGE_ARCHIVE, SCHEMA_CARTRIDGE_MANIFEST,
};
use fln_hash::cartridge::{
    CartridgeBuilderV1, CartridgeObjectKindV1, ObjectPortabilityV1, ObjectRequirementV1,
};
use fln_hash::domain::Digest;
use fln_wasm::{
    AxiomPolicy, BudgetKind, CONSUMER_SCOPE_STATEMENT, ConsumerPolicy, DeclarationKind,
    JudgmentStatus, OfflineJudgment, PIN_COMMIT, PIN_TAG, RejectClass,
    SCHEMA_OFFLINE_CAPSULE_JUDGMENT, SUPPORTED_CARTRIDGE_ARCHIVE_VERSION,
    SUPPORTED_CARTRIDGE_MANIFEST_VERSION, SUPPORTED_OLEAN_VERSIONS,
    SUPPORTED_SEMANTIC_PROFILE_VERSION, StatementExpectation, UnsupportedClass,
    judge_flnpack_capsule, judge_flnpack_capsule_with_cancel, judge_olean_parts,
};

static SCRATCH_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn n(name: &str) -> Name {
    Name::from_components(name.split('.'))
}

fn b(index: u32) -> Expr {
    Expr::bvar(index).expect("valid bvar")
}

fn app(function: Expr, arguments: &[Expr]) -> Expr {
    arguments.iter().cloned().fold(function, Expr::app)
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

fn hex_digest(digest: Digest) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for byte in digest.0 {
        out.push(DIGITS[usize::from(byte >> 4)] as char);
        out.push(DIGITS[usize::from(byte & 0x0f)] as char);
    }
    out
}

fn fresh_scratch_dir(label: &str) -> PathBuf {
    let seq = SCRATCH_COUNTER.fetch_add(1, Ordering::Relaxed);
    let base = std::env::var_os("FLN_QUALIFY_SCRATCH")
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    let dir = base.join(format!("fln-qualify-{label}-{}-{seq}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create scratch dir");
    dir
}

// ---------------------------------------------------------------------------
// Real Lean kernel declaration builders & capsule sealers
// ---------------------------------------------------------------------------

fn identity_theorem(name: &str) -> ConstantInfo {
    let type_ = Expr::forall_e(
        n("P"),
        Expr::sort(Level::zero()),
        Expr::forall_e(n("h"), b(0), b(1), BinderInfo::Default),
        BinderInfo::Default,
    );
    let value = Expr::lam(
        n("P"),
        Expr::sort(Level::zero()),
        Expr::lam(n("h"), b(0), b(0), BinderInfo::Default),
        BinderInfo::Default,
    );
    ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: n(name),
            level_params: vec![],
            type_,
        },
        value,
        all: vec![n(name)],
    })
}

fn alternate_identity_theorem(name: &str) -> ConstantInfo {
    let mut info = identity_theorem(name);
    let ConstantInfo::Thm(thm) = &mut info else {
        unreachable!();
    };
    thm.value = Expr::app(
        Expr::lam(
            n("wrapped"),
            thm.base.type_.clone(),
            b(0),
            BinderInfo::Default,
        ),
        thm.value.clone(),
    );
    info
}

fn swapped_statement_theorem(name: &str) -> ConstantInfo {
    // Distinct valid statement: `forall (P Q : Prop), P -> Q -> P`
    let type_ = pi(
        &[
            ("P", BinderInfo::Default, Expr::sort(Level::zero())),
            ("Q", BinderInfo::Default, Expr::sort(Level::zero())),
            ("hp", BinderInfo::Default, b(1)),
            ("hq", BinderInfo::Default, b(1)),
        ],
        b(3),
    );
    let value = lam(
        &[
            ("P", BinderInfo::Default, Expr::sort(Level::zero())),
            ("Q", BinderInfo::Default, Expr::sort(Level::zero())),
            ("hp", BinderInfo::Default, b(1)),
            ("hq", BinderInfo::Default, b(1)),
        ],
        b(1),
    );
    ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: n(name),
            level_params: vec![],
            type_,
        },
        value,
        all: vec![n(name)],
    })
}

fn forged_theorem(name: &str) -> ConstantInfo {
    let mut info = identity_theorem(name);
    let ConstantInfo::Thm(thm) = &mut info else {
        unreachable!();
    };
    // Closed, well-formed proof body applying `Prop` as a function -> direct KernelRejection.
    thm.value = Expr::app(Expr::sort(Level::zero()), Expr::sort(Level::zero()));
    info
}

fn polymorphic_theorem(name: &str, forged: bool) -> ConstantInfo {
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

fn simple_axiom(name: &str, is_unsafe: bool) -> ConstantInfo {
    ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name: n(name),
            level_params: vec![],
            type_: Expr::sort(Level::zero()),
        },
        is_unsafe,
    })
}

fn theorem_using_axioms(name: &str, axioms: &[&str]) -> ConstantInfo {
    // Theorem type: `forall (P : Prop), P -> P`
    // Body references each named `Prop`-typed axiom inside a dead lambda redex
    // so the theorem is well-typed and depends transitively on every listed axiom.
    let prop = Expr::sort(Level::zero());
    let type_ = pi(
        &[
            ("P", BinderInfo::Default, prop.clone()),
            ("h", BinderInfo::Default, b(0)),
        ],
        b(1),
    );
    let mut body = lam(
        &[
            ("P", BinderInfo::Default, prop.clone()),
            ("h", BinderInfo::Default, b(0)),
        ],
        b(0),
    );
    for ax in axioms {
        let ignore = lam(&[("_ax", BinderInfo::Default, prop.clone())], body);
        body = Expr::app(ignore, Expr::const_(n(ax), vec![]));
    }
    ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: n(name),
            level_params: vec![],
            type_,
        },
        value: body,
        all: vec![n(name)],
    })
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

fn partial_or_unsafe_def(name: &str, safety: DefinitionSafety) -> ConstantInfo {
    ConstantInfo::Defn(DefinitionVal {
        base: ConstantVal {
            name: n(name),
            level_params: vec![],
            type_: Expr::const_(n("Base.P"), vec![]),
        },
        value: Expr::const_(n(name), vec![]),
        hints: ReducibilityHints::Regular(1),
        safety,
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

fn equality_and_quotient() -> Vec<ConstantInfo> {
    use BinderInfo::{Default, Implicit};
    let u = Level::param(n("u"));
    let u1 = Level::param(n("u_1"));
    let v = Level::param(n("v"));
    let prop = || Expr::sort(Level::zero());
    let eq = |alpha: Expr, left: Expr, right: Expr| {
        app(
            Expr::const_(n("Eq"), vec![u1.clone()]),
            &[alpha, left, right],
        )
    };
    let motive = pi(
        &[("b", Default, b(1)), ("t", Default, eq(b(2), b(1), b(0)))],
        Expr::sort(u.clone()),
    );
    let refl =
        |alpha: Expr, a: Expr| app(Expr::const_(n("Eq.refl"), vec![u1.clone()]), &[alpha, a]);
    let minor = app(b(0), &[b(1), refl(b(2), b(1))]);
    let mut rows = vec![
        ConstantInfo::Induct(InductiveVal {
            base: ConstantVal {
                name: n("Eq"),
                level_params: vec![n("u_1")],
                type_: pi(
                    &[
                        ("α", Implicit, Expr::sort(u1.clone())),
                        ("a", Default, b(0)),
                        ("b", Default, b(1)),
                    ],
                    prop(),
                ),
            },
            num_params: 2,
            num_indices: 1,
            all: vec![n("Eq")],
            ctors: vec![n("Eq.refl")],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }),
        ConstantInfo::Ctor(ConstructorVal {
            base: ConstantVal {
                name: n("Eq.refl"),
                level_params: vec![n("u_1")],
                type_: pi(
                    &[
                        ("α", Implicit, Expr::sort(u1.clone())),
                        ("a", Default, b(0)),
                    ],
                    eq(b(1), b(0), b(0)),
                ),
            },
            induct: n("Eq"),
            cidx: 0,
            num_params: 2,
            num_fields: 0,
            is_unsafe: false,
        }),
        ConstantInfo::Rec(RecursorVal {
            base: ConstantVal {
                name: n("Eq.rec"),
                level_params: vec![n("u"), n("u_1")],
                type_: pi(
                    &[
                        ("α", Implicit, Expr::sort(u1.clone())),
                        ("a", Implicit, b(0)),
                        ("motive", Implicit, motive.clone()),
                        ("refl", Default, minor.clone()),
                        ("b", Implicit, b(3)),
                        ("t", Default, eq(b(4), b(3), b(0))),
                    ],
                    app(b(3), &[b(1), b(0)]),
                ),
            },
            all: vec![n("Eq")],
            num_params: 2,
            num_indices: 1,
            num_motives: 1,
            num_minors: 1,
            rules: vec![RecursorRule {
                ctor: n("Eq.refl"),
                nfields: 0,
                rhs: lam(
                    &[
                        ("α", Implicit, Expr::sort(u1)),
                        ("a", Default, b(0)),
                        ("motive", Default, motive),
                        ("refl", Default, minor),
                    ],
                    b(0),
                ),
            }],
            k: true,
            is_unsafe: false,
        }),
    ];

    let relation = || pi(&[("a", Default, b(0)), ("b", Default, b(1))], prop());
    let quot =
        |alpha: Expr, rel: Expr| app(Expr::const_(n("Quot"), vec![u.clone()]), &[alpha, rel]);
    let respects = pi(
        &[
            ("a", Default, b(3)),
            ("b", Default, b(4)),
            ("h", Default, app(b(4), &[b(1), b(0)])),
        ],
        app(
            Expr::const_(n("Eq"), vec![v.clone()]),
            &[b(4), Expr::app(b(3), b(2)), Expr::app(b(3), b(1))],
        ),
    );
    let induction_minor = pi(
        &[("a", Default, b(2))],
        Expr::app(
            b(1),
            app(
                Expr::const_(n("Quot.mk"), vec![u.clone()]),
                &[b(3), b(2), b(0)],
            ),
        ),
    );
    for (name, levels, kind, type_) in [
        (
            "Quot",
            vec![n("u")],
            QuotKind::Type,
            pi(
                &[
                    ("α", Implicit, Expr::sort(u.clone())),
                    ("r", Default, relation()),
                ],
                Expr::sort(u.clone()),
            ),
        ),
        (
            "Quot.mk",
            vec![n("u")],
            QuotKind::Ctor,
            pi(
                &[
                    ("α", Implicit, Expr::sort(u.clone())),
                    ("r", Default, relation()),
                    ("a", Default, b(1)),
                ],
                quot(b(2), b(1)),
            ),
        ),
        (
            "Quot.lift",
            vec![n("u"), n("v")],
            QuotKind::Lift,
            pi(
                &[
                    ("α", Implicit, Expr::sort(u.clone())),
                    ("r", Implicit, relation()),
                    ("β", Implicit, Expr::sort(v)),
                    ("f", Default, pi(&[("a", Default, b(2))], b(1))),
                    ("respects", Default, respects),
                    ("q", Default, quot(b(4), b(3))),
                ],
                b(3),
            ),
        ),
        (
            "Quot.ind",
            vec![n("u")],
            QuotKind::Ind,
            pi(
                &[
                    ("α", Implicit, Expr::sort(u.clone())),
                    ("r", Implicit, relation()),
                    (
                        "β",
                        Implicit,
                        pi(&[("q", Default, quot(b(1), b(0)))], prop()),
                    ),
                    ("mk", Default, induction_minor),
                    ("q", Default, quot(b(3), b(2))),
                ],
                Expr::app(b(2), b(0)),
            ),
        ),
    ] {
        rows.push(ConstantInfo::Quot(QuotVal {
            base: ConstantVal {
                name: n(name),
                level_params: levels,
                type_,
            },
            kind,
        }));
    }
    rows
}

/// Pure, axiom-free reduction chain of `depth` transparent wrapper definitions
/// plus a theorem whose conversion forces `>= 2 * depth` WHNF reductions.
fn reduction_chain_constants(depth: usize) -> Vec<ConstantInfo> {
    let prop = Expr::sort(Level::zero());
    let fn_ty = pi(&[("P", BinderInfo::Default, prop.clone())], prop.clone());
    let mut rows = Vec::with_capacity(depth + 2);
    rows.push(ConstantInfo::Defn(DefinitionVal {
        base: ConstantVal {
            name: n("Red.step0"),
            level_params: vec![],
            type_: fn_ty.clone(),
        },
        value: lam(&[("P", BinderInfo::Default, prop.clone())], b(0)),
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Safe,
        all: vec![n("Red.step0")],
    }));
    for k in 1..=depth {
        let name = n(&format!("Red.step{k}"));
        let prev = n(&format!("Red.step{}", k - 1));
        rows.push(ConstantInfo::Defn(DefinitionVal {
            base: ConstantVal {
                name: name.clone(),
                level_params: vec![],
                type_: fn_ty.clone(),
            },
            value: lam(
                &[("P", BinderInfo::Default, prop.clone())],
                Expr::app(Expr::const_(prev, vec![]), b(0)),
            ),
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: vec![name],
        }));
    }
    let top_name = n(&format!("Red.step{depth}"));
    let thm_ty = pi(
        &[
            ("P", BinderInfo::Default, prop.clone()),
            (
                "h",
                BinderInfo::Default,
                Expr::app(Expr::const_(top_name, vec![]), b(0)),
            ),
        ],
        b(1),
    );
    let thm_val = lam(
        &[
            ("P", BinderInfo::Default, prop),
            ("h", BinderInfo::Default, b(0)),
        ],
        b(0),
    );
    rows.push(ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: n("Red.chain_ok"),
            level_params: vec![],
            type_: thm_ty,
        },
        value: thm_val,
        all: vec![n("Red.chain_ok")],
    }));
    rows
}

fn encode_module(constants: &[ConstantInfo], imports: &[&str], region: u64) -> Vec<u8> {
    encode_module_custom(
        constants,
        imports,
        region,
        false,
        OLEAN_ACCEPTED_VERSIONS[0],
        1,
        OLEAN_PIN_TAG.trim_start_matches('v'),
        OLEAN_PIN_COMMIT,
    )
}

#[allow(clippy::too_many_arguments)]
fn encode_module_custom(
    constants: &[ConstantInfo],
    imports: &[&str],
    region: u64,
    is_module: bool,
    version: u8,
    flags: u8,
    lean_version: &str,
    githash: &str,
) -> Vec<u8> {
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
            is_module,
            imports: &imports,
            constants,
            extra_const_names: &[],
        },
        OleanWriteHeader {
            version,
            flags,
            lean_version,
            githash,
            base_addr: region * OLEAN_REGION_ALIGN as u64,
        },
        OleanWriteBudget::default(),
    )
    .expect("encode olean")
    .bytes
}

fn default_capsule_limits() -> CapsuleLimits {
    CapsuleLimits::new(32 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024))
}

fn seal_modules_with_options(
    modules: &[(&str, &[u8])],
    options: &KVMap,
) -> fln::capsule::SealedOleanCapsule {
    let names: Vec<_> = modules.iter().map(|(name, _)| n(name)).collect();
    let inputs: Vec<_> = modules
        .iter()
        .zip(&names)
        .map(|((_, bytes), name)| OleanModuleInput {
            name,
            artifact: bytes,
            server_artifact: None,
            private_artifact: None,
        })
        .collect();
    match seal_olean_capsule(&inputs, options, PINNED_EPOCH, default_capsule_limits())
        .expect("seal capsule")
    {
        Outcome::Complete(sealed) => sealed,
        other => panic!("expected Complete sealed capsule, got {other:?}"),
    }
}

fn seal_modules(modules: &[(&str, &[u8])]) -> fln::capsule::SealedOleanCapsule {
    seal_modules_with_options(modules, &KVMap::new())
}

#[derive(Clone)]
struct UntrustedRow<'a> {
    name: &'a str,
    public: &'a [u8],
    companions: Option<(&'a [u8], &'a [u8])>,
    base_root: Digest,
    result_root: Digest,
    declarations: u64,
    override_public_id: Option<Digest>,
}

struct UntrustedProfileSpec<'a> {
    schema_version: u16,
    epoch: u128,
    mode_tag: u8,
    repro_tag: u8,
    pin_tag: &'a str,
    pin_commit: &'a str,
    base_root: Digest,
    result_root: Digest,
    manifest_env_root: ContentRoot,
    rows: Vec<UntrustedRow<'a>>,
}

/// Build a structurally valid `CartridgeArchiveV1` with caller-controlled
/// semantic profile fields and `.olean` payloads (for negative/mutation tests).
fn build_untrusted_capsule(spec: UntrustedProfileSpec<'_>) -> Vec<u8> {
    let mut builder = CartridgeBuilderV1::new(
        fln_core::mode::EpochId::new(spec.epoch),
        spec.manifest_env_root,
    );
    let mut row_entries = Vec::new();
    for row in &spec.rows {
        let public_id = builder.add_object(
            CartridgeObjectKindV1::Declaration,
            ObjectRequirementV1::Required,
            ObjectPortabilityV1::EpochBound,
            row.public.to_vec(),
        );
        let companions = row.companions.map(|(s, p)| {
            let sid = builder.add_object(
                CartridgeObjectKindV1::Declaration,
                ObjectRequirementV1::Required,
                ObjectPortabilityV1::EpochBound,
                s.to_vec(),
            );
            let pid = builder.add_object(
                CartridgeObjectKindV1::Declaration,
                ObjectRequirementV1::Required,
                ObjectPortabilityV1::EpochBound,
                p.to_vec(),
            );
            (sid.digest(), pid.digest())
        });
        row_entries.push((
            n(row.name),
            row.override_public_id.unwrap_or_else(|| public_id.digest()),
            companions,
            row.base_root,
            row.result_root,
            row.declarations,
        ));
    }
    row_entries.sort_by(|a, b| a.0.cmp(&b.0));

    let mut w = CanonWriter::new();
    w.str(SCHEMA_OLEAN_CAPSULE.name);
    w.u16(spec.schema_version);
    w.u64(spec.epoch as u64);
    w.u64((spec.epoch >> 64) as u64);
    w.u8(spec.mode_tag);
    w.u8(spec.repro_tag);
    w.str(spec.pin_tag);
    w.str(spec.pin_commit);
    KVMap::new().write_body(&mut w);
    w.digest(&spec.base_root);
    w.digest(&spec.result_root);
    w.u64(row_entries.len() as u64);
    for (name, pub_id, companions, mod_base, mod_result, decls) in row_entries {
        name.write_body(&mut w);
        w.digest(&pub_id);
        match companions {
            Some((s, p)) => {
                w.bool(true);
                w.digest(&s);
                w.digest(&p);
            }
            None => w.bool(false),
        }
        w.digest(&mod_base);
        w.digest(&mod_result);
        w.u64(decls);
    }

    let receipt = builder.add_object(
        CartridgeObjectKindV1::Receipt,
        ObjectRequirementV1::Required,
        ObjectPortabilityV1::EpochBound,
        w.into_bytes(),
    );
    builder.add_root_receipt(receipt);
    builder
        .build()
        .expect("build archive")
        .to_canonical_bytes()
        .expect("encode archive")
}

fn single_untrusted_capsule(
    module: &str,
    olean: &[u8],
    declarations: u64,
    base_root: Digest,
    result_root: Digest,
) -> Vec<u8> {
    build_untrusted_capsule(UntrustedProfileSpec {
        schema_version: SCHEMA_OLEAN_CAPSULE.version,
        epoch: PINNED_EPOCH.get(),
        mode_tag: Mode::Sound.tag(),
        repro_tag: ReproducibilityProfile::Standard.tag(),
        pin_tag: PIN_TAG,
        pin_commit: PIN_COMMIT,
        base_root,
        result_root,
        manifest_env_root: ContentRoot::new(result_root.0),
        rows: vec![UntrustedRow {
            name: module,
            public: olean,
            companions: None,
            base_root,
            result_root,
            declarations,
            override_public_id: None,
        }],
    })
}

// ---------------------------------------------------------------------------
// Subprocess runners (native CLI, node:wasi, browser worker-parity.cjs)
// ---------------------------------------------------------------------------

fn run_cmd_stdin(
    program: &Path,
    args: &[&str],
    input: &[u8],
    cwd: Option<&Path>,
    clean_env: bool,
) -> Output {
    let mut cmd = Command::new(program);
    cmd.args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    if clean_env {
        cmd.env_clear()
            .env("PATH", "")
            .env("LEAN_PATH", "")
            .env("LEAN_SYSROOT", "")
            .env("HOME", "/nonexistent-fln-offline-consumer");
    }
    let mut child = cmd
        .spawn()
        .unwrap_or_else(|e| panic!("failed to spawn {}: {e}", program.display()));
    {
        let mut stdin = child.stdin.take().expect("piped stdin");
        let _ = stdin.write_all(input);
    }
    child.wait_with_output().expect("wait for child")
}

fn native_judge_path() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_fln-wasm-judge"))
}

fn locate_wasm32_judge() -> PathBuf {
    if let Ok(explicit) = std::env::var("FLN_WASM_JUDGE_WASM") {
        let p = PathBuf::from(explicit);
        assert!(
            p.is_file(),
            "FLN_WASM_JUDGE_WASM does not exist: {}",
            p.display()
        );
        return p;
    }
    let native = native_judge_path();
    let mut candidates = Vec::new();
    if let Some(target_dir) = native.parent().and_then(|p| p.parent()) {
        candidates.push(target_dir.join("wasm32-wasip1/release/fln-wasm-judge.wasm"));
        candidates.push(target_dir.join("wasm32-wasip1/debug/fln-wasm-judge.wasm"));
        if let Some(outer) = target_dir.parent() {
            candidates.push(outer.join("wasm32-wasip1/release/fln-wasm-judge.wasm"));
            candidates.push(outer.join("wasm32-wasip1/debug/fln-wasm-judge.wasm"));
        }
    }
    for c in &candidates {
        if c.is_file() {
            return c.clone();
        }
    }
    panic!(
        "wasm32-wasip1 fln-wasm-judge.wasm not found (checked {candidates:?}); \
         set FLN_WASM_JUDGE_WASM or build with \
         `cargo build --release --locked --target wasm32-wasip1 -p fln-wasm --bin fln-wasm-judge`"
    );
}

fn node_bin() -> PathBuf {
    std::env::var_os("FLN_NODE_BIN")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("node"))
}

fn run_wasm_node_wasi(wasm: &Path, args: &[&str], input: &[u8]) -> Output {
    let js_runner = r#"
const fs = require('node:fs');
const { WASI } = require('node:wasi');
const [wasmPath, ...wasmArgs] = process.argv.slice(1);
const wasi = new WASI({
  version: 'preview1',
  args: ['fln-wasm-judge', ...wasmArgs],
  env: {},
  preopens: {},
  returnOnExit: true,
});
const mod = new WebAssembly.Module(fs.readFileSync(wasmPath));
const inst = new WebAssembly.Instance(mod, wasi.getImportObject());
process.exitCode = wasi.start(inst);
"#;
    let wasm_str = wasm.to_str().expect("utf8 wasm path");
    let mut node_args = vec!["--no-warnings", "-e", js_runner, wasm_str];
    node_args.extend_from_slice(args);
    run_cmd_stdin(&node_bin(), &node_args, input, None, false)
}

fn run_wasm_browser_worker(wasm: &Path, args: &[&str], input: &[u8]) -> Output {
    let host = fln_core::checked_manifest_dir!().join("browser/worker-parity.cjs");
    let host = host.to_str().expect("utf8 worker path");
    let wasm_str = wasm.to_str().expect("utf8 wasm path");
    let mut node_args = vec![host, wasm_str];
    node_args.extend_from_slice(args);
    run_cmd_stdin(&node_bin(), &node_args, input, None, false)
}

fn assert_never_accepts(judgment: &OfflineJudgment, label: &str) {
    assert_ne!(
        judgment.status,
        JudgmentStatus::Accept,
        "{label}: unexpectedly accepted: {judgment}"
    );
    assert!(
        !judgment.satisfies_gate(),
        "{label}: satisfies_gate() must be false"
    );
    let gate = judgment.evaluate_gate();
    assert!(
        !gate.passed,
        "{label}: evaluate_gate().passed must be false"
    );
    assert_eq!(gate.status, judgment.status);
    assert_eq!(gate.verdict_binding_digest, judgment.verdict_binding_digest);
    assert_ne!(
        judgment.exit_code(),
        0,
        "{label}: exit_code must be non-zero"
    );
    let json = judgment.to_json();
    assert!(
        json.contains("\"gate_satisfied\":false"),
        "{label}: JSON missing gate_satisfied:false: {json}"
    );
    assert!(
        json.contains(SCHEMA_OFFLINE_CAPSULE_JUDGMENT),
        "{label}: JSON missing schema"
    );
}

// ---------------------------------------------------------------------------
// Test 1: Native capsule family, roots, statements, axioms, safety, CLI parity
// ---------------------------------------------------------------------------

#[test]
fn native_capsule_family_qualifies_roots_statements_axioms_safety_and_cli_parity() {
    // 1. Pure multi-module inductive + recursor + polymorphic theorem capsule.
    let mut base_consts = unit_inductive("MyUnit");
    base_consts.push(identity_theorem("CoreBase.id_thm"));
    let base_olean = encode_module(&base_consts, &[], 2);
    let top_olean = encode_module(
        &[polymorphic_theorem("CoreTop.poly_ok", false)],
        &["CoreBase"],
        2,
    );
    let pure_sealed = seal_modules(&[("CoreBase", &base_olean), ("CoreTop", &top_olean)]);

    let pure_policy = ConsumerPolicy::strict_pure();
    let pure_j = judge_flnpack_capsule(&pure_sealed.bytes, &pure_policy);
    assert_eq!(pure_j.status, JudgmentStatus::Accept, "pure: {pure_j}");
    assert!(pure_j.satisfies_gate());
    assert!(pure_j.evaluate_gate().passed);
    assert!(pure_j.is_authoritative());
    assert_eq!(pure_j.exit_code(), 0);
    assert_eq!(pure_j.schema, SCHEMA_OFFLINE_CAPSULE_JUDGMENT);
    assert_eq!(pure_j.scope, CONSUMER_SCOPE_STATEMENT);
    assert_eq!(
        pure_j.supported_versions.cartridge_archive_version,
        SUPPORTED_CARTRIDGE_ARCHIVE_VERSION
    );
    assert_eq!(
        pure_j.supported_versions.cartridge_manifest_version,
        SUPPORTED_CARTRIDGE_MANIFEST_VERSION
    );
    assert_eq!(
        pure_j.supported_versions.semantic_profile_version,
        SUPPORTED_SEMANTIC_PROFILE_VERSION
    );
    assert_eq!(
        pure_j.supported_versions.olean_versions,
        SUPPORTED_OLEAN_VERSIONS
    );
    assert!(pure_j.effective_axioms.is_empty());
    assert_eq!(pure_j.declarations_verified, 5);
    assert_eq!(pure_j.modules.len(), 2);

    // Cross-check bit-for-bit against native two-seat `fln::capsule::verify_olean_capsule`.
    let native_verified = match verify_olean_capsule(&pure_sealed.bytes, default_capsule_limits())
        .expect("verify_olean_capsule")
    {
        Outcome::Complete(CapsuleVerification::Semantic(rep)) => rep,
        other => panic!("expected Semantic report, got {other:?}"),
    };
    assert_eq!(
        pure_j.artifact.archive_digest,
        Some(native_verified.archive_digest)
    );
    assert_eq!(
        pure_j.artifact.manifest_root,
        Some(native_verified.manifest_root)
    );
    assert_eq!(
        pure_j.artifact.recomputed_base_root,
        Some(native_verified.base_logical_root.0)
    );
    assert_eq!(
        pure_j.artifact.recomputed_result_root,
        Some(native_verified.result_logical_root.0)
    );
    assert_eq!(
        pure_j.artifact.declared_base_root,
        pure_j.artifact.recomputed_base_root
    );
    assert_eq!(
        pure_j.artifact.declared_result_root,
        pure_j.artifact.recomputed_result_root
    );

    // Verify statement-identity binding and proof-body independence vs verdict sensitivity.
    let id_stmt = pure_j
        .statement(&n("CoreBase.id_thm"))
        .expect("CoreBase.id_thm binding");
    assert_eq!(id_stmt.kind, DeclarationKind::Theorem);
    assert!(id_stmt.effective_axioms.is_empty());
    assert_eq!(id_stmt.module, Some(n("CoreBase")));

    let mut alt_base = unit_inductive("MyUnit");
    alt_base.push(alternate_identity_theorem("CoreBase.id_thm"));
    let alt_base_olean = encode_module(&alt_base, &[], 2);
    let alt_sealed = seal_modules(&[("CoreBase", &alt_base_olean), ("CoreTop", &top_olean)]);
    let alt_j = judge_flnpack_capsule(&alt_sealed.bytes, &pure_policy);
    assert_eq!(alt_j.status, JudgmentStatus::Accept);
    let alt_stmt = alt_j
        .statement(&n("CoreBase.id_thm"))
        .expect("alt CoreBase.id_thm");
    assert_eq!(
        alt_stmt.statement_digest, id_stmt.statement_digest,
        "different valid proof for same statement keeps identical statement_digest"
    );
    assert_ne!(
        alt_stmt.decl_content_digest, id_stmt.decl_content_digest,
        "different proof body changes decl_content_digest"
    );
    assert_ne!(
        alt_j.artifact.artifact_digest, pure_j.artifact.artifact_digest,
        "different capsule changes artifact_digest"
    );
    assert_ne!(
        alt_j.verdict_binding_digest, pure_j.verdict_binding_digest,
        "verdict_binding_digest binds artifact + declarations"
    );

    // StatementExpectation exact match vs mismatch.
    let mut expect_ok = pure_policy.clone();
    expect_ok.required_statements.push(
        StatementExpectation::named(n("CoreBase.id_thm"))
            .with_kind(DeclarationKind::Theorem)
            .with_statement_digest(id_stmt.statement_digest),
    );
    let ok_j = judge_flnpack_capsule(&pure_sealed.bytes, &expect_ok);
    assert_eq!(ok_j.status, JudgmentStatus::Accept);

    let mut expect_wrong_kind = pure_policy.clone();
    expect_wrong_kind.required_statements.push(
        StatementExpectation::named(n("CoreBase.id_thm")).with_kind(DeclarationKind::Definition),
    );
    let bad_kind_j = judge_flnpack_capsule(&pure_sealed.bytes, &expect_wrong_kind);
    assert_never_accepts(&bad_kind_j, "wrong statement kind");
    assert_eq!(bad_kind_j.status, JudgmentStatus::Reject);
    assert_eq!(
        bad_kind_j.rejection,
        Some(RejectClass::StatementMismatch {
            declaration: n("CoreBase.id_thm")
        })
    );
    assert!(
        !bad_kind_j.statements.is_empty(),
        "policy rejection retains bound statements"
    );

    let mut expect_wrong_digest = pure_policy.clone();
    expect_wrong_digest.required_statements.push(
        StatementExpectation::named(n("CoreBase.id_thm")).with_statement_digest(Digest([0xAA; 32])),
    );
    let bad_digest_j = judge_flnpack_capsule(&pure_sealed.bytes, &expect_wrong_digest);
    assert_never_accepts(&bad_digest_j, "wrong statement digest");
    assert_eq!(
        bad_digest_j.rejection,
        Some(RejectClass::StatementMismatch {
            declaration: n("CoreBase.id_thm")
        })
    );

    // 2. Diamond import graph with Eq + primitive Quot + ordered KVMap options.
    let root_olean = encode_module(&equality_and_quotient(), &[], 2);
    let left_olean = encode_module(&[identity_theorem("Left.ok")], &["Root"], 2);
    let right_olean = encode_module(&[polymorphic_theorem("Right.ok", false)], &["Root"], 2);
    let join_olean = encode_module(
        &[swapped_statement_theorem("Join.ok")],
        &["Left", "Right"],
        2,
    );
    let mut opts = KVMap::new();
    opts.insert(n("pp.raw"), DataValue::OfBool(true));
    opts.insert(n("maxHeartbeats"), DataValue::OfNat(200_000));
    let diamond_sealed = seal_modules_with_options(
        &[
            ("Root", &root_olean),
            ("Left", &left_olean),
            ("Right", &right_olean),
            ("Join", &join_olean),
        ],
        &opts,
    );
    let diamond_j = judge_flnpack_capsule(&diamond_sealed.bytes, &pure_policy);
    assert_eq!(
        diamond_j.status,
        JudgmentStatus::Accept,
        "diamond: {diamond_j}"
    );
    assert_eq!(
        diamond_j.artifact.recomputed_result_root,
        Some(diamond_sealed.report.result_logical_root.0),
        "recomputed LogicalRoot with KVMap options must match seal_olean_capsule bit-for-bit"
    );
    assert_eq!(
        diamond_j.artifact.recomputed_base_root,
        Some(diamond_sealed.report.base_logical_root.0)
    );
    assert_eq!(diamond_j.modules.len(), 4);

    // 3. Standard Lean axioms vs disallowed axioms (`sorryAx`, `Lean.ofReduceBool`, custom).
    let std_ax_olean = encode_module(
        &[
            simple_axiom("propext", false),
            simple_axiom("Quot.sound", false),
            simple_axiom("Classical.choice", false),
            theorem_using_axioms(
                "Std.uses_all",
                &["propext", "Quot.sound", "Classical.choice"],
            ),
        ],
        &[],
        2,
    );
    let std_ax_sealed = seal_modules(&[("StdAx", &std_ax_olean)]);

    let std_under_pure =
        judge_flnpack_capsule(&std_ax_sealed.bytes, &ConsumerPolicy::strict_pure());
    assert_never_accepts(&std_under_pure, "standard axioms under pure policy");
    assert_eq!(std_under_pure.status, JudgmentStatus::Reject);
    let expected_std_axioms = vec![n("propext"), n("Classical.choice"), n("Quot.sound")];
    assert_eq!(
        std_under_pure.rejection,
        Some(RejectClass::DisallowedAxiom {
            axioms: expected_std_axioms.clone(),
        })
    );
    assert_eq!(std_under_pure.effective_axioms, expected_std_axioms);

    let std_under_std =
        judge_flnpack_capsule(&std_ax_sealed.bytes, &ConsumerPolicy::standard_lean());
    assert_eq!(
        std_under_std.status,
        JudgmentStatus::Accept,
        "std: {std_under_std}"
    );
    let uses_all = std_under_std
        .statement(&n("Std.uses_all"))
        .expect("Std.uses_all");
    assert_eq!(uses_all.effective_axioms, expected_std_axioms);

    for forbidden in [
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "User.TrustMe",
    ] {
        let forb_olean = encode_module(
            &[
                simple_axiom(forbidden, false),
                theorem_using_axioms("Forb.thm", &[forbidden]),
            ],
            &[],
            2,
        );
        let forb_sealed = seal_modules(&[("Forb", &forb_olean)]);
        for (pname, pol) in [
            ("pure", ConsumerPolicy::strict_pure()),
            ("standard_lean", ConsumerPolicy::standard_lean()),
        ] {
            let j = judge_flnpack_capsule(&forb_sealed.bytes, &pol);
            assert_never_accepts(&j, &format!("{forbidden} under {pname}"));
            assert_eq!(
                j.rejection,
                Some(RejectClass::DisallowedAxiom {
                    axioms: vec![n(forbidden)]
                })
            );
        }
    }

    // 4. `unsafe` and `partial` safety gates.
    let base_p_olean = encode_module(&[simple_axiom("Base.P", false)], &[], 2);
    let partial_olean = encode_module(
        &[partial_or_unsafe_def(
            "Part.loop",
            DefinitionSafety::Partial,
        )],
        &["Base"],
        2,
    );
    let partial_sealed = seal_modules(&[("Base", &base_p_olean), ("Part", &partial_olean)]);
    let mut allow_base_p = ConsumerPolicy::strict_pure();
    allow_base_p.axioms = AxiomPolicy::with_permitted([n("Base.P")]);
    let part_rej = judge_flnpack_capsule(&partial_sealed.bytes, &allow_base_p);
    assert_never_accepts(&part_rej, "partial forbidden by default");
    assert_eq!(
        part_rej.rejection,
        Some(RejectClass::DisallowedSafety {
            declaration: n("Part.loop")
        })
    );
    let mut allow_partial = allow_base_p.clone();
    allow_partial.axioms = allow_partial.axioms.with_allow_partial(true);
    let part_ok = judge_flnpack_capsule(&partial_sealed.bytes, &allow_partial);
    assert_eq!(
        part_ok.status,
        JudgmentStatus::Accept,
        "partial allowed: {part_ok}"
    );

    let unsafe_olean = encode_module(
        &[partial_or_unsafe_def(
            "Unsafe.loop",
            DefinitionSafety::Unsafe,
        )],
        &["Base"],
        2,
    );
    let unsafe_sealed = seal_modules(&[("Base", &base_p_olean), ("UnsafeMod", &unsafe_olean)]);
    let uns_rej = judge_flnpack_capsule(&unsafe_sealed.bytes, &allow_base_p);
    assert_never_accepts(&uns_rej, "unsafe forbidden by default");
    assert_eq!(
        uns_rej.rejection,
        Some(RejectClass::DisallowedSafety {
            declaration: n("Unsafe.loop")
        })
    );
    let mut allow_unsafe = allow_base_p.clone();
    allow_unsafe.axioms = allow_unsafe.axioms.with_allow_unsafe(true);
    let uns_ok = judge_flnpack_capsule(&unsafe_sealed.bytes, &allow_unsafe);
    assert_eq!(
        uns_ok.status,
        JudgmentStatus::Accept,
        "unsafe allowed: {uns_ok}"
    );

    // 5. 3-part module-system capsule (`public`, `server`, `private`) via both `.flnpack` and `--olean-parts`.
    let mod_pub = encode_module_custom(
        &[ConstantInfo::Axiom(AxiomVal {
            base: match identity_theorem("Split.ok") {
                ConstantInfo::Thm(t) => t.base,
                _ => unreachable!(),
            },
            is_unsafe: false,
        })],
        &[],
        2,
        true,
        OLEAN_ACCEPTED_VERSIONS[0],
        1,
        OLEAN_PIN_TAG.trim_start_matches('v'),
        OLEAN_PIN_COMMIT,
    );
    let mod_srv = encode_module_custom(
        &[],
        &[],
        3,
        true,
        OLEAN_ACCEPTED_VERSIONS[0],
        1,
        OLEAN_PIN_TAG.trim_start_matches('v'),
        OLEAN_PIN_COMMIT,
    );
    let mod_prv = encode_module_custom(
        &[identity_theorem("Split.ok")],
        &[],
        4,
        true,
        OLEAN_ACCEPTED_VERSIONS[0],
        1,
        OLEAN_PIN_TAG.trim_start_matches('v'),
        OLEAN_PIN_COMMIT,
    );
    let split_name = n("Split");
    let split_inputs = [OleanModuleInput {
        name: &split_name,
        artifact: &mod_pub,
        server_artifact: Some(&mod_srv),
        private_artifact: Some(&mod_prv),
    }];
    let split_sealed = match seal_olean_capsule(
        &split_inputs,
        &KVMap::new(),
        PINNED_EPOCH,
        default_capsule_limits(),
    )
    .expect("seal 3-part")
    {
        Outcome::Complete(s) => s,
        other => panic!("expected Complete 3-part capsule, got {other:?}"),
    };
    let split_pack_j = judge_flnpack_capsule(&split_sealed.bytes, &pure_policy);
    assert_eq!(
        split_pack_j.status,
        JudgmentStatus::Accept,
        "3-part flnpack: {split_pack_j}"
    );
    assert!(split_pack_j.effective_axioms.is_empty());
    let split_parts_j = judge_olean_parts(&[&mod_pub, &mod_srv, &mod_prv], &pure_policy);
    assert_eq!(
        split_parts_j.status,
        JudgmentStatus::Accept,
        "3-part standalone: {split_parts_j}"
    );

    // 6. Native CLI (`fln-wasm-judge --qualify`) bit-for-bit parity with native library.
    let req_arg = format!("CoreBase.id_thm={}", hex_digest(id_stmt.statement_digest));
    let cli_ok = run_cmd_stdin(
        &native_judge_path(),
        &["--flnpack", "--qualify", "--require-statement", &req_arg],
        &pure_sealed.bytes,
        None,
        false,
    );
    assert_eq!(cli_ok.status.code(), Some(0));
    assert!(cli_ok.stderr.is_empty());
    let mut expect_name_digest = ConsumerPolicy::strict_pure();
    expect_name_digest.required_statements.push(
        StatementExpectation::named(n("CoreBase.id_thm"))
            .with_statement_digest(id_stmt.statement_digest),
    );
    let lib_ok = judge_flnpack_capsule(&pure_sealed.bytes, &expect_name_digest);
    assert_eq!(
        String::from_utf8(cli_ok.stdout).expect("utf8"),
        format!("{}\n", lib_ok.to_json())
    );

    let cli_std = run_cmd_stdin(
        &native_judge_path(),
        &["--flnpack", "--qualify", "--standard-axioms"],
        &std_ax_sealed.bytes,
        None,
        false,
    );
    assert_eq!(cli_std.status.code(), Some(0));
    assert_eq!(
        String::from_utf8(cli_std.stdout).expect("utf8"),
        format!("{}\n", std_under_std.to_json())
    );

    let mut concat_parts = Vec::new();
    concat_parts.extend_from_slice(&mod_pub);
    concat_parts.extend_from_slice(&mod_srv);
    concat_parts.extend_from_slice(&mod_prv);
    let pub_len = mod_pub.len().to_string();
    let srv_len = mod_srv.len().to_string();
    let cli_parts = run_cmd_stdin(
        &native_judge_path(),
        &["--olean-parts", &pub_len, &srv_len, "--qualify"],
        &concat_parts,
        None,
        false,
    );
    assert_eq!(cli_parts.status.code(), Some(0));
    assert_eq!(
        String::from_utf8(cli_parts.stdout).expect("utf8"),
        format!("{}\n", split_parts_j.to_json())
    );
}

// ---------------------------------------------------------------------------
// Test 2: Mutations of proof, dependency digest, declaration, universe, version
// ---------------------------------------------------------------------------

#[test]
fn mutations_of_proof_dependency_declaration_universe_and_version_never_accept() {
    let policy = ConsumerPolicy::strict_pure();

    // Baseline valid capsule.
    let base_olean = encode_module(&[identity_theorem("Base.id")], &[], 2);
    let top_olean = encode_module(&[polymorphic_theorem("Top.ok", false)], &["Base"], 2);
    let valid_sealed = seal_modules(&[("Base", &base_olean), ("Top", &top_olean)]);
    let valid_j = judge_flnpack_capsule(&valid_sealed.bytes, &policy);
    assert_eq!(valid_j.status, JudgmentStatus::Accept);
    let base_root = valid_j.artifact.recomputed_base_root.expect("base root");
    let result_root = valid_j
        .artifact
        .recomputed_result_root
        .expect("result root");
    let orig_stmt_digest = valid_j
        .statement(&n("Base.id"))
        .expect("Base.id")
        .statement_digest;

    // --- A. Mutated proofs (cleanly resealed so producer container labels look valid) ---
    let forged_thm_olean = encode_module(&[forged_theorem("Top.forged")], &[], 2);
    let forged_thm_capsule =
        single_untrusted_capsule("Forged", &forged_thm_olean, 1, base_root, result_root);
    let j = judge_flnpack_capsule(&forged_thm_capsule, &policy);
    assert_never_accepts(&j, "mutated theorem proof");
    assert_eq!(j.status, JudgmentStatus::Reject);
    assert_eq!(
        j.rejection,
        Some(RejectClass::KernelRejection {
            declaration: n("Top.forged")
        })
    );

    // Checker-deferred forged proof (neutral head mismatch `a : A` vs `P a`) must return
    // explicit `Unsupported(CheckerUnsupported)` and NEVER accept.
    let deferred_forged_olean = encode_module(&[polymorphic_theorem("Top.deferred", true)], &[], 2);
    let deferred_forged_capsule = single_untrusted_capsule(
        "Deferred",
        &deferred_forged_olean,
        1,
        base_root,
        result_root,
    );
    let j = judge_flnpack_capsule(&deferred_forged_capsule, &policy);
    assert_never_accepts(&j, "checker-deferred forged proof");
    assert_eq!(j.status, JudgmentStatus::Unsupported);
    assert_eq!(
        j.unsupported,
        Some(UnsupportedClass::CheckerUnsupported {
            declaration: n("Top.deferred")
        })
    );

    let bad_def_olean = encode_module(&[ill_typed_def("Bad.def")], &[], 2);
    let bad_def_capsule =
        single_untrusted_capsule("Bad", &bad_def_olean, 1, base_root, result_root);
    let j = judge_flnpack_capsule(&bad_def_capsule, &policy);
    assert_never_accepts(&j, "ill-typed definition");
    assert_eq!(
        j.rejection,
        Some(RejectClass::KernelRejection {
            declaration: n("Bad.def")
        })
    );

    // --- B. Mutated dependency digests, logical roots, and module closure ---
    // B1: Raw byte flip inside archive payload -> ArtifactIntegrity.
    let mut corrupted_bytes = valid_sealed.bytes.clone();
    let flip_idx = corrupted_bytes.len() - 17;
    corrupted_bytes[flip_idx] ^= 0xFF;
    let j = judge_flnpack_capsule(&corrupted_bytes, &policy);
    assert_never_accepts(&j, "raw archive byte corruption");
    assert_eq!(j.rejection, Some(RejectClass::ArtifactIntegrity));

    // B2: Mutated dependency object digest inside semantic profile (fresh archive).
    let bad_dep_digest_capsule = build_untrusted_capsule(UntrustedProfileSpec {
        schema_version: SCHEMA_OLEAN_CAPSULE.version,
        epoch: PINNED_EPOCH.get(),
        mode_tag: Mode::Sound.tag(),
        repro_tag: ReproducibilityProfile::Standard.tag(),
        pin_tag: PIN_TAG,
        pin_commit: PIN_COMMIT,
        base_root,
        result_root,
        manifest_env_root: ContentRoot::new(result_root.0),
        rows: vec![UntrustedRow {
            name: "Base",
            public: &base_olean,
            companions: None,
            base_root,
            result_root,
            declarations: 1,
            override_public_id: Some(Digest([0x5A; 32])),
        }],
    });
    let j = judge_flnpack_capsule(&bad_dep_digest_capsule, &policy);
    assert_never_accepts(&j, "mutated dependency object digest");
    assert_eq!(j.rejection, Some(RejectClass::DependencyIntegrity));

    // B3: Mutated claimed module result_root (fresh archive, valid `.olean`, forged root label).
    let mut bogus_root = result_root;
    bogus_root.0[0] ^= 0x01;
    let forged_root_capsule =
        single_untrusted_capsule("Base", &base_olean, 1, base_root, bogus_root);
    let j = judge_flnpack_capsule(&forged_root_capsule, &policy);
    assert_never_accepts(&j, "forged logical root label");
    assert_eq!(j.rejection, Some(RejectClass::RootMismatch));

    // B4: Mutated manifest environment_root only (module & profile roots match, manifest lies).
    let base_only_sealed = seal_modules(&[("Base", &base_olean)]);
    let b_base = base_only_sealed.report.base_logical_root.0;
    let b_res = base_only_sealed.report.result_logical_root.0;
    let mut bad_manifest_root = b_res;
    bad_manifest_root.0[31] ^= 0x80;
    let forged_manifest_env_capsule = build_untrusted_capsule(UntrustedProfileSpec {
        schema_version: SCHEMA_OLEAN_CAPSULE.version,
        epoch: PINNED_EPOCH.get(),
        mode_tag: Mode::Sound.tag(),
        repro_tag: ReproducibilityProfile::Standard.tag(),
        pin_tag: PIN_TAG,
        pin_commit: PIN_COMMIT,
        base_root: b_base,
        result_root: b_res,
        manifest_env_root: ContentRoot::new(bad_manifest_root.0),
        rows: vec![UntrustedRow {
            name: "Base",
            public: &base_olean,
            companions: None,
            base_root: b_base,
            result_root: b_res,
            declarations: 1,
            override_public_id: None,
        }],
    });
    let j = judge_flnpack_capsule(&forged_manifest_env_capsule, &policy);
    assert_never_accepts(&j, "forged manifest environment_root");
    assert_eq!(j.rejection, Some(RejectClass::RootMismatch));

    // B5: Dropped dependency module (`Top` imports `Base`, `Base` omitted).
    let missing_dep_capsule =
        single_untrusted_capsule("Top", &top_olean, 1, base_root, result_root);
    let j = judge_flnpack_capsule(&missing_dep_capsule, &policy);
    assert_never_accepts(&j, "missing imported dependency");
    assert_eq!(j.rejection, Some(RejectClass::DependencyClosure));

    // B6: Module import cycle (`CycA -> CycB -> CycA`).
    let cyc_a = encode_module(&[identity_theorem("CycA.t")], &["CycB"], 2);
    let cyc_b = encode_module(&[identity_theorem("CycB.t")], &["CycA"], 2);
    let cyc_capsule = build_untrusted_capsule(UntrustedProfileSpec {
        schema_version: SCHEMA_OLEAN_CAPSULE.version,
        epoch: PINNED_EPOCH.get(),
        mode_tag: Mode::Sound.tag(),
        repro_tag: ReproducibilityProfile::Standard.tag(),
        pin_tag: PIN_TAG,
        pin_commit: PIN_COMMIT,
        base_root,
        result_root,
        manifest_env_root: ContentRoot::new(result_root.0),
        rows: vec![
            UntrustedRow {
                name: "CycA",
                public: &cyc_a,
                companions: None,
                base_root,
                result_root,
                declarations: 1,
                override_public_id: None,
            },
            UntrustedRow {
                name: "CycB",
                public: &cyc_b,
                companions: None,
                base_root,
                result_root,
                declarations: 1,
                override_public_id: None,
            },
        ],
    });
    let j = judge_flnpack_capsule(&cyc_capsule, &policy);
    assert_never_accepts(&j, "cyclic module imports");
    assert_eq!(j.rejection, Some(RejectClass::DependencyClosure));

    // --- C. Mutated declarations ---
    // C1: Valid proof for an altered statement checked against pinned StatementExpectation.
    let swapped_olean = encode_module(&[swapped_statement_theorem("Base.id")], &[], 2);
    let swapped_sealed = seal_modules(&[("Base", &swapped_olean)]);
    let mut pinned_policy = ConsumerPolicy::strict_pure();
    pinned_policy
        .required_statements
        .push(StatementExpectation::named(n("Base.id")).with_statement_digest(orig_stmt_digest));
    let j = judge_flnpack_capsule(&swapped_sealed.bytes, &pinned_policy);
    assert_never_accepts(&j, "altered declaration statement against pinned digest");
    assert_eq!(
        j.rejection,
        Some(RejectClass::StatementMismatch {
            declaration: n("Base.id")
        })
    );
    let swapped_plain = judge_flnpack_capsule(&swapped_sealed.bytes, &policy);
    assert_ne!(
        swapped_plain
            .statement(&n("Base.id"))
            .unwrap()
            .statement_digest,
        orig_stmt_digest
    );
    assert_ne!(
        swapped_plain.verdict_binding_digest,
        valid_j.verdict_binding_digest
    );

    // C2: Mutated inductive constructor metadata (`num_fields = 1` lied on 0-field constructor).
    let mut bad_ind = unit_inductive("MutUnit");
    for c in &mut bad_ind {
        if let ConstantInfo::Ctor(ctor) = c {
            ctor.num_fields = 1;
        }
    }
    let bad_ind_olean = encode_module(&bad_ind, &[], 2);
    let bad_ind_capsule =
        single_untrusted_capsule("MutUnit", &bad_ind_olean, 3, base_root, result_root);
    let j = judge_flnpack_capsule(&bad_ind_capsule, &policy);
    assert_never_accepts(&j, "mutated constructor metadata");
    assert!(matches!(
        j.rejection,
        Some(RejectClass::KernelRejection { .. })
    ));

    // C3: Mutated public companion header disagreeing with private part.
    let bad_pub = encode_module_custom(
        &[ConstantInfo::Axiom(AxiomVal {
            base: match swapped_statement_theorem("Split.ok") {
                ConstantInfo::Thm(t) => t.base,
                _ => unreachable!(),
            },
            is_unsafe: false,
        })],
        &[],
        2,
        true,
        OLEAN_ACCEPTED_VERSIONS[0],
        1,
        OLEAN_PIN_TAG.trim_start_matches('v'),
        OLEAN_PIN_COMMIT,
    );
    let srv_empty = encode_module_custom(
        &[],
        &[],
        3,
        true,
        OLEAN_ACCEPTED_VERSIONS[0],
        1,
        OLEAN_PIN_TAG.trim_start_matches('v'),
        OLEAN_PIN_COMMIT,
    );
    let prv_real = encode_module_custom(
        &[identity_theorem("Split.ok")],
        &[],
        4,
        true,
        OLEAN_ACCEPTED_VERSIONS[0],
        1,
        OLEAN_PIN_TAG.trim_start_matches('v'),
        OLEAN_PIN_COMMIT,
    );
    let j = judge_olean_parts(&[&bad_pub, &srv_empty, &prv_real], &policy);
    assert_never_accepts(&j, "public/private companion statement mismatch");
    assert_eq!(j.rejection, Some(RejectClass::DependencyIntegrity));

    // C4: Theorem downgraded to an axiom with the identical type.
    let downgraded = ConstantInfo::Axiom(AxiomVal {
        base: match identity_theorem("Base.id") {
            ConstantInfo::Thm(t) => t.base,
            _ => unreachable!(),
        },
        is_unsafe: false,
    });
    let downgraded_olean = encode_module(&[downgraded], &[], 2);
    let downgraded_sealed = seal_modules(&[("Base", &downgraded_olean)]);
    let j = judge_flnpack_capsule(&downgraded_sealed.bytes, &policy);
    assert_never_accepts(&j, "theorem downgraded to axiom");
    assert_eq!(
        j.rejection,
        Some(RejectClass::DisallowedAxiom {
            axioms: vec![n("Base.id")]
        })
    );

    // --- D. Mutated universe constraints ---
    // D1: Undeclared universe parameter `v`.
    let mut undecl_univ = polymorphic_theorem("Univ.undecl", false);
    if let ConstantInfo::Thm(t) = &mut undecl_univ {
        t.base.level_params = vec![n("v")]; // type/value reference `u`, not `v`
    }
    let j = judge_olean_parts(&[&encode_module(&[undecl_univ], &[], 2)], &policy);
    assert_never_accepts(&j, "undeclared universe param");
    assert_eq!(
        j.rejection,
        Some(RejectClass::KernelRejection {
            declaration: n("Univ.undecl")
        })
    );

    // D2: Duplicate universe parameters `[u, u]`.
    let mut dup_univ = polymorphic_theorem("Univ.dup", false);
    if let ConstantInfo::Thm(t) = &mut dup_univ {
        t.base.level_params = vec![n("u"), n("u")];
    }
    let j = judge_olean_parts(&[&encode_module(&[dup_univ], &[], 2)], &policy);
    assert_never_accepts(&j, "duplicate universe params");
    assert_eq!(
        j.rejection,
        Some(RejectClass::KernelRejection {
            declaration: n("Univ.dup")
        })
    );

    // D3: Universe instantiation arity mismatch (`Const(poly, [])` instead of `[u]`).
    let bad_arity = ConstantInfo::Defn(DefinitionVal {
        base: ConstantVal {
            name: n("Univ.bad_arity"),
            level_params: vec![n("u")],
            type_: Expr::sort(Level::zero()),
        },
        value: Expr::const_(n("Univ.poly"), vec![]),
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Safe,
        all: vec![n("Univ.bad_arity")],
    });
    let j = judge_olean_parts(
        &[&encode_module(
            &[polymorphic_theorem("Univ.poly", false), bad_arity],
            &[],
            2,
        )],
        &policy,
    );
    assert_never_accepts(&j, "universe arity mismatch");
    assert_eq!(
        j.rejection,
        Some(RejectClass::KernelRejection {
            declaration: n("Univ.bad_arity")
        })
    );

    // D4: Non-Prop theorem (`type_ : Type 0` instead of `Prop`).
    let non_prop_thm = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: n("Univ.non_prop_thm"),
            level_params: vec![],
            type_: Expr::sort(Level::zero()), // Prop has type Type 0 (Sort 1), NOT Prop (Sort 0)
        },
        value: Expr::forall_e(n("P"), Expr::sort(Level::zero()), b(0), BinderInfo::Default),
        all: vec![n("Univ.non_prop_thm")],
    });
    let j = judge_olean_parts(&[&encode_module(&[non_prop_thm], &[], 2)], &policy);
    assert_never_accepts(&j, "non-Prop theorem");
    assert_eq!(
        j.rejection,
        Some(RejectClass::KernelRejection {
            declaration: n("Univ.non_prop_thm")
        })
    );

    // D5: Inductive field universe strictly exceeds inductive result universe (KR-604):
    // `Univ.BadBox : Type 0` (`Sort 1`) with constructor field `x : Type 0` (lives in `Sort 2` > `Sort 1`).
    let ind_ty = || Expr::const_(n("Univ.BadBox"), vec![]);
    let bad_box_motive = pi(
        &[("t", BinderInfo::Default, ind_ty())],
        Expr::sort(Level::param(n("v"))),
    );
    let bad_box_minor = pi(
        &[("x", BinderInfo::Default, Expr::sort(Level::one()))],
        Expr::app(
            b(1),
            Expr::app(Expr::const_(n("Univ.BadBox.mk"), vec![]), b(0)),
        ),
    );
    let bad_box = vec![
        ConstantInfo::Induct(InductiveVal {
            base: ConstantVal {
                name: n("Univ.BadBox"),
                level_params: vec![],
                type_: Expr::sort(Level::one()),
            },
            num_params: 0,
            num_indices: 0,
            all: vec![n("Univ.BadBox")],
            ctors: vec![n("Univ.BadBox.mk")],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }),
        ConstantInfo::Ctor(ConstructorVal {
            base: ConstantVal {
                name: n("Univ.BadBox.mk"),
                level_params: vec![],
                // Field `x : Type 0` lives in `Sort 2` > inductive sort `Sort 1`!
                type_: pi(
                    &[("x", BinderInfo::Default, Expr::sort(Level::one()))],
                    ind_ty(),
                ),
            },
            induct: n("Univ.BadBox"),
            cidx: 0,
            num_params: 0,
            num_fields: 1,
            is_unsafe: false,
        }),
        ConstantInfo::Rec(RecursorVal {
            base: ConstantVal {
                name: n("Univ.BadBox.rec"),
                level_params: vec![n("v")],
                type_: pi(
                    &[
                        ("motive", BinderInfo::Implicit, bad_box_motive.clone()),
                        ("mk", BinderInfo::Default, bad_box_minor.clone()),
                        ("t", BinderInfo::Default, ind_ty()),
                    ],
                    Expr::app(b(2), b(0)),
                ),
            },
            all: vec![n("Univ.BadBox")],
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 1,
            rules: vec![RecursorRule {
                ctor: n("Univ.BadBox.mk"),
                nfields: 1,
                rhs: lam(
                    &[
                        ("motive", BinderInfo::Default, bad_box_motive),
                        ("mk", BinderInfo::Default, bad_box_minor),
                        ("x", BinderInfo::Default, Expr::sort(Level::one())),
                    ],
                    Expr::app(b(1), b(0)),
                ),
            }],
            k: false,
            is_unsafe: false,
        }),
    ];
    let j = judge_olean_parts(&[&encode_module(&bad_box, &[], 2)], &policy);
    assert_never_accepts(&j, "inductive universe overflow KR-604");
    assert!(
        matches!(j.rejection, Some(RejectClass::KernelRejection { .. })),
        "expected KernelRejection for KR-604 inductive universe overflow, got {j}"
    );

    // --- E. Mutated format, schema, `.olean`, mode, and toolchain pin versions ---
    // E1: Cartridge archive version 1 -> 99.
    let mut bad_arch_ver = valid_sealed.bytes.clone();
    let arch_ver_offset = 8 + SCHEMA_CARTRIDGE_ARCHIVE.name.len();
    bad_arch_ver[arch_ver_offset..arch_ver_offset + 2].copy_from_slice(&99u16.to_le_bytes());
    let j = judge_flnpack_capsule(&bad_arch_ver, &policy);
    assert_never_accepts(&j, "mutated archive version");
    assert_eq!(j.status, JudgmentStatus::Unsupported);
    assert_eq!(
        j.unsupported,
        Some(UnsupportedClass::ArchiveVersion { seen: 99 })
    );
    assert_eq!(j.exit_code(), 2);

    // E2: Cartridge manifest version 1 -> 98.
    let mut bad_man_ver = valid_sealed.bytes.clone();
    // Archive layout: u64(name_len) + archive_name + u16(ver) + u64(manifest_len) + u64(mname_len) + manifest_name + u16(mver)
    let man_ver_offset = arch_ver_offset + 2 + 8 + 8 + SCHEMA_CARTRIDGE_MANIFEST.name.len();
    bad_man_ver[man_ver_offset..man_ver_offset + 2].copy_from_slice(&98u16.to_le_bytes());
    let j = judge_flnpack_capsule(&bad_man_ver, &policy);
    assert_never_accepts(&j, "mutated manifest version");
    assert_eq!(j.status, JudgmentStatus::Unsupported);
    assert_eq!(
        j.unsupported,
        Some(UnsupportedClass::ManifestVersion { seen: 98 })
    );
    assert_eq!(j.exit_code(), 2);

    // E3: Semantic profile version 1 -> 77 (resealed cleanly).
    let bad_prof_ver = build_untrusted_capsule(UntrustedProfileSpec {
        schema_version: 77,
        epoch: PINNED_EPOCH.get(),
        mode_tag: Mode::Sound.tag(),
        repro_tag: ReproducibilityProfile::Standard.tag(),
        pin_tag: PIN_TAG,
        pin_commit: PIN_COMMIT,
        base_root: b_base,
        result_root: b_res,
        manifest_env_root: ContentRoot::new(b_res.0),
        rows: vec![UntrustedRow {
            name: "Base",
            public: &base_olean,
            companions: None,
            base_root: b_base,
            result_root: b_res,
            declarations: 1,
            override_public_id: None,
        }],
    });
    let j = judge_flnpack_capsule(&bad_prof_ver, &policy);
    assert_never_accepts(&j, "mutated semantic profile version");
    assert_eq!(j.status, JudgmentStatus::Unsupported);
    assert_eq!(
        j.unsupported,
        Some(UnsupportedClass::ProfileVersion { seen: 77 })
    );

    // E4: `.olean` binary framing version 2 -> 9 (both standalone and resealed inside `.flnpack`).
    let mut bad_olean_ver = base_olean.clone();
    assert_eq!(&bad_olean_ver[..5], b"olean");
    bad_olean_ver[5] = 9;
    let j_standalone = judge_olean_parts(&[&bad_olean_ver], &policy);
    assert_never_accepts(&j_standalone, "mutated standalone olean version");
    assert_eq!(j_standalone.status, JudgmentStatus::Unsupported);
    assert_eq!(
        j_standalone.unsupported,
        Some(UnsupportedClass::OleanVersion { seen: 9 })
    );
    let bad_olean_ver_pack = single_untrusted_capsule("Base", &bad_olean_ver, 1, b_base, b_res);
    let j_pack = judge_flnpack_capsule(&bad_olean_ver_pack, &policy);
    assert_never_accepts(&j_pack, "mutated resealed olean version");
    assert_eq!(j_pack.status, JudgmentStatus::Unsupported);
    assert_eq!(
        j_pack.unsupported,
        Some(UnsupportedClass::OleanVersion { seen: 9 })
    );

    // E5: Toolchain pin mismatch (`.olean` githash + profile epoch).
    let wrong_pin_olean = encode_module_custom(
        &[identity_theorem("Base.id")],
        &[],
        2,
        false,
        OLEAN_ACCEPTED_VERSIONS[0],
        1,
        OLEAN_PIN_TAG.trim_start_matches('v'),
        "0000000000000000000000000000000000000000",
    );
    let wrong_pin_pack = single_untrusted_capsule("Base", &wrong_pin_olean, 1, b_base, b_res);
    let j = judge_flnpack_capsule(&wrong_pin_pack, &policy);
    assert_never_accepts(&j, "wrong olean githash pin");
    assert_eq!(j.status, JudgmentStatus::Unsupported);
    assert_eq!(j.unsupported, Some(UnsupportedClass::ToolchainPin));

    let wrong_epoch_pack = build_untrusted_capsule(UntrustedProfileSpec {
        schema_version: SCHEMA_OLEAN_CAPSULE.version,
        epoch: 9_999_999,
        mode_tag: Mode::Sound.tag(),
        repro_tag: ReproducibilityProfile::Standard.tag(),
        pin_tag: PIN_TAG,
        pin_commit: PIN_COMMIT,
        base_root: b_base,
        result_root: b_res,
        manifest_env_root: ContentRoot::new(b_res.0),
        rows: vec![UntrustedRow {
            name: "Base",
            public: &base_olean,
            companions: None,
            base_root: b_base,
            result_root: b_res,
            declarations: 1,
            override_public_id: None,
        }],
    });
    let j = judge_flnpack_capsule(&wrong_epoch_pack, &policy);
    assert_never_accepts(&j, "wrong profile epoch");
    assert_eq!(j.status, JudgmentStatus::Unsupported);
    assert_eq!(j.unsupported, Some(UnsupportedClass::ToolchainPin));

    // E6: Unsupported mode (`Mode::Faithful`).
    let faithful_pack = build_untrusted_capsule(UntrustedProfileSpec {
        schema_version: SCHEMA_OLEAN_CAPSULE.version,
        epoch: PINNED_EPOCH.get(),
        mode_tag: Mode::Faithful.tag(),
        repro_tag: ReproducibilityProfile::Standard.tag(),
        pin_tag: PIN_TAG,
        pin_commit: PIN_COMMIT,
        base_root: b_base,
        result_root: b_res,
        manifest_env_root: ContentRoot::new(b_res.0),
        rows: vec![UntrustedRow {
            name: "Base",
            public: &base_olean,
            companions: None,
            base_root: b_base,
            result_root: b_res,
            declarations: 1,
            override_public_id: None,
        }],
    });
    let j = judge_flnpack_capsule(&faithful_pack, &policy);
    assert_never_accepts(&j, "unsupported Mode::Faithful");
    assert_eq!(j.status, JudgmentStatus::Unsupported);
    assert_eq!(j.unsupported, Some(UnsupportedClass::ModeOrProfile));

    // E7: Legacy integrity-only archive (no semantic profile).
    let mut legacy_builder = CartridgeBuilderV1::new(PINNED_EPOCH, ContentRoot::new([0u8; 32]));
    let receipt = legacy_builder.add_object(
        CartridgeObjectKindV1::Receipt,
        ObjectRequirementV1::Required,
        ObjectPortabilityV1::EpochBound,
        b"legacy-integrity-only-receipt".to_vec(),
    );
    legacy_builder.add_root_receipt(receipt);
    let legacy_bytes = legacy_builder
        .build()
        .expect("build legacy")
        .to_canonical_bytes()
        .expect("encode legacy");
    let j = judge_flnpack_capsule(&legacy_bytes, &policy);
    assert_never_accepts(&j, "legacy integrity-only capsule");
    assert_eq!(j.status, JudgmentStatus::Unsupported);
    assert_eq!(j.unsupported, Some(UnsupportedClass::LegacyIntegrityOnly));
}

// ---------------------------------------------------------------------------
// Test 3: Time, memory, reduction, step, declaration budgets + zero ambient IO
// ---------------------------------------------------------------------------

#[test]
fn budget_exhaustion_inconclusive_never_satisfies_gate_and_zero_ambient_access() {
    // Build a genuine reduction-heavy pure capsule (`Red.step0`..`Red.step24` + `Red.chain_ok`).
    let red_olean = encode_module(&reduction_chain_constants(24), &[], 2);
    let red_sealed = seal_modules(&[("Red", &red_olean)]);

    let generous = ConsumerPolicy::strict_pure();
    let ok = judge_flnpack_capsule(&red_sealed.bytes, &generous);
    assert_eq!(ok.status, JudgmentStatus::Accept, "generous: {ok}");
    assert!(ok.satisfies_gate());
    assert_eq!(ok.declarations_verified, 26);

    // 1. Time budget exhaustion: `max_time_ms = Some(0)` AND mid-check cancellation callback.
    let mut time_zero = generous.clone();
    time_zero.budget.max_time_ms = Some(0);
    let j_t0 = judge_flnpack_capsule(&red_sealed.bytes, &time_zero);
    assert_never_accepts(&j_t0, "max_time_ms=0");
    assert_eq!(j_t0.status, JudgmentStatus::Inconclusive);
    assert!(!j_t0.is_authoritative());
    assert_eq!(j_t0.budget_exhausted, Some(BudgetKind::Time));
    assert_eq!(j_t0.exit_code(), 3);

    let mut polls = 0u32;
    let j_cancel = judge_flnpack_capsule_with_cancel(&red_sealed.bytes, &generous, || {
        polls += 1;
        polls >= 4
    });
    assert_never_accepts(&j_cancel, "mid-check cancel callback");
    assert_eq!(j_cancel.status, JudgmentStatus::Inconclusive);
    assert_eq!(j_cancel.budget_exhausted, Some(BudgetKind::Time));
    assert_eq!(j_cancel.exit_code(), 3);

    // 2. Memory budget exhaustion: both sub-archive AND post-archive checker/olean cap.
    let mut mem_tiny = generous.clone();
    mem_tiny.budget.max_memory_bytes = 64;
    let j_mem_tiny = judge_flnpack_capsule(&red_sealed.bytes, &mem_tiny);
    assert_never_accepts(&j_mem_tiny, "sub-archive max_memory_bytes");
    assert_eq!(j_mem_tiny.status, JudgmentStatus::Inconclusive);
    assert_eq!(j_mem_tiny.budget_exhausted, Some(BudgetKind::Memory));
    assert_eq!(j_mem_tiny.exit_code(), 3);

    // Pick a memory budget strictly LARGER than raw archive bytes, so input framing
    // passes and either expanded size / `.olean` object budget / checker arena hits Memory.
    let post_input_mem = (red_sealed.bytes.len() as u64) + 128;
    let mut mem_mid = generous.clone();
    mem_mid.budget.max_memory_bytes = post_input_mem;
    let j_mem_mid = judge_flnpack_capsule(&red_sealed.bytes, &mem_mid);
    assert_never_accepts(&j_mem_mid, "post-input max_memory_bytes");
    assert_eq!(j_mem_mid.status, JudgmentStatus::Inconclusive);
    assert_eq!(j_mem_mid.budget_exhausted, Some(BudgetKind::Memory));
    assert_eq!(j_mem_mid.exit_code(), 3);

    // 3. Reduction budget exhaustion (generous steps/memory/declarations/time, tight reductions).
    let mut red_tight = generous.clone();
    red_tight.budget.max_reductions = 4;
    let j_red = judge_flnpack_capsule(&red_sealed.bytes, &red_tight);
    assert_never_accepts(&j_red, "tight max_reductions=4");
    assert_eq!(j_red.status, JudgmentStatus::Inconclusive);
    assert!(!j_red.is_authoritative());
    assert_eq!(j_red.budget_exhausted, Some(BudgetKind::Reduction));
    assert_eq!(j_red.exit_code(), 3);

    // 4. Step & declaration budget exhaustion.
    let mut steps_tight = generous.clone();
    steps_tight.budget.max_steps = 2;
    let j_steps = judge_flnpack_capsule(&red_sealed.bytes, &steps_tight);
    assert_never_accepts(&j_steps, "tight max_steps=2");
    assert_eq!(j_steps.status, JudgmentStatus::Inconclusive);
    assert_eq!(j_steps.budget_exhausted, Some(BudgetKind::Steps));
    assert_eq!(j_steps.exit_code(), 3);

    let mut decls_tight = generous.clone();
    decls_tight.budget.max_declarations = 5;
    let j_decls = judge_flnpack_capsule(&red_sealed.bytes, &decls_tight);
    assert_never_accepts(&j_decls, "tight max_declarations=5");
    assert_eq!(j_decls.status, JudgmentStatus::Inconclusive);
    assert_eq!(j_decls.budget_exhausted, Some(BudgetKind::Declarations));
    assert_eq!(j_decls.exit_code(), 3);

    // 5. Prove zero filesystem, network, or fallback compiler access:
    //    (a) Run native `fln-wasm-judge --qualify` in an empty directory with `env_clear()`
    //        (`PATH=""`, `LEAN_PATH=""`, `LEAN_SYSROOT=""`, `HOME="/nonexistent-..."`).
    let empty_dir = fresh_scratch_dir("empty-env");
    let cases: [(&str, Vec<&str>, OfflineJudgment); 4] = [
        ("accept", vec!["--flnpack", "--qualify"], ok),
        (
            "time-exhaust",
            vec!["--flnpack", "--qualify", "--max-time-ms", "0"],
            j_t0,
        ),
        (
            "reduction-exhaust",
            vec!["--flnpack", "--qualify", "--max-reductions", "4"],
            j_red,
        ),
        (
            "memory-mid-exhaust",
            vec![
                "--flnpack",
                "--qualify",
                "--max-memory-bytes",
                // leaked string avoided below via separate call
            ],
            j_mem_mid,
        ),
    ];
    let post_mem_str = post_input_mem.to_string();
    for (label, mut args, expected) in cases {
        if label == "memory-mid-exhaust" {
            args.push(&post_mem_str);
        }
        let out = run_cmd_stdin(
            &native_judge_path(),
            &args,
            &red_sealed.bytes,
            Some(&empty_dir),
            true,
        );
        assert_eq!(
            out.status.code(),
            Some(i32::from(expected.exit_code())),
            "{label}: clean-env exit mismatch, stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(out.stderr.is_empty(), "{label}: unexpected stderr");
        assert_eq!(
            String::from_utf8(out.stdout).expect("utf8"),
            format!("{}\n", expected.to_json()),
            "{label}: clean-env stdout diverged from in-memory library"
        );
    }

    //    (b) Static source & dependency audit of `crates/fln-wasm`:
    //        zero `std::fs`, `std::net`, `std::process::Command`, zero `unsafe`,
    //        and runtime dependencies of exactly `fln-core`, `fln-hash`, `fln-checker` and the
    //        second seat's `fln-env`, `fln-kernel`, which no other source file may name.
    let crate_dir = fln_core::checked_manifest_dir!();
    let cargo_toml =
        std::fs::read_to_string(crate_dir.join("Cargo.toml")).expect("read fln-wasm Cargo.toml");
    let deps_section = cargo_toml
        .split("[dev-dependencies]")
        .next()
        .expect("deps section");
    let runtime_dependencies: std::collections::BTreeSet<&str> = deps_section
        .split_once("[dependencies]")
        .expect("dependencies table")
        .1
        .lines()
        .filter_map(|line| line.split_once(" = "))
        .map(|(name, _)| name)
        .collect();
    assert_eq!(
        runtime_dependencies,
        [
            "fln-checker",
            "fln-core",
            "fln-env",
            "fln-hash",
            "fln-kernel"
        ]
        .into(),
        "fln-wasm runtime dependencies must stay independent of full toolchain crates"
    );

    let forbidden_tokens = [
        "std::fs",
        "std::net",
        "std::process::Command",
        "TcpStream",
        "UdpSocket",
        "reqwest",
        "hyper::",
        "tokio::",
    ];
    let mut src_files: Vec<String> = std::fs::read_dir(crate_dir.join("src"))
        .expect("read src")
        .map(|entry| entry.expect("src entry").file_name())
        .map(|name| format!("src/{}", name.to_str().expect("utf8 source name")))
        .filter(|rel| rel.ends_with(".rs"))
        .collect();
    src_files.push("src/bin/fln-wasm-judge.rs".to_owned());
    assert!(src_files.len() >= 10, "{src_files:?}");
    for rel in &src_files {
        let content =
            std::fs::read_to_string(crate_dir.join(rel)).unwrap_or_else(|e| panic!("{rel}: {e}"));
        // The first seat judges without the producer's environment or kernel. Its unit tests
        // may compare against them.
        let product = content.split("#[cfg(test)]").next().expect("product code");
        let second_seat = product.contains("fln_env::") || product.contains("fln_kernel::");
        assert_eq!(
            second_seat,
            rel == "src/dual_seat.rs",
            "{rel}: {second_seat}"
        );
        for token in forbidden_tokens {
            assert!(
                !content.contains(token),
                "{rel} must not reference ambient IO/network/process token `{token}`"
            );
        }
    }
    let lib_rs = std::fs::read_to_string(crate_dir.join("src/lib.rs")).expect("read lib.rs");
    let bin_rs = std::fs::read_to_string(crate_dir.join("src/bin/fln-wasm-judge.rs"))
        .expect("read fln-wasm-judge.rs");
    assert!(lib_rs.contains("#![forbid(unsafe_code)]"));
    assert!(bin_rs.contains("#![forbid(unsafe_code)]"));
}

// ---------------------------------------------------------------------------
// Test 4: Offline Wasm32-wasip1 cross-substrate parity + WASI import audit
// ---------------------------------------------------------------------------

#[test]
#[ignore = "requires prebuilt wasm32-wasip1 fln-wasm-judge.wasm and node"]
fn wasm32_wasip1_qualify_parity_and_zero_fs_net_import_audit() {
    let wasm = locate_wasm32_judge();
    let wasm_str = wasm.to_str().expect("utf8 wasm path");

    // 1. Statically inspect every WebAssembly import in `fln-wasm-judge.wasm`.
    let audit_js = r#"
const fs = require('node:fs');
const mod = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
const imports = WebAssembly.Module.imports(mod);
const forbidden = /^(path_|fd_prestat|fd_readdir|fd_seek|fd_tell|fd_filestat|fd_fdstat_set|fd_advise|fd_allocate|fd_datasync|fd_sync|sock_|poll_oneoff)/;
for (const imp of imports) {
  if (imp.module !== 'wasi_snapshot_preview1' || imp.kind !== 'function') {
    console.error('FORBIDDEN_MODULE:', JSON.stringify(imp));
    process.exit(1);
  }
  if (forbidden.test(imp.name)) {
    console.error('FORBIDDEN_IMPORT:', imp.name);
    process.exit(2);
  }
}
console.log(JSON.stringify(imports.map(i => i.name).sort()));
"#;
    let audit_out = run_cmd_stdin(&node_bin(), &["-e", audit_js, wasm_str], &[], None, false);
    assert_eq!(
        audit_out.status.code(),
        Some(0),
        "WASI import audit failed: stderr={}",
        String::from_utf8_lossy(&audit_out.stderr)
    );
    let import_list = String::from_utf8(audit_out.stdout).expect("utf8 imports");
    assert!(
        import_list.contains("fd_read") && import_list.contains("fd_write"),
        "expected minimal stdio WASI imports, got {import_list}"
    );

    // 2. Build a full qualification vector matrix spanning Accept, Reject, Unsupported, Inconclusive.
    let red_olean = encode_module(&reduction_chain_constants(24), &[], 2);
    let red_sealed = seal_modules(&[("Red", &red_olean)]);
    let post_mem = (red_sealed.bytes.len() as u64) + 128;
    let post_mem_str = post_mem.to_string();

    let std_ax_olean = encode_module(
        &[
            simple_axiom("propext", false),
            theorem_using_axioms("Ax.t", &["propext"]),
        ],
        &[],
        2,
    );
    let std_ax_sealed = seal_modules(&[("Ax", &std_ax_olean)]);

    let forged_olean = encode_module(&[forged_theorem("Bad.forged")], &[], 2);
    let forged_pack = single_untrusted_capsule(
        "Bad",
        &forged_olean,
        1,
        red_sealed.report.base_logical_root.0,
        red_sealed.report.result_logical_root.0,
    );

    let mut bad_root = red_sealed.report.result_logical_root.0;
    bad_root.0[0] ^= 0xFF;
    let bad_root_pack = single_untrusted_capsule(
        "Red",
        &red_olean,
        26,
        red_sealed.report.base_logical_root.0,
        bad_root,
    );

    let mut bad_arch_ver = red_sealed.bytes.clone();
    let arch_ver_offset = 8 + SCHEMA_CARTRIDGE_ARCHIVE.name.len();
    bad_arch_ver[arch_ver_offset..arch_ver_offset + 2].copy_from_slice(&42u16.to_le_bytes());

    let mut bad_olean_ver = red_olean.clone();
    bad_olean_ver[5] = 9;

    struct MatrixCase {
        label: &'static str,
        args: Vec<String>,
        input: Vec<u8>,
        expected: OfflineJudgment,
    }

    let mut time0_policy = ConsumerPolicy::strict_pure();
    time0_policy.budget.max_time_ms = Some(0);
    let mut red_tight_policy = ConsumerPolicy::strict_pure();
    red_tight_policy.budget.max_reductions = 4;
    let mut mem_mid_policy = ConsumerPolicy::strict_pure();
    mem_mid_policy.budget.max_memory_bytes = post_mem;

    let matrix = vec![
        MatrixCase {
            label: "accept-pure-flnpack",
            args: vec!["--flnpack".into(), "--qualify".into()],
            input: red_sealed.bytes.clone(),
            expected: judge_flnpack_capsule(&red_sealed.bytes, &ConsumerPolicy::strict_pure()),
        },
        MatrixCase {
            label: "reject-disallowed-axiom",
            args: vec!["--flnpack".into(), "--qualify".into()],
            input: std_ax_sealed.bytes.clone(),
            expected: judge_flnpack_capsule(&std_ax_sealed.bytes, &ConsumerPolicy::strict_pure()),
        },
        MatrixCase {
            label: "accept-standard-axiom",
            args: vec![
                "--flnpack".into(),
                "--qualify".into(),
                "--standard-axioms".into(),
            ],
            input: std_ax_sealed.bytes.clone(),
            expected: judge_flnpack_capsule(&std_ax_sealed.bytes, &ConsumerPolicy::standard_lean()),
        },
        MatrixCase {
            label: "reject-forged-proof",
            args: vec!["--flnpack".into(), "--qualify".into()],
            input: forged_pack.clone(),
            expected: judge_flnpack_capsule(&forged_pack, &ConsumerPolicy::strict_pure()),
        },
        MatrixCase {
            label: "reject-forged-root",
            args: vec!["--flnpack".into(), "--qualify".into()],
            input: bad_root_pack.clone(),
            expected: judge_flnpack_capsule(&bad_root_pack, &ConsumerPolicy::strict_pure()),
        },
        MatrixCase {
            label: "unsupported-archive-version",
            args: vec!["--flnpack".into(), "--qualify".into()],
            input: bad_arch_ver.clone(),
            expected: judge_flnpack_capsule(&bad_arch_ver, &ConsumerPolicy::strict_pure()),
        },
        MatrixCase {
            label: "unsupported-olean-version",
            args: vec!["--olean".into(), "--qualify".into()],
            input: bad_olean_ver.clone(),
            expected: judge_olean_parts(&[&bad_olean_ver], &ConsumerPolicy::strict_pure()),
        },
        MatrixCase {
            label: "accept-standalone-olean",
            args: vec!["--olean".into(), "--qualify".into()],
            input: red_olean.clone(),
            expected: judge_olean_parts(&[&red_olean], &ConsumerPolicy::strict_pure()),
        },
        MatrixCase {
            label: "inconclusive-time-budget",
            args: vec![
                "--flnpack".into(),
                "--qualify".into(),
                "--max-time-ms".into(),
                "0".into(),
            ],
            input: red_sealed.bytes.clone(),
            expected: judge_flnpack_capsule(&red_sealed.bytes, &time0_policy),
        },
        MatrixCase {
            label: "inconclusive-reduction-budget",
            args: vec![
                "--flnpack".into(),
                "--qualify".into(),
                "--max-reductions".into(),
                "4".into(),
            ],
            input: red_sealed.bytes.clone(),
            expected: judge_flnpack_capsule(&red_sealed.bytes, &red_tight_policy),
        },
        MatrixCase {
            label: "inconclusive-memory-budget",
            args: vec![
                "--flnpack".into(),
                "--qualify".into(),
                "--max-memory-bytes".into(),
                post_mem_str,
            ],
            input: red_sealed.bytes.clone(),
            expected: judge_flnpack_capsule(&red_sealed.bytes, &mem_mid_policy),
        },
    ];

    for case in &matrix {
        let arg_refs: Vec<&str> = case.args.iter().map(String::as_str).collect();
        let expected_code = i32::from(case.expected.exit_code());
        let expected_stdout = format!("{}\n", case.expected.to_json());

        let native_out = run_cmd_stdin(&native_judge_path(), &arg_refs, &case.input, None, false);
        let wasi_out = run_wasm_node_wasi(&wasm, &arg_refs, &case.input);
        let worker_out = run_wasm_browser_worker(&wasm, &arg_refs, &case.input);

        for (substrate, out) in [
            ("native-cli", &native_out),
            ("wasm-node-wasi", &wasi_out),
            ("wasm-browser-worker", &worker_out),
        ] {
            assert_eq!(
                out.status.code(),
                Some(expected_code),
                "{} [{substrate}]: exit mismatch, stderr={}",
                case.label,
                String::from_utf8_lossy(&out.stderr)
            );
            assert!(
                out.stderr.is_empty(),
                "{} [{substrate}]: unexpected stderr: {}",
                case.label,
                String::from_utf8_lossy(&out.stderr)
            );
            assert_eq!(
                String::from_utf8_lossy(&out.stdout),
                expected_stdout,
                "{} [{substrate}]: JSON diverged from native library",
                case.label
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Test 5: Real pinned upstream Lean v4.36.0 capsules + 5-way checker differential
// ---------------------------------------------------------------------------

fn locate_upstream_lean_bin() -> PathBuf {
    for var in ["FLN_UPSTREAM_LEAN_BIN", "LEAN_TOOLCHAIN_BIN"] {
        if let Ok(explicit) = std::env::var(var) {
            let dir = PathBuf::from(explicit);
            if dir.join("lean").is_file() {
                return dir;
            }
            panic!(
                "{var} set to {} but `lean` binary not found there",
                dir.display()
            );
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let elan_dir = PathBuf::from(home)
            .join(".elan/toolchains")
            .join(format!("leanprover--lean4---{PIN_TAG}"))
            .join("bin");
        if elan_dir.join("lean").is_file() {
            return elan_dir;
        }
    }
    panic!(
        "pinned upstream Lean {PIN_TAG} toolchain not found; set FLN_UPSTREAM_LEAN_BIN \
         to the toolchain bin directory containing `lean`, `leanchecker`, `leanexport`, and `nanoda_bin`"
    );
}

#[test]
#[ignore = "requires pinned upstream Lean v4.36.0 toolchain, prebuilt wasm32-wasip1 fln-wasm-judge.wasm, and node"]
fn upstream_lean_v4_36_0_capsule_family_matches_native_wasm_and_upstream_checkers() {
    let lean_bin = locate_upstream_lean_bin();
    let wasm = locate_wasm32_judge();
    let lean = lean_bin.join("lean");
    let leanchecker = lean_bin.join("leanchecker");
    let leanexport = lean_bin.join("leanexport");
    let nanoda_bin = lean_bin.join("nanoda_bin");

    // Verify exact pinned upstream Lean v4.36.0 version + commit.
    let ver_out = Command::new(&lean)
        .arg("--version")
        .output()
        .expect("run lean --version");
    assert!(ver_out.status.success(), "lean --version failed");
    let ver_str = String::from_utf8_lossy(&ver_out.stdout);
    assert!(
        ver_str.contains(PIN_TAG.trim_start_matches('v')) && ver_str.contains(PIN_COMMIT),
        "expected pinned Lean {PIN_TAG} ({PIN_COMMIT}), got: {ver_str}"
    );

    let work = fresh_scratch_dir("upstream-v4-36-0");
    let src_dir = work.join("src");
    let out_dir = work.join("out");
    std::fs::create_dir_all(&src_dir).expect("create src_dir");
    std::fs::create_dir_all(&out_dir).expect("create out_dir");

    // Real prelude-free Lean v4.36.0 module family (zero Init dependency -> self-contained closed capsules).
    let pure_base_src = r#"prelude

inductive MyNat : Type where
  | zero : MyNat
  | succ : MyNat -> MyNat

inductive MyBool : Type where
  | ff : MyBool
  | tt : MyBool

inductive MyEq.{u} {A : Sort u} (a : A) : A -> Prop where
  | refl : MyEq a a

noncomputable def MyNat.add (a b : MyNat) : MyNat :=
  @MyNat.rec (fun _ => MyNat) a (fun _ ih => MyNat.succ ih) b

noncomputable def MyNat.double (a : MyNat) : MyNat :=
  MyNat.add a a

def MyNat.one : MyNat := MyNat.succ MyNat.zero
def MyNat.two : MyNat := MyNat.succ MyNat.one
def MyNat.three : MyNat := MyNat.succ MyNat.two
def MyNat.four : MyNat := MyNat.succ MyNat.three
def MyNat.six : MyNat := MyNat.succ (MyNat.succ MyNat.four)

noncomputable def polyId.{u} (A : Sort u) (x : A) : A := x
"#;

    let pure_top_src = r#"prelude
import PureBase

theorem add_zero_two : MyEq (MyNat.add MyNat.two MyNat.zero) MyNat.two :=
  MyEq.refl

theorem double_two_eq_four : MyEq (MyNat.double MyNat.two) MyNat.four :=
  MyEq.refl

theorem poly_id_two : MyEq (polyId MyNat MyNat.two) MyNat.two :=
  MyEq.refl
"#;

    let reduction_heavy_src = r#"prelude
import PureBase

noncomputable def MyNat.quad (a : MyNat) : MyNat :=
  MyNat.double (MyNat.double a)

theorem add_three_three_eq_six : MyEq (MyNat.add MyNat.three MyNat.three) MyNat.six :=
  MyEq.refl

theorem quad_one_eq_four : MyEq (MyNat.quad MyNat.one) MyNat.four :=
  MyEq.refl
"#;

    let axiom_std_src = r#"prelude
import PureBase

axiom propext {a b : Prop} : (a -> b) -> (b -> a) -> MyEq a b

theorem uses_propext (P : Prop) : MyEq P P :=
  propext (fun h => h) (fun h => h)
"#;

    let axiom_forbidden_src = r#"prelude
import PureBase

axiom Custom.Oracle : forall (P : Prop), P

theorem oracle_proves_eq : MyEq MyNat.zero MyNat.one :=
  Custom.Oracle (MyEq MyNat.zero MyNat.one)
"#;

    let modules_src = [
        ("PureBase", pure_base_src),
        ("PureTop", pure_top_src),
        ("ReductionHeavy", reduction_heavy_src),
        ("AxiomStd", axiom_std_src),
        ("AxiomForbidden", axiom_forbidden_src),
    ];
    for (name, src) in modules_src {
        let lean_path = src_dir.join(format!("{name}.lean"));
        std::fs::write(&lean_path, src).expect("write .lean source");
        let olean_path = out_dir.join(format!("{name}.olean"));
        let compile = Command::new(&lean)
            .env("LEAN_PATH", &out_dir)
            .arg("-o")
            .arg(&olean_path)
            .arg("-R")
            .arg(&src_dir)
            .arg(&lean_path)
            .output()
            .expect("compile upstream lean");
        assert!(
            compile.status.success(),
            "upstream lean failed on {name}: stdout={}, stderr={}",
            String::from_utf8_lossy(&compile.stdout),
            String::from_utf8_lossy(&compile.stderr)
        );
    }

    // 1. Run independent upstream `leanchecker -v` on the compiled `.olean` modules.
    assert!(
        leanchecker.is_file(),
        "expected upstream leanchecker at {}",
        leanchecker.display()
    );
    let lean_tool_path = match std::env::var_os("PATH") {
        Some(existing) => {
            let mut joined = std::ffi::OsString::from(lean_bin.as_os_str());
            joined.push(":");
            joined.push(existing);
            joined
        }
        None => std::ffi::OsString::from(lean_bin.as_os_str()),
    };
    let lc = Command::new(&leanchecker)
        .env("PATH", &lean_tool_path)
        .env("LEAN_PATH", &out_dir)
        .arg("-v")
        .args([
            "PureBase",
            "PureTop",
            "ReductionHeavy",
            "AxiomStd",
            "AxiomForbidden",
        ])
        .output()
        .expect("run leanchecker");
    assert!(
        lc.status.success(),
        "upstream leanchecker failed: stdout={}, stderr={}",
        String::from_utf8_lossy(&lc.stdout),
        String::from_utf8_lossy(&lc.stderr)
    );

    // 2. Run independent upstream `leanexport` + `nanoda_bin` across both
    //    accept and disallowed-axiom reject cases (comparing exact verdicts
    //    with the offline consumer on the common supported set).
    assert!(leanexport.is_file() && nanoda_bin.is_file());
    let run_nanoda = |target_mod: &str, permitted_axioms: &[&str], tag: &str| -> Output {
        let exp = Command::new(&leanexport)
            .env("PATH", &lean_tool_path)
            .env("LEAN_PATH", &out_dir)
            .arg(target_mod)
            .output()
            .expect("run leanexport");
        assert!(
            exp.status.success(),
            "leanexport {target_mod} failed: {}",
            String::from_utf8_lossy(&exp.stderr)
        );
        let export_file = work.join(format!("{target_mod}-{tag}.ndjson"));
        std::fs::write(&export_file, &exp.stdout).expect("write export");
        let axioms_json: Vec<String> = permitted_axioms
            .iter()
            .map(|a| format!("\"{a}\""))
            .collect();
        let cfg = format!(
            "{{\"export_file_path\":\"{}\",\"use_stdin\":false,\"permitted_axioms\":[{}],\"unpermitted_axiom_hard_error\":true,\"nat_extension\":false,\"string_extension\":false,\"print_success_message\":true}}",
            export_file.display(),
            axioms_json.join(",")
        );
        let cfg_file = work.join(format!("{target_mod}-{tag}.nanoda.json"));
        std::fs::write(&cfg_file, cfg).expect("write nanoda config");
        Command::new(&nanoda_bin)
            .arg(&cfg_file)
            .output()
            .expect("run nanoda_bin")
    };

    for (target_mod, permitted, should_accept, tag) in [
        ("PureTop", &[][..], true, "pure"),
        ("ReductionHeavy", &[][..], true, "pure"),
        ("AxiomStd", &[][..], false, "pure-reject"),
        ("AxiomStd", &["propext"][..], true, "std-accept"),
        (
            "AxiomForbidden",
            &["propext", "Classical.choice", "Quot.sound"][..],
            false,
            "std-reject",
        ),
    ] {
        let nano = run_nanoda(target_mod, permitted, tag);
        assert_eq!(
            nano.status.success(),
            should_accept,
            "nanoda_bin {target_mod} ({tag}) expected success={should_accept}, got stdout={}, stderr={}",
            String::from_utf8_lossy(&nano.stdout),
            String::from_utf8_lossy(&nano.stderr)
        );
    }

    // Load upstream `.olean` bytes.
    let pure_base_bytes = std::fs::read(out_dir.join("PureBase.olean")).expect("read PureBase");
    let pure_top_bytes = std::fs::read(out_dir.join("PureTop.olean")).expect("read PureTop");
    let red_heavy_bytes =
        std::fs::read(out_dir.join("ReductionHeavy.olean")).expect("read ReductionHeavy");
    let ax_std_bytes = std::fs::read(out_dir.join("AxiomStd.olean")).expect("read AxiomStd");
    let ax_forb_bytes =
        std::fs::read(out_dir.join("AxiomForbidden.olean")).expect("read AxiomForbidden");

    // Seal upstream Lean v4.36.0 `.olean` modules into `.flnpack` capsules.
    let pure_top_cap =
        seal_modules(&[("PureBase", &pure_base_bytes), ("PureTop", &pure_top_bytes)]);
    let red_heavy_cap = seal_modules(&[
        ("PureBase", &pure_base_bytes),
        ("ReductionHeavy", &red_heavy_bytes),
    ]);
    let ax_std_cap = seal_modules(&[("PureBase", &pure_base_bytes), ("AxiomStd", &ax_std_bytes)]);
    let ax_forb_cap = seal_modules(&[
        ("PureBase", &pure_base_bytes),
        ("AxiomForbidden", &ax_forb_bytes),
    ]);

    // Also build a FrankenLean-produced capsule alongside upstream Lean capsules.
    let fln_produced_olean = encode_module(&[identity_theorem("FlnProd.id")], &[], 2);
    let fln_produced_cap = seal_modules(&[("FlnProd", &fln_produced_olean)]);

    // 3. Cross-check every upstream-produced capsule across:
    //    - native two-seat `fln::capsule::verify_olean_capsule`
    //    - native `fln_wasm::consumer::judge_flnpack_capsule`
    //    - native `fln-wasm-judge --qualify`
    //    - offline Wasm `fln-wasm-judge.wasm` via `node:wasi` (preopens: {})
    //    - offline Wasm `fln-wasm-judge.wasm` via `browser/worker-parity.cjs`
    let verify_all_substrates = |label: &str,
                                 bytes: &[u8],
                                 policy: &ConsumerPolicy,
                                 cli_args: &[&str]|
     -> OfflineJudgment {
        let lib_j = judge_flnpack_capsule(bytes, policy);
        let expected_json = format!("{}\n", lib_j.to_json());
        let expected_code = i32::from(lib_j.exit_code());

        let native_cli = run_cmd_stdin(&native_judge_path(), cli_args, bytes, None, false);
        let wasi_out = run_wasm_node_wasi(&wasm, cli_args, bytes);
        let worker_out = run_wasm_browser_worker(&wasm, cli_args, bytes);

        for (sub, out) in [
            ("native-cli", &native_cli),
            ("wasm-node-wasi", &wasi_out),
            ("wasm-browser-worker", &worker_out),
        ] {
            assert_eq!(
                out.status.code(),
                Some(expected_code),
                "{label} [{sub}]: exit mismatch, stderr={}",
                String::from_utf8_lossy(&out.stderr)
            );
            assert!(out.stderr.is_empty(), "{label} [{sub}]: unexpected stderr");
            assert_eq!(
                String::from_utf8_lossy(&out.stdout),
                expected_json,
                "{label} [{sub}]: JSON diverged from native library"
            );
        }
        lib_j
    };

    // Pure upstream capsule: accepted by leanchecker, nanoda_bin, K1+fln-checker, native consumer, and Wasm!
    let pure_j = verify_all_substrates(
        "upstream-PureTop",
        &pure_top_cap.bytes,
        &ConsumerPolicy::strict_pure(),
        &["--flnpack", "--qualify"],
    );
    assert_eq!(pure_j.status, JudgmentStatus::Accept);
    assert!(pure_j.effective_axioms.is_empty());
    let dbl_stmt = pure_j
        .statement(&n("double_two_eq_four"))
        .expect("double_two_eq_four statement");
    assert_eq!(dbl_stmt.kind, DeclarationKind::Theorem);
    assert!(dbl_stmt.effective_axioms.is_empty());

    // Confirm two-seat native verifier agrees on roots/digests for upstream Lean capsules.
    let two_seat = match verify_olean_capsule(&pure_top_cap.bytes, default_capsule_limits())
        .expect("verify upstream pure_top")
    {
        Outcome::Complete(CapsuleVerification::Semantic(rep)) => rep,
        other => panic!("expected Semantic report, got {other:?}"),
    };
    assert_eq!(
        pure_j.artifact.recomputed_base_root,
        Some(two_seat.base_logical_root.0)
    );
    assert_eq!(
        pure_j.artifact.recomputed_result_root,
        Some(two_seat.result_logical_root.0)
    );

    // ReductionHeavy upstream capsule: accepted under default budget, Inconclusive(Reduction) under tight budget.
    let red_ok = verify_all_substrates(
        "upstream-ReductionHeavy-ok",
        &red_heavy_cap.bytes,
        &ConsumerPolicy::strict_pure(),
        &["--flnpack", "--qualify"],
    );
    assert_eq!(red_ok.status, JudgmentStatus::Accept);

    let mut tight_red = ConsumerPolicy::strict_pure();
    tight_red.budget.max_reductions = 2;
    let red_inc = verify_all_substrates(
        "upstream-ReductionHeavy-exhausted",
        &red_heavy_cap.bytes,
        &tight_red,
        &["--flnpack", "--qualify", "--max-reductions", "2"],
    );
    assert_never_accepts(&red_inc, "upstream ReductionHeavy max_reductions=2");
    assert_eq!(red_inc.status, JudgmentStatus::Inconclusive);
    assert_eq!(red_inc.budget_exhausted, Some(BudgetKind::Reduction));

    // AxiomStd upstream capsule: rejected under pure policy, accepted under standard Lean axioms.
    let ax_std_rej = verify_all_substrates(
        "upstream-AxiomStd-pure-reject",
        &ax_std_cap.bytes,
        &ConsumerPolicy::strict_pure(),
        &["--flnpack", "--qualify"],
    );
    assert_never_accepts(&ax_std_rej, "upstream AxiomStd under pure policy");
    assert_eq!(
        ax_std_rej.rejection,
        Some(RejectClass::DisallowedAxiom {
            axioms: vec![n("propext")]
        })
    );
    let ax_std_ok = verify_all_substrates(
        "upstream-AxiomStd-standard-accept",
        &ax_std_cap.bytes,
        &ConsumerPolicy::standard_lean(),
        &["--flnpack", "--qualify", "--standard-axioms"],
    );
    assert_eq!(ax_std_ok.status, JudgmentStatus::Accept);
    assert_eq!(ax_std_ok.effective_axioms, vec![n("propext")]);

    // AxiomForbidden upstream capsule: rejected under BOTH pure and standard Lean policies!
    let ax_forb_rej = verify_all_substrates(
        "upstream-AxiomForbidden-reject",
        &ax_forb_cap.bytes,
        &ConsumerPolicy::standard_lean(),
        &["--flnpack", "--qualify", "--standard-axioms"],
    );
    assert_never_accepts(&ax_forb_rej, "upstream Custom.Oracle under standard policy");
    assert_eq!(
        ax_forb_rej.rejection,
        Some(RejectClass::DisallowedAxiom {
            axioms: vec![n("Custom.Oracle")]
        })
    );

    // FrankenLean-produced capsule alongside upstream Lean capsules.
    let fln_j = verify_all_substrates(
        "frankenlean-producer-FlnProd",
        &fln_produced_cap.bytes,
        &ConsumerPolicy::strict_pure(),
        &["--flnpack", "--qualify"],
    );
    assert_eq!(fln_j.status, JudgmentStatus::Accept);

    // 4. Direct mutations on real upstream Lean v4.36.0 capsules (verified across native + Wasm).
    // 4a. Forged statement expectation on `double_two_eq_four`.
    let mut wrong_stmt_policy = ConsumerPolicy::strict_pure();
    wrong_stmt_policy.required_statements.push(
        StatementExpectation::named(n("double_two_eq_four"))
            .with_statement_digest(Digest([0x11; 32])),
    );
    let wrong_hex = format!("double_two_eq_four={}", hex_digest(Digest([0x11; 32])));
    let stmt_rej = verify_all_substrates(
        "upstream-PureTop-wrong-stmt-digest",
        &pure_top_cap.bytes,
        &wrong_stmt_policy,
        &["--flnpack", "--qualify", "--require-statement", &wrong_hex],
    );
    assert_never_accepts(&stmt_rej, "upstream wrong statement digest");
    assert_eq!(
        stmt_rej.rejection,
        Some(RejectClass::StatementMismatch {
            declaration: n("double_two_eq_four")
        })
    );

    // 4b. Forged logical root label wrapped around real upstream `PureBase.olean`.
    let mut bad_root = pure_j.artifact.recomputed_result_root.unwrap();
    bad_root.0[0] ^= 0x55;
    let forged_up_root = single_untrusted_capsule(
        "PureBase",
        &pure_base_bytes,
        pure_j.modules[0].declaration_count,
        pure_j.artifact.recomputed_base_root.unwrap(),
        bad_root,
    );
    let root_rej = verify_all_substrates(
        "upstream-PureBase-forged-root",
        &forged_up_root,
        &ConsumerPolicy::strict_pure(),
        &["--flnpack", "--qualify"],
    );
    assert_never_accepts(&root_rej, "upstream forged root label");
    assert_eq!(root_rej.rejection, Some(RejectClass::RootMismatch));

    // 4c. Mutated `.olean` version byte on real upstream `PureBase.olean`.
    let mut bad_up_ver = pure_base_bytes.clone();
    bad_up_ver[5] = 9;
    let ver_pack = single_untrusted_capsule(
        "PureBase",
        &bad_up_ver,
        pure_j.modules[0].declaration_count,
        pure_j.artifact.recomputed_base_root.unwrap(),
        pure_j.artifact.recomputed_result_root.unwrap(),
    );
    let ver_unsup = verify_all_substrates(
        "upstream-PureBase-mutated-olean-version",
        &ver_pack,
        &ConsumerPolicy::strict_pure(),
        &["--flnpack", "--qualify"],
    );
    assert_never_accepts(&ver_unsup, "upstream mutated olean version");
    assert_eq!(ver_unsup.status, JudgmentStatus::Unsupported);
    assert_eq!(
        ver_unsup.unsupported,
        Some(UnsupportedClass::OleanVersion { seen: 9 })
    );

    // 4d. Time & memory exhaustion on real upstream `PureTop` capsule across native + Wasm.
    let mut t0 = ConsumerPolicy::strict_pure();
    t0.budget.max_time_ms = Some(0);
    let t0_j = verify_all_substrates(
        "upstream-PureTop-time-exhaust",
        &pure_top_cap.bytes,
        &t0,
        &["--flnpack", "--qualify", "--max-time-ms", "0"],
    );
    assert_never_accepts(&t0_j, "upstream time exhaustion");
    assert_eq!(t0_j.budget_exhausted, Some(BudgetKind::Time));

    let mid_mem = (pure_top_cap.bytes.len() as u64) + 128;
    let mid_mem_str = mid_mem.to_string();
    let mut mem_pol = ConsumerPolicy::strict_pure();
    mem_pol.budget.max_memory_bytes = mid_mem;
    let mem_j = verify_all_substrates(
        "upstream-PureTop-memory-exhaust",
        &pure_top_cap.bytes,
        &mem_pol,
        &["--flnpack", "--qualify", "--max-memory-bytes", &mid_mem_str],
    );
    assert_never_accepts(&mem_j, "upstream memory exhaustion");
    assert_eq!(mem_j.budget_exhausted, Some(BudgetKind::Memory));
}
