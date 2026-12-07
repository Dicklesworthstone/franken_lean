#![cfg(test)]

use super::*;
use fln_core::expr::{BinderInfo, FVarId, MVarId};

fn nat_lit(v: u64) -> Expr {
    Expr::lit(Literal::Nat(NatLit::from_u64(v)))
}

fn c(parts: &[&str]) -> Expr {
    Expr::const_(name(parts), Vec::new())
}

fn c_u1(parts: &[&str]) -> Expr {
    Expr::const_(name(parts), vec![level_one()])
}

fn hbin(op: &[&str], ty: &[&str], a: Expr, b: Expr) -> Expr {
    let t = c(ty);
    let (h_inst, inner) = match (op, ty) {
        (["HAdd", "hAdd"], ["Nat"]) => ("instHAdd", c(&["instAddNat"])),
        (["HAdd", "hAdd"], ["Int"]) => ("instHAdd", c(&["Int", "instAdd"])),
        (["HAdd", "hAdd"], ["Rat"]) => ("instHAdd", c(&["Rat", "instAdd"])),
        (["HSub", "hSub"], ["Nat"]) => ("instHSub", c(&["instSubNat"])),
        (["HSub", "hSub"], ["Int"]) => ("instHSub", c(&["Int", "instSub"])),
        (["HSub", "hSub"], ["Rat"]) => ("instHSub", c(&["Rat", "instSub"])),
        (["HMul", "hMul"], ["Nat"]) => ("instHMul", c(&["instMulNat"])),
        (["HMul", "hMul"], ["Int"]) => ("instHMul", c(&["Int", "instMul"])),
        (["HMul", "hMul"], ["Rat"]) => ("instHMul", c(&["Rat", "instMul"])),
        (["HDiv", "hDiv"], ["Nat"]) => ("instHDiv", c(&["Nat", "instDiv"])),
        (["HDiv", "hDiv"], ["Int"]) => ("instHDiv", c(&["Int", "instDiv"])),
        (["HDiv", "hDiv"], ["Rat"]) => ("instHDiv", c(&["Rat", "instDiv"])),
        (["HMod", "hMod"], ["Nat"]) => ("instHMod", c(&["Nat", "instMod"])),
        (["HMod", "hMod"], ["Int"]) => ("instHMod", c(&["Int", "instMod"])),
        other => panic!("unsupported canonical hbin helper combo: {other:?}"),
    };
    let inst = app2(
        Expr::const_(name(&[h_inst]), vec![Level::zero()]),
        t.clone(),
        inner,
    );
    app(
        app(
            app(
                app(
                    app(
                        app(
                            Expr::const_(
                                name(op),
                                vec![Level::zero(), Level::zero(), Level::zero()],
                            ),
                            t.clone(),
                        ),
                        t.clone(),
                    ),
                    t,
                ),
                inst,
            ),
            a,
        ),
        b,
    )
}

fn of_nat(ty: &[&str], n: u64) -> Expr {
    let inst_head = match ty {
        ["Nat"] => c(&["instOfNatNat"]),
        ["Int"] => c(&["instOfNat"]),
        ["Rat"] => c(&["Rat", "instOfNat"]),
        other => panic!("unsupported canonical of_nat domain: {other:?}"),
    };
    app3(
        Expr::const_(name(&["OfNat", "ofNat"]), vec![Level::zero()]),
        c(ty),
        nat_lit(n),
        app(inst_head, nat_lit(n)),
    )
}

fn eq_expr(ty: &[&str], a: Expr, b: Expr) -> Expr {
    app3(c_u1(&["Eq"]), c(ty), a, b)
}

fn ne_expr(ty: &[&str], a: Expr, b: Expr) -> Expr {
    app3(c_u1(&["Ne"]), c(ty), a, b)
}

fn rel4(op: &[&str], ty: &[&str], a: Expr, b: Expr) -> Expr {
    let inst = match (op, ty) {
        (["LE", "le"] | ["GE", "ge"], ["Nat"]) => c(&["instLENat"]),
        (["LE", "le"] | ["GE", "ge"], ["Int"]) => c(&["Int", "instLEInt"]),
        (["LE", "le"] | ["GE", "ge"], ["Rat"]) => c(&["Rat", "instLE"]),
        (["LT", "lt"] | ["GT", "gt"], ["Nat"]) => c(&["instLTNat"]),
        (["LT", "lt"] | ["GT", "gt"], ["Int"]) => c(&["Int", "instLTInt"]),
        (["LT", "lt"] | ["GT", "gt"], ["Rat"]) => c(&["Rat", "instLT"]),
        (["Dvd", "dvd"], ["Nat"]) => c(&["Nat", "instDvd"]),
        (["Dvd", "dvd"], ["Int"]) => c(&["Int", "instDvd"]),
        other => panic!("unsupported canonical rel4 helper combo: {other:?}"),
    };
    app(
        app(
            app2(Expr::const_(name(op), vec![Level::zero()]), c(ty), inst),
            a,
        ),
        b,
    )
}

fn expect_normalized(expr: &Expr) -> NormNumReport {
    match evaluate(expr, NormNumLimits::default()) {
        NormNumEvalOutcome::Normalized(report) => {
            let replayed =
                check_certificate(&report.input, &report.certificate, NormNumLimits::default())
                    .expect("produced certificate must replay cleanly");
            assert_eq!(replayed, report.value);
            let encoded = encode_certificate(&report.certificate, NormNumLimits::default())
                .expect("canonical certificate encodes");
            let decoded = decode_certificate(&encoded, NormNumLimits::default())
                .expect("canonical certificate decodes");
            assert_eq!(decoded, report.certificate);
            let replayed_decoded =
                check_certificate(&report.input, &decoded, NormNumLimits::default())
                    .expect("decoded certificate replays identically");
            assert_eq!(replayed_decoded, report.value);
            *report
        }
        other => panic!("expected Normalized, got {other:?}"),
    }
}

#[test]
fn nat_int_rat_and_relation_happy_paths_and_edge_semantics() {
    // Nat: (6 * 7 + 1) - 100 = 0 (truncated sub), 5 / 0 = 0, 5 % 0 = 5, 0^0 = 1, gcd(48, 18) = 6
    let e = app2(
        c(&["Nat", "add"]),
        app2(c(&["Nat", "mul"]), nat_lit(6), nat_lit(7)),
        nat_lit(1),
    );
    let r = expect_normalized(&e);
    assert_eq!(r.value, NormNumValue::Nat(BigNat::from_u64(43)));
    assert!(r.proof.is_some());

    let trunc = app2(c(&["Nat", "sub"]), nat_lit(3), nat_lit(100));
    assert_eq!(
        expect_normalized(&trunc).value,
        NormNumValue::Nat(BigNat::zero())
    );
    assert_eq!(
        expect_normalized(&app2(c(&["Nat", "div"]), nat_lit(5), nat_lit(0))).value,
        NormNumValue::Nat(BigNat::zero())
    );
    assert_eq!(
        expect_normalized(&app2(c(&["Nat", "mod"]), nat_lit(5), nat_lit(0))).value,
        NormNumValue::Nat(BigNat::from_u64(5))
    );
    assert_eq!(
        expect_normalized(&app2(c(&["Nat", "pow"]), nat_lit(0), nat_lit(0))).value,
        NormNumValue::Nat(BigNat::from_u64(1))
    );
    assert_eq!(
        expect_normalized(&app2(c(&["Nat", "gcd"]), nat_lit(48), nat_lit(18))).value,
        NormNumValue::Nat(BigNat::from_u64(6))
    );

    // Int: verify ALL three Lean 4 division modes against pinned Lean v4.32.0 probe values!
    let neg7 = app(c(&["Int", "negSucc"]), nat_lit(6)); // -7
    let pos3 = app(c(&["Int", "ofNat"]), nat_lit(3)); // +3
    let neg3 = app(c(&["Int", "negSucc"]), nat_lit(2)); // -3
    let pos7 = app(c(&["Int", "ofNat"]), nat_lit(7)); // +7

    // HDiv/HMod on Int = ediv/emod
    assert_eq!(
        expect_normalized(&hbin(
            &["HDiv", "hDiv"],
            &["Int"],
            neg7.clone(),
            pos3.clone()
        ))
        .value,
        NormNumValue::Int(BigInt::from_i64(-3))
    );
    assert_eq!(
        expect_normalized(&hbin(
            &["HMod", "hMod"],
            &["Int"],
            neg7.clone(),
            pos3.clone()
        ))
        .value,
        NormNumValue::Int(BigInt::from_i64(2))
    );
    assert_eq!(
        expect_normalized(&app2(c(&["Int", "ediv"]), pos7.clone(), neg3.clone())).value,
        NormNumValue::Int(BigInt::from_i64(-2))
    );
    assert_eq!(
        expect_normalized(&app2(c(&["Int", "emod"]), pos7.clone(), neg3.clone())).value,
        NormNumValue::Int(BigInt::from_i64(1))
    );
    assert_eq!(
        expect_normalized(&app2(c(&["Int", "ediv"]), neg7.clone(), neg3.clone())).value,
        NormNumValue::Int(BigInt::from_i64(3))
    );
    assert_eq!(
        expect_normalized(&app2(c(&["Int", "emod"]), neg7.clone(), neg3.clone())).value,
        NormNumValue::Int(BigInt::from_i64(2))
    );

    // tdiv / tmod
    assert_eq!(
        expect_normalized(&app2(c(&["Int", "tdiv"]), neg7.clone(), pos3.clone())).value,
        NormNumValue::Int(BigInt::from_i64(-2))
    );
    assert_eq!(
        expect_normalized(&app2(c(&["Int", "tmod"]), neg7.clone(), pos3.clone())).value,
        NormNumValue::Int(BigInt::from_i64(-1))
    );

    // fdiv / fmod
    assert_eq!(
        expect_normalized(&app2(c(&["Int", "fdiv"]), pos7.clone(), neg3.clone())).value,
        NormNumValue::Int(BigInt::from_i64(-3))
    );
    assert_eq!(
        expect_normalized(&app2(c(&["Int", "fmod"]), pos7.clone(), neg3.clone())).value,
        NormNumValue::Int(BigInt::from_i64(-2))
    );
    assert_eq!(
        expect_normalized(&app2(c(&["Int", "fdiv"]), neg7.clone(), neg3.clone())).value,
        NormNumValue::Int(BigInt::from_i64(2))
    );
    assert_eq!(
        expect_normalized(&app2(c(&["Int", "fmod"]), neg7.clone(), neg3.clone())).value,
        NormNumValue::Int(BigInt::from_i64(-1))
    );

    // Rat: exact reduction, div-by-zero, negative powers
    let two_thirds = app2(
        c(&["Rat", "divInt"]),
        app(c(&["Int", "ofNat"]), nat_lit(6)),
        app(c(&["Int", "ofNat"]), nat_lit(9)),
    );
    let r23 = expect_normalized(&two_thirds);
    assert_eq!(
        r23.value,
        NormNumValue::Rat(
            BigRat::from_canonical(BigInt::from_i64(2), BigNat::from_u64(3)).unwrap()
        )
    );
    let r_zpow = app2(
        c(&["Rat", "zpow"]),
        app(c(&["Rat", "neg"]), two_thirds.clone()),
        neg3.clone(),
    );
    assert_eq!(
        expect_normalized(&r_zpow).value,
        NormNumValue::Rat(
            BigRat::from_canonical(BigInt::from_i64(-27), BigNat::from_u64(8)).unwrap()
        )
    );
    let r_div0 = app2(c(&["Rat", "div"]), two_thirds, of_nat(&["Rat"], 0));
    assert_eq!(
        expect_normalized(&r_div0).value,
        NormNumValue::Rat(BigRat::zero())
    );

    // Arbitrary precision beyond u128: 2^200 + 2^200 == 2^201
    let pow200 = app2(c(&["Nat", "pow"]), nat_lit(2), nat_lit(200));
    let pow201 = app2(c(&["Nat", "pow"]), nat_lit(2), nat_lit(201));
    let big_eq = eq_expr(
        &["Nat"],
        app2(c(&["Nat", "add"]), pow200.clone(), pow200),
        pow201,
    );
    let big_rep = expect_normalized(&big_eq);
    assert_eq!(big_rep.value, NormNumValue::Prop(true));
    assert!(big_rep.proof.is_some());

    // Relations: LE, LT, GE, GT, Ne, Dvd, Not
    assert_eq!(
        expect_normalized(&rel4(&["GE", "ge"], &["Nat"], nat_lit(10), nat_lit(3))).value,
        NormNumValue::Prop(true)
    );
    assert_eq!(
        expect_normalized(&rel4(&["GT", "gt"], &["Int"], pos3.clone(), neg7.clone())).value,
        NormNumValue::Prop(true)
    );
    assert_eq!(
        expect_normalized(&ne_expr(&["Nat"], nat_lit(7), nat_lit(8))).value,
        NormNumValue::Prop(true)
    );
    assert_eq!(
        expect_normalized(&rel4(&["Dvd", "dvd"], &["Nat"], nat_lit(6), nat_lit(42))).value,
        NormNumValue::Prop(true)
    );
    assert_eq!(
        expect_normalized(&rel4(&["Dvd", "dvd"], &["Nat"], nat_lit(0), nat_lit(5))).value,
        NormNumValue::Prop(false)
    );
    assert_eq!(
        expect_normalized(&app(c(&["Not"]), eq_expr(&["Nat"], nat_lit(2), nat_lit(3)))).value,
        NormNumValue::Prop(true)
    );

    // Nested Not and Not (Ne ...) must synthesize Init.Prelude proof terms.
    let double_not = app(
        c(&["Not"]),
        app(c(&["Not"]), eq_expr(&["Nat"], nat_lit(2), nat_lit(2))),
    );
    let double_not_rep = expect_normalized(&double_not);
    assert_eq!(double_not_rep.value, NormNumValue::Prop(true));
    assert!(double_not_rep.proof.is_some());

    let not_ne = app(c(&["Not"]), ne_expr(&["Nat"], nat_lit(7), nat_lit(7)));
    let not_ne_rep = expect_normalized(&not_ne);
    assert_eq!(not_ne_rep.value, NormNumValue::Prop(true));
    assert!(not_ne_rep.proof.is_some());

    let not_ge = app(
        c(&["Not"]),
        rel4(&["GE", "ge"], &["Nat"], nat_lit(3), nat_lit(10)),
    );
    let not_ge_rep = expect_normalized(&not_ge);
    assert_eq!(not_ge_rep.value, NormNumValue::Prop(true));
    assert!(not_ge_rep.proof.is_some());
}

#[test]
fn arithmetic_refusal_matrix_declines_every_unsupported_family() {
    let limits = NormNumLimits::default();
    let cases: &[(&str, Expr, NormNumRefusal)] = &[
        (
            "fvar",
            Expr::fvar(FVarId(name(&["x"]))),
            NormNumRefusal::NonGroundTerm,
        ),
        (
            "mvar",
            Expr::mvar(MVarId(name(&["m"]))),
            NormNumRefusal::NonGroundTerm,
        ),
        (
            "bvar",
            Expr::bvar(0).expect("bvar 0"),
            NormNumRefusal::NonGroundTerm,
        ),
        (
            "string_lit",
            Expr::lit(Literal::Str("42".to_owned())),
            NormNumRefusal::NonNumericSyntax,
        ),
        (
            "lambda",
            Expr::lam(
                name(&["x"]),
                c(&["Nat"]),
                Expr::bvar(0).expect("bvar 0"),
                BinderInfo::Default,
            ),
            NormNumRefusal::NonNumericSyntax,
        ),
        (
            "unknown_const",
            c(&["Float", "sin"]),
            NormNumRefusal::UnsupportedConstant(name(&["Float", "sin"])),
        ),
        (
            "bad_arity",
            app(c(&["Nat", "add"]), nat_lit(1)),
            NormNumRefusal::UnsupportedArity {
                head: name(&["Nat", "add"]),
                arity: 1,
            },
        ),
        (
            "mixed_domain_hadd",
            app(
                app(
                    app(
                        app(
                            app(app(c(&["HAdd", "hAdd"]), c(&["Nat"])), c(&["Int"])),
                            c(&["Int"]),
                        ),
                        c(&["inst"]),
                    ),
                    nat_lit(1),
                ),
                of_nat(&["Int"], 2),
            ),
            NormNumRefusal::UnsupportedDomain(name(&["HAdd", "hAdd"])),
        ),
        (
            "int_negative_exponent_domain",
            app(
                app(
                    app(
                        app(
                            app(app(c(&["HPow", "hPow"]), c(&["Int"])), c(&["Int"])),
                            c(&["Int"]),
                        ),
                        c(&["inst"]),
                    ),
                    of_nat(&["Int"], 2),
                ),
                app(c(&["Int", "negSucc"]), nat_lit(0)),
            ),
            NormNumRefusal::UnsupportedExponentDomain,
        ),
        (
            "spoofed_hadd_instance",
            app(
                app(
                    app(
                        app(
                            app(app(c(&["HAdd", "hAdd"]), c(&["Nat"])), c(&["Nat"])),
                            c(&["Nat"]),
                        ),
                        c(&["Evil", "instHAddNat"]),
                    ),
                    nat_lit(2),
                ),
                nat_lit(3),
            ),
            NormNumRefusal::UnsupportedInstance(name(&["HAdd", "hAdd"])),
        ),
        (
            "mismatched_of_nat_instance_literal",
            app3(
                c(&["OfNat", "ofNat"]),
                c(&["Nat"]),
                nat_lit(5),
                app(c(&["instOfNatNat"]), nat_lit(6)),
            ),
            NormNumRefusal::UnsupportedInstance(name(&["OfNat", "ofNat"])),
        ),
        (
            "spoofed_neg_instance",
            app3(
                c(&["Neg", "neg"]),
                c(&["Int"]),
                c(&["Evil", "instNeg"]),
                app(c(&["Int", "ofNat"]), nat_lit(3)),
            ),
            NormNumRefusal::UnsupportedInstance(name(&["Neg", "neg"])),
        ),
        (
            "spoofed_hpow_instance",
            app(
                app(
                    app(
                        app(
                            app(app(c(&["HPow", "hPow"]), c(&["Nat"])), c(&["Nat"])),
                            c(&["Nat"]),
                        ),
                        c(&["Evil", "instHPow"]),
                    ),
                    nat_lit(2),
                ),
                nat_lit(3),
            ),
            NormNumRefusal::UnsupportedInstance(name(&["HPow", "hPow"])),
        ),
        (
            "spoofed_beq_instance",
            app(
                app(
                    app2(c(&["BEq", "beq"]), c(&["Bool"]), c(&["Evil", "instBEq"])),
                    c(&["Bool", "true"]),
                ),
                c(&["Bool", "false"]),
            ),
            NormNumRefusal::UnsupportedInstance(name(&["BEq", "beq"])),
        ),
        (
            "spoofed_le_instance",
            app(
                app(
                    app2(c(&["LE", "le"]), c(&["Nat"]), c(&["Evil", "instLE"])),
                    nat_lit(1),
                ),
                nat_lit(2),
            ),
            NormNumRefusal::UnsupportedInstance(name(&["LE", "le"])),
        ),
        (
            "spoofed_dvd_instance",
            app(
                app(
                    app2(c(&["Dvd", "dvd"]), c(&["Nat"]), c(&["Evil", "instDvd"])),
                    nat_lit(2),
                ),
                nat_lit(4),
            ),
            NormNumRefusal::UnsupportedInstance(name(&["Dvd", "dvd"])),
        ),
    ];

    for (label, expr, expected) in cases {
        let got = evaluate(expr, limits);
        assert_eq!(
            got,
            NormNumEvalOutcome::Unsupported(expected.clone()),
            "refusal matrix case {label}"
        );
    }
}

#[test]
fn norm_num_certificate_model_kills_all_tampering_and_framing_mutants() {
    let limits = NormNumLimits::default();
    let expr = app2(
        c(&["Rat", "add"]),
        app2(
            c(&["Rat", "divInt"]),
            app(c(&["Int", "ofNat"]), nat_lit(1)),
            app(c(&["Int", "ofNat"]), nat_lit(2)),
        ),
        app2(
            c(&["Rat", "divInt"]),
            app(c(&["Int", "ofNat"]), nat_lit(1)),
            app(c(&["Int", "ofNat"]), nat_lit(3)),
        ),
    );
    let report = expect_normalized(&expr);
    let base_cert = report.certificate.clone();
    let base_bytes = encode_certificate(&base_cert, limits).unwrap();

    // Mutant 1: drifted version in struct + encoded bytes
    let mut bad_ver = base_cert.clone();
    bad_ver.version = NORM_NUM_CERTIFICATE_VERSION + 1;
    assert_eq!(
        check_certificate(&report.input, &bad_ver, limits),
        Err(NormNumCertificateError::UnsupportedVersion(
            NORM_NUM_CERTIFICATE_VERSION + 1
        ))
    );
    assert_eq!(
        encode_certificate(&bad_ver, limits),
        Err(NormNumCertificateError::UnsupportedVersion(
            NORM_NUM_CERTIFICATE_VERSION + 1
        ))
    );
    let mut bad_ver_bytes = base_bytes.clone();
    bad_ver_bytes[8..12].copy_from_slice(&99u32.to_le_bytes());
    assert_eq!(
        decode_certificate(&bad_ver_bytes, limits),
        Err(NormNumCertificateError::UnsupportedVersion(99))
    );

    // Mutant 2: wrong input binding (valid cert for 1/2 + 1/3 presented for 1/2 + 1/4)
    let other_input = NormNumTerm::NatLit(BigNat::from_u64(5));
    assert_eq!(
        check_certificate(&other_input, &base_cert, limits),
        Err(NormNumCertificateError::InputMismatch)
    );

    // Mutant 3: tampered arithmetic result on conclusion step
    let mut bad_arith = base_cert.clone();
    if let Some(NormNumStep::Binary { result, .. }) = bad_arith.steps.last_mut() {
        *result = NormNumValue::Rat(BigRat::one());
    }
    assert!(matches!(
        check_certificate(&report.input, &bad_arith, limits),
        Err(NormNumCertificateError::ArithmeticMismatch { .. })
    ));

    // Mutant 4: non-canonical unreduced rational (2/4) injected into step
    let mut unreduced = base_cert.clone();
    if let Some(NormNumStep::Binary { result, .. }) = unreduced.steps.last_mut() {
        *result = NormNumValue::Rat(BigRat::from_unchecked_for_test(
            BigInt::from_i64(2),
            BigNat::from_u64(4),
        ));
    }
    assert!(matches!(
        check_certificate(&report.input, &unreduced, limits),
        Err(NormNumCertificateError::NonCanonicalRational { .. })
    ));

    // Mutant 5: zero denominator injected into step
    let mut zero_den = base_cert.clone();
    if let Some(NormNumStep::Binary { result, .. }) = zero_den.steps.last_mut() {
        *result = NormNumValue::Rat(BigRat::from_unchecked_for_test(
            BigInt::from_i64(1),
            BigNat::zero(),
        ));
    }
    assert!(matches!(
        check_certificate(&report.input, &zero_den, limits),
        Err(NormNumCertificateError::NonCanonicalRational { .. })
    ));

    // Mutant 6: forward/self parent reference
    let mut bad_parent = base_cert.clone();
    if let Some(NormNumStep::Binary { lhs, .. }) = bad_parent.steps.last_mut() {
        *lhs = bad_parent.conclusion;
    }
    assert!(matches!(
        check_certificate(&report.input, &bad_parent, limits),
        Err(NormNumCertificateError::Parent { .. })
    ));

    // Mutant 7: wrong conclusion index
    let mut bad_conc = base_cert.clone();
    bad_conc.conclusion = 0;
    assert_eq!(
        check_certificate(&report.input, &bad_conc, limits),
        Err(NormNumCertificateError::Conclusion)
    );

    // Mutant 8: codec framing — bad magic, truncation, trailing byte, negative zero, noncanonical zero limb
    let mut bad_magic = base_bytes.clone();
    bad_magic[0] ^= 0xff;
    assert_eq!(
        decode_certificate(&bad_magic, limits),
        Err(NormNumCertificateError::Encoding("certificate magic"))
    );
    assert_eq!(
        decode_certificate(&base_bytes[..base_bytes.len() - 1], limits),
        Err(NormNumCertificateError::Encoding("truncated"))
    );
    let mut trailing = base_bytes.clone();
    trailing.push(0);
    assert_eq!(
        decode_certificate(&trailing, limits),
        Err(NormNumCertificateError::Encoding("trailing bytes"))
    );

    // Synthesize raw bytes with negative zero in root_input IntLit (magic + v1 + tag=1 + neg=1 + len=0)
    let mut neg_zero = Vec::new();
    neg_zero.extend_from_slice(b"FLNNORMN");
    neg_zero.extend_from_slice(&1u32.to_le_bytes());
    neg_zero.push(1); // IntLit term
    neg_zero.push(1); // negative = true
    neg_zero.extend_from_slice(&0u32.to_le_bytes()); // magnitude = 0 limbs
    assert_eq!(
        decode_certificate(&neg_zero, limits),
        Err(NormNumCertificateError::Encoding("negative zero"))
    );

    // Synthesize raw bytes with trailing zero limb in NatLit
    let mut bad_limb = Vec::new();
    bad_limb.extend_from_slice(b"FLNNORMN");
    bad_limb.extend_from_slice(&1u32.to_le_bytes());
    bad_limb.push(0); // NatLit term
    bad_limb.extend_from_slice(&1u32.to_le_bytes()); // 1 limb
    bad_limb.extend_from_slice(&0u64.to_le_bytes()); // limb = 0 (noncanonical!)
    assert_eq!(
        decode_certificate(&bad_limb, limits),
        Err(NormNumCertificateError::Encoding("noncanonical zero limb"))
    );

    // Synthesize raw bytes with unreduced RatLit (2/4)
    let mut bad_rat = Vec::new();
    bad_rat.extend_from_slice(b"FLNNORMN");
    bad_rat.extend_from_slice(&1u32.to_le_bytes());
    bad_rat.push(2); // RatLit term
    bad_rat.push(0); // positive
    bad_rat.extend_from_slice(&1u32.to_le_bytes());
    bad_rat.extend_from_slice(&2u64.to_le_bytes()); // num = 2
    bad_rat.extend_from_slice(&1u32.to_le_bytes());
    bad_rat.extend_from_slice(&4u64.to_le_bytes()); // den = 4
    assert_eq!(
        decode_certificate(&bad_rat, limits),
        Err(NormNumCertificateError::Encoding(
            "unreduced rational fraction"
        ))
    );

    // Bogus huge limb_count on a tiny truncated buffer must fail as truncated before allocation/charge.
    let mut huge_limbs = Vec::new();
    huge_limbs.extend_from_slice(b"FLNNORMN");
    huge_limbs.extend_from_slice(&1u32.to_le_bytes());
    huge_limbs.push(0); // NatLit term
    huge_limbs.extend_from_slice(&1_000_000u32.to_le_bytes());
    assert_eq!(
        decode_certificate(&huge_limbs, limits),
        Err(NormNumCertificateError::Encoding("truncated"))
    );

    // Bogus huge step_count on a tiny truncated buffer must fail as truncated before reserving steps.
    let mut huge_steps = Vec::new();
    huge_steps.extend_from_slice(b"FLNNORMN");
    huge_steps.extend_from_slice(&1u32.to_le_bytes());
    huge_steps.push(3); // BoolLit term
    huge_steps.push(1); // true
    huge_steps.extend_from_slice(&65_000u32.to_le_bytes());
    assert_eq!(
        decode_certificate(&huge_steps, limits),
        Err(NormNumCertificateError::Encoding("truncated"))
    );
}

#[test]
fn adversarial_exponent_bomb_and_cancellation_yield_typed_inconclusive_and_recover() {
    let limits = NormNumLimits::default();

    // 2 ^ (2 ^ 30) would require 128 MiB if expanded; pre-flight limb cap stops it immediately!
    let bomb = app2(
        c(&["Nat", "pow"]),
        nat_lit(2),
        app2(c(&["Nat", "pow"]), nat_lit(2), nat_lit(30)),
    );
    let outcome = evaluate(&bomb, limits);
    assert!(
        matches!(
            outcome,
            NormNumEvalOutcome::Inconclusive(NormNumInconclusive::ResourceLimit {
                resource: NormNumResource::Limbs,
                ..
            })
        ),
        "exponential bomb must hit Limbs limit before allocation, got {outcome:?}"
    );
    assert_eq!(normalize(&bomb, limits), NormNumOutcome::Inconclusive);

    // Cooperative cancellation returns Inconclusive::Cancelled and leaves subsequent calls clean.
    let expr = app2(c(&["Nat", "add"]), nat_lit(10), nat_lit(20));
    let mut calls = 0usize;
    let cancelled = evaluate_with_cancel(&expr, limits, &mut || {
        calls += 1;
        calls >= 2
    });
    assert_eq!(
        cancelled,
        NormNumEvalOutcome::Inconclusive(NormNumInconclusive::Cancelled)
    );
    // Clean recovery on the exact same expression:
    let recovered = expect_normalized(&expr);
    assert_eq!(recovered.value, NormNumValue::Nat(BigNat::from_u64(30)));

    // Certificate checker cancellation also yields Inconclusive::Cancelled.
    let mut check_calls = 0usize;
    let check_cancelled = check_certificate_with_cancel(
        &recovered.input,
        &recovered.certificate,
        limits,
        &mut || {
            check_calls += 1;
            check_calls >= 2
        },
    );
    assert_eq!(
        check_cancelled,
        Err(NormNumCertificateError::Inconclusive(
            NormNumInconclusive::Cancelled
        ))
    );
}

/// Independent small-width reference evaluator (using native `i128` arithmetic,
/// sharing ZERO code with `fln-bignum` or `norm_num::eval_*`) to cross-check
/// 500 deterministic generated expressions (bead `fln-7kv` review amendment).
fn independent_i128_eval_int_ediv(a: i128, b: i128) -> (i128, i128) {
    if b == 0 {
        return (0, a);
    }
    let q0 = a / b;
    let r0 = a % b;
    if r0 >= 0 {
        (q0, r0)
    } else if b > 0 {
        (q0 - 1, r0 + b)
    } else {
        (q0 + 1, r0 - b)
    }
}

fn independent_i128_eval_int_fdiv(a: i128, b: i128) -> (i128, i128) {
    if b == 0 {
        return (0, a);
    }
    let q0 = a / b;
    let r0 = a % b;
    if r0 != 0 && ((a < 0) ^ (b < 0)) {
        (q0 - 1, r0 + b)
    } else {
        (q0, r0)
    }
}

#[test]
fn independent_model_crosschecks_500_generated_int_and_nat_identities() {
    let mut seed: u64 = 0x517c_c1b7_2722_0a95;
    let mut next_u64 = || -> u64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    for _ in 0..500 {
        let a = (next_u64() as i64 % 50) as i128;
        let b = (next_u64() as i64 % 19) as i128;
        let a_term = NormNumTerm::IntLit(BigInt::from_i64(a as i64));
        let b_term = NormNumTerm::IntLit(BigInt::from_i64(b as i64));

        let (eq, er) = independent_i128_eval_int_ediv(a, b);
        let (fq, fr) = independent_i128_eval_int_fdiv(a, b);
        let (tq, tr) = if b == 0 { (0, a) } else { (a / b, a % b) };

        for (op, expected) in [
            (NormNumBinaryOp::IntEdiv, eq),
            (NormNumBinaryOp::IntEmod, er),
            (NormNumBinaryOp::IntFdiv, fq),
            (NormNumBinaryOp::IntFmod, fr),
            (NormNumBinaryOp::IntTdiv, tq),
            (NormNumBinaryOp::IntTmod, tr),
            (NormNumBinaryOp::IntAdd, a + b),
            (NormNumBinaryOp::IntSub, a - b),
            (NormNumBinaryOp::IntMul, a * b),
        ] {
            let term = NormNumTerm::Binary {
                op,
                lhs: Box::new(a_term.clone()),
                rhs: Box::new(b_term.clone()),
            };
            let NormNumEvalOutcome::Normalized(report) =
                evaluate_term(&term, NormNumLimits::default())
            else {
                panic!("expected Normalized for {op:?}({a}, {b})");
            };
            assert_eq!(
                report.value,
                NormNumValue::Int(BigInt::from_i128(expected)),
                "mismatch on {op:?}({a}, {b})"
            );
            assert_eq!(
                check_certificate(&report.input, &report.certificate, NormNumLimits::default()),
                Ok(report.value)
            );
        }
    }
}

#[test]
fn deterministic_across_1_8_32_threads() {
    let exprs: Vec<Expr> = (0u64..64)
        .map(|i| {
            let lhs = app2(
                c(&["Nat", "add"]),
                app2(c(&["Nat", "mul"]), nat_lit(i + 3), nat_lit(i + 7)),
                app2(c(&["Nat", "pow"]), nat_lit(2), nat_lit(i % 20)),
            );
            let rhs = app2(c(&["Nat", "gcd"]), nat_lit(i * 12 + 6), nat_lit(i * 8 + 4));
            app2(c(&["Nat", "add"]), lhs, rhs)
        })
        .collect();

    let run_with_threads = |threads: usize| -> Vec<Vec<u8>> {
        let mut results = vec![Vec::new(); exprs.len()];
        let chunk = exprs.len().div_ceil(threads);
        std::thread::scope(|s| {
            let mut handles = Vec::new();
            for (t, slice) in exprs.chunks(chunk).enumerate() {
                handles.push(s.spawn(move || {
                    let mut local = Vec::with_capacity(slice.len());
                    for e in slice {
                        let rep = expect_normalized(e);
                        let bytes = encode_certificate(&rep.certificate, NormNumLimits::default())
                            .expect("encode");
                        local.push(bytes);
                    }
                    (t * chunk, local)
                }));
            }
            for h in handles {
                let (offset, local) = h.join().expect("worker join");
                for (j, bytes) in local.into_iter().enumerate() {
                    results[offset + j] = bytes;
                }
            }
        });
        results
    };

    let r1 = run_with_threads(1);
    let r8 = run_with_threads(8);
    let r32 = run_with_threads(32);
    assert_eq!(r1, r8);
    assert_eq!(r1, r32);
}

#[test]
fn term_to_expr_round_trips_every_operator_through_parse_and_evaluate() {
    let n2 = NormNumTerm::NatLit(BigNat::from_u64(2));
    let n5 = NormNumTerm::NatLit(BigNat::from_u64(5));
    let i_neg7 = NormNumTerm::IntLit(BigInt::from_i64(-7));
    let i_pos3 = NormNumTerm::IntLit(BigInt::from_i64(3));
    let r_half = NormNumTerm::RatLit(
        BigRat::from_canonical(BigInt::from_i64(1), BigNat::from_u64(2)).unwrap(),
    );
    let r_neg3 = NormNumTerm::RatLit(
        BigRat::from_canonical(BigInt::from_i64(-3), BigNat::from_u64(2)).unwrap(),
    );
    let bt = NormNumTerm::BoolLit(true);
    let bf = NormNumTerm::BoolLit(false);

    let eq_prop = NormNumTerm::Rel {
        op: NormNumRelOp::NatEq,
        lhs: Box::new(n2.clone()),
        rhs: Box::new(n5.clone()),
    };

    let all_terms: Vec<NormNumTerm> = vec![
        // All 10 unary ops
        NormNumTerm::Unary {
            op: NormNumUnaryOp::NatSucc,
            arg: Box::new(n5.clone()),
        },
        NormNumTerm::Unary {
            op: NormNumUnaryOp::IntOfNat,
            arg: Box::new(n5.clone()),
        },
        NormNumTerm::Unary {
            op: NormNumUnaryOp::IntNegSucc,
            arg: Box::new(n5.clone()),
        },
        NormNumTerm::Unary {
            op: NormNumUnaryOp::IntNeg,
            arg: Box::new(i_neg7.clone()),
        },
        NormNumTerm::Unary {
            op: NormNumUnaryOp::IntNatAbs,
            arg: Box::new(i_neg7.clone()),
        },
        NormNumTerm::Unary {
            op: NormNumUnaryOp::RatOfInt,
            arg: Box::new(i_neg7.clone()),
        },
        NormNumTerm::Unary {
            op: NormNumUnaryOp::RatNeg,
            arg: Box::new(r_half.clone()),
        },
        NormNumTerm::Unary {
            op: NormNumUnaryOp::RatInv,
            arg: Box::new(r_neg3.clone()),
        },
        NormNumTerm::Unary {
            op: NormNumUnaryOp::BoolNot,
            arg: Box::new(bt.clone()),
        },
        NormNumTerm::Unary {
            op: NormNumUnaryOp::PropNot,
            arg: Box::new(eq_prop),
        },
        // All 34 binary ops
        NormNumTerm::Binary {
            op: NormNumBinaryOp::NatAdd,
            lhs: Box::new(n5.clone()),
            rhs: Box::new(n2.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::NatSub,
            lhs: Box::new(n5.clone()),
            rhs: Box::new(n2.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::NatMul,
            lhs: Box::new(n5.clone()),
            rhs: Box::new(n2.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::NatDiv,
            lhs: Box::new(n5.clone()),
            rhs: Box::new(n2.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::NatMod,
            lhs: Box::new(n5.clone()),
            rhs: Box::new(n2.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::NatPow,
            lhs: Box::new(n5.clone()),
            rhs: Box::new(n2.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::NatGcd,
            lhs: Box::new(n5.clone()),
            rhs: Box::new(n2.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::NatMin,
            lhs: Box::new(n5.clone()),
            rhs: Box::new(n2.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::NatMax,
            lhs: Box::new(n5.clone()),
            rhs: Box::new(n2.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::NatBeq,
            lhs: Box::new(n5.clone()),
            rhs: Box::new(n2.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::NatBle,
            lhs: Box::new(n5.clone()),
            rhs: Box::new(n2.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::IntAdd,
            lhs: Box::new(i_neg7.clone()),
            rhs: Box::new(i_pos3.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::IntSub,
            lhs: Box::new(i_neg7.clone()),
            rhs: Box::new(i_pos3.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::IntMul,
            lhs: Box::new(i_neg7.clone()),
            rhs: Box::new(i_pos3.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::IntTdiv,
            lhs: Box::new(i_neg7.clone()),
            rhs: Box::new(i_pos3.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::IntTmod,
            lhs: Box::new(i_neg7.clone()),
            rhs: Box::new(i_pos3.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::IntEdiv,
            lhs: Box::new(i_neg7.clone()),
            rhs: Box::new(i_pos3.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::IntEmod,
            lhs: Box::new(i_neg7.clone()),
            rhs: Box::new(i_pos3.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::IntFdiv,
            lhs: Box::new(i_neg7.clone()),
            rhs: Box::new(i_pos3.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::IntFmod,
            lhs: Box::new(i_neg7.clone()),
            rhs: Box::new(i_pos3.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::IntPow,
            lhs: Box::new(i_neg7.clone()),
            rhs: Box::new(n2.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::IntGcd,
            lhs: Box::new(i_neg7.clone()),
            rhs: Box::new(i_pos3.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::IntBeq,
            lhs: Box::new(i_neg7.clone()),
            rhs: Box::new(i_pos3.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::IntBle,
            lhs: Box::new(i_neg7.clone()),
            rhs: Box::new(i_pos3.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::RatDivInt,
            lhs: Box::new(i_neg7.clone()),
            rhs: Box::new(i_pos3.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::RatAdd,
            lhs: Box::new(r_half.clone()),
            rhs: Box::new(r_neg3.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::RatSub,
            lhs: Box::new(r_half.clone()),
            rhs: Box::new(r_neg3.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::RatMul,
            lhs: Box::new(r_half.clone()),
            rhs: Box::new(r_neg3.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::RatDiv,
            lhs: Box::new(r_half.clone()),
            rhs: Box::new(r_neg3.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::RatPowNat,
            lhs: Box::new(r_half.clone()),
            rhs: Box::new(n2.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::RatPowInt,
            lhs: Box::new(r_half.clone()),
            rhs: Box::new(i_pos3.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::BoolAnd,
            lhs: Box::new(bt.clone()),
            rhs: Box::new(bf.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::BoolOr,
            lhs: Box::new(bt.clone()),
            rhs: Box::new(bf.clone()),
        },
        NormNumTerm::Binary {
            op: NormNumBinaryOp::BoolBeq,
            lhs: Box::new(bt.clone()),
            rhs: Box::new(bf.clone()),
        },
        // All 16 relation ops
        NormNumTerm::Rel {
            op: NormNumRelOp::NatEq,
            lhs: Box::new(n5.clone()),
            rhs: Box::new(n2.clone()),
        },
        NormNumTerm::Rel {
            op: NormNumRelOp::NatNe,
            lhs: Box::new(n5.clone()),
            rhs: Box::new(n2.clone()),
        },
        NormNumTerm::Rel {
            op: NormNumRelOp::NatLe,
            lhs: Box::new(n5.clone()),
            rhs: Box::new(n2.clone()),
        },
        NormNumTerm::Rel {
            op: NormNumRelOp::NatLt,
            lhs: Box::new(n5.clone()),
            rhs: Box::new(n2.clone()),
        },
        NormNumTerm::Rel {
            op: NormNumRelOp::NatDvd,
            lhs: Box::new(n2.clone()),
            rhs: Box::new(n5.clone()),
        },
        NormNumTerm::Rel {
            op: NormNumRelOp::IntEq,
            lhs: Box::new(i_neg7.clone()),
            rhs: Box::new(i_pos3.clone()),
        },
        NormNumTerm::Rel {
            op: NormNumRelOp::IntNe,
            lhs: Box::new(i_neg7.clone()),
            rhs: Box::new(i_pos3.clone()),
        },
        NormNumTerm::Rel {
            op: NormNumRelOp::IntLe,
            lhs: Box::new(i_neg7.clone()),
            rhs: Box::new(i_pos3.clone()),
        },
        NormNumTerm::Rel {
            op: NormNumRelOp::IntLt,
            lhs: Box::new(i_neg7.clone()),
            rhs: Box::new(i_pos3.clone()),
        },
        NormNumTerm::Rel {
            op: NormNumRelOp::IntDvd,
            lhs: Box::new(i_pos3.clone()),
            rhs: Box::new(i_neg7.clone()),
        },
        NormNumTerm::Rel {
            op: NormNumRelOp::RatEq,
            lhs: Box::new(r_half.clone()),
            rhs: Box::new(r_neg3.clone()),
        },
        NormNumTerm::Rel {
            op: NormNumRelOp::RatNe,
            lhs: Box::new(r_half.clone()),
            rhs: Box::new(r_neg3.clone()),
        },
        NormNumTerm::Rel {
            op: NormNumRelOp::RatLe,
            lhs: Box::new(r_half.clone()),
            rhs: Box::new(r_neg3.clone()),
        },
        NormNumTerm::Rel {
            op: NormNumRelOp::RatLt,
            lhs: Box::new(r_half.clone()),
            rhs: Box::new(r_neg3.clone()),
        },
        NormNumTerm::Rel {
            op: NormNumRelOp::BoolEq,
            lhs: Box::new(bt.clone()),
            rhs: Box::new(bf.clone()),
        },
        NormNumTerm::Rel {
            op: NormNumRelOp::BoolNe,
            lhs: Box::new(bt),
            rhs: Box::new(bf),
        },
    ];
    assert_eq!(all_terms.len(), 60);

    for term in &all_terms {
        let NormNumEvalOutcome::Normalized(direct) = evaluate_term(term, NormNumLimits::default())
        else {
            panic!("direct evaluate_term failed for {term:?}");
        };
        let rendered = term_to_expr(term);
        let round_tripped = expect_normalized(&rendered);
        assert_eq!(
            round_tripped.value, direct.value,
            "term_to_expr round-trip mismatch for {term:?}"
        );
    }
}

#[test]
fn preflight_limb_bound_catches_exact_boundary_mul_and_pow() {
    let tight = NormNumLimits {
        max_limbs: 1,
        ..NormNumLimits::default()
    };
    // 2^63 fits in 1 limb (64 bits, top bit set).
    let pow63 = app2(c(&["Nat", "pow"]), nat_lit(2), nat_lit(63));
    let NormNumEvalOutcome::Normalized(r63) = evaluate(&pow63, tight) else {
        panic!("2^63 must fit inside max_limbs=1");
    };
    assert_eq!(r63.value, NormNumValue::Nat(BigNat::from_u64(1u64 << 63)));

    // 2^64 requires 2 limbs (65 bits): pre-flight nat_pow bound must catch it.
    let pow64 = app2(c(&["Nat", "pow"]), nat_lit(2), nat_lit(64));
    assert!(matches!(
        evaluate(&pow64, tight),
        NormNumEvalOutcome::Inconclusive(NormNumInconclusive::ResourceLimit {
            resource: NormNumResource::Limbs,
            ..
        })
    ));

    // (2^63) * (2^63) = 2^126 requires 2 limbs: pre-flight nat_mul bound must catch it.
    let mul_overflow = app2(c(&["Nat", "mul"]), nat_lit(1u64 << 63), nat_lit(1u64 << 63));
    assert!(matches!(
        evaluate(&mul_overflow, tight),
        NormNumEvalOutcome::Inconclusive(NormNumInconclusive::ResourceLimit {
            resource: NormNumResource::Limbs,
            ..
        })
    ));
}

#[test]
fn eq_and_ne_reject_non_level_one_universe_spoofing() {
    let l2 = Level::succ(level_one()).expect("level 2");
    for bad_levels in [
        vec![],
        vec![Level::zero()],
        vec![l2],
        vec![level_one(), level_one()],
    ] {
        let bad_eq = app3(
            Expr::const_(name(&["Eq"]), bad_levels.clone()),
            c(&["Nat"]),
            nat_lit(2),
            nat_lit(2),
        );
        assert!(
            matches!(
                evaluate(&bad_eq, NormNumLimits::default()),
                NormNumEvalOutcome::Unsupported(NormNumRefusal::UnsupportedDomain(_))
            ),
            "Eq with bad universe levels {bad_levels:?} must be refused"
        );
        let bad_ne = app3(
            Expr::const_(name(&["Ne"]), bad_levels.clone()),
            c(&["Nat"]),
            nat_lit(2),
            nat_lit(3),
        );
        assert!(
            matches!(
                evaluate(&bad_ne, NormNumLimits::default()),
                NormNumEvalOutcome::Unsupported(NormNumRefusal::UnsupportedDomain(_))
            ),
            "Ne with bad universe levels {bad_levels:?} must be refused"
        );
    }
}
