//! The actual command must preserve indexed recursive calls, reject false
//! branches atomically, and agree with the pinned oracle when it is provisioned.
#![forbid(unsafe_code)]
use std::process::Command;

const SOURCE: &str = include_str!("../../../examples/native_indexed_smart_unfolding.lean");

#[test]
fn installed_indexed_smart_unfolding_checks_real_proofs_and_recovers() {
    let dir = std::env::temp_dir().join(format!("fln-indexed-unfold-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let good = dir.join("good.lean");
    let bad = dir.join("bad.lean");
    std::fs::write(&good, SOURCE).unwrap();
    let reference = std::env::var_os("FLN_SMART_REFERENCE_LEAN");
    if let Some(reference) = &reference {
        let version = Command::new(reference).arg("--githash").output().unwrap();
        assert!(version.status.success());
        assert_eq!(
            String::from_utf8(version.stdout).unwrap().trim(),
            fln::OLEAN_PIN_COMMIT,
            "wrong oracle epoch"
        );
        let oracle = Command::new(reference).arg(&good).output().unwrap();
        assert!(oracle.status.success(), "{oracle:?}");
        assert!(
            oracle.stdout.is_empty() && oracle.stderr.is_empty(),
            "{oracle:?}"
        );
    }
    let mut first = None;
    for invalid in [
        "theorem unknown {A : Type} {P : A -> Type} (a : A) (v : P a) (t : Trace A P a v) : copyTrace a v t = t := by simp only [copyTrace]",
        "theorem wrong {A : Type} {P : A -> Type} (a : A) (v : P a) (t : Trace A P a v) : copyTrace a v t = Trace.stop a v := by induction t with | stop x vx => rfl | step x y vx vy child ih => simp only [copyTrace, ih]",
    ] {
        std::fs::write(&bad, invalid).unwrap();
        for success in [false, true] {
            let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
            command.args(["check-source", "--json"]).arg(&good);
            if !success {
                command.arg(&bad);
            }
            let output = command.output().unwrap();
            assert_eq!(output.status.success(), success, "{output:?}");
            if success {
                let json = String::from_utf8(output.stdout).unwrap();
                // The engine test checks the exact identities. Pin: 9. We add 15 `copyTrace._proof_N`
                // by inlining the match where the pin applies `copyTrace.match_1`, and lack 5
                // (`inj`, `injEq`, `sizeOf_spec`, `brecOn.eq`) that it generates only where
                // `Eq.propIntro`, `SizeOf` and `Prod` exist; the seed has none.
                for field in [
                    "\"commands\":4,",
                    "\"theorems\":19,",
                    "\"axioms\":0,",
                    "\"sorryDeclarations\":0,",
                    "\"executed\":false",
                    "\"outcome\":\"complete\"",
                ] {
                    assert!(json.contains(field), "{json}");
                }
                assert!(output.stderr.is_empty());
                assert_eq!(first.get_or_insert_with(|| json.clone()), &json);
            } else {
                assert!(output.stdout.is_empty(), "no prefix success receipt");
                assert!(!output.stderr.is_empty());
            }
        }
        if let Some(reference) = &reference {
            let combined = dir.join("refused.lean");
            std::fs::write(&combined, format!("{SOURCE}\n{invalid}\n")).unwrap();
            let oracle = Command::new(reference).arg(&combined).output().unwrap();
            assert!(!oracle.status.success(), "{invalid}\n{oracle:?}");
        }
        assert_eq!(std::fs::read(&good).unwrap(), SOURCE.as_bytes());
        assert_eq!(std::fs::read(&bad).unwrap(), invalid.as_bytes());
    }
}
