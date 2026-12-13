//! Run the same Lean body as the pinned differential, in a seeded engine.
//! The standalone file supplies imports and any declarations already in the seed.
#![forbid(unsafe_code)]

macro_rules! registered_do {
    ($case:ident, $base:ident $(,)?) => {
        #[test]
        fn $case() {
            let file = include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/tests/fixtures/reference_do/",
                stringify!($case),
                ".lean"
            ));
            let (_, body) = file
                .split_once("\n-- Test body")
                .expect("registered source needs a test body");
            assert!(body.starts_with('\n') && !body.trim().is_empty());
            checked(&$base(), body);
        }
    };
}
