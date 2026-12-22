//! Actual pinned comparison data, not admission of an imported module closure.
//! Source examples and altered definitions still cross both ordinary checkers;
//! the full Bootstrap integration target separately admits the library itself.
#![cfg(test)]

use super::*;
use crate::source_check::modules::imported::reducibility_status;
use fln_comp::flbc::{self, ArgumentOwnership, Instruction, ResultOwnership};
use fln_core::diag::ResourceReason;
use fln_core::outcome::InconclusiveCause;
use fln_elab::externs::{self, ExternEntry};
use fln_elab::instances::imported::{ClassParameters, ImportActivation};
use fln_olean::source_extensions as metadata;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::PathBuf;
use std::sync::OnceLock;

const STACK: usize = 256 * 1024 * 1024;

/// Every pinned module that defines a constant of the inventory. The closure
/// walk below refuses any omission, so this list cannot silently narrow it.
const MODULES: [&str; 88] = [
    "Init/ByCases",
    "Init/Classical",
    "Init/Control/Id",
    "Init/Control/Lawful/Basic",
    "Init/Core",
    "Init/Data/Array/Basic",
    "Init/Data/Array/Bootstrap",
    "Init/Data/Array/Extract",
    "Init/Data/Array/Lemmas",
    "Init/Data/Array/Lex/Basic",
    "Init/Data/Array/Lex/Lemmas",
    "Init/Data/Array/Set",
    "Init/Data/BEq",
    "Init/Data/BitVec/Basic",
    "Init/Data/BitVec/BasicAux",
    "Init/Data/BitVec/Bootstrap",
    "Init/Data/BitVec/Lemmas",
    "Init/Data/Bool",
    "Init/Data/ByteArray/Basic",
    "Init/Data/ByteArray/Bootstrap",
    "Init/Data/ByteArray/Lemmas",
    "Init/Data/ByteArray/Lex",
    "Init/Data/Cast",
    "Init/Data/Char/Basic",
    "Init/Data/Int/Basic",
    "Init/Data/Int/DivMod/Basic",
    "Init/Data/Int/DivMod/Bootstrap",
    "Init/Data/Int/Lemmas",
    "Init/Data/Int/Order",
    "Init/Data/Int/Pow",
    "Init/Data/List/Basic",
    "Init/Data/List/BasicAux",
    "Init/Data/List/Control",
    "Init/Data/List/Lemmas",
    "Init/Data/List/Lex",
    "Init/Data/List/Nat/TakeDrop",
    "Init/Data/List/Sublist",
    "Init/Data/List/TakeDrop",
    "Init/Data/List/ToArray",
    "Init/Data/Nat/Basic",
    "Init/Data/Nat/Bitwise/Basic",
    "Init/Data/Nat/Bitwise/Lemmas",
    "Init/Data/Nat/Div/Basic",
    "Init/Data/Nat/Div/Lemmas",
    "Init/Data/Nat/Dvd",
    "Init/Data/Nat/Gcd",
    "Init/Data/Nat/Internal/Linear",
    "Init/Data/Nat/Lemmas",
    "Init/Data/Nat/MinMax",
    "Init/Data/Nat/Order",
    "Init/Data/NeZero",
    "Init/Data/Option/Basic",
    "Init/Data/Option/Instances",
    "Init/Data/Option/Lemmas",
    "Init/Data/Order/Classes",
    "Init/Data/Order/Factories",
    "Init/Data/Order/Lemmas",
    "Init/Data/RArray",
    "Init/Data/Repr",
    "Init/Data/String/Basic",
    "Init/Data/String/Bootstrap",
    "Init/Data/String/Compare",
    "Init/Data/String/Decode",
    "Init/Data/String/Defs",
    "Init/Data/String/Modify",
    "Init/Data/String/Pattern/Basic",
    "Init/Data/String/PosRaw",
    "Init/Data/String/Slice",
    "Init/Data/ToString/Basic",
    "Init/Data/UInt/Basic",
    "Init/Data/UInt/BasicAux",
    "Init/Data/UInt/Bitwise",
    "Init/Data/UInt/Lemmas",
    "Init/Ext",
    "Init/GetElem",
    "Init/Omega/Coeffs",
    "Init/Omega/Constraint",
    "Init/Omega/Int",
    "Init/Omega/IntList",
    "Init/Omega/LinearCombo",
    "Init/Omega/Logic",
    "Init/Prelude",
    "Init/PropLemmas",
    "Init/SimpLemmas",
    "Init/SizeOf",
    "Init/Tactics",
    "Init/Util",
    "Init/WF",
];

struct Fixture {
    environment: Environment,
    prelude: Environment,
    externs: BTreeMap<Name, Vec<ExternEntry>>,
    /// Every loaded module whose artifacts carry each constant.
    owners: BTreeMap<Name, BTreeSet<&'static str>>,
}

fn fixture() -> Option<&'static Fixture> {
    static FIXTURE: OnceLock<Option<Fixture>> = OnceLock::new();
    fixture_from_modules(&FIXTURE, &MODULES)
}

fn predicate_fixture() -> Option<&'static Fixture> {
    static FIXTURE: OnceLock<Option<Fixture>> = OnceLock::new();
    fixture_from_modules(
        &FIXTURE,
        &[
            "Init/Prelude",
            "Init/Data/String/Bootstrap",
            "Init/Data/Char/Basic",
        ],
    )
}

fn activate_class_context(
    environment: Environment,
    classes: &BTreeMap<Name, ClassParameters>,
    instances: &[metadata::InstanceEntry],
    defaults: &[metadata::DefaultEntry],
    reducibility: &[metadata::ReducibilityEntry],
) -> Environment {
    let mut activation = ImportActivation::new(environment);
    for (class, parameters) in classes {
        activation = activation.register_class(class, parameters).unwrap();
    }
    for row in instances {
        let info = activation.environment().find(&row.declaration).unwrap();
        assert_eq!(
            row.value,
            Expr::const_(
                row.declaration.clone(),
                info.constant_val()
                    .level_params
                    .iter()
                    .cloned()
                    .map(Level::param)
                    .collect(),
            )
        );
        let keys = row
            .keys
            .iter()
            .cloned()
            .map(|key| {
                use fln_elab::instances::discr_tree::Key;
                use metadata::DiscrTreeKey;
                match key {
                    DiscrTreeKey::Star => Key::Star,
                    DiscrTreeKey::Other => Key::Other,
                    DiscrTreeKey::Lit(value) => Key::Lit(value),
                    DiscrTreeKey::FVar(name, arity) => {
                        Key::FVar(fln_core::expr::FVarId(name), arity)
                    }
                    DiscrTreeKey::Const(name, arity) => Key::Const(name, arity),
                    DiscrTreeKey::Arrow => Key::Arrow,
                    DiscrTreeKey::Proj(name, field, arity) => Key::Proj(name, field, arity),
                }
            })
            .collect();
        activation = activation
            .register_instance(
                &row.declaration,
                &fln_elab::instances::imported::InstanceParameters {
                    priority: row.priority,
                    synth_order: row.synth_order.clone(),
                    scope: row.scope.clone(),
                    keys,
                },
            )
            .unwrap();
    }
    for row in defaults {
        let info = activation.environment().find(&row.declaration).unwrap();
        assert_eq!(
            fln_elab::instances::instance_telescope(
                activation.environment(),
                &info.constant_val().type_
            )
            .map(|(_, class)| class),
            Some(row.class.clone()),
        );
        activation = activation
            .register_default(&row.declaration, row.priority)
            .unwrap();
    }
    // Even the Prelude-only environment needs the actual outParam
    // attribute to reduce the result domain of heterogeneous operators.
    for row in reducibility {
        activation = activation
            .register_reducibility(&row.declaration, reducibility_status(row.status))
            .unwrap();
    }
    activation.finish().unwrap()
}

fn fixture_from_modules(
    cache: &'static OnceLock<Option<Fixture>>,
    modules: &[&'static str],
) -> Option<&'static Fixture> {
    cache
        .get_or_init(|| {
            let Some(library) = std::env::var_os("FLN_REFERENCE_LIB").map(PathBuf::from) else {
                assert!(
                    std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
                    "the actual pinned Reference library is required"
                );
                eprintln!("SKIP: pinned Reference lib/lean is absent");
                return None;
            };
            let mut constants = BTreeMap::new();
            let mut actual_externs = BTreeMap::new();
            let mut prelude_names = BTreeSet::new();
            let mut prelude_externs = BTreeMap::new();
            let mut prelude_classes = BTreeMap::new();
            let mut prelude_instances = Vec::new();
            let mut prelude_defaults = Vec::new();
            let mut prelude_reducibility = Vec::new();
            let mut prelude_implementations = Vec::new();
            let mut prelude_patterns = Vec::new();
            let mut owners = BTreeMap::new();
            for &module in modules {
                let path = library.join(module).with_extension("olean");
                let parts = [
                    std::fs::read(&path).unwrap(),
                    std::fs::read(path.with_extension("olean.server")).unwrap(),
                    std::fs::read(path.with_extension("olean.private")).unwrap(),
                ];
                let decoded = decode_olean_module_artifacts(
                    &parts[0],
                    &parts[1],
                    &parts[2],
                    OleanDecodeLimits::new(STACK),
                )
                .unwrap();
                let view = if decoded.module.is_module {
                    fln_olean::region::OleanView::parse_with_dependencies(
                        &parts[2],
                        &[&parts[0], &parts[1]],
                    )
                } else {
                    fln_olean::region::OleanView::parse(&parts[0])
                }
                .unwrap();
                let blocks: Vec<_> = view
                    .extension_payloads(OleanWalkBudget::default(), STACK)
                    .unwrap()
                    .into_iter()
                    .filter(|block| {
                        block.name == name(metadata::EXTERN_EXTENSION)
                            || (module == "Init/Prelude"
                                && [
                                    metadata::CLASS_EXTENSION,
                                    metadata::INSTANCE_EXTENSION,
                                    metadata::DEFAULT_EXTENSION,
                                    metadata::REDUCIBILITY_EXTENSION,
                                    metadata::IMPLEMENTED_BY_EXTENSION,
                                    metadata::MATCH_PATTERN_EXTENSION,
                                ]
                                .iter()
                                .any(|extension| block.name == name(extension)))
                    })
                    .collect();
                let decoded_metadata =
                    metadata::decode(&blocks, metadata::DecodeLimits::default()).unwrap();
                if module == "Init/Prelude" {
                    prelude_instances.extend(decoded_metadata.instances.iter().cloned());
                    prelude_defaults.extend(decoded_metadata.defaults.iter().cloned());
                    prelude_reducibility.extend(decoded_metadata.reducibility);
                    prelude_implementations.extend(decoded_metadata.implemented_by);
                    prelude_patterns.extend(decoded_metadata.match_patterns);
                }
                for row in decoded_metadata.classes {
                    let parameters = ClassParameters {
                        out_params: row.out_params,
                        out_level_params: row.out_level_params,
                    };
                    assert_eq!(module, "Init/Prelude");
                    if let Some(previous) = prelude_classes.insert(row.name, parameters.clone()) {
                        assert_eq!(previous, parameters);
                    }
                }
                for row in decoded_metadata.externs {
                    let entries = row
                        .entries
                        .into_iter()
                        .map(|entry| match entry {
                            metadata::ExternEntry::Adhoc { backend } => {
                                ExternEntry::Adhoc { backend }
                            }
                            metadata::ExternEntry::Inline { backend, pattern } => {
                                ExternEntry::Inline { backend, pattern }
                            }
                            metadata::ExternEntry::Standard { backend, symbol } => {
                                ExternEntry::Standard { backend, symbol }
                            }
                            metadata::ExternEntry::Opaque => ExternEntry::Opaque,
                        })
                        .collect::<Vec<_>>();
                    if module == "Init/Prelude" {
                        prelude_externs.insert(row.declaration.clone(), entries.clone());
                    }
                    if let Some(previous) = actual_externs.insert(row.declaration, entries.clone())
                    {
                        assert_eq!(previous, entries);
                    }
                }
                if module == "Init/Prelude" {
                    prelude_names.extend(decoded.constants.iter().map(|info| info.name().clone()));
                }
                for info in decoded.constants {
                    owners
                        .entry(info.name().clone())
                        .or_insert_with(BTreeSet::new)
                        .insert(module);
                    if let Some(previous) = constants.insert(info.name().clone(), info.clone()) {
                        assert_eq!(
                            previous, info,
                            "actual declarations are not selected to fit the inventory"
                        );
                    }
                }
            }
            let mut environment = Environment::new();
            for info in constants.into_values() {
                environment = environment.add_decl(info).unwrap();
            }
            // The comparison catalogue above supplies exact declaration data,
            // not those modules' import effects. Its ambient source context is
            // the real Prelude: retain that complete class/instance/default
            // journal so canonical ite and ordinary instance binders work.
            // Actual library admission is tested by the separate integration
            // target; no seeded classes or chosen instance names belong here.
            assert!(!prelude_classes.is_empty() && !prelude_instances.is_empty());
            let mut environment = activate_class_context(
                environment,
                &prelude_classes,
                &prelude_instances,
                &prelude_defaults,
                &prelude_reducibility,
            );
            for (label, entries) in &actual_externs {
                environment = externs::register(&environment, label, entries.clone()).unwrap();
            }
            let mut prelude = Environment::new();
            for label in prelude_names {
                prelude = prelude
                    .with_entry(environment.entry(&label).unwrap())
                    .unwrap();
            }
            let mut prelude = activate_class_context(
                prelude,
                &prelude_classes,
                &prelude_instances,
                &prelude_defaults,
                &prelude_reducibility,
            );
            for (label, entries) in prelude_externs {
                prelude = externs::register(&prelude, &label, entries).unwrap();
            }
            // The actual Prelude selects implementations used by the checked
            // character model. Keep the same edges in both comparison worlds.
            assert!(!prelude_implementations.is_empty());
            for row in prelude_implementations {
                for env in [&mut environment, &mut prelude] {
                    *env = fln_elab::implemented_by::register(
                        env,
                        &row.declaration,
                        &row.implementation,
                    )
                    .unwrap();
                }
            }
            // v4.36 exposes the two familiar decision patterns through
            // abbreviations over one constructor with a Boolean field.
            for pattern in ["Decidable.isTrue", "Decidable.isFalse"] {
                assert!(prelude_patterns.contains(&name(pattern)));
            }
            for pattern in &prelude_patterns {
                for env in [&mut environment, &mut prelude] {
                    *env = fln_elab::match_pattern::register(env, pattern).unwrap();
                }
            }
            Some(Fixture {
                environment,
                prelude,
                externs: actual_externs,
                owners,
            })
        })
        .as_ref()
}

/// The original Prelude and Bootstrap rows, every argument borrowed.
const BOOTSTRAP: [Operation; 8] = [
    Operation::ByteSize,
    Operation::PosOf,
    Operation::OffsetOfPos,
    Operation::Extract,
    Operation::Next,
    Operation::Pushn,
    Operation::Foldl,
    Operation::IsEmpty,
];

const SUBSTRING: [Operation; 11] = [
    Operation::Front,
    Operation::PosMin,
    Operation::PosSub,
    Operation::SubstringToString,
    Operation::SubstringDrop,
    Operation::SubstringFront,
    Operation::SubstringExtract,
    Operation::SubstringBeq,
    Operation::SubstringIsEmpty,
    Operation::SubstringGet,
    Operation::SubstringPrev,
];

const CHECKED_TEXT: [Operation; 9] = [
    Operation::Hash,
    Operation::SliceHash,
    Operation::SliceLt,
    Operation::Memcmp,
    Operation::IsValid,
    Operation::RawGetOption,
    Operation::GetOption,
    Operation::RawGetBang,
    Operation::GetBang,
];

/// The same source is evaluated by both engines below. These decimal answers
/// were measured on the exact pinned executable, including hashes above 2^63.
const CHECKED_TEXT_SOURCE: &str = r#"
axiom proof {p : Prop} : p
def middle : String.Slice := String.Slice.mk "aλ😀z" (String.Pos.mk (String.Pos.Raw.mk 1) proof) (String.Pos.mk (String.Pos.Raw.mk 7) proof) proof
def emptySlice : String.Slice := String.Slice.mk "aλ😀z" (String.Pos.mk (String.Pos.Raw.mk 3) proof) (String.Pos.mk (String.Pos.Raw.mk 3) proof) proof
def optionalCode (c : Option Char) : Nat := match c with | .none => 999 | .some c => c.toNat
def lessCode (a b : String.Slice) : Nat := match String.Slice.instDecidableLt a b with | .isTrue _ => 1 | .isFalse _ => 0
#eval (String.hash "").toNat
#eval (String.hash "aλ😀z").toNat
#eval (String.hash "a\x00z").toNat
#eval (String.Slice.hash middle).toNat
#eval (String.Slice.hash emptySlice).toNat
#eval let digest := String.hash; (digest "λ😀").toNat
#eval if String.Pos.Raw.isValid "aλ😀z" (String.Pos.Raw.mk 1) then 1 else 0
#eval if String.Pos.Raw.isValid "aλ😀z" (String.Pos.Raw.mk 2) then 1 else 0
#eval if String.Pos.Raw.isValid "aλ😀z" (String.Pos.Raw.mk 8) then 1 else 0
#eval if String.Pos.Raw.isValid "aλ😀z" (String.Pos.Raw.mk 9) then 1 else 0
#eval optionalCode (String.Pos.Raw.get? "aλ😀z" (String.Pos.Raw.mk 1))
#eval optionalCode (String.Pos.Raw.get? "aλ😀z" (String.Pos.Raw.mk 2))
#eval optionalCode (String.Pos.Raw.get? "aλ😀z" (String.Pos.Raw.mk 8))
#eval optionalCode (String.get? "aλ😀z" (String.Pos.Raw.mk 3))
#eval optionalCode (String.Pos.Raw.get? "a\x00z" (String.Pos.Raw.mk 1))
#eval let lookup := String.Pos.Raw.get? "aλ😀z"; optionalCode (lookup (String.Pos.Raw.mk 7))
#eval (String.Pos.Raw.get! "aλ😀z" (String.Pos.Raw.mk 3)).toNat
#eval (String.get! "aλ😀z" (String.Pos.Raw.mk 1)).toNat
#eval let lookup := String.get! "aλ😀z"; (lookup (String.Pos.Raw.mk 7)).toNat
#eval lessCode middle (String.toSlice "λ😀z")
#eval lessCode (String.toSlice "λ😀z") middle
#eval lessCode middle middle
#eval lessCode emptySlice middle
#eval lessCode (String.toSlice "λ") (String.toSlice "😀")
#eval if String.Slice.Pattern.Internal.memcmpStr "aλ😀z" "λ😀" (String.Pos.Raw.mk 1) (String.Pos.Raw.mk 0) (String.Pos.Raw.mk 6) proof proof then 1 else 0
#eval if String.Slice.Pattern.Internal.memcmpStr "aλ😀z" "aμ😀z" (String.Pos.Raw.mk 2) (String.Pos.Raw.mk 2) (String.Pos.Raw.mk 1) proof proof then 1 else 0
#eval if String.Slice.Pattern.Internal.memcmpStr "a\x00z" "\x00z" (String.Pos.Raw.mk 1) (String.Pos.Raw.mk 0) (String.Pos.Raw.mk 2) proof proof then 1 else 0
#eval if String.Slice.Pattern.Internal.memcmpStr "aλ😀z" "" (String.Pos.Raw.mk 8) (String.Pos.Raw.mk 0) (String.Pos.Raw.mk 0) proof proof then 1 else 0
"#;

const CHECKED_TEXT_ANSWERS: [u64; 28] = [
    9_877_294_847_684_254_529,
    11_053_310_531_823_679_378,
    2_486_644_977_613_361_457,
    8_638_642_137_254_647_478,
    9_877_294_847_684_254_529,
    8_638_642_137_254_647_478,
    1,
    0,
    1,
    0,
    955,
    999,
    999,
    128_512,
    0,
    122,
    128_512,
    955,
    122,
    1,
    0,
    0,
    1,
    1,
    1,
    0,
    1,
    1,
];

const CALLBACKS: [Operation; 5] = [
    Operation::Any,
    Operation::NextWhile,
    Operation::SubstringAll,
    Operation::SubstringTakeWhile,
    Operation::Intercalate,
];

const CALLBACK_SOURCE: &str = r#"
def callbackMiddle : Substring.Raw := Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 1) (String.Pos.Raw.mk 7)
#eval if String.Internal.any "aλ😀\x00z" (fun c => Nat.beq c.toNat 128512) then 1 else 0
#eval if String.Internal.any "aλ😀" (fun c => Nat.beq c.toNat 120) then 1 else 0
#eval if String.Internal.any "" (fun _ => true) then 1 else 0
#eval let needle : Nat := 955; if String.Internal.any "aλ😀" (fun c => Nat.beq c.toNat needle) then 1 else 0
#eval let any := String.Internal.any "aλ😀"; if any (fun c => Nat.beq c.toNat 955) then 1 else 0
#eval (String.Internal.nextWhile "aλ😀z" (fun c => Bool.not (Nat.beq c.toNat 122)) (String.Pos.Raw.mk 0)).byteIdx
#eval (String.Internal.nextWhile "aλ😀z" (fun c => Nat.beq c.toNat 65) (String.Pos.Raw.mk 2)).byteIdx
#eval (String.Internal.nextWhile "aλ😀z" (fun _ => true) (String.Pos.Raw.mk 99)).byteIdx
#eval let seek := String.Internal.nextWhile "aλ😀z" (fun c => Bool.not (Nat.beq c.toNat 122)); (seek (String.Pos.Raw.mk 3)).byteIdx
#eval if Substring.Raw.Internal.all callbackMiddle (fun c => Bool.not (Nat.beq c.toNat 122)) then 1 else 0
#eval if Substring.Raw.Internal.all callbackMiddle (fun c => Bool.not (Nat.beq c.toNat 128512)) then 1 else 0
#eval if Substring.Raw.Internal.all (Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 1) (String.Pos.Raw.mk 1)) (fun _ => false) then 1 else 0
#eval (Substring.Raw.Internal.takeWhile callbackMiddle (fun c => Bool.not (Nat.beq c.toNat 128512))).stopPos.byteIdx
#eval (Substring.Raw.Internal.takeWhile (Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 9) (String.Pos.Raw.mk 12)) (fun c => Nat.beq c.toNat 65)).stopPos.byteIdx
#eval (Substring.Raw.Internal.takeWhile (Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 18446744073709551616) (String.Pos.Raw.mk 18446744073709551619)) (fun c => Nat.beq c.toNat 65)).stopPos.byteIdx - 18446744073709551616
#eval String.Internal.intercalate "λ" ["a", "", "😀\x00", "z"]
#eval String.Internal.intercalate "" ["", "a", ""]
#eval String.Internal.intercalate "x" []
#eval let join := String.Internal.intercalate "x"; join ["λ", "😀"]
#eval if String.Internal.any "aλ" (fun c => String.Internal.any (String.push "" c) (fun d => Nat.beq d.toNat 955)) then 1 else 0
#eval String.Internal.intercalate "," [Substring.Raw.Internal.toString (Substring.Raw.Internal.takeWhile callbackMiddle (fun c => Bool.not (Nat.beq c.toNat 128512))), String.push "" '😀']
#eval if String.Internal.any "x" (fun _ => true) then 1 else 0
#eval if String.Internal.any "x" (fun _ => false) then 1 else 0
"#;

// Exact stdout lines from the pinned executable; the same source runs through
// ordinary checker admission, native callback frames and canonical replay.
const CALLBACK_ANSWERS: [&str; 23] = [
    "1",
    "0",
    "0",
    "1",
    "1",
    "7",
    "3",
    "99",
    "7",
    "1",
    "0",
    "1",
    "3",
    "12",
    "3",
    "\"aλλ😀\\x00λz\"",
    "\"a\"",
    "\"\"",
    "\"λx😀\"",
    "1",
    "\"λ,😀\"",
    "1",
    "0",
];

/// The ownership the generated census row requires of an FLBC call.
fn generated_ownership(row: &str, arguments: usize) -> (Vec<ArgumentOwnership>, ResultOwnership) {
    use fln_vm::extern_row::{
        ArgumentOwnership as Contract, Ownership, ResultOwnership as ContractResult,
    };
    let generated = fln_vm::extern_table_generated::EXTERN_ROWS
        .iter()
        .find(|generated| generated.id == row)
        .unwrap();
    let ownership = Ownership::parse(generated.ownership).unwrap();
    let arguments = ownership
        .argument_ownership(arguments)
        .unwrap()
        .into_iter()
        .map(|ownership| match ownership {
            Contract::Borrowed => ArgumentOwnership::Borrowed,
            Contract::Owned => ArgumentOwnership::Owned,
            Contract::Scalar => ArgumentOwnership::Scalar,
            Contract::Unique => ArgumentOwnership::Unique,
        })
        .collect();
    let result = match ownership.result_ownership().unwrap() {
        ContractResult::Owned => ResultOwnership::Owned,
        ContractResult::Scalar => ResultOwnership::Scalar,
        ContractResult::Borrowed => ResultOwnership::Borrowed,
        ContractResult::RawObject => ResultOwnership::RawObject,
    };
    (arguments, result)
}

fn with_fixture(test: impl FnOnce(&Fixture) + Send + 'static) {
    with_fixture_from(fixture, test);
}

fn with_fixture_from(
    load: fn() -> Option<&'static Fixture>,
    test: impl FnOnce(&Fixture) + Send + 'static,
) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            if let Some(fixture) = load() {
                test(fixture);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

fn inventory(operation: Operation) -> BTreeMap<Name, &'static str> {
    let mut rows = BTreeMap::new();
    for line in DEPENDENCIES.lines() {
        let (mask, encoded, digest) = inventory_row(line);
        assert_ne!(mask, 0);
        if mask & operation.mask() != 0 {
            let label = dependency_name(encoded, &mut 0, IngressLimits::default()).unwrap();
            assert!(rows.insert(label, digest).is_none());
        }
    }
    rows
}

/// Recompute the complete graph independently of the frozen membership table.
fn actual_dependencies(environment: &Environment, operation: Operation) -> BTreeSet<Name> {
    let mut dependencies = actual_dependencies_from(
        environment,
        operation.source_name(),
        operation.uses_character(),
    );
    if operation.result() == Domain::OptionalChar {
        // The representation bridge maps native Option Nat into the checked
        // Option Char using this recursor; bind it even if the logical lookup
        // happens not to mention its result type's eliminator.
        dependencies.extend(actual_dependencies_from(
            environment,
            name("Option.rec"),
            false,
        ));
    }
    dependencies
}

fn actual_dependencies_from(
    environment: &Environment,
    root: Name,
    character: bool,
) -> BTreeSet<Name> {
    let mut pending = vec![root];
    if character {
        pending.push(name("Bool"));
    }
    walk_dependencies(pending, |label| {
        environment
            .find(label)
            .unwrap_or_else(|| panic!("omitted actual dependency {}", label.to_display_string()))
            .clone()
    })
}

fn walk_dependencies(
    mut pending: Vec<Name>,
    mut lookup: impl FnMut(&Name) -> ConstantInfo,
) -> BTreeSet<Name> {
    let mut found = BTreeSet::new();
    let mut seen_expressions = HashSet::new();
    while let Some(label) = pending.pop() {
        if !found.insert(label.clone()) {
            continue;
        }
        assert!(found.len() <= 10_000);
        let info = lookup(&label);
        let mut expressions = vec![&info.constant_val().type_];
        match &info {
            ConstantInfo::Defn(value) => {
                expressions.push(&value.value);
                pending.extend(value.all.iter().cloned());
            }
            ConstantInfo::Opaque(value) => {
                expressions.push(&value.value);
                pending.extend(value.all.iter().cloned());
            }
            ConstantInfo::Thm(value) => {
                expressions.push(&value.value);
                pending.extend(value.all.iter().cloned());
            }
            ConstantInfo::Induct(value) => {
                pending.extend(value.all.iter().cloned());
                pending.extend(value.ctors.iter().cloned());
            }
            ConstantInfo::Ctor(value) => pending.push(value.induct.clone()),
            ConstantInfo::Rec(value) => {
                pending.extend(value.all.iter().cloned());
                pending.extend(value.rules.iter().map(|rule| rule.ctor.clone()));
                expressions.extend(value.rules.iter().map(|rule| &rule.rhs));
            }
            ConstantInfo::Axiom(_) | ConstantInfo::Quot(_) => {}
        }
        while let Some(expression) = expressions.pop() {
            if !seen_expressions.insert(expression.clone()) {
                continue;
            }
            assert!(seen_expressions.len() <= 1_000_000);
            match expression.node() {
                ExprNode::Const { name, .. } => pending.push(name.clone()),
                ExprNode::App { f, a } => expressions.extend([f, a]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => expressions.extend([binder_type, body]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => expressions.extend([type_, value, body]),
                ExprNode::Proj {
                    struct_name, expr, ..
                } => {
                    pending.push(struct_name.clone());
                    expressions.push(expr);
                }
                ExprNode::MData { expr, .. } => expressions.push(expr),
                _ => {}
            }
        }
    }
    found
}

/// Explicit extraction from all actual imports, never from the frozen module
/// list or an existing membership mask. The destination is supplied by the
/// caller so ordinary tests cannot silently refresh their own expected data.
#[test]
#[ignore = "regenerates the pinned inventory at FLN_STRING_INVENTORY_OUTPUT"]
fn extract_pinned_string_dependency_inventory() {
    let library = PathBuf::from(std::env::var_os("FLN_REFERENCE_LIB").unwrap());
    let destination = PathBuf::from(std::env::var_os("FLN_STRING_INVENTORY_OUTPUT").unwrap());
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let read_parts = |module: &str| {
                let path = library.join(module).with_extension("olean");
                [
                    std::fs::read(&path).unwrap(),
                    std::fs::read(path.with_extension("olean.server")).unwrap(),
                    std::fs::read(path.with_extension("olean.private")).unwrap(),
                ]
            };
            let mut pending: Vec<_> = Operation::ALL
                .into_iter()
                .map(|operation| name(operation.declaration().1))
                .collect();
            let mut modules = BTreeSet::new();
            let mut index: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
            while let Some(module) = pending.pop() {
                if !modules.insert(module.clone()) {
                    continue;
                }
                let module = module.to_display_string().replace('.', "/");
                let parts = read_parts(&module);
                pending.extend(
                    crate::olean_module_imports(&parts[0], OleanDecodeLimits::new(STACK)).unwrap(),
                );
                let view = fln_olean::region::OleanView::parse_with_dependencies(
                    &parts[2],
                    &[&parts[0], &parts[1]],
                )
                .unwrap();
                for label in view
                    .module_data(OleanWalkBudget::default())
                    .unwrap()
                    .const_names
                {
                    index.entry(label).or_default().insert(module.clone());
                }
            }
            eprintln!("indexed {} actual modules", modules.len());
            // Decode bodies only when a reachable declaration needs them.
            // Eagerly retaining every imported iterator/proof library is many
            // times larger than this declaration closure.
            let mut loaded = BTreeSet::new();
            let mut constants = BTreeMap::new();
            let mut conflicts = BTreeSet::new();
            let mut owners: BTreeMap<Name, BTreeSet<String>> = BTreeMap::new();
            let roots = Operation::ALL
                .into_iter()
                .map(Operation::source_name)
                .chain([name("Bool"), name("Option.rec")])
                .collect();
            walk_dependencies(roots, |label| {
                let candidates = index.get(&label.to_display_string()).unwrap_or_else(|| {
                    panic!("unindexed actual dependency {}", label.to_display_string())
                });
                for module in candidates {
                    if !loaded.insert(module.clone()) {
                        continue;
                    }
                    let parts = read_parts(module);
                    let decoded = decode_olean_module_artifacts(
                        &parts[0],
                        &parts[1],
                        &parts[2],
                        OleanDecodeLimits::new(STACK),
                    )
                    .unwrap();
                    for info in decoded.constants {
                        owners
                            .entry(info.name().clone())
                            .or_default()
                            .insert(module.clone());
                        if let Some(previous) = constants.get(info.name()) {
                            if previous != &info {
                                conflicts.insert(info.name().clone());
                            }
                        } else {
                            constants.insert(info.name().clone(), info);
                        }
                    }
                }
                assert!(
                    !conflicts.contains(label),
                    "ambiguous actual dependency {}",
                    label.to_display_string()
                );
                constants.get(label).unwrap().clone()
            });
            eprintln!("decoded {} dependency modules", loaded.len());
            let mut environment = Environment::new();
            for info in constants.into_values() {
                environment = environment.add_decl(info).unwrap();
            }
            let mut memberships = BTreeMap::new();
            let mut defining = BTreeSet::new();
            for operation in Operation::ALL {
                let dependencies = actual_dependencies(&environment, operation);
                eprintln!("{}: {}", operation.label(), dependencies.len());
                for label in dependencies {
                    // Unrelated imported theorem copies can have different
                    // proof bodies. No such ambiguity may enter an inventory:
                    // do not select whichever variant fits an expected digest.
                    assert!(
                        !conflicts.contains(&label),
                        "ambiguous actual dependency {} in {:?}",
                        label.to_display_string(),
                        owners[&label],
                    );
                    defining.extend(owners[&label].iter().cloned());
                    *memberships.entry(label).or_insert(0) |= operation.mask();
                }
            }
            let mut rows = BTreeMap::new();
            for (label, mask) in memberships {
                rows.insert(
                    encoded_name(&label),
                    (mask, environment.entry(&label).unwrap().digest().to_hex()),
                );
            }
            let text: String = rows
                .iter()
                .map(|(label, (mask, digest))| format!("{mask:x}\t{label}\t{digest}\n"))
                .collect();
            eprintln!(
                "{} dependencies; defining modules: {defining:#?}",
                rows.len()
            );
            std::fs::write(destination, text).unwrap();
        })
        .unwrap()
        .join()
        .unwrap();
}

fn matches(environment: &Environment, operation: Operation) -> Result<bool, IngressError> {
    contract_matches(
        environment,
        operation,
        &mut VerifiedDependencies::default(),
        &mut None,
        &mut 0,
        IngressLimits::default(),
    )
}

fn rebuild(fixture: &Fixture, omit: Option<&Name>, omit_extern: Option<&Name>) -> Environment {
    let mut environment = Environment::new();
    for (label, _) in fixture.environment.constants() {
        if omit != Some(label) {
            environment = environment
                .with_entry(fixture.environment.entry(label).unwrap())
                .unwrap();
        }
    }
    // A negative changes only its selected declaration or extern. Keep all
    // other journal bytes, including the genuine class context, unchanged.
    // An omitted class deliberately leaves invalid metadata for the consumer
    // to refuse, rather than silently changing two inputs in that control.
    for (journal, state) in fixture.environment.extensions() {
        if journal != &externs::journal_name() {
            environment = environment
                .register_extension(state.descriptor.clone())
                .unwrap();
            for entry in state.entries() {
                environment = environment
                    .push_extension_entry(journal, entry.payload.to_vec())
                    .unwrap();
            }
        }
    }
    for (label, entries) in &fixture.externs {
        if omit != Some(label) && omit_extern != Some(label) {
            environment = externs::register(&environment, label, entries.clone()).unwrap();
        }
    }
    environment
}

// This fixture already decodes the complete pinned GCD model, including the
// private termination proof. Walk it independently of the Nat extractor.
#[test]
fn imported_gcd_requires_the_full_checked_model_and_replays_its_native_call() {
    with_fixture(|fixture| {
        let env = &fixture.environment;
        let gcd = name("Nat.gcd");
        let dependencies = actual_dependencies_from(env, gcd.clone(), false);
        let rows = include_str!("../nat_div_mod/gcd_dependencies.txt");
        let expected: BTreeMap<_, _> = rows
            .lines()
            .map(|line| {
                let (encoded, digest) = line.split_once('\t').unwrap();
                let label = dependency_name(encoded, &mut 0, IngressLimits::default()).unwrap();
                (label, digest)
            })
            .collect();
        assert_eq!(expected.len(), rows.lines().count());
        assert_eq!(dependencies, expected.keys().cloned().collect());
        for (label, digest) in expected {
            assert_eq!(env.entry(&label).unwrap().digest().to_hex(), digest);
        }

        let select = |env: &Environment, visited: &mut usize, limits| {
            imported_nat_matches_cached(env, &gcd, &mut None, visited, limits)
        };
        let mut work = 0;
        assert!(select(env, &mut work, IngressLimits::default()).unwrap());
        assert!(work > 0);
        let short = IngressLimits {
            max_nodes: work - 1,
            ..IngressLimits::default()
        };
        assert!(matches!(
            select(env, &mut 0, short),
            Err(IngressError::ResourceLimit { .. })
        ));
        let missing = rebuild(fixture, None, Some(&gcd));
        assert!(!select(&missing, &mut 0, IngressLimits::default()).unwrap());
        let foreign = externs::register(
            env,
            &name("Nat.mod"),
            vec![ExternEntry::Standard {
                backend: name("all"),
                symbol: "foreign_mod".to_owned(),
            }],
        )
        .unwrap();
        let worker = name("Nat.gcd._unary");
        let mut altered = env.find(&worker).unwrap().clone();
        let ConstantInfo::Defn(value) = &mut altered else {
            panic!("expected the pinned GCD worker");
        };
        value.value = Expr::const_(name("Nat.zero"), vec![]);
        let absent = rebuild(fixture, Some(&worker), None);
        let changed = absent.add_decl(altered).unwrap();
        for invalid in [&absent, &changed, &foreign] {
            assert!(matches!(
                select(invalid, &mut 0, IngressLimits::default()),
                Err(IngressError::UnsupportedNode { .. })
            ));
        }

        let engine = Engine::from_environment(env.clone());
        let options = KVMap::new();
        let root = engine.logical_root(&options);
        let run = engine
            .execute_source_commands_with_checks(
                b"#eval Nat.gcd 0 42\n#eval let f := Nat.gcd 18446744073709551616; f 48",
                &options,
                EngineExecutionLimits::new(Budget::for_stack_bytes(STACK)),
            )
            .unwrap()
            .into_complete()
            .unwrap();
        assert_eq!(run.batch.source_evaluation_indices.len(), 2);
        for (&index, result) in run.batch.source_evaluation_indices.iter().zip([42, 16]) {
            let execution = &run.batch.executions[index];
            let row = b"extern:Nat.gcd";
            let bytes = &execution.flbc_artifact;
            assert!(bytes.windows(row.len()).any(|window| window == row));
            let replay = execute_flbc_artifact(bytes, &options, Default::default())
                .unwrap()
                .into_complete()
                .unwrap();
            for exit in [&execution.exit, &replay] {
                assert_eq!(
                    closed_vm_value(exit).unwrap(),
                    Some(ClosedVmValue::Scalar(result))
                );
            }
        }
        assert_eq!(engine.logical_root(&options), root);
    });
}

#[test]
fn actual_string_inventories_close_the_pin_and_share_only_successful_checks() {
    with_fixture(|fixture| {
        assert_eq!(DEPENDENCIES.lines().count(), DEPENDENCY_COUNT);
        let mut verified = VerifiedDependencies::default();
        let mut externs = None;
        let mut work = 0;
        // The Basic-, PosRaw- and Modify-level closures are a different order
        // of magnitude from Bootstrap's, as measured with the pin itself.
        let counts = [
            327, 327, 327, 328, 327, 325, 325, 326, 354, 3448, 3448, 2353, 371, 3451, 3451, 4075,
            3689, 3448, 3450, 3450, 3451, 3970, 3448, 372, 342, 352, 17, 18, 330, 330, 356, 330,
            330, 330, 357, 330, 337, 3703, 3773, 1519, 1110, 3448, 3448, 3448, 3448, 326, 327, 330,
            330, 326,
        ];
        assert_eq!(counts.len(), Operation::ALL.len());
        let mut defining = BTreeSet::new();
        for line in DEPENDENCIES.lines() {
            let (_, encoded, _) = inventory_row(line);
            let label = dependency_name(encoded, &mut 0, IngressLimits::default()).unwrap();
            defining.extend(fixture.owners[&label].iter().copied());
        }
        assert_eq!(
            defining,
            MODULES.into_iter().collect(),
            "the fixture loads exactly the modules defining the inventory"
        );
        for (operation, count) in Operation::ALL.into_iter().zip(counts) {
            let rows = inventory(operation);
            assert_eq!(rows.len(), count);
            assert_eq!(
                actual_dependencies(&fixture.environment, operation),
                rows.keys().cloned().collect()
            );
            for (label, digest) in rows {
                assert_eq!(
                    fixture.environment.entry(&label).unwrap().digest().to_hex(),
                    digest
                );
            }
            assert!(fixture.externs.contains_key(&operation.source_name()));
            assert!(
                contract_matches(
                    &fixture.environment,
                    operation,
                    &mut verified,
                    &mut externs,
                    &mut work,
                    IngressLimits::default()
                )
                .unwrap()
            );
        }
        assert!(verified.0.into_iter().all(|checked| checked));
        let mut fresh_work = 0;
        let mut fresh_externs = None;
        for operation in Operation::ALL {
            assert!(
                contract_matches(
                    &fixture.environment,
                    operation,
                    &mut VerifiedDependencies::default(),
                    &mut fresh_externs,
                    &mut fresh_work,
                    IngressLimits::default()
                )
                .unwrap()
            );
        }
        assert!(
            work < fresh_work,
            "shared dependencies are verified once, with every occurrence still charged"
        );
        assert!(matches(&fixture.environment, Operation::ByteSize).unwrap());
        assert!(
            Operation::from_name(&Name::str(Name::anonymous(), "String.Internal.posOf")).is_none()
        );
    });
}

#[test]
fn hashes_slices_and_checked_positions_execute_checked_source_and_replay() {
    with_fixture(|fixture| {
        let engine = Engine::from_environment(fixture.environment.clone());
        let options = KVMap::new();
        let root = engine.logical_root(&options);
        let limits = EngineExecutionLimits::new(Budget::for_stack_bytes(STACK));
        let complete = engine
            .execute_source_commands_with_checks(CHECKED_TEXT_SOURCE.as_bytes(), &options, limits)
            .unwrap_or_else(|error| panic!("checked text adapters: {error:?}"))
            .into_complete()
            .unwrap();
        let indices = &complete.batch.source_evaluation_indices;
        assert_eq!(indices.len(), CHECKED_TEXT_ANSWERS.len());
        let mut selected = BTreeSet::new();
        for (&index, expected) in indices.iter().zip(CHECKED_TEXT_ANSWERS) {
            let expected = if expected <= (usize::MAX >> 1) as u64 {
                ClosedVmValue::Scalar(usize::try_from(expected).unwrap())
            } else {
                ClosedVmValue::NonnegativeMpz(expected.to_string())
            };
            let execution = &complete.batch.executions[index];
            assert_eq!(
                execution.checker.ground,
                CheckerAdmissionGround::UnsafeQuarantine
            );
            assert_eq!(
                closed_vm_value(&execution.exit).unwrap().as_ref(),
                Some(&expected),
                "source evaluation {index}"
            );
            let program =
                flbc::decode_canonical(&execution.flbc_artifact, flbc::CodecLimits::default())
                    .unwrap();
            assert_eq!(
                flbc::encode_canonical(&program, flbc::CodecLimits::default()).unwrap(),
                execution.flbc_artifact
            );
            for instruction in program
                .functions()
                .iter()
                .flat_map(|function| &function.code)
            {
                if let Instruction::Intrinsic {
                    row,
                    argument_ownership,
                    result_ownership,
                    ..
                } = instruction
                    && CHECKED_TEXT
                        .iter()
                        .any(|operation| *row == format!("extern:{}", operation.label()))
                {
                    assert_eq!(
                        (argument_ownership.clone(), *result_ownership),
                        generated_ownership(row, argument_ownership.len())
                    );
                    selected.insert(row.clone());
                }
            }
            let replay =
                execute_flbc_artifact(&execution.flbc_artifact, &options, Default::default())
                    .unwrap()
                    .into_complete()
                    .unwrap();
            assert_eq!(closed_vm_value(&replay).unwrap().as_ref(), Some(&expected));
        }
        assert_eq!(
            selected,
            CHECKED_TEXT
                .map(|operation| format!("extern:{}", operation.label()))
                .into_iter()
                .collect()
        );
        assert_eq!(engine.logical_root(&options), root);
    });
}

#[test]
fn partially_applied_predicates_keep_checked_callbacks_and_replay() {
    // The failure was in the adapter's residual callback, not the later
    // Slice/Pos libraries. Keep a small real-pin reproduction while retaining
    // the full contract check and both ordinary source checkers.
    with_fixture_from(predicate_fixture, |fixture| {
        for operation in [Operation::Any, Operation::NextWhile] {
            assert_eq!(
                actual_dependencies(&fixture.environment, operation),
                inventory(operation).into_keys().collect()
            );
            assert!(matches(&fixture.environment, operation).unwrap());
        }
        let engine = Engine::from_environment(fixture.environment.clone());
        let options = KVMap::new();
        let root = engine.logical_root(&options);
        let source = r#"
#eval let any := String.Internal.any "aλ😀"; if any (fun c => Nat.beq c.toNat 955) then 1 else 0
#eval let needle : Nat := 955; let seek := String.Internal.nextWhile "λλz" (fun c => Nat.beq c.toNat needle); (seek (String.Pos.Raw.mk 0)).byteIdx
"#;
        let complete = engine
            .execute_source_commands_with_checks(
                source.as_bytes(),
                &options,
                EngineExecutionLimits::new(Budget::for_stack_bytes(STACK)),
            )
            .unwrap_or_else(|error| panic!("partially applied String predicate: {error:?}"))
            .into_complete()
            .unwrap();
        let indices = &complete.batch.source_evaluation_indices;
        assert_eq!(indices.len(), 2);
        for (&index, (operation, expected)) in indices
            .iter()
            .zip([(Operation::Any, 1), (Operation::NextWhile, 4)])
        {
            let execution = &complete.batch.executions[index];
            assert_eq!(
                execution.checker.ground,
                CheckerAdmissionGround::UnsafeQuarantine
            );
            assert_eq!(
                closed_vm_value(&execution.exit).unwrap(),
                Some(ClosedVmValue::Scalar(expected))
            );
            let program =
                flbc::decode_canonical(&execution.flbc_artifact, Default::default()).unwrap();
            assert_eq!(
                flbc::encode_canonical(&program, Default::default()).unwrap(),
                execution.flbc_artifact
            );
            let expected_row = format!("extern:{}", operation.label());
            assert!(
                program
                    .functions()
                    .iter()
                    .flat_map(|function| &function.code)
                    .any(
                        |instruction| matches!(instruction, Instruction::Intrinsic { row, .. }
                        if row == &expected_row)
                    )
            );
            let replay =
                execute_flbc_artifact(&execution.flbc_artifact, &options, Default::default())
                    .unwrap()
                    .into_complete()
                    .unwrap();
            assert_eq!(
                closed_vm_value(&replay).unwrap(),
                Some(ClosedVmValue::Scalar(expected))
            );
        }
        assert_eq!(engine.logical_root(&options), root);
    });
}

#[test]
fn predicates_and_intercalate_execute_checked_source_callbacks_and_replay() {
    with_fixture(|fixture| {
        let engine = Engine::from_environment(fixture.environment.clone());
        let options = KVMap::new();
        let root = engine.logical_root(&options);
        let limits = EngineExecutionLimits::new(Budget::for_stack_bytes(STACK));
        let complete = engine
            .execute_source_commands_with_checks(CALLBACK_SOURCE.as_bytes(), &options, limits)
            .unwrap_or_else(|error| panic!("String predicate/list adapters: {error:?}"))
            .into_complete()
            .unwrap();
        let indices = &complete.batch.source_evaluation_indices;
        assert_eq!(indices.len(), CALLBACK_ANSWERS.len());
        let mut selected = BTreeSet::new();
        for (&index, expected) in indices.iter().zip(CALLBACK_ANSWERS) {
            let expected = if let Some(text) = expected.strip_prefix('"') {
                ClosedVmValue::String(text.strip_suffix('"').unwrap().replace("\\x00", "\0"))
            } else {
                ClosedVmValue::Scalar(expected.parse().unwrap())
            };
            let execution = &complete.batch.executions[index];
            assert_eq!(
                execution.checker.ground,
                CheckerAdmissionGround::UnsafeQuarantine
            );
            assert_eq!(
                closed_vm_value(&execution.exit).unwrap().as_ref(),
                Some(&expected),
                "callback evaluation {index}"
            );
            let program =
                flbc::decode_canonical(&execution.flbc_artifact, Default::default()).unwrap();
            assert_eq!(
                flbc::encode_canonical(&program, Default::default()).unwrap(),
                execution.flbc_artifact
            );
            for instruction in program
                .functions()
                .iter()
                .flat_map(|function| &function.code)
            {
                if let Instruction::Intrinsic {
                    row,
                    argument_ownership,
                    result_ownership,
                    ..
                } = instruction
                    && CALLBACKS
                        .iter()
                        .any(|operation| *row == format!("extern:{}", operation.label()))
                {
                    assert_eq!(
                        (argument_ownership.clone(), *result_ownership),
                        generated_ownership(row, argument_ownership.len())
                    );
                    selected.insert(row.clone());
                }
            }
            let replay =
                execute_flbc_artifact(&execution.flbc_artifact, &options, Default::default())
                    .unwrap()
                    .into_complete()
                    .unwrap();
            assert_eq!(closed_vm_value(&replay).unwrap().as_ref(), Some(&expected));
        }
        assert_eq!(
            selected,
            CALLBACKS
                .map(|operation| format!("extern:{}", operation.label()))
                .into_iter()
                .collect()
        );
        assert_eq!(engine.logical_root(&options), root);
    });
}

#[test]
fn checked_text_answers_match_the_actual_pinned_executable() {
    let Some(library) = std::env::var_os("FLN_REFERENCE_LIB").map(PathBuf::from) else {
        assert!(std::env::var_os("FLN_REQUIRE_REFERENCE").is_none());
        eprintln!("SKIP: pinned Reference lib/lean is absent");
        return;
    };
    let reference = std::env::var_os("FLN_REFERENCE_LEAN")
        .map(PathBuf::from)
        .unwrap_or_else(|| library.parent().unwrap().parent().unwrap().join("bin/lean"));
    if !reference.is_file() {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the actual pinned Reference executable is required"
        );
        eprintln!("SKIP: pinned Reference executable is absent");
        return;
    }
    let version = std::process::Command::new(&reference)
        .arg("--githash")
        .output()
        .unwrap();
    assert!(version.status.success());
    assert_eq!(
        String::from_utf8(version.stdout).unwrap().trim(),
        crate::OLEAN_PIN_COMMIT
    );
    let path = std::env::temp_dir().join(format!(
        "fln-checked-text-{}-{}.lean",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::write(
        &path,
        format!(
            "import Init.Data.String.Slice\nimport Init.Data.String.Pattern.Basic\n\
             set_option linter.deprecated false\n{CHECKED_TEXT_SOURCE}\n{CALLBACK_SOURCE}"
        ),
    )
    .unwrap();
    let output = std::process::Command::new(reference)
        .arg(path)
        .env("LEAN_PATH", library)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let expected: String = CHECKED_TEXT_ANSWERS
        .into_iter()
        .map(|answer| format!("{answer}\n"))
        .chain(
            CALLBACK_ANSWERS
                .into_iter()
                .map(|answer| format!("{answer}\n")),
        )
        .collect();
    assert_eq!(String::from_utf8(output.stdout).unwrap(), expected);
}

#[test]
fn exact_char_and_position_adapters_execute_checked_source_and_replay_bytecode() {
    with_fixture(|fixture| {
        let engine = Engine::from_environment(fixture.environment.clone());
        let options = KVMap::new();
        let root = engine.logical_root(&options);
        let limits = EngineExecutionLimits::new(Budget::for_stack_bytes(STACK));
        let source = r#"
def seek : String → Char → String.Pos.Raw := String.Internal.posOf
def advance (s : String) (p : String.Pos.Raw) : String.Pos.Raw := String.Internal.next s p
#eval String.utf8ByteSize "é😀a"
#eval String.Pos.Raw.byteIdx (seek "aλ😀z" '😀')
#eval String.Internal.offsetOfPos "aλ😀z" (seek "aλ😀z" '😀')
#eval String.Pos.Raw.byteIdx (String.Internal.posOf "aλ😀z" 'x')
#eval String.Internal.offsetOfPos "L∃∀N" (String.Pos.Raw.mk 2)
#eval String.Internal.offsetOfPos "L∃∀N" (String.Pos.Raw.mk 50)
#eval String.Internal.extract "aλ😀z" (String.Pos.Raw.mk 1) (String.Pos.Raw.mk 7)
#eval String.Pos.Raw.byteIdx (advance "aλ😀z" (String.Pos.Raw.mk 1))
#eval String.Internal.pushn "x" 'λ' 3
#eval let find := String.Internal.posOf "aλ😀z"; String.Pos.Raw.byteIdx (find 'λ')
#eval let clip := String.Internal.extract "aλ😀z" (String.Pos.Raw.mk 1); clip (String.Pos.Raw.mk 3)
#eval let pad := String.Internal.pushn "pre" '😀'; pad 2
#eval String.Pos.Raw.byteIdx (String.Internal.posOf "λ\x00z" '\x00')
#eval String.Internal.pushn "unchanged" 'λ' 0
#eval String.Internal.foldl String.push "pre" "λ😀"
#eval if String.Internal.isEmpty "" then 42 else 0
"#;
        let run = || {
            engine
                .execute_source_commands_with_checks(source.as_bytes(), &options, limits)
                .unwrap_or_else(|error| panic!("checked native String adapters: {error:?}"))
                .into_complete()
                .unwrap()
        };
        let expected = [
            ClosedVmValue::Scalar(7),
            ClosedVmValue::Scalar(3),
            ClosedVmValue::Scalar(2),
            ClosedVmValue::Scalar(8),
            ClosedVmValue::Scalar(2),
            ClosedVmValue::Scalar(4),
            ClosedVmValue::String("λ😀".to_owned()),
            ClosedVmValue::Scalar(3),
            ClosedVmValue::String("xλλλ".to_owned()),
            ClosedVmValue::Scalar(1),
            ClosedVmValue::String("λ".to_owned()),
            ClosedVmValue::String("pre😀😀".to_owned()),
            ClosedVmValue::Scalar(2),
            ClosedVmValue::String("unchanged".to_owned()),
            ClosedVmValue::String("preλ😀".to_owned()),
            ClosedVmValue::Scalar(42),
        ];
        let first = run();
        let indices = &first.batch.source_evaluation_indices;
        assert_eq!(indices.len(), expected.len());
        let mut selected = BTreeSet::new();
        for (&index, expected) in indices.iter().zip(&expected) {
            let execution = &first.batch.executions[index];
            // #eval's auxiliary is unsafe at the pin (BuiltinEvalCommand.lean:92).
            assert_eq!(
                execution.checker.ground,
                CheckerAdmissionGround::UnsafeQuarantine
            );
            assert_eq!(
                closed_vm_value(&execution.exit).unwrap().as_ref(),
                Some(expected)
            );
            let program =
                flbc::decode_canonical(&execution.flbc_artifact, flbc::CodecLimits::default())
                    .unwrap();
            assert_eq!(
                flbc::encode_canonical(&program, flbc::CodecLimits::default()).unwrap(),
                execution.flbc_artifact
            );
            for instruction in program
                .functions()
                .iter()
                .flat_map(|function| &function.code)
            {
                if let Instruction::Intrinsic {
                    row,
                    argument_ownership,
                    result_ownership,
                    ..
                } = instruction
                    && Operation::ALL
                        .iter()
                        .any(|operation| *row == format!("extern:{}", operation.label()))
                {
                    assert!(
                        argument_ownership
                            .iter()
                            .all(|ownership| *ownership == ArgumentOwnership::Borrowed)
                    );
                    assert_eq!(*result_ownership, ResultOwnership::Owned);
                    assert_eq!(
                        (argument_ownership.clone(), *result_ownership),
                        generated_ownership(row, argument_ownership.len())
                    );
                    selected.insert(row.clone());
                }
            }
            let replay =
                execute_flbc_artifact(&execution.flbc_artifact, &options, Default::default())
                    .unwrap()
                    .into_complete()
                    .unwrap();
            assert_eq!(closed_vm_value(&replay).unwrap().as_ref(), Some(expected));
        }
        assert_eq!(
            selected,
            BOOTSTRAP
                .map(|operation| format!("extern:{}", operation.label()))
                .into_iter()
                .collect()
        );
        let repeated = run();
        for &index in indices {
            assert_eq!(
                first.batch.executions[index].flbc_artifact,
                repeated.batch.executions[index].flbc_artifact
            );
        }
        assert_eq!(engine.logical_root(&options), root);
    });
}

/// The position-indexed rows on "aλ😀z" (a@0, λ@1, 😀@3, z@7, size 8): a
/// multi-byte character, a position inside one, the end, and partial use.
/// The final expression explicitly folds the extracted multi-byte span. A proof
/// is a logical argument the native row never receives, so one axiom supplies
/// every hypothesis; evaluation never inspects it.
#[test]
fn positioned_adapters_execute_checked_source_and_replay_bytecode() {
    with_fixture(|fixture| {
        let engine = Engine::from_environment(fixture.environment.clone());
        let options = KVMap::new();
        let root = engine.logical_root(&options);
        let limits = EngineExecutionLimits::new(Budget::for_stack_bytes(STACK));
        let source = r#"
axiom proof {p : Prop} : p
#eval (String.Pos.Raw.get "aλ😀z" (String.Pos.Raw.mk 1)).toNat
#eval (String.Pos.Raw.get "aλ😀z" (String.Pos.Raw.mk 2)).toNat
#eval (String.Pos.Raw.get "aλ😀z" (String.Pos.Raw.mk 8)).toNat
#eval (String.Internal.get "aλ😀z" (String.Pos.Raw.mk 3)).toNat
#eval String.Pos.Raw.set "aλ😀z" (String.Pos.Raw.mk 3) 'é'
#eval String.Pos.Raw.set "aλ😀z" (String.Pos.Raw.mk 2) 'X'
#eval String.Pos.Raw.set "aλ😀z" (String.Pos.Raw.mk 8) 'X'
#eval (String.decodeChar "aλ😀z" 3 proof).toNat
#eval (String.decodeChar "aλ😀z" 8 proof).toNat
#eval (String.getUTF8Byte "aλ😀z" (String.Pos.Raw.mk 1) proof).toNat
#eval (String.Pos.Raw.next' "aλ😀z" (String.Pos.Raw.mk 3) proof).byteIdx
#eval (String.Pos.Raw.next' "aλ😀z" (String.Pos.Raw.mk 4) proof).byteIdx
#eval String.Pos.Raw.extract "aλ😀z" (String.Pos.Raw.mk 1) (String.Pos.Raw.mk 7)
#eval @String.Pos.set "aλ😀z" (String.Pos.mk (String.Pos.Raw.mk 1) proof) 'X' proof
#eval @String.extract "aλ😀z" (String.Pos.mk (String.Pos.Raw.mk 1) proof) (String.Pos.mk (String.Pos.Raw.mk 7) proof)
#eval let get := String.Pos.Raw.get "aλ😀z"; (get (String.Pos.Raw.mk 7)).toNat
#eval let set := String.Pos.Raw.set; set "abc" (String.Pos.Raw.mk 1) 'B'
#eval (String.get "aλ😀z" (String.Pos.Raw.mk 3)).toNat
#eval (String.get' "aλ😀z" (String.Pos.Raw.mk 1) proof).toNat
#eval (String.Pos.Raw.get' "aλ😀z" (String.Pos.Raw.mk 7) proof).toNat
#eval (String.next' "aλ😀z" (String.Pos.Raw.mk 1) proof).byteIdx
#eval (@String.Pos.next "aλ😀z" (String.Pos.mk (String.Pos.Raw.mk 3) proof) proof).offset.byteIdx
#eval (@String.Pos.next "aλ😀z" (String.Pos.mk (String.Pos.Raw.mk 4) proof) proof).offset.byteIdx
#eval String.set "aλ😀z" (String.Pos.Raw.mk 1) 'L'
#eval String.set "aλ😀z" (String.Pos.Raw.mk 4) 'L'
#eval (String.getUtf8Byte "aλ😀z" (String.Pos.Raw.mk 3) proof).toNat
#eval (String.Internal.getUTF8Byte "aλ😀z" 2 proof).toNat
#eval let next := @String.Pos.next "aλ😀z"; (next (String.Pos.mk (String.Pos.Raw.mk 0) proof) proof).offset.byteIdx
#eval String.Internal.foldl String.push ">" (String.Pos.Raw.extract "aλ😀z" (String.Pos.Raw.mk 1) (String.Pos.Raw.mk 7))
"#;
        let run = || {
            engine
                .execute_source_commands_with_checks(source.as_bytes(), &options, limits)
                .unwrap_or_else(|error| panic!("checked positioned String adapters: {error:?}"))
                .into_complete()
                .unwrap()
        };
        let text = |value: &str| ClosedVmValue::String(value.to_owned());
        let expected = [
            ClosedVmValue::Scalar(955),
            ClosedVmValue::Scalar(65),
            ClosedVmValue::Scalar(65),
            ClosedVmValue::Scalar(128_512),
            text("aλéz"),
            text("aλ😀z"),
            text("aλ😀z"),
            ClosedVmValue::Scalar(128_512),
            ClosedVmValue::Scalar(0),
            ClosedVmValue::Scalar(206),
            ClosedVmValue::Scalar(7),
            ClosedVmValue::Scalar(5),
            text("λ😀"),
            text("aX😀z"),
            text("λ😀"),
            ClosedVmValue::Scalar(122),
            text("aBc"),
            // The deprecated aliases, each its own declaration and row.
            ClosedVmValue::Scalar(128_512),
            ClosedVmValue::Scalar(955),
            ClosedVmValue::Scalar(122),
            ClosedVmValue::Scalar(3),
            ClosedVmValue::Scalar(7),
            ClosedVmValue::Scalar(5),
            text("aL😀z"),
            text("aλ😀z"),
            ClosedVmValue::Scalar(240),
            ClosedVmValue::Scalar(187),
            ClosedVmValue::Scalar(1),
            text(">λ😀"),
        ];
        let first = run();
        let indices = &first.batch.source_evaluation_indices;
        assert_eq!(indices.len(), expected.len());
        let mut selected = BTreeSet::new();
        for (&index, expected) in indices.iter().zip(&expected) {
            let execution = &first.batch.executions[index];
            assert_eq!(
                execution.checker.ground,
                CheckerAdmissionGround::UnsafeQuarantine
            );
            assert_eq!(
                closed_vm_value(&execution.exit).unwrap().as_ref(),
                Some(expected)
            );
            let program =
                flbc::decode_canonical(&execution.flbc_artifact, flbc::CodecLimits::default())
                    .unwrap();
            assert_eq!(
                flbc::encode_canonical(&program, flbc::CodecLimits::default()).unwrap(),
                execution.flbc_artifact
            );
            for instruction in program
                .functions()
                .iter()
                .flat_map(|function| &function.code)
            {
                if let Instruction::Intrinsic {
                    row,
                    argument_ownership,
                    result_ownership,
                    ..
                } = instruction
                    && Operation::ALL
                        .iter()
                        .any(|operation| *row == format!("extern:{}", operation.label()))
                {
                    // Each operand keeps its own row's disposition: `set`'s
                    // String is owned and its Char a `value`; `get` returns one.
                    assert_eq!(
                        (argument_ownership.clone(), *result_ownership),
                        generated_ownership(row, argument_ownership.len()),
                        "{row}"
                    );
                    selected.insert(row.clone());
                }
            }
            let replay =
                execute_flbc_artifact(&execution.flbc_artifact, &options, Default::default())
                    .unwrap()
                    .into_complete()
                    .unwrap();
            assert_eq!(closed_vm_value(&replay).unwrap().as_ref(), Some(expected));
        }
        assert_eq!(
            selected,
            Operation::ALL
                .into_iter()
                .filter(|operation| {
                    !BOOTSTRAP.contains(operation)
                        && !SUBSTRING.contains(operation)
                        && !CHECKED_TEXT.contains(operation)
                        && !CALLBACKS.contains(operation)
                })
                .map(|operation| format!("extern:{}", operation.label()))
                .chain(["extern:String.Internal.foldl".to_owned()])
                .collect()
        );
        let repeated = run();
        for &index in indices {
            assert_eq!(
                first.batch.executions[index].flbc_artifact,
                repeated.batch.executions[index].flbc_artifact
            );
        }
        assert_eq!(engine.logical_root(&options), root);

        // Past the terminator the pin's fast reads are undefined behavior.
        // Here they stop with a typed range refusal, never a guessed value.
        for call in [
            "(String.decodeChar \"aλ😀z\" 9 proof).toNat",
            "(String.getUTF8Byte \"aλ😀z\" (String.Pos.Raw.mk 9) proof).toNat",
            "(String.Pos.Raw.next' \"aλ😀z\" (String.Pos.Raw.mk 9) proof).byteIdx",
            "(String.get' \"aλ😀z\" (String.Pos.Raw.mk 9) proof).toNat",
            "(String.Pos.Raw.get' \"aλ😀z\" (String.Pos.Raw.mk 9) proof).toNat",
            "(String.next' \"aλ😀z\" (String.Pos.Raw.mk 9) proof).byteIdx",
            "(@String.Pos.next \"aλ😀z\" (String.Pos.mk (String.Pos.Raw.mk 9) proof) proof).offset.byteIdx",
            "(String.getUtf8Byte \"aλ😀z\" (String.Pos.Raw.mk 9) proof).toNat",
            "(String.Internal.getUTF8Byte \"aλ😀z\" 9 proof).toNat",
        ] {
            let source = format!("axiom proof {{p : Prop}} : p\n#eval {call}\n");
            let complete = engine
                .execute_source_commands_with_checks(source.as_bytes(), &options, limits)
                .unwrap()
                .into_complete()
                .unwrap();
            let execution = &complete.batch.executions[complete.batch.source_evaluation_indices[0]];
            assert!(
                matches!(
                    &execution.exit,
                    VmExit::Refused {
                        refusal: fln_vm::interpreter::VmRefusal::ArrayIndexOutOfBounds {
                            index: 9,
                            size: 9
                        },
                        ..
                    }
                ),
                "{call}: {:?}",
                execution.exit
            );
        }
    });
}

/// These answers follow the pinned exported Lean helpers, including the
/// surprising empty-slice front, invalid byte positions, and reads beyond the
/// slice stop. Source records keep Pos.Raw fields; only the private native
/// record has plain Nat offsets.
#[test]
fn substring_adapters_preserve_unicode_bounds_partial_calls_and_replay() {
    with_fixture(|fixture| {
        let engine = Engine::from_environment(fixture.environment.clone());
        let options = KVMap::new();
        let root = engine.logical_root(&options);
        let limits = EngineExecutionLimits::new(Budget::for_stack_bytes(STACK));
        let source = r#"
def middle : Substring.Raw := Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 1) (String.Pos.Raw.mk 7)
def first : Substring.Raw := Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 1) (String.Pos.Raw.mk 3)
def empty : Substring.Raw := Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 3) (String.Pos.Raw.mk 3)
def badStart : Substring.Raw := Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 2) (String.Pos.Raw.mk 7)
def badStop : Substring.Raw := Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 1) (String.Pos.Raw.mk 4)
#eval (String.Internal.front "λ😀").toNat
#eval (String.Internal.front "").toNat
#eval (String.Internal.front "\x00z").toNat
#eval (String.Pos.Raw.Internal.min (String.Pos.Raw.mk 8) (String.Pos.Raw.mk 3)).byteIdx
#eval (String.Pos.Raw.Internal.min (String.Pos.Raw.mk 3000000000000000000000000000000) (String.Pos.Raw.mk 3)).byteIdx
#eval (String.Pos.Raw.Internal.sub (String.Pos.Raw.mk 8) (String.Pos.Raw.mk 3)).byteIdx
#eval (String.Pos.Raw.Internal.sub (String.Pos.Raw.mk 3) (String.Pos.Raw.mk 8)).byteIdx
#eval Substring.Raw.Internal.toString middle
#eval Substring.Raw.Internal.toString badStart
#eval Substring.Raw.Internal.toString badStop
#eval Substring.Raw.Internal.toString (Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 7) (String.Pos.Raw.mk 1))
#eval Substring.Raw.Internal.toString (Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 99) (String.Pos.Raw.mk 100))
#eval Substring.Raw.Internal.toString (Substring.Raw.Internal.drop middle 0)
#eval Substring.Raw.Internal.toString (Substring.Raw.Internal.drop middle 1)
#eval Substring.Raw.Internal.toString (Substring.Raw.Internal.drop middle 100)
#eval (Substring.Raw.Internal.drop middle 1).startPos.byteIdx
#eval (Substring.Raw.Internal.drop middle 1).stopPos.byteIdx
#eval (Substring.Raw.Internal.drop middle 1).str
#eval (Substring.Raw.Internal.front middle).toNat
#eval (Substring.Raw.Internal.front empty).toNat
#eval (Substring.Raw.Internal.front badStart).toNat
#eval Substring.Raw.Internal.toString (Substring.Raw.Internal.extract middle (String.Pos.Raw.mk 2) (String.Pos.Raw.mk 6))
#eval (Substring.Raw.Internal.extract middle (String.Pos.Raw.mk 4) (String.Pos.Raw.mk 2)).str
#eval Substring.Raw.Internal.toString (Substring.Raw.Internal.extract middle (String.Pos.Raw.mk 0) (String.Pos.Raw.mk 99))
#eval if Substring.Raw.Internal.beq middle (Substring.Raw.mk "λ😀" (String.Pos.Raw.mk 0) (String.Pos.Raw.mk 6)) then 42 else 0
#eval if Substring.Raw.Internal.beq badStart empty then 42 else 0
#eval if Substring.Raw.Internal.beq middle first then 0 else 42
#eval if Substring.Raw.Internal.isEmpty middle then 0 else 42
#eval if Substring.Raw.Internal.isEmpty empty then 42 else 0
#eval if Substring.Raw.Internal.isEmpty (Substring.Raw.mk "aλ😀z" (String.Pos.Raw.mk 7) (String.Pos.Raw.mk 1)) then 42 else 0
#eval (Substring.Raw.Internal.get first (String.Pos.Raw.mk 0)).toNat
#eval (Substring.Raw.Internal.get first (String.Pos.Raw.mk 1)).toNat
#eval (Substring.Raw.Internal.get first (String.Pos.Raw.mk 2)).toNat
#eval (Substring.Raw.Internal.get first (String.Pos.Raw.mk 6)).toNat
#eval (Substring.Raw.Internal.get first (String.Pos.Raw.mk 99)).toNat
#eval (Substring.Raw.Internal.prev middle (String.Pos.Raw.mk 0)).byteIdx
#eval (Substring.Raw.Internal.prev middle (String.Pos.Raw.mk 6)).byteIdx
#eval (Substring.Raw.Internal.prev middle (String.Pos.Raw.mk 7)).byteIdx
#eval (Substring.Raw.Internal.prev middle (String.Pos.Raw.mk 99)).byteIdx
#eval let drop := Substring.Raw.Internal.drop middle; Substring.Raw.Internal.toString (drop 1)
#eval let extract := Substring.Raw.Internal.extract middle (String.Pos.Raw.mk 2); Substring.Raw.Internal.toString (extract (String.Pos.Raw.mk 6))
#eval let get := Substring.Raw.Internal.get first; (get (String.Pos.Raw.mk 2)).toNat
#eval let same := Substring.Raw.Internal.beq middle; if same middle then 42 else 0
"#;
        let text = |value: &str| ClosedVmValue::String(value.to_owned());
        let scalar = ClosedVmValue::Scalar;
        let expected = [
            scalar(955),
            scalar(65),
            scalar(0),
            scalar(3),
            scalar(3),
            scalar(5),
            scalar(0),
            text("λ😀"),
            text(""),
            text("λ😀z"),
            text(""),
            text(""),
            text("λ😀"),
            text("😀"),
            text(""),
            scalar(3),
            scalar(7),
            text("aλ😀z"),
            scalar(955),
            scalar(128_512),
            scalar(65),
            text("😀"),
            text(""),
            text("λ😀"),
            scalar(42),
            scalar(42),
            scalar(42),
            scalar(42),
            scalar(42),
            scalar(42),
            scalar(955),
            scalar(65),
            scalar(128_512),
            scalar(122),
            scalar(65),
            scalar(0),
            scalar(2),
            scalar(6),
            scalar(98),
            text("😀"),
            text("😀"),
            scalar(128_512),
            scalar(42),
        ];
        let complete = engine
            .execute_source_commands_with_checks(source.as_bytes(), &options, limits)
            .unwrap_or_else(|error| panic!("checked native Substring adapters: {error:?}"))
            .into_complete()
            .unwrap();
        let indices = &complete.batch.source_evaluation_indices;
        assert_eq!(indices.len(), expected.len());
        let mut selected = BTreeSet::new();
        for (&index, expected) in indices.iter().zip(&expected) {
            let execution = &complete.batch.executions[index];
            assert_eq!(
                execution.checker.ground,
                CheckerAdmissionGround::UnsafeQuarantine
            );
            assert_eq!(
                closed_vm_value(&execution.exit).unwrap().as_ref(),
                Some(expected)
            );
            let program =
                flbc::decode_canonical(&execution.flbc_artifact, flbc::CodecLimits::default())
                    .unwrap();
            assert_eq!(
                flbc::encode_canonical(&program, flbc::CodecLimits::default()).unwrap(),
                execution.flbc_artifact
            );
            for instruction in program
                .functions()
                .iter()
                .flat_map(|function| &function.code)
            {
                if let Instruction::Intrinsic {
                    row,
                    argument_ownership,
                    result_ownership,
                    ..
                } = instruction
                    && SUBSTRING
                        .iter()
                        .any(|operation| *row == format!("extern:{}", operation.label()))
                {
                    assert_eq!(
                        (argument_ownership.clone(), *result_ownership),
                        generated_ownership(row, argument_ownership.len())
                    );
                    assert_eq!(
                        *result_ownership,
                        ResultOwnership::Owned,
                        "Bootstrap helpers box their results"
                    );
                    selected.insert(row.clone());
                }
            }
            let replay =
                execute_flbc_artifact(&execution.flbc_artifact, &options, Default::default())
                    .unwrap()
                    .into_complete()
                    .unwrap();
            assert_eq!(closed_vm_value(&replay).unwrap().as_ref(), Some(expected));
        }
        assert_eq!(
            selected,
            SUBSTRING
                .map(|operation| format!("extern:{}", operation.label()))
                .into_iter()
                .collect()
        );
        assert_eq!(engine.logical_root(&options), root);
    });
}

#[test]
fn folded_source_callbacks_capture_strings_partially_apply_and_replay_unicode() {
    with_fixture(|fixture| {
        let engine = Engine::from_environment(fixture.environment.clone());
        let options = KVMap::new();
        let original_root = engine.logical_root(&options);
        let limits = EngineExecutionLimits::new(Budget::for_stack_bytes(STACK));
        let source = r#"
#eval String.Internal.foldl String.push "" "Aλ😀é\x00"
#eval String.Internal.foldl (fun acc c => String.push (String.push acc c) c) "" "λ😀"
#eval let suffix := "!"; String.Internal.foldl (fun acc c => String.Internal.append (String.push acc c) suffix) "pre" "aλ"
#eval let fold := String.Internal.foldl; fold String.push "pre" "λ😀"
#eval let fold := String.Internal.foldl String.push "pre"; fold "λ😀"
#eval String.Internal.foldl (fun acc c => String.push acc c) "initial" ""
#eval let isEmpty := String.Internal.isEmpty; if isEmpty "" then 42 else 0
#eval let isEmpty := String.Internal.isEmpty; if isEmpty "\x00" then 0 else 42
#eval if String.Internal.isEmpty "λ😀" then 0 else 42
"#;
        let expected = [
            ClosedVmValue::String("Aλ😀é\0".to_owned()),
            ClosedVmValue::String("λλ😀😀".to_owned()),
            ClosedVmValue::String("prea!λ!".to_owned()),
            ClosedVmValue::String("preλ😀".to_owned()),
            ClosedVmValue::String("preλ😀".to_owned()),
            ClosedVmValue::String("initial".to_owned()),
            ClosedVmValue::Scalar(42),
            ClosedVmValue::Scalar(42),
            ClosedVmValue::Scalar(42),
        ];
        let execute = || {
            engine
                .execute_source_commands_with_checks(source.as_bytes(), &options, limits)
                .unwrap_or_else(|error| panic!("captured/partial native String fold: {error:?}"))
                .into_complete()
                .unwrap()
        };
        let first = execute();
        assert_eq!(first.batch.source_evaluation_indices.len(), expected.len());
        for (&index, expected) in first.batch.source_evaluation_indices.iter().zip(&expected) {
            let execution = &first.batch.executions[index];
            assert_eq!(
                execution.checker.ground,
                CheckerAdmissionGround::UnsafeQuarantine
            );
            assert_eq!(
                closed_vm_value(&execution.exit).unwrap().as_ref(),
                Some(expected)
            );
            let decoded =
                flbc::decode_canonical(&execution.flbc_artifact, Default::default()).unwrap();
            assert_eq!(
                flbc::encode_canonical(&decoded, Default::default()).unwrap(),
                execution.flbc_artifact
            );
            let replay =
                execute_flbc_artifact(&execution.flbc_artifact, &options, Default::default())
                    .unwrap()
                    .into_complete()
                    .unwrap();
            assert_eq!(closed_vm_value(&replay).unwrap().as_ref(), Some(expected));
        }
        let retry = execute();
        for &index in &first.batch.source_evaluation_indices {
            assert_eq!(
                first.batch.executions[index].flbc_artifact,
                retry.batch.executions[index].flbc_artifact
            );
        }
        assert_eq!(engine.logical_root(&options), original_root);
    });
}

#[test]
fn empty_source_fold_keeps_all_three_strict_operands_without_calling_the_callback() {
    with_fixture(|fixture| {
        let engine = Engine::from_environment(fixture.environment.clone());
        let options = KVMap::new();
        let original_root = engine.logical_root(&options);
        let limits = EngineExecutionLimits::new(Budget::for_stack_bytes(STACK));
        let unused = |callback_cost: u64, initial_cost: u64, input_cost: u64, body_cost: u64| {
            format!(
                "def spend (n : Nat) : Nat := match n with | .zero => 0 | .succ k => spend k + 1\n\
                 #eval String.Internal.foldl \
                 (let prepared : Nat := spend {callback_cost}; fun acc c => let visited : Nat := spend {body_cost}; String.push acc c) \
                 (let prepared : Nat := spend {initial_cost}; \"base\") \
                 (let prepared : Nat := spend {input_cost}; \"\")\n"
            )
        };
        // Keep the callback producer live by capturing its result. The
        // callback body itself must stay dormant until the input is nonempty.
        let source = |[callback, initial, input, body]: [u64; 4]| {
            format!(
                "def spend (n : Nat) : Nat := match n with | .zero => 0 | .succ k => spend k + 1\n\
                 #eval String.Internal.foldl \
                 (let prepared : Nat := spend {callback}; fun acc c => if Nat.beq prepared (spend {body}) then acc else String.push acc c) \
                 (if Nat.beq (spend {initial}) 1 then \"changed\" else \"base\") \
                 (if Nat.beq (spend {input}) 1 then \"x\" else \"\")\n"
            )
        };
        let execute = |source: String, expected: &str| {
            let complete = engine
                .execute_source_commands_with_checks(source.as_bytes(), &options, limits)
                .unwrap_or_else(|error| panic!("strict native String fold {source}: {error:?}"))
                .into_complete()
                .unwrap();
            let index = *complete.batch.source_evaluation_indices.last().unwrap();
            let execution = &complete.batch.executions[index];
            assert_eq!(
                execution.checker.ground,
                CheckerAdmissionGround::UnsafeQuarantine
            );
            assert_eq!(
                closed_vm_value(&execution.exit).unwrap(),
                Some(ClosedVmValue::String(expected.to_owned()))
            );
            let VmExit::Returned(result) = &execution.exit else {
                panic!("the empty fold must return its initialized String");
            };
            let replay =
                execute_flbc_artifact(&execution.flbc_artifact, &options, Default::default())
                    .unwrap()
                    .into_complete()
                    .unwrap();
            assert_eq!(
                closed_vm_value(&replay).unwrap(),
                Some(ClosedVmValue::String(expected.to_owned()))
            );
            let VmExit::Returned(replayed) = replay else {
                panic!("the fold artifact must return a String");
            };
            assert_eq!(result.usage.steps, replayed.usage.steps);
            result.usage.steps
        };
        let dead = execute(unused(0, 0, 0, 0), "base");
        for [a, b, c, d] in [[0, 0, 0, 30], [30, 0, 0, 0], [0, 30, 0, 0], [0, 0, 30, 0]] {
            assert_eq!(execute(unused(a, b, c, d), "base"), dead);
        }
        execute(source([0, 1, 0, 0]), "changed");
        execute(source([0, 0, 1, 1]), "basex");
        execute(source([1, 0, 1, 1]), "base");
        let idle = execute(source([0, 0, 0, 0]), "base");
        assert_eq!(
            execute(source([0, 0, 0, 30]), "base"),
            idle,
            "an empty input never executes the callback body"
        );
        for costs in [[30, 0, 0, 0], [0, 30, 0, 0], [0, 0, 30, 0]] {
            let busy = execute(source(costs), "base");
            assert!(
                busy > idle + 30,
                "strict source operand disappeared: {costs:?}, {idle} vs {busy}"
            );
            let mut bounded = limits;
            bounded.vm.max_steps = idle;
            let source = source(costs);
            assert!(matches!(
                engine
                    .execute_source_commands_with_checks(source.as_bytes(), &options, bounded)
                    .unwrap(),
                Outcome::Inconclusive(stop) if matches!(&stop.cause,
                    InconclusiveCause::ResourceExhausted { usage }
                        if usage.reason == ResourceReason::ExecutionSteps
                            && usage.allowed == idle && usage.observed == idle + 1)
            ));
        }
        assert_eq!(engine.logical_root(&options), original_root);
    });
}

#[test]
fn missing_foreign_and_changed_dependencies_never_acquire_native_authority() {
    with_fixture(|fixture| {
        for operation in Operation::ALL {
            let requested = operation.source_name();
            let missing = rebuild(fixture, None, Some(&requested));
            assert!(!matches(&missing, operation).unwrap());
            let changed = externs::register(
                &fixture.environment,
                &requested,
                vec![ExternEntry::Standard {
                    backend: name("all"),
                    symbol: "foreign_string_operation".to_owned(),
                }],
            )
            .unwrap();
            assert!(matches(&changed, operation).is_err());
            let position_only = matches!(operation, Operation::PosMin | Operation::PosSub);
            let representation = if position_only {
                // These two rows operate on raw offsets alone. Their exact
                // pin closures bind Pos.Raw's constructor, not any String.
                assert!(
                    matches(
                        &rebuild(fixture, Some(&name("String.ofByteArray")), None),
                        operation
                    )
                    .unwrap(),
                    "raw position arithmetic does not depend on a String representation"
                );
                name("String.Pos.Raw.mk")
            } else {
                name("String.ofByteArray")
            };
            for target in [requested.clone(), representation, name("Nat.succ")] {
                let result = matches(&rebuild(fixture, Some(&target), None), operation);
                if target == requested {
                    assert!(
                        !result.unwrap(),
                        "removing the root also removes its required extern"
                    );
                } else {
                    assert!(
                        result.is_err(),
                        "{} omitted {}",
                        operation.label(),
                        target.to_display_string()
                    );
                }
            }
        }
        for target in [
            "Char.mk",
            "UInt32.ofBitVec",
            "BitVec.ofFin",
            "Fin.mk",
            "String.Pos.Raw.mk",
        ] {
            let target = name(target);
            let mut altered = fixture.environment.find(&target).unwrap().clone();
            let ConstantInfo::Ctor(value) = &mut altered else {
                unreachable!()
            };
            value.num_fields += 1;
            let changed = rebuild(fixture, Some(&target), None)
                .add_decl(altered)
                .unwrap();
            assert!(matches(&changed, Operation::PosOf).is_err());
        }
        for (target, operation) in [
            ("UInt64.ofBitVec", Operation::Hash),
            ("String.Slice.mk", Operation::SliceHash),
            ("Option.some", Operation::RawGetOption),
            ("Decidable.intro", Operation::SliceLt),
        ] {
            let target = name(target);
            let mut altered = fixture.environment.find(&target).unwrap().clone();
            let ConstantInfo::Ctor(value) = &mut altered else {
                unreachable!()
            };
            value.num_fields += 1;
            let changed = rebuild(fixture, Some(&target), None)
                .add_decl(altered)
                .unwrap();
            assert!(matches(&changed, operation).is_err());
        }
        // Both pattern definitions must still have the exact pinned bodies,
        // even when the actual constructor above is intact.
        for pattern in ["Decidable.isFalse", "Decidable.isTrue"] {
            let target = name(pattern);
            let mut altered = fixture.environment.find(&target).unwrap().clone();
            let ConstantInfo::Defn(value) = &mut altered else {
                panic!("expected the pinned {pattern} definition");
            };
            value.value = Expr::const_(name("Bool.false"), vec![]);
            let changed = rebuild(fixture, Some(&target), None)
                .add_decl(altered)
                .unwrap();
            assert!(matches(&changed, Operation::SliceLt).is_err());
        }
        for operation in [Operation::RawGetOption, Operation::GetOption] {
            assert!(
                matches(
                    &rebuild(fixture, Some(&name("Option.rec")), None),
                    operation,
                )
                .is_err(),
                "the optional-character bridge pins its own eliminator"
            );
        }
        let foreign_helper = externs::register(
            &fixture.environment,
            &name("String.toByteArray"),
            vec![ExternEntry::Opaque],
        )
        .unwrap();
        assert!(matches(&foreign_helper, Operation::ByteSize).is_err());
        assert!(matches(&fixture.environment, Operation::PosOf).unwrap());
    });
}

#[test]
fn imported_byte_size_and_hash_execute_with_the_actual_prelude_alone() {
    with_fixture(|fixture| {
        for operation in Operation::ALL
            .into_iter()
            .filter(|operation| !matches!(operation, Operation::ByteSize | Operation::Hash))
        {
            assert!(!fixture.prelude.contains(&operation.source_name()));
        }
        assert!(matches(&fixture.prelude, Operation::ByteSize).unwrap());
        assert!(matches(&fixture.prelude, Operation::Hash).unwrap());
        let engine = Engine::from_environment(fixture.prelude.clone());
        let options = KVMap::new();
        let root = engine.logical_root(&options);
        // No UInt64.toNat declaration or broader numeric module is required:
        // the word retains its own logical UInt64/BitVec/Fin representation.
        let source = "#eval let bytes := String.utf8ByteSize; bytes \"é😀a\"\n\
                      #eval (String.hash \"\").toBitVec.toFin.val";
        let run = engine
            .execute_source_commands_with_checks(
                source.as_bytes(),
                &options,
                EngineExecutionLimits::new(Budget::for_stack_bytes(STACK)),
            )
            .unwrap()
            .into_complete()
            .unwrap();
        let execution = &run.batch.executions[run.batch.source_evaluation_indices[0]];
        assert_eq!(
            closed_vm_value(&execution.exit).unwrap(),
            Some(ClosedVmValue::Scalar(7))
        );
        let replay = execute_flbc_artifact(&execution.flbc_artifact, &options, Default::default())
            .unwrap()
            .into_complete()
            .unwrap();
        assert_eq!(
            closed_vm_value(&replay).unwrap(),
            Some(ClosedVmValue::Scalar(7))
        );
        let execution = &run.batch.executions[run.batch.source_evaluation_indices[1]];
        let hash = Some(ClosedVmValue::NonnegativeMpz(
            "9877294847684254529".to_owned(),
        ));
        assert_eq!(closed_vm_value(&execution.exit).unwrap(), hash);
        let replay = execute_flbc_artifact(&execution.flbc_artifact, &options, Default::default())
            .unwrap()
            .into_complete()
            .unwrap();
        assert_eq!(closed_vm_value(&replay).unwrap(), hash);
        assert_eq!(engine.logical_root(&options), root);
    });
}

#[test]
fn existing_byte_size_seed_keeps_its_valid_and_foreign_extern_behavior() {
    let options = KVMap::new();
    let base = Engine::builder()
        .build_with_source_seed(EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)))
        .unwrap()
        .into_complete()
        .unwrap();
    let requested = Operation::ByteSize.source_name();
    assert!(source_intrinsic_binding(base.environment(), &requested).is_some());
    for symbol in ["lean_string_utf8_byte_size", "foreign_byte_size"] {
        let engine = Engine::from_environment(
            externs::register(
                base.environment(),
                &requested,
                vec![ExternEntry::Standard {
                    backend: name("all"),
                    symbol: symbol.to_owned(),
                }],
            )
            .unwrap(),
        );
        let result = engine.execute_source_commands_with_checks(
            b"#eval String.utf8ByteSize \"abcdefg\"",
            &options,
            EngineExecutionLimits::new(Budget::for_stack_bytes(STACK)),
        );
        if symbol == "foreign_byte_size" {
            assert!(result.is_err());
        } else {
            let result = result.unwrap().into_complete().unwrap();
            assert_eq!(
                closed_vm_value(
                    &result.batch.executions[result.batch.source_evaluation_indices[0]].exit
                )
                .unwrap(),
                Some(ClosedVmValue::Scalar(7))
            );
        }
    }
}

#[test]
fn every_operation_remains_bounded_with_clean_retry() {
    with_fixture(|fixture| {
        for operation in Operation::ALL {
            let mut work = 0;
            assert!(
                contract_matches(
                    &fixture.environment,
                    operation,
                    &mut VerifiedDependencies::default(),
                    &mut None,
                    &mut work,
                    IngressLimits::default()
                )
                .unwrap()
            );
            assert!(work > 0);
            assert!(matches!(
                contract_matches(
                    &fixture.environment,
                    operation,
                    &mut VerifiedDependencies::default(),
                    &mut None,
                    &mut 0,
                    IngressLimits {
                        max_nodes: work - 1,
                        ..IngressLimits::default()
                    }
                ),
                Err(IngressError::ResourceLimit { .. })
            ));
            assert!(matches(&fixture.environment, operation).unwrap());
        }
    });
}

fn changed_body(operation: Operation, info: ConstantInfo) -> Declaration {
    let c = |label| Expr::const_(name(label), vec![]);
    let answer = Expr::lit(Literal::Nat(NatLit::from_u64(42)));
    let mut body = match operation.result() {
        Domain::Nat => answer,
        Domain::String => Expr::lit(Literal::Str("counterfeit".to_owned())),
        Domain::Position => Expr::app(c("String.Pos.Raw.mk"), answer),
        Domain::Substring => [
            Expr::lit(Literal::Str("counterfeit".to_owned())),
            Expr::app(c("String.Pos.Raw.mk"), answer.clone()),
            Expr::app(c("String.Pos.Raw.mk"), answer),
        ]
        .into_iter()
        .fold(c("Substring.Raw.mk"), Expr::app),
        Domain::Bool => c("Bool.true"),
        Domain::Char => Expr::app(c("Char.ofNat"), answer),
        Domain::Byte => Expr::app(c("UInt8.ofNat"), answer),
        Domain::OptionalChar => Expr::app(
            Expr::const_(name("Option.none"), vec![Level::zero()]),
            c("Char"),
        ),
        Domain::Word64 => Expr::app(c("UInt64.ofNat"), answer),
        Domain::Decision => {
            let mut telescope = &info.constant_val().type_;
            for _ in operation.domains() {
                let ExprNode::ForallE { body, .. } = telescope.node() else {
                    unreachable!("the actual decision telescope")
                };
                telescope = body;
            }
            let ExprNode::App { a: proposition, .. } = telescope.node() else {
                unreachable!("the actual Decidable result")
            };
            Expr::app(c("Classical.propDecidable"), proposition.clone())
        }
        // `String.Pos.next` under its `s`, `pos` and `h` binders: `pos` itself.
        Domain::StringPosition => Expr::bvar(1).unwrap(),
        _ => unreachable!(),
    };
    if operation.dependent() {
        // Positions and proofs mention earlier binders: keep the telescope.
        let mut binders = Vec::new();
        let mut telescope = &info.constant_val().type_;
        for _ in operation.domains() {
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = telescope.node()
            else {
                unreachable!("the checked telescope binds every domain")
            };
            binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
            telescope = body;
        }
        for (binder_name, binder_type, binder_info) in binders.into_iter().rev() {
            body = Expr::lam(binder_name, binder_type, body, binder_info);
        }
    } else {
        for domain in operation.domains().iter().rev() {
            body = Expr::lam(
                Name::anonymous(),
                domain.source_type(),
                body,
                BinderInfo::Default,
            );
        }
    }
    match info {
        ConstantInfo::Defn(mut value) => {
            value.value = body;
            Declaration::Defn(value)
        }
        ConstantInfo::Opaque(mut value) => {
            value.value = body;
            Declaration::Opaque(value)
        }
        _ => unreachable!(),
    }
}

#[test]
fn well_typed_counterfeit_bodies_and_reserved_native_names_are_refused() {
    with_fixture(|fixture| {
        let options = KVMap::new();
        let limits = EngineExecutionLimits::new(Budget::for_stack_bytes(STACK));
        for operation in Operation::ALL {
            let requested = operation.source_name();
            let original = fixture.environment.find(&requested).unwrap().clone();
            let changed = Engine::from_environment(rebuild(fixture, Some(&requested), None))
                .admit_declaration(
                    changed_body(operation, original),
                    &options,
                    EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)),
                )
                .expect("the changed implementation remains well typed")
                .into_complete()
                .unwrap()
                .engine;
            let changed = Engine::from_environment(
                externs::register(
                    changed.environment(),
                    &requested,
                    fixture.externs[&requested].clone(),
                )
                .unwrap(),
            );
            assert!(matches(changed.environment(), operation).is_err());
            let root = changed.logical_root(&options);
            // `@` keeps an implicit String an argument of the reference.
            let explicit = if operation.dependent() { "@" } else { "" };
            let source = format!("def refusedNative := {explicit}{}", operation.label());
            assert!(
                changed
                    .execute_source_commands_with_checks(source.as_bytes(), &options, limits)
                    .is_err()
            );
            assert_eq!(changed.logical_root(&options), root);

            let collision = Declaration::Defn(DefinitionVal {
                base: ConstantVal {
                    name: operation.primitive(),
                    level_params: vec![],
                    type_: Expr::const_(name("Nat"), vec![]),
                },
                value: Expr::lit(Literal::Nat(NatLit::from_u64(0))),
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: vec![operation.primitive()],
            });
            let occupied = Engine::from_environment(fixture.environment.clone())
                .admit_declaration(
                    collision,
                    &options,
                    EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)),
                )
                .unwrap()
                .into_complete()
                .unwrap()
                .engine;
            assert!(
                occupied
                    .execute_source_commands_with_checks(source.as_bytes(), &options, limits)
                    .is_err(),
                "a user declaration cannot impersonate the private scalar primitive"
            );
        }
    });
}

/// Compile a closed term along the runtime's own path after admission:
/// preparation, the executable closure, callable interfaces, FIR ingress and
/// the VM. Checked source cannot contain a malformed projection, so the
/// term is built here and never reaches a checker or an environment.
fn execute_unchecked(
    environment: &Environment,
    term: &Expr,
    type_: &Expr,
) -> Result<ClosedVmValue, IngressError> {
    let limits = IngressLimits::default();
    let mut preparation = crate::runtime::Preparation::new(environment, limits);
    let runtime_type = preparation.normalize_type(type_)?;
    let root = preparation.root_result(&runtime_type);
    let expression = preparation.expression_at_type(term, Some(type_.clone()))?;
    let mut catalog =
        crate::executable_dependencies(environment, &expression, limits, &mut preparation)?;
    preparation.refine_expression_captures(&expression)?;
    let interfaces =
        preparation.finalize_callables(&mut catalog.functions, &mut catalog.intrinsics)?;
    let ingress = fln_comp::ingress::lower_closed_expr_at_result(
        &expression,
        &catalog.scalar_constructors,
        &catalog.intrinsics,
        &preparation.constructors,
        preparation.callables(&catalog.functions),
        &interfaces,
        root,
        limits,
    )?;
    let lowered = fln_comp::fir::lower_to_flbc(ingress.fir()).unwrap();
    let artifact = flbc::encode_canonical(&lowered, flbc::CodecLimits::default()).unwrap();
    let exit = execute_flbc_artifact(&artifact, &KVMap::new(), Default::default())
        .unwrap()
        .into_complete()
        .unwrap();
    Ok(closed_vm_value(&exit).unwrap().unwrap())
}

/// `String` keeps its native representation, so no projection of it is read
/// as a field, and a malformed projection must not reach any lowering:
/// `String` has no field 2, a `Nat` operand is not a `String`, and a String
/// operand is not a `Pos.Raw` record. Each stops at preparation, before FIR
/// ingress, with its own typed refusal. The control projects a computed
/// record through the same path, so each refusal is about the malformed
/// projection, not the harness. Valid String byte views are exercised below
/// through both checked source and direct projection ingress.
#[test]
fn malformed_string_projections_stay_typed_refusals_below_the_checkers() {
    with_fixture(|fixture| {
        let environment = &fixture.environment;
        let c = |label| Expr::const_(name(label), vec![]);
        let nat = Expr::lit(Literal::Nat(NatLit::from_u64(5)));
        let text = Expr::lit(Literal::Str("aλ".to_owned()));
        let advanced = Expr::app(
            Expr::app(c("String.Internal.next"), text.clone()),
            Expr::app(
                c("String.Pos.Raw.mk"),
                Expr::lit(Literal::Nat(NatLit::from_u64(1))),
            ),
        );
        assert_eq!(
            execute_unchecked(
                environment,
                &Expr::proj(name("String.Pos.Raw"), 0, advanced),
                &c("Nat"),
            )
            .unwrap(),
            ClosedVmValue::Scalar(3)
        );
        for (structure, field, operand, refusal) in [
            (
                "String",
                2,
                text.clone(),
                "projection field outside constructor telescope",
            ),
            ("String", 0, nat, "projection receiver family mismatch"),
            (
                "String.Pos.Raw",
                0,
                text,
                "projection receiver family mismatch",
            ),
        ] {
            assert!(
                matches!(
                    execute_unchecked(
                        environment,
                        &Expr::proj(name(structure), field, operand),
                        &c("Nat"),
                    ),
                    Err(IngressError::UnsupportedNode { kind }) if kind == refusal
                ),
                "{structure} field {field}"
            );
        }
    });
}

#[test]
fn native_string_byte_views_feed_logical_consumers_and_replay() {
    with_fixture(|fixture| {
        let engine = Engine::from_environment(fixture.environment.clone());
        let options = KVMap::new();
        let root = engine.logical_root(&options);
        let source = r#"
def byteView (s : String) : ByteArray := s.toByteArray
def byteFingerprint (bytes : ByteArray) : Nat :=
  List.foldl (fun (total : Nat) (byte : UInt8) => total * 257 + UInt8.toNat byte)
    0 (Array.toList (ByteArray.data bytes))
def rebuildBytes (bytes : ByteArray) : ByteArray :=
  ByteArray.mk (Array.mk bytes.data.toList)
#eval byteFingerprint (byteView "")
#eval byteFingerprint (byteView "abc")
#eval byteFingerprint (byteView "A\x00λ")
#eval byteFingerprint (byteView "😀")
#eval let view := String.toByteArray; byteFingerprint (view "é")
#eval byteFingerprint (ByteArray.push ("é".toByteArray) (UInt8.ofNat 0))
#eval (String.toByteArray "λ").size
#eval byteFingerprint (rebuildBytes "A\x00λ".toByteArray)
"#;
        let run = engine
            .execute_source_commands_with_checks(
                source.as_bytes(),
                &options,
                EngineExecutionLimits::new(Budget::for_stack_bytes(STACK)),
            )
            .unwrap_or_else(|error| panic!("checked String byte view: {error:?}"))
            .into_complete()
            .unwrap();
        let fingerprint = |bytes: &[u8]| {
            bytes
                .iter()
                .fold(0usize, |total, byte| total * 257 + usize::from(*byte))
        };
        let expected = [
            fingerprint(b""),
            fingerprint(b"abc"),
            fingerprint("A\0λ".as_bytes()),
            fingerprint("😀".as_bytes()),
            fingerprint("é".as_bytes()),
            fingerprint("é\0".as_bytes()),
            2,
            fingerprint("A\0λ".as_bytes()),
        ];
        assert_eq!(run.batch.source_evaluation_indices.len(), expected.len());
        for (&index, expected) in run.batch.source_evaluation_indices.iter().zip(expected) {
            let execution = &run.batch.executions[index];
            assert_eq!(
                closed_vm_value(&execution.exit).unwrap(),
                Some(ClosedVmValue::Scalar(expected))
            );
            let replay =
                execute_flbc_artifact(&execution.flbc_artifact, &options, Default::default())
                    .unwrap()
                    .into_complete()
                    .unwrap();
            assert_eq!(
                closed_vm_value(&replay).unwrap(),
                Some(ClosedVmValue::Scalar(expected))
            );
        }
        // Direct Expr::Proj ingress must take the same bridge as named and
        // first-class String.toByteArray, without reading a native field.
        for text in ["", "é", "A\0λ", "😀"] {
            let field = Expr::proj(name("String"), 0, Expr::lit(Literal::Str(text.to_owned())));
            let size = Expr::app(Expr::const_(name("ByteArray.size"), vec![]), field);
            assert_eq!(
                execute_unchecked(
                    &fixture.environment,
                    &size,
                    &Expr::const_(name("Nat"), vec![]),
                )
                .unwrap(),
                ClosedVmValue::Scalar(text.len())
            );
        }
        assert_eq!(engine.logical_root(&options), root);
    });
}

#[test]
fn string_byte_views_use_native_arrays_of_checked_uint8_values() {
    with_fixture(|fixture| {
        let engine = Engine::from_environment(fixture.environment.clone());
        let options = KVMap::new();
        let root = engine.logical_root(&options);
        let source = r#"
#eval "".toByteArray
#eval "A\x00λ".toByteArray
#eval "😀".toByteArray
"#;
        let completed = engine
            .execute_source_commands_with_checks(
                source.as_bytes(),
                &options,
                EngineExecutionLimits::new(Budget::for_stack_bytes(STACK)),
            )
            .unwrap_or_else(|error| panic!("checked native Array byte views: {error:?}"))
            .into_complete()
            .unwrap();
        let expected = ["", "A\0λ", "😀"];
        assert_eq!(
            completed.batch.source_evaluation_indices.len(),
            expected.len()
        );
        for (&index, expected) in completed
            .batch
            .source_evaluation_indices
            .iter()
            .zip(expected)
        {
            let execution = &completed.batch.executions[index];
            let program =
                flbc::decode_canonical(&execution.flbc_artifact, Default::default()).unwrap();
            assert!(
                program
                    .functions()
                    .iter()
                    .flat_map(|function| &function.code)
                    .any(
                        |instruction| matches!(instruction, Instruction::Intrinsic { row, .. }
                        if row == "extern:Array.mk")
                    ),
                "the byte view must construct native Array storage"
            );
            let replay =
                execute_flbc_artifact(&execution.flbc_artifact, &options, Default::default())
                    .unwrap()
                    .into_complete()
                    .unwrap();
            for exit in [&execution.exit, &replay] {
                let VmExit::Returned(returned) = exit else {
                    panic!("checked byte view must return: {exit:?}");
                };
                let bytes = &returned.value;
                assert_eq!(bytes.header().tag, 0);
                assert_eq!(bytes.header().other, 1);
                let array = bytes.try_ctor_child(0).expect("ByteArray storage field");
                let (size, _) = array.try_array_view().expect("native Array UInt8 storage");
                assert_eq!(size, expected.len());
                for (index, expected) in expected.bytes().enumerate() {
                    let byte = array.array_child(index);
                    let bits = byte.try_ctor_child(0).expect("logical UInt8.ofBitVec");
                    let finite = bits.try_ctor_child(0).expect("logical BitVec.ofFin");
                    let natural = finite.try_ctor_child(0).expect("logical Fin.val");
                    assert_eq!(natural.unbox(), usize::from(expected));
                }
            }
        }
        assert_eq!(engine.logical_root(&options), root);
    });
}

#[test]
fn string_byte_view_preserves_strict_input_and_resource_refusal() {
    with_fixture(|fixture| {
        let engine = Engine::from_environment(fixture.environment.clone());
        let options = KVMap::new();
        let limits = EngineExecutionLimits::new(Budget::for_stack_bytes(STACK));
        let unused = |cost: u64| {
            format!(
                "def spend (n : Nat) : Nat := match n with | .zero => 0 | .succ k => spend k + 1\n\
                 #eval (let prepared : Nat := spend {cost}; \"\").toByteArray.size\n"
            )
        };
        let source = |cost: u64| {
            format!(
                "def spend (n : Nat) : Nat := match n with | .zero => 0 | .succ k => spend k + 1\n\
                 #eval (if Nat.beq (spend {cost}) 1 then \"λ\" else \"\").toByteArray.size\n"
            )
        };
        let run = |source: String, limits| {
            engine
                .execute_source_commands_with_checks(source.as_bytes(), &options, limits)
                .unwrap()
        };
        let steps = |source, expected| {
            let batch = run(source, limits).into_complete().unwrap().batch;
            let execution = &batch.executions[batch.source_evaluation_indices[0]];
            let exit = &execution.exit;
            assert_eq!(
                closed_vm_value(exit).unwrap(),
                Some(ClosedVmValue::Scalar(expected))
            );
            let VmExit::Returned(result) = exit else {
                panic!("the byte view must return its logical size");
            };
            let replay =
                execute_flbc_artifact(&execution.flbc_artifact, &options, Default::default())
                    .unwrap()
                    .into_complete()
                    .unwrap();
            assert_eq!(
                closed_vm_value(&replay).unwrap(),
                Some(ClosedVmValue::Scalar(expected))
            );
            let VmExit::Returned(replayed) = replay else {
                panic!("the byte view artifact must return its logical size");
            };
            assert_eq!(result.usage.steps, replayed.usage.steps);
            result.usage.steps
        };
        assert_eq!(steps(unused(0), 0), steps(unused(30), 0));
        steps(source(1), 2);
        let idle_steps = steps(source(0), 0);
        let busy_steps = steps(source(30), 0);
        assert!(busy_steps > idle_steps + 30);
        let mut bounded = limits;
        bounded.vm.max_steps = idle_steps;
        assert!(matches!(
            run(source(30), bounded),
            Outcome::Inconclusive(stop) if matches!(&stop.cause,
                InconclusiveCause::ResourceExhausted { usage }
                    if usage.reason == ResourceReason::ExecutionSteps
                        && usage.allowed == idle_steps && usage.observed == idle_steps + 1)
        ));
        assert_eq!(steps(source(30), 0), busy_steps);
    });
}

#[test]
fn string_byte_view_refuses_a_foreign_projection_extern() {
    with_fixture(|fixture| {
        let environment = externs::register(
            &fixture.environment,
            &name("String.toByteArray"),
            vec![ExternEntry::Standard {
                backend: name("all"),
                symbol: "foreign_string_bytes".to_owned(),
            }],
        )
        .unwrap();
        let engine = Engine::from_environment(environment);
        let options = KVMap::new();
        let root = engine.logical_root(&options);
        assert!(
            engine
                .execute_source_commands_with_checks(
                    b"#eval (String.toByteArray \"hello\").size",
                    &options,
                    EngineExecutionLimits::new(Budget::for_stack_bytes(STACK)),
                )
                .is_err()
        );
        assert_eq!(engine.logical_root(&options), root);
    });
}
