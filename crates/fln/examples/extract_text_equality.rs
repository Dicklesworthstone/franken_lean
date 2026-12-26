//! Extract equality-decision comparison data from the retained pinned Prelude.
//! Run with `cargo run -p fln --example extract_text_equality -- String` (or Char/Nat).
//! Nat emits separate sections for its native equality and ordering decisions.
//! `SourcePrelude <path-to-Init/Prelude.olean> [Nat|Text|Model]` uses all three
//! artifacts from a native Lake build. It emits the Nat (default) or Text
//! sections on stdout and scalar and execution fingerprints on stderr.
//! Given `Init/Prelude.lean` instead, it checks that source and compiles
//! nothing, so it still works when stale fingerprints stop a native build.
//! `Model` prints the quotation compiler's `source_model.tsv` with the digests
//! of this build. It keeps the recorded names, so once a native build works
//! again, confirm the file with `fln-olean`'s `source_macro_contracts --source-prelude`.
//! Compare the names and the last three columns before sharing a section
//! across producers. Keep pin rows separate.
//! `StringBootstrap` reads `FLN_REFERENCE_LIB` and emits the complete native
//! String adapter inventory, including the per-operation membership mask.
//! `NatGcd` uses that same library to emit the complete Nat.gcd inventory, and
//! `Words` to emit what the native fixed-width words and their operations need.
//! These modes write to stdout. `AllIntrinsics` and `NatBitwise` regenerate
//! inventory files in the checkout. No mode changes a logical declaration.
#![forbid(unsafe_code)]
use fln::source_check::modules::SourceModuleCheckLimits;
use fln::source_check::modules::imported::SourceOleanImportLimits;
use fln::{
    Budget, Engine, EngineAdmissionLimits, Environment, ExprNode, KVMap, Name, OleanCheckLimits,
    OleanDecodeLimits, OleanModuleInput, SourceCheckLimits, SourceModuleInput,
};
use fln_core::name::LeafView;
use fln_env::constants::{ConstantInfo, DefinitionSafety};
use fln_olean::region::{OleanView, WalkBudget};
use fln_olean::source_extensions::{self, ExternEntry};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::{Path, PathBuf};

#[path = "../src/source_check/grammar/macros/model_encoding.rs"]
#[allow(dead_code)]
mod encoding;

/// The recorded quotation model, row for row, with each digest read from `environment`.
fn refreshed_source_model(environment: &Environment) -> Result<String, String> {
    let path =
        fln_core::checked_manifest_dir!().join("src/source_check/grammar/macros/source_model.tsv");
    let recorded =
        std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut result = String::new();
    for line in recorded.lines() {
        let fields = line.splitn(3, '\t').collect::<Vec<_>>();
        if let ([label, _, rest], false) = (fields.as_slice(), line.starts_with('#')) {
            let name = encoding::decode_name(label).ok_or_else(|| format!("bad name {label}"))?;
            let digest = environment
                .entry(&name)
                .map_or_else(|| "-".to_owned(), |entry| entry.digest().to_hex());
            result.push_str(&format!("{label}\t{digest}\t{rest}\n"));
        } else {
            result.push_str(line);
            result.push('\n');
        }
    }
    Ok(result)
}

fn n(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn dependencies(
    environment: &Environment,
    implementations: &BTreeMap<Name, Name>,
    root: &str,
) -> Result<BTreeSet<Name>, String> {
    // The executable adapter constructs and eliminates Decidable even when
    // the selected logical operation itself only projects its Bool field.
    dependency_closure_ex(
        environment,
        Some(implementations),
        vec![
            n("Decidable.decide"),
            n("Decidable.rec"),
            n("Decidable.isTrue"),
            n("Decidable.isFalse"),
            n(root),
            n("Bool"),
            n("Nat.beq"),
        ],
        false,
        true,
    )
}

fn dependency_closure(
    environment: &Environment,
    mut pending: Vec<Name>,
) -> Result<BTreeSet<Name>, String> {
    let mut found = BTreeSet::new();
    while let Some(label) = pending.pop() {
        if !found.insert(label.clone()) {
            continue;
        }
        let info = environment
            .find(&label)
            .ok_or_else(|| format!("missing {}", label.to_display_string()))?;
        let mut expressions = vec![&info.constant_val().type_];
        match info {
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
        let mut visited = HashSet::new();
        while let Some(expression) = expressions.pop() {
            if !visited.insert(expression.allocation_identity()) {
                continue;
            }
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
    Ok(found)
}

fn encoded(label: &Name) -> String {
    let mut name = label.clone();
    let mut parts = Vec::new();
    while !name.is_anonymous() {
        assert!(!name.component_overflowed(), "overflowed name component");
        parts.push(match name.leaf_view() {
            LeafView::Str(part) => {
                assert!(!part.contains(['/', '\t', '\n']));
                format!("s:{part}")
            }
            LeafView::Num(part) => format!("n:{part}"),
            LeafView::Anonymous => unreachable!(),
        });
        name = name.parent();
    }
    parts.reverse();
    parts.join("/")
}

/// Membership order is checked against Operation::ALL by the independent
/// closure walk in source_intrinsics::string_bootstrap::tests.
const STRING_BOOTSTRAP: [&str; 50] = [
    "String.utf8ByteSize",
    "String.Internal.posOf",
    "String.Internal.offsetOfPos",
    "String.Internal.extract",
    "String.Internal.next",
    "String.Internal.pushn",
    "String.Internal.foldl",
    "String.Internal.isEmpty",
    "String.Internal.get",
    "String.Pos.Raw.get",
    "String.Pos.Raw.set",
    "String.decodeChar",
    "String.getUTF8Byte",
    "String.Pos.Raw.next'",
    "String.Pos.Raw.extract",
    "String.Pos.set",
    "String.extract",
    "String.get",
    "String.get'",
    "String.Pos.Raw.get'",
    "String.next'",
    "String.Pos.next",
    "String.set",
    "String.getUtf8Byte",
    "String.Internal.getUTF8Byte",
    "String.Internal.front",
    "String.Pos.Raw.Internal.min",
    "String.Pos.Raw.Internal.sub",
    "Substring.Raw.Internal.toString",
    "Substring.Raw.Internal.drop",
    "Substring.Raw.Internal.front",
    "Substring.Raw.Internal.extract",
    "Substring.Raw.Internal.beq",
    "Substring.Raw.Internal.isEmpty",
    "Substring.Raw.Internal.get",
    "Substring.Raw.Internal.prev",
    "String.hash",
    "String.Slice.hash",
    "String.Slice.instDecidableLt",
    "String.Slice.Pattern.Internal.memcmpStr",
    "String.Pos.Raw.isValid",
    "String.Pos.Raw.get?",
    "String.get?",
    "String.Pos.Raw.get!",
    "String.get!",
    "String.Internal.any",
    "String.Internal.nextWhile",
    "Substring.Raw.Internal.all",
    "Substring.Raw.Internal.takeWhile",
    "String.Internal.intercalate",
];

/// The same defining-module snapshots as the pinned comparison fixture.
/// Duplicate declarations must agree, and every root's complete
/// type/body/structural graph must close within this input set.
const STRING_BOOTSTRAP_MODULES: [&str; 81] = [
    "Init/ByCases",
    "Init/Classical",
    "Init/Control/Id",
    "Init/Control/Lawful/Basic",
    "Init/Core",
    "Init/Data/Array/Basic",
    "Init/Data/Array/Bootstrap",
    "Init/Data/Array/Extract",
    "Init/Data/Array/Lemmas",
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
    "Init/Data/Nat/Lemmas",
    "Init/Data/Nat/Internal/Linear",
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
    "Init/Data/String/Decode",
    "Init/Data/String/Defs",
    "Init/Data/String/Modify",
    "Init/Data/String/PosRaw",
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

struct InitUniverse {
    environment: Environment,
    implementations: BTreeMap<Name, Name>,
    externs: BTreeMap<Name, Vec<ExternEntry>>,
    owners: BTreeMap<Name, BTreeSet<Name>>,
}

fn collect_olean_modules(root: &Path, dir: &Path, out: &mut Vec<String>) -> Result<(), String> {
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .map_err(|error| format!("read {}: {error}", dir.display()))?
        .collect::<Result<Vec<_>, _>>()
        .map_err(|error| format!("entry in {}: {error}", dir.display()))?;
    entries.sort_by_key(|entry| entry.file_name());
    for entry in entries {
        let path = entry.path();
        if path.is_dir() {
            collect_olean_modules(root, &path, out)?;
        } else if path.extension().and_then(|ext| ext.to_str()) == Some("olean") {
            let rel = path
                .strip_prefix(root)
                .map_err(|error| format!("strip prefix: {error}"))?;
            let stem = rel.with_extension("").to_string_lossy().replace('/', ".");
            out.push(stem);
        }
    }
    Ok(())
}

fn load_init_universe(library: &Path) -> Result<InitUniverse, String> {
    let limits = OleanDecodeLimits::new(256 << 20);
    let mut discovered = Vec::new();
    let init_olean = library.join("Init.olean");
    if init_olean.is_file() {
        discovered.push("Init".to_owned());
    }
    collect_olean_modules(library, &library.join("Init"), &mut discovered)?;

    let mut seen = BTreeSet::new();
    let mut ordered = Vec::new();
    let mut artifacts: BTreeMap<Name, [Vec<u8>; 3]> = BTreeMap::new();
    let mut pending: Vec<(Name, bool)> = discovered
        .into_iter()
        .rev()
        .map(|module| (n(&module), false))
        .collect();
    while let Some((module, finished)) = pending.pop() {
        if finished {
            ordered.push(module);
            continue;
        }
        if !seen.insert(module.clone()) {
            continue;
        }
        let rel = module.to_display_string().replace('.', "/");
        let path = library.join(&rel).with_extension("olean");
        let read = |p: &Path| std::fs::read(p).map_err(|error| format!("{}: {error}", p.display()));
        let public = read(&path)?;
        let server = read(&path.with_extension("olean.server"))?;
        let private = read(&path.with_extension("olean.private"))?;
        let imports = fln::olean_module_imports(&public, limits)
            .map_err(|error| format!("{} imports: {error:?}", path.display()))?;
        artifacts.insert(module.clone(), [public, server, private]);
        pending.push((module, true));
        pending.extend(imports.into_iter().rev().map(|imp| (imp, false)));
    }

    let mut constants = BTreeMap::new();
    let mut implementations = BTreeMap::new();
    let mut externs = BTreeMap::new();
    let mut owners: BTreeMap<Name, BTreeSet<Name>> = BTreeMap::new();
    for module in ordered {
        let bytes = &artifacts[&module];
        let decoded = fln::decode_olean_module_artifacts(&bytes[0], &bytes[1], &bytes[2], limits)
            .map_err(|error| {
            format!("{} declarations: {error:?}", module.to_display_string())
        })?;
        let view = if decoded.module.is_module {
            OleanView::parse_with_dependencies(
                &bytes[2],
                &[bytes[0].as_slice(), bytes[1].as_slice()],
            )
        } else {
            OleanView::parse(&bytes[0])
        }
        .map_err(|error| format!("{} view: {error:?}", module.to_display_string()))?;
        let blocks = view
            .extension_payloads(WalkBudget::default(), 256 << 20)
            .map_err(|error| format!("{} extensions: {error:?}", module.to_display_string()))?;
        let extensions =
            source_extensions::decode(&blocks, source_extensions::DecodeLimits::default())
                .map_err(|error| format!("{} metadata: {error:?}", module.to_display_string()))?;
        for row in extensions.implemented_by {
            implementations.insert(row.declaration, row.implementation);
        }
        for row in extensions.externs {
            externs.insert(row.declaration, row.entries);
        }
        for info in decoded.constants {
            owners
                .entry(info.name().clone())
                .or_default()
                .insert(module.clone());
            constants.entry(info.name().clone()).or_insert(info);
        }
    }
    let mut environment = Environment::new();
    for info in constants.into_values() {
        environment = environment
            .add_decl(info)
            .map_err(|error| format!("assemble comparison environment: {error:?}"))?;
    }
    Ok(InitUniverse {
        environment,
        implementations,
        externs,
        owners,
    })
}

fn dependency_closure_ex(
    environment: &Environment,
    implementations: Option<&BTreeMap<Name, Name>>,
    mut pending: Vec<Name>,
    include_induct_rec: bool,
    follow_execution: bool,
) -> Result<BTreeSet<Name>, String> {
    let mut found = BTreeSet::new();
    while let Some(label) = pending.pop() {
        if !found.insert(label.clone()) {
            continue;
        }
        let info = environment
            .find(&label)
            .ok_or_else(|| format!("missing {}", label.to_display_string()))?;
        if follow_execution {
            if let Some(target) = implementations.and_then(|table| table.get(&label)) {
                pending.push(target.clone());
            }
            let has_body = matches!(info, ConstantInfo::Defn(v) if v.safety == DefinitionSafety::Safe)
                || matches!(info, ConstantInfo::Opaque(v) if !v.is_unsafe);
            if has_body {
                let companion = Name::str(label.clone(), "_unsafe_rec");
                if environment.contains(&companion) {
                    pending.push(companion);
                }
            }
        }
        let mut expressions = vec![&info.constant_val().type_];
        match info {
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
                if include_induct_rec {
                    for member in &value.all {
                        let rec = Name::str(member.clone(), "rec");
                        if environment.contains(&rec) {
                            pending.push(rec);
                        }
                    }
                }
            }
            ConstantInfo::Ctor(value) => pending.push(value.induct.clone()),
            ConstantInfo::Rec(value) => {
                pending.extend(value.all.iter().cloned());
                pending.extend(value.rules.iter().map(|rule| rule.ctor.clone()));
                expressions.extend(value.rules.iter().map(|rule| &rule.rhs));
            }
            ConstantInfo::Axiom(_) | ConstantInfo::Quot(_) => {}
        }
        let mut visited = HashSet::new();
        while let Some(expression) = expressions.pop() {
            if !visited.insert(expression.allocation_identity()) {
                continue;
            }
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
    Ok(found)
}

fn format_two_col(env: &Environment, names: &BTreeSet<Name>) -> String {
    let mut out = String::new();
    for label in names {
        let digest = env.entry(label).unwrap().digest().to_hex();
        out.push_str(&format!("{}\t{digest}\n", encoded(label)));
    }
    out
}

fn format_five_col(universe: &InitUniverse, names: &BTreeSet<Name>) -> String {
    execution_rows(
        &universe.environment,
        &universe.implementations,
        names,
        |n| universe.externs.contains_key(n),
    )
}

fn execution_rows(
    environment: &Environment,
    implementations: &BTreeMap<Name, Name>,
    names: &BTreeSet<Name>,
    has_extern: impl Fn(&Name) -> bool,
) -> String {
    let mut rows = BTreeMap::new();
    for label in names {
        let key = encoded(label);
        let digest = environment.entry(label).unwrap().digest().to_hex();
        let impl_col = implementations
            .get(label)
            .map(encoded)
            .unwrap_or_else(|| "-".to_owned());
        let extern_col = if has_extern(label) { "extern" } else { "-" };
        let info = environment.find(label).unwrap();
        let has_body = matches!(info, ConstantInfo::Defn(v) if v.safety == DefinitionSafety::Safe)
            || matches!(info, ConstantInfo::Opaque(v) if !v.is_unsafe);
        let companion_col = if has_body {
            let candidate = Name::str(label.clone(), "_unsafe_rec");
            if environment.contains(&candidate) {
                encoded(&candidate)
            } else {
                "-".to_owned()
            }
        } else {
            "-".to_owned()
        };
        rows.insert(
            key.clone(),
            format!("{key}\t{digest}\t{impl_col}\t{extern_col}\t{companion_col}\n"),
        );
    }
    let mut out = String::new();
    for line in rows.into_values() {
        out.push_str(&line);
    }
    out
}

fn write_inventory(rel_path: &str, content: &str) -> Result<(), String> {
    let path = fln_core::checked_manifest_dir!().join(rel_path);
    std::fs::write(&path, content).map_err(|error| format!("write {}: {error}", path.display()))?;
    eprintln!("wrote {rel_path} ({} rows)", content.lines().count());
    Ok(())
}

fn all_intrinsics_inventories() -> Result<(), String> {
    let library = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .ok_or_else(|| {
            "AllIntrinsics requires FLN_REFERENCE_LIB at the pinned lib/lean".to_owned()
        })?;
    let universe = load_init_universe(&library)?;
    let env = &universe.environment;
    let names = |list: &[&str]| list.iter().map(|s| n(s)).collect::<Vec<_>>();

    // 1. 2-column logical closures
    let string_append = dependency_closure_ex(env, None, names(&["String.append"]), false, false)?;
    write_inventory(
        "src/source_intrinsics/string_append/dependencies.txt",
        &format_two_col(env, &string_append),
    )?;

    let string_bytes = dependency_closure_ex(
        env,
        None,
        names(&[
            "String.ofByteArray",
            "ByteArray.emptyWithCapacity",
            "ByteArray.push",
            "UInt8.ofBitVec",
        ]),
        false,
        false,
    )?;
    write_inventory(
        "src/source_intrinsics/string_bytes/dependencies.txt",
        &format_two_col(env, &string_bytes),
    )?;

    let string_from_list =
        dependency_closure_ex(env, None, names(&["String.ofList"]), false, false)?;
    write_inventory(
        "src/source_intrinsics/string_from_list/dependencies.txt",
        &format_two_col(env, &string_from_list),
    )?;

    let string_mk = dependency_closure_ex(env, None, names(&["String.mk"]), false, false)?;
    write_inventory(
        "src/source_intrinsics/string_from_list/mk_dependencies.txt",
        &format_two_col(env, &string_mk),
    )?;

    let nat_div = dependency_closure_ex(env, None, names(&["Nat.div"]), false, false)?;
    write_inventory(
        "src/source_intrinsics/nat_div_mod/div_dependencies.txt",
        &format_two_col(env, &nat_div),
    )?;

    let nat_mod = dependency_closure_ex(env, None, names(&["Nat.mod"]), false, false)?;
    write_inventory(
        "src/source_intrinsics/nat_div_mod/mod_dependencies.txt",
        &format_two_col(env, &nat_mod),
    )?;

    write_nat_bitwise_inventories(env)?;
    write_inventory(
        "src/source_intrinsics/nat_div_mod/gcd_dependencies.txt",
        &nat_gcd_inventory(env)?,
    )?;

    let fs_bytes = dependency_closure_ex(
        env,
        None,
        names(&[
            "ByteArray.data",
            "Array.size",
            "Array.getInternal",
            "UInt8.toNat",
            "USize.ofBitVec",
            "USize.ofNat",
            "USize.toNat",
        ]),
        false,
        false,
    )?;
    write_inventory(
        "src/source_intrinsics/io/fs/bytes/dependencies.txt",
        &format_two_col(env, &fs_bytes),
    )?;

    let fs_write_all = dependency_closure_ex(
        env,
        None,
        names(&[
            "ByteArray.emptyWithCapacity",
            "ByteArray.push",
            "UInt8.ofBitVec",
        ]),
        false,
        false,
    )?;
    let fs_write: BTreeSet<Name> = fs_write_all.difference(&fs_bytes).cloned().collect();
    write_inventory(
        "src/source_intrinsics/io/fs/bytes/write_dependencies.txt",
        &format_two_col(env, &fs_write),
    )?;

    let word_base = dependency_closure_ex(
        env,
        None,
        names(&["USize.ofBitVec", "USize.ofNat", "USize.toNat"]),
        false,
        false,
    )?;
    write_inventory(
        "src/source_intrinsics/io/fs/bytes/word/dependencies.txt",
        &format_two_col(env, &word_base),
    )?;

    let word_repr_all = dependency_closure_ex(env, None, names(&["USize.repr"]), false, false)?;
    let word_repr: BTreeSet<Name> = word_repr_all.difference(&word_base).cloned().collect();
    write_inventory(
        "src/source_intrinsics/io/fs/bytes/word/repr_dependencies.txt",
        &format_two_col(env, &word_repr),
    )?;

    let word_platform = dependency_closure_ex(
        env,
        None,
        names(&["System.Platform.getNumBits"]),
        false,
        false,
    )?;
    write_inventory(
        "src/source_intrinsics/io/fs/bytes/word/platform_dependencies.txt",
        &format_two_col(env, &word_platform),
    )?;

    // 2. Float + Float comparison (2-col, include Induct -> .rec)
    let float_ops = [
        "ofBits",
        "toBits",
        "add",
        "sub",
        "mul",
        "div",
        "neg",
        "abs",
        "sqrt",
        "ceil",
        "floor",
        "round",
        "sin",
        "cos",
        "tan",
        "asin",
        "acos",
        "atan",
        "sinh",
        "cosh",
        "tanh",
        "asinh",
        "acosh",
        "atanh",
        "exp",
        "exp2",
        "log",
        "log2",
        "log10",
        "cbrt",
        "pow",
        "atan2",
        "beq",
        "isNaN",
        "isFinite",
        "isInf",
        "toString",
        "toUInt32",
        "toUInt64",
        "scaleB",
        "ofScientific",
        "ofNat",
    ];
    let mut float_roots = Vec::new();
    for family in ["Float", "Float32"] {
        for op in float_ops {
            float_roots.push(n(&format!("{family}.{op}")));
        }
    }
    for word in ["UInt32", "UInt64"] {
        for op in ["ofNat", "toNat", "toFloat", "toFloat32"] {
            float_roots.push(n(&format!("{word}.{op}")));
        }
    }
    float_roots.extend(names(&[
        "Nat.toFloat",
        "Nat.toFloat32",
        "Float.toFloat32",
        "Float32.toFloat",
        "Bool.rec",
        "True.rec",
        "PUnit.rec",
        "PProd.rec",
        "OfNat.rec",
    ]));
    let float_base = dependency_closure_ex(env, None, float_roots, true, false)?;
    write_inventory(
        "src/source_intrinsics/float/dependencies.txt",
        &format_two_col(env, &float_base),
    )?;

    let float_cmp_all = dependency_closure_ex(
        env,
        None,
        names(&[
            "instLEFloat",
            "instLEFloat32",
            "instLTFloat",
            "instLTFloat32",
            "Float.decLe",
            "Float.decLt",
            "Float32.decLe",
            "Float32.decLt",
        ]),
        true,
        false,
    )?;
    let float_cmp: BTreeSet<Name> = float_cmp_all.difference(&float_base).cloned().collect();
    write_inventory(
        "src/source_intrinsics/float/comparison_dependencies.txt",
        &format_two_col(env, &float_cmp),
    )?;

    // 3. 5-column execution closures
    let imp = Some(&universe.implementations);
    let word_bounded = dependency_closure_ex(
        env,
        imp,
        names(&[
            "USize.ofNatLT",
            "USize.ofBitVec",
            "USize.ofNat",
            "USize.toNat",
        ]),
        false,
        true,
    )?;
    write_inventory(
        "src/source_intrinsics/io/fs/bytes/word/bounded_dependencies.txt",
        &format_five_col(&universe, &word_bounded),
    )?;

    let char_of_nat = dependency_closure_ex(env, imp, names(&["Char.ofNatAux"]), false, true)?;
    write_inventory(
        "src/source_intrinsics/string_push/char_of_nat_dependencies.txt",
        &format_five_col(&universe, &char_of_nat),
    )?;

    let array_fold = dependency_closure_ex(
        env,
        imp,
        names(&[
            "Array.foldlM",
            "Array.foldlMUnsafe",
            "List.foldlM",
            "List.extract",
        ]),
        false,
        true,
    )?;
    write_inventory(
        "src/source_intrinsics/array_fold/dependencies.txt",
        &format_five_col(&universe, &array_fold),
    )?;

    let array_iter = dependency_closure_ex(
        env,
        imp,
        names(&["Array.forIn'", "Array.forIn'Unsafe", "List.forIn'"]),
        false,
        true,
    )?;
    write_inventory(
        "src/source_intrinsics/array_iteration/dependencies.txt",
        &format_five_col(&universe, &array_iter),
    )?;

    let array_size = dependency_closure_ex(env, imp, names(&["Array.size"]), false, true)?;
    write_inventory(
        "src/source_intrinsics/array_iteration/size_dependencies.txt",
        &format_five_col(&universe, &array_size),
    )?;

    let array_get = dependency_closure_ex(env, imp, names(&["Array.getInternal"]), false, true)?;
    write_inventory(
        "src/source_intrinsics/array_iteration/get_dependencies.txt",
        &format_five_col(&universe, &array_get),
    )?;

    let mut covered: BTreeSet<Name> = BTreeSet::new();
    covered.extend(array_fold.iter().cloned());
    covered.extend(array_iter.iter().cloned());
    covered.extend(array_size.iter().cloned());
    covered.extend(array_get.iter().cloned());

    let arrays_all = dependency_closure_ex(
        env,
        imp,
        names(&[
            "Array.mk",
            "Array.toList",
            "Array.emptyWithCapacity",
            "Array.push",
            "Array.size",
            "Array.getInternal",
            "Array.get!Internal",
            "Array.set",
            "Array.pop",
            "Array.rec",
            "List.rec",
            "GetElem.getElem",
            "List.instGetElemNatLtLength",
            "GT.gt",
        ]),
        false,
        true,
    )?;
    let arrays_delta: BTreeSet<Name> = arrays_all.difference(&covered).cloned().collect();
    write_inventory(
        "src/source_intrinsics/arrays/dependencies.txt",
        &format_five_col(&universe, &arrays_delta),
    )?;
    covered.extend(arrays_delta.iter().cloned());

    let modify_all = dependency_closure_ex(env, imp, names(&["Array.modifyM"]), false, true)?;
    let modify_delta: BTreeSet<Name> = modify_all.difference(&covered).cloned().collect();
    write_inventory(
        "src/source_intrinsics/arrays/modify_dependencies.txt",
        &format_five_col(&universe, &modify_delta),
    )?;
    covered.extend(modify_delta.iter().cloned());

    let map_all = dependency_closure_ex(env, imp, names(&["Array.mapM"]), false, true)?;
    let map_delta: BTreeSet<Name> = map_all.difference(&covered).cloned().collect();
    write_inventory(
        "src/source_intrinsics/arrays/map_dependencies.txt",
        &format_five_col(&universe, &map_delta),
    )?;

    // 4. StringBootstrap (3-col hex-mask across all 50 Operation::ALL)
    let mut rows: BTreeMap<String, (u64, String)> = BTreeMap::new();
    for (index, root) in STRING_BOOTSTRAP.into_iter().enumerate() {
        let root_name = n(root);
        if !env.contains(&root_name) {
            eprintln!("string_bootstrap root absent at pin: {root}");
            continue;
        }
        let mut roots = vec![root_name];
        if index != 49 && (index >= 8 || matches!(index, 1 | 5 | 6)) {
            roots.push(n("Bool"));
        }
        if matches!(index, 41 | 42) {
            roots.push(n("Option.rec"));
        }
        let found = dependency_closure(env, roots)?;
        for label in found {
            let key = encoded(&label);
            let digest = env.entry(&label).unwrap().digest().to_hex();
            let entry = rows.entry(key).or_insert((0, digest));
            entry.0 |= 1u64 << index;
        }
    }
    let mut sb_out = String::new();
    for (enc, (membership, digest)) in rows {
        sb_out.push_str(&format!("{membership:x}\t{enc}\t{digest}\n"));
    }
    write_inventory(
        "src/source_intrinsics/string_bootstrap/dependencies.txt",
        &sb_out,
    )?;

    Ok(())
}

fn nat_gcd_inventory(env: &Environment) -> Result<String, String> {
    let closure = dependency_closure_ex(env, None, vec![n("Nat.gcd")], false, false)?;
    Ok(format_two_col(env, &closure))
}

fn write_nat_bitwise_inventories(env: &Environment) -> Result<(), String> {
    for (root, rel_path) in [
        (
            "Nat.land",
            "src/source_intrinsics/nat_div_mod/land_dependencies.txt",
        ),
        (
            "Nat.lor",
            "src/source_intrinsics/nat_div_mod/lor_dependencies.txt",
        ),
        (
            "Nat.xor",
            "src/source_intrinsics/nat_div_mod/xor_dependencies.txt",
        ),
        (
            "Nat.shiftLeft",
            "src/source_intrinsics/nat_div_mod/shift_left_dependencies.txt",
        ),
        (
            "Nat.shiftRight",
            "src/source_intrinsics/nat_div_mod/shift_right_dependencies.txt",
        ),
    ] {
        let closure = dependency_closure_ex(env, None, vec![n(root)], false, false)?;
        write_inventory(rel_path, &format_two_col(env, &closure))?;
    }
    Ok(())
}

fn nat_bitwise_inventories() -> Result<(), String> {
    let library = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .ok_or_else(|| "NatBitwise requires FLN_REFERENCE_LIB at the pinned lib/lean".to_owned())?;
    let universe = load_init_universe(&library)?;
    write_nat_bitwise_inventories(&universe.environment)
}

fn string_bootstrap_inventory() -> Result<(), String> {
    let library = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .ok_or_else(|| {
            "StringBootstrap requires FLN_REFERENCE_LIB at the pinned lib/lean".to_owned()
        })?;
    let _ = STRING_BOOTSTRAP_MODULES;
    let universe = load_init_universe(&library)?;
    let environment = &universe.environment;
    let owners = &universe.owners;
    let mut rows: BTreeMap<Name, u64> = BTreeMap::new();
    let mut counts = Vec::new();
    for (index, root) in STRING_BOOTSTRAP.into_iter().enumerate() {
        // Char/UInt8/proof adapters reconstruct checked Bool proof slots.
        // This is the same explicit seed used by the existing inventory.
        let root_name = n(root);
        if !environment.contains(&root_name) {
            counts.push((root, 0));
            continue;
        }
        let mut roots = vec![root_name];
        if index != 49 && (index >= 8 || matches!(index, 1 | 5 | 6)) {
            roots.push(n("Bool"));
        }
        if matches!(index, 41 | 42) {
            roots.push(n("Option.rec"));
        }
        let found = dependency_closure(environment, roots)?;
        counts.push((root, found.len()));
        for label in found {
            *rows.entry(label).or_default() |= 1u64 << index;
        }
    }
    // Resolve the entire graph before emitting any records: failed extraction
    // must not leave a partial inventory that could be mistaken for complete.
    let mut defining = BTreeSet::new();
    let mut output = Vec::new();
    for (label, membership) in rows {
        defining.extend(owners[&label].iter().cloned());
        output.push(format!(
            "{membership:07x}\t{}\t{}",
            encoded(&label),
            environment.entry(&label).unwrap().digest().to_hex()
        ));
    }
    for (root, count) in counts {
        eprintln!("{root}: {count} complete type/body/structural dependencies");
    }
    eprintln!(
        "{} inventory declarations in {} defining modules",
        output.len(),
        defining.len()
    );
    for module in defining {
        eprintln!("module: {}", module.to_display_string());
    }
    for row in output {
        println!("{row}");
    }
    Ok(())
}

/// The methods of a word that `runtime/words.rs` runs natively.
const WORD_METHODS: [&str; 21] = [
    "ofBitVec",
    "toBitVec",
    "ofNatLT",
    "ofNat",
    "toNat",
    "add",
    "sub",
    "mul",
    "div",
    "mod",
    "land",
    "lor",
    "xor",
    "shiftLeft",
    "shiftRight",
    "complement",
    "neg",
    "log2",
    "decEq",
    "decLt",
    "decLe",
];

/// Everything the given words compute with. A theorem is listed without a digest and
/// is not entered: see `source_intrinsics/words.rs`.
fn word_inventory(environment: &Environment, families: &[&str]) -> Result<String, String> {
    let mut pending: Vec<Name> = families
        .iter()
        .flat_map(|family| WORD_METHODS.map(|method| n(&format!("{family}.{method}"))))
        .collect();
    let mut rows = BTreeMap::new();
    while let Some(label) = pending.pop() {
        let key = encoded(&label);
        if rows.contains_key(&key) {
            continue;
        }
        let info = environment
            .find(&label)
            .ok_or_else(|| format!("missing {}", label.to_display_string()))?;
        if matches!(info, ConstantInfo::Thm(_)) {
            rows.insert(key, "-".to_owned());
            continue;
        }
        let digest = environment.entry(&label).expect("found above").digest();
        rows.insert(key, digest.to_hex());
        // One step of the ordinary closure, which would enter the theorems.
        let mut expressions = vec![&info.constant_val().type_];
        match info {
            ConstantInfo::Defn(value) => {
                expressions.push(&value.value);
                pending.extend(value.all.iter().cloned());
            }
            ConstantInfo::Opaque(value) => {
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
                expressions.extend(value.rules.iter().map(|rule| &rule.rhs));
            }
            ConstantInfo::Thm(_) | ConstantInfo::Axiom(_) | ConstantInfo::Quot(_) => {}
        }
        let mut visited = HashSet::new();
        while let Some(expression) = expressions.pop() {
            if !visited.insert(expression.allocation_identity()) {
                continue;
            }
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
    Ok(rows
        .into_iter()
        .map(|(name, digest)| format!("{name}\t{digest}\n"))
        .collect())
}

fn scalar_closures(environment: &Environment) -> Result<(), String> {
    use fln_hash::domain::{Domain, DomainHasher};
    for root in [
        "mixHash",
        "String.hash",
        "String.utf8ByteSize",
        "String.ofList",
        "Nat.beq",
        "Nat.ble",
        "Nat.mul",
        "Nat.sub",
        "Nat.pow",
        "Nat.div",
        "Nat.mod",
    ] {
        let names = dependency_closure(environment, vec![n(root)])?;
        let mut digests = names
            .iter()
            .map(|name| {
                environment
                    .entry(name)
                    .expect("visited dependency")
                    .digest()
            })
            .collect::<Vec<_>>();
        digests.sort_unstable();
        let mut hasher = DomainHasher::new(Domain::ArtifactClosureComponent);
        hasher.update(b"fln.native-prelude-closure/1\0");
        for digest in &digests {
            hasher.update(&digest.0);
        }
        eprintln!("{root} {} {}", digests.len(), hasher.finalize());
    }
    Ok(())
}

fn main() -> Result<(), String> {
    const USAGE: &str = "expected String, Char, Nat, SourcePrelude, StringBootstrap, NatBitwise, NatGcd, Words or AllIntrinsics";
    let carrier = std::env::args().nth(1).ok_or_else(|| USAGE.to_owned())?;
    if !matches!(
        carrier.as_str(),
        "String"
            | "Char"
            | "Nat"
            | "SourcePrelude"
            | "StringBootstrap"
            | "NatBitwise"
            | "NatGcd"
            | "Words"
            | "AllIntrinsics"
    ) {
        return Err(USAGE.to_owned());
    }
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(move || {
            if carrier == "StringBootstrap" {
                return string_bootstrap_inventory();
            }
            if carrier == "NatBitwise" {
                return nat_bitwise_inventories();
            }
            if carrier == "NatGcd" || carrier == "Words" {
                let library = std::env::var_os("FLN_REFERENCE_LIB")
                    .map(PathBuf::from)
                    .ok_or_else(|| {
                        format!("{carrier} requires FLN_REFERENCE_LIB at the pinned lib/lean")
                    })?;
                let environment = load_init_universe(&library)?.environment;
                print!(
                    "{}",
                    if carrier == "Words" {
                        word_inventory(&environment, &["UInt64"])?
                    } else {
                        nat_gcd_inventory(&environment)?
                    }
                );
                return Ok(());
            }
            if carrier == "AllIntrinsics" {
                return all_intrinsics_inventories();
            }
            let module = n("Init.Prelude");
            let native = carrier == "SourcePrelude";
            let native_path = std::env::args_os().nth(2).map(PathBuf::from);
            let source = native_path
                .as_ref()
                .filter(|path| native && path.extension().is_some_and(|kind| kind == "lean"));
            let source_parts = if native && source.is_none() {
                let path = native_path
                    .clone()
                    .ok_or("SourcePrelude requires a native Init/Prelude.olean or its source")?;
                let read = |part: &Path| {
                    std::fs::read(part).map_err(|e| format!("{}: {e}", part.display()))
                };
                Some([
                    read(&path)?,
                    read(&path.with_extension("olean.server"))?,
                    read(&path.with_extension("olean.private"))?,
                ])
            } else {
                None
            };
            let [artifact, server, private]: [&[u8]; 3] = match &source_parts {
                Some([artifact, server, private]) => [artifact, server, private],
                None => [
                    include_bytes!("../../fln-conformance/fixtures/tag_attributes/prelude.olean"),
                    include_bytes!(
                        "../../fln-conformance/fixtures/tag_attributes/prelude.olean.server"
                    ),
                    include_bytes!(
                        "../../fln-conformance/fixtures/tag_attributes/prelude.olean.private"
                    ),
                ],
            };
            // The source-built three-part module is larger than the retained
            // pin. Charge its actual bytes, with the same cap as load_init_universe.
            let byte_limit = if source_parts.is_some() {
                256 << 20
            } else {
                16 << 20
            };
            let engine = if let Some(path) = source {
                let text = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
                Engine::builder()
                    .build_empty()
                    .check_source_modules(
                        &[SourceModuleInput {
                            name: &module,
                            source: &text,
                        }],
                        &module,
                        &KVMap::new(),
                        SourceModuleCheckLimits::new(SourceCheckLimits::new(
                            EngineAdmissionLimits::new(Budget::for_stack_bytes(128 << 20)),
                        )),
                    )
                    .map_err(|error| format!("check Init.Prelude: {error:?}"))?
                    .into_complete()
                    .map_err(|reason| format!("Init.Prelude check incomplete: {reason:?}"))?
                    .checked
                    .engine
            } else {
                Engine::builder()
                    .build_empty()
                    .import_olean_modules_for_source(
                        &[OleanModuleInput {
                            name: &module,
                            artifact,
                            server_artifact: Some(server),
                            private_artifact: Some(private),
                        }],
                        std::slice::from_ref(&module),
                        &KVMap::new(),
                        SourceOleanImportLimits::new(OleanCheckLimits::new(
                            byte_limit,
                            Budget::for_stack_bytes(128 << 20),
                        )),
                    )
                    .map_err(|error| format!("import Init.Prelude: {error:?}"))?
                    .into_complete()
                    .map_err(|reason| format!("Init.Prelude admission incomplete: {reason:?}"))?
                    .engine
            };
            let environment = engine.environment();
            if native && std::env::args().nth(3).as_deref() == Some("Model") {
                print!("{}", refreshed_source_model(environment)?);
                return Ok(());
            }
            let table = fln_elab::implemented_by::ImplementedByTable::read(environment)
                .map_err(|e| format!("invalid Prelude implementation journal: {e:?}"))?;
            let implementations = environment
                .constants()
                .filter_map(|(name, _)| {
                    table.get(name).map(|target| (name.clone(), target.clone()))
                })
                .collect::<BTreeMap<_, _>>();
            let externs = fln_elab::externs::ExternTable::read(environment)
                .map_err(|e| format!("invalid Prelude extern journal: {e:?}"))?;
            if native {
                scalar_closures(environment)?;
            }
            let sections = carrier == "Nat" || native;
            let text = match (native, std::env::args().nth(3).as_deref()) {
                (true, Some("Text")) => true,
                (true, Some(group)) if group != "Nat" => {
                    return Err(format!("unknown Prelude group {group}"));
                }
                _ => false,
            };
            let roots = if text {
                vec![
                    "instDecidableEqString".to_owned(),
                    "instDecidableEqChar".to_owned(),
                    "Char.ofNatAux".to_owned(),
                ]
            } else if sections {
                vec![
                    "Nat.decEq".to_owned(),
                    "Nat.decLe".to_owned(),
                    "Nat.decLt".to_owned(),
                ]
            } else {
                vec![format!("instDecidableEq{carrier}")]
            };
            // Find every closure before emitting any records. A missing input
            // must not leave a partial inventory that looks complete.
            let groups = roots
                .into_iter()
                .map(|root| {
                    let found = if root == "Char.ofNatAux" {
                        dependency_closure_ex(
                            environment,
                            Some(&implementations),
                            vec![n(&root)],
                            false,
                            true,
                        )
                    } else {
                        dependencies(environment, &implementations, &root)
                    }?;
                    Ok::<_, String>((root, found))
                })
                .collect::<Result<Vec<_>, _>>()?;
            for (index, (root, found)) in groups.into_iter().enumerate() {
                eprintln!(
                    "{root}: {} logical and executable dependencies",
                    found.len()
                );
                if sections {
                    if index != 0 {
                        println!();
                    }
                    println!("@{root}");
                }
                let rows = execution_rows(environment, &implementations, &found, |label| {
                    externs.get(label).is_some()
                });
                if native {
                    use fln_hash::domain::{Domain, DomainHasher};
                    let mut hasher = DomainHasher::new(Domain::ArtifactClosureComponent);
                    hasher.update(b"fln.native-prelude-execution/1\0");
                    for line in rows.lines() {
                        let digest = line.split('\t').nth(1).expect("generated execution row");
                        hasher.update(digest.as_bytes());
                    }
                    eprintln!("{root} {} {}", found.len(), hasher.finalize());
                }
                print!("{rows}");
            }
            Ok(())
        })
        .map_err(|error| format!("could not spawn equality extractor: {error}"))?
        .join()
        .map_err(|_| "equality extraction worker panicked".to_owned())?
}
