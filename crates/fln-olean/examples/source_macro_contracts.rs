//! Regenerate/check the quotation compiler's complete pinned comparison model.
//! This decodes independent pinned module bytes and never selects declarations
//! by an expected digest. It neither admits declarations nor executes Lean.
//! The default inventory uses checked-in Prelude facets. `--write-coercions`
//! and `--check-coercions` use the Init.Coe + Init.Notation + Init.Meta.Defs closure from
//! `FLN_REFERENCE_LIB`, checking every physical header against the exact pin.
//! `--write-raw-coercions` / `--check-raw-coercions` use only Init.Notation's
//! closure, so ordinary quoted rules need no unrelated scalar converters.
//! `--source-prelude <Prelude.olean>` prints the separate comparison inventory
//! for our own build of that module, `source_model.tsv`.

#![forbid(unsafe_code)]

use fln_core::expr::{Expr, ExprNode};
use fln_core::name::Name;
use fln_env::constants::{ConstantInfo, DefinitionSafety};
use fln_env::environment::Environment;
use fln_olean::decl::{ChainLimits, decode_chain_constants_from_parts};
use fln_olean::region::{OleanView, WalkBudget};
use fln_olean::source_extensions::{self, ExternEntry};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::PathBuf;

#[path = "../../fln/src/source_check/grammar/macros/model_encoding.rs"]
mod encoding;

const ROOTS: &str = include_str!("../../fln/src/source_check/grammar/macros/model_roots.txt");
const COERCION_ROOTS: &str =
    include_str!("../../fln/src/source_check/grammar/macros/coercions_model_roots.txt");
const RAW_COERCION_ROOTS: &str =
    include_str!("../../fln/src/source_check/grammar/macros/raw_coercions_model_roots.txt");
const BYTES: usize = 64 << 20;

#[derive(Clone, Copy)]
enum Model {
    Prelude,
    ScalarCoercions,
    RawCoercions,
}

impl Model {
    fn suffix(self) -> &'static str {
        match self {
            Self::Prelude => "",
            Self::ScalarCoercions => "-coercions",
            Self::RawCoercions => "-raw-coercions",
        }
    }

    fn roots(self) -> &'static str {
        match self {
            Self::Prelude => ROOTS,
            Self::ScalarCoercions => COERCION_ROOTS,
            Self::RawCoercions => RAW_COERCION_ROOTS,
        }
    }

    fn output(self) -> &'static str {
        match self {
            Self::Prelude => "model.tsv",
            Self::ScalarCoercions => "coercions_model.tsv",
            Self::RawCoercions => "raw_coercions_model.tsv",
        }
    }
}

struct Inputs {
    environment: Environment,
    implementations: BTreeMap<Name, Name>,
    externs: BTreeMap<Name, Vec<ExternEntry>>,
    noncomputable: BTreeSet<Name>,
}

impl Inputs {
    fn new() -> Self {
        Self {
            environment: Environment::new(),
            implementations: BTreeMap::new(),
            externs: BTreeMap::new(),
            noncomputable: BTreeSet::new(),
        }
    }

    fn add_parts(&mut self, exported: &[u8], server: &[u8], private: &[u8]) {
        for bytes in [exported, server, private] {
            fln_olean::pin::check_pinned_header(bytes).expect("exact pinned fixture identity");
        }
        let decoded =
            decode_chain_constants_from_parts(exported, server, private, ChainLimits::new(BYTES))
                .expect("complete independently decoded module");
        for info in decoded.constants {
            if let Some(previous) = self.environment.find(&info.constant_val().name) {
                assert!(
                    previous == &info,
                    "conflicting pinned declaration {}",
                    info.constant_val().name.to_display_string()
                );
                continue;
            }
            self.environment = self
                .environment
                .add_decl(info)
                .expect("unique actual declaration");
        }
        let view = OleanView::parse_with_dependencies(private, &[exported, server]).unwrap();
        let blocks = view
            .extension_payloads(WalkBudget::default(), BYTES)
            .unwrap();
        let metadata = source_extensions::decode(&blocks, Default::default()).unwrap();
        self.implementations.extend(
            metadata
                .implemented_by
                .into_iter()
                .map(|entry| (entry.declaration, entry.implementation)),
        );
        self.externs.extend(
            metadata
                .externs
                .into_iter()
                .map(|entry| (entry.declaration, entry.entries)),
        );
        self.noncomputable.extend(metadata.noncomputable);
    }

    fn add_reference_module(
        &mut self,
        library: &std::path::Path,
        module: &Name,
        seen: &mut BTreeSet<Name>,
        active: &mut BTreeSet<Name>,
    ) {
        if seen.contains(module) {
            return;
        }
        assert!(
            seen.len() < 256 && active.insert(module.clone()),
            "bounded acyclic pinned import graph"
        );
        let base = library.join(module.to_display_string().replace('.', "/"));
        let exported = std::fs::read(base.with_extension("olean")).expect("pinned exported module");
        let server =
            std::fs::read(base.with_extension("olean.server")).expect("pinned server module");
        let private =
            std::fs::read(base.with_extension("olean.private")).expect("pinned private module");
        for bytes in [&exported, &server, &private] {
            fln_olean::pin::check_pinned_header(bytes).expect("exact pinned module identity");
        }
        let views = [
            OleanView::parse(&exported).unwrap(),
            OleanView::parse_with_dependencies(&server, &[&exported]).unwrap(),
            OleanView::parse_with_dependencies(&private, &[&exported, &server]).unwrap(),
        ];
        for view in views {
            for import in view.module_data(WalkBudget::default()).unwrap().imports {
                self.add_reference_module(library, &import.module, seen, active);
            }
        }
        self.add_parts(&exported, &server, &private);
        active.remove(module);
        seen.insert(module.clone());
    }
}

fn references(info: &ConstantInfo, seen: &mut HashSet<usize>) -> BTreeSet<Name> {
    let mut names = BTreeSet::new();
    let mut expressions: Vec<&Expr> = vec![&info.constant_val().type_];
    match info {
        ConstantInfo::Defn(value) => {
            expressions.push(&value.value);
            names.extend(value.all.iter().cloned());
        }
        ConstantInfo::Opaque(value) => {
            expressions.push(&value.value);
            names.extend(value.all.iter().cloned());
        }
        ConstantInfo::Thm(value) => {
            expressions.push(&value.value);
            names.extend(value.all.iter().cloned());
        }
        ConstantInfo::Induct(value) => {
            names.extend(value.all.iter().cloned());
            names.extend(value.ctors.iter().cloned());
        }
        ConstantInfo::Ctor(value) => {
            names.insert(value.induct.clone());
        }
        ConstantInfo::Rec(value) => {
            names.extend(value.all.iter().cloned());
            names.extend(value.rules.iter().map(|rule| rule.ctor.clone()));
            expressions.extend(value.rules.iter().map(|rule| &rule.rhs));
        }
        ConstantInfo::Axiom(_) | ConstantInfo::Quot(_) => {}
    }
    while let Some(expression) = expressions.pop() {
        if !seen.insert(expression.allocation_identity()) {
            continue;
        }
        match expression.node() {
            ExprNode::Const { name, .. } => {
                names.insert(name.clone());
            }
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
                names.insert(struct_name.clone());
                expressions.push(expr);
            }
            ExprNode::MData { expr, .. } => expressions.push(expr),
            _ => {}
        }
    }
    names
}

fn generate(model: Model, source: Option<&std::path::Path>) -> String {
    let mut inputs = Inputs::new();
    if let Some(path) = source {
        assert!(matches!(model, Model::Prelude));
        inputs.add_parts(
            &std::fs::read(path).expect("native Prelude"),
            &std::fs::read(path.with_extension("olean.server")).expect("native server"),
            &std::fs::read(path.with_extension("olean.private")).expect("native private"),
        );
    } else if !matches!(model, Model::Prelude) {
        let library = PathBuf::from(
            std::env::var_os("FLN_REFERENCE_LIB")
                .expect("FLN_REFERENCE_LIB must name the exact pinned lib/lean directory"),
        );
        let mut seen = BTreeSet::new();
        let mut active = BTreeSet::new();
        let modules: &[&str] = match model {
            Model::Prelude => unreachable!("the Prelude uses checked-in fixtures"),
            Model::ScalarCoercions => &["Init.Coe", "Init.Notation", "Init.Meta.Defs"],
            Model::RawCoercions => &["Init.Notation"],
        };
        for module in modules {
            inputs.add_reference_module(
                &library,
                &Name::from_components(module.split('.')),
                &mut seen,
                &mut active,
            );
        }
    } else {
        let fixtures =
            fln_core::checked_manifest_dir!().join("../fln-conformance/fixtures/tag_attributes");
        let exported =
            std::fs::read(fixtures.join("prelude.olean")).expect("pinned exported fixture");
        let server =
            std::fs::read(fixtures.join("prelude.olean.server")).expect("pinned server fixture");
        let private =
            std::fs::read(fixtures.join("prelude.olean.private")).expect("pinned private fixture");
        inputs.add_parts(&exported, &server, &private);
    }
    let Inputs {
        environment,
        implementations,
        externs,
        noncomputable,
    } = inputs;
    let roots = model.roots();
    let mut pending = BTreeSet::new();
    let mut optional = BTreeSet::new();
    if source.is_some() {
        // The dictionary filter can select names from the pin's inventory.
        // Include those even when a different recursive worker or proof no
        // longer references them, and explicitly bind missing names to absence.
        for line in include_str!("../../fln/src/source_check/grammar/macros/model.tsv").lines() {
            if line.starts_with('#') || line.is_empty() {
                continue;
            }
            let (label, _) = line.split_once('\t').expect("pin inventory row");
            let name = encoding::decode_name(label).expect("pin inventory name");
            if !environment.contains(&name) {
                optional.insert(name.clone());
            }
            pending.insert(name);
        }
    }
    for root in roots
        .lines()
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
    {
        let spelling = root.strip_prefix('?').unwrap_or(root);
        let name = Name::from_components(spelling.split('.'));
        if root.starts_with('?') {
            optional.insert(name.clone());
        } else {
            optional.remove(&name);
        }
        pending.insert(name);
    }
    let mut seen = BTreeSet::new();
    let mut seen_expressions = HashSet::new();
    let mut rows = BTreeMap::new();
    while let Some(label) = pending.pop_first() {
        if !seen.insert(label.clone()) {
            continue;
        }
        let encoded = encoding::name(&label);
        assert_eq!(encoding::decode_name(&encoded).as_ref(), Some(&label));
        let Some(info) = environment.find(&label) else {
            assert!(
                optional.contains(&label),
                "missing actual dependency {}",
                label.to_display_string()
            );
            assert!(
                !implementations.contains_key(&label)
                    && !externs.contains_key(&label)
                    && !noncomputable.contains(&label)
            );
            rows.insert(encoded.clone(), format!("{encoded}\t-\t-\t-\tfalse"));
            continue;
        };
        let implementation = implementations.get(&label);
        let native = encoding::externs(externs.get(&label).map(|entries| {
            entries.iter().map(|entry| match entry {
                ExternEntry::Adhoc { backend } => encoding::External::Adhoc(backend),
                ExternEntry::Inline { backend, pattern } => {
                    encoding::External::Inline(backend, pattern)
                }
                ExternEntry::Standard { backend, symbol } => {
                    encoding::External::Standard(backend, symbol)
                }
                ExternEntry::Opaque => encoding::External::Opaque,
            })
        }));
        rows.insert(
            encoded.clone(),
            format!(
                "{encoded}\t{}\t{}\t{native}\t{}",
                environment.entry(&label).unwrap().digest().to_hex(),
                implementation
                    .map(encoding::name)
                    .unwrap_or_else(|| "-".to_owned()),
                noncomputable.contains(&label)
            ),
        );
        pending.extend(implementation.cloned());
        // Companions can alter native selection without a logical reference.
        // Record their actual presence or absence for every executable owner.
        if matches!(info, ConstantInfo::Defn(value) if value.safety == DefinitionSafety::Safe)
            || matches!(info, ConstantInfo::Opaque(value) if !value.is_unsafe)
        {
            let companion = Name::str(label.clone(), "_unsafe_rec");
            optional.insert(companion.clone());
            pending.insert(companion);
        }
        pending.extend(references(info, &mut seen_expressions));
    }
    let mut result = if source.is_some() {
        String::from("# Native Init.Prelude generated by source_macro_contracts --source-prelude\n")
    } else {
        format!(
            "# Generated by cargo run -p fln-olean --example source_macro_contracts -- --write{}\n# Pin {} {}; complete logical, constructor and execution dependency closure.\n# name\\tdigest-or-absent\\timplemented_by\\texterns\\tnoncomputable\n",
            model.suffix(),
            fln_olean::format::PIN_TAG,
            fln_olean::format::PIN_COMMIT
        )
    };
    for row in rows.into_values() {
        result.push_str(&row);
        result.push('\n');
    }
    result
}

fn source_inventory() -> String {
    let mut args = std::env::args_os().skip(2).map(PathBuf::from);
    let native = args.next().expect("expected a native Prelude.olean");
    assert!(args.next().is_none(), "exactly one native Prelude.olean");
    generate(Model::Prelude, Some(&native))
}

fn main() {
    let mode = std::env::args()
        .nth(1)
        .expect("use --write or --check, optionally suffixed -coercions or -raw-coercions");
    if mode == "--source-prelude" {
        let generated = std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn(source_inventory)
            .unwrap()
            .join()
            .unwrap();
        print!("{generated}");
        return;
    }
    assert!(
        matches!(
            mode.as_str(),
            "--write"
                | "--check"
                | "--write-coercions"
                | "--check-coercions"
                | "--write-raw-coercions"
                | "--check-raw-coercions"
        ),
        "use --write or --check, optionally suffixed -coercions or -raw-coercions"
    );
    let model = if mode.ends_with("-raw-coercions") {
        Model::RawCoercions
    } else if mode.ends_with("-coercions") {
        Model::ScalarCoercions
    } else {
        Model::Prelude
    };
    let generated = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || generate(model, None))
        .unwrap()
        .join()
        .unwrap();
    let output = fln_core::checked_manifest_dir!()
        .join("../fln/src/source_check/grammar/macros")
        .join(model.output());
    if mode.starts_with("--write") {
        std::fs::write(&output, &generated).unwrap();
    } else {
        assert_eq!(
            std::fs::read_to_string(&output).unwrap(),
            generated,
            "pinned source macro model drift"
        );
    }
    println!(
        "{}: {} pinned comparison rows",
        mode,
        generated
            .lines()
            .filter(|line| !line.starts_with('#'))
            .count()
    );
}
