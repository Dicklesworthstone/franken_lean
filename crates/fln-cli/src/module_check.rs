//! A named-module auditor: capture exactly the transitive artifact closure, then
//! send every declaration through the existing K1/independent-checker council.
//! No source elaboration, upstream process, import cache, or trusted-import bypass.
use fln::{
    Budget, ConstantInfo, DefinitionSafety, Engine, Environment, Expr, ExprNode, KVMap, LeafView,
    Name, OleanCheckLimits, OleanDecodeLimits, OleanModuleInput, Outcome,
};
use fln_cli::MultiplexerOutput;
use fln_server::json_string as quote;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::ffi::OsString;
use std::io::Read;
use std::num::NonZeroUsize;
use std::path::{Component, Path, PathBuf};
use std::time::Instant;

const STACK_BYTES: usize = 64 * 1024 * 1024;
const DEFAULT_BYTES: usize = 256 * 1024 * 1024;
const MAX_ROOTS: usize = 64;
const MAX_NAME_BYTES: usize = 16 * 1024;
const MAX_NAME_DEPTH: usize = 128;
pub(super) const HELP: &str = "Usage: fln check-module [--json] [--jobs N] [--max-bytes BYTES] [--max-steps N] [--olean-epoch TAG] MODULE ROOT...\n\nCheck one compiled module and every transitive import through K1 and the\nindependent checker. ROOTs are explicit .olean search directories; no\nambient LEAN_PATH, source files, cache records or upstream executables are used.\nOnly the requested closure is read, not unrelated artifacts under those roots.\nAmbiguous modules and traversed symlinks are refused. All companion parts\ncome from the same root. --max-bytes bounds the captured closure together\n(default 256 MiB); --max-steps overrides the per-declaration K1 and checker\nstep ceiling (default 500000000); --jobs is 1..64 (default 1); --olean-epoch\nselects a recognized Lean 4 header identity (default: v4.36.0).\n\nThe fln.check-module/1 report names every checked module and the content\nhashes of its captured parts. Success is declaration checking relative to\nthe artifacts' axioms, not validation of the axioms or execution of extensions.\nIt is not a whole-library, source-elaboration or full Lean compatibility claim.\n\nExit: 0 complete; 1 failed; 2 usage; 3 inconclusive/resource; 4 internal fault.\n";

pub(super) const COMPARE_HELP: &str = "Usage: fln compare-challenge [--config COMPARATOR_JSON] [--challenge-module MOD] [--solution-module MOD] [--theorem NAME]... [--definition NAME]... [--permitted-axiom NAME]... [--olean-epoch TAG] [--jobs N] [--max-bytes BYTES] [--max-steps N] [--json] ROOT...\n\nEnd-to-end dual-kernel (K1 + independent checker) statement, transitive\ndefinition, and axiom verifier compatible with comparator.json manifests.\n\n1. Checks 100% of solution-module's transitive .olean import closure through\n   both K1 and fln-checker under Release policy (zero skipped declarations).\n2. When a challenge module is supplied, verifies every target theorem is a\n   checked Theorem (never an Axiom) whose universe parameters, type, and full\n   transitive definition cone match the challenge specification.\n3. Audits the exact transitive axiom closure (including recursor rules) of\n   every target theorem, failing closed on sorryAx, Lean.ofReduceBool,\n   Lean.trustCompiler, Lean.reduceBool, any unsafe dependency, or any axiom\n   outside permitted_axioms (default: propext, Quot.sound, Classical.choice).\n\nExit: 0 verified; 1 failed/mismatch/forbidden-axiom; 2 usage; 3 inconclusive/resource; 4 internal fault.\n";

struct Config {
    module: Name,
    roots: Vec<PathBuf>,
    max_bytes: usize,
    max_steps: Option<u64>,
    jobs: NonZeroUsize,
    olean_epoch: Option<String>,
    json: bool,
}
struct Failure {
    code: u8,
    class: &'static str,
    detail: String,
}
type Result<T> = std::result::Result<T, Failure>;
impl Failure {
    fn new(code: u8, class: &'static str, detail: impl Into<String>) -> Self {
        Self {
            code,
            class,
            detail: detail.into(),
        }
    }
    fn input(detail: impl Into<String>) -> Self {
        Self::new(1, "input", detail)
    }
    fn resource(detail: impl Into<String>) -> Self {
        Self::new(3, "resource", detail)
    }
    fn usage(detail: impl Into<String>) -> Self {
        Self::new(2, "usage", detail)
    }
    fn io(path: &Path, error: std::io::Error) -> Self {
        Self::input(format!("{}: {error}", path.display()))
    }
    fn render(self, json: bool) -> MultiplexerOutput {
        let detail = fln_core::outcome::BoundedText::new(self.detail);
        let outcome = match self.code {
            2 => "usage-error",
            3 => "inconclusive",
            4 => "internal-fault",
            _ => "failed",
        };
        let (stdout, stderr) = if json {
            (
                format!(
                    "{{\"schema\":\"fln.check-module/1\",\"outcome\":{},\"authority\":false,\"class\":{},\"detail\":{},\"detailTruncated\":{}}}\n",
                    quote(outcome),
                    quote(self.class),
                    quote(detail.text()),
                    detail.truncated()
                ),
                String::new(),
            )
        } else {
            (
                String::new(),
                format!("fln check-module: {}: {}\n", self.class, detail.text()),
            )
        };
        MultiplexerOutput {
            stdout,
            stderr,
            exit_code: self.code,
        }
    }
}

fn decimal(value: &OsString, flag: &str) -> Result<usize> {
    let value = value
        .to_str()
        .filter(|s| !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit()))
        .ok_or_else(|| Failure::usage(format!("{flag} requires a decimal nonnegative integer")))?;
    value
        .parse()
        .map_err(|_| Failure::usage(format!("{flag} exceeds this platform's integer range")))
}
fn parse_epoch_tag(value: &OsString) -> Result<String> {
    let text = value
        .to_str()
        .ok_or_else(|| Failure::usage("--olean-epoch must be valid UTF-8"))?;
    if OleanDecodeLimits::new(1)
        .with_olean_epoch_tag(text)
        .is_none()
    {
        return Err(Failure::usage(format!(
            "unrecognized --olean-epoch `{text}`; recognized epochs: {}",
            OleanDecodeLimits::recognized_olean_epoch_tags().join(", ")
        )));
    }
    Ok(text.to_owned())
}

fn decimal_u64_positive(value: &OsString, flag: &str) -> Result<u64> {
    let value = value
        .to_str()
        .filter(|s| !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit()))
        .ok_or_else(|| Failure::usage(format!("{flag} requires a positive decimal integer")))?;
    let parsed: u64 = value
        .parse()
        .map_err(|_| Failure::usage(format!("{flag} exceeds 64-bit integer range")))?;
    if parsed == 0 {
        return Err(Failure::usage(format!(
            "{flag} requires a positive decimal integer"
        )));
    }
    Ok(parsed)
}

fn limits_with_epoch(
    max_bytes: usize,
    max_steps: Option<u64>,
    olean_epoch: Option<&str>,
) -> OleanCheckLimits {
    let mut limits = OleanCheckLimits::new(max_bytes, Budget::for_stack_bytes(STACK_BYTES));
    if let Some(steps) = max_steps {
        limits = limits.with_max_steps(steps);
    }
    match olean_epoch {
        Some(tag) => limits
            .with_olean_epoch_tag(tag)
            .expect("validated olean epoch tag"),
        None => limits,
    }
}

fn parse(arguments: Vec<OsString>) -> Result<Config> {
    let mut json = false;
    let mut max_bytes = None;
    let mut max_steps = None;
    let mut jobs = None;
    let mut olean_epoch = None;
    let mut positional = Vec::new();
    let mut options = true;
    let mut args = arguments.into_iter();
    while let Some(argument) = args.next() {
        if options && argument == "--" {
            options = false;
            continue;
        }
        if options && argument == "--json" {
            if json {
                return Err(Failure::usage("--json may be supplied only once"));
            }
            json = true;
            continue;
        }
        let text = argument.to_str().unwrap_or("");
        if options && (text == "--olean-epoch" || text.starts_with("--olean-epoch=")) {
            if olean_epoch.is_some() {
                return Err(Failure::usage("--olean-epoch may be supplied only once"));
            }
            let value = match text.strip_prefix("--olean-epoch=") {
                Some(s) => OsString::from(s),
                None => args
                    .next()
                    .ok_or_else(|| Failure::usage("--olean-epoch requires a value"))?,
            };
            olean_epoch = Some(parse_epoch_tag(&value)?);
            continue;
        }
        if options && (text == "--max-bytes" || text.starts_with("--max-bytes=")) {
            if max_bytes.is_some() {
                return Err(Failure::usage("--max-bytes may be supplied only once"));
            }
            let value = match text.strip_prefix("--max-bytes=") {
                Some(s) => OsString::from(s),
                None => args
                    .next()
                    .ok_or_else(|| Failure::usage("--max-bytes requires a value"))?,
            };
            max_bytes = Some(decimal(&value, "--max-bytes")?);
            continue;
        }
        if options && (text == "--max-steps" || text.starts_with("--max-steps=")) {
            if max_steps.is_some() {
                return Err(Failure::usage("--max-steps may be supplied only once"));
            }
            let value = match text.strip_prefix("--max-steps=") {
                Some(s) => OsString::from(s),
                None => args
                    .next()
                    .ok_or_else(|| Failure::usage("--max-steps requires a value"))?,
            };
            max_steps = Some(decimal_u64_positive(&value, "--max-steps")?);
            continue;
        }
        if options && (text == "--jobs" || text.starts_with("--jobs=")) {
            if jobs.is_some() {
                return Err(Failure::usage("--jobs may be supplied only once"));
            }
            let value = match text.strip_prefix("--jobs=") {
                Some(s) => OsString::from(s),
                None => args
                    .next()
                    .ok_or_else(|| Failure::usage("--jobs requires a value"))?,
            };
            let n = decimal(&value, "--jobs")?;
            if !(1..=64).contains(&n) {
                return Err(Failure::usage("--jobs must be in 1..64"));
            }
            jobs = NonZeroUsize::new(n);
            continue;
        }
        if options && argument.as_encoded_bytes().first() == Some(&b'-') {
            return Err(Failure::usage(format!(
                "unknown option {}",
                argument.to_string_lossy()
            )));
        }
        if positional.len() > MAX_ROOTS {
            return Err(Failure::usage("at most 64 search roots are permitted"));
        }
        positional.push(argument);
    }
    if positional.len() < 2 {
        return Err(Failure::usage(
            "a dotted module name and at least one search root are required",
        ));
    }
    let text = positional[0]
        .to_str()
        .filter(|s| !s.is_empty() && s.len() <= MAX_NAME_BYTES)
        .ok_or_else(|| Failure::usage("module name must be nonempty UTF-8 within 16 KiB"))?;
    let module = Name::from_components(text.split('.'));
    module_path(&module).map_err(|e| Failure::usage(e.detail))?;
    Ok(Config {
        module,
        roots: positional.into_iter().skip(1).map(PathBuf::from).collect(),
        max_bytes: max_bytes.unwrap_or(DEFAULT_BYTES),
        max_steps,
        jobs: jobs.unwrap_or(NonZeroUsize::MIN),
        olean_epoch,
        json,
    })
}

fn module_path(name: &Name) -> Result<PathBuf> {
    let mut names = Vec::new();
    let mut cursor = name.clone();
    let mut bytes = 0usize;
    while !cursor.is_anonymous() {
        if names.len() >= MAX_NAME_DEPTH {
            return Err(Failure::resource("module name exceeds 128 components"));
        }
        let LeafView::Str(part) = cursor.leaf_view() else {
            return Err(Failure::input("module names require textual components"));
        };
        bytes = bytes
            .checked_add(part.len())
            .filter(|n| *n <= MAX_NAME_BYTES)
            .ok_or_else(|| Failure::resource("module name exceeds 16 KiB"))?;
        let mut path_parts = Path::new(part).components();
        if part.is_empty()
            || part.ends_with(['.', ' '])
            || part.chars().any(|c| {
                c.is_control() || matches!(c, '/' | '\\' | ':' | '<' | '>' | '"' | '|' | '?' | '*')
            })
            || !matches!(path_parts.next(), Some(Component::Normal(_)))
            || path_parts.next().is_some()
        {
            return Err(Failure::input(
                "module name contains an unsafe filesystem component",
            ));
        }
        names.push(part.to_owned());
        cursor = cursor.parent();
    }
    if names.is_empty() {
        return Err(Failure::input("anonymous module names are not files"));
    }
    names.reverse();
    let mut path = names.iter().collect::<PathBuf>();
    // Append, rather than replacing a suffix in a quoted imported component.
    let mut filename = path
        .file_name()
        .ok_or_else(|| Failure::input("module has no filename"))?
        .to_os_string();
    filename.push(".olean");
    path.set_file_name(filename);
    Ok(path)
}

fn roots(paths: &[PathBuf]) -> Result<Vec<PathBuf>> {
    let mut result = BTreeSet::new();
    for path in paths {
        let metadata = std::fs::symlink_metadata(path).map_err(|e| Failure::io(path, e))?;
        if metadata.file_type().is_symlink() || !metadata.is_dir() {
            return Err(Failure::input(format!(
                "search root {} must be a real directory",
                path.display()
            )));
        }
        let canonical = path.canonicalize().map_err(|e| Failure::io(path, e))?;
        if !result.insert(canonical) {
            return Err(Failure::input("the same search root was supplied twice"));
        }
    }
    Ok(result.into_iter().collect())
}

/// Inspect every component below the selected root, including absent ancestors.
fn present(root: &Path, relative: &Path) -> Result<Option<PathBuf>> {
    let mut path = root.to_path_buf();
    let count = relative.components().count();
    for (index, component) in relative.components().enumerate() {
        let Component::Normal(component) = component else {
            return Err(Failure::input("module path is not relative"));
        };
        path.push(component);
        let metadata = match std::fs::symlink_metadata(&path) {
            Ok(m) => m,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(Failure::io(&path, e)),
        };
        if metadata.file_type().is_symlink() {
            return Err(Failure::input(format!(
                "refusing symlink {}",
                path.display()
            )));
        }
        if index + 1 < count && !metadata.is_dir() {
            return Err(Failure::input(format!(
                "{} is not a directory",
                path.display()
            )));
        }
        if index + 1 == count && !metadata.is_file() {
            return Err(Failure::input(format!(
                "{} is not a regular artifact",
                path.display()
            )));
        }
    }
    Ok(Some(path))
}

struct Module {
    name: Name,
    parts: [Option<Vec<u8>>; 3],
}
impl Module {
    fn input(&self) -> OleanModuleInput<'_> {
        OleanModuleInput {
            name: &self.name,
            artifact: self.parts[0].as_deref().expect("captured public part"),
            server_artifact: self.parts[1].as_deref(),
            private_artifact: self.parts[2].as_deref(),
        }
    }
}
fn capture_file(path: &Path, remaining: usize) -> Result<Vec<u8>> {
    let file = std::fs::File::open(path).map_err(|e| Failure::io(path, e))?;
    let metadata = file.metadata().map_err(|e| Failure::io(path, e))?;
    if !metadata.is_file() {
        return Err(Failure::input(format!(
            "{} is not a regular artifact",
            path.display()
        )));
    }
    if metadata.len() > remaining as u64 {
        return Err(Failure::resource(format!(
            "{} exceeds the remaining closure byte budget ({remaining})",
            path.display()
        )));
    }
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(metadata.len() as usize)
        .map_err(|_| Failure::resource("could not allocate artifact buffer"))?;
    file.take((remaining as u64).saturating_add(1))
        .read_to_end(&mut bytes)
        .map_err(|e| Failure::io(path, e))?;
    if bytes.len() > remaining {
        return Err(Failure::resource(
            "artifact grew beyond the closure byte budget",
        ));
    }
    Ok(bytes)
}
fn capture(config: &Config, search: &[PathBuf]) -> Result<(Vec<Module>, usize)> {
    capture_closure(
        &config.module,
        search,
        config.max_bytes,
        config.olean_epoch.as_deref(),
    )
}

fn capture_single_module(
    name: &Name,
    search: &[PathBuf],
    remaining: usize,
) -> Result<(Module, usize)> {
    let relative = module_path(name)?;
    let label = name.to_display_string();
    let mut selected = None;
    for root in search {
        let paths = [
            present(root, &relative)?,
            present(root, &relative.with_extension("olean.server"))?,
            present(root, &relative.with_extension("olean.private"))?,
        ];
        if paths[0].is_none() && (paths[1].is_some() || paths[2].is_some()) {
            return Err(Failure::input(format!(
                "{} has orphan companion parts under {}",
                label,
                root.display()
            )));
        }
        if paths[0].is_some() && selected.replace(paths).is_some() {
            return Err(Failure::input(format!(
                "module {label} occurs under multiple search roots"
            )));
        }
    }
    let paths = selected.ok_or_else(|| {
        Failure::input(format!(
            "module {label} is absent from the explicit search roots"
        ))
    })?;
    if paths[1].is_some() != paths[2].is_some() {
        return Err(Failure::input(format!(
            "module {label} requires both .olean.server and .olean.private companions"
        )));
    }
    let mut parts: [Option<Vec<u8>>; 3] = Default::default();
    let mut used = 0usize;
    for (slot, path) in parts.iter_mut().zip(paths) {
        if let Some(path) = path {
            let bytes = capture_file(&path, remaining.saturating_sub(used))?;
            used = used
                .checked_add(bytes.len())
                .ok_or_else(|| Failure::resource("closure byte accounting overflow"))?;
            *slot = Some(bytes);
        }
    }
    Ok((
        Module {
            name: name.clone(),
            parts,
        },
        used,
    ))
}

fn capture_closure(
    root_module: &Name,
    search: &[PathBuf],
    max_bytes: usize,
    olean_epoch: Option<&str>,
) -> Result<(Vec<Module>, usize)> {
    let mut pending = BTreeSet::from([root_module.clone()]);
    let mut loaded = BTreeMap::new();
    let mut used = 0usize;
    let limits = limits_with_epoch(max_bytes, None, olean_epoch);
    while let Some(name) = pending.pop_first() {
        if loaded.contains_key(&name) {
            continue;
        }
        let label = name.to_display_string();
        let (module, mod_bytes) =
            capture_single_module(&name, search, max_bytes.saturating_sub(used))?;
        used = used
            .checked_add(mod_bytes)
            .ok_or_else(|| Failure::resource("closure byte accounting overflow"))?;
        let imports = fln::olean_module_imports(
            module.parts[0].as_deref().expect("public part"),
            limits.decode,
        )
        .map_err(|e| {
            Failure::new(
                if e.is_resource_exhaustion() { 3 } else { 1 },
                "decode",
                format!("{label}: {e}"),
            )
        })?;
        loaded.insert(name, module);
        for dependency in imports {
            if !loaded.contains_key(&dependency) {
                pending.insert(dependency);
            }
            if loaded.len().saturating_add(pending.len()) > limits.max_modules {
                return Err(Failure::resource(
                    "module closure exceeds the module count budget",
                ));
            }
        }
    }
    Ok((loaded.into_values().collect(), used))
}

fn checking_failure(error: fln::OleanCheckError) -> Failure {
    use fln::{EngineAdmissionError as A, OleanCheckError as E};
    fn admission(error: &A) -> (u8, &'static str) {
        match error {
            A::BatchDeclaration { error, .. } => admission(error),
            A::CouncilNoAnswer { .. } | A::CouncilHalted { .. } => (3, "inconclusive"),
            A::AllocationFailure { .. } => (3, "resource"),
            A::CheckerBridge { .. } | A::UnexpectedPublication { .. } => (4, "internal-fault"),
            A::KernelRejected { .. } => (1, "kernel-rejection"),
            _ => (1, "admission"),
        }
    }
    let (code, class) = match &error {
        E::Admission(error) => admission(error),
        E::Decode(error) | E::ModuleDecode { error, .. } => {
            let (class, code) = error.disposition();
            (code, if class == "decode" { "check" } else { class })
        }
        E::ModuleLimit { .. }
        | E::TotalBytesLimit { .. }
        | E::DeclarationLimit { .. }
        | E::DependencyPresentationLimit { .. }
        | E::AllocationFailure { .. }
        | E::HostMemory { .. } => (3, "resource"),
        E::InternalInvariant { .. } => (4, "internal-fault"),
        E::IndependentReadingDiffers { .. } => (3, "inconclusive"),
        _ => (1, "check"),
    };
    Failure::new(code, class, error.to_string())
}

fn check(config: Config) -> Result<MultiplexerOutput> {
    let search = roots(&config.roots)?;
    let (modules, bytes) = capture(&config, &search)?;
    let inputs: Vec<_> = modules.iter().map(Module::input).collect();
    let limits = limits_with_epoch(
        config.max_bytes,
        config.max_steps,
        config.olean_epoch.as_deref(),
    );
    let checked = Engine::from_environment(Environment::new())
        .check_olean_modules_scheduled(
            &inputs,
            &KVMap::new(),
            limits.without_per_module_payloads(),
            fln::OleanFrontierJobs {
                threads: config.jobs,
                worker_stack_bytes: STACK_BYTES,
            },
            None,
        )
        .map_err(checking_failure)?;
    let checked = match checked {
        Outcome::Complete(checked) => checked,
        Outcome::Inconclusive(reason) => {
            return Err(Failure::new(3, "inconclusive", format!("{reason:?}")));
        }
        Outcome::InternalFault(fault) => {
            return Err(Failure::new(4, "internal-fault", format!("{fault:?}")));
        }
    };
    if checked.modules.len() != modules.len()
        || checked
            .modules
            .iter()
            .map(|m| &m.name)
            .collect::<BTreeSet<_>>()
            != modules.iter().map(|m| &m.name).collect::<BTreeSet<_>>()
    {
        return Err(Failure::new(
            4,
            "internal-fault",
            "council result does not cover the requested module closure",
        ));
    }
    let declarations: usize = checked.modules.iter().map(|m| m.declarations.len()).sum();
    let axioms = checked
        .engine
        .environment()
        .constants()
        .filter(|(_, c)| matches!(c, fln::ConstantInfo::Axiom(_)))
        .count();
    let stdout = if config.json {
        let mut rows = Vec::new();
        for module in &checked.modules {
            let captured = modules
                .binary_search_by(|m| m.name.cmp(&module.name))
                .ok()
                .map(|index| &modules[index])
                .ok_or_else(|| {
                    Failure::new(
                        4,
                        "internal-fault",
                        "checked module has no captured artifact",
                    )
                })?;
            let hashes: Vec<_> = captured
                .parts
                .iter()
                .map(|p| {
                    p.as_ref().map_or_else(
                        || "null".to_owned(),
                        |p| quote(&fln::artifact_byte_hash(p).to_hex()),
                    )
                })
                .collect();
            rows.push(format!("{{\"module\":{},\"declarations\":{},\"publicHash\":{},\"serverHash\":{},\"privateHash\":{}}}",quote(&module.name.to_display_string()),module.declarations.len(),hashes[0],hashes[1],hashes[2]));
        }
        format!(
            "{{\"schema\":\"fln.check-module/1\",\"outcome\":\"complete\",\"authority\":true,\"requestedModule\":{},\"scope\":\"transitive-import-closure\",\"trust\":\"recheck\",\"checkers\":[\"k1\",\"independent\"],\"moduleCount\":{},\"declarations\":{declarations},\"axiomDeclarations\":{axioms},\"artifactBytes\":{bytes},\"baseLogicalRoot\":{},\"resultLogicalRoot\":{},\"executed\":false,\"extensionsInterpreted\":false,\"modules\":[{}]}}\n",
            quote(&config.module.to_display_string()),
            modules.len(),
            quote(&checked.base_logical_root.0.to_hex()),
            quote(&checked.result_logical_root.0.to_hex()),
            rows.join(",")
        )
    } else {
        format!(
            "Checked {} and its complete import closure: {} modules, {declarations} declarations, {bytes} captured artifact bytes.\nK1 and the independent checker agreed; {axioms} axiom declarations are assumptions, not proved facts.\nNo code executed; no environment extensions interpreted. Unrelated modules were not checked.\n",
            config.module.to_display_string(),
            modules.len()
        )
    };
    drop_vec_parallel(checked.modules, config.jobs.get());
    drop_vec_parallel(modules, config.jobs.get());
    drop(checked.engine);
    Ok(MultiplexerOutput {
        stdout,
        stderr: String::new(),
        exit_code: 0,
    })
}

fn drop_vec_parallel<T: Send>(items: Vec<T>, max_threads: usize) {
    if cfg!(target_arch = "wasm32")
        || std::thread::panicking()
        || max_threads <= 1
        || items.len() < 1_024
    {
        drop(items);
        return;
    }
    let workers = max_threads.min(items.len()).min(16);
    let chunk_size = items.len().div_ceil(workers);
    let mut iter = items.into_iter();
    let mut chunks: Vec<Vec<T>> = Vec::with_capacity(workers);
    loop {
        let chunk: Vec<T> = iter.by_ref().take(chunk_size).collect();
        if chunk.is_empty() {
            break;
        }
        chunks.push(chunk);
    }
    std::thread::scope(|scope| {
        for chunk in chunks {
            let _ = std::thread::Builder::new()
                .name("fln-vec-drop".to_owned())
                .spawn_scoped(scope, move || drop(chunk));
        }
    });
}

pub(super) fn run(arguments: Vec<OsString>) -> MultiplexerOutput {
    if arguments
        .iter()
        .take_while(|arg| *arg != "--")
        .any(|arg| arg == "--help" || arg == "-h")
    {
        return MultiplexerOutput {
            stdout: HELP.to_owned(),
            stderr: String::new(),
            exit_code: 0,
        };
    }
    let json = arguments
        .iter()
        .take_while(|arg| *arg != "--")
        .any(|arg| arg == "--json");
    let config = match parse(arguments) {
        Ok(c) => c,
        Err(e) => return e.render(json),
    };
    let worker = std::thread::Builder::new()
        .name("fln-check-module".to_owned())
        .stack_size(STACK_BYTES)
        .spawn(move || check(config));
    match worker {
        Ok(worker) => match worker.join() {
            Ok(Ok(output)) => output,
            Ok(Err(error)) => error.render(json),
            Err(_) => Failure::new(
                4,
                "internal-fault",
                "module checking worker panicked; no result is authoritative",
            )
            .render(json),
        },
        Err(error) => Failure::new(
            3,
            "resource",
            format!("could not start bounded checking worker: {error}"),
        )
        .render(json),
    }
}

/// The standalone front doors share this routing; the embeddable council remains
/// the authority. Language-server transport keeps its existing binary adapter.
pub(super) fn dispatch(arguments: Vec<OsString>) -> MultiplexerOutput {
    let mut arguments = arguments.into_iter();
    let first = arguments.next();
    if first.as_deref() == Some(std::ffi::OsStr::new("check-module")) {
        return run(arguments.collect());
    }
    if first.as_deref() == Some(std::ffi::OsStr::new("compare-challenge")) {
        return run_compare_challenge(arguments.collect());
    }
    let help = first.as_deref().is_some_and(|s| s == "--help" || s == "-h");
    let mut output = fln_cli::run(first.into_iter().chain(arguments));
    if help && output.exit_code == 0 {
        output.stdout.push_str("\nNamed-module auditing:\n");
        output.stdout.push_str(HELP);
        output.stdout.push_str("\nChallenge verification:\n");
        output.stdout.push_str(COMPARE_HELP);
    }
    output
}

// ===========================================================================
// `fln compare-challenge`: comparator.json-compatible end-to-end proof judge
// ===========================================================================

const COMPARE_SCHEMA: &str = "fln.compare-challenge/1";
const FORBIDDEN_AXIOMS: &[&str] = &[
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
    "Lean.reduceBool",
];
const DEFAULT_PERMITTED_AXIOMS: &[&str] = &["propext", "Quot.sound", "Classical.choice"];

struct CompareConfig {
    challenge_module: Option<Name>,
    solution_module: Name,
    theorem_names: Vec<Name>,
    definition_names: Vec<Name>,
    permitted_axioms: BTreeSet<String>,
    roots: Vec<PathBuf>,
    max_bytes: usize,
    max_steps: Option<u64>,
    jobs: NonZeroUsize,
    olean_epoch: Option<String>,
    json: bool,
}

impl Failure {
    fn render_compare(self, json: bool) -> MultiplexerOutput {
        let detail = fln_core::outcome::BoundedText::new(self.detail);
        let outcome = match self.code {
            2 => "usage-error",
            3 => "inconclusive",
            4 => "internal-fault",
            _ => "failed",
        };
        let (stdout, stderr) = if json {
            (
                format!(
                    "{{\"schema\":{},\"outcome\":{},\"authority\":false,\"class\":{},\"detail\":{},\"detailTruncated\":{}}}\n",
                    quote(COMPARE_SCHEMA),
                    quote(outcome),
                    quote(self.class),
                    quote(detail.text()),
                    detail.truncated()
                ),
                String::new(),
            )
        } else {
            (
                String::new(),
                format!("fln compare-challenge: {}: {}\n", self.class, detail.text()),
            )
        };
        MultiplexerOutput {
            stdout,
            stderr,
            exit_code: self.code,
        }
    }
}

struct JsonCursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonCursor<'a> {
    fn new(text: &'a str) -> Self {
        Self {
            bytes: text.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn expect(&mut self, byte: u8) -> Result<()> {
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&byte) {
            self.pos += 1;
            Ok(())
        } else {
            Err(Failure::input(format!(
                "invalid comparator JSON at byte {}: expected '{}'",
                self.pos, byte as char
            )))
        }
    }

    fn parse_string(&mut self) -> Result<String> {
        self.expect(b'"')?;
        let mut out = String::new();
        while let Some(&b) = self.bytes.get(self.pos) {
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = *self
                        .bytes
                        .get(self.pos)
                        .ok_or_else(|| Failure::input("unterminated JSON string escape"))?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\x08'),
                        b'f' => out.push('\x0c'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let hex = self
                                .bytes
                                .get(self.pos..self.pos + 4)
                                .and_then(|s| std::str::from_utf8(s).ok())
                                .ok_or_else(|| Failure::input("truncated \\uXXXX escape"))?;
                            let code = u32::from_str_radix(hex, 16)
                                .map_err(|_| Failure::input("invalid \\uXXXX escape"))?;
                            let ch = char::from_u32(code)
                                .ok_or_else(|| Failure::input("unsupported surrogate \\uXXXX"))?;
                            out.push(ch);
                            self.pos += 4;
                        }
                        _ => return Err(Failure::input("unsupported JSON escape sequence")),
                    }
                }
                c if c < 0x20 => {
                    return Err(Failure::input("unescaped control byte in JSON string"));
                }
                _ => {
                    // Rewind 1 byte and consume a full valid UTF-8 char.
                    self.pos -= 1;
                    let rest = std::str::from_utf8(&self.bytes[self.pos..])
                        .map_err(|_| Failure::input("non-UTF-8 JSON input"))?;
                    let ch = rest
                        .chars()
                        .next()
                        .ok_or_else(|| Failure::input("unexpected EOF in JSON string"))?;
                    out.push(ch);
                    self.pos += ch.len_utf8();
                }
            }
        }
        Err(Failure::input("unterminated JSON string"))
    }

    fn parse_string_array(&mut self) -> Result<Vec<String>> {
        self.expect(b'[')?;
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(items);
        }
        loop {
            items.push(self.parse_string()?);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(items);
                }
                _ => {
                    return Err(Failure::input(format!(
                        "invalid comparator JSON array at byte {}",
                        self.pos
                    )));
                }
            }
        }
    }

    fn skip_value(&mut self, depth: usize) -> Result<()> {
        if depth > 32 {
            return Err(Failure::input("comparator JSON nesting depth exceeded"));
        }
        match self.peek() {
            Some(b'"') => {
                let _ = self.parse_string()?;
                Ok(())
            }
            Some(b'[') => {
                self.pos += 1;
                if self.peek() == Some(b']') {
                    self.pos += 1;
                    return Ok(());
                }
                loop {
                    self.skip_value(depth + 1)?;
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b']') => {
                            self.pos += 1;
                            return Ok(());
                        }
                        _ => return Err(Failure::input("malformed JSON array")),
                    }
                }
            }
            Some(b'{') => {
                self.pos += 1;
                if self.peek() == Some(b'}') {
                    self.pos += 1;
                    return Ok(());
                }
                loop {
                    let _ = self.parse_string()?;
                    self.expect(b':')?;
                    self.skip_value(depth + 1)?;
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            return Ok(());
                        }
                        _ => return Err(Failure::input("malformed JSON object")),
                    }
                }
            }
            Some(b't') if self.bytes[self.pos..].starts_with(b"true") => {
                self.pos += 4;
                Ok(())
            }
            Some(b'f') if self.bytes[self.pos..].starts_with(b"false") => {
                self.pos += 5;
                Ok(())
            }
            Some(b'n') if self.bytes[self.pos..].starts_with(b"null") => {
                self.pos += 4;
                Ok(())
            }
            Some(b'-' | b'0'..=b'9') => {
                while let Some(&b) = self.bytes.get(self.pos) {
                    if matches!(b, b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9') {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                Ok(())
            }
            _ => Err(Failure::input(format!(
                "unexpected token in comparator JSON at byte {}",
                self.pos
            ))),
        }
    }
}

#[derive(Default)]
struct ComparatorJsonManifest {
    challenge_module: Option<String>,
    solution_module: Option<String>,
    theorem_names: Vec<String>,
    definition_names: Vec<String>,
    permitted_axioms: Option<Vec<String>>,
}

fn parse_comparator_json(path: &Path) -> Result<ComparatorJsonManifest> {
    const MAX_JSON_BYTES: usize = 1024 * 1024;
    let bytes = capture_file(path, MAX_JSON_BYTES)?;
    let text = std::str::from_utf8(&bytes)
        .map_err(|_| Failure::input(format!("{}: non-UTF-8 JSON", path.display())))?;
    let mut cur = JsonCursor::new(text);
    cur.expect(b'{')?;
    let mut manifest = ComparatorJsonManifest::default();
    if cur.peek() != Some(b'}') {
        loop {
            let key = cur.parse_string()?;
            cur.expect(b':')?;
            match key.as_str() {
                "challenge_module" => {
                    if cur.peek() == Some(b'n') {
                        cur.skip_value(0)?;
                    } else {
                        manifest.challenge_module = Some(cur.parse_string()?);
                    }
                }
                "solution_module" => manifest.solution_module = Some(cur.parse_string()?),
                "theorem_names" => manifest.theorem_names = cur.parse_string_array()?,
                "definition_names" => manifest.definition_names = cur.parse_string_array()?,
                "permitted_axioms" => manifest.permitted_axioms = Some(cur.parse_string_array()?),
                _ => cur.skip_value(0)?,
            }
            match cur.peek() {
                Some(b',') => cur.pos += 1,
                Some(b'}') => {
                    cur.pos += 1;
                    break;
                }
                _ => {
                    return Err(Failure::input(format!(
                        "{}: malformed JSON object at byte {}",
                        path.display(),
                        cur.pos
                    )));
                }
            }
        }
    } else {
        cur.pos += 1;
    }
    if cur.peek().is_some() {
        return Err(Failure::input(format!(
            "{}: trailing data after JSON object",
            path.display()
        )));
    }
    Ok(manifest)
}

fn parse_dotted_name(text: &str, label: &str) -> Result<Name> {
    if text.is_empty() || text.len() > MAX_NAME_BYTES {
        return Err(Failure::usage(format!(
            "{label} must be nonempty UTF-8 within 16 KiB"
        )));
    }
    let parts: Vec<&str> = text.split('.').collect();
    if parts.len() > MAX_NAME_DEPTH {
        return Err(Failure::usage(format!(
            "{label} exceeds maximum name depth ({MAX_NAME_DEPTH})"
        )));
    }
    if parts.iter().any(|part| part.is_empty()) {
        return Err(Failure::usage(format!(
            "{label} `{text}` contains an empty dot-separated component"
        )));
    }
    Ok(Name::from_components(parts))
}

fn parse_compare(arguments: Vec<OsString>) -> Result<CompareConfig> {
    let mut config_path: Option<PathBuf> = None;
    let mut challenge_module: Option<String> = None;
    let mut solution_module: Option<String> = None;
    let mut theorems: Vec<String> = Vec::new();
    let mut definitions: Vec<String> = Vec::new();
    let mut permitted_cli: Vec<String> = Vec::new();
    let mut json = false;
    let mut max_bytes = None;
    let mut max_steps = None;
    let mut jobs = None;
    let mut olean_epoch = None;
    let mut roots_raw = Vec::new();
    let mut options = true;
    let mut args = arguments.into_iter();

    let take_opt = |flag: &str,
                    text: &str,
                    args: &mut std::vec::IntoIter<OsString>|
     -> Result<Option<OsString>> {
        if text == flag {
            let v = args
                .next()
                .ok_or_else(|| Failure::usage(format!("{flag} requires a value")))?;
            Ok(Some(v))
        } else if let Some(rest) = text.strip_prefix(flag).and_then(|s| s.strip_prefix('=')) {
            Ok(Some(OsString::from(rest)))
        } else {
            Ok(None)
        }
    };

    while let Some(argument) = args.next() {
        if options && argument == "--" {
            options = false;
            continue;
        }
        if options && argument == "--json" {
            if json {
                return Err(Failure::usage("--json may be supplied only once"));
            }
            json = true;
            continue;
        }
        let text = argument.to_str().unwrap_or("");
        if options {
            if let Some(v) = take_opt("--config", text, &mut args)? {
                if config_path.is_some() {
                    return Err(Failure::usage("--config may be supplied only once"));
                }
                config_path = Some(PathBuf::from(v));
                continue;
            }
            if let Some(v) = take_opt("--challenge-module", text, &mut args)? {
                challenge_module = Some(
                    v.to_str()
                        .ok_or_else(|| Failure::usage("--challenge-module must be UTF-8"))?
                        .to_owned(),
                );
                continue;
            }
            if let Some(v) = take_opt("--solution-module", text, &mut args)? {
                solution_module = Some(
                    v.to_str()
                        .ok_or_else(|| Failure::usage("--solution-module must be UTF-8"))?
                        .to_owned(),
                );
                continue;
            }
            if let Some(v) = take_opt("--theorem", text, &mut args)? {
                theorems.push(
                    v.to_str()
                        .ok_or_else(|| Failure::usage("--theorem must be UTF-8"))?
                        .to_owned(),
                );
                continue;
            }
            if let Some(v) = take_opt("--definition", text, &mut args)? {
                definitions.push(
                    v.to_str()
                        .ok_or_else(|| Failure::usage("--definition must be UTF-8"))?
                        .to_owned(),
                );
                continue;
            }
            if let Some(v) = take_opt("--permitted-axiom", text, &mut args)? {
                permitted_cli.push(
                    v.to_str()
                        .ok_or_else(|| Failure::usage("--permitted-axiom must be UTF-8"))?
                        .to_owned(),
                );
                continue;
            }
            if let Some(v) = take_opt("--olean-epoch", text, &mut args)? {
                if olean_epoch.is_some() {
                    return Err(Failure::usage("--olean-epoch may be supplied only once"));
                }
                olean_epoch = Some(parse_epoch_tag(&v)?);
                continue;
            }
            if let Some(v) = take_opt("--max-bytes", text, &mut args)? {
                if max_bytes.is_some() {
                    return Err(Failure::usage("--max-bytes may be supplied only once"));
                }
                max_bytes = Some(decimal(&v, "--max-bytes")?);
                continue;
            }
            if let Some(v) = take_opt("--max-steps", text, &mut args)? {
                if max_steps.is_some() {
                    return Err(Failure::usage("--max-steps may be supplied only once"));
                }
                max_steps = Some(decimal_u64_positive(&v, "--max-steps")?);
                continue;
            }
            if let Some(v) = take_opt("--jobs", text, &mut args)? {
                if jobs.is_some() {
                    return Err(Failure::usage("--jobs may be supplied only once"));
                }
                let n = decimal(&v, "--jobs")?;
                if !(1..=64).contains(&n) {
                    return Err(Failure::usage("--jobs must be in 1..64"));
                }
                jobs = NonZeroUsize::new(n);
                continue;
            }
            if argument.as_encoded_bytes().first() == Some(&b'-') {
                return Err(Failure::usage(format!(
                    "unknown option {}",
                    argument.to_string_lossy()
                )));
            }
        }
        if roots_raw.len() >= MAX_ROOTS {
            return Err(Failure::usage("at most 64 search roots are permitted"));
        }
        roots_raw.push(PathBuf::from(argument));
    }

    let manifest = match config_path.as_deref() {
        Some(path) => Some(parse_comparator_json(path)?),
        None => None,
    };

    let challenge_str =
        challenge_module.or_else(|| manifest.as_ref().and_then(|m| m.challenge_module.clone()));
    let solution_str = solution_module
        .or_else(|| manifest.as_ref().and_then(|m| m.solution_module.clone()))
        .ok_or_else(|| {
            Failure::usage(
                "compare-challenge requires --solution-module or --config with solution_module",
            )
        })?;
    if theorems.is_empty()
        && let Some(m) = &manifest
    {
        theorems = m.theorem_names.clone();
    }
    if definitions.is_empty()
        && let Some(m) = &manifest
    {
        definitions = m.definition_names.clone();
    }
    if theorems.is_empty() && definitions.is_empty() {
        return Err(Failure::usage(
            "compare-challenge requires at least one --theorem (or theorem_names in --config)",
        ));
    }
    if roots_raw.is_empty() {
        return Err(Failure::usage(
            "compare-challenge requires at least one explicit .olean search root",
        ));
    }

    let permitted_list: Vec<String> = if !permitted_cli.is_empty() {
        permitted_cli
    } else if let Some(Some(list)) = manifest.as_ref().map(|m| m.permitted_axioms.as_ref()) {
        list.clone()
    } else {
        DEFAULT_PERMITTED_AXIOMS
            .iter()
            .map(|s| (*s).to_owned())
            .collect()
    };
    let mut permitted_axioms = BTreeSet::new();
    for ax in permitted_list {
        if FORBIDDEN_AXIOMS.contains(&ax.as_str()) {
            return Err(Failure::input(format!(
                "axiom `{ax}` is unconditionally forbidden and may not appear in permitted_axioms"
            )));
        }
        permitted_axioms.insert(ax);
    }

    let solution_name = parse_dotted_name(&solution_str, "solution_module")?;
    module_path(&solution_name).map_err(|e| Failure::usage(e.detail))?;
    let challenge_name = match challenge_str {
        Some(s) => {
            let n = parse_dotted_name(&s, "challenge_module")?;
            module_path(&n).map_err(|e| Failure::usage(e.detail))?;
            Some(n)
        }
        None => None,
    };
    let theorem_names = theorems
        .iter()
        .map(|t| parse_dotted_name(t, "theorem name"))
        .collect::<Result<Vec<_>>>()?;
    let definition_names = definitions
        .iter()
        .map(|d| parse_dotted_name(d, "definition name"))
        .collect::<Result<Vec<_>>>()?;

    Ok(CompareConfig {
        challenge_module: challenge_name,
        solution_module: solution_name,
        theorem_names,
        definition_names,
        permitted_axioms,
        roots: roots_raw,
        max_bytes: max_bytes.unwrap_or(16 * 1024 * 1024 * 1024),
        max_steps,
        jobs: jobs.unwrap_or(NonZeroUsize::MIN),
        olean_epoch,
        json,
    })
}

/// Iterative DAG-memoized alpha-equality on `Expr`: compares exact structure,
/// universe levels, literals, projections, binder infos, and MData, ignoring
/// only human binder display names on `Lam`, `ForallE`, and `LetE`.
fn exprs_alpha_eq(left: &Expr, right: &Expr) -> bool {
    let mut seen: HashSet<(*const ExprNode, *const ExprNode)> = HashSet::new();
    let mut stack: Vec<(&Expr, &Expr)> = vec![(left, right)];
    while let Some((a, b)) = stack.pop() {
        let pa = std::ptr::from_ref(a.node());
        let pb = std::ptr::from_ref(b.node());
        if pa == pb || !seen.insert((pa, pb)) {
            continue;
        }
        match (a.node(), b.node()) {
            (ExprNode::BVar { idx: i1 }, ExprNode::BVar { idx: i2 }) => {
                if i1 != i2 {
                    return false;
                }
            }
            (ExprNode::FVar { id: i1 }, ExprNode::FVar { id: i2 }) => {
                if i1 != i2 {
                    return false;
                }
            }
            (ExprNode::MVar { id: i1 }, ExprNode::MVar { id: i2 }) => {
                if i1 != i2 {
                    return false;
                }
            }
            (ExprNode::Sort { level: l1 }, ExprNode::Sort { level: l2 }) => {
                if l1 != l2 {
                    return false;
                }
            }
            (
                ExprNode::Const {
                    name: n1,
                    levels: ls1,
                },
                ExprNode::Const {
                    name: n2,
                    levels: ls2,
                },
            ) => {
                if n1 != n2 || ls1 != ls2 {
                    return false;
                }
            }
            (ExprNode::App { f: f1, a: a1 }, ExprNode::App { f: f2, a: a2 }) => {
                stack.push((a1, a2));
                stack.push((f1, f2));
            }
            (
                ExprNode::Lam {
                    binder_type: t1,
                    body: b1,
                    binder_info: bi1,
                    ..
                },
                ExprNode::Lam {
                    binder_type: t2,
                    body: b2,
                    binder_info: bi2,
                    ..
                },
            )
            | (
                ExprNode::ForallE {
                    binder_type: t1,
                    body: b1,
                    binder_info: bi1,
                    ..
                },
                ExprNode::ForallE {
                    binder_type: t2,
                    body: b2,
                    binder_info: bi2,
                    ..
                },
            ) => {
                if bi1 != bi2 {
                    return false;
                }
                stack.push((b1, b2));
                stack.push((t1, t2));
            }
            (
                ExprNode::LetE {
                    type_: t1,
                    value: v1,
                    body: b1,
                    non_dep: nd1,
                    ..
                },
                ExprNode::LetE {
                    type_: t2,
                    value: v2,
                    body: b2,
                    non_dep: nd2,
                    ..
                },
            ) => {
                if nd1 != nd2 {
                    return false;
                }
                stack.push((b1, b2));
                stack.push((v1, v2));
                stack.push((t1, t2));
            }
            (ExprNode::Lit { literal: l1 }, ExprNode::Lit { literal: l2 }) => {
                if l1 != l2 {
                    return false;
                }
            }
            (ExprNode::MData { data: d1, expr: e1 }, ExprNode::MData { data: d2, expr: e2 }) => {
                if d1 != d2 {
                    return false;
                }
                stack.push((e1, e2));
            }
            (
                ExprNode::Proj {
                    struct_name: s1,
                    idx: i1,
                    expr: e1,
                },
                ExprNode::Proj {
                    struct_name: s2,
                    idx: i2,
                    expr: e2,
                },
            ) => {
                if s1 != s2 || i1 != i2 {
                    return false;
                }
                stack.push((e1, e2));
            }
            _ => return false,
        }
    }
    true
}

fn collect_expr_const_refs(expr: &Expr, out: &mut Vec<Name>) {
    let mut seen: HashSet<*const ExprNode> = HashSet::new();
    let mut stack: Vec<&Expr> = vec![expr];
    while let Some(cur) = stack.pop() {
        let ptr = std::ptr::from_ref(cur.node());
        if !seen.insert(ptr) {
            continue;
        }
        match cur.node() {
            ExprNode::Const { name, .. } => out.push(name.clone()),
            ExprNode::App { f, a } => {
                stack.push(a);
                stack.push(f);
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                stack.push(body);
                stack.push(binder_type);
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                stack.push(body);
                stack.push(value);
                stack.push(type_);
            }
            ExprNode::MData { expr, .. } => stack.push(expr),
            ExprNode::Proj {
                struct_name, expr, ..
            } => {
                out.push(struct_name.clone());
                stack.push(expr);
            }
            _ => {}
        }
    }
}

fn collect_const_info_refs(info: &ConstantInfo, include_theorem_body: bool, out: &mut Vec<Name>) {
    collect_expr_const_refs(&info.constant_val().type_, out);
    match info {
        ConstantInfo::Defn(v) => {
            for peer in &v.all {
                out.push(peer.clone());
            }
            collect_expr_const_refs(&v.value, out);
        }
        ConstantInfo::Opaque(v) => collect_expr_const_refs(&v.value, out),
        ConstantInfo::Thm(v) => {
            if include_theorem_body {
                collect_expr_const_refs(&v.value, out);
            }
        }
        ConstantInfo::Induct(v) => {
            for ctor in &v.ctors {
                out.push(ctor.clone());
            }
            for peer in &v.all {
                out.push(peer.clone());
            }
        }
        ConstantInfo::Ctor(v) => out.push(v.induct.clone()),
        ConstantInfo::Rec(v) => {
            for peer in &v.all {
                out.push(peer.clone());
            }
            for rule in &v.rules {
                out.push(rule.ctor.clone());
                collect_expr_const_refs(&rule.rhs, out);
            }
        }
        ConstantInfo::Axiom(_) | ConstantInfo::Quot(_) => {}
    }
}

fn constant_infos_match_definitionally(sol: &ConstantInfo, ch: &ConstantInfo) -> bool {
    let sol_cv = sol.constant_val();
    let ch_cv = ch.constant_val();
    if sol_cv.level_params != ch_cv.level_params || !exprs_alpha_eq(&sol_cv.type_, &ch_cv.type_) {
        return false;
    }
    match (sol, ch) {
        (ConstantInfo::Axiom(a), ConstantInfo::Axiom(b)) => a.is_unsafe == b.is_unsafe,
        (ConstantInfo::Defn(a), ConstantInfo::Defn(b)) => {
            a.safety == b.safety
                && a.hints == b.hints
                && a.all == b.all
                && exprs_alpha_eq(&a.value, &b.value)
        }
        // Proof irrelevance: a `Thm` referenced inside a statement expression
        // (e.g. a `Fin` or `Subtype` proof obligation) need only match by type;
        // `sol` has already been dual-kernel-checked and its axioms are audited.
        (ConstantInfo::Thm(_), ConstantInfo::Thm(_)) => true,
        (ConstantInfo::Opaque(a), ConstantInfo::Opaque(b)) => {
            a.is_unsafe == b.is_unsafe && exprs_alpha_eq(&a.value, &b.value)
        }
        (ConstantInfo::Quot(a), ConstantInfo::Quot(b)) => a.kind == b.kind,
        (ConstantInfo::Induct(a), ConstantInfo::Induct(b)) => {
            a.num_params == b.num_params
                && a.num_indices == b.num_indices
                && a.all == b.all
                && a.ctors == b.ctors
                && a.num_nested == b.num_nested
                && a.is_rec == b.is_rec
                && a.is_unsafe == b.is_unsafe
                && a.is_reflexive == b.is_reflexive
        }
        (ConstantInfo::Ctor(a), ConstantInfo::Ctor(b)) => {
            a.induct == b.induct
                && a.cidx == b.cidx
                && a.num_params == b.num_params
                && a.num_fields == b.num_fields
                && a.is_unsafe == b.is_unsafe
        }
        (ConstantInfo::Rec(a), ConstantInfo::Rec(b)) => {
            a.all == b.all
                && a.num_params == b.num_params
                && a.num_indices == b.num_indices
                && a.num_motives == b.num_motives
                && a.num_minors == b.num_minors
                && a.k == b.k
                && a.is_unsafe == b.is_unsafe
                && a.rules.len() == b.rules.len()
                && a.rules.iter().zip(&b.rules).all(|(r1, r2)| {
                    r1.ctor == r2.ctor
                        && r1.nfields == r2.nfields
                        && exprs_alpha_eq(&r1.rhs, &r2.rhs)
                })
        }
        _ => false,
    }
}

fn is_definition_constant(info: &ConstantInfo) -> bool {
    matches!(info, ConstantInfo::Defn(_) | ConstantInfo::Opaque(_))
}

fn is_unsafe_constant(info: &ConstantInfo) -> bool {
    match info {
        ConstantInfo::Axiom(v) => v.is_unsafe,
        ConstantInfo::Defn(v) => v.safety == DefinitionSafety::Unsafe,
        ConstantInfo::Opaque(v) => v.is_unsafe,
        ConstantInfo::Induct(v) => v.is_unsafe,
        ConstantInfo::Ctor(v) => v.is_unsafe,
        ConstantInfo::Rec(v) => v.is_unsafe,
        ConstantInfo::Thm(_) | ConstantInfo::Quot(_) => false,
    }
}

fn audit_theorem_axioms(
    env: &Environment,
    root_const: &Name,
) -> Result<(BTreeSet<String>, BTreeSet<String>)> {
    let mut visited: HashSet<Name> = HashSet::new();
    let mut queue: VecDeque<Name> = VecDeque::new();
    let mut axioms: BTreeSet<String> = BTreeSet::new();
    let mut unsafe_deps: BTreeSet<String> = BTreeSet::new();
    queue.push_back(root_const.clone());
    while let Some(name) = queue.pop_front() {
        if !visited.insert(name.clone()) {
            continue;
        }
        let Some(info) = env.find(&name) else {
            return Err(Failure::new(
                4,
                "internal-fault",
                format!(
                    "checked environment is missing referenced constant `{}`",
                    name.to_display_string()
                ),
            ));
        };
        if is_unsafe_constant(info) {
            unsafe_deps.insert(name.to_display_string());
        }
        if matches!(info, ConstantInfo::Axiom(_)) {
            axioms.insert(name.to_display_string());
        }
        let mut refs = Vec::new();
        collect_const_info_refs(info, true, &mut refs);
        for dep in refs {
            if !visited.contains(&dep) {
                queue.push_back(dep);
            }
        }
    }
    Ok((axioms, unsafe_deps))
}

fn decode_module_for_challenge(
    module: &Module,
    limits: OleanDecodeLimits,
) -> Result<Vec<ConstantInfo>> {
    let label = module.name.to_display_string();
    let decoded = match (module.parts[1].as_deref(), module.parts[2].as_deref()) {
        (Some(server), Some(private)) => fln::decode_olean_module_artifacts(
            module.parts[0].as_deref().expect("public part"),
            server,
            private,
            limits,
        ),
        (None, None) => {
            fln::decode_olean_artifact(module.parts[0].as_deref().expect("public part"), limits)
        }
        _ => {
            return Err(Failure::input(format!(
                "challenge module {label} has incomplete companion parts"
            )));
        }
    }
    .map_err(|e| {
        Failure::new(
            if e.is_resource_exhaustion() { 3 } else { 1 },
            "decode",
            format!("challenge module {label}: {e}"),
        )
    })?;
    Ok(decoded.constants)
}

fn compare_challenge(config: CompareConfig) -> Result<MultiplexerOutput> {
    let started = Instant::now();
    let search = roots(&config.roots)?;
    let limits = limits_with_epoch(
        config.max_bytes,
        config.max_steps,
        config.olean_epoch.as_deref(),
    );
    let epoch_tag = limits.olean_epoch_tag();
    let epoch_commit = limits.olean_epoch_commit();

    // Stage 1: Capture and dual-kernel check 100% of solution_module's closure.
    let (solution_modules, solution_bytes) = capture_closure(
        &config.solution_module,
        &search,
        config.max_bytes,
        config.olean_epoch.as_deref(),
    )?;
    let solution_inputs: Vec<_> = solution_modules.iter().map(Module::input).collect();
    let checked = Engine::from_environment(Environment::new())
        .check_olean_modules_scheduled(
            &solution_inputs,
            &KVMap::new(),
            limits.without_per_module_payloads(),
            fln::OleanFrontierJobs {
                threads: config.jobs,
                worker_stack_bytes: STACK_BYTES,
            },
            None,
        )
        .map_err(checking_failure)?;
    let checked = match checked {
        Outcome::Complete(checked) => checked,
        Outcome::Inconclusive(reason) => {
            return Err(Failure::new(3, "inconclusive", format!("{reason:?}")));
        }
        Outcome::InternalFault(fault) => {
            return Err(Failure::new(4, "internal-fault", format!("{fault:?}")));
        }
    };
    let solution_module_count = checked.modules.len();
    let solution_declarations: usize = checked.modules.iter().map(|m| m.declarations.len()).sum();
    // Free raw `.olean` bytes immediately after checking so Stage 2/3 stays lean.
    drop(solution_modules);

    let sol_env = checked.engine.environment();

    // Stage 2: Optional challenge comparison (statement + transitive definition cone).
    let mut definition_cone_checked: usize = 0;
    if let Some(challenge_mod) = &config.challenge_module {
        // Record the exact import graph and earliest defining module of every
        // constant from the already-checked solution closure. Shared modules
        // imported by `challenge_mod` are guaranteed identical (same explicit
        // search roots) and never need to be re-read from disk.
        let mut solution_imports: HashMap<Name, Vec<Name>> =
            HashMap::with_capacity(checked.modules.len());
        let mut solution_const_owner: HashMap<Name, Name> =
            HashMap::with_capacity(solution_declarations);
        for module in &checked.modules {
            solution_imports.insert(
                module.name.clone(),
                module
                    .decoded
                    .module
                    .imports
                    .iter()
                    .map(|imp| imp.module.clone())
                    .collect(),
            );
            for info in &module.decoded.constants {
                solution_const_owner
                    .entry(info.name().clone())
                    .or_insert_with(|| module.name.clone());
            }
            for decl in &module.declarations {
                solution_const_owner
                    .entry(decl.name.clone())
                    .or_insert_with(|| module.name.clone());
            }
        }
        let target_names: HashSet<&Name> = config
            .theorem_names
            .iter()
            .chain(config.definition_names.iter())
            .collect();

        // Discover all challenge-only modules not already checked in Stage 1 via
        // lightweight import-header traversal, then decode them in parallel across
        // `config.jobs` threads while keeping only constants relevant to `sol_env`
        // or target names.
        let mut challenge_shared_modules: HashSet<Name> = HashSet::new();
        let mut challenge_only_visited: HashSet<Name> = HashSet::new();
        let mut challenge_only_order: Vec<Name> = Vec::new();
        let mut pending_challenge: VecDeque<Name> = VecDeque::from([challenge_mod.clone()]);
        let mut challenge_bytes_used: usize = 0;

        while let Some(mod_name) = pending_challenge.pop_front() {
            if let Some(imports) = solution_imports.get(&mod_name) {
                if challenge_shared_modules.insert(mod_name) {
                    for dep in imports {
                        if !challenge_shared_modules.contains(dep) {
                            pending_challenge.push_back(dep.clone());
                        }
                    }
                }
                continue;
            }
            if !challenge_only_visited.insert(mod_name.clone()) {
                continue;
            }
            if challenge_shared_modules
                .len()
                .saturating_add(challenge_only_visited.len())
                > limits.max_modules
            {
                return Err(Failure::resource(
                    "challenge module closure exceeds the module count budget",
                ));
            }
            let label = mod_name.to_display_string();
            let (module, mod_bytes) = capture_single_module(
                &mod_name,
                &search,
                config.max_bytes.saturating_sub(challenge_bytes_used),
            )?;
            challenge_bytes_used = challenge_bytes_used
                .checked_add(mod_bytes)
                .ok_or_else(|| Failure::resource("challenge closure byte accounting overflow"))?;
            let imports = fln::olean_module_imports(
                module.parts[0].as_deref().expect("public part"),
                limits.decode,
            )
            .map_err(|e| {
                Failure::new(
                    if e.is_resource_exhaustion() { 3 } else { 1 },
                    "decode",
                    format!("challenge module {label}: {e}"),
                )
            })?;
            for dep in imports {
                if !challenge_shared_modules.contains(&dep)
                    && !challenge_only_visited.contains(&dep)
                {
                    pending_challenge.push_back(dep);
                }
            }
            drop(module);
            challenge_only_order.push(mod_name);
        }

        let mut challenge_only_consts: BTreeMap<Name, ConstantInfo> = BTreeMap::new();
        if !challenge_only_order.is_empty() {
            let worker_count = config.jobs.get().min(challenge_only_order.len());
            let next_index = std::sync::atomic::AtomicUsize::new(0);
            let slots: Vec<std::sync::Mutex<Option<Result<Vec<ConstantInfo>>>>> = (0
                ..challenge_only_order.len())
                .map(|_| std::sync::Mutex::new(None))
                .collect();
            let search_ref = &search;
            let order_ref = &challenge_only_order;
            let target_ref = &target_names;
            let slots_ref = &slots;
            let next_ref = &next_index;
            let decode_limits = limits.decode;
            let max_bytes = config.max_bytes;
            std::thread::scope(|scope| {
                let mut spawned = 0_usize;
                for worker_idx in 0..worker_count {
                    let worker = std::thread::Builder::new()
                        .name(format!("fln-challenge-dec-{worker_idx}"))
                        .stack_size(STACK_BYTES)
                        .spawn_scoped(scope, move || {
                            loop {
                                let idx =
                                    next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                if idx >= order_ref.len() {
                                    break;
                                }
                                let mod_name = &order_ref[idx];
                                let outcome = match std::panic::catch_unwind(
                                    std::panic::AssertUnwindSafe(|| {
                                        capture_single_module(mod_name, search_ref, max_bytes)
                                            .and_then(|(module, _)| {
                                                let consts = decode_module_for_challenge(
                                                    &module,
                                                    decode_limits,
                                                )?;
                                                Ok(consts
                                                    .into_iter()
                                                    .filter(|info| {
                                                        sol_env.find(info.name()).is_some()
                                                            || target_ref.contains(info.name())
                                                    })
                                                    .collect::<Vec<_>>())
                                            })
                                    }),
                                ) {
                                    Ok(res) => res,
                                    Err(_) => Err(Failure::new(
                                        4,
                                        "internal-fault",
                                        format!(
                                            "challenge module decode worker panicked on `{}`",
                                            mod_name.to_display_string()
                                        ),
                                    )),
                                };
                                if let Ok(mut guard) = slots_ref[idx].lock() {
                                    *guard = Some(outcome);
                                }
                            }
                        });
                    if worker.is_ok() {
                        spawned += 1;
                    }
                }
                if spawned == 0 {
                    // Synchronous fallback on the already-64-MiB compare-challenge thread
                    // if OS thread creation fails.
                    loop {
                        let idx = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if idx >= order_ref.len() {
                            break;
                        }
                        let mod_name = &order_ref[idx];
                        let outcome = capture_single_module(mod_name, search_ref, max_bytes)
                            .and_then(|(module, _)| {
                                let consts = decode_module_for_challenge(&module, decode_limits)?;
                                Ok(consts
                                    .into_iter()
                                    .filter(|info| {
                                        sol_env.find(info.name()).is_some()
                                            || target_ref.contains(info.name())
                                    })
                                    .collect::<Vec<_>>())
                            });
                        if let Ok(mut guard) = slots_ref[idx].lock() {
                            *guard = Some(outcome);
                        }
                    }
                }
            });
            for slot in slots {
                let consts = slot
                    .into_inner()
                    .map_err(|_| {
                        Failure::new(4, "internal-fault", "challenge decode slot mutex poisoned")
                    })?
                    .ok_or_else(|| {
                        Failure::new(
                            4,
                            "internal-fault",
                            "challenge decode worker exited without populating slot",
                        )
                    })??;
                for info in consts {
                    challenge_only_consts
                        .entry(info.name().clone())
                        .or_insert(info);
                }
            }
        }

        let is_in_challenge_shared = |name: &Name| -> bool {
            solution_const_owner
                .get(name)
                .is_some_and(|owner| challenge_shared_modules.contains(owner))
        };
        let lookup_challenge = |name: &Name| -> Option<&ConstantInfo> {
            challenge_only_consts.get(name).or_else(|| {
                is_in_challenge_shared(name)
                    .then(|| sol_env.find(name))
                    .flatten()
            })
        };

        let mut def_queue: VecDeque<Name> = VecDeque::new();
        let mut def_visited: HashSet<Name> = HashSet::new();

        for thm_name in &config.theorem_names {
            let label = thm_name.to_display_string();
            let Some(sol_info) = sol_env.find(thm_name) else {
                return Err(Failure::new(
                    1,
                    "statement-mismatch",
                    format!("solution closure does not declare theorem `{label}`"),
                ));
            };
            if !matches!(sol_info, ConstantInfo::Thm(_)) {
                return Err(Failure::new(
                    1,
                    "statement-mismatch",
                    format!("solution declaration `{label}` is not a checked Theorem"),
                ));
            }
            let Some(ch_info) = lookup_challenge(thm_name) else {
                return Err(Failure::new(
                    1,
                    "statement-mismatch",
                    format!("challenge closure does not declare theorem `{label}`"),
                ));
            };
            // A challenge target must itself be a theorem, not merely an axiom or
            // definition with a matching type. Only the solution is kernel-checked
            // in this stage, so silently accepting another declaration kind would
            // weaken the meaning of a successful statement comparison.
            if !matches!(ch_info, ConstantInfo::Thm(_)) {
                return Err(Failure::new(
                    1,
                    "statement-mismatch",
                    format!("challenge declaration `{label}` is not a Theorem"),
                ));
            }
            let sol_cv = sol_info.constant_val();
            let ch_cv = ch_info.constant_val();
            if sol_cv.level_params != ch_cv.level_params
                || !exprs_alpha_eq(&sol_cv.type_, &ch_cv.type_)
            {
                return Err(Failure::new(
                    1,
                    "statement-mismatch",
                    format!(
                        "theorem `{label}` signature/type differs between solution and challenge"
                    ),
                ));
            }
            let mut refs = Vec::new();
            collect_expr_const_refs(&ch_cv.type_, &mut refs);
            for dep in refs {
                def_queue.push_back(dep);
            }
        }

        for def_name in &config.definition_names {
            let label = def_name.to_display_string();
            let Some(sol_info) = sol_env.find(def_name) else {
                return Err(Failure::new(
                    1,
                    "definition-mismatch",
                    format!("solution closure does not declare definition `{label}`"),
                ));
            };
            let Some(ch_info) = lookup_challenge(def_name) else {
                return Err(Failure::new(
                    1,
                    "definition-mismatch",
                    format!("challenge closure does not declare definition `{label}`"),
                ));
            };
            if !is_definition_constant(sol_info) || !is_definition_constant(ch_info) {
                return Err(Failure::new(
                    1,
                    "definition-mismatch",
                    format!("required definition `{label}` is not a definition in both closures"),
                ));
            }
            def_queue.push_back(def_name.clone());
        }

        // Walk the full transitive definition cone of all challenge theorem statements
        // and required definitions to rule out definition spoofing / shadow constants.
        while let Some(name) = def_queue.pop_front() {
            if !def_visited.insert(name.clone()) {
                continue;
            }
            definition_cone_checked += 1;
            if let Some(ch_info) = challenge_only_consts.get(&name) {
                let Some(sol_info) = sol_env.find(&name) else {
                    return Err(Failure::new(
                        1,
                        "definition-mismatch",
                        format!(
                            "challenge definition `{}` is missing from checked solution environment",
                            name.to_display_string()
                        ),
                    ));
                };
                if !constant_infos_match_definitionally(sol_info, ch_info) {
                    return Err(Failure::new(
                        1,
                        "definition-mismatch",
                        format!(
                            "definition `{}` differs between solution and challenge specification",
                            name.to_display_string()
                        ),
                    ));
                }
                let mut refs = Vec::new();
                collect_const_info_refs(ch_info, false, &mut refs);
                for dep in refs {
                    if !def_visited.contains(&dep) {
                        def_queue.push_back(dep);
                    }
                }
            } else if is_in_challenge_shared(&name) {
                if sol_env.find(&name).is_none() {
                    return Err(Failure::new(
                        1,
                        "definition-mismatch",
                        format!(
                            "shared definition `{}` is missing from checked solution environment",
                            name.to_display_string()
                        ),
                    ));
                }
            } else {
                return Err(Failure::new(
                    1,
                    "definition-mismatch",
                    format!(
                        "definition `{}` referenced by challenge is missing from solution or challenge shared closure",
                        name.to_display_string()
                    ),
                ));
            }
        }
    } else {
        // Standalone mode (e.g. ExoticFourSphere): still require every target theorem
        // to exist in the dual-kernel-checked solution environment as a checked Theorem.
        for thm_name in &config.theorem_names {
            let label = thm_name.to_display_string();
            let Some(sol_info) = sol_env.find(thm_name) else {
                return Err(Failure::new(
                    1,
                    "statement-mismatch",
                    format!("solution closure does not declare theorem `{label}`"),
                ));
            };
            if !matches!(sol_info, ConstantInfo::Thm(_)) {
                return Err(Failure::new(
                    1,
                    "statement-mismatch",
                    format!("solution declaration `{label}` is not a checked Theorem"),
                ));
            }
        }
        for def_name in &config.definition_names {
            let label = def_name.to_display_string();
            let Some(info) = sol_env.find(def_name) else {
                return Err(Failure::new(
                    1,
                    "definition-mismatch",
                    format!("solution closure does not declare definition `{label}`"),
                ));
            };
            if !is_definition_constant(info) {
                return Err(Failure::new(
                    1,
                    "definition-mismatch",
                    format!("required definition `{label}` is not a definition"),
                ));
            }
        }
    }

    // Stage 3: Exact transitive axiom & unsafe-dependency audit for every target theorem/def.
    let mut theorem_reports: Vec<(String, BTreeSet<String>)> = Vec::new();
    let mut all_axioms: BTreeSet<String> = BTreeSet::new();
    let mut forbidden_found: BTreeSet<String> = BTreeSet::new();
    let mut unsafe_found: BTreeSet<String> = BTreeSet::new();

    for target in config
        .theorem_names
        .iter()
        .chain(config.definition_names.iter())
    {
        let (axioms, unsafe_deps) = audit_theorem_axioms(sol_env, target)?;
        for ax in &axioms {
            all_axioms.insert(ax.clone());
            if FORBIDDEN_AXIOMS.contains(&ax.as_str()) || !config.permitted_axioms.contains(ax) {
                forbidden_found.insert(ax.clone());
            }
        }
        for u in unsafe_deps {
            unsafe_found.insert(u);
        }
        theorem_reports.push((target.to_display_string(), axioms));
    }

    if !forbidden_found.is_empty() {
        return Err(Failure::new(
            1,
            "forbidden-axiom",
            format!(
                "disallowed axioms reachable from target theorems: {}",
                forbidden_found.into_iter().collect::<Vec<_>>().join(", ")
            ),
        ));
    }
    if !unsafe_found.is_empty() {
        return Err(Failure::new(
            1,
            "unsafe-dependency",
            format!(
                "unsafe declarations reachable from target theorems: {}",
                unsafe_found.into_iter().collect::<Vec<_>>().join(", ")
            ),
        ));
    }

    let elapsed_ms = started.elapsed().as_millis();
    let stdout = if config.json {
        let thm_json: Vec<String> = theorem_reports
            .iter()
            .map(|(name, axs)| {
                let ax_list: Vec<String> = axs.iter().map(|a| quote(a)).collect();
                format!(
                    "{{\"name\":{},\"axioms\":[{}]}}",
                    quote(name),
                    ax_list.join(",")
                )
            })
            .collect();
        let permitted_json: Vec<String> =
            config.permitted_axioms.iter().map(|a| quote(a)).collect();
        let used_json: Vec<String> = all_axioms.iter().map(|a| quote(a)).collect();
        let ch_json = config
            .challenge_module
            .as_ref()
            .map_or_else(|| "null".to_owned(), |n| quote(&n.to_display_string()));
        format!(
            "{{\"schema\":{},\"outcome\":\"verified\",\"authority\":true,\"oleanEpoch\":{},\"oleanCommit\":{},\"checkers\":[\"k1\",\"independent\"],\"solutionModule\":{},\"challengeModule\":{ch_json},\"solutionModuleCount\":{solution_module_count},\"solutionDeclarations\":{solution_declarations},\"artifactBytes\":{solution_bytes},\"definitionConeChecked\":{definition_cone_checked},\"permittedAxioms\":[{}],\"usedAxioms\":[{}],\"forbiddenAxiomsFound\":[],\"unsafeDepsFound\":[],\"resultLogicalRoot\":{},\"elapsedMs\":{elapsed_ms},\"verifiedTargets\":[{}]}}\n",
            quote(COMPARE_SCHEMA),
            quote(epoch_tag),
            quote(epoch_commit),
            quote(&config.solution_module.to_display_string()),
            permitted_json.join(","),
            used_json.join(","),
            quote(&checked.result_logical_root.0.to_hex()),
            thm_json.join(","),
        )
    } else {
        let mut out = format!(
            "VERIFIED end-to-end: {} (epoch {epoch_tag}, {epoch_commit})\n\
             Dual-kernel council (K1 + independent fln-checker): {solution_module_count} modules, {solution_declarations} declarations, {solution_bytes} bytes in {elapsed_ms} ms\n\
             Challenge statement & definition cone: {} ({definition_cone_checked} definitions checked)\n\
             Used axioms (all permitted): {}\n\
             Result logical root: {}\n",
            config.solution_module.to_display_string(),
            config.challenge_module.as_ref().map_or_else(
                || "standalone solution verification".to_owned(),
                |n| format!("exact match against {}", n.to_display_string())
            ),
            if all_axioms.is_empty() {
                "(none)".to_owned()
            } else {
                all_axioms.into_iter().collect::<Vec<_>>().join(", ")
            },
            checked.result_logical_root.0.to_hex(),
        );
        for (name, axs) in &theorem_reports {
            let list = if axs.is_empty() {
                "none".to_owned()
            } else {
                axs.iter().cloned().collect::<Vec<_>>().join(", ")
            };
            out.push_str(&format!("  theorem {name} [axioms: {list}]\n"));
        }
        out
    };
    drop_vec_parallel(checked.modules, config.jobs.get());
    drop(checked.engine);
    Ok(MultiplexerOutput {
        stdout,
        stderr: String::new(),
        exit_code: 0,
    })
}

pub(super) fn run_compare_challenge(arguments: Vec<OsString>) -> MultiplexerOutput {
    if arguments
        .iter()
        .take_while(|arg| *arg != "--")
        .any(|arg| arg == "--help" || arg == "-h")
    {
        return MultiplexerOutput {
            stdout: COMPARE_HELP.to_owned(),
            stderr: String::new(),
            exit_code: 0,
        };
    }
    let json = arguments
        .iter()
        .take_while(|arg| *arg != "--")
        .any(|arg| arg == "--json");
    let config = match parse_compare(arguments) {
        Ok(c) => c,
        Err(e) => return e.render_compare(json),
    };
    let worker = std::thread::Builder::new()
        .name("fln-compare-challenge".to_owned())
        .stack_size(STACK_BYTES)
        .spawn(move || compare_challenge(config));
    match worker {
        Ok(worker) => match worker.join() {
            Ok(Ok(output)) => output,
            Ok(Err(error)) => error.render_compare(json),
            Err(_) => Failure::new(
                4,
                "internal-fault",
                "compare-challenge worker panicked; no result is authoritative",
            )
            .render_compare(json),
        },
        Err(error) => Failure::new(
            3,
            "resource",
            format!("could not start bounded compare-challenge worker: {error}"),
        )
        .render_compare(json),
    }
}
