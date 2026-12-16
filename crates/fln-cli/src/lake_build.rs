//! Checked TOML and native Lean package module builds. The `+Module:ir` and
//! `+Module:ir.sig` facets compile the supported source ABI. `+Module:ilean` emits checked
//! editor metadata. Library defaults require further artifacts.
use super::*;
use fln::source_check::modules::persisted::{ModuleProvenance, PersistedModules};
use fln::source_check::modules::reuse::{ImportPosture, ImportPostureReport};
use fln::source_check::modules::{SourceModuleCheckLimits, parse_source_header};
use fln::{Name, Outcome};
use fln_lake::{LakeConfig, ModuleGlob, TargetKind, library_module_is_buildable};
use std::path::Component;

mod environment;
mod executable;
mod explain;
mod local_dependencies;
mod update;
pub(super) use environment::run as run_environment;
pub(super) use executable::run_source;
pub(super) use executable::{DriverKind, ExecutableSelection, run as run_executable};
pub(super) use update::run as update_manifest;
#[path = "lake_config.rs"]
mod lean_config;
mod snapshot;
pub(crate) use explain::explain;

const MAX_MODULES: usize = 256;
const MAX_IMPORTS: usize = 4096;
const MAX_ARTIFACT_BYTES: usize = 64 * 1024 * 1024;
/// Ordinary source records and rebuild explanations do not bind macro code,
/// its census policy or selected syntax. Preserve that distinction durably.
const MACRO_RECORDS_UNAVAILABLE: &str = "disabled-imported-macros";
const MACRO_EXPLANATION_UNAVAILABLE: &str = "imported-macro build explanations do not yet bind executable IR, census policy and syntax selection";

struct Failure {
    class: &'static str,
    detail: String,
    authority: bool,
}
impl Failure {
    fn new(class: &'static str, detail: impl Into<String>) -> Self {
        Self {
            class,
            detail: detail.into(),
            authority: false,
        }
    }
    fn input(detail: impl Into<String>) -> Self {
        Self::new("input", detail)
    }
    fn parse(detail: impl Into<String>, error: &fln_parse::NatDefinitionParseError) -> Self {
        let (class, _, _) = fln::source_check::classify_parse_error(error);
        Self::new(class, detail)
    }
    fn unsupported(detail: impl Into<String>) -> Self {
        Self::new("unsupported", detail)
    }
    fn io(path: &Path, error: std::io::Error) -> Self {
        Self::new("io", format!("{}: {error}", path.display()))
    }
    fn render(self, json: bool) -> MultiplexerOutput {
        self.render_as(json, "fln.lake-build/2", "lake build")
    }
    fn render_as(self, json: bool, schema: &str, command: &str) -> MultiplexerOutput {
        // Cancellation, resource stops, unsupported capabilities, and internal
        // faults are nonanswers on both command surfaces, never ordinary
        // rejection (FL-INV-07).
        let (status, exit) = match self.class {
            "cancelled" | "resource" | "inconclusive" => ("inconclusive", 3),
            "internal-fault" => ("internal-fault", 4),
            "unsupported" | "capability" => ("unsupported", CAPABILITY_NOT_IMPLEMENTED_EXIT),
            _ => ("error", 1),
        };
        let detail = BoundedText::new(self.detail);
        let output = if json {
            format!(
                "{{\"schema\":{},\"status\":{},\"class\":{},\"authority\":{},\"error\":{},\"detailTruncated\":{}}}\n",
                json_string(schema),
                json_string(status),
                json_string(self.class),
                self.authority,
                json_string(detail.text()),
                detail.truncated()
            )
        } else if self.class == "missing-configuration" {
            format!(
                "error: [root]: no configuration file with a supported extension:\n{}\n",
                detail.text()
            )
        } else {
            format!("{command}: {}: {}\n", self.class, detail.text())
        };
        MultiplexerOutput::failure(output, exit)
    }
}
impl From<BoundedReadFailure> for Failure {
    fn from(error: BoundedReadFailure) -> Self {
        Self::new(error.class(), error.to_string())
    }
}

#[derive(Clone)]
struct Library {
    roots: Vec<Name>,
    globs: Option<Vec<ModuleGlob>>,
    directory: PathBuf,
}
impl Library {
    fn contains(&self, module: &Name) -> bool {
        library_module_is_buildable(module, &self.roots, self.globs.as_deref())
    }
}
struct Module {
    source: Vec<u8>,
    imports: Vec<Name>,
    module_system: bool,
}

struct SourceLocation {
    package: PathBuf,
    path: PathBuf,
}

fn name(text: &str) -> Result<Name, Failure> {
    if text.is_empty() || text.split('.').count() > 128 {
        return Err(Failure::input(
            "module name is empty or exceeds 128 components",
        ));
    }
    for component in text.split('.') {
        if component.is_empty()
            || !component
                .chars()
                .all(|c| c.is_alphanumeric() || c == '_' || c == '\'')
        {
            return Err(Failure::unsupported(format!(
                "module name `{text}` requires unsupported quoted or special components"
            )));
        }
    }
    Ok(Name::from_components(text.split('.')))
}

fn relative_directory(path: &Path) -> Result<(), Failure> {
    if path
        .components()
        .any(|component| !matches!(component, Component::Normal(_) | Component::CurDir))
    {
        return Err(Failure::unsupported(format!(
            "build and source directories must stay within the package: {}",
            path.display()
        )));
    }
    Ok(())
}

fn check_path(root: &Path, path: &Path, allow_missing: bool) -> Result<(), Failure> {
    let relative = path
        .strip_prefix(root)
        .map_err(|_| Failure::input("path escaped package"))?;
    let mut cursor = root.to_owned();
    for component in relative.components() {
        cursor.push(component);
        match std::fs::symlink_metadata(&cursor) {
            Ok(metadata) if metadata.file_type().is_symlink() => {
                return Err(Failure::input(format!(
                    "refusing symlink {}",
                    cursor.display()
                )));
            }
            Ok(_) => {}
            Err(error) if allow_missing && error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => return Err(Failure::io(&cursor, error)),
        }
    }
    Ok(())
}

fn source_path(module: &Name, libraries: &[Library]) -> Result<Option<PathBuf>, Failure> {
    let components = source_module_components(module)
        .ok_or_else(|| Failure::input("module names require textual components"))?;
    if components.iter().any(|part| {
        part.is_empty()
            || !part
                .chars()
                .all(|c| c.is_alphanumeric() || c == '_' || c == '\'')
    }) {
        return Err(Failure::unsupported(format!(
            "module `{}` requires unsupported quoted or special path components",
            module.to_display_string()
        )));
    }
    let mut found = None;
    for library in libraries {
        if library.contains(module) {
            let candidate = library.directory.join(source_import_relative_path(module)?);
            if found
                .as_ref()
                .is_some_and(|previous| previous != &candidate)
            {
                return Err(Failure::input(format!(
                    "module `{}` belongs to libraries with different source directories",
                    module.to_display_string()
                )));
            }
            found = Some(candidate);
        }
    }
    Ok(found)
}

#[derive(Clone, Copy)]
enum ConfigurationSelection {
    /// Lake's extensionless selector probes Lean before TOML.
    Default,
    Toml,
    Lean,
}

struct Configuration {
    config: LakeConfig,
    /// The exact bytes parsed/evaluated, never a later read of the same path.
    input: (PathBuf, String),
    /// Absence of Lean selected TOML through the extensionless selector.
    default_toml: bool,
    imports: Option<ImportPostureReport>,
}

/// `None` keeps rebuild explanations entirely read-only: selected Lean
/// configurations are unavailable rather than evaluated to reconstruct a graph.
type ConfigurationEvaluation = Option<(std::num::NonZeroUsize, ImportPosture)>;

/// Lake rejects executable targets that claim the same root module, even when
/// their target names or source directories differ.
fn validate_executable_roots(config: &LakeConfig) -> Result<(), Failure> {
    let mut roots = BTreeMap::new();
    for target in &config.targets {
        if target.kind != TargetKind::Executable {
            continue;
        }
        let [root] = target.roots.as_slice() else {
            return Err(Failure::input(
                "an executable must have exactly one root module",
            ));
        };
        let module = name(root)?;
        if let Some(previous) = roots.insert(module, &target.name) {
            return Err(Failure::input(format!(
                "executable targets `{previous}` and `{}` share root module `{root}`",
                target.name
            )));
        }
    }
    Ok(())
}

fn library_sources(root: &Path, config: &LakeConfig) -> Result<Vec<Library>, Failure> {
    relative_directory(&config.src_dir)?;
    relative_directory(&config.build_dir)?;
    let mut libraries = Vec::new();
    for target in &config.targets {
        if target.kind != TargetKind::Library {
            continue;
        }
        let directory = target.src_dir.as_deref().unwrap_or(Path::new("."));
        relative_directory(directory)?;
        libraries.push(Library {
            roots: target
                .roots
                .iter()
                .map(|root| name(root))
                .collect::<Result<_, _>>()?,
            globs: target.globs.clone(),
            directory: root.join(&config.src_dir).join(directory),
        });
    }
    Ok(libraries)
}

/// The same module name cannot stand for two source/configuration owners in a
/// single compilation. Keep the selected owner through publication and snapshot
/// reconstruction instead of erasing package qualifiers after argument parsing.
type ModuleOwners<'a> = BTreeMap<Name, &'a local_dependencies::Package>;

struct BuildPlan<'a> {
    entries: Vec<Name>,
    owners: ModuleOwners<'a>,
    ir: BTreeSet<Name>,
    ilean: BTreeSet<Name>,
    /// Query results preserve request order and duplicates independently of
    /// the deduplicated compilation graph and its combined facet demands.
    requests: Vec<(Name, ModuleFacet)>,
}

#[derive(Clone, Copy)]
enum ModuleFacet {
    Olean,
    OleanServer,
    OleanPrivate,
    Ir,
    IrSig,
    Ilean,
}

impl ModuleFacet {
    fn parse(facet: &str) -> Option<Self> {
        [
            Self::Olean,
            Self::OleanServer,
            Self::OleanPrivate,
            Self::Ir,
            Self::IrSig,
            Self::Ilean,
        ]
        .into_iter()
        .find(|candidate| candidate.extension() == facet)
    }

    fn extension(self) -> &'static str {
        match self {
            Self::Olean => "olean",
            Self::OleanServer => "olean.server",
            Self::OleanPrivate => "olean.private",
            Self::Ir => "ir",
            Self::IrSig => "ir.sig",
            Self::Ilean => "ilean",
        }
    }

    fn requires_module_system(self) -> bool {
        matches!(self, Self::OleanServer | Self::OleanPrivate | Self::IrSig)
    }
}

#[derive(Clone, Copy)]
pub(super) enum BuildCommand {
    Build { quiet: bool },
    Query,
}

impl BuildCommand {
    fn failure(self, error: Failure, json: bool) -> MultiplexerOutput {
        match self {
            Self::Build { .. } => error.render(json),
            Self::Query => error.render_as(json, "fln.lake-query/1", "lake query"),
        }
    }
}

/// The pin's `resolveTargetBaseSpec` tries an existing source file before
/// interpreting an unprefixed target as a package/name selector
/// (`Lake/CLI/Build.lean`). The path is relative to the invocation directory,
/// even when `--dir` selects a different workspace. Reuse the same configured
/// source-to-module mapping as `lake lean`, retaining the selected package's
/// configuration and output directory throughout the build.
fn source_file_target<'a>(
    sources: &'a local_dependencies::Sources,
    target: &str,
) -> Result<Option<(Name, &'a local_dependencies::Package)>, Failure> {
    if target.starts_with(['+', '@']) {
        return Ok(None);
    }
    let path =
        std::path::absolute(target).map_err(|error| Failure::io(Path::new(target), error))?;
    let metadata = match std::fs::symlink_metadata(&path) {
        Ok(metadata) => metadata,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(Failure::io(&path, error)),
    };
    if metadata.is_dir() {
        return Ok(None);
    }
    // Check every component before canonicalizing: resolving a symlink first
    // would erase the existing source-containment guard's refusal evidence.
    let filesystem_root = path
        .ancestors()
        .last()
        .ok_or_else(|| Failure::input("source target has no filesystem root"))?;
    check_path(filesystem_root, &path, false)?;
    if !metadata.is_file() {
        return Err(Failure::input(format!(
            "source target is not a regular file: {}",
            path.display(),
        )));
    }
    let path = path
        .canonicalize()
        .map_err(|error| Failure::io(&path, error))?;
    let Some((module, location)) = sources.source_file(&path)? else {
        // An unrelated existing file must not hide a declared target with
        // the same spelling. The pin resumes ordinary target-name lookup.
        return Ok(None);
    };
    for package in &sources.packages {
        if package.root == location.package && package.target_path(&module)?.as_ref() == Some(&path)
        {
            return Ok(Some((module, package)));
        }
    }
    // A library and executable may share a module name but select different
    // files. The name-keyed compilation graph cannot silently substitute the
    // executable's source for the library file the user actually selected.
    Err(Failure::unsupported(format!(
        "source file `{}` conflicts with another target owning module `{}`",
        path.display(),
        module.to_display_string(),
    )))
}

fn module_target<'a>(
    sources: &'a local_dependencies::Sources,
    target: &str,
) -> Result<(Name, &'a local_dependencies::Package), Failure> {
    if let Some(selected) = source_file_target(sources, target)? {
        return Ok(selected);
    }
    let (package, module) = if !target.starts_with('+')
        && let Some((package, module)) = target.split_once('/')
    {
        if module.contains('/') {
            return Err(Failure::input(format!(
                "invalid module target `{target}`: more than one package separator",
            )));
        }
        (
            Some(sources.package(package.strip_prefix('@').unwrap_or(package))?),
            module,
        )
    } else if target.starts_with('@') {
        return Err(Failure::unsupported(format!(
            "package target `{target}` has no module facet; select @package/+Module:olean or @package/+Module:ir",
        )));
    } else {
        (None, target)
    };
    let named_target = |package: &local_dependencies::Package| {
        let identity = fln_lake::canonical_package_name(module);
        package
            .config
            .targets
            .iter()
            .any(|target| fln_lake::canonical_package_name(&target.name) == identity)
    };
    if !module.starts_with('+')
        && package.map_or_else(|| sources.packages.iter().any(named_target), named_target)
    {
        return Err(Failure::unsupported(format!(
            "target `{module}` has no library or executable olean facet; select the module explicitly as +{module}:olean"
        )));
    }
    if package.is_none()
        && !module.starts_with('+')
        && sources
            .packages
            .iter()
            .any(|package| package.identity == fln_lake::canonical_package_name(module))
    {
        return Err(Failure::unsupported(format!(
            "package target `{module}` has no module facet; select +{module}:olean or +{module}:ir",
        )));
    }
    let module = name(module.strip_prefix('+').unwrap_or(module))?;
    let owner = match package {
        Some(package) => package.target_path(&module)?.map(|_| package),
        None => sources
            .resolve_target_package(&module)?
            .map(|(package, _)| package),
    }
    .ok_or_else(|| {
        Failure::input(format!(
            "module `{}` does not belong to a declared lean_lib or lean_exe root{}",
            module.to_display_string(),
            package.map_or_else(String::new, |package| format!(
                " in package `{}`",
                package.identity,
            )),
        ))
    })?;
    Ok((module, owner))
}

/// Explicit source-file selectors have a .lean path before the facet.
fn source_facet(target: &str) -> Option<(&str, &str)> {
    let (selector, facet) = target.rsplit_once(':')?;
    if selector.starts_with(['+', '@']) || selector.contains("/+") || !selector.ends_with(".lean") {
        return None;
    }
    Some((selector, facet))
}

fn plan_modules<'a>(
    sources: &'a local_dependencies::Sources,
    targets: &[String],
) -> Result<BuildPlan<'a>, Failure> {
    if targets.is_empty() {
        return Err(Failure::unsupported(
            "default library and executable facets are unavailable; request +Module:olean for a declared lean_lib module",
        ));
    }
    if targets.len() > MAX_MODULES {
        return Err(Failure::new("resource", "build target count exceeds 256"));
    }
    let mut plan = BuildPlan {
        entries: Vec::new(),
        owners: BTreeMap::new(),
        ir: BTreeSet::new(),
        ilean: BTreeSet::new(),
        requests: Vec::new(),
    };
    for target in targets {
        let Some((module, facet)) = target.rsplit_once(':') else {
            return Err(Failure::unsupported(format!(
                "default target `{target}` requires Lean artifacts or executable linking that are unavailable; request +Module:olean for a declared library module"
            )));
        };
        let facet = ModuleFacet::parse(facet).ok_or_else(|| {
            Failure::unsupported(format!(
                "facet `{facet}` is unavailable; supported module facets: +Module:olean, +Module:olean.server, +Module:olean.private, +Module:ir, +Module:ir.sig, +Module:ilean"
            ))
        })?;
        let (module, owner) = module_target(sources, module)?;
        if let Some(previous) = plan.owners.get(&module) {
            if !std::ptr::eq(*previous, owner) {
                return Err(Failure::unsupported(format!(
                    "module `{}` selects different packages in one build",
                    module.to_display_string(),
                )));
            }
        } else {
            plan.entries.push(module.clone());
            plan.owners.insert(module.clone(), owner);
        }
        plan.requests.push((module.clone(), facet));
        match facet {
            ModuleFacet::Ir | ModuleFacet::IrSig => {
                plan.ir.insert(module);
            }
            ModuleFacet::Ilean => {
                plan.ilean.insert(module);
            }
            ModuleFacet::Olean | ModuleFacet::OleanServer | ModuleFacet::OleanPrivate => {}
        }
    }
    Ok(plan)
}

/// Resolve build and query selectors against the outputs of this compilation
/// before publishing anything. Source-level eligibility was checked before compilation.
fn requested_outputs(
    plan: &BuildPlan<'_>,
    artifacts: &BTreeMap<Name, ModuleArtifacts>,
    destinations: &BTreeMap<Name, (PathBuf, PathBuf)>,
) -> Result<Vec<PathBuf>, Failure> {
    let mut paths = Vec::with_capacity(plan.requests.len());
    for (module, facet) in &plan.requests {
        let family = artifacts
            .get(module)
            .ok_or_else(|| Failure::new("internal-fault", "requested module was not built"))?;
        let extension = facet.extension();
        if !family.parts().any(|(part, _)| part == extension) {
            return Err(Failure::new(
                "internal-fault",
                format!(
                    "module `{}` did not produce its {extension} facet",
                    module.to_display_string(),
                ),
            ));
        }
        let (_, directory) = destinations.get(module).ok_or_else(|| {
            Failure::new("internal-fault", "requested module has no output owner")
        })?;
        let path = directory
            .join(source_import_relative_path(module)?)
            .with_extension(extension);
        paths.push(path);
    }
    Ok(paths)
}

/// Lake prints one target result per line, including repeated requests.
fn query_results(paths: &[PathBuf], json: bool) -> String {
    let mut output = String::new();
    for path in paths {
        let path = path.display().to_string();
        if json {
            output.push_str(&json_string(&path));
        } else {
            output.push_str(&path);
        }
        output.push('\n');
    }
    output
}

fn load_sources_with(
    entries: &[Name],
    max_bytes: usize,
    mut resolve: impl FnMut(&Name) -> Result<Option<SourceLocation>, Failure>,
) -> Result<BTreeMap<Name, Module>, Failure> {
    let mut pending: BTreeSet<_> = entries.iter().cloned().collect();
    let mut modules = BTreeMap::new();
    let mut source_bytes = 0usize;
    let mut import_count = 0usize;
    while let Some(module) = pending.pop_first() {
        if modules.contains_key(&module) {
            continue;
        }
        if modules.len() >= MAX_MODULES {
            return Err(Failure::new("resource", "source module count exceeds 256"));
        }
        let location = resolve(&module)?
            .ok_or_else(|| Failure::input("source module lost its package owner"))?;
        let path = location.path;
        check_path(&location.package, &path, false)?;
        if !source_import_candidate_is_file(&path)? {
            return Err(Failure::input(format!(
                "missing source module {}",
                path.display()
            )));
        }
        let source =
            read_bounded_cumulative(&path, &mut source_bytes, max_bytes, "Lake module source")?;
        let header = parse_source_header(&source)
            .map_err(|error| Failure::parse(format!("{}: {error}", path.display()), &error))?;
        fln::source_check::modules::validate_source_header(&module, &header).map_err(|error| {
            let (class, _, _) = error.disposition();
            Failure::new(class, error.to_string())
        })?;
        let mut imports = header.imports;
        if !header.prelude && !imports.contains(&Name::from_components(["Init"])) {
            imports.insert(0, Name::from_components(["Init"]));
        }
        import_count = import_count
            .checked_add(imports.len())
            .filter(|n| *n <= MAX_IMPORTS)
            .ok_or_else(|| Failure::new("resource", "source import count exceeds 4096"))?;
        for imported in &imports {
            if resolve(imported)?.is_some() {
                pending.insert(imported.clone());
            }
        }
        modules.insert(
            module,
            Module {
                source,
                imports,
                module_system: header.module_system,
            },
        );
    }
    Ok(modules)
}

#[derive(Debug, PartialEq, Eq)]
struct CompanionArtifacts {
    server: Vec<u8>,
    private: Vec<u8>,
}

#[derive(Debug, PartialEq, Eq)]
struct ModuleArtifacts {
    exported: Vec<u8>,
    companions: Option<CompanionArtifacts>,
    ir_sig: Option<Vec<u8>>,
    ir: Option<Vec<u8>>,
    ilean: Option<Vec<u8>>,
}

impl ModuleArtifacts {
    /// Install both companions before publishing the family's public root.
    fn parts(&self) -> impl Iterator<Item = (&'static str, &[u8])> {
        self.companions
            .iter()
            .flat_map(|parts| {
                [
                    ("olean.server", parts.server.as_slice()),
                    ("olean.private", parts.private.as_slice()),
                ]
            })
            .chain(self.ir_sig.iter().map(|bytes| ("ir.sig", bytes.as_slice())))
            .chain(self.ir.iter().map(|bytes| ("ir", bytes.as_slice())))
            .chain(self.ilean.iter().map(|bytes| ("ilean", bytes.as_slice())))
            .chain(std::iter::once(("olean", self.exported.as_slice())))
    }
}

fn artifact_part_path(path: &Path, suffix: &str) -> PathBuf {
    match suffix {
        "olean" => path.to_path_buf(),
        "olean.server" | "olean.private" => {
            let mut name = path.as_os_str().to_os_string();
            name.push(suffix.strip_prefix("olean").expect("olean companion"));
            PathBuf::from(name)
        }
        _ => path.with_extension(suffix),
    }
}

/// The Lean front door shares Lake's bounded, rollback-capable family writer.
/// Metadata may have a separate destination or be the only requested artifact.
/// The requested file names never change the checked module's logical name.
pub(super) fn publish_lean_artifacts(
    artifact: Option<fln::source_check::modules::SourceModuleArtifact>,
    olean: Option<&Path>,
    metadata: Option<(&Path, Vec<u8>)>,
) -> Result<(), MultiplexerOutput> {
    let publish = || -> Result<(), Failure> {
        let family = match (artifact, olean) {
            (Some(mut artifact), Some(_)) => {
                let mut limits = fln::source_check::modules::SourceModuleIrLimits::new(
                    fln::EngineExecutionLimits::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES),
                );
                limits.writer.container.max_bytes = MAX_ARTIFACT_BYTES as u64;
                let (ir_sig, ir) = if artifact.companions.is_some() {
                    let compiled = artifact.compile_ir(limits).map_err(|error| {
                        let (class, authority, _) = error.disposition();
                        Failure {
                            class,
                            authority,
                            detail: error.to_string(),
                        }
                    })?;
                    let ir = match compiled {
                        Outcome::Complete(encoded) => encoded.bytes,
                        Outcome::Inconclusive(reason) => {
                            return Err(Failure::new(
                                "inconclusive",
                                format!(
                                    "module IR compilation exhausted its resources: {reason:?}"
                                ),
                            ));
                        }
                        Outcome::InternalFault(fault) => {
                            return Err(Failure::new(
                                "internal-fault",
                                format!("module IR compilation faulted: {fault:?}"),
                            ));
                        }
                    };
                    let ir_sig = fln::source_check::modules::empty_ir_sig_bytes(
                        &artifact.name,
                        MAX_ARTIFACT_BYTES as u64,
                    )
                    .map_err(|error| {
                        let (class, authority, _) = error.disposition();
                        Failure {
                            class,
                            authority,
                            detail: error.to_string(),
                        }
                    })?;
                    (Some(ir_sig), Some(ir))
                } else {
                    let compiled = artifact.compile_embedded_ir(limits).map_err(|error| {
                        let (class, authority, _) = error.disposition();
                        Failure {
                            class,
                            authority,
                            detail: error.to_string(),
                        }
                    })?;
                    match compiled {
                        Outcome::Complete(()) => (None, None),
                        Outcome::Inconclusive(reason) => {
                            return Err(Failure::new(
                                "inconclusive",
                                format!(
                                    "legacy IR compilation exhausted its resources: {reason:?}"
                                ),
                            ));
                        }
                        Outcome::InternalFault(fault) => {
                            return Err(Failure::new(
                                "internal-fault",
                                format!("legacy IR compilation faulted: {fault:?}"),
                            ));
                        }
                    }
                };
                Some(ModuleArtifacts {
                    exported: artifact.bytes,
                    companions: artifact.companions.map(|parts| CompanionArtifacts {
                        server: parts.server,
                        private: parts.private,
                    }),
                    ir_sig,
                    ir,
                    ilean: None,
                })
            }
            (None, None) => None,
            _ => {
                return Err(Failure::new(
                    "internal-fault",
                    "Lean logical artifact and output destination disagree",
                ));
            }
        };
        let mut outputs = Vec::new();
        let mut public_root = None;
        let mut unreplaced = Vec::new();
        if let (Some(family), Some(path)) = (&family, olean) {
            let (root, path) = lean_output_destination(path)?;
            for (suffix, bytes) in family.parts() {
                let output = PublicationOutput {
                    root: root.clone(),
                    directory: root.clone(),
                    path: artifact_part_path(&path, suffix),
                    bytes,
                };
                if suffix == "olean" {
                    public_root = Some(output);
                } else {
                    outputs.push(output);
                }
            }
            for suffix in ["ir.sig", "ir", "ilean", "olean.server", "olean.private"] {
                unreplaced.push((root.clone(), artifact_part_path(&path, suffix)));
            }
        }
        if let Some((path, bytes)) = &metadata {
            let (root, path) = lean_output_destination(path)?;
            outputs.push(PublicationOutput {
                root: root.clone(),
                directory: root,
                path,
                bytes,
            });
        }
        // Install separately named metadata before the family's public root.
        outputs.extend(public_root);
        if outputs.is_empty() {
            return Err(Failure::new(
                "internal-fault",
                "Lean artifact publication has no outputs",
            ));
        }
        publish_prepared_paths_with(&outputs, &unreplaced, fln::publish_file_atomic)?;
        Ok(())
    };
    publish().map_err(|error| error.render_as(false, "fln.lean-compile/1", "lean"))
}

fn lean_output_destination(path: &Path) -> Result<(PathBuf, PathBuf), Failure> {
    let parent = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let root = std::fs::canonicalize(parent).map_err(|error| Failure::io(parent, error))?;
    let file = path
        .file_name()
        .ok_or_else(|| Failure::input("output path has no file name"))?;
    let output = root.join(file);
    Ok((root, output))
}

struct Compilation {
    artifacts: BTreeMap<Name, ModuleArtifacts>,
    elaborated_modules: usize,
    reused_modules: usize,
    /// Modules re-admitted from persisted records (bead `franken_lean-z8j.1.1`).
    cached_modules: usize,
    /// Each module's first provenance in this build, in build order.
    modules: Vec<ModuleProvenance>,
    /// One per external `.olean` closure obtained, in the order obtained.
    imports: Vec<ImportPostureReport>,
    macro_reports: Vec<(Name, source_check::ModuleMacroReport)>,
}

struct CompileFacets<'a> {
    entries: &'a [Name],
    executable: &'a BTreeSet<Name>,
    metadata: &'a BTreeSet<Name>,
    cancellation: Option<&'a dyn fln::CancellationProbe>,
}

/// Every local dependency of an executable or editor target needs its companion.
/// Other requested admission-only targets keep their independent facet contract.
fn companion_modules(entries: &BTreeSet<Name>, modules: &BTreeMap<Name, Module>) -> BTreeSet<Name> {
    let mut pending: Vec<_> = entries.iter().cloned().collect();
    let mut executable = BTreeSet::new();
    while let Some(name) = pending.pop() {
        if let Some(module) = modules.get(&name)
            && executable.insert(name)
        {
            pending.extend(module.imports.iter().cloned());
        }
    }
    executable
}

/// Regenerate installed companions from the checked sources even when the
/// caller selects a different facet this time. Disk bytes are never compiler
/// inputs. Publication checks again under the package locks, so a concurrently
/// added companion cannot silently survive next to a different public root.
fn required_companions(
    requested: &BTreeSet<Name>,
    suffixes: &[&str],
    destinations: &BTreeMap<Name, (PathBuf, PathBuf)>,
    modules: &BTreeMap<Name, Module>,
) -> Result<BTreeSet<Name>, Failure> {
    let mut entries = requested.clone();
    for (module, (root, directory)) in destinations {
        let base = directory.join(source_import_relative_path(module)?);
        for suffix in suffixes {
            let path = base.with_extension(suffix);
            check_path(root, &path, true)?;
            match std::fs::symlink_metadata(&path) {
                Ok(info) if info.is_file() => {
                    entries.insert(module.clone());
                }
                Ok(_) => {
                    return Err(Failure::input(format!(
                        "output is not a regular file: {}",
                        path.display()
                    )));
                }
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
                Err(error) => return Err(Failure::io(&path, error)),
            }
        }
    }
    Ok(companion_modules(&entries, modules))
}

fn compile(
    root: &Path,
    facets: CompileFacets<'_>,
    modules: &BTreeMap<Name, Module>,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    records: Option<PersistedModules<'_>>,
    macro_config: Option<&source_check::ImportedMacroConfig>,
) -> Result<Compilation, Failure> {
    let cancellation = facets.cancellation;
    let mut artifacts = BTreeMap::new();
    let mut imports = Vec::new();
    let mut macro_reports = Vec::new();
    let mut elaborated_modules = 0usize;
    let mut reused_modules = 0usize;
    let mut cached_modules = 0usize;
    let mut provenance: Vec<ModuleProvenance> = Vec::new();
    // Retain only one external world, never one large engine per target. Target
    // order is observable on failure and is not rearranged to manufacture hits.
    let mut active: Option<(Vec<Name>, source_check::ModuleBuildContext)> = None;
    let admission = fln::EngineAdmissionLimits::new(fln::Budget::for_stack_bytes(
        SOURCE_RUN_KERNEL_STACK_BYTES,
    ));
    let limits = SourceModuleCheckLimits::new(
        fln::SourceCheckLimits::new(admission).with_worker_threads(jobs.get()),
    );
    let mut artifact_bytes = 0usize;
    for entry in facets.entries {
        if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
            return Err(Failure::new(
                "cancelled",
                "module build cancelled before compiling target",
            ));
        }
        let mut closure = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut external = Vec::new();
        let mut pending = vec![entry.clone()];
        while let Some(name) = pending.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            if let Some(module) = modules.get(&name) {
                closure.insert(name);
                // Preserve declared order across local dependencies. Sorting
                // external roots changes equal-priority instance selection.
                pending.extend(module.imports.iter().rev().cloned());
            } else {
                external.push(name);
            }
        }
        let inputs: Vec<_> = closure
            .iter()
            .map(|name| fln::SourceModuleInput {
                name,
                source: &modules.get(name).expect("loaded dependency").source,
            })
            .collect();
        // The import receipt retains exact per-module declaration and metadata
        // provenance. The facade projects each local module's own external
        // closure and declared order; sibling imports are never ambient.
        // The exact ordered external roots bind this invocation's immutable
        // import snapshot. Disk outputs never become checked cache entries.
        if active.as_ref().is_none_or(|(roots, _)| roots != &external) {
            let (context, report) = source_check::ModuleBuildContext::load(
                &external,
                root,
                jobs,
                posture,
                limits,
                macro_config,
                &inputs,
            )
            .map_err(|(class, detail, authority)| Failure {
                class,
                detail,
                authority,
            })?;
            if let Some(report) = report {
                imports.push(report);
            }
            active = Some((external, context));
        }
        let budget = fln::OleanWriteBudget {
            max_bytes: MAX_ARTIFACT_BYTES as u64,
            ..Default::default()
        };
        let built = active
            .as_mut()
            .expect("the current external context is installed")
            .1
            .compile_with_cancel(&inputs, entry, budget, records, cancellation)
            .map_err(|(class, detail, authority)| Failure {
                class,
                detail,
                authority,
            })?;
        let (built, macro_report) = match built {
            Outcome::Complete(built) => built,
            Outcome::Inconclusive(reason) => {
                let class = if matches!(
                    reason.cause,
                    fln_core::outcome::InconclusiveCause::Cancelled { .. }
                ) {
                    "cancelled"
                } else {
                    "inconclusive"
                };
                return Err(Failure::new(
                    class,
                    format!("module build did not complete: {reason:?}"),
                ));
            }
            Outcome::InternalFault(fault) => {
                return Err(Failure::new(
                    "internal-fault",
                    format!("module build faulted: {fault:?}"),
                ));
            }
        };
        if let Some(report) = macro_report {
            macro_reports.push((entry.clone(), report));
        }
        elaborated_modules += built.elaborated_modules;
        reused_modules += built.reused_modules;
        cached_modules += built.persisted_modules;
        for row in built.modules {
            if !provenance.iter().any(|seen| seen.name == row.name) {
                provenance.push(row);
            }
        }
        for mut artifact in built.artifacts {
            let ir = if facets.executable.contains(&artifact.name) {
                let mut limits = fln::source_check::modules::SourceModuleIrLimits::new(
                    fln::EngineExecutionLimits::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES),
                );
                limits.writer.container.max_bytes = MAX_ARTIFACT_BYTES as u64;
                let result = artifact.compile_ir(limits).map_err(|error| {
                    let (class, authority, _) = error.disposition();
                    Failure {
                        class,
                        authority,
                        detail: error.to_string(),
                    }
                })?;
                match result {
                    Outcome::Complete(encoded) => Some(encoded.bytes),
                    Outcome::Inconclusive(reason) => {
                        return Err(Failure::new(
                            "inconclusive",
                            format!("module IR compilation exhausted its resources: {reason:?}"),
                        ));
                    }
                    Outcome::InternalFault(fault) => {
                        return Err(Failure::new(
                            "internal-fault",
                            format!("module IR compilation faulted: {fault:?}"),
                        ));
                    }
                }
            } else {
                None
            };
            let ilean = if facets.metadata.contains(&artifact.name) {
                // Each metadata entry accepts only its own dependency closure.
                // Reuse captured inputs; descendants must not become ambient.
                let metadata_closure =
                    companion_modules(&BTreeSet::from([artifact.name.clone()]), modules);
                let metadata_inputs: Vec<_> = inputs
                    .iter()
                    .filter(|input| metadata_closure.contains(input.name))
                    .map(|input| fln::SourceModuleInput {
                        name: input.name,
                        source: input.source,
                    })
                    .collect();
                let outcome = active
                    .as_mut()
                    .expect("the current external context is installed")
                    .1
                    .ilean(
                        &metadata_inputs,
                        &artifact.name,
                        MAX_ARTIFACT_BYTES,
                        cancellation,
                    )
                    .map_err(|(class, detail, authority)| Failure {
                        class,
                        detail,
                        authority,
                    })?;
                match outcome {
                    Outcome::Complete(bytes) => Some(bytes),
                    Outcome::Inconclusive(reason) => {
                        let class = if matches!(
                            reason.cause,
                            fln_core::outcome::InconclusiveCause::Cancelled { .. }
                        ) {
                            "cancelled"
                        } else {
                            "inconclusive"
                        };
                        return Err(Failure::new(
                            class,
                            format!("module .ilean generation did not complete: {reason:?}"),
                        ));
                    }
                    Outcome::InternalFault(fault) => {
                        return Err(Failure::new(
                            "internal-fault",
                            format!("module .ilean generation faulted: {fault:?}"),
                        ));
                    }
                }
            } else {
                None
            };
            let ir_sig = if artifact.companions.is_some() && ir.is_some() {
                Some(
                    fln::source_check::modules::empty_ir_sig_bytes(
                        &artifact.name,
                        MAX_ARTIFACT_BYTES as u64,
                    )
                    .map_err(|error| {
                        let (class, authority, _) = error.disposition();
                        Failure {
                            class,
                            authority,
                            detail: error.to_string(),
                        }
                    })?,
                )
            } else {
                None
            };
            let family = ModuleArtifacts {
                exported: artifact.bytes,
                companions: artifact.companions.map(|parts| CompanionArtifacts {
                    server: parts.server,
                    private: parts.private,
                }),
                ir_sig,
                ir,
                ilean,
            };
            if let Some(previous) = artifacts.get(&artifact.name) {
                if previous != &family {
                    return Err(Failure::new(
                        "internal-fault",
                        "shared module produced inconsistent artifacts",
                    ));
                }
                continue;
            }
            for (_, bytes) in family.parts() {
                artifact_bytes = artifact_bytes
                    .checked_add(bytes.len())
                    .filter(|n| *n <= MAX_ARTIFACT_BYTES)
                    .ok_or_else(|| {
                        Failure::new("resource", "aggregate artifact bytes exceed 64 MiB")
                    })?;
            }
            artifacts.insert(artifact.name, family);
        }
    }
    Ok(Compilation {
        artifacts,
        elaborated_modules,
        reused_modules,
        cached_modules,
        modules: provenance,
        imports,
        macro_reports,
    })
}

/// Single-package adapter for the workspace publisher used by fault controls.
#[cfg(test)]
fn publish(
    root: &Path,
    directory: &Path,
    artifacts: &BTreeMap<Name, ModuleArtifacts>,
) -> Result<Vec<PathBuf>, Failure> {
    publish_with(root, directory, artifacts, fln::publish_file_atomic)
}

#[cfg(test)]
fn publish_with(
    root: &Path,
    directory: &Path,
    artifacts: &BTreeMap<Name, ModuleArtifacts>,
    write: impl FnMut(&[u8], &Path) -> std::io::Result<()>,
) -> Result<Vec<PathBuf>, Failure> {
    let destinations = artifacts
        .keys()
        .map(|name| (name.clone(), (root.to_path_buf(), directory.to_path_buf())))
        .collect();
    publish_locations_with(artifacts, &destinations, write)
}

/// Replace every affected package's conventional Lake paths as one rollback
/// unit. All publisher locks and old-byte snapshots precede the first write.
/// Readers opening flat paths independently do not receive the immutable-
/// generation guarantee of `fln::ArtifactStore`.
fn publish_locations_with(
    artifacts: &BTreeMap<Name, ModuleArtifacts>,
    destinations: &BTreeMap<Name, (PathBuf, PathBuf)>,
    write: impl FnMut(&[u8], &Path) -> std::io::Result<()>,
) -> Result<Vec<PathBuf>, Failure> {
    let mut paths = BTreeMap::new();
    for name in artifacts.keys() {
        let (root, directory) = destinations.get(name).ok_or_else(|| {
            Failure::new("internal-fault", "built module has no output destination")
        })?;
        paths.insert(
            name.clone(),
            (
                root.clone(),
                directory.clone(),
                directory
                    .join(source_import_relative_path(name)?)
                    .with_extension("olean"),
            ),
        );
    }
    publish_artifact_paths_with(artifacts, &paths, write)
}

fn publish_artifact_paths_with(
    artifacts: &BTreeMap<Name, ModuleArtifacts>,
    destinations: &BTreeMap<Name, (PathBuf, PathBuf, PathBuf)>,
    write: impl FnMut(&[u8], &Path) -> std::io::Result<()>,
) -> Result<Vec<PathBuf>, Failure> {
    let mut outputs = Vec::new();
    let mut unreplaced = Vec::new();
    for (name, family) in artifacts {
        let (root, directory, path) = destinations.get(name).ok_or_else(|| {
            Failure::new("internal-fault", "built module has no output destination")
        })?;
        for (suffix, bytes) in family.parts() {
            outputs.push(PublicationOutput {
                root: root.clone(),
                directory: directory.clone(),
                path: artifact_part_path(path, suffix),
                bytes,
            });
        }
        for suffix in ["ir.sig", "ir", "ilean", "olean.server", "olean.private"] {
            unreplaced.push((root.clone(), artifact_part_path(path, suffix)));
        }
    }
    publish_prepared_paths_with(&outputs, &unreplaced, write)
}

struct PublicationOutput<'a> {
    root: PathBuf,
    directory: PathBuf,
    path: PathBuf,
    bytes: &'a [u8],
}

/// Publish prepared bytes at their exact requested paths. Both Lake's
/// conventional families and Lean's separately named editor output use the
/// same lock ordering, aggregate bounds, old-byte snapshots and rollback.
fn publish_prepared_paths_with(
    requested: &[PublicationOutput<'_>],
    possible_companions: &[(PathBuf, PathBuf)],
    mut write: impl FnMut(&[u8], &Path) -> std::io::Result<()>,
) -> Result<Vec<PathBuf>, Failure> {
    struct BuildLock {
        path: PathBuf,
        release: bool,
    }
    impl Drop for BuildLock {
        fn drop(&mut self) {
            if self.release {
                let _ = std::fs::remove_file(&self.path);
            }
        }
    }
    let mut directories = BTreeMap::new();
    let mut output_paths = BTreeSet::new();
    let mut artifact_bytes = 0usize;
    for output in requested {
        check_path(&output.root, &output.directory, true)?;
        if let Some(previous) = directories.insert(&output.directory, &output.root)
            && previous != &output.root
        {
            return Err(Failure::input(format!(
                "multiple packages share build directory {}",
                output.directory.display(),
            )));
        }
        if !output_paths.insert(output.path.clone()) {
            return Err(Failure::input(format!(
                "multiple modules publish the same artifact {}",
                output.path.display(),
            )));
        }
        artifact_bytes = artifact_bytes
            .checked_add(output.bytes.len())
            .filter(|total| *total <= MAX_ARTIFACT_BYTES)
            .ok_or_else(|| {
                Failure::new("resource", "aggregate module artifact bytes exceed 64 MiB")
            })?;
    }
    // A caller-selected output must never replace any publisher's lock.
    // Otherwise successful lock cleanup would remove the new artifact.
    for output in requested {
        if directories
            .keys()
            .any(|directory| output.path == directory.join(".fln-olean-build.lock"))
        {
            return Err(Failure::input(
                "module output conflicts with a publisher lock",
            ));
        }
    }
    // Deterministic lock order covers separately named metadata, separate
    // invocations and packages whose root/dependency roles are reversed.
    let mut locks = Vec::new();
    for &directory in directories.keys() {
        std::fs::create_dir_all(directory).map_err(|error| Failure::io(directory, error))?;
        let path = directory.join(".fln-olean-build.lock");
        let file = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
            .map_err(|error| Failure::io(&path, error))?;
        drop(file);
        locks.push(BuildLock {
            path,
            release: true,
        });
    }
    // Never leave a previous companion beside a newly published public root.
    // A separate -i path replaces the adjacent .ilean only when it actually
    // names that file; the existence of metadata elsewhere cannot excuse it.
    for (root, path) in possible_companions {
        if output_paths.contains(path) {
            continue;
        }
        check_path(root, path, true)?;
        match std::fs::symlink_metadata(path) {
            Ok(_) => {
                return Err(Failure::unsupported(format!(
                    "existing artifact {} requires coordinated replacement",
                    path.display()
                )));
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => return Err(Failure::io(path, error)),
        }
    }
    let mut outputs = Vec::new();
    let mut previous_bytes = 0usize;
    // All source checks, encodings and output preflights precede publication.
    for output in requested {
        let path = &output.path;
        check_path(&output.root, path, true)?;
        let previous = match std::fs::symlink_metadata(path) {
            Ok(metadata) if metadata.is_file() => {
                let old = read_bounded(
                    path,
                    MAX_ARTIFACT_BYTES - previous_bytes,
                    "previous module artifact",
                )?;
                previous_bytes += old.len();
                Some(old)
            }
            Ok(_) => {
                return Err(Failure::input(format!(
                    "output is not a regular file: {}",
                    path.display()
                )));
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
            Err(error) => return Err(Failure::io(path, error)),
        };
        outputs.push((path, output.bytes, previous));
    }
    // Once replacements begin, an unwind must leave the same incomplete-build
    // marker as a crash. Only completion or a complete rollback releases it.
    for lock in &mut locks {
        lock.release = false;
    }
    for (index, (path, bytes, _)) in outputs.iter().enumerate() {
        let result = std::fs::create_dir_all(path.parent().expect("artifact parent"))
            .and_then(|()| write(bytes, path));
        if let Err(error) = result {
            let mut rollback = Vec::new();
            // The atomic writer may report a directory-sync failure after its
            // rename, so the failing output also belongs in the rollback set.
            for (prior, _, previous) in outputs[..=index].iter().rev() {
                let restored = match previous {
                    Some(bytes) => write(bytes, prior),
                    None => match std::fs::remove_file(prior) {
                        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(()),
                        result => result,
                    },
                };
                if let Err(error) = restored {
                    rollback.push(format!("{}: {error}", prior.display()));
                }
            }
            for lock in &mut locks {
                lock.release = rollback.is_empty();
            }
            return Err(Failure::new(
                "io",
                format!(
                    "{}: {error}{}",
                    path.display(),
                    if rollback.is_empty() {
                        String::new()
                    } else {
                        format!(
                            "; rollback failed: {}; build lock retained at {}",
                            rollback.join("; "),
                            locks
                                .iter()
                                .map(|lock| lock.path.display().to_string())
                                .collect::<Vec<_>>()
                                .join(", ")
                        )
                    }
                ),
            ));
        }
    }
    for lock in &mut locks {
        lock.release = true;
    }
    Ok(outputs
        .into_iter()
        .map(|(path, _, _)| path.clone())
        .collect())
}

fn load_configuration(
    root: &Path,
    selection: ConfigurationSelection,
    evaluation: ConfigurationEvaluation,
) -> Result<Configuration, Failure> {
    let lean = root.join("lakefile.lean");
    let toml = root.join("lakefile.toml");
    let (is_lean, default_toml) = match selection {
        ConfigurationSelection::Lean => (true, false),
        ConfigurationSelection::Toml => (false, false),
        ConfigurationSelection::Default => {
            // Check the probe itself, including dangling symlinks, before it
            // can select the fallback configuration.
            check_path(root, &lean, true)?;
            if lean
                .try_exists()
                .map_err(|error| Failure::io(&lean, error))?
            {
                (true, false)
            } else {
                check_path(root, &toml, true)?;
                if !toml
                    .try_exists()
                    .map_err(|error| Failure::io(&toml, error))?
                {
                    return Err(Failure::new(
                        "missing-configuration",
                        format!("{}\n{}", lean.display(), toml.display()),
                    ));
                }
                (false, true)
            }
        }
    };
    if is_lean {
        let Some((jobs, posture)) = evaluation else {
            return Err(Failure::unsupported(format!(
                "build explain does not elaborate or execute lakefile.lean configuration: {}",
                lean.display(),
            )));
        };
        let loaded = lean_config::load(root, jobs, posture)?;
        return Ok(Configuration {
            config: loaded.config,
            input: (lean, snapshot::digest(&loaded.source)),
            default_toml,
            imports: Some(loaded.imports),
        });
    }
    check_path(root, &toml, false)?;
    let bytes = read_bounded(&toml, 64 * 1024, "Lake configuration")?;
    let text =
        std::str::from_utf8(&bytes).map_err(|_| Failure::input("lakefile.toml is not UTF-8"))?;
    let config = LakeConfig::parse_toml_for_build(text).map_err(|error| {
        let class = if matches!(error, fln_lake::LakeParseError::UnsupportedBuildSetting(_)) {
            "unsupported"
        } else {
            "input"
        };
        Failure::new(class, error.to_string())
    })?;
    validate_executable_roots(&config)?;
    Ok(Configuration {
        config,
        input: (toml, snapshot::digest(&bytes)),
        default_toml,
        imports: None,
    })
}

/// Cancellation and artifact publication share one admission point. Once the
/// publication transaction starts, it must finish or roll back and report its
/// actual result; cancelling the region can no longer discard that result.
#[derive(Default)]
struct BuildPublication {
    state: std::sync::atomic::AtomicU8,
}

impl BuildPublication {
    const PENDING: u8 = 0;
    const CANCELLED: u8 = 1;
    const PUBLISHING: u8 = 2;

    /// Return true only when cancellation wins against publication.
    fn request_cancel(&self) -> bool {
        use std::sync::atomic::Ordering;
        self.state
            .compare_exchange(
                Self::PENDING,
                Self::CANCELLED,
                Ordering::AcqRel,
                Ordering::Acquire,
            )
            .is_ok()
    }

    fn publish_with<T>(&self, publish: impl FnOnce() -> Result<T, Failure>) -> Result<T, Failure> {
        use std::sync::atomic::Ordering;
        match self.state.compare_exchange(
            Self::PENDING,
            Self::PUBLISHING,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            Ok(_) => publish(),
            Err(Self::CANCELLED) => Err(Failure::new(
                "cancelled",
                "module build cancelled before artifact publication",
            )),
            Err(_) => Err(Failure::new(
                "internal-fault",
                "module build attempted artifact publication more than once",
            )),
        }
    }
}

struct BuildControl<'a> {
    cancellation: Option<&'a dyn fln::CancellationProbe>,
    publication: &'a BuildPublication,
}

fn build(
    directory: PathBuf,
    targets: Vec<String>,
    json: bool,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    command: BuildCommand,
    control: BuildControl<'_>,
) -> Result<MultiplexerOutput, Failure> {
    let cancellation = control.cancellation;
    if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
        return Err(Failure::new(
            "cancelled",
            "module build cancelled before loading configuration",
        ));
    }
    let root = directory
        .canonicalize()
        .map_err(|error| Failure::io(&directory, error))?;
    let macro_config =
        source_check::build_macro_config().map_err(|(class, detail, authority)| Failure {
            class,
            detail,
            authority,
        })?;
    let evaluation = Some((jobs, posture));
    let loaded = load_configuration(&root, ConfigurationSelection::Default, evaluation)?;
    let config = loaded.config.clone();
    let sources = local_dependencies::load(&root, loaded, evaluation)?;
    let configuration_imports = &sources.configuration_imports;
    // The pin queries an empty result set when no explicit or default targets
    // exist. Defaults that do exist still need their complete artifact facets.
    if matches!(command, BuildCommand::Query)
        && targets.is_empty()
        && config.default_targets.is_empty()
    {
        return Ok(MultiplexerOutput::success(String::new()));
    }
    let plan = plan_modules(&sources, &targets)?;
    let modules = load_sources_with(&plan.entries, SOURCE_RUN_DEFAULT_MAX_BYTES, |module| {
        sources.resolve_build(module, &plan.owners)
    })?;
    sources.validate_entry_imports(&plan.owners, &modules)?;
    // Check the requested module itself before asking for IR on its import
    // closure. Otherwise a legacy dependency can mask the invalid selector.
    for (module, facet) in &plan.requests {
        if facet.requires_module_system() && !modules[module].module_system {
            return Err(Failure::input(format!(
                "module `{}` has no {} output; this facet requires the module system",
                module.to_display_string(),
                facet.extension(),
            )));
        }
    }
    let destinations = sources.destinations(modules.keys(), &plan.owners)?;
    // Either surviving part requires regeneration of the whole IR family.
    let executable = required_companions(&plan.ir, &["ir", "ir.sig"], &destinations, &modules)?;
    let metadata = required_companions(&plan.ilean, &["ilean"], &destinations, &modules)?;
    let records = macro_config
        .is_none()
        .then(|| source_check::module_records(posture));
    let Compilation {
        artifacts,
        elaborated_modules,
        reused_modules,
        cached_modules,
        modules: provenance,
        imports,
        macro_reports,
    } = compile(
        &root,
        CompileFacets {
            entries: &plan.entries,
            executable: &executable,
            metadata: &metadata,
            cancellation,
        },
        &modules,
        jobs,
        posture,
        records.as_ref().and_then(|records| records.persisted()),
        macro_config.as_ref(),
    )?;
    if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
        return Err(Failure::new(
            "cancelled",
            "module build cancelled before artifact publication",
        ));
    }
    let records_state = if macro_reports.is_empty() {
        records
            .as_ref()
            .map_or(MACRO_RECORDS_UNAVAILABLE, |records| records.state())
    } else {
        MACRO_RECORDS_UNAVAILABLE
    };
    let requested = requested_outputs(&plan, &artifacts, &destinations)?;
    sources.verify_configurations()?;
    let (paths, warnings) = control.publication.publish_with(|| {
        let warnings = match command {
            BuildCommand::Build { .. } => sources.publish_initial_manifest()?,
            BuildCommand::Query => String::new(),
        };
        let paths = publish_locations_with(&artifacts, &destinations, fln::publish_file_atomic)?;
        Ok((paths, warnings))
    })?;
    let snapshot = record_snapshot(
        &root,
        &config,
        &sources,
        &targets,
        &plan,
        &modules,
        &artifacts,
        &destinations,
        &provenance,
        posture,
        records_state,
    );
    if matches!(command, BuildCommand::Query) {
        let stdout = query_results(&requested, json);
        // Publication has succeeded before any result is exposed. Preserve a
        // failed provenance write as a diagnostic without mixing it into the
        // pin-compatible query result stream.
        let stderr = snapshot.err().map_or_else(String::new, |reason| {
            format!("lake query: the build snapshot was not written: {reason}\n")
        });
        return Ok(MultiplexerOutput {
            stdout,
            stderr,
            exit_code: 0,
        });
    }
    if !json && matches!(command, BuildCommand::Build { quiet: true }) {
        let mut stderr = warnings;
        if let Err(reason) = snapshot {
            stderr.push_str(&format!(
                "lake build: the build snapshot was not written: {reason}\n"
            ));
        }
        return Ok(MultiplexerOutput {
            stdout: String::new(),
            stderr,
            exit_code: 0,
        });
    }
    let executable_count = artifacts
        .values()
        .filter(|family| family.ir.is_some())
        .count();
    let metadata_count = artifacts
        .values()
        .filter(|family| family.ilean.is_some())
        .count();
    let facet = if plan
        .requests
        .iter()
        .any(|(_, f)| matches!(f, ModuleFacet::Ir))
    {
        "ir"
    } else if !plan.ir.is_empty() {
        "ir.sig"
    } else if !plan.ilean.is_empty() {
        "ilean"
    } else {
        plan.requests
            .first()
            .expect("a build has at least one request")
            .1
            .extension()
    };
    let output = if json {
        let paths = paths
            .iter()
            .map(|path| json_string(&path.display().to_string()))
            .collect::<Vec<_>>()
            .join(",");
        let imports = imports
            .iter()
            .map(|report| format!("{{{}}}", source_check::posture_json(report)))
            .collect::<Vec<_>>()
            .join(",");
        let configuration_imports = if configuration_imports.is_empty() {
            String::new()
        } else {
            format!(
                ",\"configuration_imports\":[{}]",
                configuration_imports
                    .iter()
                    .map(|report| format!("{{{}}}", source_check::posture_json(report)))
                    .collect::<Vec<_>>()
                    .join(","),
            )
        };
        let rows = provenance
            .iter()
            .map(|row| {
                let mut fields = format!(
                    "\"name\":{},\"decision\":{}",
                    json_string(&row.name.to_display_string()),
                    json_string(row.decision.as_str())
                );
                if let Some(key) = row.key {
                    fields.push_str(&format!(",\"key\":{}", json_string(&key.to_hex())));
                }
                if let Some(record) = row.record.code() {
                    fields.push_str(&format!(",\"record\":{}", json_string(&record)));
                }
                if let Some(write) = row.record_write.code() {
                    fields.push_str(&format!(",\"recordWrite\":{}", json_string(write)));
                }
                format!("{{{fields}}}")
            })
            .collect::<Vec<_>>()
            .join(",");
        let unavailable = records
            .as_ref()
            .and_then(|records| records.unavailable())
            .map(|reason| format!(",\"module_records_reason\":{}", json_string(reason)))
            .unwrap_or_default();
        let macro_json = if macro_reports.is_empty() {
            String::new()
        } else {
            let reports = macro_reports
                .iter()
                .map(|(entry, report)| {
                    format!(
                        "{{\"entry\":{}{}}}",
                        json_string(&entry.to_display_string()),
                        report.json
                    )
                })
                .collect::<Vec<_>>()
                .join(",");
            format!(",\"importedMacroBuilds\":[{reports}]")
        };
        let mut snapshot = match &snapshot {
            Ok(()) => "\"snapshot\":\"written\"".to_owned(),
            Err(reason) => format!(
                "\"snapshot\":\"failed\",\"snapshot_reason\":{}",
                json_string(reason)
            ),
        };
        if !warnings.is_empty() {
            snapshot.push_str(&format!(
                ",\"manifest_warnings\":{}",
                json_string(&warnings)
            ));
        }
        format!(
            "{{\"schema\":\"fln.lake-build/2\",\"status\":\"success\",\"package\":{},\"facet\":{},\"modules_built\":{},\"modules_cached\":{cached_modules},\"module_elaborations\":{elaborated_modules},\"module_checks_reused\":{reused_modules},\"executable_modules\":{executable_count},\"metadata_modules\":{metadata_count},\"artifacts\":[{paths}],\"admission\":\"K1+independent-checker\",\"import_posture\":{},\"imports\":[{imports}]{configuration_imports},\"module_records\":{}{unavailable},\"modules\":[{rows}]{macro_json},{snapshot}}}\n",
            json_string(&config.name),
            json_string(facet),
            artifacts.len(),
            json_string(posture.as_str()),
            json_string(records_state),
        )
    } else {
        let imports = imports
            .iter()
            .map(|report| format!(" Imports: {}.", source_check::posture_sentence(report)))
            .collect::<String>();
        let configuration_imports = configuration_imports
            .iter()
            .map(|report| {
                format!(
                    " Configuration imports: {}.",
                    source_check::posture_sentence(report)
                )
            })
            .collect::<String>();
        let macros = macro_reports
            .iter()
            .map(|(entry, report)| format!(" {}: {}", entry.to_display_string(), report.sentence))
            .collect::<String>();
        let snapshot = match &snapshot {
            Ok(()) => String::new(),
            Err(reason) => format!(" The build snapshot was not written: {reason}."),
        };
        let executable = if executable_count == 0 {
            String::new()
        } else {
            format!(" and {executable_count} native .ir companions")
        };
        let metadata = if metadata_count == 0 {
            String::new()
        } else {
            format!(" and {metadata_count} checked .ilean companions")
        };
        format!(
            "Built {} checked .olean modules{executable}{metadata} for {} ({elaborated_modules} elaborated, {cached_modules} re-admitted from verified records; {reused_modules} module checks reused).{imports}{configuration_imports}{macros}{snapshot}\n",
            artifacts.len(),
            config.name
        )
    };
    Ok(MultiplexerOutput {
        stdout: output,
        stderr: if json { String::new() } else { warnings },
        exit_code: 0,
    })
}

/// Write the build snapshot `fln build explain` compares against (bead
/// `franken_lean-z8j.1.2`). It records inputs and outputs only; nothing reads it back
/// as an authority. A failure is reported, never a reason to fail a published build.
#[allow(clippy::too_many_arguments)]
fn record_snapshot(
    root: &Path,
    config: &LakeConfig,
    sources: &local_dependencies::Sources,
    targets: &[String],
    plan: &BuildPlan<'_>,
    modules: &BTreeMap<Name, Module>,
    artifacts: &BTreeMap<Name, ModuleArtifacts>,
    destinations: &BTreeMap<Name, (PathBuf, PathBuf)>,
    provenance: &[ModuleProvenance],
    posture: ImportPosture,
    records: &str,
) -> Result<(), String> {
    let relative = |path: &Path| {
        path.strip_prefix(root)
            .unwrap_or(path)
            .display()
            .to_string()
    };
    let mut rows = Vec::new();
    let mut external = BTreeSet::new();
    for (name, family) in artifacts {
        let module = modules
            .get(name)
            .ok_or("an artifact has no source module")?;
        let source = sources
            .resolve_build(name, &plan.owners)
            .map_err(|failure| failure.detail)?
            .ok_or("a built module has no source owner")?;
        let (owner, output_dir) = destinations
            .get(name)
            .ok_or("a built module has no output destination")?;
        if &source.package != owner {
            return Err("a built module changed its output owner".to_owned());
        }
        let mut artifact =
            source_import_relative_path(name).map_err(|failure| failure.to_string())?;
        artifact.set_extension("olean");
        for import in &module.imports {
            if !modules.contains_key(import) {
                external.insert(import.clone());
            }
        }
        let row = provenance.iter().find(|row| &row.name == name);
        rows.push(snapshot::ModuleRow {
            name: name.to_display_string(),
            source: relative(&source.path),
            source_digest: snapshot::digest(&module.source),
            imports: module.imports.iter().map(Name::to_display_string).collect(),
            artifact: relative(&output_dir.join(artifact)),
            artifact_digest: snapshot::digest(&family.exported),
            ir_digest: family.ir.as_ref().map(|bytes| snapshot::digest(bytes)),
            ir_sig_digest: family.ir_sig.as_ref().map(|bytes| snapshot::digest(bytes)),
            ilean_digest: family.ilean.as_ref().map(|bytes| snapshot::digest(bytes)),
            companions: family
                .companions
                .as_ref()
                .map(|parts| snapshot::CompanionDigests {
                    server: snapshot::digest(&parts.server),
                    private: snapshot::digest(&parts.private),
                }),
            key: row.and_then(|row| row.key).map(|key| key.to_hex()),
            decision: row
                .map_or("elaborated", |row| row.decision.as_str())
                .to_owned(),
        });
    }
    let roots: Vec<Name> = external.into_iter().collect();
    let externals = if roots.is_empty() {
        Vec::new()
    } else {
        source_check::external_inputs(&roots, root)?
            .into_iter()
            .map(|input| snapshot::ExternalRow {
                name: input.name.to_display_string(),
                digest: input.digest.to_hex(),
                imports: input.imports.iter().map(Name::to_display_string).collect(),
            })
            .collect()
    };
    let text = snapshot::Snapshot {
        posture: posture.as_str().to_owned(),
        records: records.to_owned(),
        // A source path is relative to the build process, even with --dir.
        // Persist its resolved package and module so explain can replay the
        // selection after a change of directory or a workspace relocation.
        targets: targets
            .iter()
            .zip(&plan.requests)
            .map(|(target, (module, facet))| {
                if source_facet(target).is_some() {
                    let owner = plan.owners[module];
                    format!(
                        "@{}/+{}:{}",
                        owner.identity,
                        module.to_display_string(),
                        facet.extension()
                    )
                } else {
                    target.clone()
                }
            })
            .collect(),
        configurations: sources.configuration_rows(root),
        modules: rows,
        externals,
    }
    .to_text();
    sources
        .verify_configurations()
        .map_err(|failure| failure.detail)?;
    let directory = root.join(&config.build_dir);
    let path = directory.join(snapshot::FILE);
    check_path(root, &path, true).map_err(|failure| failure.detail)?;
    std::fs::create_dir_all(&directory)
        .map_err(|error| format!("{}: {error}", directory.display()))?;
    fln::publish_file_atomic(text.as_bytes(), &path)
        .map_err(|error| format!("{}: {error}", path.display()))
}

/// `jobs` external `.olean` closure modules are checked at once; the build does
/// not depend on it. Execution runs inside an owned `asupersync` `ChildRegion`
/// on a stack-calibrated runtime worker so cancellation drains cleanly without
/// publishing artifacts or leaking `.fln-olean-build.lock` (bead `fln-otk7`).
pub(super) fn run(
    directory: PathBuf,
    targets: Vec<String>,
    json: bool,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    command: BuildCommand,
) -> MultiplexerOutput {
    let counters = crate::runtime_plane::RegionCounters::new();
    let sink = crate::runtime_plane::RuntimeEventSink::from_env();
    run_in_asupersync_region(
        directory, targets, json, jobs, posture, command, None, &counters, &sink,
    )
}

/// Run a Lake build inside an owned `asupersync` `ChildRegion`, optionally
/// listening to an external `asupersync::channel::oneshot::Receiver<()>` cancel
/// signal (and reporting region/task/cancellation counters and structured logs).
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_in_asupersync_region(
    directory: PathBuf,
    targets: Vec<String>,
    json: bool,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    command: BuildCommand,
    mut cancel_rx: Option<asupersync::channel::oneshot::Receiver<()>>,
    counters: &crate::runtime_plane::RegionCounters,
    sink: &crate::runtime_plane::RuntimeEventSink,
) -> MultiplexerOutput {
    let runtime = match crate::runtime_plane::build_effect_runtime(
        "fln-lake-asupersync",
        2,
        OLEAN_CHECK_KERNEL_STACK_BYTES,
    ) {
        Ok(runtime) => runtime,
        Err(detail) => {
            return command.failure(Failure::new("resource", detail), json);
        }
    };

    let request_id = counters.next_request_id();
    let generation = request_id;
    let target_label = if targets.is_empty() {
        directory.display().to_string()
    } else {
        targets.join(",")
    };

    let result = runtime.block_on(async {
        let root_cx = asupersync::Cx::current().expect("asupersync runtime Cx");
        let child = root_cx
            .open_child_region(asupersync::cx::ChildRegionSpec::inherit())
            .await
            .map_err(|error| {
                Failure::new(
                    "resource",
                    format!("could not open lake build region: {error:?}"),
                )
            })?;
        let region_id = format!("{:?}", child.region_id());
        let (active_regions, _) = counters.on_region_opened();
        let cancel_flag = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let task_cancel = std::sync::Arc::clone(&cancel_flag);
        let publication = std::sync::Arc::new(BuildPublication::default());
        let task_publication = std::sync::Arc::clone(&publication);
        let started_flag = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let task_started = std::sync::Arc::clone(&started_flag);
        let live_tasks = counters.on_task_spawned();
        sink.record(crate::runtime_plane::RuntimeEvent {
            subsystem: "lake",
            event: "region_opened",
            request_id,
            target: target_label.clone(),
            version: None,
            generation,
            region_id: region_id.clone(),
            cancellation_outcome: "none",
            cache_hit: None,
            active_regions,
            live_tasks,
            authoritative_publication: false,
            detail: None,
        });

        let mut task = match child.cx().spawn(move |task_cx| async move {
            task_started.store(true, std::sync::atomic::Ordering::SeqCst);
            let probe = crate::runtime_plane::CxCancellationProbe::new(task_cx, task_cancel);
            build(
                directory,
                targets,
                json,
                jobs,
                posture,
                command,
                BuildControl {
                    cancellation: Some(&probe),
                    publication: &task_publication,
                },
            )
        }) {
            Ok(task) => task,
            Err(error) => {
                let _ = counters.on_task_drained();
                let _ = child.close().await;
                let (active_regions, live_tasks) = counters.on_region_drained(false);
                sink.record(crate::runtime_plane::RuntimeEvent {
                    subsystem: "lake",
                    event: "region_failed",
                    request_id,
                    target: target_label.clone(),
                    version: None,
                    generation,
                    region_id,
                    cancellation_outcome: "none",
                    cache_hit: None,
                    active_regions,
                    live_tasks,
                    authoritative_publication: false,
                    detail: Some(format!("spawn failed: {error:?}")),
                });
                return Err(Failure::new(
                    "resource",
                    format!("could not spawn lake build task: {error:?}"),
                ));
            }
        };

        let mut cancel_requested = false;
        let mut cancellation_too_late = false;
        let join_outcome = if let Some(ref mut rx) = cancel_rx {
            let mut join_fut = std::pin::pin!(task.join(&root_cx));
            let mut cancel_fut = std::pin::pin!(rx.recv(&root_cx));
            let raced = std::future::poll_fn(|poll_cx| {
                use std::future::Future;
                use std::task::Poll;
                if let Poll::Ready(res) = join_fut.as_mut().poll(poll_cx) {
                    return Poll::Ready(Some(res));
                }
                if let Poll::Ready(Ok(())) = cancel_fut.as_mut().poll(poll_cx) {
                    return Poll::Ready(None);
                }
                Poll::Pending
            })
            .await;
            match raced {
                Some(res) => res,
                None => {
                    if publication.request_cancel() {
                        cancel_requested = true;
                        cancel_flag.store(true, std::sync::atomic::Ordering::SeqCst);
                        let _ = child.cancel(crate::runtime_plane::cancel_reason(
                            "lake build cancelled by caller",
                        ));
                    } else {
                        // Publication has committed to the existing all-package
                        // write/rollback transaction. Keep the child alive and
                        // return its real outcome, including any I/O failure.
                        cancellation_too_late = true;
                    }
                    join_fut.await
                }
            }
        } else {
            task.join(&root_cx).await
        };

        let _ = counters.on_task_drained();
        let _ = child.close().await;
        let (active_regions, live_tasks) = counters.on_region_drained(cancel_requested);

        if cancel_requested {
            let cancellation_outcome = match &join_outcome {
                Ok(Err(error)) if error.class == "cancelled" => {
                    if started_flag.load(std::sync::atomic::Ordering::Acquire) {
                        "cancelled_active"
                    } else {
                        "cancelled_before_start"
                    }
                }
                Err(_) => "cancelled_active",
                Ok(Ok(_)) => "raced_with_completion_discarded",
                Ok(Err(_)) => "cancelled_active",
            };
            sink.record(crate::runtime_plane::RuntimeEvent {
                subsystem: "lake",
                event: "region_cancelled_and_drained",
                request_id,
                target: target_label,
                version: None,
                generation,
                region_id,
                cancellation_outcome,
                cache_hit: None,
                active_regions,
                live_tasks,
                authoritative_publication: false,
                detail: None,
            });
            return Err(Failure::new(
                "cancelled",
                "module build cancelled and region drained without publication",
            ));
        }

        let completion_cancellation = if cancellation_too_late {
            "too_late_publication"
        } else {
            "none"
        };
        match join_outcome {
            Ok(Ok(output)) => {
                sink.record(crate::runtime_plane::RuntimeEvent {
                    subsystem: "lake",
                    event: "region_completed",
                    request_id,
                    target: target_label,
                    version: None,
                    generation,
                    region_id,
                    cancellation_outcome: completion_cancellation,
                    cache_hit: None,
                    active_regions,
                    live_tasks,
                    authoritative_publication: output.exit_code == 0,
                    detail: None,
                });
                Ok(output)
            }
            Ok(Err(error)) => {
                sink.record(crate::runtime_plane::RuntimeEvent {
                    subsystem: "lake",
                    event: "region_failed",
                    request_id,
                    target: target_label,
                    version: None,
                    generation,
                    region_id,
                    cancellation_outcome: if error.class == "cancelled" {
                        "cancelled_active"
                    } else {
                        completion_cancellation
                    },
                    cache_hit: None,
                    active_regions,
                    live_tasks,
                    authoritative_publication: false,
                    detail: Some(error.detail.clone()),
                });
                Err(error)
            }
            Err(error) => {
                sink.record(crate::runtime_plane::RuntimeEvent {
                    subsystem: "lake",
                    event: "region_failed",
                    request_id,
                    target: target_label,
                    version: None,
                    generation,
                    region_id,
                    cancellation_outcome: completion_cancellation,
                    cache_hit: None,
                    active_regions,
                    live_tasks,
                    authoritative_publication: false,
                    detail: Some(format!("module build task join failed: {error:?}")),
                });
                Err(Failure::new(
                    "internal-fault",
                    format!("module build worker failed: {error:?}"),
                ))
            }
        }
    });

    crate::runtime_plane::shutdown_runtime(runtime);
    match result {
        Ok(output) => output,
        Err(error) => command.failure(error, json),
    }
}

/// `check-build` loads a Lean configuration before asking whether it has defaults. The
/// subsequent presence check still does not elaborate package sources or build artifacts.
pub(super) fn lean_configuration_for_presence(
    directory: PathBuf,
    json: bool,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
) -> Result<(LakeConfig, ImportPostureReport), MultiplexerOutput> {
    let worker = std::thread::Builder::new()
        .name("fln-lake-configuration".to_owned())
        .stack_size(OLEAN_CHECK_KERNEL_STACK_BYTES)
        .spawn(move || {
            let root = directory
                .canonicalize()
                .map_err(|error| Failure::io(&directory, error))?;
            lean_config::load(&root, jobs, posture).map(|loaded| (loaded.config, loaded.imports))
        });
    let result = match worker {
        Ok(worker) => worker.join().unwrap_or_else(|_| {
            Err(Failure::new(
                "internal-fault",
                "configuration worker panicked",
            ))
        }),
        Err(error) => Err(Failure::new(
            "resource",
            format!("could not start configuration worker: {error}"),
        )),
    };
    result.map_err(|error| error.render_as(json, "fln.lake-check-build/1", "lake check-build"))
}

#[cfg(test)]
mod publication_tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static NEXT: AtomicUsize = AtomicUsize::new(0);
    struct Directory(PathBuf);
    impl Directory {
        fn new() -> Self {
            let path = std::env::temp_dir().join(format!(
                "fln-family-publication-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            std::fs::create_dir_all(&path).unwrap();
            Self(path.canonicalize().unwrap())
        }
    }
    impl Drop for Directory {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn family(prefix: &str) -> ModuleArtifacts {
        ModuleArtifacts {
            exported: format!("{prefix} public").into_bytes(),
            companions: Some(CompanionArtifacts {
                server: format!("{prefix} server").into_bytes(),
                private: format!("{prefix} private").into_bytes(),
            }),
            ir_sig: None,
            ir: None,
            ilean: None,
        }
    }

    #[test]
    fn cancellation_before_publication_preserves_outputs_on_build_and_query() {
        let directory = Directory::new();
        let module = Name::from_components(["A"]);
        let old = family("old");
        for (part, bytes) in old.parts() {
            std::fs::write(directory.0.join("A").with_extension(part), bytes).unwrap();
        }
        let destinations =
            BTreeMap::from([(module.clone(), (directory.0.clone(), directory.0.clone()))]);
        let artifacts = BTreeMap::from([(module, family("new"))]);
        let publication = BuildPublication::default();
        assert!(publication.request_cancel());
        let mut writes = 0;
        for command in [
            BuildCommand::Build { quiet: false },
            BuildCommand::Build { quiet: true },
            BuildCommand::Query,
        ] {
            let error = publication
                .publish_with(|| {
                    publish_locations_with(&artifacts, &destinations, |bytes, path| {
                        writes += 1;
                        fln::publish_file_atomic(bytes, path)
                    })
                })
                .unwrap_err();
            assert_eq!(error.class, "cancelled");
            let output = command.failure(error, true);
            assert_eq!(output.exit_code, 3);
            assert!(output.stdout.is_empty());
            for field in [
                "\"status\":\"inconclusive\"",
                "\"class\":\"cancelled\"",
                "\"authority\":false",
            ] {
                assert!(output.stderr.contains(field), "{}", output.stderr);
            }
        }
        assert_eq!(writes, 0);
        for (part, bytes) in old.parts() {
            assert_eq!(
                std::fs::read(directory.0.join("A").with_extension(part)).unwrap(),
                bytes,
            );
        }
        assert!(!directory.0.join(".fln-olean-build.lock").exists());
    }

    #[test]
    fn cancellation_during_publication_cannot_discard_the_completed_family() {
        let directory = Directory::new();
        let artifacts = BTreeMap::from([
            (Name::from_components(["A"]), family("new A")),
            (Name::from_components(["B"]), family("new B")),
        ]);
        let destinations = artifacts
            .keys()
            .map(|name| (name.clone(), (directory.0.clone(), directory.0.clone())))
            .collect();
        let publication = BuildPublication::default();
        let mut cancellation_attempted = false;
        let paths = publication
            .publish_with(|| {
                publish_locations_with(&artifacts, &destinations, |bytes, path| {
                    if !cancellation_attempted {
                        cancellation_attempted = true;
                        assert!(!publication.request_cancel());
                    }
                    fln::publish_file_atomic(bytes, path)
                })
            })
            .unwrap_or_else(|error| panic!("{}", error.detail));
        assert!(cancellation_attempted);
        assert_eq!(paths.len(), 6);
        for (name, artifact) in &artifacts {
            for (part, bytes) in artifact.parts() {
                assert_eq!(
                    std::fs::read(
                        directory
                            .0
                            .join(name.to_display_string())
                            .with_extension(part)
                    )
                    .unwrap(),
                    bytes,
                );
            }
        }
        assert!(!directory.0.join(".fln-olean-build.lock").exists());
    }

    #[test]
    fn family_rollback_restores_existing_files_and_removes_only_new_outputs() {
        let directory = Directory::new();
        let a = Name::from_components(["A"]);
        let b = Name::from_components(["B"]);
        let old = family("old");
        for (part, bytes) in old.parts() {
            std::fs::write(directory.0.join("A.olean").with_extension(part), bytes).unwrap();
        }
        let artifacts = BTreeMap::from([(a, family("new A")), (b, family("new B"))]);
        let failed_path = directory.0.join("B.olean");
        let mut injected = false;
        let mut written = Vec::new();
        let error = publish_with(&directory.0, &directory.0, &artifacts, |bytes, path| {
            fln::publish_file_atomic(bytes, path)?;
            written.push(path.file_name().unwrap().to_string_lossy().into_owned());
            if path == failed_path && !injected {
                injected = true;
                // Model the real writer's directory-sync failure after rename.
                return Err(std::io::Error::other("injected after rename"));
            }
            Ok(())
        })
        .unwrap_err();
        assert!(
            error.detail.contains("injected after rename"),
            "{}",
            error.detail
        );
        assert!(
            !error.detail.contains("rollback failed"),
            "{}",
            error.detail
        );
        assert_eq!(
            &written[..6],
            [
                "A.olean.server",
                "A.olean.private",
                "A.olean",
                "B.olean.server",
                "B.olean.private",
                "B.olean"
            ]
        );
        for (part, bytes) in old.parts() {
            assert_eq!(
                std::fs::read(directory.0.join("A.olean").with_extension(part)).unwrap(),
                bytes
            );
            assert!(!directory.0.join("B.olean").with_extension(part).exists());
        }
        assert!(!directory.0.join(".fln-olean-build.lock").exists());
        assert_eq!(
            publish(&directory.0, &directory.0, &artifacts)
                .unwrap_or_else(|error| panic!("{}", error.detail))
                .len(),
            6
        );
        for (name, family) in &artifacts {
            for (part, bytes) in family.parts() {
                assert_eq!(
                    std::fs::read(
                        directory
                            .0
                            .join(name.to_display_string())
                            .with_extension(part)
                    )
                    .unwrap(),
                    bytes
                );
            }
        }
    }

    #[test]
    fn workspace_publication_rolls_back_every_package_and_holds_all_locks() {
        let directory = Directory::new();
        let first = directory.0.join("first");
        let second = directory.0.join("second");
        for root in [&first, &second] {
            std::fs::create_dir(root).unwrap();
        }
        let old_a = family("old A");
        let old_b = family("old B");
        for (root, name, old) in [(&first, "A", &old_a), (&second, "B", &old_b)] {
            for (part, bytes) in old.parts() {
                std::fs::write(root.join(name).with_extension(part), bytes).unwrap();
            }
        }
        let a = Name::from_components(["A"]);
        let b = Name::from_components(["B"]);
        let destinations = BTreeMap::from([
            (a.clone(), (first.clone(), first.clone())),
            (b.clone(), (second.clone(), second.clone())),
        ]);
        let artifacts = BTreeMap::from([(a, family("new A")), (b, family("new B"))]);
        let mut failed = false;
        let publication = BuildPublication::default();
        let error = publication
            .publish_with(|| {
                publish_locations_with(&artifacts, &destinations, |bytes, path| {
                    for root in [&first, &second] {
                        assert!(root.join(".fln-olean-build.lock").is_file());
                    }
                    fln::publish_file_atomic(bytes, path)?;
                    if path == second.join("B.olean") && !failed {
                        failed = true;
                        assert!(!publication.request_cancel());
                        return Err(std::io::Error::other("failure after dependent publication"));
                    }
                    Ok(())
                })
            })
            .unwrap_err();
        assert!(failed);
        assert_eq!(error.class, "io");
        assert!(
            error.detail.contains("failure after dependent publication"),
            "{}",
            error.detail
        );
        assert!(
            !error.detail.contains("rollback failed"),
            "{}",
            error.detail
        );
        for (root, name, old) in [(&first, "A", &old_a), (&second, "B", &old_b)] {
            for (part, bytes) in old.parts() {
                assert_eq!(
                    std::fs::read(root.join(name).with_extension(part)).unwrap(),
                    bytes,
                );
            }
            assert!(!root.join(".fln-olean-build.lock").exists());
        }
    }

    #[test]
    fn workspace_output_preflight_runs_before_any_package_is_replaced() {
        let directory = Directory::new();
        let first = directory.0.join("first");
        let second = directory.0.join("second");
        for root in [&first, &second] {
            std::fs::create_dir(root).unwrap();
        }
        std::fs::write(first.join("A.olean"), b"old A").unwrap();
        std::fs::write(second.join("B.ir"), b"unmatched executable").unwrap();
        let a = Name::from_components(["A"]);
        let b = Name::from_components(["B"]);
        let destinations = BTreeMap::from([
            (a.clone(), (first.clone(), first.clone())),
            (b.clone(), (second.clone(), second.clone())),
        ]);
        let artifacts = BTreeMap::from([(a, family("new A")), (b, family("new B"))]);
        let mut writes = 0;
        let error = publish_locations_with(&artifacts, &destinations, |bytes, path| {
            writes += 1;
            fln::publish_file_atomic(bytes, path)
        })
        .unwrap_err();
        assert_eq!(error.class, "unsupported");
        assert_eq!(writes, 0);
        assert_eq!(std::fs::read(first.join("A.olean")).unwrap(), b"old A");
        assert_eq!(
            std::fs::read(second.join("B.ir")).unwrap(),
            b"unmatched executable",
        );
        for root in [&first, &second] {
            assert!(!root.join(".fln-olean-build.lock").exists());
        }
    }

    #[test]
    fn nested_output_directories_cannot_publish_colliding_module_paths() {
        let directory = Directory::new();
        let first = directory.0.join("output");
        let second = first.join("Dep/lib/lean");
        std::fs::create_dir_all(&second).unwrap();
        let output = second.join("Foo.olean");
        std::fs::write(&output, b"original").unwrap();
        let a = Name::from_components(["Dep", "lib", "lean", "Foo"]);
        let b = Name::from_components(["Foo"]);
        let destinations = BTreeMap::from([
            (a.clone(), (directory.0.clone(), first.clone())),
            (b.clone(), (second.clone(), second.clone())),
        ]);
        let artifacts = BTreeMap::from([(a, family("new A")), (b, family("new B"))]);
        let mut writes = 0;
        let error = publish_locations_with(&artifacts, &destinations, |bytes, path| {
            writes += 1;
            fln::publish_file_atomic(bytes, path)
        })
        .unwrap_err();
        assert_eq!(error.class, "input");
        assert!(error.detail.contains("same artifact"), "{}", error.detail);
        assert_eq!(writes, 0);
        assert_eq!(std::fs::read(output).unwrap(), b"original");
        for root in [&first, &second] {
            assert!(!root.join(".fln-olean-build.lock").exists());
        }
    }

    #[test]
    fn incomplete_workspace_rollback_retains_every_package_lock() {
        let directory = Directory::new();
        let first = directory.0.join("first");
        let second = directory.0.join("second");
        for root in [&first, &second] {
            std::fs::create_dir(root).unwrap();
        }
        std::fs::write(first.join("A.olean"), b"old A").unwrap();
        std::fs::write(second.join("B.olean"), b"old B").unwrap();
        let a = Name::from_components(["A"]);
        let b = Name::from_components(["B"]);
        let destinations = BTreeMap::from([
            (a.clone(), (first.clone(), first.clone())),
            (b.clone(), (second.clone(), second.clone())),
        ]);
        let artifacts = BTreeMap::from([(a, family("new A")), (b, family("new B"))]);
        let mut failed = false;
        let error = publish_locations_with(&artifacts, &destinations, |bytes, path| {
            if failed && path == first.join("A.olean") {
                return Err(std::io::Error::other("cannot restore first package"));
            }
            fln::publish_file_atomic(bytes, path)?;
            if !failed && path == second.join("B.olean") {
                failed = true;
                return Err(std::io::Error::other("failure after second package"));
            }
            Ok(())
        })
        .unwrap_err();
        assert!(error.detail.contains("rollback failed"), "{}", error.detail);
        for root in [&first, &second] {
            assert!(root.join(".fln-olean-build.lock").is_file());
            assert!(error.detail.contains(&root.display().to_string()));
        }
        let next = publish_locations_with(&artifacts, &destinations, fln::publish_file_atomic)
            .unwrap_err();
        assert!(next.detail.contains(".fln-olean-build.lock"));
    }

    #[test]
    fn executable_companion_rolls_back_with_its_publication_family() {
        let directory = Directory::new();
        let mut old = family("old");
        old.ir = Some(b"old executable".to_vec());
        let mut next = family("new");
        next.ir = Some(b"new executable".to_vec());
        for (part, bytes) in old.parts() {
            std::fs::write(directory.0.join("A.olean").with_extension(part), bytes).unwrap();
        }
        let artifacts = BTreeMap::from([(Name::from_components(["A"]), next)]);
        let mut failed = false;
        let result = publish_with(&directory.0, &directory.0, &artifacts, |bytes, path| {
            fln::publish_file_atomic(bytes, path)?;
            if path == directory.0.join("A.olean") && !failed {
                failed = true;
                assert_eq!(std::fs::read(directory.0.join("A.ir"))?, b"new executable");
                return Err(std::io::Error::other("failure after new public root"));
            }
            Ok(())
        });
        assert!(result.is_err());
        for (part, bytes) in old.parts() {
            assert_eq!(
                std::fs::read(directory.0.join("A.olean").with_extension(part)).unwrap(),
                bytes
            );
        }
        assert!(!directory.0.join(".fln-olean-build.lock").exists());
    }

    #[test]
    fn editor_metadata_rolls_back_with_the_checked_module_family() {
        let directory = Directory::new();
        let mut old = family("old");
        old.ilean = Some(b"old editor metadata".to_vec());
        let mut next = family("new");
        next.ilean = Some(b"new editor metadata".to_vec());
        for (part, bytes) in old.parts() {
            std::fs::write(directory.0.join("A.olean").with_extension(part), bytes).unwrap();
        }
        let artifacts = BTreeMap::from([(Name::from_components(["A"]), next)]);
        let mut failed = false;
        let result = publish_with(&directory.0, &directory.0, &artifacts, |bytes, path| {
            fln::publish_file_atomic(bytes, path)?;
            if path == directory.0.join("A.olean") && !failed {
                failed = true;
                assert_eq!(
                    std::fs::read(directory.0.join("A.ilean"))?,
                    b"new editor metadata",
                );
                return Err(std::io::Error::other(
                    "failure after public root publication",
                ));
            }
            Ok(())
        });
        assert!(failed);
        assert!(result.is_err());
        for (part, bytes) in old.parts() {
            assert_eq!(
                std::fs::read(directory.0.join("A.olean").with_extension(part)).unwrap(),
                bytes,
            );
        }
        assert!(!directory.0.join(".fln-olean-build.lock").exists());

        // Publishing a new root must never leave a previous reference index
        // beside it. A request omitting that facet fails before the first write.
        let incomplete = BTreeMap::from([(Name::from_components(["A"]), family("later"))]);
        let mut writes = 0;
        let error = publish_with(&directory.0, &directory.0, &incomplete, |bytes, path| {
            writes += 1;
            fln::publish_file_atomic(bytes, path)
        })
        .unwrap_err();
        assert_eq!(error.class, "unsupported");
        assert!(error.detail.contains("A.ilean"));
        assert_eq!(writes, 0);
        for (part, bytes) in old.parts() {
            assert_eq!(
                std::fs::read(directory.0.join("A.olean").with_extension(part)).unwrap(),
                bytes,
            );
        }
    }

    #[test]
    fn separately_named_editor_output_rolls_back_across_directories() {
        let directory = Directory::new();
        let editor = directory.0.join("editor");
        std::fs::create_dir(&editor).unwrap();
        let public = directory.0.join("A.olean");
        let metadata = editor.join("different-name.ilean");
        std::fs::write(&public, b"old public").unwrap();
        std::fs::write(&metadata, b"old editor").unwrap();
        let outputs = [
            PublicationOutput {
                root: editor.clone(),
                directory: editor.clone(),
                path: metadata.clone(),
                bytes: b"new editor",
            },
            PublicationOutput {
                root: directory.0.clone(),
                directory: directory.0.clone(),
                path: public.clone(),
                bytes: b"new public",
            },
        ];
        let mut failed = false;
        let error = publish_prepared_paths_with(&outputs, &[], |bytes, path| {
            for root in [&directory.0, &editor] {
                assert!(root.join(".fln-olean-build.lock").is_file());
            }
            fln::publish_file_atomic(bytes, path)?;
            if path == public && !failed {
                failed = true;
                assert_eq!(std::fs::read(&metadata)?, b"new editor");
                return Err(std::io::Error::other("failure after public publication"));
            }
            Ok(())
        })
        .unwrap_err();
        assert!(failed);
        assert!(
            !error.detail.contains("rollback failed"),
            "{}",
            error.detail
        );
        assert_eq!(std::fs::read(&public).unwrap(), b"old public");
        assert_eq!(std::fs::read(&metadata).unwrap(), b"old editor");
        for root in [&directory.0, &editor] {
            assert!(!root.join(".fln-olean-build.lock").exists());
        }
    }

    #[test]
    fn incomplete_family_rollback_retains_the_lock_and_refuses_the_next_build() {
        let directory = Directory::new();
        let old = family("old");
        for (part, bytes) in old.parts() {
            std::fs::write(directory.0.join("A.olean").with_extension(part), bytes).unwrap();
        }
        let artifacts = BTreeMap::from([(Name::from_components(["A"]), family("new"))]);
        let failed_path = directory.0.join("A.olean.private");
        let mut injected = false;
        let error = publish_with(&directory.0, &directory.0, &artifacts, |bytes, path| {
            if path == failed_path {
                if injected {
                    return Err(std::io::Error::other("injected rollback failure"));
                }
                injected = true;
                fln::publish_file_atomic(bytes, path)?;
                return Err(std::io::Error::other("injected after rename"));
            }
            fln::publish_file_atomic(bytes, path)
        })
        .unwrap_err();
        assert!(error.detail.contains("rollback failed"), "{}", error.detail);
        assert!(
            error.detail.contains("build lock retained"),
            "{}",
            error.detail
        );
        assert!(directory.0.join(".fln-olean-build.lock").is_file());
        assert_eq!(
            std::fs::read(directory.0.join("A.olean.server")).unwrap(),
            old.companions.unwrap().server
        );
        assert_eq!(
            std::fs::read(directory.0.join("A.olean")).unwrap(),
            old.exported
        );
        let error = publish(&directory.0, &directory.0, &artifacts).unwrap_err();
        assert!(
            error.detail.contains(".fln-olean-build.lock"),
            "{}",
            error.detail
        );
    }
}
