//! Checked TOML and native Lean package module builds. The `+Module:ir` and
//! `+Module:ir.sig` facets compile the supported source ABI. `+Module:ilean` emits checked
//! editor metadata. Library targets also require native C and Lake sidecars.
use super::*;
use fln::source_check::modules::persisted::ModuleProvenance;
use fln::source_check::modules::reuse::{ImportPosture, ImportPostureReport};
use fln::source_check::modules::{
    SourceModuleArtifact, SourceModuleIrError, SourceModuleIrLimits, parse_source_header,
};
use fln::{Name, Outcome};
use fln_lake::{LakeConfig, ModuleGlob, TargetKind, library_module_is_buildable};
use std::path::Component;

mod environment;
mod executable;
mod explain;
mod library;
mod local_dependencies;
mod update;
pub(super) use environment::run as run_environment;
pub(super) use executable::run_source;
pub(super) use executable::{
    DriverKind, ExecutableSelection, NativeBuildBackend, build_native, run as run_executable,
};
pub(super) use update::run as update_manifest;
#[path = "lake_config.rs"]
mod lean_config;
mod snapshot;
pub(crate) use explain::explain;

const MAX_TARGETS: usize = 256;
// Lakefile declarations have their own bound, independent of source discovery.
const MAX_MODULES: usize = 256;
const MAX_IMPORTS: usize = 4096;
// Also bound walks of deep empty directories and unrelated files, which
// never consume the source-module or source-byte allowances.
const MAX_GLOB_ENTRIES: usize = 32_768;
const MAX_ARTIFACT_BYTES: usize = 64 * 1024 * 1024;

impl SourceBudget {
    fn check_modules(self, count: usize) -> Result<(), Failure> {
        let limit = self.max_modules();
        if count > limit {
            return Err(Failure::new(
                "resource",
                format!("source module count exceeds {limit}"),
            ));
        }
        Ok(())
    }
}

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
    /// What stopped is an output beside the `.olean` of a module that was checked. A lean-only
    /// build makes such outputs where a complete build left some: they follow their module.
    fn beside_olean(mut self, lean_only: bool) -> Self {
        if !self.authority && matches!(self.class, "unsupported" | "capability") {
            self.detail.push_str(if lean_only {
                "\nThe module itself was checked. A complete build is installed, whose other files cannot be made from it; `lake clean` removes them."
            } else {
                "\nThe module itself was checked. `lake build --fln-lean-only` publishes the .olean files alone."
            });
        }
        self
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
    fn selected_roots(
        &self,
        package: &Path,
        budget: SourceBudget,
        remaining: &mut usize,
        cancellation: Option<&dyn fln::CancellationProbe>,
    ) -> Result<Vec<Name>, Failure> {
        let mut roots = Vec::new();
        let mut selected = BTreeSet::new();
        let mut select = |module: &Name| -> Result<(), Failure> {
            if selected.insert(module.clone()) {
                budget.check_modules(selected.len())?;
                roots.push(module.clone());
            }
            Ok(())
        };
        if let Some(globs) = &self.globs {
            for glob in globs {
                if let ModuleGlob::One(module) | ModuleGlob::AndSubmodules(module) = glob {
                    select(module)?;
                }
                if let ModuleGlob::Submodules(prefix) | ModuleGlob::AndSubmodules(prefix) = glob {
                    self.visit_descendants(package, prefix, remaining, cancellation, &mut select)?;
                }
            }
        } else {
            for module in &self.roots {
                select(module)?;
            }
        }
        Ok(roots)
    }

    fn contains(&self, module: &Name) -> bool {
        library_module_is_buildable(module, &self.roots, self.globs.as_deref())
    }

    /// Lean.forEachModuleInDir visits each subtree at the point where its
    /// directory entry occurs. That order is observable in `:modules`. Keep
    /// the filesystem order local to this query, out of artifact identity.
    fn visit_descendants(
        &self,
        package: &Path,
        prefix: &Name,
        remaining: &mut usize,
        cancellation: Option<&dyn fln::CancellationProbe>,
        select: &mut impl FnMut(&Name) -> Result<(), Failure>,
    ) -> Result<(), Failure> {
        let relative = source_import_relative_path(prefix)?.with_extension("");
        let prefix_depth = relative.components().count();
        let directory = self.directory.join(relative);
        check_path(package, &directory, false)?;
        let open = |path: PathBuf, module: Name| {
            let entries = std::fs::read_dir(&path).map_err(|error| Failure::io(&path, error))?;
            Ok::<_, Failure>((path, module, entries))
        };
        let mut stack = vec![open(directory, prefix.clone())?];
        while let Some((parent, module, entries)) = stack.last_mut() {
            if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
                return Err(Failure::new("cancelled", "module query cancelled"));
            }
            let Some(entry) = entries.next() else {
                stack.pop();
                continue;
            };
            *remaining = remaining.checked_sub(1).ok_or_else(|| {
                Failure::new("resource", "library glob directory entry limit exceeded")
            })?;
            let entry = entry.map_err(|error| Failure::io(parent, error))?;
            let path = entry.path();
            let kind = entry
                .file_type()
                .map_err(|error| Failure::io(&path, error))?;
            if kind.is_symlink() {
                return Err(Failure::input(format!(
                    "refusing symlink {}",
                    path.display()
                )));
            }
            let component = if kind.is_dir() {
                path.file_name()
            } else if path.extension() == Some(std::ffi::OsStr::new("lean")) {
                if !kind.is_file() {
                    return Err(Failure::input(format!(
                        "expected a file at {}",
                        path.display()
                    )));
                }
                path.file_stem()
            } else {
                continue;
            };
            let component = component.and_then(std::ffi::OsStr::to_str).ok_or_else(|| {
                Failure::unsupported(format!("invalid module path {}", path.display()))
            })?;
            let child = Name::str(module.clone(), component);
            if prefix_depth + stack.len() > 128 {
                return Err(Failure::new(
                    "resource",
                    "library glob exceeds 128 components",
                ));
            }
            if kind.is_dir() {
                stack.push(open(path, child)?);
            } else {
                select(&child)?;
            }
        }
        Ok(())
    }
}
struct Module {
    source: Vec<u8>,
    imports: Vec<Name>,
    import_specs: Vec<fln_parse::command_scope::imports::SourceImport>,
    module_system: bool,
}

struct SourceLocation {
    package: PathBuf,
    path: PathBuf,
}

impl SourceLocation {
    fn check_file(&self) -> Result<(), Failure> {
        check_path(&self.package, &self.path, false)?;
        if !source_import_candidate_is_file(&self.path)? {
            return Err(Failure::input(format!(
                "missing source module {}",
                self.path.display()
            )));
        }
        Ok(())
    }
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
    config
        .targets
        .iter()
        .filter(|target| target.kind == TargetKind::Library)
        .map(|target| library_source(root, config, target))
        .collect()
}

fn library_source(
    root: &Path,
    config: &LakeConfig,
    target: &fln_lake::LakeTarget,
) -> Result<Library, Failure> {
    let directory = target.src_dir.as_deref().unwrap_or(Path::new("."));
    relative_directory(directory)?;
    Ok(Library {
        roots: target
            .roots
            .iter()
            .map(|root| name(root))
            .collect::<Result<_, _>>()?,
        globs: target.globs.clone(),
        directory: root.join(&config.src_dir).join(directory),
    })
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
    libraries: BTreeSet<Name>,
    /// Nothing but what a target names with its facet is made beside a checked `.olean`.
    lean_only: bool,
    selectors: Vec<String>,
    /// Query results preserve request order and duplicates independently of
    /// the deduplicated compilation graph and its combined facet demands.
    requests: Vec<(Name, ModuleFacet)>,
}

impl<'a> BuildPlan<'a> {
    fn select(
        &mut self,
        module: &Name,
        owner: &'a local_dependencies::Package,
        budget: SourceBudget,
    ) -> Result<(), Failure> {
        if let Some(previous) = self.owners.get(module) {
            if !std::ptr::eq(*previous, owner) {
                return Err(Failure::unsupported(format!(
                    "module `{}` selects different packages in one build",
                    module.to_display_string(),
                )));
            }
        } else {
            budget.check_modules(self.entries.len() + 1)?;
            self.entries.push(module.clone());
            self.owners.insert(module.clone(), owner);
        }
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ModuleFacet {
    LeanArts,
    C,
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
            Self::LeanArts,
            Self::C,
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
            Self::LeanArts => "leanArts",
            Self::C => "c",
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
    Build {
        quiet: bool,
        allow_empty: bool,
        /// `leanArts`, named or implied, is the checked `.olean` files alone.
        lean_only: bool,
    },
    LibraryTest,
    Query,
}

impl BuildCommand {
    fn failure(self, error: Failure, json: bool) -> MultiplexerOutput {
        match self {
            Self::Build { .. } => error.render(json),
            Self::LibraryTest => error.render_as(json, "fln.lake-test/1", "lake test"),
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
    build_libraries: bool,
    lean_only: bool,
    inputs: &mut SourceInputs,
    cancellation: Option<&dyn fln::CancellationProbe>,
) -> Result<BuildPlan<'a>, Failure> {
    if targets.is_empty() && !build_libraries {
        return Err(Failure::unsupported(
            "default library and executable facets are unavailable; request +Module:olean for a declared lean_lib module",
        ));
    }
    let defaults = targets.is_empty();
    let targets = if defaults {
        &sources.package("")?.config.default_targets
    } else {
        targets
    };
    if targets.len() > MAX_TARGETS {
        return Err(Failure::new("resource", "build target count exceeds 256"));
    }
    let mut plan = BuildPlan {
        entries: Vec::new(),
        owners: BTreeMap::new(),
        ir: BTreeSet::new(),
        ilean: BTreeSet::new(),
        libraries: BTreeSet::new(),
        lean_only,
        selectors: Vec::new(),
        requests: Vec::new(),
    };
    for target in targets {
        let bare = target.strip_suffix(":leanArts").unwrap_or(target);
        let selected_file = if !defaults && bare.ends_with(".lean") {
            source_file_target(sources, bare)?
        } else {
            None
        };
        let aggregate = selected_file.is_some()
            || (!defaults && !bare.contains(':') && (bare.starts_with('+') || bare.contains("/+")));
        if build_libraries
            && !aggregate
            && (defaults || !target.contains(':') || target.ends_with(":leanArts"))
        {
            // A TOML default is a target name, never a command-line selector.
            let selector = if defaults {
                if target.contains([':', '/']) {
                    return Err(Failure::unsupported("default library target unavailable"));
                }
                format!("@/{target}")
            } else {
                target
                    .strip_suffix(":leanArts")
                    .unwrap_or(target)
                    .to_owned()
            };
            let Some((owner, library)) = library::resolve(sources, &selector)? else {
                return Err(Failure::unsupported(format!(
                    "default library and executable facets are unavailable for `{target}` without a declared lean_lib"
                )));
            };
            let mut roots = library.selected_roots(
                &owner.root,
                inputs.budget,
                &mut inputs.glob_entries_left,
                cancellation,
            )?;
            // Directory iteration order is observable to :modules alone.
            roots.sort();
            if roots.is_empty() {
                return Err(Failure::unsupported(
                    "library artifacts unavailable for an empty selection",
                ));
            }
            for module in roots {
                if owner.target_path(&module)?
                    != source_path(&module, std::slice::from_ref(&library))?
                {
                    return Err(Failure::unsupported(format!(
                        "library and executable select different sources for {}",
                        module.to_display_string()
                    )));
                }
                plan.select(&module, owner, inputs.budget)?;
                if lean_only {
                    // As if each module had been named, which the snapshot then repeats.
                    plan.selectors.push(olean_selector(owner, &module));
                    plan.requests.push((module, ModuleFacet::Olean));
                } else {
                    plan.libraries.insert(module);
                }
            }
            if !lean_only {
                plan.selectors.push(selector);
            }
            continue;
        }
        let Some((module, facet)) = (if aggregate {
            Some((bare, "leanArts"))
        } else {
            target.rsplit_once(':')
        }) else {
            return Err(Failure::unsupported(format!(
                "default target `{target}` requires Lean artifacts or executable linking that are unavailable; request +Module:olean for a declared library module"
            )));
        };
        let facet = ModuleFacet::parse(facet).ok_or_else(|| {
            Failure::unsupported(format!(
                "facet `{facet}` is unavailable; supported module facets: +Module:olean, +Module:olean.server, +Module:olean.private, +Module:ir, +Module:ir.sig, +Module:ilean, +Module:c, +Module:leanArts"
            ))
        })?;
        let lean_only = lean_only && facet == ModuleFacet::LeanArts;
        let facet = if lean_only { ModuleFacet::Olean } else { facet };
        let by_path = lean_only || selected_file.is_some() || source_facet(target).is_some();
        let (module, owner) = match selected_file {
            Some(file) => file,
            None => module_target(sources, module)?,
        };
        plan.select(&module, owner, inputs.budget)?;
        plan.selectors.push(if by_path {
            format!(
                "@{}/+{}:{}",
                owner.identity,
                module.to_display_string(),
                facet.extension()
            )
        } else {
            target.clone()
        });
        plan.requests.push((module.clone(), facet));
        match facet {
            ModuleFacet::LeanArts | ModuleFacet::C => {
                plan.libraries.insert(module);
            }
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

fn olean_selector(owner: &local_dependencies::Package, module: &Name) -> String {
    format!("@{}/+{}:olean", owner.identity, module.to_display_string())
}

/// Resolve build and query selectors against the outputs of this compilation
/// before publishing anything. Source-level eligibility was checked before compilation.
fn requested_outputs(
    plan: &BuildPlan<'_>,
    artifacts: &BTreeMap<Name, ModuleArtifacts>,
    destinations: &BTreeMap<Name, (PathBuf, PathBuf)>,
) -> Result<Vec<Option<PathBuf>>, Failure> {
    let mut paths = Vec::with_capacity(plan.requests.len());
    for (module, facet) in &plan.requests {
        let family = artifacts
            .get(module)
            .ok_or_else(|| Failure::new("internal-fault", "requested module was not built"))?;
        let extension = facet.extension();
        let available = match facet {
            ModuleFacet::C | ModuleFacet::LeanArts => family.library.is_some(),
            _ => family.parts().any(|(part, _)| part == extension),
        };
        if !available {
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
        let object = directory
            .join(source_import_relative_path(module)?)
            .with_extension("olean");
        paths.push(match facet {
            // Lake returns Unit for the aggregate, even in a mixed query.
            ModuleFacet::LeanArts => None,
            ModuleFacet::C => {
                let [c, ..] = library::paths(module, &object)?.ok_or_else(|| {
                    Failure::new("internal-fault", "missing C artifact directory")
                })?;
                Some(c)
            }
            _ => Some(artifact_part_path(&object, extension)),
        });
    }
    Ok(paths)
}

/// A mixed query must build from the bytes whose imports it reports. Include
/// the path in the key because package-qualified targets can share a name.
struct SourceInputs {
    budget: SourceBudget,
    bytes: usize,
    count: usize,
    first_header_jobs: usize,
    header_warmup: Option<source_check::HeaderWarmup>,
    imports: usize,
    glob_entries_left: usize,
    queried: BTreeMap<(Name, PathBuf), Module>,
}

impl SourceInputs {
    fn new(budget: SourceBudget) -> Self {
        Self {
            budget,
            bytes: 0,
            count: 0,
            first_header_jobs: 1,
            header_warmup: None,
            imports: 0,
            glob_entries_left: MAX_GLOB_ENTRIES,
            queried: BTreeMap::new(),
        }
    }

    fn read(&mut self, module: &Name, location: &SourceLocation) -> Result<Module, Failure> {
        self.budget.check_modules(self.count + 1)?;
        self.count += 1;
        location.check_file()?;
        let path = &location.path;
        let source = read_bounded_cumulative(
            path,
            &mut self.bytes,
            self.budget.max_bytes(),
            "Lake module source",
        )?;
        // The first header loads the token census. Parse the independent,
        // embedded grammar data alongside it, only after a real source read.
        let header = if self.count == 1 && self.first_header_jobs > 1 {
            let warmup = source_check::HeaderWarmup::start(self.first_header_jobs);
            let header = parse_source_header(&source);
            // With room for both helpers, the caller and the executable
            // digest, continue discovery without waiting for the grammar.
            if self.first_header_jobs >= 4 {
                self.header_warmup = Some(warmup);
            }
            header
        } else {
            parse_source_header(&source)
        }
        .map_err(|error| Failure::parse(format!("{}: {error}", path.display()), &error))?;
        fln::source_check::modules::validate_source_header(module, &header).map_err(|error| {
            let (class, _, _) = error.disposition();
            Failure::new(class, error.to_string())
        })?;
        let mut imports = header.imports;
        if !header.prelude && !imports.contains(&Name::from_components(["Init"])) {
            imports.insert(0, Name::from_components(["Init"]));
        }
        self.imports = self
            .imports
            .checked_add(imports.len())
            .filter(|n| *n <= MAX_IMPORTS)
            .ok_or_else(|| Failure::new("resource", "source import count exceeds 4096"))?;
        Ok(Module {
            source,
            imports,
            import_specs: header.import_specs,
            module_system: header.module_system,
        })
    }

    /// Direct imports only require a name and an owner. In particular, do
    /// not open the child or attempt to elaborate a possibly unfinished body.
    fn local_imports(
        &mut self,
        name: &Name,
        location: &SourceLocation,
        resolve: &impl Fn(&Name) -> Result<Option<SourceLocation>, Failure>,
    ) -> Result<Vec<(Name, SourceLocation)>, Failure> {
        let key = (name.clone(), location.path.clone());
        if !self.queried.contains_key(&key) {
            let module = self.read(name, location)?;
            self.queried.insert(key.clone(), module);
        }
        let mut seen = BTreeSet::new();
        let mut result = Vec::new();
        for imported in &self.queried[&key].imports {
            if seen.insert(imported)
                && let Some(location) = resolve(imported)?
            {
                result.push((imported.clone(), location));
            }
        }
        Ok(result)
    }

    /// Dependency-first traversal of workspace imports or of one library.
    /// The synthetic parent lets multiple roots share a single visited set.
    fn ordered_modules(
        &mut self,
        roots: Vec<(Name, SourceLocation)>,
        resolve: impl Fn(&Name) -> Result<Option<SourceLocation>, Failure>,
        cancellation: Option<&dyn fln::CancellationProbe>,
    ) -> Result<Vec<Name>, Failure> {
        // Postorder, with ties broken by the original import directives.
        let mut active = BTreeSet::new();
        let mut done = BTreeSet::new();
        let mut stack = vec![(None, roots.into_iter())];
        let mut ordered = Vec::new();
        while let Some((_, children)) = stack.last_mut() {
            if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
                return Err(Failure::new("cancelled", "module query cancelled"));
            }
            if let Some((name, location)) = children.next() {
                if done.contains(&name) {
                    continue;
                }
                if !active.insert(name.clone()) {
                    return Err(Failure::input(format!(
                        "cyclic import of `{}`",
                        name.to_display_string()
                    )));
                }
                let imports = self.local_imports(&name, &location, &resolve)?;
                stack.push((Some(name), imports.into_iter()));
            } else if let Some((Some(name), _)) = stack.pop() {
                active.remove(&name);
                done.insert(name.clone());
                ordered.push(name);
            }
        }
        Ok(ordered)
    }

    fn library_modules(
        &mut self,
        sources: &local_dependencies::Sources,
        selector: &str,
        cancellation: Option<&dyn fln::CancellationProbe>,
    ) -> Result<Vec<Name>, Failure> {
        let (owner, library) = library::resolve(sources, selector)?
            .ok_or_else(|| Failure::input(format!("unknown library `{selector}`")))?;
        let resolve = |module: &Name| {
            Ok(
                source_path(module, std::slice::from_ref(&library))?.map(|path| SourceLocation {
                    package: owner.root.clone(),
                    path,
                }),
            )
        };
        let mut roots = Vec::new();
        for module in library.selected_roots(
            &owner.root,
            self.budget,
            &mut self.glob_entries_left,
            cancellation,
        )? {
            let location = resolve(&module)?.ok_or_else(|| {
                Failure::new("internal-fault", "library selection lost its source")
            })?;
            roots.push((module, location));
        }
        self.ordered_modules(roots, resolve, cancellation)
    }
}

fn query_names(names: &[Name], json: bool) -> String {
    let names = names.iter().map(Name::to_display_string);
    if json {
        let items = names.map(|s| json_string(&s)).collect::<Vec<_>>();
        format!("[{}]", items.join(","))
    } else {
        names.collect::<Vec<_>>().join("\n")
    }
}

fn query_path(path: &Path, json: bool) -> String {
    let path = path.display().to_string();
    if json { json_string(&path) } else { path }
}

/// None reserves one output slot for a checked artifact. Source facets never
/// become additional compiler roots or enter a build explanation.
struct Requests {
    artifacts: Vec<String>,
    results: Vec<Option<String>>,
}

impl Requests {
    fn collect(
        targets: Vec<String>,
        command: BuildCommand,
        json: bool,
        sources: &local_dependencies::Sources,
        inputs: &mut SourceInputs,
        cancellation: Option<&dyn fln::CancellationProbe>,
    ) -> Result<Self, Failure> {
        if targets.len() > MAX_TARGETS {
            return Err(Failure::new("resource", "build target count exceeds 256"));
        }
        let mut results = Vec::new();
        let mut artifacts = Vec::new();
        let mut remaining = MAX_ARTIFACT_BYTES;
        for target in targets {
            let Some((selector, facet @ ("lean" | "imports" | "transImports" | "modules"))) =
                target.rsplit_once(':')
            else {
                artifacts.push(target);
                results.push(None);
                continue;
            };
            if facet != "lean" && !matches!(command, BuildCommand::Query) {
                return Err(Failure::input(format!(
                    "`{target}` is a query target; use lake query"
                )));
            }
            let value = if facet == "modules" {
                query_names(
                    &inputs.library_modules(sources, selector, cancellation)?,
                    json,
                )
            } else {
                let (name, owner) = module_target(sources, selector)?;
                let path = owner.target_path(&name)?.ok_or_else(|| {
                    Failure::new("internal-fault", "source target lost its package owner")
                })?;
                let location = SourceLocation {
                    package: owner.root.clone(),
                    path,
                };
                let resolve = |module: &Name| sources.resolve(module);
                match facet {
                    "lean" => {
                        location.check_file()?;
                        query_path(&location.path.components().collect::<PathBuf>(), json)
                    }
                    "imports" => {
                        let direct = inputs.local_imports(&name, &location, &resolve)?;
                        let names: Vec<_> = direct.into_iter().map(|(name, _)| name).collect();
                        query_names(&names, json)
                    }
                    _ => {
                        let mut names = inputs.ordered_modules(
                            vec![(name, location)],
                            resolve,
                            cancellation,
                        )?;
                        names.pop(); // Exclude the requested module itself.
                        query_names(&names, json)
                    }
                }
            };
            remaining = remaining
                .checked_sub(value.len() + 1)
                .ok_or_else(|| Failure::new("resource", "Lake query output exceeds 64 MiB"))?;
            results.push(Some(value));
        }
        Ok(Self { artifacts, results })
    }

    fn render(&self, paths: &[Option<PathBuf>], json: bool) -> Result<String, Failure> {
        if paths.len() != self.artifacts.len() {
            return Err(Failure::new("internal-fault", "missing Lake query output"));
        }
        let mut paths = paths.iter();
        let mut output = String::new();
        for result in &self.results {
            match result {
                Some(value) => output.push_str(value),
                None => {
                    let path = paths.next().ok_or_else(|| {
                        Failure::new("internal-fault", "missing Lake artifact path")
                    })?;
                    if let Some(path) = path {
                        output.push_str(&query_path(path, json));
                    } else if json {
                        output.push_str("null");
                    }
                }
            }
            output.push('\n');
            if output.len() > MAX_ARTIFACT_BYTES {
                return Err(Failure::new("resource", "Lake query output exceeds 64 MiB"));
            }
        }
        Ok(output)
    }
}

fn load_sources_with(
    entries: &[Name],
    inputs: &mut SourceInputs,
    mut resolve: impl FnMut(&Name) -> Result<Option<SourceLocation>, Failure>,
) -> Result<BTreeMap<Name, Module>, Failure> {
    let mut pending: BTreeSet<_> = entries.iter().cloned().collect();
    let mut modules = BTreeMap::new();
    while let Some(module) = pending.pop_first() {
        if modules.contains_key(&module) {
            continue;
        }
        let location = resolve(&module)?
            .ok_or_else(|| Failure::input("source module lost its package owner"))?;
        let loaded = match inputs
            .queried
            .remove(&(module.clone(), location.path.clone()))
        {
            Some(captured) => captured,
            None => inputs.read(&module, &location)?,
        };
        for imported in &loaded.imports {
            if resolve(imported)?.is_some() {
                pending.insert(imported.clone());
            }
        }
        modules.insert(module, loaded);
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
    library: Option<Vec<Vec<u8>>>,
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

fn ir_limits() -> SourceModuleIrLimits {
    let mut limits = SourceModuleIrLimits::new(fln::EngineExecutionLimits::for_stack_bytes(
        SOURCE_RUN_KERNEL_STACK_BYTES,
    ));
    limits.writer.container.max_bytes = MAX_ARTIFACT_BYTES as u64;
    limits
}

/// Both front doors compile from the checked artifact before publication.
/// A compiler capability stop is distinct from a fault or an exhausted budget.
fn compiled_ir<T>(
    result: Result<Outcome<T>, SourceModuleIrError>,
    artifact: &SourceModuleArtifact,
    kind: &str,
) -> Result<T, Failure> {
    match result {
        Err(error) => {
            let (class, authority, _) = error.disposition();
            Err(Failure {
                class,
                authority,
                detail: artifact.describe_ir_error(&error),
            })
        }
        Ok(Outcome::Complete(compiled)) => Ok(compiled),
        Ok(Outcome::Inconclusive(reason)) => Err(Failure::new(
            "inconclusive",
            format!("{kind} IR compilation exhausted its resources: {reason:?}"),
        )),
        Ok(Outcome::InternalFault(fault)) => Err(Failure::new(
            "internal-fault",
            format!("{kind} IR compilation faulted: {fault:?}"),
        )),
    }
}

fn embed_ir(artifact: &mut SourceModuleArtifact) -> Result<fln::IrModule, Failure> {
    compiled_ir(
        artifact.compile_embedded_ir(ir_limits()),
        artifact,
        "legacy",
    )
}

/// The Lean front door shares Lake's bounded, rollback-capable family writer.
/// Metadata may have a separate destination or be the only requested artifact.
/// The requested file names never change the checked module's logical name.
pub(super) fn publish_lean_artifacts(
    artifact: Option<SourceModuleArtifact>,
    olean: Option<&Path>,
    metadata: Option<(&Path, Vec<u8>)>,
) -> Result<(), MultiplexerOutput> {
    let publish = || -> Result<(), Failure> {
        let family = match (artifact, olean) {
            (Some(mut artifact), Some(_)) => {
                let (ir_sig, ir) = if artifact.companions.is_some() {
                    let ir =
                        compiled_ir(artifact.compile_ir(ir_limits()), &artifact, "module")?.bytes;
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
                    embed_ir(&mut artifact)?;
                    (None, None)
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
                    library: None,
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
                    public_root: suffix == "olean",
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
                public_root: false,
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
        publish_prepared_paths_with(&outputs, &unreplaced, |_, _| Ok(()))?;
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
    /// Legacy .olean is an admission facet even outside our executable subset.
    logical_only: BTreeMap<Name, String>,
    elaborated_modules: usize,
    reused_modules: usize,
    /// Modules re-admitted from persisted records (bead `franken_lean-z8j.1.1`).
    cached_modules: usize,
    /// Each module's first provenance in this build, in build order.
    modules: Vec<ModuleProvenance>,
    /// One per external `.olean` closure obtained, in the order obtained.
    imports: Vec<ImportPostureReport>,
    macro_reports: Vec<(Vec<Name>, source_check::ModuleMacroReport)>,
    ran_commands: bool,
    messages: BTreeMap<Name, String>,
}

struct CompileFacets<'a> {
    budget: SourceBudget,
    header_warmup: Option<source_check::HeaderWarmup>,
    entries: &'a [Name],
    executable: &'a BTreeSet<Name>,
    metadata: &'a BTreeSet<Name>,
    libraries: &'a BTreeMap<Name, library::Inputs>,
    lean_only: bool,
    cancellation: Option<&'a dyn fln::CancellationProbe>,
    session: Option<&'a mut source_check::BuildSession>,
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

/// An active Lake context can serve later targets with the same roots. Check
/// the whole discovery graph, including targets outside the current group.
fn complete_library_imports(modules: &BTreeMap<Name, Module>, roots: &[Name]) -> bool {
    !roots.is_empty()
        && !modules.is_empty()
        && modules.values().all(|module| {
            // In a legacy traversal all external edges select implementations.
            // Visiting these same roots first exhausts the entire external
            // world. Recursive local visits can then only append source steps.
            !module.module_system
                && module
                    .imports
                    .strip_prefix(roots)
                    .is_some_and(|suffix| suffix.iter().all(|name| modules.contains_key(name)))
        })
}

struct TargetClosure {
    local: BTreeSet<Name>,
    external: Vec<Name>,
    first_leaf: Option<Name>,
    commands: bool,
}

impl TargetClosure {
    fn collect(
        entry: &Name,
        modules: &BTreeMap<Name, Module>,
        query_sources: &mut BTreeMap<Name, bool>,
    ) -> Self {
        let mut local = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut external = Vec::new();
        let mut first_leaf = None;
        let mut pending = vec![entry.clone()];
        while let Some(name) = pending.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            if let Some(module) = modules.get(&name) {
                if first_leaf.is_none() && module.imports.is_empty() {
                    first_leaf = Some(name.clone());
                }
                local.insert(name);
                // Preserve declared order. Sorting external roots changes
                // equal-priority instance selection.
                pending.extend(module.imports.iter().rev().cloned());
            } else {
                external.push(name);
            }
        }
        // A partition failure needs the full parser with the selected syntax.
        let commands = local.iter().any(|name| {
            *query_sources.entry(name.clone()).or_insert_with(|| {
                fln_parse::command_scope::has_query(&modules[name].source).unwrap_or(true)
            })
        });
        Self {
            local,
            external,
            first_leaf,
            commands,
        }
    }

    /// Share observable execution across overlapping targets, or a target
    /// and its explicitly requested dependencies. Independent declaration
    /// builds keep their normal session and persisted record eligibility.
    fn can_join(&self, next: &Self) -> bool {
        self.external == next.external
            && match (self.commands, next.commands) {
                (true, true) => !self.local.is_disjoint(&next.local),
                (true, false) => next.local.is_subset(&self.local),
                (false, true) => self.local.is_subset(&next.local),
                (false, false) => false,
            }
    }
}

/// The sources of all targets with the same external imports, in the same order.
struct Program<'a> {
    external: Vec<Name>,
    commands: bool,
    modules: Vec<fln::SourceModuleInput<'a>>,
    targets: Vec<Name>,
}

/// Every [`Program`] of a build.
#[derive(Default)]
struct Programs<'a>(Vec<Program<'a>>);

impl<'a> Programs<'a> {
    fn of(
        entries: &[Name],
        closures: &[TargetClosure],
        modules: &'a BTreeMap<Name, Module>,
    ) -> Self {
        let mut programs = Vec::<(Program<'a>, BTreeMap<&'a Name, &'a Module>)>::new();
        for (entry, closure) in entries.iter().zip(closures) {
            let same = programs.iter().position(|(program, _)| {
                program.external == closure.external && program.commands == closure.commands
            });
            let place = same.unwrap_or_else(|| {
                let program = Program {
                    external: closure.external.clone(),
                    commands: closure.commands,
                    modules: Vec::new(),
                    targets: Vec::new(),
                };
                programs.push((program, BTreeMap::new()));
                programs.len() - 1
            });
            programs[place].0.targets.push(entry.clone());
            let local = closure.local.iter();
            programs[place]
                .1
                .extend(local.filter_map(|name| modules.get_key_value(name)));
        }
        let programs = programs.into_iter().map(|(mut program, sources)| {
            program.modules = sources
                .into_iter()
                .map(|(name, module)| fln::SourceModuleInput {
                    name,
                    source: &module.source,
                })
                .collect();
            program
        });
        Self(programs.collect())
    }

    fn find(&self, external: &[Name], commands: bool) -> Option<&Program<'a>> {
        self.0
            .iter()
            .find(|program| program.external == external && program.commands == commands)
    }
}

fn compile(
    root: &Path,
    mut facets: CompileFacets<'_>,
    modules: &BTreeMap<Name, Module>,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    records: Option<&source_check::ModuleRecords>,
    macro_config: Option<&source_check::ImportedMacroConfig>,
) -> Result<Compilation, Failure> {
    let cancellation = facets.cancellation;
    let lean_only = facets.lean_only;
    let beside_olean = |failure: Failure| failure.beside_olean(lean_only);
    let mut artifacts = BTreeMap::new();
    let mut compiled_inputs = BTreeMap::new();
    let mut logical_only = BTreeMap::new();
    let mut imports = Vec::new();
    let mut macro_reports = Vec::new();
    let mut ran_commands = false;
    let mut messages = BTreeMap::new();
    let mut message_budget = 16 * 1024 * 1024usize;
    let mut query_sources = BTreeMap::new();
    let mut elaborated_modules = 0usize;
    let mut reused_modules = 0usize;
    let mut cached_modules = 0usize;
    let mut provenance: Vec<ModuleProvenance> = Vec::new();
    // Retain only one external world, never one large engine per target. Target
    // order is observable on failure and is not rearranged to manufacture hits.
    let mut active: Option<(Vec<Name>, bool, source_check::ModuleBuildContext)> = None;
    let mut artifact_bytes = 0usize;
    let targets: Vec<_> = facets
        .entries
        .iter()
        .map(|entry| TargetClosure::collect(entry, modules, &mut query_sources))
        .collect();
    // A context can serve all targets that import the same. Tell it which sources these are.
    let programs = if facets.session.is_none() {
        Programs::of(facets.entries, &targets, modules)
    } else {
        Programs::default()
    };
    let mut targets = targets.into_iter().peekable();
    let mut start = 0;
    while let Some(mut group) = targets.next() {
        if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
            return Err(Failure::new(
                "cancelled",
                "module build cancelled before compiling target",
            ));
        }
        let mut end = start + 1;
        while let Some(next) = targets.next_if(|next| group.can_join(next)) {
            group.local.extend(next.local);
            group.commands = true;
            end += 1;
        }
        let entries = &facets.entries[start..end];
        start = end;
        let TargetClosure {
            local,
            external,
            first_leaf,
            commands,
        } = group;
        // In a local declaration graph the first leaf in declared import
        // order is the first checked module. Avoid a local Init, whose
        // implicit edge can precede its explicit position. The compiler
        // decides when a real record miss can start the editor.
        let first_editor = first_leaf
            .as_ref()
            .filter(|name| {
                jobs.get() > 1
                    && !commands
                    && external.is_empty()
                    && facets.session.is_none()
                    && facets.libraries.contains_key(*name)
                    && !local.contains(&Name::from_components(["Init"]))
            })
            .map(|name| fln::SourceModuleInput {
                name,
                source: &modules[name].source,
            });
        let inputs: Vec<_> = local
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
        if active
            .as_ref()
            .is_none_or(|(roots, mode, _)| roots != &external || *mode != commands)
        {
            let program = programs.find(&external, commands);
            let (context, report) = source_check::ModuleBuildContext::load(
                &external,
                root,
                source_check::BuildOptions {
                    budget: facets.budget,
                    jobs,
                    posture,
                    commands,
                    complete_library: !commands
                        && facets.session.is_none()
                        && macro_config.is_none()
                        && complete_library_imports(modules, &external),
                    records,
                    header_warmup: facets.header_warmup.take(),
                    macros: macro_config,
                    session: facets.session.as_deref_mut(),
                    program: program.map(|program| (&program.modules[..], &program.targets[..])),
                },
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
            active = Some((external, commands, context));
        }
        let budget = fln::OleanWriteBudget {
            max_bytes: MAX_ARTIFACT_BYTES as u64,
            ..Default::default()
        };
        let built = active
            .as_mut()
            .expect("the current external context is installed")
            .2
            .compile_with_metadata(
                &inputs,
                fln::source_check::modules::execution::SourceArtifactTargets {
                    first: &entries[0],
                    additional: &entries[1..],
                },
                budget,
                records.and_then(source_check::ModuleRecords::persisted),
                cancellation,
                first_editor,
            )
            .map_err(|(class, detail, authority)| Failure {
                class,
                detail,
                authority,
            })?;
        let (built, macro_report, mut metadata) = match built {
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
            macro_reports.push((entries.to_vec(), report));
        }
        ran_commands |= commands;
        for (name, output) in built.messages {
            if let Some(previous) = messages.get(&name) {
                if previous != &output {
                    return Err(Failure::new(
                        "internal-fault",
                        "inconsistent shared module messages",
                    ));
                }
                continue;
            }
            message_budget = message_budget.checked_sub(output.len()).ok_or_else(|| {
                Failure::new("resource", "aggregate command output exceeds 16 MiB")
            })?;
            messages.insert(name, output);
        }
        elaborated_modules += built.elaborated_modules;
        reused_modules += built.reused_modules;
        cached_modules += built.persisted_modules;
        let artifact_count = built.artifacts.len();
        for (index, mut artifact) in built.artifacts.into_iter().enumerate() {
            let mut editor = if facets.metadata.contains(&artifact.name) {
                // Each metadata entry accepts only its own dependency closure.
                // Reuse captured inputs; descendants must not become ambient.
                let metadata_closure =
                    companion_modules(&BTreeSet::from([artifact.name.clone()]), modules);
                let metadata_inputs = inputs
                    .iter()
                    .filter(|input| metadata_closure.contains(input.name))
                    .copied()
                    .collect();
                Some(metadata.request(
                    metadata_inputs,
                    &artifact.name,
                    built.modules.iter().find(|row| row.name == artifact.name),
                ))
            } else {
                None
            };
            let mut native = None;
            let ir = if facets.executable.contains(&artifact.name) {
                // Overlapping roots can return the same private compiler
                // snapshot repeatedly. With fixed limits, compile_ir rebuilds
                // the entire family solely from that snapshot. A fresh check
                // (even of identical source) still compiles and compares below.
                // Metadata depends on a separate session and source closure.
                if editor.is_none() {
                    let input = artifact.compiler_input_identity();
                    if compiled_inputs.get(&artifact.name) == Some(&input) {
                        continue;
                    }
                    compiled_inputs.insert(artifact.name.clone(), input);
                }
                if let Some(inputs) = facets.libraries.get(&artifact.name) {
                    // An unprepared fresh editor can overlap IR on one
                    // helper. After an earlier editor has joined, use the
                    // available jobs, reserving one on later artifacts for
                    // a possible preceding editor record save.
                    let parallel = jobs.get() > 1 && artifact.report.constants >= 64;
                    let shared = std::num::NonZeroUsize::new(jobs.get() - 1).unwrap_or(jobs);
                    let mut compile = |jobs| {
                        let mut limits = ir_limits();
                        limits.jobs = jobs;
                        artifact.compile_ir_for_c(limits)
                    };
                    let result = editor
                        .as_mut()
                        .filter(|_| parallel)
                        .and_then(|request| {
                            request.overlap_ilean(|| compile(std::num::NonZeroUsize::MIN))
                        })
                        .unwrap_or_else(|| compile(if index == 0 { jobs } else { shared }));
                    let (file, module) =
                        compiled_ir(result, &artifact, "module").map_err(beside_olean)?;
                    native = Some((inputs, module));
                    Some(file.bytes)
                } else {
                    Some(compiled_ir(artifact.compile_ir(ir_limits()), &artifact, "module")?.bytes)
                }
            } else {
                // Legacy imports have no separate IR file. Include executable
                // declarations whenever supported. The encoder replaces the
                // logical artifact only after the whole module compiles.
                if let Some(inputs) = facets.libraries.get(&artifact.name) {
                    let module = embed_ir(&mut artifact).map_err(beside_olean)?;
                    native = Some((inputs, module));
                } else if artifact.companions.is_none()
                    && let Err(error) = embed_ir(&mut artifact)
                {
                    if error.class != "unsupported" || error.authority {
                        return Err(error);
                    }
                    logical_only.insert(artifact.name.clone(), error.detail);
                }
                None
            };
            let ilean = if let Some(editor) = editor {
                let outcome = editor
                    .ilean(
                        MAX_ARTIFACT_BYTES,
                        records,
                        jobs.get() > 1 && index + 1 < artifact_count,
                        cancellation,
                    )
                    .map_err(|(class, detail, authority)| {
                        let failure = Failure {
                            class,
                            detail,
                            authority,
                        };
                        if facets.libraries.contains_key(&artifact.name) {
                            beside_olean(failure)
                        } else {
                            failure
                        }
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
            let mut family = ModuleArtifacts {
                exported: artifact.bytes,
                companions: artifact.companions.map(|parts| CompanionArtifacts {
                    server: parts.server,
                    private: parts.private,
                }),
                ir_sig,
                ir,
                ilean,
                library: None,
            };
            if let Some((inputs, compiled)) = native {
                // Preserve first-seen provenance while this group's rows
                // remain available for its own editor observations.
                let row = provenance
                    .iter()
                    .chain(&built.modules)
                    .find(|row| row.name == artifact.name)
                    .ok_or_else(|| {
                        Failure::new("internal-fault", "missing checked library provenance")
                    })?;
                let outputs = inputs.emit(
                    &compiled,
                    &family,
                    &modules[&artifact.name].source,
                    row.result_root,
                    facets.cancellation,
                );
                family.library = Some(outputs.map_err(beside_olean)?);
            }
            if let Some(previous) = artifacts.get(&artifact.name) {
                if previous != &family {
                    return Err(Failure::new(
                        "internal-fault",
                        "shared module produced inconsistent artifacts",
                    ));
                }
                continue;
            }
            for bytes in family
                .parts()
                .map(|(_, bytes)| bytes)
                .chain(family.library.iter().flatten().map(Vec::as_slice))
            {
                artifact_bytes = artifact_bytes
                    .checked_add(bytes.len())
                    .filter(|n| *n <= MAX_ARTIFACT_BYTES)
                    .ok_or_else(|| {
                        Failure::new("resource", "aggregate artifact bytes exceed 64 MiB")
                    })?;
            }
            artifacts.insert(artifact.name, family);
        }
        for row in built.modules {
            if !provenance.iter().any(|seen| seen.name == row.name) {
                provenance.push(row);
            }
        }
    }
    if let (Some((_, _, context)), Some(session)) = (active, facets.session) {
        context.retain(session);
    }
    Ok(Compilation {
        artifacts,
        logical_only,
        elaborated_modules,
        reused_modules,
        cached_modules,
        modules: provenance,
        imports,
        macro_reports,
        ran_commands,
        messages,
    })
}

/// Single-package adapter for the workspace publisher used by fault controls.
#[cfg(test)]
fn publish(
    root: &Path,
    directory: &Path,
    artifacts: &BTreeMap<Name, ModuleArtifacts>,
) -> Result<Vec<PathBuf>, Failure> {
    publish_with(root, directory, artifacts, |_, _| Ok(()))
}

#[cfg(test)]
fn publish_with(
    root: &Path,
    directory: &Path,
    artifacts: &BTreeMap<Name, ModuleArtifacts>,
    control: impl FnMut(PublicationStep, &Path) -> std::io::Result<()>,
) -> Result<Vec<PathBuf>, Failure> {
    let destinations = artifacts
        .keys()
        .map(|name| (name.clone(), (root.to_path_buf(), directory.to_path_buf())))
        .collect();
    publish_locations_with(artifacts, &destinations, control)
}

/// Replace every affected package's conventional Lake paths as one rollback
/// unit. All publisher locks and old-byte snapshots precede the first write.
/// Readers opening flat paths independently do not receive the immutable-
/// generation guarantee of `fln::ArtifactStore`.
fn publish_locations_with(
    artifacts: &BTreeMap<Name, ModuleArtifacts>,
    destinations: &BTreeMap<Name, (PathBuf, PathBuf)>,
    control: impl FnMut(PublicationStep, &Path) -> std::io::Result<()>,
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
    publish_artifact_paths_with(artifacts, &paths, control)
}

fn publish_artifact_paths_with(
    artifacts: &BTreeMap<Name, ModuleArtifacts>,
    destinations: &BTreeMap<Name, (PathBuf, PathBuf, PathBuf)>,
    control: impl FnMut(PublicationStep, &Path) -> std::io::Result<()>,
) -> Result<Vec<PathBuf>, Failure> {
    let mut outputs = Vec::new();
    let mut unreplaced = Vec::new();
    for (name, family) in artifacts {
        let (root, directory, path) = destinations.get(name).ok_or_else(|| {
            Failure::new("internal-fault", "built module has no output destination")
        })?;
        if let Some(paths) = library::paths(name, path)? {
            if let Some(sidecars) = &family.library {
                let expected = if family.companions.is_some() {
                    library::MODULE_FILES
                } else {
                    library::LEGACY_FILES
                };
                if sidecars.len() != expected {
                    return Err(Failure::new("internal-fault", "incomplete library family"));
                }
                for (file, bytes) in paths.iter().zip(sidecars) {
                    outputs.push(PublicationOutput {
                        root: root.clone(),
                        directory: directory.clone(),
                        path: file.clone(),
                        public_root: false,
                        bytes,
                    });
                }
            }
            unreplaced.extend(paths.into_iter().map(|file| (root.clone(), file)));
        } else if family.library.is_some() {
            return Err(Failure::new(
                "internal-fault",
                "invalid Lake library destination",
            ));
        }
        for (suffix, bytes) in family.parts() {
            outputs.push(PublicationOutput {
                root: root.clone(),
                directory: directory.clone(),
                path: artifact_part_path(path, suffix),
                public_root: suffix == "olean",
                bytes,
            });
        }
        for suffix in ["ir.sig", "ir", "ilean", "olean.server", "olean.private"] {
            unreplaced.push((root.clone(), artifact_part_path(path, suffix)));
        }
    }
    publish_prepared_paths_with(&outputs, &unreplaced, control)
}

struct PublicationOutput<'a> {
    root: PathBuf,
    directory: PathBuf,
    path: PathBuf,
    public_root: bool,
    bytes: &'a [u8],
}

// Bound simultaneous descriptors independently of the source and byte caps.
const STAGING_BATCH_SIZE: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PublicationStep {
    SyncStaging,
    Replaced,
    SyncDirectory,
    Restore,
}

fn sync_directory(directory: &Path) -> std::io::Result<()> {
    std::fs::File::open(directory)?.sync_all()
}

/// Only the file syncs are independent. Run controls on the publisher in
/// order, then drain the permitted prefix and resolve errors in that same
/// order, even if a later control failed while an earlier file was pending.
fn sync_staging_batch<'a, F: Send, S: Send>(
    staged: Vec<(&'a Path, F)>,
    control: &mut impl FnMut(PublicationStep, &Path) -> std::io::Result<()>,
    sync: impl Fn(F) -> std::io::Result<S> + Sync,
) -> Result<Vec<(&'a Path, S)>, (&'a Path, std::io::Error)> {
    if staged.len() <= 1 {
        return staged
            .into_iter()
            .map(|(path, file)| {
                control(PublicationStep::SyncStaging, path)
                    .and_then(|()| sync(file))
                    .map(|file| (path, file))
                    .map_err(|error| (path, error))
            })
            .collect();
    }
    let mut slots = Vec::with_capacity(staged.len());
    let mut stopped = None;
    for &(path, _) in &staged {
        if let Err(error) = control(PublicationStep::SyncStaging, path) {
            stopped = Some((path, error));
            break;
        }
        slots.push((path, None));
    }
    // These waits block on writeback. Let the whole permitted batch share
    // a journal flush, even when the CPU budget for import checks is small.
    let workers = slots.len().min(STAGING_BATCH_SIZE);
    {
        // Keep ownership of the original descriptors in the queue until a
        // worker claims one. Spawn failure just leaves more for the caller.
        let work = std::sync::Mutex::new(slots.iter_mut().zip(staged));
        let drain = || loop {
            let Some(((_, slot), (_, file))) = work.lock().expect("staging queue").next() else {
                return;
            };
            *slot = Some(sync(file));
        };
        std::thread::scope(|scope| {
            for _ in 1..workers {
                if std::thread::Builder::new()
                    .spawn_scoped(scope, drain)
                    .is_err()
                {
                    break;
                }
            }
            drain();
        });
    }
    let mut ready = Vec::with_capacity(slots.len());
    for (path, slot) in slots {
        let file = slot
            .expect("staging queue drained")
            .map_err(|error| (path, error))?;
        ready.push((path, file));
    }
    if let Some(error) = stopped {
        return Err(error);
    }
    Ok(ready)
}

/// Only successful renames advance the prefix. A later staging or directory
/// sync error must unwind that entire prefix, even across package boundaries.
fn replace_outputs<'a>(
    outputs: &[(&'a PublicationOutput<'_>, Option<Vec<u8>>)],
    reserved: impl Fn(&Path) -> bool,
    control: &mut impl FnMut(PublicationStep, &Path) -> std::io::Result<()>,
    replaced: &mut usize,
) -> Result<(), (&'a Path, std::io::Error)> {
    let mut limit = STAGING_BATCH_SIZE;
    // Before exposing a public root, make its companions durable, including
    // metadata in another directory. The root itself may have a custom name.
    for group in outputs.chunk_by(|_, (next, _)| !next.public_root) {
        let mut remaining = group;
        while !remaining.is_empty() {
            let mut staged = Vec::with_capacity(remaining.len().min(limit));
            for (output, _) in remaining.iter().take(limit) {
                let path = output.path.as_path();
                std::fs::create_dir_all(path.parent().expect("artifact parent"))
                    .map_err(|error| (path, error))?;
                match fln::StagedReplacement::write(output.bytes, path, &reserved) {
                    Ok(file) => staged.push((path, file)),
                    // EMFILE on Linux and macOS. Drain the open files, then
                    // retry the same output. Even one failure at width one
                    // is terminal, so resource pressure cannot spin here.
                    #[cfg(any(target_os = "linux", target_os = "macos"))]
                    Err(error) if !staged.is_empty() && error.raw_os_error() == Some(24) => {
                        limit = staged.len();
                        break;
                    }
                    Err(error) => return Err((path, error)),
                }
            }
            remaining = &remaining[staged.len()..];
            let ready = sync_staging_batch(staged, control, fln::StagedReplacement::sync)?;
            for (path, file) in ready {
                file.rename().map_err(|error| (path, error))?;
                *replaced += 1;
                control(PublicationStep::Replaced, path).map_err(|error| (path, error))?;
            }
        }
        let mut synced = BTreeSet::new();
        for (output, _) in group {
            let path = output.path.as_path();
            let parent = path.parent().expect("artifact parent");
            if synced.insert(parent) {
                control(PublicationStep::SyncDirectory, path)
                    .and_then(|()| sync_directory(parent))
                    .map_err(|error| (path, error))?;
            }
        }
    }
    Ok(())
}

/// Publish prepared bytes at their exact requested paths. Both Lake's
/// conventional families and Lean's separately named editor output use the
/// same lock ordering, aggregate bounds, old-byte snapshots and rollback.
fn publish_prepared_paths_with(
    requested: &[PublicationOutput<'_>],
    possible_companions: &[(PathBuf, PathBuf)],
    mut control: impl FnMut(PublicationStep, &Path) -> std::io::Result<()>,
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
        // The compiled bytes are authoritative. Comparing the regular file
        // under the lock lets a no-op build preserve timestamps and avoids
        // replacing unchanged siblings during both publication and rollback.
        if previous.as_deref() != Some(output.bytes) {
            outputs.push((output, previous));
        }
    }
    if !outputs.is_empty() {
        // Persist the incomplete-build markers before any rename can survive
        // a crash. A no-op build exposes no new files and needs no barrier.
        for directory in directories.keys() {
            sync_directory(directory).map_err(|error| Failure::io(directory, error))?;
        }
    }
    // A caller can choose even a staging-shaped name or a path beneath it.
    // Path ordering places descendants directly after their common prefix.
    let reserved = |candidate: &Path| {
        use std::ops::Bound::{Included, Unbounded};
        output_paths
            .range::<Path, _>((Included(candidate), Unbounded))
            .next()
            .is_some_and(|path| path.starts_with(candidate))
    };
    // Once replacements begin, an unwind must leave the same incomplete-build
    // marker as a crash. Only completion or a complete rollback releases it.
    for lock in &mut locks {
        lock.release = false;
    }
    let mut replaced = 0;
    if let Err((path, error)) = replace_outputs(&outputs, reserved, &mut control, &mut replaced) {
        let mut rollback = Vec::new();
        for (output, previous) in outputs[..replaced].iter().rev() {
            let prior = &output.path;
            let restored = control(PublicationStep::Restore, prior).and_then(|()| {
                if let Some(bytes) = previous {
                    fln::StagedReplacement::write(bytes, prior, reserved)?
                        .sync()?
                        .rename()?;
                } else if let Err(error) = std::fs::remove_file(prior)
                    && error.kind() != std::io::ErrorKind::NotFound
                {
                    return Err(error);
                }
                sync_directory(prior.parent().expect("artifact parent"))
            });
            if let Err(error) = restored {
                rollback.push(format!("{}: {error}", prior.display()));
            }
        }
        for lock in &mut locks {
            lock.release = rollback.is_empty();
        }
        let mut failure = Failure::io(path, error);
        if !rollback.is_empty() {
            failure.detail.push_str(&format!(
                "; rollback failed: {}; build lock retained at {}",
                rollback.join("; "),
                locks
                    .iter()
                    .map(|lock| lock.path.display().to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
        return Err(failure);
    }
    for lock in &mut locks {
        lock.release = true;
    }
    Ok(requested.iter().map(|output| output.path.clone()).collect())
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

/// A test driver has already resolved its workspace. Transfer that exact
/// graph into the build region so configuration is never evaluated twice.
pub(super) struct BuildRequest {
    budget: SourceBudget,
    directory: PathBuf,
    targets: Vec<String>,
    command: BuildCommand,
    captured: Option<local_dependencies::Sources>,
    session: Option<std::sync::Arc<std::sync::Mutex<source_check::BuildSession>>>,
}

impl BuildRequest {
    pub(super) fn new(
        directory: PathBuf,
        targets: Vec<String>,
        command: BuildCommand,
        budget: SourceBudget,
    ) -> Self {
        Self {
            budget,
            directory,
            targets,
            command,
            captured: None,
            session: None,
        }
    }
}

fn build(
    request: BuildRequest,
    json: bool,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    control: BuildControl<'_>,
) -> Result<MultiplexerOutput, Failure> {
    let cancellation = control.cancellation;
    if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
        return Err(Failure::new(
            "cancelled",
            "module build cancelled before loading configuration",
        ));
    }
    let BuildRequest {
        budget,
        directory,
        targets,
        command,
        captured,
        session,
    } = request;
    let macro_config =
        source_check::build_macro_config().map_err(|(class, detail, authority)| Failure {
            class,
            detail,
            authority,
        })?;
    let sources = match captured {
        Some(sources) => sources,
        None => {
            let root = directory
                .canonicalize()
                .map_err(|error| Failure::io(&directory, error))?;
            let evaluation = Some((jobs, posture));
            let loaded = load_configuration(&root, ConfigurationSelection::Default, evaluation)?;
            local_dependencies::load(&root, loaded, evaluation)?
        }
    };
    let package = sources.package("")?;
    let root = &package.root;
    let config = &package.config;
    let configuration_imports = &sources.configuration_imports;
    let mut inputs = SourceInputs::new(budget);
    let requests = Requests::collect(targets, command, json, &sources, &mut inputs, cancellation)?;
    let targets = &requests.artifacts;
    // A configured default still needs the entire artifact family. An explicit
    // source-only request, by contrast, must never trigger those defaults.
    if targets.is_empty() && (!requests.results.is_empty() || config.default_targets.is_empty()) {
        sources.verify_configurations()?;
        if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
            return Err(Failure::new("cancelled", "source request cancelled"));
        }
        let BuildCommand::Build {
            quiet, allow_empty, ..
        } = command
        else {
            return Ok(MultiplexerOutput::success(requests.render(&[], json)?));
        };
        let mut warnings = control
            .publication
            .publish_with(|| sources.publish_initial_manifest())?;
        let empty = requests.results.is_empty();
        if empty && !allow_empty && !quiet {
            warnings.push_str("warning: no targets specified and no default targets configured\n  Note: This will be an error in a future version of Lake.\n  Hint: This warning (or error) can be suppressed with '--allow-empty'.\n");
        }
        let stdout = if json {
            format!(
                "{{\"schema\":\"fln.lake-build/2\",\"status\":\"success\",\"package\":{},\"facet\":{},\"modules_built\":0,\"artifacts\":[],\"source_targets\":{},\"admission\":null}}\n",
                json_string(&config.name),
                json_string(if empty { "empty" } else { "lean" }),
                requests.results.len()
            )
        } else {
            if !quiet {
                warnings.push_str(if empty {
                    "Nothing to build.\n"
                } else {
                    "Build completed successfully.\n"
                });
            }
            String::new()
        };
        return Ok(MultiplexerOutput {
            stdout,
            stderr: warnings,
            exit_code: 0,
        });
    }
    let plan = plan_modules(
        &sources,
        targets,
        !matches!(command, BuildCommand::Query),
        matches!(
            command,
            BuildCommand::Build {
                lean_only: true,
                ..
            }
        ),
        &mut inputs,
        cancellation,
    )?;
    let parallel = jobs.get() > 1 && session.is_none();
    let headers_captured = inputs.count != 0;
    if parallel && macro_config.is_none() && posture == ImportPosture::ReuseVerified {
        inputs.first_header_jobs = jobs.get();
    }
    let modules = load_sources_with(&plan.entries, &mut inputs, |module| {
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
    let mut executable = required_companions(&plan.ir, &["ir", "ir.sig"], &destinations, &modules)?;
    let libraries = library::prepare(&plan, &modules, &sources, &destinations)?;
    executable.extend(
        libraries
            .keys()
            .filter(|name| modules[*name].module_system)
            .cloned(),
    );
    let mut metadata = required_companions(&plan.ilean, &["ilean"], &destinations, &modules)?;
    metadata.extend(libraries.keys().cloned());
    let records = macro_config
        .is_none()
        .then(|| source_check::ModuleRecords::new(posture, parallel, headers_captured));
    // Move the single checked world into this worker. Only a successfully
    // published build can put a replacement back for the next generation.
    let mut resident = if let Some(slot) = &session {
        let mut state = std::mem::take(
            &mut *slot
                .lock()
                .map_err(|_| Failure::new("internal-fault", "Lake build session was poisoned"))?,
        );
        state.reused = false;
        Some(state)
    } else {
        None
    };
    let Compilation {
        artifacts,
        logical_only,
        elaborated_modules,
        reused_modules,
        cached_modules,
        modules: provenance,
        imports,
        macro_reports,
        ran_commands,
        messages,
    } = fln_parse::extensions::with_command_history(|| {
        compile(
            root,
            CompileFacets {
                budget,
                header_warmup: inputs.header_warmup.take(),
                entries: &plan.entries,
                executable: &executable,
                metadata: &metadata,
                libraries: &libraries,
                lean_only: plan.lean_only,
                cancellation,
                session: resident.as_mut(),
            },
            &modules,
            jobs,
            posture,
            records.as_ref(),
            macro_config.as_ref(),
        )
    })?;
    if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
        return Err(Failure::new(
            "cancelled",
            "module build cancelled before artifact publication",
        ));
    }
    let records_state = if !macro_reports.is_empty() {
        MACRO_RECORDS_UNAVAILABLE
    } else if ran_commands {
        if provenance.iter().any(|row| row.key.is_some()) {
            "partial-source-commands"
        } else {
            "disabled-source-commands"
        }
    } else {
        records
            .as_ref()
            .map_or(MACRO_RECORDS_UNAVAILABLE, |records| records.state())
    };
    let requested = requested_outputs(&plan, &artifacts, &destinations)?;
    let query_output = matches!(command, BuildCommand::Query)
        .then(|| requests.render(&requested, json))
        .transpose()?;
    sources.verify_configurations()?;
    let (paths, warnings) = control.publication.publish_with(|| {
        let warnings = match command {
            BuildCommand::Build { .. } | BuildCommand::LibraryTest => {
                sources.publish_initial_manifest()?
            }
            BuildCommand::Query => String::new(),
        };
        let paths = publish_locations_with(&artifacts, &destinations, |_, _| Ok(()))?;
        Ok((paths, warnings))
    })?;
    let snapshot = record_snapshot(
        root,
        config,
        &sources,
        &plan,
        &modules,
        &artifacts,
        &destinations,
        &provenance,
        posture,
        records_state,
    );
    let session_hit = resident.as_ref().is_some_and(|state| state.reused);
    if let (Some(slot), Some(state)) = (session, resident)
        && let Ok(mut destination) = slot.lock()
    {
        *destination = state;
    }
    if let Some(stdout) = query_output {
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
    if !json && matches!(command, BuildCommand::Build { quiet: true, .. }) {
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
    let facet = if !plan.requests.is_empty()
        && plan.requests.len() == plan.selectors.len()
        && plan
            .requests
            .iter()
            .all(|(_, f)| matches!(f, ModuleFacet::C))
    {
        "c"
    } else if !plan.libraries.is_empty() {
        "leanArts"
    } else if plan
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
                if let Some(output) = messages.get(&row.name) {
                    fields.push_str(&format!(",\"commandOutput\":{}", json_string(output)));
                }
                if let Some(reason) = logical_only.get(&row.name) {
                    fields.push_str(&format!(
                        ",\"embeddedIr\":false,\"embeddedIrReason\":{}",
                        json_string(reason)
                    ));
                } else if artifacts
                    .get(&row.name)
                    .is_some_and(|a| a.companions.is_none())
                {
                    fields.push_str(",\"embeddedIr\":true");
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
                .map(|(entries, report)| {
                    let additional = if entries.len() == 1 {
                        String::new()
                    } else {
                        let names = entries[1..]
                            .iter()
                            .map(|name| json_string(&name.to_display_string()))
                            .collect::<Vec<_>>()
                            .join(",");
                        format!(",\"additionalEntries\":[{names}]")
                    };
                    format!(
                        "{{\"entry\":{}{additional}{}}}",
                        json_string(&entries[0].to_display_string()),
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
        if session_hit {
            snapshot.push_str(",\"reused_build_context\":true");
        }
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
        let mut imports = imports
            .iter()
            .map(|report| format!(" Imports: {}.", source_check::posture_sentence(report)))
            .collect::<String>();
        if session_hit {
            imports.push_str(" Reused the checked build context.");
        }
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
            .map(|(entries, report)| {
                let names = entries
                    .iter()
                    .map(Name::to_display_string)
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(" {names}: {}", report.sentence)
            })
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
        let library = if libraries.is_empty() {
            String::new()
        } else {
            format!(" and {} C files with Lake build metadata", libraries.len())
        };
        const REASONS: usize = 3;
        let mut legacy = logical_only
            .values()
            .take(REASONS)
            .map(|reason| format!(" Logical .olean only, no embedded IR: {reason}."))
            .collect::<String>();
        if let Some(more @ 1..) = logical_only.len().checked_sub(REASONS) {
            legacy.push_str(&format!(" So are {more} more modules."));
        }
        let output: String = provenance
            .iter()
            .filter_map(|row| messages.get(&row.name).map(String::as_str))
            .collect();
        format!(
            "{output}Built {} checked .olean modules{executable}{metadata}{library} for {} ({elaborated_modules} elaborated, {cached_modules} re-admitted from verified records; {reused_modules} module checks reused).{imports}{configuration_imports}{macros}{legacy}{snapshot}\n",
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
            library: family.library.as_ref().map(|outputs| {
                outputs
                    .iter()
                    .map(|bytes| snapshot::digest(bytes))
                    .collect()
            }),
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
        targets: plan.selectors.clone(),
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
    let failure = |error| format!("{}: {error}", path.display());
    #[cfg(unix)]
    if sync_matching_snapshot(&path, text.as_bytes(), std::fs::File::sync_all).map_err(failure)? {
        return Ok(());
    }
    fln::publish_file_atomic(text.as_bytes(), &path).map_err(failure)
}

/// The old snapshot can only save a replacement after complete serialization.
/// A failed comparison takes the ordinary writer. Both syncs remain mandatory.
#[cfg(unix)]
fn sync_matching_snapshot(
    path: &Path,
    bytes: &[u8],
    mut sync: impl FnMut(&std::fs::File) -> std::io::Result<()>,
) -> std::io::Result<bool> {
    use std::os::unix::fs::MetadataExt;

    let directory = path.parent().expect("snapshot directory");
    let Ok(prior) = path.symlink_metadata() else {
        return Ok(false);
    };
    if !prior.is_file()
        || prior.nlink() != 1
        || prior.len() != bytes.len() as u64
        || !directory
            .metadata()
            .is_ok_and(|m| !m.permissions().readonly())
    {
        return Ok(false);
    }
    let same_file = |m: std::fs::Metadata| {
        m.is_file()
            && m.nlink() == 1
            && m.dev() == prior.dev()
            && m.ino() == prior.ino()
            && m.len() == prior.len()
            && (m.ctime(), m.ctime_nsec()) == (prior.ctime(), prior.ctime_nsec())
            && (m.mtime(), m.mtime_nsec()) == (prior.mtime(), prior.mtime_nsec())
    };
    let Ok(mut file) = std::fs::File::options().read(true).write(true).open(path) else {
        return Ok(false);
    };
    if !file.metadata().is_ok_and(same_file) {
        return Ok(false);
    }
    let mut buffer = [0; 8192];
    for chunk in bytes.chunks(buffer.len()) {
        let read = &mut buffer[..chunk.len()];
        if file.read_exact(read).is_err() || read != chunk {
            return Ok(false);
        }
    }
    if !matches!(file.read(&mut buffer[..1]), Ok(0)) {
        return Ok(false);
    }
    sync(&file)?;
    // Other Lake writers publish by rename. Check the name while the inode
    // is still pinned, at the point where our own rename would take effect.
    if !path.symlink_metadata().is_ok_and(same_file) {
        return Ok(false);
    }
    drop(file);
    sync(&std::fs::File::open(directory)?)?;
    Ok(true)
}

/// `jobs` bounds external import checking and library definition compilation.
/// Execution runs inside an owned `asupersync` `ChildRegion`
/// on a stack-calibrated runtime worker so cancellation drains cleanly without
/// publishing artifacts or leaking `.fln-olean-build.lock` (bead `fln-otk7`).
pub(super) fn run(
    request: BuildRequest,
    json: bool,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
) -> MultiplexerOutput {
    let counters = crate::runtime_plane::RegionCounters::new();
    let sink = crate::runtime_plane::RuntimeEventSink::from_env();
    run_in_asupersync_region(request, json, jobs, posture, None, &counters, &sink)
}

/// The caller owns the change notifications. A blank line requests another
/// complete build of the same selection. No background reader or polling.
pub(super) fn run_stdin(
    request: BuildRequest,
    json: bool,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
) -> MultiplexerOutput {
    use std::io::{BufRead, Read};
    let counters = crate::runtime_plane::RegionCounters::new();
    let sink = crate::runtime_plane::RuntimeEventSink::from_env();
    let mut session = (posture == ImportPosture::ReuseVerified)
        .then(|| std::sync::Arc::new(std::sync::Mutex::new(source_check::BuildSession::default())));
    let mut line = Vec::with_capacity(3);
    loop {
        let mut next = BuildRequest::new(
            request.directory.clone(),
            request.targets.clone(),
            request.command,
            request.budget,
        );
        next.session = session.clone();
        let mut output =
            run_in_asupersync_region(next, json, jobs, posture, None, &counters, &sink);
        let status = output.exit_code;
        if status != 0 {
            // Never carry state out of a faulted or incomplete generation.
            session = session.map(|_| Default::default());
            if json {
                std::mem::swap(&mut output.stdout, &mut output.stderr);
            }
        }
        output.exit_code = 0;
        if crate::write_output(output) != std::process::ExitCode::SUCCESS {
            return MultiplexerOutput::failure(String::new(), 1);
        }
        line.clear();
        match std::io::stdin().lock().take(3).read_until(b'\n', &mut line) {
            Ok(0) => return MultiplexerOutput::failure(String::new(), status),
            Ok(_) if matches!(line.as_slice(), b"\n" | b"\r\n") => {}
            Ok(_) => return Failure::input("--watch=stdin expects a blank line").render(json),
            Err(error) => return Failure::new("io", error.to_string()).render(json),
        }
    }
}

/// Run a Lake build inside an owned `asupersync` `ChildRegion`, optionally
/// listening to an external `asupersync::channel::oneshot::Receiver<()>` cancel
/// signal (and reporting region/task/cancellation counters and structured logs).
pub(crate) fn run_in_asupersync_region(
    request: BuildRequest,
    json: bool,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    mut cancel_rx: Option<asupersync::channel::oneshot::Receiver<()>>,
    counters: &crate::runtime_plane::RegionCounters,
    sink: &crate::runtime_plane::RuntimeEventSink,
) -> MultiplexerOutput {
    let command = request.command;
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
    let target_label = if request.targets.is_empty() {
        request.directory.display().to_string()
    } else {
        request.targets.join(",")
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
                request,
                json,
                jobs,
                posture,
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

    #[test]
    fn complete_library_requires_a_private_external_prefix_across_all_targets() {
        let n = |s: &str| Name::from_components([s]);
        let plain = |imports| Module {
            source: Vec::new(),
            imports,
            import_specs: Vec::new(),
            module_system: false,
        };
        let roots = vec![n("X"), n("Y")];
        let mut modules = BTreeMap::from([
            (n("A"), plain(roots.clone())),
            (n("B"), plain(vec![n("X"), n("Y"), n("A")])),
        ]);
        assert!(complete_library_imports(&modules, &roots));
        assert!(!complete_library_imports(&modules, &[]));
        assert!(!complete_library_imports(&BTreeMap::new(), &roots));
        for imports in [
            vec![n("X")],
            vec![n("Y"), n("X")],
            vec![n("X"), n("A"), n("Y")],
            vec![n("X"), n("Y"), n("Z")],
        ] {
            modules.insert(n("Sibling"), plain(imports));
            assert!(!complete_library_imports(&modules, &roots));
        }
        let mut modern = plain(roots.clone());
        modern.module_system = true;
        modules.insert(n("Sibling"), modern);
        assert!(!complete_library_imports(&modules, &roots));
    }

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

    #[cfg(unix)]
    #[test]
    fn matching_snapshot_requires_exact_unaliased_bytes_and_syncs_file_before_parent() {
        use std::os::unix::fs::MetadataExt;

        let directory = Directory::new();
        let path = directory.0.join(snapshot::FILE);
        let mut bytes = vec![b'a'; 8193];
        fln::publish_file_atomic(&bytes, &path).unwrap();
        let inode = path.metadata().unwrap().ino();
        let mut synced = Vec::new();
        let matched = sync_matching_snapshot(&path, &bytes, |file| {
            synced.push(file.metadata()?.ino());
            file.sync_all()
        })
        .unwrap();
        assert!(matched);
        assert_eq!(synced, [inode, directory.0.metadata().unwrap().ino()]);

        let miss = |path: &Path, bytes: &[u8]| {
            assert!(!sync_matching_snapshot(path, bytes, |_| panic!("unexpected sync")).unwrap());
        };
        miss(&path, &bytes[..8192]);
        bytes[8192] = b'b';
        miss(&path, &bytes);
        bytes[8192] = b'a';
        let alias = directory.0.join("alias");
        std::os::unix::fs::symlink(&path, &alias).unwrap();
        miss(&alias, &bytes);
        std::fs::hard_link(&path, directory.0.join("shared")).unwrap();
        miss(&path, &bytes);
    }

    #[cfg(unix)]
    #[test]
    fn matching_snapshot_reports_sync_failures_and_rechecks_the_published_name() {
        let directory = Directory::new();
        let path = directory.0.join(snapshot::FILE);
        fln::publish_file_atomic(b"old", &path).unwrap();
        for fail_directory in [false, true] {
            let error = sync_matching_snapshot(&path, b"old", |file| {
                if file.metadata()?.is_dir() == fail_directory {
                    return Err(std::io::Error::other("snapshot sync failed"));
                }
                file.sync_all()
            })
            .unwrap_err();
            assert_eq!(error.to_string(), "snapshot sync failed");
        }
        let matched = sync_matching_snapshot(&path, b"old", |file| {
            assert!(file.metadata()?.is_file());
            file.sync_all()?;
            fln::publish_file_atomic(b"new", &path)
        })
        .unwrap();
        assert!(!matched);
        assert_eq!(std::fs::read(path).unwrap(), b"new");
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
            library: None,
        }
    }

    fn sidecar(directory: &Path, name: &str) -> PublicationOutput<'static> {
        PublicationOutput {
            root: directory.to_owned(),
            directory: directory.to_owned(),
            path: directory.join(name),
            public_root: false,
            bytes: b"new",
        }
    }

    #[test]
    fn bounded_staging_syncs_each_parent_before_a_custom_named_public_root() {
        let directory = Directory::new();
        let editor = directory.0.join("editor");
        let mut outputs = vec![sidecar(&editor, "metadata")];
        for index in 0..STAGING_BATCH_SIZE {
            outputs.push(sidecar(&directory.0, &format!("part-{index}")));
        }
        let public = sidecar(&directory.0, "custom-name");
        outputs.push(PublicationOutput {
            public_root: true,
            ..public
        });
        let names: Vec<_> = outputs.iter().map(|output| output.path.clone()).collect();
        let mut files = Vec::new();
        let mut renames = Vec::new();
        let mut parents = Vec::<PathBuf>::new();
        let paths = publish_prepared_paths_with(&outputs, &[], |step, path| {
            match step {
                PublicationStep::SyncStaging => files.push(path.to_owned()),
                PublicationStep::Replaced => {
                    if renames.is_empty() {
                        // Every other synced sibling is still staged.
                        let count = std::fs::read_dir(&directory.0)?
                            .chain(std::fs::read_dir(&editor)?)
                            .flatten()
                            .filter(|entry| {
                                entry
                                    .file_name()
                                    .to_string_lossy()
                                    .starts_with(".fln-stage.")
                            })
                            .count();
                        assert!((2..=STAGING_BATCH_SIZE).contains(&files.len()));
                        assert_eq!(count, files.len() - 1);
                    }
                    if path == names.last().unwrap() {
                        assert_eq!(parents, [editor.clone(), directory.0.clone()]);
                    }
                    assert_eq!(std::fs::read(path)?, b"new");
                    renames.push(path.to_owned());
                }
                PublicationStep::SyncDirectory => parents.push(path.parent().unwrap().to_owned()),
                PublicationStep::Restore => panic!("unexpected rollback"),
            }
            Ok(())
        })
        .unwrap_or_else(|error| panic!("{}", error.detail));
        assert_eq!(files, names);
        assert_eq!(renames, names);
        assert_eq!(paths, names);
        assert_eq!(parents, [editor, directory.0.clone(), directory.0.clone()]);
        let repeated = publish_prepared_paths_with(&outputs, &[], |step, path| {
            panic!("unchanged output entered {step:?} at {}", path.display())
        })
        .unwrap_or_else(|error| panic!("{}", error.detail));
        assert_eq!(repeated, names);
    }

    #[test]
    fn full_staging_batch_drains_once_even_when_the_first_and_last_sync_fail() {
        let paths: Vec<_> = (0..STAGING_BATCH_SIZE)
            .map(|i| PathBuf::from(i.to_string()))
            .collect();
        let staged = paths
            .iter()
            .enumerate()
            .map(|(i, path)| (path.as_path(), i))
            .collect();
        let mut controls = Vec::new();
        let calls = [const { AtomicUsize::new(0) }; STAGING_BATCH_SIZE];
        let result = sync_staging_batch(
            staged,
            &mut |step, path| {
                assert_eq!(step, PublicationStep::SyncStaging);
                controls.push(path.to_owned());
                Ok(())
            },
            |i| {
                calls[i].fetch_add(1, Ordering::Relaxed);
                if i == 0 || i + 1 == STAGING_BATCH_SIZE {
                    return Err(std::io::Error::other(format!("sync {i}")));
                }
                Ok(())
            },
        );
        let (path, error) = result.unwrap_err();
        assert_eq!(controls, paths);
        assert!(calls.iter().all(|n| n.load(Ordering::Relaxed) == 1));
        assert_eq!(path, paths[0]);
        assert_eq!(error.to_string(), "sync 0");
    }

    #[test]
    fn staging_drains_only_the_permitted_prefix_and_reports_its_first_sync_error() {
        let directory = Directory::new();
        let paths: Vec<_> = (0..5).map(|i| directory.0.join(i.to_string())).collect();
        let staged: Vec<_> = paths
            .iter()
            .enumerate()
            .map(|(i, path)| {
                let file = fln::StagedReplacement::write(b"new", path, |_| false).unwrap();
                (path.as_path(), (i, file))
            })
            .collect();
        let mut controls = Vec::new();
        let synced = AtomicUsize::new(0);
        let result = sync_staging_batch(
            staged,
            &mut |step, path| {
                assert_eq!(step, PublicationStep::SyncStaging);
                controls.push(path.to_owned());
                if path == paths[3] {
                    return Err(std::io::Error::other("control stopped"));
                }
                Ok(())
            },
            |(i, file)| {
                let file = file.sync()?;
                synced.fetch_or(1 << i, Ordering::Relaxed);
                if i > 0 {
                    return Err(std::io::Error::other(format!("sync {i}")));
                }
                Ok(file)
            },
        );
        let Err((path, error)) = result else {
            panic!("failed batch made available for rename");
        };
        assert_eq!(controls, paths[..4]);
        assert_eq!(synced.load(Ordering::Relaxed), 0b111);
        assert_eq!(path, paths[1]);
        assert_eq!(error.to_string(), "sync 1");
        assert_eq!(std::fs::read_dir(&directory.0).unwrap().count(), 0);
    }

    #[test]
    fn batch_sync_failures_restore_exactly_the_renamed_prefix_in_reverse() {
        for fault in [PublicationStep::SyncStaging, PublicationStep::SyncDirectory] {
            let directory = Directory::new();
            let outputs: Vec<_> = (0..STAGING_BATCH_SIZE + 2)
                .map(|index| sidecar(&directory.0, &format!("part-{index}")))
                .collect();
            std::fs::write(&outputs[0].path, b"old").unwrap();
            let mut renamed = Vec::new();
            let mut restored = Vec::new();
            let error = publish_prepared_paths_with(&outputs, &[], |step, path| {
                if step == fault && !renamed.is_empty() {
                    return Err(std::io::Error::other("injected sync failure"));
                }
                match step {
                    PublicationStep::Replaced => renamed.push(path.to_owned()),
                    PublicationStep::Restore => restored.push(path.to_owned()),
                    _ => {}
                }
                Ok(())
            })
            .unwrap_err();
            assert!(
                error.detail.contains("injected sync failure"),
                "{}",
                error.detail
            );
            assert!(
                !error.detail.contains("rollback failed"),
                "{}",
                error.detail
            );
            if fault == PublicationStep::SyncDirectory {
                assert_eq!(renamed.len(), outputs.len());
            } else {
                assert!((1..=STAGING_BATCH_SIZE).contains(&renamed.len()));
            }
            renamed.reverse();
            assert_eq!(restored, renamed);
            assert_eq!(std::fs::read(&outputs[0].path).unwrap(), b"old");
            assert_eq!(std::fs::read_dir(&directory.0).unwrap().count(), 1);
        }
    }

    #[test]
    fn real_rename_failure_cleans_unpublished_siblings_and_preserves_other_files() {
        let directory = Directory::new();
        let first = sidecar(&directory.0, "first");
        let second = sidecar(&directory.0, "second");
        let third = sidecar(&directory.0, "third");
        let sentinel = fln_rt::region::atomic_staging_path(&first.path);
        std::fs::write(&sentinel, b"user data").unwrap();
        std::fs::write(&first.path, b"old").unwrap();
        let outputs = [first, second, third];
        let error = publish_prepared_paths_with(&outputs, &[], |step, path| {
            if step == PublicationStep::Replaced && path == outputs[0].path {
                assert_eq!(std::fs::read(path)?, b"new");
                std::fs::create_dir(&outputs[1].path)?;
            }
            Ok(())
        })
        .unwrap_err();
        assert_eq!(error.class, "io");
        assert!(error.detail.contains("second"), "{}", error.detail);
        assert!(
            !error.detail.contains("rollback failed"),
            "{}",
            error.detail
        );
        assert!(outputs[1].path.is_dir());
        assert_eq!(std::fs::read(&outputs[0].path).unwrap(), b"old");
        assert_eq!(std::fs::read(sentinel).unwrap(), b"user data");
        assert_eq!(std::fs::read_dir(&directory.0).unwrap().count(), 3);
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
            BuildCommand::Build {
                quiet: false,
                allow_empty: false,
                lean_only: false,
            },
            BuildCommand::Build {
                quiet: true,
                allow_empty: false,
                lean_only: false,
            },
            BuildCommand::Query,
            BuildCommand::LibraryTest,
        ] {
            let error = publication
                .publish_with(|| {
                    publish_locations_with(&artifacts, &destinations, |_, _| {
                        writes += 1;
                        Ok(())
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
                publish_locations_with(&artifacts, &destinations, |_, _| {
                    if !cancellation_attempted {
                        cancellation_attempted = true;
                        assert!(!publication.request_cancel());
                    }
                    Ok(())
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
        let error = publish_with(&directory.0, &directory.0, &artifacts, |step, path| {
            if step != PublicationStep::Replaced {
                return Ok(());
            }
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
                publish_locations_with(&artifacts, &destinations, |step, path| {
                    for root in [&first, &second] {
                        assert!(root.join(".fln-olean-build.lock").is_file());
                    }
                    if step == PublicationStep::Replaced
                        && path == second.join("B.olean")
                        && !failed
                    {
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
        let error = publish_locations_with(&artifacts, &destinations, |_, _| {
            writes += 1;
            Ok(())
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
        let error = publish_locations_with(&artifacts, &destinations, |_, _| {
            writes += 1;
            Ok(())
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
        let error = publish_locations_with(&artifacts, &destinations, |step, path| {
            if step == PublicationStep::Restore && failed && path == first.join("A.olean") {
                return Err(std::io::Error::other("cannot restore first package"));
            }
            if step == PublicationStep::Replaced && !failed && path == second.join("B.olean") {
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
        let next = publish_locations_with(&artifacts, &destinations, |_, _| Ok(())).unwrap_err();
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
        let result = publish_with(&directory.0, &directory.0, &artifacts, |step, path| {
            if step == PublicationStep::Replaced && path == directory.0.join("A.olean") && !failed {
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
        let result = publish_with(&directory.0, &directory.0, &artifacts, |step, path| {
            if step == PublicationStep::Replaced && path == directory.0.join("A.olean") && !failed {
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
        let error = publish_with(&directory.0, &directory.0, &incomplete, |_, _| {
            writes += 1;
            Ok(())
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
                public_root: false,
                bytes: b"new editor",
            },
            PublicationOutput {
                root: directory.0.clone(),
                directory: directory.0.clone(),
                path: public.clone(),
                public_root: true,
                bytes: b"new public",
            },
        ];
        let mut failed = false;
        let error = publish_prepared_paths_with(&outputs, &[], |step, path| {
            for root in [&directory.0, &editor] {
                assert!(root.join(".fln-olean-build.lock").is_file());
            }
            if step == PublicationStep::Replaced && path == public && !failed {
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
        let error = publish_with(&directory.0, &directory.0, &artifacts, |step, path| {
            if path == failed_path {
                if step == PublicationStep::Restore && injected {
                    return Err(std::io::Error::other("injected rollback failure"));
                }
                if step == PublicationStep::Replaced {
                    injected = true;
                    return Err(std::io::Error::other("injected after rename"));
                }
            }
            Ok(())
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
