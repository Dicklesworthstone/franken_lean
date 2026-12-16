//! Local and locked Git package discovery for checked source builds and executables.
//!
//! Package identity follows Lake's reverse, breadth-first requirement order.
//! A root manifest locks the path for every reachable package by name; its paths
//! are relative to that root, including transitive dependencies. Without a root
//! manifest, discovery stays read-only until a build or executable commits
//! the selected graph. Queries and explanations never request that step.
//! Source containment is checked against each owning package.

use super::*;

const MAX_PACKAGES: usize = 64;
const MAX_REQUIREMENTS: usize = 4096;
const MAX_MANIFEST_BYTES: usize = 1024 * 1024;
const MAX_GIT_REFERENCE_BYTES: usize = 4096;
const MAX_GIT_PACKED_REFS_BYTES: usize = 1024 * 1024;
const MAX_GIT_REFERENCE_DEPTH: usize = 16;

/// An already materialized checkout. The root lock remains authoritative; this
/// guard never fetches, checks out, cleans or writes Git metadata.
struct GitCheckout {
    directory: PathBuf,
    package_directory: PathBuf,
    revision: String,
}

impl GitCheckout {
    fn verify(&self) -> Result<(), Failure> {
        // Rewalk canonical paths as well: check_path treats its root as trusted,
        // but a checkout or subdirectory may have been replaced since discovery.
        dependency_root(Path::new(""), &self.directory)?;
        dependency_root(Path::new(""), &self.package_directory)?;
        let actual = checkout_revision(&self.directory)?;
        if actual != self.revision {
            return Err(Failure::unsupported(format!(
                "locked Git checkout {} is at {actual}, expected {}; materialize the locked revision before building",
                self.directory.display(),
                self.revision,
            )));
        }
        Ok(())
    }
}

fn git_hash(text: &str) -> bool {
    matches!(text.len(), 40 | 64) && text.bytes().all(|byte| byte.is_ascii_hexdigit())
}

/// Only ordinary relative Git references are supported. In particular, an
/// untrusted symbolic reference cannot turn a metadata read into a path escape.
fn git_reference(text: &str) -> bool {
    text.starts_with("refs/")
        && !text.contains("..")
        && !text.contains("@{")
        && !text.chars().any(|character| {
            character.is_control()
                || character.is_whitespace()
                || matches!(character, '~' | '^' | ':' | '?' | '*' | '[' | '\\')
        })
        && text.split('/').all(|component| {
            !component.is_empty()
                && !component.starts_with('.')
                && !component.ends_with('.')
                && !component.ends_with(".lock")
        })
}

fn git_metadata(
    directory: &Path,
    relative: &Path,
    max_bytes: usize,
) -> Result<Option<Vec<u8>>, Failure> {
    let path = directory.join(relative);
    check_path(directory, &path, true)?;
    match std::fs::symlink_metadata(&path) {
        Ok(metadata) if !metadata.is_file() => Err(Failure::input(format!(
            "Git metadata is not a regular file: {}",
            path.display(),
        ))),
        Ok(_) => read_bounded(&path, max_bytes, "locked Git metadata")
            .map(Some)
            .map_err(Failure::from),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(Failure::io(&path, error)),
    }
}

fn packed_revision(directory: &Path, reference: &str) -> Result<String, Failure> {
    let bytes = git_metadata(
        directory,
        Path::new("packed-refs"),
        MAX_GIT_PACKED_REFS_BYTES,
    )?
    .ok_or_else(|| {
        Failure::unsupported(format!(
            "locked Git reference {reference} is absent from {}",
            directory.display(),
        ))
    })?;
    let text =
        std::str::from_utf8(&bytes).map_err(|_| Failure::input("Git packed-refs is not UTF-8"))?;
    let mut selected = None;
    for line in text.lines() {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if let Some(peeled) = line.strip_prefix('^') {
            if !git_hash(peeled) {
                return Err(Failure::input("malformed peeled Git reference"));
            }
            continue;
        }
        let mut fields = line.split_whitespace();
        let (Some(revision), Some(name), None) = (fields.next(), fields.next(), fields.next())
        else {
            return Err(Failure::input("malformed Git packed reference"));
        };
        if !git_hash(revision) || !git_reference(name) {
            return Err(Failure::input("malformed Git packed reference"));
        }
        if name == reference && selected.replace(revision.to_owned()).is_some() {
            return Err(Failure::input("duplicate selected Git packed reference"));
        }
    }
    selected.ok_or_else(|| {
        Failure::unsupported(format!(
            "locked Git reference {reference} is absent from {}",
            directory.display(),
        ))
    })
}

/// Resolve HEAD from the ordinary .git directory layout without running Git.
/// Gitfiles, common directories and unfamiliar reference stores remain explicit
/// refusals. Like the pin's getHeadRevision?, this observes a revision identity;
/// source bytes are separately captured and checked by the ordinary build path.
fn checkout_revision(directory: &Path) -> Result<String, Failure> {
    let git = directory.join(".git");
    check_path(directory, &git, true)?;
    match std::fs::symlink_metadata(&git) {
        Ok(metadata) if metadata.is_dir() => {}
        Ok(_) => {
            return Err(Failure::unsupported(format!(
                "locked Git checkout {} requires an ordinary .git directory",
                directory.display(),
            )));
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
            return Err(Failure::unsupported(format!(
                "locked Git checkout is not materialized: {}",
                directory.display(),
            )));
        }
        Err(error) => return Err(Failure::io(&git, error)),
    }
    // A HEAD file by itself is not a repository. These directories are the
    // ordinary Git repository-discovery shape; individual objects are not read.
    for relative in ["objects", "refs"] {
        let path = git.join(relative);
        check_path(&git, &path, true)?;
        match std::fs::symlink_metadata(&path) {
            Ok(metadata) if metadata.is_dir() => {}
            Ok(_) => {
                return Err(Failure::unsupported(format!(
                    "locked Git checkout requires an ordinary {relative} directory",
                )));
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                return Err(Failure::unsupported(format!(
                    "locked Git checkout requires an ordinary {relative} directory",
                )));
            }
            Err(error) => return Err(Failure::io(&path, error)),
        }
    }
    if git_metadata(&git, Path::new("commondir"), MAX_GIT_REFERENCE_BYTES)?.is_some() {
        return Err(Failure::unsupported(
            "locked Git common-directory layouts are not implemented",
        ));
    }
    let mut reference = "HEAD".to_owned();
    let mut visited = BTreeSet::new();
    for _ in 0..MAX_GIT_REFERENCE_DEPTH {
        if !visited.insert(reference.clone()) {
            return Err(Failure::input("cyclic Git symbolic reference"));
        }
        let Some(bytes) = git_metadata(&git, Path::new(&reference), MAX_GIT_REFERENCE_BYTES)?
        else {
            if reference == "HEAD" {
                return Err(Failure::unsupported("locked Git checkout has no HEAD"));
            }
            return packed_revision(&git, &reference);
        };
        let text = std::str::from_utf8(&bytes)
            .map_err(|_| Failure::input("Git reference is not UTF-8"))?
            .trim_end_matches(['\r', '\n']);
        if git_hash(text) {
            return Ok(text.to_owned());
        }
        let Some(next) = text.strip_prefix("ref: ") else {
            return Err(Failure::input("malformed Git reference"));
        };
        if !git_reference(next) {
            return Err(Failure::unsupported(
                "locked Git symbolic reference is outside the supported refs namespace",
            ));
        }
        reference = next.to_owned();
    }
    Err(Failure::new(
        "resource",
        "locked Git symbolic reference depth exceeds 16",
    ))
}

/// Lake uses Name.toString(escape := false) for the checkout directory. Keep
/// quoted components intact while removing only their quotation delimiters.
fn git_package_directory(name: &str) -> Result<String, Failure> {
    if name.len() > MAX_GIT_REFERENCE_BYTES {
        return Err(Failure::new(
            "resource",
            "Git package name exceeds 4096 bytes",
        ));
    }
    let mut rendered = String::new();
    let mut quoted = false;
    for character in name.chars() {
        match character {
            '«' if !quoted => quoted = true,
            '»' if quoted => quoted = false,
            '»' => return Err(Failure::input("malformed quoted Git package name")),
            _ => rendered.push(character),
        }
    }
    if quoted
        || rendered.is_empty()
        || matches!(rendered.as_str(), "." | ".." | "[anonymous]")
        || rendered
            .chars()
            .any(|character| character.is_control() || matches!(character, '/' | '\\' | ':'))
        || !matches!(
            Path::new(&rendered)
                .components()
                .collect::<Vec<_>>()
                .as_slice(),
            [Component::Normal(_)]
        )
    {
        return Err(Failure::unsupported(
            "Git package identity is not a safe single directory name",
        ));
    }
    Ok(rendered)
}

pub(super) struct Sources {
    pub(super) packages: Vec<Package>,
    /// Selected package indices in reverse declaration order, including aliases.
    edges: Vec<Vec<usize>>,
    initial: BTreeMap<String, InitialPackage>,
    pub(super) configuration_imports: Vec<ImportPostureReport>,
    manifest: ManifestSelection,
    git_checkouts: Vec<GitCheckout>,
    /// Files whose absence selected the supported configuration/resolution path.
    metadata_guards: Vec<(PathBuf, &'static str)>,
}

struct ManifestSelection {
    root: PathBuf,
    path: PathBuf,
    // A first build can install a manifest after module owners have borrowed
    // the graph. Snapshot recording must see that exact publication.
    digest: std::sync::OnceLock<String>,
    entries: Option<BTreeMap<String, fln_lake::ManifestPackageEntry>>,
    packages_dir: PathBuf,
}

fn manifest_bytes(root: &Path, path: &Path) -> Result<Option<Vec<u8>>, Failure> {
    check_path(root, path, true)?;
    match std::fs::symlink_metadata(path) {
        Ok(metadata) if !metadata.is_file() => Err(Failure::input(format!(
            "Lake manifest is not a regular file: {}",
            path.display(),
        ))),
        Ok(_) => read_bounded(path, MAX_MANIFEST_BYTES, "Lake manifest")
            .map(Some)
            .map_err(Failure::from),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(Failure::io(path, error)),
    }
}

impl ManifestSelection {
    fn load(root: &Path) -> Result<Self, Failure> {
        let path = root.join("lake-manifest.json");
        let bytes = manifest_bytes(root, &path)?;
        let (digest, entries, packages_dir) = if let Some(bytes) = bytes {
            let text = std::str::from_utf8(&bytes)
                .map_err(|_| Failure::input("lake-manifest.json is not UTF-8"))?;
            let manifest = fln_lake::Manifest::parse_json(text).map_err(|error| {
                let class = match &error {
                    fln_lake::ManifestParseError::Invalid(_) => "input",
                    fln_lake::ManifestParseError::Resource(_) => "resource",
                };
                Failure::new(class, format!("{}: {error}", path.display()))
            })?;
            if manifest.packages.len() > MAX_REQUIREMENTS {
                return Err(Failure::new(
                    "resource",
                    "manifest package count exceeds 4096",
                ));
            }
            // The pin inserts entries in order: the last entry for a name wins.
            // Do not inspect unselected paths or fetch unused remote entries.
            let entries = manifest
                .packages
                .into_iter()
                .map(|entry| (entry.name.clone(), entry))
                .collect();
            (
                Some(snapshot::digest(&bytes)),
                Some(entries),
                manifest
                    .packages_dir
                    .unwrap_or_else(|| PathBuf::from(".lake/packages")),
            )
        } else {
            (None, None, PathBuf::from(".lake/packages"))
        };
        Ok(Self {
            root: root.to_path_buf(),
            path,
            digest: digest.map(Into::into).unwrap_or_default(),
            entries,
            packages_dir,
        })
    }

    fn verify(&self) -> Result<(), Failure> {
        let current = manifest_bytes(&self.root, &self.path)?
            .as_deref()
            .map(snapshot::digest);
        if current.as_ref() != self.digest.get() {
            return Err(Failure::input(format!(
                "Lake manifest changed during the build: {}",
                self.path.display(),
            )));
        }
        Ok(())
    }

    fn resolve_entry(
        &self,
        entry: &fln_lake::ManifestPackageEntry,
        git_checkouts: &mut Vec<GitCheckout>,
    ) -> Result<(PathBuf, ConfigurationSelection), Failure> {
        let directory = match entry.entry_type.as_str() {
            "path" if entry.copy => {
                return Err(Failure::unsupported(format!(
                    "copying path dependency '{}' is unavailable",
                    entry.name
                )));
            }
            "path" => {
                let path = entry.dir.as_deref().ok_or_else(|| {
                    Failure::input(format!(
                        "manifest path dependency '{}' has no directory",
                        entry.name,
                    ))
                })?;
                dependency_root(&self.root, path)?
            }
            "git" => {
                let revision = entry
                    .rev
                    .as_deref()
                    .filter(|revision| git_hash(revision))
                    .ok_or_else(|| {
                        Failure::unsupported(
                            "locked Git dependencies require a full hexadecimal commit revision",
                        )
                    })?;
                let package = git_package_directory(&entry.name)?;
                let checkout = dependency_root(&self.root, &self.packages_dir.join(package))?;
                let directory = if let Some(subdir) = &entry.subdir {
                    let subdir = Path::new(subdir);
                    relative_directory(subdir)?;
                    dependency_root(&checkout, subdir)?
                } else {
                    checkout.clone()
                };
                let guard = GitCheckout {
                    directory: checkout,
                    package_directory: directory.clone(),
                    revision: revision.to_owned(),
                };
                guard.verify()?;
                git_checkouts.push(guard);
                directory
            }
            other => {
                return Err(Failure::unsupported(format!(
                    "manifest dependency '{}' has unsupported source '{other}'",
                    entry.name,
                )));
            }
        };
        let selection = match entry.config_file.as_str() {
            "lakefile.toml" => ConfigurationSelection::Toml,
            "lakefile.lean" => ConfigurationSelection::Lean,
            "lakefile" => ConfigurationSelection::Default,
            file => {
                return Err(Failure::unsupported(format!(
                    "manifest dependency '{}' selects unsupported configuration '{file}'; local locked packages require lakefile.lean or lakefile.toml",
                    entry.name,
                )));
            }
        };
        Ok((directory, selection))
    }
}

struct InitialPackage {
    entry: fln_lake::ManifestPackageEntry,
    child_digest: Option<String>,
}

#[derive(Default)]
struct InitialResolution {
    packages: BTreeMap<String, InitialPackage>,
    // A child lock can select a package required by a different branch.
    // Keep the declaring name so only selected paths are ever expanded.
    inherited: BTreeMap<String, (String, fln_lake::ManifestPackageEntry)>,
}

impl InitialResolution {
    fn directory(&self, name: &str) -> Result<&Path, Failure> {
        self.packages
            .get(name)
            .and_then(|p| p.entry.dir.as_deref())
            .ok_or_else(|| Failure::input(format!("missing local package directory for '{name}'")))
    }

    fn select(
        &mut self,
        owner: Option<&str>,
        identity: &str,
        requirement: &fln_lake::LakeRequire,
    ) -> Result<fln_lake::ManifestPackageEntry, Failure> {
        // All direct requirements take precedence over child manifests.
        if owner.is_some()
            && let Some((declaring, mut entry)) = self.inherited.remove(identity)
        {
            if entry
                .manifest_file
                .as_deref()
                .is_some_and(|p| p != Path::new("lake-manifest.json"))
            {
                return Err(Failure::unsupported(format!(
                    "dependency {identity} has a custom manifest selector",
                )));
            }
            if entry.entry_type != "path" {
                return Err(Failure::unsupported(
                    "a first load cannot fetch Git dependencies",
                ));
            }
            if let Some(path) = &mut entry.dir {
                *path = self.directory(&declaring)?.join(&*path);
            }
            entry.inherited = true;
            return Ok(entry);
        }
        let path = requirement.path.as_deref().ok_or_else(|| {
            Failure::unsupported(
                "Git dependencies require a root lake-manifest.json and an existing checkout at its locked revision",
            )
        })?;
        let parent = owner
            .map(|name| self.directory(name))
            .transpose()?
            .unwrap_or(Path::new(""));
        Ok(fln_lake::local_update_entry(
            identity.to_owned(),
            parent.join(path),
            owner.is_some(),
        ))
    }

    fn record(
        &mut self,
        directory: &Path,
        mut entry: fln_lake::ManifestPackageEntry,
        format: fln_lake::LakeConfigFormat,
    ) -> Result<(), Failure> {
        let path = directory.join("lake-manifest.json");
        let bytes = manifest_bytes(directory, &path)?;
        if let Some(bytes) = &bytes {
            let text = std::str::from_utf8(bytes)
                .map_err(|_| Failure::unsupported(format!("{} is not UTF-8", path.display())))?;
            let child = fln_lake::Manifest::parse_json(text).map_err(|error| {
                let class = match &error {
                    fln_lake::ManifestParseError::Invalid(_) => "unsupported",
                    fln_lake::ManifestParseError::Resource(_) => "resource",
                };
                Failure::new(class, format!("{}: {error}", path.display()))
            })?;
            for package in child.packages {
                self.inherited
                    .entry(package.name.clone())
                    .or_insert_with(|| (entry.name.clone(), package));
                if self.inherited.len() > MAX_REQUIREMENTS {
                    return Err(Failure::new(
                        "resource",
                        "inherited manifest package count exceeds 4096",
                    ));
                }
            }
        }
        entry.config_file = match format {
            fln_lake::LakeConfigFormat::Lean => "lakefile.lean",
            fln_lake::LakeConfigFormat::Toml => "lakefile.toml",
        }
        .to_owned();
        entry.manifest_file = Some(PathBuf::from("lake-manifest.json"));
        self.packages.insert(
            entry.name.clone(),
            InitialPackage {
                entry,
                child_digest: bytes.as_deref().map(snapshot::digest),
            },
        );
        Ok(())
    }
}

pub(super) struct Package {
    /// Lake assigns a dependency the name of the selecting requirement, which
    /// may differ from the name in that dependency's own configuration.
    pub(super) identity: String,
    pub(super) root: PathBuf,
    pub(super) config: LakeConfig,
    /// Exact input captured before parsing or checked evaluation.
    configuration: (PathBuf, String),
    default_toml: bool,
    libraries: Vec<Library>,
}

impl Package {
    fn executable_path(&self, module: &Name) -> Result<Option<PathBuf>, Failure> {
        for target in self.config.targets.iter().rev() {
            if target.kind != TargetKind::Executable {
                continue;
            }
            let [root] = target.roots.as_slice() else {
                return Err(Failure::input(
                    "an executable must have exactly one root module",
                ));
            };
            if name(root)? == *module {
                let directory = target.src_dir.as_deref().unwrap_or(Path::new("."));
                relative_directory(directory)?;
                return Ok(Some(
                    self.root
                        .join(&self.config.src_dir)
                        .join(directory)
                        .join(source_import_relative_path(module)?),
                ));
            }
        }
        Ok(None)
    }

    pub(super) fn target_path(&self, module: &Name) -> Result<Option<PathBuf>, Failure> {
        match self.executable_path(module)? {
            Some(path) => Ok(Some(path)),
            None => source_path(module, &self.libraries),
        }
    }
}

impl Sources {
    /// Lock the graph already selected by discovery, without reevaluating
    /// Lean configurations or granting an implicit update permission to fetch.
    pub(super) fn publish_initial_manifest(&self) -> Result<String, Failure> {
        if self.manifest.digest.get().is_some() {
            return Ok(String::new());
        }
        let mut manifest = fln_lake::Manifest::new(&self.packages[0].config.name);
        let mut seen = std::collections::BTreeSet::new();
        let mut warnings = String::new();
        let mut bytes = 0usize;
        for (owner, edges) in self.edges.iter().enumerate() {
            for &index in edges {
                // Direct declarations are materialized in order, even for
                // repeated names. A transitive diamond visits its winner once.
                if !seen.insert(index) && owner != 0 {
                    continue;
                }
                let package = &self.packages[index];
                let selected = self
                    .initial
                    .get(&package.identity)
                    .ok_or_else(|| Failure::input("missing initial package selection"))?;
                let relative = selected
                    .entry
                    .dir
                    .as_deref()
                    .ok_or_else(|| Failure::input("missing initial package path"))?;
                if dependency_root(&self.manifest.root, relative)? != package.root {
                    return Err(Failure::input(
                        "local package selection changed during resolution",
                    ));
                }
                bytes = bytes
                    .saturating_add(relative.as_os_str().len())
                    .saturating_add(package.identity.len());
                if bytes > MAX_MANIFEST_BYTES {
                    return Err(Failure::new("resource", "local manifest exceeds 1 MiB"));
                }
                manifest.packages.push(selected.entry.clone());
                if selected.child_digest.is_some() {
                    continue;
                }
                let name = package.identity.replace(['«', '»'], "");
                warnings.push_str(&format!(
                    "warning: {name}: ignoring missing manifest:\n  {}\n",
                    package.root.join("lake-manifest.json").display(),
                ));
            }
        }
        self.verify_configurations()?;
        let content = manifest
            .create_in_dir(&self.manifest.root)
            .map_err(|error| Failure::io(&self.manifest.path, error))?;
        self.manifest
            .digest
            .set(snapshot::digest(content.as_bytes()))
            .map_err(|_| Failure::input("Lake manifest already initialized"))?;
        self.manifest.verify()?;
        Ok(warnings)
    }

    /// Lake identifies `lake lean FILE` from the actual source path, including
    /// configured library directories and the exact roots of executables.
    /// Files outside these declarations remain external source inputs; their
    /// imports still resolve only through declared workspace libraries.
    pub(super) fn source_file(
        &self,
        path: &Path,
    ) -> Result<Option<(Name, SourceLocation)>, Failure> {
        for package in &self.packages {
            for library in package.libraries.iter().rev() {
                let Ok(relative) = path.strip_prefix(&library.directory) else {
                    continue;
                };
                if relative.extension().and_then(|part| part.to_str()) != Some("lean") {
                    continue;
                }
                let without_extension = relative.with_extension("");
                let components = without_extension
                    .components()
                    .map(|component| match component {
                        Component::Normal(value) => value
                            .to_str()
                            .ok_or_else(|| Failure::input("source module path is not UTF-8")),
                        _ => Err(Failure::input("source module path is not normalized")),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let module = Name::from_components(components);
                if !library.contains(&module) {
                    continue;
                }
                if let Some(candidate) = source_path(&module, std::slice::from_ref(library))?
                    && candidate == path
                {
                    return Ok(Some((
                        module,
                        SourceLocation {
                            package: package.root.clone(),
                            path: candidate,
                        },
                    )));
                }
            }
            for executable in package.config.targets.iter().rev() {
                if executable.kind != TargetKind::Executable {
                    continue;
                }
                let [root] = executable.roots.as_slice() else {
                    return Err(Failure::input(
                        "an executable must have exactly one root module",
                    ));
                };
                let module = name(root)?;
                if let Some(candidate) = package.executable_path(&module)?
                    && candidate == path
                {
                    return Ok(Some((
                        module,
                        SourceLocation {
                            package: package.root.clone(),
                            path: candidate,
                        },
                    )));
                }
            }
        }
        Ok(None)
    }

    /// Package selectors are Lake names, never filesystem paths. An empty
    /// selector denotes the invocation's root package (`/+Module:olean`).
    pub(super) fn package(&self, selector: &str) -> Result<&Package, Failure> {
        if selector.is_empty() {
            return self
                .packages
                .first()
                .ok_or_else(|| Failure::new("internal-fault", "workspace has no root package"));
        }
        let identity = fln_lake::canonical_package_name(selector);
        self.packages
            .iter()
            .find(|package| package.identity == identity)
            .ok_or_else(|| Failure::input(format!("unknown package `{selector}`")))
    }

    /// Match `Workspace.findLeanExe?` and `parseExeTargetSpec`: an unqualified
    /// executable is found in workspace package order; a qualifier restricts
    /// the lookup to exactly the named package.
    pub(super) fn executable(
        &self,
        selector: &str,
    ) -> Result<(&Package, &fln_lake::LakeTarget), Failure> {
        let find = |package: &Package, target: &str| {
            let target = fln_lake::canonical_package_name(target);
            package.config.targets.iter().position(|candidate| {
                candidate.kind == TargetKind::Executable
                    && fln_lake::canonical_package_name(&candidate.name) == target
            })
        };
        let selected = if let Some((package, target)) = selector.split_once('/') {
            if target.contains('/') {
                return Err(Failure::input(format!(
                    "invalid executable target `{selector}`: more than one package separator",
                )));
            }
            let package = self.package(package.strip_prefix('@').unwrap_or(package))?;
            find(package, target).map(|index| (package, &package.config.targets[index]))
        } else {
            self.packages.iter().find_map(|package| {
                find(package, selector).map(|index| (package, &package.config.targets[index]))
            })
        };
        selected.ok_or_else(|| Failure::input(format!("unknown executable `{selector}`")))
    }

    /// Unlike `lake exe`, unqualified drivers belong only to the root package.
    /// Both components use the pin's String.toName rules, with no `@` or empty
    /// root-package selector shorthand (Lake/CLI/Actions.lean:resolveDriver).
    pub(super) fn driver(
        &self,
        kind: DriverKind,
        selector: &str,
        has_arguments: bool,
    ) -> Result<(&Package, &fln_lake::LakeTarget), Failure> {
        let root = self.package("")?;
        let label = kind.label();
        if selector.is_empty() {
            return Err(Failure::input(format!(
                "{}: no {label} driver configured",
                root.config.name,
            )));
        }
        let (package, target) = if let Some((owner, target)) = selector.split_once('/') {
            if target.contains('/') {
                return Err(Failure::input(format!(
                    "{}: invalid {label} driver '{selector}' (too many '/')",
                    root.config.name,
                )));
            }
            let identity = fln_lake::canonical_driver_name(owner);
            let package = self
                .packages
                .iter()
                .find(|package| identity.as_ref() == Some(&package.identity))
                .ok_or_else(|| {
                    Failure::input(format!(
                        "{}: unknown {label} driver package '{owner}'",
                        root.config.name,
                    ))
                })?;
            (package, target)
        } else {
            (root, selector)
        };
        let identity = fln_lake::canonical_driver_name(target);
        if let Some(executable) = package.config.targets.iter().find(|candidate| {
            identity.as_ref() == Some(&fln_lake::canonical_package_name(&candidate.name))
                && candidate.kind == TargetKind::Executable
        }) {
            return Ok((package, executable));
        }
        if matches!(kind, DriverKind::Test)
            && package.config.targets.iter().any(|candidate| {
                identity.as_ref() == Some(&fln_lake::canonical_package_name(&candidate.name))
                    && candidate.kind == TargetKind::Library
            })
        {
            return Err(if has_arguments {
                Failure::input(format!(
                    "{}: arguments cannot be passed to a library test driver",
                    package.config.name,
                ))
            } else {
                Failure::unsupported(
                    "library test drivers require default library build facets, which are unavailable",
                )
            });
        }
        Err(Failure::input(format!(
            "{}: invalid {label} driver: unknown {} '{target}'",
            package.config.name,
            if matches!(kind, DriverKind::Test) {
                "script, executable, or library"
            } else {
                "script or executable"
            },
        )))
    }

    /// These paths describe discovered inputs; a snapshot reader must resolve
    /// the current package graph again before opening any configuration file.
    pub(super) fn configuration_rows(&self, invocation_root: &Path) -> Vec<snapshot::ConfigRow> {
        self.packages
            .iter()
            .map(|package| (&package.configuration.0, &package.configuration.1))
            .chain(
                self.manifest
                    .digest
                    .get()
                    .map(|digest| (&self.manifest.path, digest)),
            )
            .map(|(path, digest)| {
                (
                    path.strip_prefix(invocation_root)
                        .unwrap_or(path)
                        .display()
                        .to_string(),
                    digest.clone(),
                )
            })
            .collect::<BTreeMap<_, _>>()
            .into_iter()
            .map(|(path, digest)| snapshot::ConfigRow { path, digest })
            .collect()
    }

    /// A successful build must not describe a package graph whose inputs
    /// changed while source modules were being checked and published.
    pub(super) fn verify_configurations(&self) -> Result<(), Failure> {
        self.manifest.verify()?;
        for checkout in &self.git_checkouts {
            checkout.verify()?;
        }
        for (root, relative) in &self.metadata_guards {
            absent_metadata(root, relative)?;
        }
        for package in &self.packages {
            let (path, expected) = &package.configuration;
            if self.manifest.digest.get().is_none()
                && let Some(selected) = self.initial.get(&package.identity)
            {
                let child = package.root.join("lake-manifest.json");
                if manifest_bytes(&package.root, &child)?
                    .as_deref()
                    .map(snapshot::digest)
                    != selected.child_digest
                {
                    return Err(Failure::input(format!(
                        "Lake manifest changed during the build: {}",
                        child.display()
                    )));
                }
            }
            if package.default_toml {
                let lean = package.root.join("lakefile.lean");
                check_path(&package.root, &lean, true)?;
                if lean
                    .try_exists()
                    .map_err(|error| Failure::io(&lean, error))?
                {
                    return Err(Failure::input(format!(
                        "Lake configuration selection changed during the build: {}",
                        lean.display(),
                    )));
                }
            }
            check_path(&package.root, path, false)?;
            let bytes = read_bounded(path, 64 * 1024, "Lake configuration")?;
            if snapshot::digest(&bytes) != *expected {
                return Err(Failure::input(format!(
                    "Lake configuration changed during the build: {}",
                    path.display(),
                )));
            }
        }
        Ok(())
    }

    /// Keep the exact selected configuration as the module's owner. Different
    /// package identities may share a directory while selecting different
    /// configuration files, source libraries and build directories.
    pub(super) fn resolve_package(
        &self,
        module: &Name,
    ) -> Result<Option<(&Package, PathBuf)>, Failure> {
        self.resolve_package_with(module, false)
    }

    /// Explicit module facets use Lake's `findTargetModule?`: an executable's
    /// exact root is buildable even when no library makes it importable.
    pub(super) fn resolve_target_package(
        &self,
        module: &Name,
    ) -> Result<Option<(&Package, PathBuf)>, Failure> {
        self.resolve_package_with(module, true)
    }

    fn resolve_package_with(
        &self,
        module: &Name,
        include_executables: bool,
    ) -> Result<Option<(&Package, PathBuf)>, Failure> {
        let mut found: Option<(&Package, PathBuf)> = None;
        for package in &self.packages {
            let path = if include_executables {
                package.executable_path(module)?
            } else {
                None
            };
            // Workspace target lookup is ordered by package: a later
            // executable must not override an earlier library or executable.
            if let Some(path) = path {
                if found.is_none() {
                    return Ok(Some((package, path)));
                }
                continue;
            }
            let Some(path) = source_path(module, &package.libraries)? else {
                continue;
            };
            if found.as_ref().is_some_and(|(previous, previous_path)| {
                previous_path != &path || previous.root != package.root
            }) {
                return Err(Failure::unsupported(format!(
                    "module `{}` belongs to multiple local packages",
                    module.to_display_string(),
                )));
            }
            // Lake's Workspace.findModule? selects the first package. Identical
            // source aliases must retain that owner's configuration as well.
            if found.is_none() {
                found = Some((package, path));
            }
        }
        Ok(found)
    }

    pub(super) fn resolve(&self, module: &Name) -> Result<Option<SourceLocation>, Failure> {
        Ok(self
            .resolve_package(module)?
            .map(|(package, path)| SourceLocation {
                package: package.root.clone(),
                path,
            }))
    }

    /// Resolve a node in a build without making unselected executable roots
    /// available to its dependencies.
    pub(super) fn resolve_build_package<'a>(
        &'a self,
        module: &Name,
        owners: &ModuleOwners<'a>,
    ) -> Result<Option<(&'a Package, PathBuf)>, Failure> {
        if let Some(package) = owners.get(module) {
            Ok(package.target_path(module)?.map(|path| (*package, path)))
        } else {
            self.resolve_package(module)
        }
    }

    pub(super) fn resolve_build(
        &self,
        module: &Name,
        owners: &ModuleOwners<'_>,
    ) -> Result<Option<SourceLocation>, Failure> {
        Ok(self
            .resolve_build_package(module, owners)?
            .map(|(package, path)| SourceLocation {
                package: package.root.clone(),
                path,
            }))
    }

    /// A name-keyed build cannot substitute an explicit target's source or
    /// configuration for the distinct library module an import would select.
    pub(super) fn validate_entry_imports(
        &self,
        owners: &ModuleOwners<'_>,
        modules: &BTreeMap<Name, Module>,
    ) -> Result<(), Failure> {
        for module in modules.values() {
            for imported in &module.imports {
                let Some(target_owner) = owners.get(imported) else {
                    continue;
                };
                let Some(target_path) = target_owner.target_path(imported)? else {
                    return Err(Failure::new(
                        "internal-fault",
                        "build target lost its owner",
                    ));
                };
                let Some((owner, path)) = self.resolve_package(imported)? else {
                    return Err(Failure::input(format!(
                        "executable module `{}` is not an importable lean_lib module",
                        imported.to_display_string(),
                    )));
                };
                if owner.root != target_owner.root
                    || owner.configuration != target_owner.configuration
                    || path != target_path
                {
                    return Err(Failure::unsupported(format!(
                        "module `{}` has different build-target and library-import sources or configurations",
                        imported.to_display_string(),
                    )));
                }
            }
        }
        Ok(())
    }

    pub(super) fn destinations<'a>(
        &self,
        modules: impl IntoIterator<Item = &'a Name>,
        owners: &ModuleOwners<'_>,
    ) -> Result<BTreeMap<Name, (PathBuf, PathBuf)>, Failure> {
        modules
            .into_iter()
            .map(|name| {
                let (package, _) = self.resolve_build_package(name, owners)?.ok_or_else(|| {
                    Failure::new("internal-fault", "built module has no source owner")
                })?;
                Ok((
                    name.clone(),
                    (
                        package.root.clone(),
                        package
                            .root
                            .join(&package.config.build_dir)
                            .join("lib/lean"),
                    ),
                ))
            })
            .collect()
    }
}

fn absent_metadata(root: &Path, relative: &str) -> Result<(), Failure> {
    let path = root.join(relative);
    check_path(root, &path, true)?;
    match std::fs::symlink_metadata(&path) {
        Ok(_) => Err(Failure::unsupported(format!(
            "local-path dependency resolution does not yet support {}",
            path.display(),
        ))),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(error) => Err(Failure::io(&path, error)),
    }
}

fn guard_metadata(
    root: &Path,
    relatives: &[&'static str],
    guards: &mut Vec<(PathBuf, &'static str)>,
) -> Result<(), Failure> {
    for relative in relatives {
        absent_metadata(root, relative)?;
        guards.push((root.to_path_buf(), *relative));
    }
    Ok(())
}

/// Walk the explicitly selected dependency path before canonicalization, so a
/// symlink followed by `..` cannot evade the ordinary package path checks.
fn dependency_root(owner: &Path, path: &Path) -> Result<PathBuf, Failure> {
    if path.components().count() > 128 {
        return Err(Failure::new(
            "resource",
            "local dependency path exceeds 128 components",
        ));
    }
    let mut cursor = owner.to_path_buf();
    for component in path.components() {
        match component {
            Component::Prefix(_) => {
                return Err(Failure::unsupported(
                    "local dependency path has an unsupported platform prefix",
                ));
            }
            Component::RootDir => cursor = PathBuf::from(component.as_os_str()),
            Component::CurDir => continue,
            Component::ParentDir => {
                cursor.pop();
            }
            Component::Normal(part) => cursor.push(part),
        }
        let metadata =
            std::fs::symlink_metadata(&cursor).map_err(|error| Failure::io(&cursor, error))?;
        if metadata.file_type().is_symlink() {
            return Err(Failure::input(format!(
                "refusing symlink {}",
                cursor.display(),
            )));
        }
        if !metadata.is_dir() {
            return Err(Failure::input(format!(
                "local dependency is not a directory: {}",
                cursor.display(),
            )));
        }
    }
    cursor
        .canonicalize()
        .map_err(|error| Failure::io(&cursor, error))
}

pub(super) fn load(
    root: &Path,
    configuration: Configuration,
    evaluation: ConfigurationEvaluation,
) -> Result<Sources, Failure> {
    let manifest = ManifestSelection::load(root)?;
    let mut initial = InitialResolution::default();
    let mut metadata_guards = Vec::new();
    let mut git_checkouts = Vec::new();
    let config = &configuration.config;
    let identity = fln_lake::canonical_package_name(&config.name);
    let mut selected = BTreeMap::from([(identity.clone(), 0)]);
    let mut edges = vec![Vec::new()];
    let mut requirements = 0usize;
    if !config.requires.is_empty() {
        guard_metadata(
            root,
            &[".lake/package-overrides.json"],
            &mut metadata_guards,
        )?;
    }
    let mut packages = vec![(identity, root.to_path_buf(), configuration)];
    let mut next = 0;
    while next < packages.len() {
        let declared = packages[next].2.config.requires.clone();
        requirements = requirements
            .checked_add(declared.len())
            .filter(|count| *count <= MAX_REQUIREMENTS)
            .ok_or_else(|| Failure::new("resource", "local requirement count exceeds 4096"))?;
        // Pinned Lake resolves all direct requirements in reverse order before
        // visiting children. An already selected name wins across diamonds and
        // duplicate declarations, regardless of a later path. Package cycles
        // are checked once these selected identities have been resolved.
        for requirement in declared.iter().rev() {
            let identity = fln_lake::canonical_package_name(&requirement.name);
            if let Some(index) = selected.get(&identity) {
                edges[next].push(*index);
                continue;
            }
            if packages.len() >= MAX_PACKAGES {
                return Err(Failure::new("resource", "local package count exceeds 64"));
            }
            let entry = if let Some(entries) = &manifest.entries {
                entries.get(&identity).ok_or_else(|| {
                    Failure::input(format!(
                        "dependency '{}' of '{}' is not in lake-manifest.json; use lake update to generate a complete manifest",
                        requirement.name,
                        packages[next].1.display(),
                    ))
                })?.clone()
            } else {
                let owner = (next != 0).then_some(packages[next].0.as_str());
                initial.select(owner, &identity, requirement)?
            };
            let (directory, selection) = manifest.resolve_entry(&entry, &mut git_checkouts)?;
            if manifest.entries.is_none() {
                guard_metadata(
                    &directory,
                    &[".lake/package-overrides.json"],
                    &mut metadata_guards,
                )?;
            }
            let configuration = load_configuration(&directory, selection, evaluation)?;
            if manifest.entries.is_none() {
                initial.record(&directory, entry, configuration.config.format)?;
            }
            // Lake's loader uses the requirement name as package identity;
            // the dependency's own name field does not override that selection.
            let index = packages.len();
            selected.insert(identity.clone(), index);
            packages.push((identity, directory, configuration));
            edges.push(Vec::new());
            edges[next].push(index);
        }
        next += 1;
    }
    // Lake's configuration resolver can represent a package cycle, but an
    // executable's transDeps build refuses it. Do not run a program that the
    // corresponding native executable target cannot build.
    fn cyclic(index: usize, edges: &[Vec<usize>], state: &mut [u8]) -> bool {
        if state[index] != 0 {
            return state[index] == 1;
        }
        state[index] = 1;
        if edges[index].iter().any(|next| cyclic(*next, edges, state)) {
            return true;
        }
        state[index] = 2;
        false
    }
    if cyclic(0, &edges, &mut vec![0; packages.len()]) {
        return Err(Failure::input("local package dependency cycle"));
    }
    let mut configuration_imports = Vec::new();
    let packages = packages
        .into_iter()
        .map(|(identity, root, loaded)| {
            let Configuration {
                config,
                input: configuration,
                default_toml,
                imports,
            } = loaded;
            configuration_imports.extend(imports);
            let libraries = library_sources(&root, &config)?;
            Ok(Package {
                identity,
                root,
                config,
                configuration,
                default_toml,
                libraries,
            })
        })
        .collect::<Result<_, Failure>>()?;
    let sources = Sources {
        packages,
        edges,
        initial: initial.packages,
        configuration_imports,
        manifest,
        git_checkouts,
        metadata_guards,
    };
    sources.verify_configurations()?;
    Ok(sources)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_lake::{LakeConfigFormat, LakeTarget};

    fn package(format: LakeConfigFormat, root_module: &str) -> Package {
        // These are already loaded configuration values. The regression is in
        // source ownership and destination selection, not import admission.
        let (name, filename, build_dir) = match format {
            LakeConfigFormat::Lean => ("leanPart", "lakefile.lean", "lean-out"),
            LakeConfigFormat::Toml => ("tomlPart", "lakefile.toml", "toml-out"),
        };
        let root = PathBuf::from("/workspace/shared");
        let config = LakeConfig {
            name: name.to_owned(),
            default_targets: Vec::new(),
            test_driver: String::new(),
            test_driver_args: Vec::new(),
            lint_driver: String::new(),
            lint_driver_args: Vec::new(),
            lean_toolchain: None,
            src_dir: PathBuf::from("src"),
            build_dir: PathBuf::from(build_dir),
            requires: Vec::new(),
            targets: vec![LakeTarget {
                name: root_module.to_owned(),
                kind: TargetKind::Library,
                roots: vec![root_module.to_owned()],
                globs: None,
                src_dir: None,
            }],
            format,
        };
        let libraries = library_sources(&root, &config)
            .unwrap_or_else(|error| panic!("{}: {}", error.class, error.detail));
        Package {
            identity: fln_lake::canonical_package_name(&config.name),
            configuration: (root.join(filename), filename.to_owned()),
            root,
            config,
            default_toml: false,
            libraries,
        }
    }

    fn sources(packages: Vec<Package>) -> Sources {
        Sources {
            packages,
            edges: Vec::new(),
            initial: BTreeMap::new(),
            configuration_imports: Vec::new(),
            manifest: ManifestSelection {
                root: PathBuf::from("/workspace/root"),
                path: PathBuf::from("/workspace/root/lake-manifest.json"),
                digest: std::sync::OnceLock::new(),
                entries: None,
                packages_dir: PathBuf::from(".lake/packages"),
            },
            git_checkouts: Vec::new(),
            metadata_guards: Vec::new(),
        }
    }

    #[test]
    fn executable_selectors_keep_assigned_names_and_workspace_precedence() {
        let mut root = package(LakeConfigFormat::Toml, "RootMain");
        root.identity = "root".to_owned();
        root.config.targets[0].name = "root-tool".to_owned();
        root.config.targets[0].kind = TargetKind::Executable;
        let mut right = package(LakeConfigFormat::Toml, "RightMain");
        right.identity = "right".to_owned();
        right.config.targets[0].name = "tool-name".to_owned();
        right.config.targets[0].kind = TargetKind::Executable;
        let mut left = package(LakeConfigFormat::Lean, "LeftMain");
        left.identity = "left".to_owned();
        left.config.targets[0].name = "tool-name".to_owned();
        left.config.targets[0].kind = TargetKind::Executable;
        let selected = sources(vec![root, right, left]);
        for (selector, owner, module) in [
            ("tool-name", "right", "RightMain"),
            ("@left/tool-name", "left", "LeftMain"),
            ("right/«tool-name»", "right", "RightMain"),
            ("@/root-tool", "root", "RootMain"),
            ("/root-tool", "root", "RootMain"),
            ("root-tool", "root", "RootMain"),
        ] {
            let (package, target) = selected
                .executable(selector)
                .unwrap_or_else(|error| panic!("{selector}: {}", error.detail));
            assert_eq!(package.identity, owner);
            assert_eq!(target.roots, [module]);
        }
        for selector in [
            "root/tool-name",
            "@tomlPart/tool-name",
            "@missing/tool-name",
        ] {
            assert!(selected.executable(selector).is_err(), "{selector}");
        }
        assert!(selected.executable("@left/nested/tool-name").is_err());
    }

    #[test]
    fn driver_selectors_use_root_scope_and_strict_name_components() {
        let mut root = package(LakeConfigFormat::Toml, "RootMain");
        root.identity = "root".to_owned();
        root.config.targets[0].name = "runner".to_owned();
        root.config.targets[0].kind = TargetKind::Executable;
        let mut dependency = package(LakeConfigFormat::Toml, "ToolMain");
        dependency.identity = "tools".to_owned();
        dependency.config.targets[0].name = "tool-name".to_owned();
        dependency.config.targets[0].kind = TargetKind::Executable;
        let selected = sources(vec![root, dependency]);
        for kind in [DriverKind::Test, DriverKind::Lint] {
            for (selector, owner, module) in [
                ("runner", "root", "RootMain"),
                ("root/runner", "root", "RootMain"),
                ("tools/«tool-name»", "tools", "ToolMain"),
            ] {
                let (package, target) = selected
                    .driver(kind, selector, false)
                    .unwrap_or_else(|error| panic!("{selector}: {}", error.detail));
                assert_eq!(package.identity, owner);
                assert_eq!(target.roots, [module]);
            }
            for selector in [
                "«tool-name»",
                "tools/tool-name",
                "tomlPart/«tool-name»",
                "@tools/«tool-name»",
                "/runner",
                "root/runner/more",
                "tools/",
            ] {
                assert!(
                    selected.driver(kind, selector, false).is_err(),
                    "{selector}"
                );
            }
        }
    }

    #[test]
    fn configurations_in_one_directory_keep_their_own_artifact_destinations() {
        for reverse in [false, true] {
            let mut packages = vec![
                package(LakeConfigFormat::Lean, "LeanPart"),
                package(LakeConfigFormat::Toml, "TomlPart"),
            ];
            if reverse {
                packages.reverse();
            }
            let sources = sources(packages);
            let destinations = sources
                .destinations(
                    &[
                        Name::from_components(["LeanPart", "Child"]),
                        Name::from_components(["TomlPart", "Child"]),
                    ],
                    &BTreeMap::new(),
                )
                .unwrap_or_else(|error| panic!("{}: {}", error.class, error.detail));
            for (module, build_dir) in [("LeanPart", "lean-out"), ("TomlPart", "toml-out")] {
                let name = Name::from_components([module, "Child"]);
                let location = sources
                    .resolve(&name)
                    .unwrap_or_else(|error| panic!("{}: {}", error.class, error.detail))
                    .expect("declared library module");
                let root = PathBuf::from("/workspace/shared");
                assert_eq!(location.package, root);
                assert_eq!(
                    location.path,
                    root.join("src").join(module).join("Child.lean")
                );
                assert_eq!(
                    destinations[&name],
                    (root.clone(), root.join(build_dir).join("lib/lean")),
                );
            }
        }
    }

    #[test]
    fn shared_source_aliases_keep_the_first_selected_configuration() {
        for (reverse, build_dir) in [(false, "lean-out"), (true, "toml-out")] {
            let mut packages = vec![
                package(LakeConfigFormat::Lean, "Shared"),
                package(LakeConfigFormat::Toml, "Shared"),
            ];
            if reverse {
                packages.reverse();
            }
            let destinations = sources(packages)
                .destinations(&[Name::from_components(["Shared"])], &BTreeMap::new())
                .unwrap_or_else(|error| panic!("{}: {}", error.class, error.detail));
            let root = PathBuf::from("/workspace/shared");
            assert_eq!(
                destinations[&Name::from_components(["Shared"])],
                (root.clone(), root.join(build_dir).join("lib/lean")),
            );
        }
    }

    #[test]
    fn explicit_targets_and_imports_must_select_the_same_configuration() {
        let shared = Name::from_components(["Shared"]);
        let modules = BTreeMap::from([(
            Name::from_components(["Consumer"]),
            Module {
                source: Vec::new(),
                imports: vec![shared.clone()],
                module_system: false,
            },
        )]);
        let mut executable = package(LakeConfigFormat::Lean, "Shared");
        executable.config.targets[0].kind = TargetKind::Executable;
        executable.libraries.clear();
        let library = package(LakeConfigFormat::Toml, "Shared");
        let selected = sources(vec![executable, library]);
        let owners = BTreeMap::from([(shared.clone(), &selected.packages[0])]);
        let error = selected
            .validate_entry_imports(&owners, &modules)
            .expect_err("identical source paths cannot erase distinct configurations");
        assert_eq!(error.class, "unsupported");
        assert!(error.detail.contains("sources or configurations"));

        let mut combined = package(LakeConfigFormat::Toml, "Shared");
        let mut target = combined.config.targets[0].clone();
        target.name = "runner".to_owned();
        target.kind = TargetKind::Executable;
        combined.config.targets.push(target);
        let selected = sources(vec![combined]);
        selected
            .validate_entry_imports(&BTreeMap::from([(shared, &selected.packages[0])]), &modules)
            .unwrap_or_else(|error| panic!("{}", error.detail));
    }

    #[test]
    fn shared_directories_do_not_hide_conflicting_source_ownership() {
        let lean = package(LakeConfigFormat::Lean, "Shared");
        let mut toml = package(LakeConfigFormat::Toml, "Shared");
        toml.config.src_dir = PathBuf::from("different-source");
        toml.libraries = library_sources(&toml.root, &toml.config)
            .unwrap_or_else(|error| panic!("{}: {}", error.class, error.detail));
        let sources = sources(vec![lean, toml]);
        let error = sources
            .destinations(&[Name::from_components(["Shared"])], &BTreeMap::new())
            .expect_err("different physical sources remain ambiguous");
        assert_eq!(error.class, "unsupported");
        assert!(error.detail.contains("belongs to multiple local packages"));
    }

    fn locked_checkout_fixture() -> GitCheckout {
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let directory =
            std::env::temp_dir().join(format!("fln-locked-git-{}-{stamp}", std::process::id(),));
        for relative in [".git/objects", ".git/refs/heads", "lib"] {
            std::fs::create_dir_all(directory.join(relative)).unwrap();
        }
        let revision = "1".repeat(40);
        std::fs::write(directory.join(".git/HEAD"), format!("{revision}\n")).unwrap();
        let directory = directory.canonicalize().unwrap();
        GitCheckout {
            package_directory: directory.join("lib"),
            directory,
            revision,
        }
    }

    #[test]
    fn locked_git_guards_recheck_revision_identity_before_publication() {
        let guard = locked_checkout_fixture();
        guard
            .verify()
            .unwrap_or_else(|error| panic!("{}", error.detail));
        std::fs::write(guard.directory.join(".git/HEAD"), "2".repeat(40)).unwrap();
        let error = guard
            .verify()
            .expect_err("changed HEAD must invalidate the guard");
        assert_eq!(error.class, "unsupported");
        assert!(error.detail.contains("materialize the locked revision"));
    }

    #[test]
    fn ordinary_git_layout_and_reference_metadata_are_required() {
        let guard = locked_checkout_fixture();
        let git = guard.directory.join(".git");
        std::fs::rename(git.join("objects"), git.join("saved-objects")).unwrap();
        let error = guard
            .verify()
            .expect_err("a HEAD file alone is not a repository");
        assert_eq!(error.class, "unsupported");
        assert!(error.detail.contains("ordinary objects directory"));
        std::fs::rename(git.join("saved-objects"), git.join("objects")).unwrap();

        std::fs::write(git.join("HEAD"), "ref: refs/heads/main\n").unwrap();
        let error = guard.verify().expect_err("missing refs are not accepted");
        assert_eq!(error.class, "unsupported");
        assert!(error.detail.contains("is absent"));
        std::fs::write(
            git.join("packed-refs"),
            format!(
                "# pack-refs with: peeled fully-peeled sorted\n{} refs/heads/main\n",
                guard.revision,
            ),
        )
        .unwrap();
        guard
            .verify()
            .unwrap_or_else(|error| panic!("{}", error.detail));
        std::fs::write(
            git.join("packed-refs"),
            format!("{0} refs/heads/main\n{0} refs/heads/main\n", guard.revision),
        )
        .unwrap();
        let error = guard
            .verify()
            .expect_err("duplicate packed refs are ambiguous");
        assert_eq!(error.class, "input");
        assert!(error.detail.contains("duplicate selected"));
        std::fs::write(git.join("refs/heads/main"), "ref: refs/heads/main\n").unwrap();
        let error = guard.verify().expect_err("cyclic loose refs must not loop");
        assert_eq!(error.class, "input");
        assert!(error.detail.contains("cyclic Git symbolic reference"));

        std::fs::rename(&git, guard.directory.join("saved-git")).unwrap();
        std::fs::write(&git, "gitdir: saved-git\n").unwrap();
        let error = guard.verify().expect_err("gitfiles remain unsupported");
        assert_eq!(error.class, "unsupported");
        assert!(error.detail.contains("ordinary .git directory"));
    }

    #[cfg(unix)]
    #[test]
    fn git_guard_revalidation_refuses_swapped_checkout_and_subdirectory_roots() {
        for subdir in [false, true] {
            let guard = locked_checkout_fixture();
            guard
                .verify()
                .unwrap_or_else(|error| panic!("{}", error.detail));
            let path = if subdir {
                &guard.package_directory
            } else {
                &guard.directory
            };
            let moved = path.with_extension("original");
            std::fs::rename(path, &moved).unwrap();
            std::os::unix::fs::symlink(&moved, path).unwrap();
            let error = guard
                .verify()
                .expect_err("a swapped root must not become trusted");
            assert_eq!(error.class, "input");
            assert!(error.detail.contains("refusing symlink"));
        }
        let guard = locked_checkout_fixture();
        let head = guard.directory.join(".git/HEAD");
        let moved = guard.directory.join(".git/saved-HEAD");
        std::fs::rename(&head, &moved).unwrap();
        std::os::unix::fs::symlink(&moved, &head).unwrap();
        let error = guard.verify().expect_err("HEAD must be a regular file");
        assert_eq!(error.class, "input");
        assert!(error.detail.contains("refusing symlink"));
    }

    #[test]
    fn git_checkout_names_render_quoted_components_without_path_escapes() {
        for (name, directory) in [
            ("«dep-name»", "dep-name"),
            ("scope.«dep-name»", "scope.dep-name"),
            ("«part«name»", "part«name"),
        ] {
            assert_eq!(
                git_package_directory(name).unwrap_or_else(|error| panic!("{}", error.detail)),
                directory,
            );
        }
        for name in [
            "«../dep»",
            "..",
            "«dep/sub»",
            "«dep\\sub»",
            "«dep:sub»",
            "«unclosed",
        ] {
            assert!(git_package_directory(name).is_err(), "{name}");
        }
    }
}
