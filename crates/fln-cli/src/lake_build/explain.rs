//! `fln build explain`: why a module would rebuild, from the last successful build's
//! snapshot and the current tree (bead `franken_lean-z8j.1.2`). Nothing is elaborated
//! or admitted. The answer rests on file contents only, never on timestamps, output
//! presence alone, or what a source file says in its comments.
//!
//! The Reference decision is Lake's file-cone model. A module rebuilds when its source
//! bytes, its ordered imports or any external `.olean` in its import cone changed
//! since the recorded build, or when a local import rebuilds. A missing output
//! rebuilds that module alone. The native decision needs Ledger demand records,
//! which do not exist, so it is reported as unavailable rather than guessed.
use super::snapshot::{self, Snapshot};
use super::*;
use crate::source_check::checked_module::{self, CheckedModuleOptions};
use fln::OleanDecodeLimits;
use fln::source_check::modules::reuse::ImportPosture;
use fln_core::expr::{Expr, ExprNode};
use fln_hash::canon::Canonical;
use fln_hash::domain::{Digest, Domain, hash};
use fln_ledger::{
    BodyClass, ChangeClass, DeclDepEdge, DeclRecordInput, DependencyEdgeKind, Epoch, LedgerGraph,
    LedgerLimits,
};

const MAX_SNAPSHOT_BYTES: usize = 64 * 1024 * 1024;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Decision {
    UpToDate,
    Rebuild,
    /// An input could not be read, so no decision is claimed.
    Unknown,
}

impl Decision {
    fn as_str(self) -> &'static str {
        match self {
            Decision::UpToDate => "up-to-date",
            Decision::Rebuild => "rebuild",
            Decision::Unknown => "unknown",
        }
    }
}

/// One input whose content differs from the recorded build's. `None` is absent.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Changed {
    module: String,
    kind: &'static str,
    subject: String,
    old: Option<String>,
    new: Option<String>,
}

struct Explained {
    name: String,
    decision: Decision,
    /// Whether dependents rebuild because of it: a missing output does not change
    /// what importers are checked against.
    propagates: bool,
    reasons: Vec<String>,
}

/// A module as the tree holds it now.
struct Current {
    source: String,
    /// Current, resolver-validated owner and output; recorded paths are never read.
    package: PathBuf,
    artifact: PathBuf,
    digest: std::result::Result<String, String>,
    /// `None` when the header cannot be read.
    imports: Option<Vec<Name>>,
}

enum Refusal {
    /// No snapshot exists: exit 5, the multiplexer's missing-capability code.
    Unavailable(String),
    Failure(Failure),
}
impl From<Failure> for Refusal {
    fn from(failure: Failure) -> Self {
        Refusal::Failure(failure)
    }
}

struct NativeLedgerSummary {
    decision: &'static str,
    reason: String,
    changed_declarations: Vec<String>,
    reference_file_cone_decls: Vec<String>,
    native_true_cone_decls: Vec<String>,
    bypassed_decls: Vec<String>,
    logical_root: String,
}

struct Report {
    package: String,
    snapshot: String,
    posture: String,
    records: String,
    target: Option<String>,
    decision: Decision,
    decision_reasons: Vec<String>,
    changed: Vec<Changed>,
    outputs: Vec<Changed>,
    modules: Vec<Explained>,
    native_ledger: Option<NativeLedgerSummary>,
}

/// An unqualified module, a package-qualified module selector, or a source
/// path. A package qualifier is checked against the recorded build's owner.
fn target_name<'a>(
    sources: &'a local_dependencies::Sources,
    root: &Path,
    text: &str,
) -> std::result::Result<
    (
        Name,
        Option<&'a local_dependencies::Package>,
        Option<ModuleFacet>,
    ),
    Failure,
> {
    let (bare, facet) = text
        .rsplit_once(':')
        .and_then(|(target, facet)| ModuleFacet::parse(facet).map(|facet| (target, Some(facet))))
        .unwrap_or((text, None));
    if let Some(stem) = bare.strip_suffix(".lean")
        && !bare.starts_with(['+', '@'])
    {
        // Prefer a file selected from the caller's directory, as lake build
        // does. Also accept a path relative to the chosen workspace (--dir).
        if let Some((module, owner)) = source_file_target(sources, bare)? {
            return Ok((module, Some(owner), facet));
        }
        let from_root = root.join(bare);
        if let Some(path) = from_root.to_str()
            && let Some((module, owner)) = source_file_target(sources, path)?
        {
            return Ok((module, Some(owner), facet));
        }
        // Preserve the logical-path spelling used to explain a deleted source.
        if facet.is_none() {
            return name(&stem.trim_start_matches("./").replace(['/', '\\'], "."))
                .map(|module| (module, None, None));
        }
    }
    // A facet selects a Lake target, including its owner and named-target
    // precedence. A plain module name can inspect any row in the snapshot.
    if facet.is_some() || bare.contains('/') || bare.starts_with('@') || bare.ends_with(".lean") {
        module_target(sources, bare).map(|(module, owner)| (module, Some(owner), facet))
    } else {
        name(bare.strip_prefix('+').unwrap_or(bare)).map(|module| (module, None, facet))
    }
}

/// Legacy snapshots stored the caller's source-file argument without its
/// working directory. Match it only against recorded source identities and
/// ask the current package configuration to confirm the original owner.
fn recorded_target(
    root: &Path,
    sources: &local_dependencies::Sources,
    snapshot: &Snapshot,
    target: &str,
) -> std::result::Result<String, Refusal> {
    let Some((selector, facet)) = source_facet(target) else {
        return Ok(target.to_owned());
    };
    let input = Path::new(selector);
    let mut suffix = PathBuf::new();
    for component in input.components() {
        match component {
            Component::ParentDir => {
                suffix.pop();
            }
            Component::CurDir => {}
            component => suffix.push(component.as_os_str()),
        }
    }
    let unavailable = || {
        Refusal::Unavailable(format!(
            "cannot recover the recorded source target `{target}` and its package; rebuild to refresh the snapshot"
        ))
    };
    let mut rows = snapshot.modules.iter().filter(|row| {
        let recorded = root.join(&row.source);
        if input.is_absolute() {
            recorded == suffix
        } else {
            recorded.ends_with(&suffix)
        }
    });
    let Some(row) = rows.next() else {
        // A module name ending in ".lean" can also be a named selector.
        if snapshot.modules.iter().any(|row| row.name == selector) {
            return Ok(format!("+{selector}:{facet}"));
        }
        return Err(unavailable());
    };
    if rows.next().is_some() {
        return Err(unavailable());
    }
    let module = name(&row.name)?;
    let source = root.join(&row.source);
    let mut owners = Vec::new();
    for package in &sources.packages {
        if package.target_path(&module)?.as_ref() == Some(&source) {
            owners.push(package);
        }
    }
    if owners.len() > 1 {
        // Multiple aliases can share a source while using separate buildDirs.
        let artifact = root.join(&row.artifact);
        let relative = source_import_relative_path(&module)
            .map_err(Failure::from)?
            .with_extension("olean");
        owners.retain(|package| {
            package
                .root
                .join(&package.config.build_dir)
                .join("lib/lean")
                .join(&relative)
                == artifact
        });
    }
    let [owner] = owners.as_slice() else {
        return Err(unavailable());
    };
    Ok(format!("@{}/+{}:{facet}", owner.identity, row.name))
}

fn explain_report(
    directory: &Path,
    target: Option<&str>,
    budget: SourceBudget,
) -> std::result::Result<Report, Refusal> {
    let macro_config =
        source_check::build_macro_config().map_err(|(class, detail, authority)| Failure {
            class,
            detail,
            authority,
        })?;
    if macro_config.is_some() {
        return Err(Refusal::Unavailable(
            MACRO_EXPLANATION_UNAVAILABLE.to_owned(),
        ));
    }
    let root = directory
        .canonicalize()
        .map_err(|error| Failure::io(directory, error))?;
    let loaded = load_configuration(&root, ConfigurationSelection::Default, None)?;
    let config = loaded.config.clone();
    let sources = local_dependencies::load(&root, loaded, None)?;
    let path = root.join(&config.build_dir).join(snapshot::FILE);
    check_path(&root, &path, true)?;
    let relative = |path: &Path| {
        path.strip_prefix(&root)
            .unwrap_or(path)
            .display()
            .to_string()
    };
    match std::fs::symlink_metadata(&path) {
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
            return Err(Refusal::Unavailable(format!(
                "build provenance is unavailable: no `lake build` snapshot at {}; cannot establish changed inputs, rebuild decisions or cache outcomes until `lake build +Module:olean` succeeds",
                relative(&path)
            )));
        }
        Err(error) => return Err(Failure::io(&path, error).into()),
        Ok(_) => {}
    }
    let text = read_bounded(&path, MAX_SNAPSHOT_BYTES, "build snapshot").map_err(Failure::from)?;
    let recorded = std::str::from_utf8(&text)
        .map_err(|_| "not UTF-8".to_owned())
        .and_then(Snapshot::parse)
        .map_err(|reason| {
            Failure::input(format!(
                "malformed build snapshot {}: {reason}",
                relative(&path)
            ))
        })?;
    if recorded.records == MACRO_RECORDS_UNAVAILABLE {
        return Err(Refusal::Unavailable(
            MACRO_EXPLANATION_UNAVAILABLE.to_owned(),
        ));
    }
    let configurations = sources.configuration_rows(&root);
    let recorded_configurations: BTreeMap<_, _> = recorded
        .configurations
        .iter()
        .map(|row| (row.path.as_str(), row.digest.as_str()))
        .collect();
    let current_configurations: BTreeMap<_, _> = configurations
        .iter()
        .map(|row| (row.path.as_str(), row.digest.as_str()))
        .collect();
    let configuration_paths: BTreeSet<_> = recorded_configurations
        .keys()
        .chain(current_configurations.keys())
        .copied()
        .collect();
    let configuration_changes: Vec<_> = configuration_paths
        .into_iter()
        .filter_map(|path| {
            let old = recorded_configurations.get(path).copied();
            let new = current_configurations.get(path).copied();
            (old != new).then(|| (path, old.map(str::to_owned), new.map(str::to_owned)))
        })
        .collect();
    if recorded.targets.len() > MAX_TARGETS {
        return Err(Failure::new("resource", "recorded build exceeds 256 targets").into());
    }
    budget.check_modules(recorded.modules.len())?;
    let targets = recorded
        .targets
        .iter()
        .map(|target| recorded_target(&root, &sources, &recorded, target))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let recorded_plan = plan_modules(
        &sources,
        &targets,
        true,
        false,
        &mut SourceInputs::new(budget),
        None,
    )?;
    let resolve = |module: &Name| sources.resolve_build_package(module, &recorded_plan.owners);
    let mut selected_facet = None;
    let entries = match target {
        Some(text) => {
            let (module, requested_owner, facet) = target_name(&sources, &root, text)?;
            let display = module.to_display_string();
            if !recorded.modules.iter().any(|row| row.name == display) {
                return Err(Failure::input(format!(
                    "module `{display}` is not part of the recorded build of {}",
                    recorded.targets.join(", ")
                ))
                .into());
            }
            selected_facet = facet.map(|facet| (module.clone(), facet));
            let Some((owner, _)) = resolve(&module)? else {
                return Err(Refusal::Unavailable(format!(
                    "recorded module `{display}` no longer belongs to a selected local package"
                )));
            };
            if requested_owner.is_some_and(|requested| !std::ptr::eq(requested, owner)) {
                return Err(Failure::input(format!(
                    "module target `{text}` selects a different package from the recorded build",
                ))
                .into());
            }
            vec![module]
        }
        None => recorded_plan.entries.clone(),
    };

    // The current local import graph, from the entries, without elaborating.
    let mut current: BTreeMap<Name, Current> = BTreeMap::new();
    let mut source_bytes = 0usize;
    let mut import_count = 0usize;
    let mut external = BTreeSet::new();
    let mut pending: BTreeSet<Name> = entries.iter().cloned().collect();
    while let Some(module) = pending.pop_first() {
        if current.contains_key(&module) || external.contains(&module) {
            continue;
        }
        let Some((package, source)) = resolve(&module)? else {
            external.insert(module);
            continue;
        };
        budget.check_modules(current.len() + 1)?;
        let mut artifact = source_import_relative_path(&module).map_err(Failure::from)?;
        artifact.set_extension("olean");
        let artifact = package
            .root
            .join(&package.config.build_dir)
            .join("lib/lean")
            .join(artifact);
        let bytes = match check_path(&package.root, &source, false) {
            Err(failure) => Err(failure.detail),
            Ok(()) => match read_bounded_cumulative(
                &source,
                &mut source_bytes,
                budget.max_bytes(),
                "Lake module source",
            ) {
                Ok(bytes) => Ok(bytes),
                Err(error @ BoundedReadFailure::Input { .. }) => Err(error.to_string()),
                Err(error) => return Err(Failure::from(error).into()),
            },
        };
        let imports = bytes.as_ref().ok().and_then(|bytes| {
            parse_source_header(bytes).ok().map(|header| {
                let mut imports = header.imports;
                if !header.prelude && !imports.contains(&Name::from_components(["Init"])) {
                    imports.insert(0, Name::from_components(["Init"]));
                }
                imports
            })
        });
        import_count = import_count
            .checked_add(imports.as_ref().map_or(0, Vec::len))
            .filter(|count| *count <= MAX_IMPORTS)
            .ok_or_else(|| Failure::new("resource", "source import count exceeds 4096"))?;
        for import in imports.iter().flatten() {
            pending.insert(import.clone());
        }
        current.insert(
            module,
            Current {
                source: relative(&source),
                package: package.root.clone(),
                artifact,
                digest: bytes.map(|bytes| snapshot::digest(&bytes)),
                imports,
            },
        );
    }
    let roots: Vec<Name> = external.iter().cloned().collect();
    let externals = if roots.is_empty() {
        Ok(BTreeMap::new())
    } else {
        source_check::external_inputs(&roots, &root).map(|inputs| {
            inputs
                .into_iter()
                .map(|input| (input.name, (input.digest.to_hex(), input.imports)))
                .collect::<BTreeMap<_, _>>()
        })
    };
    let recorded_externals: BTreeMap<&str, &str> = recorded
        .externals
        .iter()
        .map(|row| (row.name.as_str(), row.digest.as_str()))
        .collect();

    let mut decided: BTreeMap<Name, (Decision, bool)> = BTreeMap::new();
    let mut explained = Vec::new();
    let mut changed: Vec<Changed> = Vec::new();
    let mut outputs = Vec::new();
    // Postorder over the current graph; a module met again while open is a cycle.
    let mut open = BTreeSet::new();
    let mut stack: Vec<(Name, bool)> = entries.iter().rev().map(|n| (n.clone(), false)).collect();
    while let Some((module, expanded)) = stack.pop() {
        if decided.contains_key(&module) || !current.contains_key(&module) {
            continue;
        }
        let local_imports: Vec<Name> = current[&module]
            .imports
            .iter()
            .flatten()
            .filter(|import| current.contains_key(*import))
            .cloned()
            .collect();
        if !expanded {
            if !open.insert(module.clone()) {
                continue;
            }
            stack.push((module.clone(), true));
            for import in local_imports.iter().rev() {
                if open.contains(import) && !decided.contains_key(import) {
                    continue;
                }
                stack.push((import.clone(), false));
            }
            continue;
        }
        let now = &current[&module];
        let display = module.to_display_string();
        let row = recorded.modules.iter().find(|row| row.name == display);
        let mut rebuild = Vec::new();
        let mut unknown = Vec::new();
        let mut output_only = false;
        let mut note =
            |module: &str, kind, subject: String, old: Option<String>, new: Option<String>| {
                let entry = Changed {
                    module: module.to_owned(),
                    kind,
                    subject,
                    old,
                    new,
                };
                if !changed.contains(&entry) {
                    changed.push(entry);
                }
            };
        if recorded.configurations.is_empty() {
            unknown.push("package configuration identities were not recorded".to_owned());
        } else {
            // Package selection and output routes depend on the complete
            // selected configuration closure. Without declaration-level demand
            // records, configuration changes conservatively invalidate this
            // file-cone explanation rather than inventing a narrower hit.
            for (path, old, new) in &configuration_changes {
                rebuild.push(format!("configuration {path} changed"));
                note(
                    &display,
                    "configuration",
                    (*path).to_owned(),
                    old.clone(),
                    new.clone(),
                );
            }
        }
        match (row, &now.digest) {
            (_, Err(reason)) => unknown.push(format!("source unreadable: {reason}")),
            (None, Ok(digest)) => {
                rebuild.push("not part of the recorded build".to_owned());
                note(
                    &display,
                    "source",
                    now.source.clone(),
                    None,
                    Some(digest.clone()),
                );
            }
            (Some(row), Ok(digest)) => {
                if &row.source_digest != digest || row.source != now.source {
                    rebuild.push("source changed".to_owned());
                    note(
                        &display,
                        "source",
                        now.source.clone(),
                        Some(row.source_digest.clone()),
                        Some(digest.clone()),
                    );
                }
            }
        }
        match (&now.imports, row) {
            (None, _) if now.digest.is_ok() => unknown.push("header unparseable".to_owned()),
            (Some(imports), Some(row)) => {
                let names: Vec<String> = imports.iter().map(Name::to_display_string).collect();
                if names != row.imports {
                    rebuild.push("imports changed".to_owned());
                    note(
                        &display,
                        "imports",
                        display.clone(),
                        Some(row.imports.join(" ")),
                        Some(names.join(" ")),
                    );
                }
            }
            _ => {}
        }
        // Every external module in this module's import cone, compared by content.
        let direct: Vec<Name> = now
            .imports
            .iter()
            .flatten()
            .filter(|import| external.contains(*import))
            .cloned()
            .collect();
        if !direct.is_empty() {
            match &externals {
                Err(reason) => unknown.push(format!("external imports unresolvable: {reason}")),
                Ok(externals) => {
                    let mut cone = BTreeSet::new();
                    let mut work = direct;
                    while let Some(name) = work.pop() {
                        if !cone.insert(name.clone()) {
                            continue;
                        }
                        if let Some((_, imports)) = externals.get(&name) {
                            work.extend(imports.iter().cloned());
                        }
                    }
                    for name in cone {
                        let display_name = name.to_display_string();
                        let now = externals.get(&name).map(|(digest, _)| digest.clone());
                        let then = recorded_externals
                            .get(display_name.as_str())
                            .map(|d| (*d).to_owned());
                        if now != then {
                            rebuild.push(format!("external import {display_name} changed"));
                            note(&display, "external", display_name, then, now);
                        }
                    }
                }
            }
        }
        for import in &local_imports {
            match decided.get(import) {
                Some((Decision::Rebuild, true)) => rebuild.push(format!(
                    "imports {}, which rebuilds",
                    import.to_display_string()
                )),
                Some((Decision::Unknown, _)) => unknown.push(format!(
                    "imports {}, whose decision is unknown",
                    import.to_display_string()
                )),
                None => unknown.push(format!(
                    "import cycle through {}",
                    import.to_display_string()
                )),
                _ => {}
            }
        }
        if let Some(row) = row {
            if let Some((selected, facet)) = &selected_facet
                && selected == &module
            {
                let produced = match facet {
                    ModuleFacet::LeanArts | ModuleFacet::C => row.library.is_some(),
                    ModuleFacet::Olean => true,
                    ModuleFacet::OleanServer | ModuleFacet::OleanPrivate => {
                        row.companions.is_some()
                    }
                    ModuleFacet::Ir => row.ir_digest.is_some(),
                    ModuleFacet::IrSig => row.ir_sig_digest.is_some(),
                    ModuleFacet::Ilean => row.ilean_digest.is_some(),
                };
                if !produced {
                    // Every checked module-system file yields both split oleans.
                    // Only an unchanged source establishes the recorded legacy
                    // form still applies. An edit requires a fresh build.
                    if facet.requires_module_system()
                        && row.companions.is_none()
                        && now
                            .digest
                            .as_ref()
                            .is_ok_and(|digest| digest == &row.source_digest)
                    {
                        return Err(Refusal::Unavailable(format!(
                            "the recorded source for module `{display}` has no {} output; this facet requires the module system",
                            facet.extension()
                        )));
                    }
                    if rebuild.is_empty() {
                        output_only = true;
                    }
                    rebuild.push(format!(
                        "{} facet was not part of the recorded build",
                        facet.extension()
                    ));
                }
            }
            let destination = relative(&now.artifact);
            if row.artifact != destination {
                if rebuild.is_empty() {
                    output_only = true;
                }
                rebuild.push("output location changed".to_owned());
                outputs.push(Changed {
                    module: display.clone(),
                    kind: "output-path",
                    subject: destination.clone(),
                    old: Some(row.artifact.clone()),
                    new: Some(destination),
                });
            }
            // The snapshot is untrusted provenance. Resolve every output from
            // the current package configuration rather than following a path
            // supplied by the snapshot, including for sibling packages.
            let mut outputs_to_check = row.output_files(&now.artifact);
            if let Some(digests) = &row.library {
                let paths = library::paths(&module, &now.artifact)?.ok_or_else(|| {
                    Refusal::Unavailable("unable to locate library output directory".to_owned())
                })?;
                outputs_to_check.extend(
                    paths
                        .into_iter()
                        .zip(digests)
                        .map(|(path, digest)| (path.display().to_string(), digest.as_str())),
                );
            }
            for (artifact, previous_digest) in outputs_to_check {
                let artifact = Path::new(&artifact);
                let subject = relative(artifact);
                let bytes = check_path(&now.package, artifact, true)
                    .map_err(|failure| failure.detail)
                    .and_then(|()| match std::fs::symlink_metadata(artifact) {
                        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(None),
                        Err(error) => Err(error.to_string()),
                        Ok(metadata) if !metadata.is_file() => {
                            Err("output is not a regular file".to_owned())
                        }
                        Ok(_) => read_bounded(artifact, MAX_ARTIFACT_BYTES, "Lake module artifact")
                            .map(Some)
                            .map_err(|error| error.to_string()),
                    });
                match bytes {
                    Ok(None) => {
                        if rebuild.is_empty() {
                            output_only = true;
                        }
                        rebuild.push("output missing".to_owned());
                        outputs.push(Changed {
                            module: display.clone(),
                            kind: "output",
                            subject,
                            old: Some(previous_digest.to_owned()),
                            new: None,
                        });
                    }
                    Err(error) => unknown.push(format!("output unreadable: {error}")),
                    Ok(Some(bytes)) => {
                        let digest = snapshot::digest(&bytes);
                        if digest != previous_digest {
                            outputs.push(Changed {
                                module: display.clone(),
                                kind: "output",
                                subject,
                                old: Some(previous_digest.to_owned()),
                                new: Some(digest),
                            });
                        }
                    }
                }
            }
        }
        let decision = if !unknown.is_empty() {
            Decision::Unknown
        } else if !rebuild.is_empty() {
            Decision::Rebuild
        } else {
            Decision::UpToDate
        };
        decided.insert(
            module.clone(),
            (decision, decision == Decision::Rebuild && !output_only),
        );
        open.remove(&module);
        let mut reasons = unknown;
        reasons.extend(rebuild);
        explained.push(Explained {
            name: display,
            decision,
            propagates: decision == Decision::Rebuild && !output_only,
            reasons,
        });
    }
    let (decision, decision_reasons) = match target {
        Some(_) => {
            let module = explained.last().expect("the target is explained last");
            (module.decision, module.reasons.clone())
        }
        None => {
            let decisions: Vec<Decision> = explained.iter().map(|m| m.decision).collect();
            let decision = if decisions.contains(&Decision::Unknown) {
                Decision::Unknown
            } else if decisions.contains(&Decision::Rebuild) {
                Decision::Rebuild
            } else {
                Decision::UpToDate
            };
            let reasons = explained
                .iter()
                .filter(|m| m.decision != Decision::UpToDate)
                .map(|m| format!("{} {}", m.name, m.decision.as_str()))
                .collect();
            (decision, reasons)
        }
    };
    sources.verify_configurations()?;
    let native_ledger = if crate::policy_flags::build_explain_ledger_enabled() {
        Some(compute_native_ledger_summary(
            &root, &explained, &current, &changed, budget,
        ))
    } else {
        None
    };
    Ok(Report {
        package: config.name.clone(),
        snapshot: relative(&path),
        posture: recorded.posture,
        records: recorded.records,
        target: target.map(|_| entries[0].to_display_string()),
        decision,
        decision_reasons,
        changed,
        outputs,
        modules: explained,
        native_ledger,
    })
}

fn expr_const_refs(root_expr: &Expr) -> BTreeSet<Name> {
    let mut refs = BTreeSet::new();
    let mut stack = vec![root_expr];
    while let Some(e) = stack.pop() {
        match e.node() {
            ExprNode::Const { name, .. } => {
                refs.insert(name.clone());
            }
            ExprNode::App { f, a } => {
                stack.push(f);
                stack.push(a);
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                stack.push(binder_type);
                stack.push(body);
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                stack.push(type_);
                stack.push(value);
                stack.push(body);
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                stack.push(expr);
            }
            _ => {}
        }
    }
    refs
}

fn constant_body_class(info: &fln::ConstantInfo) -> BodyClass {
    match info {
        fln::ConstantInfo::Axiom(_) => BodyClass::Axiom,
        fln::ConstantInfo::Defn(_) => BodyClass::Definition,
        fln::ConstantInfo::Thm(_) => BodyClass::Theorem,
        fln::ConstantInfo::Opaque(_) => BodyClass::Opaque,
        fln::ConstantInfo::Quot(_) => BodyClass::Quotient,
        fln::ConstantInfo::Induct(_) => BodyClass::Inductive,
        fln::ConstantInfo::Ctor(_) => BodyClass::Constructor,
        fln::ConstantInfo::Rec(_) => BodyClass::Recursor,
    }
}

fn constant_value_expr(info: &fln::ConstantInfo) -> Option<&Expr> {
    match info {
        fln::ConstantInfo::Defn(v) => Some(&v.value),
        fln::ConstantInfo::Thm(v) => Some(&v.value),
        fln::ConstantInfo::Opaque(v) => Some(&v.value),
        _ => None,
    }
}

fn expr_digest(expr: &Expr) -> Digest {
    hash(Domain::DeclContent, &expr.to_canonical_bytes())
}

fn compute_native_ledger_summary(
    root: &Path,
    explained: &[Explained],
    current: &BTreeMap<Name, Current>,
    changed: &[Changed],
    budget: SourceBudget,
) -> NativeLedgerSummary {
    let mut graph = LedgerGraph::new();
    let mut digest_by_name: BTreeMap<Name, Digest> = BTreeMap::new();
    let opts_hash = DeclRecordInput::options_digest(&fln::KVMap::new());
    let mode = crate::policy_flags::active_cli_policy().mode;

    // 1. Build the baseline declaration Merkle DAG from every module's recorded `.olean`.
    for exp in explained {
        let mod_name = Name::from_components(exp.name.split('.'));
        let Some(cur) = current.get(&mod_name) else {
            continue;
        };
        let Ok(bytes) = std::fs::read(&cur.artifact) else {
            continue;
        };
        let Ok(decoded) =
            fln::decode_olean_artifact(&bytes, OleanDecodeLimits::new(bytes.len().max(64)))
        else {
            continue;
        };
        for info in &decoded.constants {
            let decl_name = info.name().clone();
            let stmt_hash = expr_digest(&info.constant_val().type_);
            let val_expr = constant_value_expr(info);
            let val_hash = val_expr.map(expr_digest);
            let mut dep_edges = Vec::new();
            let mut seen = BTreeSet::new();
            for dep in expr_const_refs(&info.constant_val().type_) {
                if let Some(&up_digest) = digest_by_name.get(&dep)
                    && seen.insert((up_digest, DependencyEdgeKind::ReadsType.tag()))
                {
                    dep_edges.push(DeclDepEdge {
                        dependency: up_digest,
                        kind: DependencyEdgeKind::ReadsType,
                    });
                }
            }
            if let Some(ve) = val_expr {
                for dep in expr_const_refs(ve) {
                    if let Some(&up_digest) = digest_by_name.get(&dep) {
                        let up_is_thm = graph
                            .get(&up_digest)
                            .is_some_and(|e| e.record.body_class == BodyClass::Theorem);
                        let kind = if up_is_thm {
                            DependencyEdgeKind::ReadsType
                        } else {
                            DependencyEdgeKind::ReadsValue
                        };
                        if seen.insert((up_digest, kind.tag())) {
                            dep_edges.push(DeclDepEdge {
                                dependency: up_digest,
                                kind,
                            });
                        }
                    }
                }
            }
            let input = DeclRecordInput {
                name: decl_name.clone(),
                statement_hash: stmt_hash,
                value_hash: val_hash,
                body_class: constant_body_class(info),
                dep_edges,
                options_hash: opts_hash,
                read_options: Vec::new(),
                epoch: Epoch(1),
                mode,
            };
            if let Ok(digest) = graph.insert_input(input, Some(mod_name.clone())) {
                digest_by_name.insert(decl_name, digest);
            }
        }
    }

    let logical_root = graph.logical_root(None).0.to_hex();
    if graph.is_empty() {
        return NativeLedgerSummary {
            decision: "unavailable",
            reason: "no decoded .olean declarations found for Ledger graph".to_owned(),
            changed_declarations: Vec::new(),
            reference_file_cone_decls: Vec::new(),
            native_true_cone_decls: Vec::new(),
            bypassed_decls: Vec::new(),
            logical_root,
        };
    }

    // 2. For every module whose source changed, check the current `.lean` through Crucible
    //    and classify exact declaration-level `(statement_hash, value_hash)` deltas!
    let changed_source_mods: BTreeSet<&str> = changed
        .iter()
        .filter(|c| c.kind == "source")
        .map(|c| c.module.as_str())
        .collect();
    if changed_source_mods.is_empty() {
        return NativeLedgerSummary {
            decision: "up-to-date",
            reason: "no source declarations changed".to_owned(),
            changed_declarations: Vec::new(),
            reference_file_cone_decls: Vec::new(),
            native_true_cone_decls: Vec::new(),
            bypassed_decls: Vec::new(),
            logical_root,
        };
    }

    let mut changed_roots: Vec<(Digest, Name, ChangeClass)> = Vec::new();
    let max_bytes = budget.max_bytes();
    let jobs = crate::default_import_jobs();

    for mod_str in &changed_source_mods {
        let mod_name = Name::from_components(mod_str.split('.'));
        let Some(cur) = current.get(&mod_name) else {
            continue;
        };
        let src_path = root.join(&cur.source);
        let checked = std::thread::Builder::new()
            .name("fln-ledger-explain".to_owned())
            .stack_size(crate::OLEAN_CHECK_KERNEL_STACK_BYTES)
            .spawn(move || {
                checked_module::check_file(
                    &src_path,
                    CheckedModuleOptions {
                        max_bytes,
                        jobs,
                        posture: ImportPosture::ReuseVerified,
                        cancellation: None,
                    },
                )
            })
            .ok()
            .and_then(|h| h.join().ok())
            .and_then(Result::ok);
        let Some(view) = checked else {
            return NativeLedgerSummary {
                decision: "rebuild",
                reason: format!(
                    "modified module `{mod_str}` failed check; conservative full rebuild required"
                ),
                changed_declarations: Vec::new(),
                reference_file_cone_decls: Vec::new(),
                native_true_cone_decls: Vec::new(),
                bypassed_decls: Vec::new(),
                logical_root,
            };
        };

        for decl in &view.declarations {
            let name = &decl.admitted_name;
            let new_stmt = expr_digest(&decl.info.constant_val().type_);
            let new_val = constant_value_expr(&decl.info).map(expr_digest);
            if let Some(old_entry) = graph.get_active(name) {
                if old_entry.record.statement_hash != new_stmt {
                    changed_roots.push((
                        old_entry.record.hash,
                        name.clone(),
                        ChangeClass::Interface,
                    ));
                } else if old_entry.value_hash != new_val {
                    let cls = if old_entry.record.body_class == BodyClass::Theorem {
                        ChangeClass::Proof
                    } else {
                        ChangeClass::Body
                    };
                    changed_roots.push((old_entry.record.hash, name.clone(), cls));
                }
            } else {
                // Brand-new declaration in modified module: anchor conservatively on module's first decl if present.
                if let Some(anchor) = graph
                    .active_entries()
                    .find(|e| e.module_name.as_ref() == Some(&mod_name))
                {
                    changed_roots.push((anchor.record.hash, name.clone(), ChangeClass::Interface));
                }
            }
        }
    }

    if changed_roots.is_empty() {
        // Source bytes changed (e.g. comments/whitespace), but EVERY declaration's semantic hash is unchanged!
        let all_ref: Vec<String> = graph
            .active_entries()
            .map(|e| e.record.name.to_display_string())
            .collect();
        return NativeLedgerSummary {
            decision: "early-cutoff",
            reason: "source edit produced zero semantic declaration hash changes (comment/whitespace early cutoff)".to_owned(),
            changed_declarations: Vec::new(),
            reference_file_cone_decls: all_ref.clone(),
            native_true_cone_decls: Vec::new(),
            bypassed_decls: all_ref,
            logical_root,
        };
    }

    // 3. Query `LedgerGraph::explain_rebuild` for every changed root and compute union cones!
    let mut ref_cone: BTreeSet<String> = BTreeSet::new();
    let mut native_cone: BTreeSet<String> = BTreeSet::new();
    let mut changed_names: Vec<String> = Vec::new();
    let mut all_proof_or_body = true;

    for (root_digest, name, cls) in &changed_roots {
        changed_names.push(name.to_display_string());
        if !matches!(cls, ChangeClass::Proof | ChangeClass::Body) {
            all_proof_or_body = false;
        }
        if let Ok(dual) = graph.explain_rebuild(
            *root_digest,
            *cls,
            None,
            name,
            LedgerLimits::default(),
            &mut || false,
        ) {
            for r in dual.reference_file_cone {
                ref_cone.insert(r.to_display_string());
            }
            for n in dual.native_true_cone {
                native_cone.insert(n.to_display_string());
            }
        }
    }
    let bypassed: Vec<String> = ref_cone.difference(&native_cone).cloned().collect();
    let ref_vec: Vec<String> = ref_cone.into_iter().collect();
    let nat_vec: Vec<String> = native_cone.into_iter().collect();

    let (decision, reason) = if all_proof_or_body
        && nat_vec.len() == changed_names.len()
        && !bypassed.is_empty()
    {
        (
            "early-cutoff",
            format!(
                "proof/body-only edit stopped at {} declaration(s); bypassed {} downstream declaration(s)",
                nat_vec.len(),
                bypassed.len()
            ),
        )
    } else if !bypassed.is_empty() {
        (
            "true-cone-rebuild",
            format!(
                "true dependency cone rebuilds {} of {} file-cone declaration(s) ({} bypassed)",
                nat_vec.len(),
                ref_vec.len(),
                bypassed.len()
            ),
        )
    } else {
        (
            "true-cone-rebuild",
            format!(
                "true dependency cone rebuilds {} declaration(s)",
                nat_vec.len()
            ),
        )
    };

    NativeLedgerSummary {
        decision,
        reason,
        changed_declarations: changed_names,
        reference_file_cone_decls: ref_vec,
        native_true_cone_decls: nat_vec,
        bypassed_decls: bypassed,
        logical_root,
    }
}

fn optional(value: &Option<String>) -> String {
    value.as_deref().map_or("null".to_owned(), json_string)
}

fn changed_json(rows: &[Changed]) -> String {
    rows.iter()
        .map(|row| {
            format!(
                "{{\"module\":{},\"kind\":{},\"subject\":{},\"old\":{},\"new\":{}}}",
                json_string(&row.module),
                json_string(row.kind),
                json_string(&row.subject),
                optional(&row.old),
                optional(&row.new)
            )
        })
        .collect::<Vec<_>>()
        .join(",")
}

fn changed_text(rows: &[Changed]) -> String {
    if rows.is_empty() {
        return "(none)\n".to_owned();
    }
    let show = |value: &Option<String>| value.clone().unwrap_or_else(|| "(absent)".to_owned());
    rows.iter()
        .enumerate()
        .map(|(index, row)| {
            format!(
                "{}{} {}: {} -> {}\n",
                if index == 0 {
                    ""
                } else {
                    "                      "
                },
                row.kind,
                row.subject,
                show(&row.old),
                show(&row.new)
            )
        })
        .collect()
}

fn render(report: &Report, json: bool) -> String {
    let reasons = |reasons: &[String]| {
        reasons
            .iter()
            .map(|reason| json_string(reason))
            .collect::<Vec<_>>()
            .join(",")
    };
    if json {
        let modules = report
            .modules
            .iter()
            .map(|module| {
                format!(
                    "{{\"name\":{},\"reference_decision\":{},\"propagates\":{},\"reasons\":[{}]}}",
                    json_string(&module.name),
                    json_string(module.decision.as_str()),
                    module.propagates,
                    reasons(&module.reasons)
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        let (native_decision, native_reason, ledger_extra) = match &report.native_ledger {
            None => ("unavailable", "no Ledger records", String::new()),
            Some(l) => (
                l.decision,
                l.reason.as_str(),
                format!(
                    ",\"native_ledger\":{{\"changedDeclarations\":[{}],\"referenceFileConeDecls\":[{}],\"nativeTrueConeDecls\":[{}],\"bypassedDecls\":[{}],\"logicalRoot\":{}}}",
                    reasons(&l.changed_declarations),
                    reasons(&l.reference_file_cone_decls),
                    reasons(&l.native_true_cone_decls),
                    reasons(&l.bypassed_decls),
                    json_string(&l.logical_root),
                ),
            ),
        };
        format!(
            "{{\"schema\":\"fln.build-explain/2\",\"status\":{},\"package\":{},\"snapshot\":{},\"posture\":{},\"module_records\":{},\"target\":{},\"reference_model\":\"file-cone\",\"reference_decision\":{},\"reasons\":[{}],\"native_decision\":{},\"native_reason\":{}{ledger_extra},\"changed_inputs\":[{}],\"changed_outputs\":[{}],\"modules\":[{modules}]}}\n",
            json_string(if report.decision == Decision::Unknown {
                "incomplete"
            } else {
                "success"
            }),
            json_string(&report.package),
            json_string(&report.snapshot),
            json_string(&report.posture),
            json_string(&report.records),
            optional(&report.target),
            json_string(report.decision.as_str()),
            reasons(&report.decision_reasons),
            json_string(native_decision),
            json_string(native_reason),
            changed_json(&report.changed),
            changed_json(&report.outputs),
        )
    } else {
        let width = report
            .modules
            .iter()
            .map(|module| module.name.len())
            .max()
            .unwrap_or(0);
        let modules: String = report
            .modules
            .iter()
            .map(|module| {
                let reasons = if module.reasons.is_empty() {
                    String::new()
                } else {
                    format!(": {}", module.reasons.join("; "))
                };
                format!(
                    "    {:width$}  {}{reasons}\n",
                    module.name,
                    module.decision.as_str()
                )
            })
            .collect();
        let decision = if report.decision_reasons.is_empty() {
            report.decision.as_str().to_owned()
        } else {
            format!(
                "{} ({})",
                report.decision.as_str(),
                report.decision_reasons.join("; ")
            )
        };
        let native_line = match &report.native_ledger {
            None => "unavailable (no Ledger records)".to_owned(),
            Some(l) => format!("{} ({})", l.decision, l.reason),
        };
        format!(
            "{} (package: {})\n  Snapshot:           {} (posture {}, module records {})\n  Reference decision: {decision}\n  Native decision:    {native_line}\n  Changed inputs:     {}  Changed outputs:    {}  Modules:\n{modules}",
            match &report.target {
                Some(target) => format!("Target: {target}"),
                None => "Targets: the recorded build's".to_owned(),
            },
            report.package,
            report.snapshot,
            report.posture,
            report.records,
            changed_text(&report.changed),
            changed_text(&report.outputs),
        )
    }
}

/// `fln build explain [--dir D] [TARGET]`. Exit 0 with a decision; exit 5 when no
/// snapshot exists, exit 3 for a resource stop, or exit 5 when an
/// input cannot be read (the report still says which); exit 1 on a refused input.
pub(crate) fn explain(
    directory: Option<&Path>,
    target: Option<&str>,
    budget: SourceBudget,
    json: bool,
) -> MultiplexerOutput {
    match explain_report(directory.unwrap_or(Path::new(".")), target, budget) {
        Ok(report) => {
            let mut output = MultiplexerOutput::success(render(&report, json));
            if report.decision == Decision::Unknown {
                output.exit_code = 5;
            }
            output
        }
        Err(Refusal::Unavailable(detail)) => {
            let text = if json {
                format!(
                    "{{\"schema\":\"fln.build-explain/2\",\"status\":\"unsupported\",\"error\":{}}}\n",
                    json_string(&detail)
                )
            } else {
                format!("fln build explain: unsupported: {detail}\n")
            };
            MultiplexerOutput::failure(text, 5)
        }
        Err(Refusal::Failure(failure)) if failure.class == "resource" => {
            failure.render_as(json, "fln.build-explain/2", "fln build explain")
        }
        Err(Refusal::Failure(failure)) => {
            let text = if json {
                format!(
                    "{{\"schema\":\"fln.build-explain/2\",\"status\":\"error\",\"class\":{},\"error\":{}}}\n",
                    json_string(failure.class),
                    json_string(&failure.detail)
                )
            } else {
                format!("fln build explain: {}: {}\n", failure.class, failure.detail)
            };
            MultiplexerOutput::failure(text, 1)
        }
    }
}
