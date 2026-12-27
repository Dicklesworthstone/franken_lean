//! Imported-macro source commands over the same captured artifact closure.
//! The census remains pinned, every registration must validate, and no ambient
//! search root can supply code for an artifact selected from another root.
use super::*;
use fln::imported_ir::VerifiedPartition;
use fln::imported_macros::registrations::{
    MacroAttempt, MacroCompilationInputs, MacroRegistryLimits, MacroTreeLimits,
};
use fln::imported_macros::{MacroContext, MacroState};
use fln::source_check::modules::SourceModuleDeferredMacroInputs;
use fln::source_check::modules::imported::{
    SourceOleanImportLimits, discover_extension_candidates,
};
use std::collections::BTreeSet;
use std::sync::Arc;

const DEFAULT_IR_BYTES: usize = 64 * 1024 * 1024;
const MAX_PARTITION_BYTES: usize = 64 * 1024 * 1024;
const MAX_REPORT_BYTES: usize = 16 * 1024 * 1024;

/// One fully verified policy per editor worker. The file is read under the
/// normal byte bound on every request, including hits and path changes.
#[derive(Default)]
pub(in crate::source_check) struct PartitionCache {
    verified: Option<(Vec<u8>, Arc<VerifiedPartition>)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Config {
    partition: PathBuf,
    max_bytes: usize,
    syntax_modules: Vec<Name>,
}

/// Whether checking over these import roots can involve imported user macros: an explicit
/// policy, or a root outside the toolchain. When not, `resolve_artifact_macros` answers `None`
/// from the roots alone.
pub(in crate::source_check) fn may_apply(roots: &[Name]) -> Result<bool, Failure> {
    Ok(Config::from_environment()?.is_some() || roots_may_provide_user_extensions(roots)?)
}

impl Config {
    /// Explicit overrides preserve their existing argument grammar and fail
    /// closed. Default policy discovery happens only after capturing imports.
    pub(in crate::source_check) fn from_environment() -> Result<Option<Self>, Failure> {
        Self::environment(
            std::env::var_os("FLN_MACRO_PARTITION"),
            std::env::var_os("FLN_SYNTAX_MODULES"),
        )
    }

    fn discover() -> Result<Option<Self>, Failure> {
        if let Some(sysroot) = std::env::var_os("LEAN_SYSROOT")
            && !sysroot.is_empty()
        {
            return Self::discover_at([
                PathBuf::from(sysroot).join("share/franken_lean/builtin_partition.tsv")
            ]);
        }
        let mut candidates = Vec::new();
        if let Ok(executable) = std::env::current_exe() {
            if let Ok(installation) = crate::derive_lean_installation_paths(&executable) {
                candidates.push(
                    installation
                        .prefix
                        .join("share/franken_lean/builtin_partition.tsv"),
                );
            }
            if let Some(checkout) = crate::doctor_checkout_root(&executable) {
                candidates.push(checkout.join("contracts/builtin_partition.tsv"));
            }
        }
        if let Ok(directory) = std::env::current_dir()
            && let Some(checkout) = crate::doctor_checkout_root(&directory)
        {
            candidates.push(checkout.join("contracts/builtin_partition.tsv"));
        }
        Self::discover_at(candidates)
    }

    fn discover_at(candidates: impl IntoIterator<Item = PathBuf>) -> Result<Option<Self>, Failure> {
        for partition in candidates {
            let metadata = match std::fs::symlink_metadata(&partition) {
                Ok(metadata) => metadata,
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => continue,
                Err(error) => return Err(Failure::io(&partition, error)),
            };
            if !metadata.is_file() {
                return Err(Failure::input(format!(
                    "{} is not a regular pinned imported-macro census",
                    partition.display()
                )));
            }
            return Ok(Some(Self {
                partition,
                max_bytes: DEFAULT_IR_BYTES,
                syntax_modules: Vec::new(),
            }));
        }
        Ok(None)
    }

    fn partition_bytes(&self) -> Result<Vec<u8>, Failure> {
        read_bounded(
            &self.partition,
            MAX_PARTITION_BYTES,
            "pinned imported-macro census",
        )
        .map_err(read_failure)
    }

    fn verified_partition(
        bytes: Vec<u8>,
        cache: Option<&mut PartitionCache>,
    ) -> Result<Arc<VerifiedPartition>, Failure> {
        if let Some((prior, partition)) = cache.as_ref().and_then(|cache| cache.verified.as_ref())
            && prior == &bytes
        {
            return Ok(Arc::clone(partition));
        }
        let partition = VerifiedPartition::from_pinned_tsv(partition_text(&bytes)?)
            .map_err(partition_failure)?;
        let partition = Arc::new(partition);
        if let Some(cache) = cache {
            cache.verified = Some((bytes, Arc::clone(&partition)));
        }
        Ok(partition)
    }

    fn environment(
        partition: Option<OsString>,
        syntax: Option<OsString>,
    ) -> Result<Option<Self>, Failure> {
        let Some(partition) = partition else {
            if syntax.is_some() {
                return Err(Failure::input(
                    "FLN_SYNTAX_MODULES requires FLN_MACRO_PARTITION",
                ));
            }
            return Ok(None);
        };
        if partition.is_empty() {
            return Err(Failure::input("FLN_MACRO_PARTITION requires a census path"));
        }
        let syntax_modules = syntax
            .map(|syntax| {
                let syntax = syntax.to_str().ok_or_else(|| {
                    Failure::input("FLN_SYNTAX_MODULES requires UTF-8 module names")
                })?;
                syntax
                    .split(',')
                    .map(|name| {
                        syntax_module(std::ffi::OsStr::new(name.trim())).map_err(|detail| {
                            Failure::input(format!("FLN_SYNTAX_MODULES: {detail}"))
                        })
                    })
                    .collect::<Result<Vec<_>, _>>()
            })
            .transpose()?
            .unwrap_or_default();
        Ok(Some(Self {
            partition: PathBuf::from(partition),
            max_bytes: DEFAULT_IR_BYTES,
            syntax_modules,
        }))
    }

    pub(in crate::source_check) fn take(
        arguments: Vec<OsString>,
    ) -> Result<(Vec<OsString>, Option<Self>), UsageError> {
        let mut partition = None;
        let mut max_bytes = None;
        let mut syntax_modules = Vec::new();
        let mut kept = Vec::with_capacity(arguments.len());
        let mut options = true;
        let mut arguments = arguments.into_iter();
        while let Some(argument) = arguments.next() {
            if options && argument == "--" {
                options = false;
                kept.push(argument);
                continue;
            }
            let option = if options && argument == "--imported-macros" {
                Some(("--imported-macros", None))
            } else if options && argument == "--macro-max-bytes" {
                Some(("--macro-max-bytes", None))
            } else if options && argument == "--imported-syntax" {
                Some(("--imported-syntax", None))
            } else if options {
                argument.to_str().and_then(|text| {
                    text.strip_prefix("--imported-macros=")
                        .map(|value| ("--imported-macros", Some(OsString::from(value))))
                        .or_else(|| {
                            text.strip_prefix("--macro-max-bytes=")
                                .map(|value| ("--macro-max-bytes", Some(OsString::from(value))))
                        })
                        .or_else(|| {
                            text.strip_prefix("--imported-syntax=")
                                .map(|value| ("--imported-syntax", Some(OsString::from(value))))
                        })
                })
            } else {
                None
            };
            let Some((option, inline)) = option else {
                kept.push(argument);
                continue;
            };
            let value = inline
                .or_else(|| arguments.next())
                .ok_or_else(|| UsageError(format!("{option} requires a following value")))?;
            if option == "--imported-macros" {
                if partition.is_some() {
                    return Err(UsageError(
                        "--imported-macros may be supplied at most once".to_owned(),
                    ));
                }
                if value.is_empty() {
                    return Err(UsageError(
                        "--imported-macros requires a census path".to_owned(),
                    ));
                }
                partition = Some(PathBuf::from(value));
            } else if option == "--imported-syntax" {
                syntax_modules.push(
                    syntax_module(&value)
                        .map_err(|detail| UsageError(format!("--imported-syntax: {detail}")))?,
                );
            } else {
                if max_bytes.is_some() {
                    return Err(UsageError(
                        "--macro-max-bytes may be supplied at most once".to_owned(),
                    ));
                }
                max_bytes = Some(
                    value
                        .to_str()
                        .and_then(|value| value.parse::<u64>().ok())
                        .and_then(|value| usize::try_from(value).ok())
                        .ok_or_else(|| {
                            UsageError(
                                "--macro-max-bytes requires a non-negative byte count".to_owned(),
                            )
                        })?,
                );
            }
        }
        if max_bytes.is_some() && partition.is_none() {
            return Err(UsageError(
                "--macro-max-bytes requires --imported-macros".to_owned(),
            ));
        }
        if !syntax_modules.is_empty() && partition.is_none() {
            return Err(UsageError(
                "--imported-syntax requires --imported-macros".to_owned(),
            ));
        }
        Ok((
            kept,
            partition.map(|partition| Self {
                partition,
                max_bytes: max_bytes.unwrap_or(DEFAULT_IR_BYTES),
                syntax_modules,
            }),
        ))
    }
}

fn syntax_module(value: &std::ffi::OsStr) -> Result<Name, &'static str> {
    let invalid = "expected one imported module name";
    let value = value.to_str().ok_or(invalid)?;
    if value.is_empty() || value.chars().any(char::is_control) {
        return Err(invalid);
    }
    // Reuse the import grammar so quoted and structural names match the names
    // in checked receipts. A selector cannot introduce another directive/body.
    let source = format!("prelude\nimport {value}\n");
    let mut header = parse_source_header(source.as_bytes()).map_err(|_| invalid)?;
    if header.imports.len() != 1 || header.body_start.0 != source.len() {
        return Err(invalid);
    }
    Ok(header.imports.remove(0))
}

/// Code and policy captured before admission; the receipt later supplies the
/// authoritative module owners and complete macro registration journals.
pub(in crate::source_check) struct Prepared {
    pub(super) sidecar_inputs: Option<fln::SourceMacroInputs>,
    pub(super) partition_path: PathBuf,
    partition: Arc<VerifiedPartition>,
    modules: Vec<fln::IrModule>,
    names: Vec<Name>,
    bytes: usize,
    syntax_modules: Vec<Name>,
}

/// Closure provenance for attempted macro dispatch, not a dynamic call trace.
pub(in crate::source_check) struct Report {
    pub(in crate::source_check) attempts: usize,
    pub(in crate::source_check) vm_steps: u64,
    pub(in crate::source_check) syntax_visits: u64,
    ir_bytes: usize,
    linked_json: String,
}

impl Report {
    pub(in crate::source_check) fn from_attempts(
        ir_bytes: usize,
        attempts: &[MacroAttempt],
        vm_steps: u64,
        syntax_visits: u64,
    ) -> Result<Self, Failure> {
        let mut reference = BTreeSet::new();
        let mut native = BTreeSet::new();
        for attempt in attempts {
            reference.extend(
                attempt
                    .reference_functions
                    .iter()
                    .map(|function| &function.name),
            );
            native.extend(attempt.native_functions.iter().map(String::as_str));
        }
        let mut linked_json = String::new();
        push_report(&mut linked_json, ",\"linkedReferenceFunctions\":[")?;
        for (index, name) in reference.into_iter().enumerate() {
            if index != 0 {
                push_report(&mut linked_json, ",")?;
            }
            push_report(
                &mut linked_json,
                &format!(
                    "{{\"name\":{},\"producer\":\"reference\"}}",
                    json_string(&name.to_display_string())
                ),
            )?;
        }
        push_report(&mut linked_json, "],\"linkedNativeFunctions\":[")?;
        for (index, name) in native.into_iter().enumerate() {
            if index != 0 {
                push_report(&mut linked_json, ",")?;
            }
            push_report(&mut linked_json, &json_string(name))?;
        }
        push_report(&mut linked_json, "]")?;
        Ok(Self {
            attempts: attempts.len(),
            vm_steps,
            syntax_visits,
            ir_bytes,
            linked_json,
        })
    }

    pub(in crate::source_check) fn json(&self) -> String {
        format!(
            ",\"importedMacros\":{{\"producer\":\"reference\",\"attempts\":{},\"vmSteps\":{},\"syntaxVisits\":{},\"irBytes\":{}{}}}",
            self.attempts, self.vm_steps, self.syntax_visits, self.ir_bytes, self.linked_json
        )
    }

    pub(in crate::source_check) fn sentence(&self) -> String {
        format!(
            "Imported macros: {} dispatch attempts, {} VM steps; linked user/library code produced by the Reference.",
            self.attempts, self.vm_steps
        )
    }
}

fn push_report(output: &mut String, text: &str) -> Result<(), Failure> {
    if output
        .len()
        .checked_add(text.len())
        .is_none_or(|length| length > MAX_REPORT_BYTES)
    {
        return Err(Failure::resource("imported macro report exceeds 16 MiB"));
    }
    output
        .try_reserve(text.len())
        .map_err(|_| Failure::resource("could not reserve imported macro report"))?;
    output.push_str(text);
    Ok(())
}

fn read_failure(error: BoundedReadFailure) -> Failure {
    Failure::new(error.class(), &error.to_string(), false, error.exit_code())
}

/// Both parts of a macro module are optional on disk. Only a missing
/// path counts as absent. Reject a non-file at the selected provider.
fn macro_artifact_present(path: &Path, kind: &str) -> Result<bool, Failure> {
    match std::fs::symlink_metadata(path) {
        Ok(metadata) if metadata.is_file() => Ok(true),
        Ok(_) => Err(Failure::input(format!(
            "{} is not a regular imported-macro {kind} file",
            path.display()
        ))),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(error) => Err(Failure::io(path, error)),
    }
}

fn partition_text(bytes: &[u8]) -> Result<&str, Failure> {
    std::str::from_utf8(bytes)
        .map_err(|error| policy_failure(format!("imported-macro census: {error}")))
}

/// A positive lookup only. The generated TSV quotes each structural key a
/// second time. Match the entire field, never a display name or a prefix.
/// Misses (including ancestors and alternate escapes) require the full index.
/// The caller still authenticates *all* bytes before acting on a match.
fn contains_registration_keys<'a>(text: &str, names: impl Iterator<Item = &'a Name>) -> bool {
    let mut pending = BTreeSet::new();
    let mut remaining = text.len();
    for name in names {
        let Some(key) = crate::imported_ir::declaration_key(name) else {
            return false;
        };
        let field = crate::json_string(&key);
        // Repeated journal entries cannot justify an unbounded scratch index.
        let Some(left) = remaining.checked_sub(field.len()) else {
            return false;
        };
        remaining = left;
        pending.insert(field);
    }
    for line in text.lines() {
        if pending.is_empty() {
            break;
        }
        if let Some(row) = line.strip_prefix("partition\t")
            && let Some((field, _)) = row.split_once('\t')
        {
            pending.remove(field);
        }
    }
    pending.is_empty()
}

fn verified_registrations<'a>(
    text: &str,
    names: impl Iterator<Item = &'a Name>,
) -> Result<bool, Failure> {
    if !contains_registration_keys(text, names) {
        return Ok(false);
    }
    VerifiedPartition::verify_pinned_digest(text).map_err(partition_failure)?;
    Ok(true)
}

fn partition_failure(error: fln::imported_ir::IrExecutionError) -> Failure {
    if error.is_resource() {
        Failure::resource(error.to_string())
    } else {
        policy_failure(error.to_string())
    }
}

fn policy_failure(detail: impl Into<String>) -> Failure {
    let detail = detail.into();
    Failure::new("policy-refusal", &detail, false, 1)
}

fn census_ancestor(partition: &VerifiedPartition, name: &Name) -> bool {
    let mut current = name.clone();
    loop {
        if partition.classify(&current).is_some() {
            return true;
        }
        let parent = current.parent();
        if parent == current {
            return false;
        }
        current = parent;
    }
}

fn owned_ancestor(owners: &BTreeSet<&Name>, name: &Name) -> bool {
    let mut current = name.clone();
    loop {
        if owners.contains(&current) {
            return true;
        }
        let parent = current.parent();
        if parent == current {
            return false;
        }
        current = parent;
    }
}

pub(in crate::source_check) fn roots_may_provide_user_extensions(
    roots: &[Name],
) -> Result<bool, Failure> {
    if roots.is_empty() {
        return Ok(false);
    }
    let search = super::olean_search_path();
    for root in roots {
        if super::find_olean(&search, root)?.is_none() {
            return Ok(false);
        }
    }
    if !super::search_has_non_toolchain_olean(&search) {
        return Ok(false);
    }
    Ok(Config::discover()?.is_some())
}

fn discovery_limits(module_count: usize) -> SourceOleanImportLimits {
    let mut limits = SourceOleanImportLimits::new(fln::OleanCheckLimits::new(
        MAX_OLEAN_BYTES,
        fln::Budget::for_stack_bytes(OLEAN_CHECK_KERNEL_STACK_BYTES),
    ));
    // Capture one bounded batch at a time. The consumer still charges bytes
    // and decodes registrations in dependency order, including the first error.
    if module_count > 1 {
        limits.read_jobs = fln::OleanFrontierJobs {
            threads: crate::default_import_jobs(),
            worker_stack_bytes: OLEAN_CHECK_KERNEL_STACK_BYTES,
        };
    }
    limits
}

impl Loaded {
    /// Every source door calls this before it parses a body.
    pub(in crate::source_check) fn resolve_macros(
        &self,
        config: Option<&Config>,
        bind_sidecar: bool,
    ) -> Result<Option<Prepared>, Failure> {
        // The pin reads every import before any command and stops when one fails
        // (`Lean/Language/Lean.lean:505-506`), so an unreadable `.olean` is the error
        // even when the body cannot parse. Discovery below reads the closure only
        // when a census is installed; reading it here keeps the order from depending
        // on that. Reading admits nothing, and admission reuses the memoized closure.
        self.oleans()?;
        if let Some(config) = config {
            return self.prepare_macros(config, bind_sidecar).map(Some);
        }
        if !matches!(&self.inputs, Inputs::Modules { .. }) {
            return Ok(None);
        }
        self.resolve_artifact_macros(None, bind_sidecar, None, None, None)
    }

    /// Select user-owned extension journals from the captured closure. Merely
    /// installing a policy must not replace native Init handling or disable
    /// source records for files that do not import user extensions.
    pub(in crate::source_check) fn resolve_artifact_macros(
        &self,
        config: Option<&Config>,
        bind_sidecar: bool,
        cache: Option<&mut PartitionCache>,
        builtin_only: Option<&mut bool>,
        library: Option<&mut CompleteLibrary>,
    ) -> Result<Option<Prepared>, Failure> {
        if let Some(config) = config {
            return self
                .prepare_artifact_macros(config, bind_sidecar, cache)
                .map(Some);
        }
        if !self.has_external_imports() || !roots_may_provide_user_extensions(&self.olean_roots)? {
            return Ok(None);
        }
        let Some(mut config) = Config::discover()? else {
            return Ok(None);
        };
        // The import closure first: an unreadable import is the header's error, as at the pin,
        // and verifying the census costs seconds that a refused import never needs.
        let oleans = self.oleans()?;
        if oleans.is_empty() {
            return Ok(None);
        }
        let bytes = config.partition_bytes()?;
        // Lake already matched the ordered roots and every object part.
        // Only the absence of user registrations is reusable. Re-read and
        // verify the installed census even on that path. Explicit policies
        // and worlds with user macros always recapture executable inputs.
        if builtin_only.as_deref() == Some(&true) {
            VerifiedPartition::verify_pinned_digest(partition_text(&bytes)?)
                .map_err(partition_failure)?;
            return Ok(None);
        }
        let limits = discovery_limits(oleans.len());
        let saved = library.and_then(|library| {
            // Lake's admission allows more roots than automatic discovery.
            // Enforce both before reusing the admission's validated journals.
            if self.olean_roots.len() > limits.max_roots {
                return None;
            }
            let resolved = reuse::Resolved::new_with_base_image(library.posture, true);
            let modules: Vec<_> = oleans.iter().map(OleanImport::digests).collect();
            let imports: Vec<_> = oleans
                .iter()
                .map(|olean| olean.imports.as_slice())
                .collect();
            let (receipt, report, candidates) =
                fln::source_check::modules::reuse::try_discover_complete_image(
                    fln::source_check::modules::reuse::DigestedClosure {
                        modules: &modules,
                        imports: &imports,
                        roots: &self.olean_roots,
                        options: &fln::KVMap::new(),
                        limits: SourceOleanImportLimits {
                            max_roots: MAX_IMPORTS,
                            ..limits
                        },
                        program: None,
                    },
                    resolved.request(),
                )?;
            library.image = Some(Box::new((receipt, report)));
            Some(candidates)
        });
        let candidates = match saved {
            Some(candidates) => Ok(candidates),
            None => {
                let inputs = oleans::inputs(oleans)?;
                discover_extension_candidates(&inputs, &self.olean_roots, limits)
            }
        };
        // One-shot discovery needs no execution capability if every
        // registration belongs to the census. Editor workers keep their
        // verified index. Policy errors still precede journal errors.
        if cache.is_none()
            && let Ok(rows) = &candidates
            && verified_registrations(partition_text(&bytes)?, rows.declarations())?
        {
            if let Some(builtin_only) = builtin_only {
                *builtin_only = true;
            }
            return Ok(None);
        }
        let partition = Config::verified_partition(bytes, cache)?;
        config.syntax_modules = candidates
            .map_err(metadata::failure)?
            .user_modules(&partition);
        if config.syntax_modules.is_empty() {
            if let Some(builtin_only) = builtin_only {
                *builtin_only = true;
            }
            return Ok(None);
        }
        self.capture_macro_ir(&config, partition, bind_sidecar)
            .map(Some)
    }

    pub(in crate::source_check) fn prepare_macros(
        &self,
        config: &Config,
        bind_sidecar: bool,
    ) -> Result<Prepared, Failure> {
        if !matches!(&self.inputs, Inputs::Modules { .. }) || self.oleans()?.is_empty() {
            return Err(Failure::input(
                "--imported-macros requires one source entry with an external .olean import",
            ));
        }
        self.prepare_artifact_macros(config, bind_sidecar, None)
    }

    /// Build front doors already hold a separately validated source graph. They
    /// need the same policy and exact companion paths without manufacturing a
    /// second source entry just to load its external executable inputs.
    fn prepare_artifact_macros(
        &self,
        config: &Config,
        bind_sidecar: bool,
        cache: Option<&mut PartitionCache>,
    ) -> Result<Prepared, Failure> {
        if self.oleans()?.is_empty() {
            return Err(Failure::input(
                "imported macros require an external .olean import",
            ));
        }
        let partition = Config::verified_partition(config.partition_bytes()?, cache)?;
        self.capture_macro_ir(config, partition, bind_sidecar)
    }

    fn capture_macro_ir(
        &self,
        config: &Config,
        partition: Arc<VerifiedPartition>,
        bind_sidecar: bool,
    ) -> Result<Prepared, Failure> {
        let mut sidecar_inputs =
            bind_sidecar.then(|| fln::SourceMacroInputs::new(&config.syntax_modules));
        let mut modules = Vec::new();
        let mut names = Vec::new();
        let mut total = 0usize;
        for artifact in self.oleans()? {
            let path = artifact.artifact_path().with_extension("ir");
            if !macro_artifact_present(&path, "IR")? {
                continue;
            }
            let remaining = config.max_bytes.saturating_sub(total);
            let bytes =
                read_bounded_cumulative(&path, &mut total, config.max_bytes, "imported-macro IR")
                    .map_err(read_failure)?;
            let sig_path = artifact.artifact_path().with_extension("ir.sig");
            let sig = if macro_artifact_present(&sig_path, "IR signature")? {
                let sig_bytes = read_bounded_cumulative(
                    &sig_path,
                    &mut total,
                    config.max_bytes,
                    "imported-macro IR sig",
                )
                .map_err(read_failure)?;
                Some(sig_bytes)
            } else {
                None
            };
            let module =
                fln::imported_ir::decode_ir_artifact_with_sig(&bytes, sig.as_deref(), remaining)
                    .map_err(|error| {
                        Failure::new(
                            if error.is_resource() {
                                "resource"
                            } else {
                                "codec"
                            },
                            &format!("{}: {error}", path.display()),
                            false,
                            if error.is_resource() { 3 } else { 1 },
                        )
                    })?;
            if let Some(inputs) = &mut sidecar_inputs {
                inputs.capture_ir(&artifact.name, &bytes, sig.as_deref());
            }
            modules.push(module);
            names.push(artifact.name.clone());
        }
        Ok(Prepared {
            sidecar_inputs,
            partition_path: config.partition.clone(),
            partition,
            modules,
            names,
            bytes: total,
            syntax_modules: config.syntax_modules.clone(),
        })
    }
}

impl Prepared {
    pub(in crate::source_check) fn has_imported_syntax(&self) -> bool {
        !self.syntax_modules.is_empty()
    }

    pub(in crate::source_check) fn enable_syntax(
        &self,
        receipt: &mut SourceOleanImport,
    ) -> Result<(), Failure> {
        if self.has_imported_syntax() {
            receipt
                .enable_imported_syntax(
                    &self.syntax_modules,
                    fln::imported_parsers::ParserRegistryLimits::default(),
                )
                .map_err(|error| {
                    Failure::new(
                        if error.is_resource() {
                            "resource"
                        } else {
                            "capability"
                        },
                        &error.to_string(),
                        false,
                        if error.is_resource() { 3 } else { 5 },
                    )
                })?;
        }
        Ok(())
    }

    fn users(&self, receipt: &SourceOleanImport) -> Result<BTreeSet<Name>, Failure> {
        let mut users = BTreeSet::new();
        for (name, code) in self.names.iter().zip(&self.modules) {
            let Some(owner_refs) = receipt.owned_constant_names(name) else {
                return Err(Failure::input(format!(
                    "imported-macro IR has no checked owner module {}",
                    name.to_display_string()
                )));
            };
            let owners: BTreeSet<&Name> = owner_refs;
            for declaration in &code.decls {
                if let fln::IrDecl::Function { name, .. } = declaration
                    && !census_ancestor(&self.partition, name)
                    && owned_ancestor(&owners, name)
                {
                    // An actual admitted owner (or its compiler-generated
                    // descendant) grants user classification, never a module's
                    // spelling. The compiler still rejects native-row overrides.
                    users.insert(name.clone());
                }
            }
        }
        Ok(users)
    }

    /// Move the captured code into the shared deferred registry without cloning
    /// the imported closure. Keep its byte count available for the final report.
    pub(in crate::source_check) fn into_inputs(
        self,
        receipt: &SourceOleanImport,
        vm: Option<fln::VmExecutionLimits>,
    ) -> Result<(SourceModuleDeferredMacroInputs, usize), Failure> {
        let users = self.users(receipt)?;
        let mut limits = MacroTreeLimits::default();
        if let Some(vm) = vm {
            limits.dispatch.execution.vm = vm;
        }
        Ok((
            SourceModuleDeferredMacroInputs {
                compilation: MacroCompilationInputs::new(self.modules, self.partition, users),
                registry_limits: MacroRegistryLimits::default(),
                context: MacroContext {
                    quotation_context: Name::anonymous(),
                    current_macro_scope: 0,
                    current_recursion_depth: 0,
                    max_recursion_depth: 1000,
                },
                state: MacroState::default(),
                limits,
            },
            self.bytes,
        ))
    }

    pub(in crate::source_check) fn check(
        self,
        loaded: &Loaded,
        base: Option<&mut OleanBase>,
        limits: SourceModuleCheckLimits,
    ) -> Result<Outcome<(SourceFileCheck, Report)>, Failure> {
        let Inputs::Modules { names, sources } = &loaded.inputs else {
            return Err(Failure::input(
                "imported macros require a named source module",
            ));
        };
        let base = base.ok_or_else(|| {
            Failure::input("imported macros require an admitted artifact receipt")
        })?;
        self.enable_syntax(&mut base.receipt)?;
        let (macro_inputs, ir_bytes) = self.into_inputs(&base.receipt, None)?;
        let inputs = names
            .iter()
            .zip(sources)
            .map(|(name, source)| SourceModuleInput { name, source })
            .collect::<Vec<_>>();
        let result = base
            .receipt
            .check_source_modules_with_deferred_imported_macros(
                &inputs,
                &names[0],
                &fln::KVMap::new(),
                limits,
                macro_inputs,
                None,
            );
        let report = Report::from_attempts(
            ir_bytes,
            &result.attempts,
            result.completed_vm_usage.steps,
            result.tree_usage.visits,
        )?;
        match result.outcome {
            Outcome::Complete(Ok(result)) => Ok(Outcome::Complete((result.checked, report))),
            Outcome::Complete(Err(error)) => {
                let (class, authority, exit) = error.disposition();
                Err(Failure::new(class, &error.to_string(), authority, exit))
            }
            Outcome::Inconclusive(reason) => Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => Ok(Outcome::InternalFault(fault)),
        }
    }
}

/// Preserve the library's inconclusive and fault variants at the command boundary.
pub(in crate::source_check) fn result<T, E>(
    outcome: Outcome<Result<T, E>>,
) -> Result<Outcome<T>, E> {
    match outcome {
        Outcome::Complete(Ok(value)) => Ok(Outcome::Complete(value)),
        Outcome::Complete(Err(error)) => Err(error),
        Outcome::Inconclusive(reason) => Ok(Outcome::Inconclusive(reason)),
        Outcome::InternalFault(fault) => Ok(Outcome::InternalFault(fault)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn discovery_scales_only_the_readers_and_keeps_the_closure_budget() {
        let single = discovery_limits(1);
        assert_eq!(single.read_jobs, fln::OleanFrontierJobs::SERIAL);
        let many = discovery_limits(MAX_OLEAN_MODULES);
        assert_eq!(many.read_jobs.threads, crate::default_import_jobs());
        assert_eq!(
            many.read_jobs.worker_stack_bytes,
            OLEAN_CHECK_KERNEL_STACK_BYTES
        );
        assert_eq!(many.jobs, fln::OleanFrontierJobs::SERIAL);
        assert_eq!(many.max_capture_bytes, single.max_capture_bytes);
        assert_eq!(many.max_capture_bytes, 4 * MAX_OLEAN_BYTES);
    }

    #[test]
    fn registration_lookup_requires_exact_structural_fields() {
        let text = concat!(
            "partition\t\"a/s\\\"A.B\\\"/n1\"\tlibrary-code\tfixture\n",
            "partition\t\"a/s\\\"λ\\\"\"\ttoolchain-api\tfixture\n",
            "metadata\t\"a/s\\\"Other\\\"\"\ttoolchain-api\tfixture\n",
        );
        let number = Name::num(Name::from_components(["A.B"]), 1);
        let unicode = Name::from_components(["λ"]);
        assert!(contains_registration_keys(
            text,
            [&unicode, &number, &number].into_iter()
        ));
        for miss in [
            Name::from_components(["Other"]),
            Name::from_components(["A.B", "1"]),
            Name::num(Name::from_components(["A", "B"]), 1),
            Name::num(Name::from_components(["A.B"]), 10),
            Name::num_overflowing(Name::from_components(["A.B"]), 1),
            Name::str(number.clone(), "child"),
            Name::from_components(["A.B"]),
            Name::anonymous(),
        ] {
            assert!(!contains_registration_keys(
                text,
                [&number, &miss].into_iter()
            ));
        }
    }

    fn pinned_policy() -> Option<(PathBuf, String)> {
        let configured = std::env::var_os("FLN_REFERENCE_PARTITION")
            .or_else(|| std::env::var_os("FLN_BUILTIN_PARTITION"));
        let path = configured.as_ref().map(PathBuf::from).unwrap_or_else(|| {
            fln_core::checked_workspace_root!().join("contracts/builtin_partition.tsv")
        });
        if !path.is_file() {
            assert!(
                configured.is_none() && std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
                "missing pinned partition at {}",
                path.display()
            );
            eprintln!(
                "SKIP: materialize the pinned partition at {}",
                path.display()
            );
            return None;
        }
        let text = std::fs::read_to_string(&path).unwrap();
        Some((path, text))
    }

    #[test]
    fn matching_registration_still_requires_the_complete_pinned_policy() {
        let Some((_, mut text)) = pinned_policy() else {
            return;
        };
        let registered = Name::from_components([
            "Lean",
            "Parser",
            "Tactic",
            "_aux_Init_Tactics___macroRules_Lean_Parser_Tactic_rwSeq_1",
        ]);
        let policy = VerifiedPartition::from_pinned_tsv(&text).unwrap();
        assert!(policy.classify(&registered).is_some());
        assert!(verified_registrations(&text, std::iter::once(&registered)).unwrap());
        let user = Name::str(registered.clone(), "extra");
        assert!(policy.classify(&user).is_none());
        assert!(census_ancestor(&policy, &user));
        assert!(!verified_registrations(&text, [&registered, &user].into_iter()).unwrap());
        text.push_str("# modified after the matching row\n");
        assert!(verified_registrations(&text, std::iter::once(&registered)).is_err());
        assert!(verified_registrations(&text, std::iter::empty()).is_err());
    }

    #[test]
    fn lake_macro_build_polls_after_entry_and_can_retry() {
        use crate::source_check::{ImportedMacroBuildContext, ModuleBuildContext, ModuleBuildKind};
        use std::cell::Cell;

        struct StopAfterEntry(Cell<usize>);
        impl fln::CancellationProbe for StopAfterEntry {
            fn is_cancelled(&self) -> bool {
                let count = self.0.get();
                self.0.set(count + 1);
                count > 0
            }
        }
        let Some((partition_path, text)) = pinned_policy() else {
            return;
        };
        let receipt = SourceOleanImport::empty(&fln::KVMap::new());
        let prepared = Prepared {
            sidecar_inputs: None,
            partition_path,
            partition: Arc::new(VerifiedPartition::from_pinned_tsv(&text).unwrap()),
            names: Vec::new(),
            modules: Vec::new(),
            bytes: 0,
            syntax_modules: Vec::new(),
        };
        let (input, ir_bytes) = prepared.into_inputs(&receipt, None).unwrap();
        let base = MacroBuildBase {
            receipt,
            input,
            ir_bytes,
        };
        let admission = fln::EngineAdmissionLimits::new(fln::Budget::for_stack_bytes(
            OLEAN_CHECK_KERNEL_STACK_BYTES,
        ));
        let limits = SourceModuleCheckLimits::new(fln::SourceCheckLimits::new(admission));
        let mut context = ModuleBuildContext {
            kind: ModuleBuildKind::ImportedMacros(Box::new(ImportedMacroBuildContext {
                base,
                limits,
            })),
        };
        let entry = Name::from_components(["Sample"]);
        let modules = [fln::SourceModuleInput {
            name: &entry,
            source: b"prelude\ndef identity (x : Type) : Type := x\n",
        }];
        let mut build = |cancel: Option<&dyn fln::CancellationProbe>| {
            context
                .compile_with_cancel(&modules, &entry, Default::default(), None, cancel)
                .unwrap()
        };
        let stop = StopAfterEntry(Cell::new(0));
        let result = build(Some(&stop));
        assert!(stop.0.get() > 1);
        assert!(matches!(
            result,
            Outcome::Inconclusive(reason)
                if matches!(reason.cause, fln_core::outcome::InconclusiveCause::Cancelled { .. })
        ));
        let Ok((built, Some(_))) = build(None).into_complete() else {
            panic!("retry must complete with macro provenance");
        };
        assert_eq!(built.artifacts.len(), 1);
        assert_eq!(built.artifacts[0].name, entry);
    }

    #[test]
    fn syntax_selection_preserves_structural_names_and_option_boundary() {
        let (kept, config) = Config::take(
            [
                "--imported-syntax",
                "User.Notation",
                "--imported-macros=partition.tsv",
                "--imported-syntax=«Quoted.Module»",
                "--",
                "--imported-syntax",
            ]
            .into_iter()
            .map(OsString::from)
            .collect(),
        )
        .unwrap();
        assert_eq!(
            config.unwrap().syntax_modules,
            vec![
                Name::from_components(["User", "Notation"]),
                Name::from_components(["Quoted.Module"]),
            ]
        );
        assert_eq!(
            kept,
            vec![OsString::from("--"), OsString::from("--imported-syntax")]
        );
        for invalid in ["", "A B", "A\nimport B", "A\naxiom bad : Nat"] {
            assert!(syntax_module(std::ffi::OsStr::new(invalid)).is_err());
        }
    }

    #[test]
    fn runtime_syntax_selection_requires_macro_policy_and_complete_names() {
        let failure = Config::environment(None, Some(OsString::from("User.Syntax"))).unwrap_err();
        assert_eq!(failure.class, "input");
        assert_eq!(
            failure.detail,
            "FLN_SYNTAX_MODULES requires FLN_MACRO_PARTITION"
        );
        for invalid in ["", "User.Syntax,", ",User.Syntax", "User Syntax"] {
            assert!(
                Config::environment(
                    Some(OsString::from("partition.tsv")),
                    Some(OsString::from(invalid)),
                )
                .is_err()
            );
        }
        let selected = Config::environment(
            Some(OsString::from("partition.tsv")),
            Some(OsString::from("User.Syntax, Other.Notation")),
        )
        .unwrap_or_else(|error| panic!("{}", error.detail))
        .unwrap();
        assert_eq!(
            selected.syntax_modules,
            vec![
                Name::from_components(["User", "Syntax"]),
                Name::from_components(["Other", "Notation"]),
            ]
        );
        assert!(matches!(Config::environment(None, None), Ok(None)));
    }

    #[test]
    fn user_helpers_need_structural_ownership_in_the_selected_module() {
        let owner = Name::from_components(["User", "macro"]);
        let other = Name::from_components(["Other", "macro"]);
        let owners = BTreeSet::from([&owner]);
        assert!(owned_ancestor(&owners, &owner));
        assert!(owned_ancestor(
            &owners,
            &Name::from_components(["User", "macro", "_lambda_1"])
        ));
        assert!(!owned_ancestor(&owners, &other));
        assert!(!owned_ancestor(
            &owners,
            &Name::from_components(["User", "macroSuffix"])
        ));
        assert!(!owned_ancestor(
            &owners,
            &Name::from_components(["User.macro", "_lambda_1"])
        ));
    }
}
