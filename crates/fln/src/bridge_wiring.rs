//! Production wiring facade connecting finished `fln-olean` (`lean4export` 3.1.0
//! and sealed `mmap`'d `fln.baseimg/1`) and `fln-admission` (K2 Glued-NbE)
//! engines into `fln` and `fln-cli` without widening `ci/WORKSPACE_GRAPH.txt`.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::time::Instant;

use fln_admission::olean_imports::subsumes_info;
use fln_core::name::{LeafView, Name};
use fln_env::constants::ConstantInfo;
use fln_hash::domain::{Domain, DomainHasher};
use fln_olean::base_image::{
    BaseImageAuxBlobs, BaseImageBuildOptions, BaseImageBuildStats, BaseImageSeal, BaseImageView,
    MappedBaseImage, build_base_image_bytes, write_base_image_atomic,
};
use fln_olean::decl::{ChainLimits, DeclDecoder, decode_chain_constants_from_parts};
use fln_olean::export::{
    ExportBudget, ExportError, ExportOptions, ExportStats, LeanIdentity, export_lean4export,
};
use fln_olean::region::{OleanView, WalkBudget};

pub use fln_admission::k2_nbe;
pub use fln_olean::base_image;
pub use fln_olean::export as lean4export;

/// Inspection result returned by [`inspect_base_image_file`].
#[derive(Debug, Clone)]
pub struct BaseImageInspectReport {
    pub mapped_bytes: usize,
    pub sealed: bool,
    pub constant_count: usize,
    pub open_us: u128,
    pub prefix_matches: Vec<String>,
    pub prefix_us: u128,
    pub lookup_found: Option<bool>,
    pub lookup_ns: u128,
    pub authority_digest_hex: String,
    pub inputs_digest_hex: String,
    pub logical_root_hex: String,
}

fn hex32(bytes: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(s, "{b:02x}");
    }
    s
}

/// Decode all `ConstantInfo` declarations from a real `.olean` byte buffer
/// using `fln-olean`'s audited shared reader + `DeclDecoder`.
pub fn decode_olean_constants(bytes: &[u8]) -> Result<Vec<ConstantInfo>, String> {
    let view = OleanView::parse(bytes).map_err(|e| format!("olean parse failed: {e}"))?;
    view.shared_audit()
        .map_err(|e| format!("olean shared audit failed: {e}"))?;
    DeclDecoder::new(&view, WalkBudget::default())
        .decode_module_constants()
        .map_err(|e| format!("olean constant decode failed: {e}"))
}

/// Declarations of some modules together with everything they import, merged as
/// the pin's `importModules` merges them.
pub struct ModuleClosure {
    pub table: HashMap<Name, ConstantInfo>,
    /// Every declaration, each module after its imports.
    pub order: Vec<Name>,
}

/// One requested root of a [`ModuleClosure`].
pub enum ModuleRoot {
    /// A module to find on the search path.
    Named(Name),
    /// One `.olean` file. Its imports still come from the search path.
    File(PathBuf),
}

#[derive(Debug)]
pub enum ModuleClosureError {
    Input(String),
    /// The artifacts together are larger than the caller allows.
    TooLarge {
        limit: usize,
    },
}

impl std::fmt::Display for ModuleClosureError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Input(detail) => f.write_str(detail),
            Self::TooLarge { limit } => write!(
                f,
                "the modules and their imports are larger than {limit} bytes; raise --max-bytes"
            ),
        }
    }
}

struct ModuleParts {
    origin: String,
    /// The public part, then the server and private parts when they exist.
    bytes: Vec<Vec<u8>>,
}

impl ModuleParts {
    /// The public part of a module-system artifact stores theorems without
    /// their proofs, so the private part is read whenever there is one.
    fn read(path: &Path, spent: &mut usize, limit: usize) -> Result<Self, ModuleClosureError> {
        let origin = path.display().to_string();
        let mut bytes = Vec::new();
        for suffix in ["", ".server", ".private"] {
            let mut part = path.as_os_str().to_os_string();
            part.push(suffix);
            let part = PathBuf::from(part);
            let failed = |error: std::io::Error| {
                ModuleClosureError::Input(format!("cannot read {}: {error}", part.display()))
            };
            let remaining = limit - *spent;
            let file = match std::fs::File::open(&part) {
                Ok(file) => file,
                Err(error)
                    if !suffix.is_empty() && error.kind() == std::io::ErrorKind::NotFound =>
                {
                    continue;
                }
                Err(error) => return Err(failed(error)),
            };
            let mut data = Vec::new();
            file.take(remaining as u64 + 1)
                .read_to_end(&mut data)
                .map_err(failed)?;
            if data.len() > remaining {
                return Err(ModuleClosureError::TooLarge { limit });
            }
            *spent += data.len();
            bytes.push(data);
        }
        if bytes.len() == 2 {
            return Err(ModuleClosureError::Input(format!(
                "{origin} has only one of its .server and .private parts"
            )));
        }
        Ok(Self { origin, bytes })
    }

    fn imports(&self) -> Result<Vec<Name>, ModuleClosureError> {
        let failed = |error: String| ModuleClosureError::Input(format!("{}: {error}", self.origin));
        let view = OleanView::parse(&self.bytes[0]).map_err(|error| failed(error.to_string()))?;
        let (_, imports) = view
            .module_imports_only(WalkBudget::default())
            .map_err(|error| failed(error.to_string()))?;
        Ok(imports.into_iter().map(|import| import.module).collect())
    }

    fn constants(&self) -> Result<Vec<ConstantInfo>, ModuleClosureError> {
        match &self.bytes[..] {
            [public, server, private] => {
                let limits = ChainLimits::new(public.len() + server.len() + private.len());
                decode_chain_constants_from_parts(public, server, private, limits)
                    .map(|chain| chain.constants)
                    .map_err(|error| error.to_string())
            }
            parts => decode_olean_constants(&parts[0]),
        }
        .map_err(|error| ModuleClosureError::Input(format!("{}: {error}", self.origin)))
    }
}

/// Decode `roots` and everything they import from the first `search` directory
/// that has each module. `max_bytes` covers all the artifacts together. This
/// decodes declarations; it does not check them.
pub fn load_module_closure(
    roots: Vec<ModuleRoot>,
    search: &[PathBuf],
    max_bytes: usize,
) -> Result<ModuleClosure, ModuleClosureError> {
    enum Task {
        Find(Name),
        Read(PathBuf),
        Decode(ModuleParts),
    }
    let mut stack: Vec<Task> = roots
        .into_iter()
        .rev()
        .map(|root| match root {
            ModuleRoot::Named(name) => Task::Find(name),
            ModuleRoot::File(path) => Task::Read(path),
        })
        .collect();
    let mut found = HashSet::new();
    let mut spent = 0;
    let mut closure = ModuleClosure {
        table: HashMap::new(),
        order: Vec::new(),
    };
    while let Some(task) = stack.pop() {
        match task {
            Task::Find(name) => {
                if !found.insert(name.clone()) {
                    continue;
                }
                let path = module_file_path(&name)
                    .and_then(|relative| {
                        search
                            .iter()
                            .map(|dir| dir.join(&relative))
                            .find(|path| path.is_file())
                    })
                    .ok_or_else(|| {
                        let searched: Vec<String> =
                            search.iter().map(|dir| dir.display().to_string()).collect();
                        ModuleClosureError::Input(format!(
                            "module `{}` has no .olean on the search path [{}]",
                            name.to_display_string(),
                            searched.join(", ")
                        ))
                    })?;
                stack.push(Task::Read(path));
            }
            Task::Read(path) => {
                let parts = ModuleParts::read(&path, &mut spent, max_bytes)?;
                let imports = parts.imports()?;
                stack.push(Task::Decode(parts));
                stack.extend(imports.into_iter().rev().map(Task::Find));
            }
            Task::Decode(parts) => {
                for info in parts.constants()? {
                    let name = info.constant_val().name.clone();
                    let Some(earlier) = closure.table.get(&name) else {
                        closure.order.push(name.clone());
                        closure.table.insert(name, info);
                        continue;
                    };
                    let lookup = |name: &Name| closure.table.get(name);
                    if subsumes_info(&lookup, &info, earlier) {
                        closure.table.insert(name, info);
                    } else if !subsumes_info(&lookup, earlier, &info) {
                        return Err(ModuleClosureError::Input(format!(
                            "{}: `{}` is already declared differently by another module",
                            parts.origin,
                            name.to_display_string()
                        )));
                    }
                }
            }
        }
    }
    Ok(closure)
}

/// `A.B` as `A/B.olean`. A name with a numeric component has no file, and a
/// component must not climb out of the search directory.
fn module_file_path(name: &Name) -> Option<PathBuf> {
    let mut parts = Vec::new();
    let mut at = name;
    while !at.is_anonymous() {
        let LeafView::Str(part) = at.leaf_view() else {
            return None;
        };
        if part.is_empty() || part == "." || part == ".." || part.contains(['/', '\\', '\0']) {
            return None;
        }
        parts.push(part);
        at = at.parent_ref()?;
    }
    let file = format!("{}.olean", parts.first()?);
    let mut path: PathBuf = parts[1..].iter().rev().collect();
    path.push(file);
    Some(path)
}

/// Export `requested` from `table` with everything each declaration needs.
/// The Lean version named in the file is the pin, whose artifact format and
/// kernel these declarations follow.
pub fn export_declarations<'a>(
    table: &'a HashMap<Name, ConstantInfo>,
    requested: impl IntoIterator<Item = &'a Name>,
    options: ExportOptions,
    budget: ExportBudget,
) -> Result<(String, ExportStats), ExportError> {
    let lean = LeanIdentity {
        version: fln_olean::format::PIN_TAG.trim_start_matches('v'),
        githash: fln_olean::format::PIN_COMMIT,
    };
    export_lean4export(table, requested, lean, options, budget)
}

/// Build a sealed, `mmap`-ready `fln.baseimg/1` image from one or more real
/// `.olean` files, binding it cryptographically to `fln_admission::AUTHORITY`
/// and the sorted input `.olean` digests, and publish it crash-atomically.
pub fn build_base_image_from_olean_files(
    inputs: &[PathBuf],
    out_path: &Path,
    max_bytes_per_file: usize,
) -> Result<(BaseImageBuildStats, BaseImageSeal, u128), String> {
    if inputs.is_empty() {
        return Err("at least one .olean input path is required".to_owned());
    }
    let t0 = Instant::now();
    let mut sorted_inputs = inputs.to_vec();
    sorted_inputs.sort();

    let mut inputs_hasher = DomainHasher::new(Domain::CacheKey);
    inputs_hasher.update(b"fln.baseimg.inputs/1\0");
    let mut root_hasher = DomainHasher::new(Domain::CacheKey);
    root_hasher.update(b"fln.baseimg.logical-root/1\0");

    let mut constants: Vec<ConstantInfo> = Vec::new();
    let mut seen_names: BTreeSet<String> = BTreeSet::new();

    for path in &sorted_inputs {
        let meta = std::fs::metadata(path)
            .map_err(|e| format!("failed to stat {}: {e}", path.display()))?;
        if meta.len() as usize > max_bytes_per_file {
            return Err(format!(
                "input {} ({} bytes) exceeds --max-bytes ({max_bytes_per_file})",
                path.display(),
                meta.len()
            ));
        }
        let bytes =
            std::fs::read(path).map_err(|e| format!("failed to read {}: {e}", path.display()))?;
        inputs_hasher.update(&(bytes.len() as u64).to_le_bytes());
        inputs_hasher.update(&bytes);

        for c in decode_olean_constants(&bytes)? {
            let nm = c.constant_val().name.to_display_string();
            if seen_names.insert(nm.clone()) {
                root_hasher.update(nm.as_bytes());
                root_hasher.update(&[0]);
                constants.push(c);
            }
        }
    }

    let mut auth_hasher = DomainHasher::new(Domain::CacheKey);
    auth_hasher.update(b"fln.baseimg.authority/1\0");
    auth_hasher.update(fln_admission::AUTHORITY.as_bytes());

    let seal = BaseImageSeal {
        authority_digest: auth_hasher.finalize().0,
        inputs_digest: inputs_hasher.finalize().0,
        logical_root: root_hasher.finalize().0,
    };

    let (image_bytes, stats) = build_base_image_bytes(
        &constants,
        seal,
        BaseImageAuxBlobs::default(),
        BaseImageBuildOptions::default(),
    )
    .map_err(|e| format!("base-image build failed: {e}"))?;

    write_base_image_atomic(out_path, &image_bytes)
        .map_err(|e| format!("base-image atomic write failed: {e}"))?;

    Ok((stats, seal, t0.elapsed().as_millis()))
}

/// Open and verify a sealed `fln.baseimg/1` file via `mmap` + `mprotect(PROT_READ)`,
/// optionally running an FST prefix query and/or BBHash O(1) constant lookup.
pub fn inspect_base_image_file(
    path: &Path,
    prefix: Option<&str>,
    lookup_name: Option<&str>,
    limit: usize,
) -> Result<BaseImageInspectReport, String> {
    let t_open = Instant::now();
    let img = MappedBaseImage::open(path, None)
        .map_err(|e| format!("failed to open sealed base image {}: {e}", path.display()))?;
    let open_us = t_open.elapsed().as_micros();

    let (prefix_matches, prefix_us) = if let Some(pfx) = prefix {
        let t_pfx = Instant::now();
        let hits = img
            .prefix_search(pfx, limit)
            .map_err(|e| format!("FST prefix search failed: {e}"))?;
        (hits, t_pfx.elapsed().as_micros())
    } else {
        (Vec::new(), 0)
    };

    let (lookup_found, lookup_ns) = if let Some(nm_str) = lookup_name {
        let name = parse_dotted_name(nm_str);
        let t_lu = Instant::now();
        let found = img
            .contains_constant(&name)
            .map_err(|e| format!("BBHash constant lookup failed: {e}"))?;
        (Some(found), t_lu.elapsed().as_nanos())
    } else {
        (None, 0)
    };

    let seal = img.seal();
    Ok(BaseImageInspectReport {
        mapped_bytes: img.mapped_len(),
        sealed: img.is_sealed(),
        constant_count: img.constant_count(),
        open_us,
        prefix_matches,
        prefix_us,
        lookup_found,
        lookup_ns,
        authority_digest_hex: hex32(&seal.authority_digest),
        inputs_digest_hex: hex32(&seal.inputs_digest),
        logical_root_hex: hex32(&seal.logical_root),
    })
}

/// Decode a canonical `.flbc` artifact byte buffer into a validated FLBC program
/// for downstream native codegen (`fln iron compile` / `fln iron run`).
pub fn decode_flbc_bytes(bytes: &[u8]) -> Result<fln_comp::flbc::ValidatedProgram, String> {
    fln_comp::flbc::decode_canonical(bytes, fln_comp::flbc::CodecLimits::default())
        .map_err(|e| format!("FLBC decode/validation failed: {e}"))
}

fn parse_dotted_name(raw: &str) -> Name {
    let mut name = Name::anonymous();
    for seg in raw.split('.').filter(|s| !s.is_empty()) {
        name = Name::str(name, seg);
    }
    name
}
