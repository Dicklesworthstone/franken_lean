//! Editor source closures: accepted open buffers override disk snapshots.
use super::*;
use fln_server::dispatch::OpenDocumentSource;
pub(in crate::source_check) mod project;

pub(in crate::source_check) struct Sources {
    pub(in crate::source_check) names: Vec<Name>,
    pub(in crate::source_check) sources: Vec<Vec<u8>>,
    pub(in crate::source_check) uris: Vec<String>,
    /// The entry's directory, against which `.olean` imports are resolved.
    pub(in crate::source_check) root: PathBuf,
    /// Imports with no open buffer and no source file under the root, in Lean's
    /// import order: `.olean` modules on the search path, as `check-source` resolves
    /// them (bead `fln-uyuz`).
    pub(in crate::source_check) olean_roots: Vec<Name>,
    /// Additional resolution inputs: missing source candidates and the package
    /// configuration. Their changes require resolving and checking the importer.
    pub(in crate::source_check) absent_sources: Vec<PathBuf>,
}

fn hex(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

/// Local UTF-8 file URIs only. Preserve literal '+' and decode percent escapes
/// once. Fragments, queries, remote authorities and nonabsolute paths are refused.
pub(in crate::source_check) fn document_path(uri: &str) -> Result<PathBuf, Failure> {
    let rest = uri
        .strip_prefix("file://")
        .ok_or_else(|| Failure::input("source imports require a local file URI"))?;
    let rest = if rest.starts_with('/') {
        rest
    } else {
        rest.strip_prefix("localhost")
            .filter(|s| s.starts_with('/'))
            .ok_or_else(|| Failure::input("remote file URI authorities are unsupported"))?
    };
    if rest.contains(['?', '#']) {
        return Err(Failure::input(
            "file URI queries and fragments are unsupported",
        ));
    }
    let mut bytes = Vec::with_capacity(rest.len());
    let raw = rest.as_bytes();
    let mut index = 0usize;
    while index < raw.len() {
        if raw[index] == b'%' {
            let high = raw.get(index + 1).copied().and_then(hex);
            let low = raw.get(index + 2).copied().and_then(hex);
            let (Some(high), Some(low)) = (high, low) else {
                return Err(Failure::input("malformed percent escape in file URI"));
            };
            bytes.push(high * 16 + low);
            index += 3;
        } else {
            bytes.push(raw[index]);
            index += 1;
        }
    }
    let text =
        String::from_utf8(bytes).map_err(|_| Failure::input("file URI path is not UTF-8"))?;
    if text.contains('\0') {
        return Err(Failure::input("file URI path contains NUL"));
    }
    #[cfg(windows)]
    let text = if text.as_bytes().get(2) == Some(&b':') {
        text[1..].to_owned()
    } else {
        text
    };
    let path = PathBuf::from(text);
    if !path.is_absolute() {
        return Err(Failure::input("file URI path must be absolute"));
    }
    let parent = path
        .parent()
        .ok_or_else(|| Failure::input("file URI needs a file name"))?;
    let parent = std::fs::canonicalize(parent).map_err(|e| Failure::io(parent, e))?;
    let name = path
        .file_name()
        .ok_or_else(|| Failure::input("file URI needs a file name"))?;
    let path = parent.join(name);
    match std::fs::symlink_metadata(&path) {
        Ok(metadata) if metadata.file_type().is_symlink() || !metadata.is_file() => Err(
            Failure::input("editor source is a symlink or not a regular file"),
        ),
        Ok(_) => Ok(path),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(path),
        Err(error) => Err(Failure::io(&path, error)),
    }
}

pub(in crate::source_check) fn file_uri(path: &Path) -> Result<String, Failure> {
    let text = path
        .to_str()
        .ok_or_else(|| Failure::input("source path is not UTF-8"))?;
    #[cfg(windows)]
    let text = text.replace('\\', "/");
    let mut uri = String::from("file://");
    if !text.starts_with('/') {
        uri.push('/');
    }
    const HEX: &[u8; 16] = b"0123456789ABCDEF";
    for byte in text.bytes() {
        if byte.is_ascii_alphanumeric() || matches!(byte, b'/' | b':' | b'-' | b'.' | b'_' | b'~') {
            uri.push(char::from(byte));
        } else {
            uri.push('%');
            uri.push(char::from(HEX[usize::from(byte >> 4)]));
            uri.push(char::from(HEX[usize::from(byte & 15)]));
        }
    }
    Ok(uri)
}

/// The files an import closure was read from. A retained world was admitted from those bytes, so
/// a later check only has to know that no file changed since, not read 600 modules again.
///
/// This decides freshness, never admission: a world enters the session only through
/// `EditorWorld::admit`, and any doubt here means reading the closure again.
pub(in crate::source_check) struct ClosureStamp {
    roots: Vec<Name>,
    files: Vec<(Name, PathBuf, [Option<FileStamp>; 3])>,
}

/// `changed` is the inode change time, which restoring a modification time also moves.
#[derive(Clone, Copy, PartialEq, Eq)]
struct FileStamp {
    device: u64,
    inode: u64,
    bytes: u64,
    modified: (i64, i64),
    changed: (i64, i64),
}

/// A file changed this recently may change again within one timestamp tick, so it has no stamp.
const SETTLED_SECONDS: i64 = 2;

#[cfg(unix)]
fn file_stamp(path: &Path) -> Option<FileStamp> {
    use std::os::unix::fs::MetadataExt;
    let metadata = std::fs::metadata(path).ok()?;
    Some(FileStamp {
        device: metadata.dev(),
        inode: metadata.ino(),
        bytes: metadata.size(),
        modified: (metadata.mtime(), metadata.mtime_nsec()),
        changed: (metadata.ctime(), metadata.ctime_nsec()),
    })
}

/// No change time that an ordinary program cannot set back, so nothing to stamp.
#[cfg(not(unix))]
fn file_stamp(_: &Path) -> Option<FileStamp> {
    None
}

fn part_stamps(artifact: &Path) -> [Option<FileStamp>; 3] {
    [
        file_stamp(artifact),
        file_stamp(&artifact.with_extension("olean.server")),
        file_stamp(&artifact.with_extension("olean.private")),
    ]
}

impl ClosureStamp {
    /// Stamp a closure whose read began at `started`. `None` when a file could have changed
    /// during or after that read without a later stamp showing it.
    pub(in crate::source_check) fn take(
        roots: &[Name],
        oleans: &[OleanImport],
        started: std::time::SystemTime,
    ) -> Option<Self> {
        let started = started.duration_since(std::time::UNIX_EPOCH).ok()?;
        let settled = i64::try_from(started.as_secs()).ok()? - SETTLED_SECONDS;
        let mut files = Vec::with_capacity(oleans.len());
        for import in oleans {
            let parts = part_stamps(import.artifact_path());
            if parts[0].is_none() || parts.iter().flatten().any(|part| part.changed.0 >= settled) {
                return None;
            }
            files.push((
                import.name.clone(),
                import.artifact_path().to_path_buf(),
                parts,
            ));
        }
        Some(Self {
            roots: roots.to_vec(),
            files,
        })
    }

    /// Whether `roots` still resolve to the same unchanged files.
    pub(in crate::source_check) fn is_current(&self, roots: &[Name]) -> bool {
        if self.roots != roots {
            return false;
        }
        let search = olean_search_path();
        self.files.iter().all(|(name, artifact, parts)| {
            matches!(find_olean(&search, name), Ok(Some(found)) if found == *artifact)
                && part_stamps(artifact) == *parts
        })
    }
}

pub(in crate::source_check) fn load(
    uri: &str,
    text: &str,
    documents: &[OpenDocumentSource<'_>],
    max_bytes: usize,
) -> Result<Sources, Failure> {
    if text.len() > max_bytes {
        return Err(Failure::resource("editor source exceeds its byte limit"));
    }
    let header =
        parse_source_header(text.as_bytes()).map_err(|e| Failure::parse(e.to_string(), &e))?;
    let discovered = match document_path(uri) {
        Ok(path) => project::Project::discover(&path)?,
        Err(_) => None,
    };
    // Untitled and standalone import-free documents need no source files, only the implicit
    // `Init` that every document without `prelude` imports. Package files retain their actual
    // module identity even when this particular version has no imports.
    if header.imports.is_empty()
        && (!header.module_system || header.prelude)
        && discovered.is_none()
    {
        let name = if header.module_system {
            document_path(uri)
                .ok()
                .and_then(|path| {
                    path.file_stem()?
                        .to_str()
                        .map(|stem| Name::from_components([stem]))
                })
                .unwrap_or_else(|| Name::from_components(["__document"]))
        } else {
            Name::from_components(["__document"])
        };
        return Ok(Sources {
            names: vec![name],
            sources: vec![text.as_bytes().to_vec()],
            uris: vec![uri.to_owned()],
            root: PathBuf::new(),
            olean_roots: if header.prelude {
                Vec::new()
            } else {
                vec![Name::from_components(["Init"])]
            },
            absent_sources: Vec::new(),
        });
    }
    let entry_path = document_path(uri)?;
    if entry_path.extension().and_then(|s| s.to_str()) != Some("lean") {
        return Err(Failure::input(
            "source module entry needs a .lean extension",
        ));
    }
    let stem = entry_path
        .file_stem()
        .and_then(|s| s.to_str())
        .ok_or_else(|| Failure::input("source module entry needs a UTF-8 name"))?;
    validate_component(stem)?;
    let (project, entry_name) = match discovered {
        Some((project, name)) => (Some(project), name),
        None => (None, Name::from_components([stem])),
    };
    let root = project.as_ref().map_or_else(
        || entry_path.parent().expect("normalized file parent"),
        |project| project.root.as_path(),
    );
    let mut overlays = BTreeMap::new();
    for document in documents {
        let Ok(path) = document_path(document.uri) else {
            continue;
        };
        if !path.starts_with(root) {
            continue;
        }
        if let Some((previous, _)) = overlays.insert(path, (document.uri, document.text))
            && previous != document.uri
        {
            return Err(Failure::input(
                "multiple open document URIs alias one source file",
            ));
        }
    }
    if let Some((open_uri, _)) = overlays.get(&entry_path)
        && *open_uri != uri
    {
        return Err(Failure::input("another open document aliases this entry"));
    }
    let mut result = Sources {
        names: vec![entry_name.clone()],
        sources: vec![text.as_bytes().to_vec()],
        uris: vec![uri.to_owned()],
        root: root.to_path_buf(),
        olean_roots: Vec::new(),
        absent_sources: Vec::new(),
    };
    if let Some(project) = &project {
        result.absent_sources.push(project.config.clone());
    }
    let mut external: Vec<Name> = Vec::new();
    let mut source_imports = BTreeMap::new();
    let mut by_name = BTreeMap::from([(entry_name.clone(), 0usize)]);
    let mut by_path = BTreeMap::from([(entry_path.clone(), entry_name)]);
    let mut total_bytes = text.len();
    let mut rows = 0usize;
    let mut cursor = 0usize;
    while cursor < result.sources.len() {
        let mut header = parse_source_header(&result.sources[cursor])
            .map_err(|e| Failure::parse(format!("{}: {e}", result.uris[cursor]), &e))?;
        fln::source_check::modules::validate_source_header(&result.names[cursor], &header)
            .map_err(|error| {
                let (class, authority, exit) = error.disposition();
                Failure::new(class, &error.to_string(), authority, exit)
            })?;
        if !header.prelude {
            header.imports.insert(0, Name::from_components(["Init"]));
        }
        rows = rows
            .checked_add(header.imports.len())
            .filter(|n| *n <= MAX_IMPORTS)
            .ok_or_else(|| Failure::resource("source import count exceeds 4096"))?;
        source_imports.insert(result.names[cursor].clone(), header.imports.clone());
        for name in header.imports {
            if by_name.contains_key(&name) || external.contains(&name) {
                continue;
            }
            // No open buffer and no source file: an `.olean` import, decided exactly
            // as `check-source` decides it. An unsaved buffer still wins.
            let owner = project
                .as_ref()
                .map(|project| project.source_root(&name))
                .transpose()?
                .flatten();
            let source_root = owner.unwrap_or(root);
            let (candidate, _) = module_file(source_root, &name, "lean")?;
            if (project.is_some() && owner.is_none())
                || (!overlays.contains_key(&candidate) && !local_source_exists(source_root, &name)?)
            {
                external.push(name);
                result.absent_sources.push(candidate);
                continue;
            }
            if result.sources.len() >= MAX_MODULES {
                return Err(Failure::resource("source module count exceeds 256"));
            }
            // The common resolver validates names and all on-disk path components.
            // A missing final file is legal only when an accepted editor buffer owns it.
            let path = checked_module_path(source_root, &name, true)?;
            if by_path.contains_key(&path) {
                return Err(Failure::input("source module paths alias one another"));
            }
            let remaining = max_bytes
                .checked_sub(total_bytes)
                .ok_or_else(|| Failure::resource("editor import closure exceeds its byte limit"))?;
            let (bytes, source_uri) = match overlays.get(&path) {
                Some((source_uri, Some(source))) => {
                    if source.len() > remaining {
                        return Err(Failure::resource(
                            "editor import closure exceeds its byte limit",
                        ));
                    }
                    total_bytes += source.len();
                    (source.as_bytes().to_vec(), (*source_uri).to_owned())
                }
                Some((source_uri, None)) => {
                    return Err(Failure::new(
                        "inconclusive",
                        &format!(
                            "open imported document {source_uri} has no valid retained source; disk fallback is forbidden"
                        ),
                        false,
                        3,
                    ));
                }
                None => {
                    let bytes = read_bounded_cumulative(
                        &path,
                        &mut total_bytes,
                        max_bytes,
                        "imported editor source",
                    )
                    .map_err(|error| {
                        Failure::new(error.class(), &error.to_string(), false, error.exit_code())
                    })?;
                    (bytes, file_uri(&path)?)
                }
            };
            by_name.insert(name.clone(), result.sources.len());
            by_path.insert(path, name.clone());
            result.names.push(name);
            result.sources.push(bytes);
            result.uris.push(source_uri);
        }
        cursor += 1;
    }
    // Lean's import order, walking the source headers left to right.
    result.olean_roots = super::metadata::ordered_roots(&source_imports, &result.names[..1]);
    Ok(result)
}
