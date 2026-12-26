//! The files of an `.olean` closure: found by the imports they name, read once, and digested as
//! they are read.
//!
//! An import is looked up by what its files hold, and most of them find a sealed image that way.
//! The bytes are of no further use then, so nothing is mapped or kept until somebody asks for it
//! ([`inputs`]). Whoever does gets exactly the bytes that were digested, or a failure.
use super::*;
use fln::OleanModuleInput;
use fln::source_check::modules::reuse::{ModuleDigests, PartDigest, PartHasher};
use fln_olean::region::{SealedFileBytes, SealedFileBytesError};
use std::collections::{BTreeSet, BinaryHeap};
use std::io::Read;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Condvar, Mutex, MutexGuard, OnceLock, PoisonError};

const COMPANIONS: [&str; 2] = ["olean.server", "olean.private"];
/// A file that is only digested passes through a buffer that a core has at hand.
const PIECE: usize = 256 * 1024;

/// What becomes of the bytes once they are digested.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Keep {
    /// They are dropped. Whoever wants them after all reads the file again.
    Digests,
    /// They stay mapped, so it makes no difference if a file is replaced meanwhile.
    Bytes,
}

/// Sealed (`PROT_READ`) mapped bytes of a file, or those of one that cannot be mapped.
enum PartBytes {
    Mapped(SealedFileBytes),
    Owned(Vec<u8>),
}

impl std::ops::Deref for PartBytes {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        match self {
            Self::Mapped(mapped) => mapped.as_slice(),
            Self::Owned(bytes) => bytes,
        }
    }
}

impl PartBytes {
    fn load(path: &Path, total: &mut usize, limit: usize) -> Result<Self, BoundedReadFailure> {
        match SealedFileBytes::open_bounded(path, limit.saturating_sub(*total)) {
            Ok(mapped) => {
                *total = total.saturating_add(mapped.len());
                Ok(Self::Mapped(mapped))
            }
            Err(SealedFileBytesError::TooLarge { observed, .. }) => {
                Err(too_large(total.saturating_add(observed), limit))
            }
            Err(SealedFileBytesError::Io(error)) => Err(unreadable("open", path, &error)),
            Err(SealedFileBytesError::NotRegularFile | SealedFileBytesError::Map(_)) => {
                read_bounded_cumulative(path, total, limit, ".olean import").map(Self::Owned)
            }
        }
    }
}

fn too_large(observed: usize, limit: usize) -> BoundedReadFailure {
    BoundedReadFailure::TooLarge {
        subject: ".olean import",
        observed,
        limit,
    }
}

fn unreadable(what: &str, path: &Path, error: &std::io::Error) -> BoundedReadFailure {
    BoundedReadFailure::Input {
        subject: ".olean import",
        detail: format!("cannot {what} {}: {error}", path.display()),
    }
}

/// One file of a module.
struct OleanPart {
    path: PathBuf,
    digest: PartDigest,
    bytes: OnceLock<PartBytes>,
}

impl OleanPart {
    fn byte_len(&self) -> usize {
        usize::try_from(self.digest.byte_len()).unwrap_or(usize::MAX)
    }

    /// The bytes that were digested.
    fn bytes(&self) -> Result<&[u8], Failure> {
        if let Some(bytes) = self.bytes.get() {
            return Ok(bytes);
        }
        let bytes = PartBytes::load(&self.path, &mut 0, self.byte_len())
            .ok()
            .filter(|bytes| PartDigest::of(bytes) == self.digest)
            .ok_or_else(|| {
                let changed = format!("{} changed while it was being read", self.path.display());
                Failure::new("io", &changed, false, 2)
            })?;
        Ok(self.bytes.get_or_init(|| bytes))
    }
}

/// One `.olean` module of the import closure: its exported, server and private parts. A
/// companion file that is empty counts as none.
pub(in crate::source_check) struct OleanImport {
    pub(super) name: Name,
    pub(super) imports: Vec<Name>,
    exported: OleanPart,
    server: Option<OleanPart>,
    private: Option<OleanPart>,
}

impl OleanImport {
    /// The selected artifact. The module's companion code must come from beside this path.
    pub(super) fn artifact_path(&self) -> &Path {
        &self.exported.path
    }

    fn parts(&self) -> impl Iterator<Item = &OleanPart> {
        [
            Some(&self.exported),
            self.server.as_ref(),
            self.private.as_ref(),
        ]
        .into_iter()
        .flatten()
    }

    /// The files that make up the module.
    pub(super) fn paths(&self) -> impl Iterator<Item = &Path> {
        self.parts().map(|part| part.path.as_path())
    }

    pub(super) fn byte_len(&self) -> usize {
        self.parts().map(OleanPart::byte_len).sum()
    }

    pub(super) fn digests(&self) -> ModuleDigests<'_> {
        ModuleDigests {
            name: &self.name,
            exported: self.exported.digest,
            server: self.server.as_ref().map(|part| part.digest),
            private: self.private.as_ref().map(|part| part.digest),
        }
    }

    fn input(&self) -> Result<OleanModuleInput<'_>, Failure> {
        Ok(OleanModuleInput {
            name: &self.name,
            artifact: self.exported.bytes()?,
            server_artifact: self.server.as_ref().map(OleanPart::bytes).transpose()?,
            private_artifact: self.private.as_ref().map(OleanPart::bytes).transpose()?,
        })
    }
}

/// The modules by the bytes that were digested.
pub(super) fn inputs(oleans: &[OleanImport]) -> Result<Vec<OleanModuleInput<'_>>, Failure> {
    let absent: Vec<_> = oleans
        .iter()
        .flat_map(OleanImport::parts)
        .filter(|part| part.bytes.get().is_none())
        .collect();
    if !absent.is_empty() {
        let next = std::sync::atomic::AtomicUsize::new(0);
        on_readers(|| {
            while let Some(part) =
                absent.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
            {
                // A failure is met again below, in the order of the modules.
                let _ = part.bytes();
            }
        });
    }
    oleans.iter().map(OleanImport::input).collect()
}

/// Run `work` on this thread and beside it on those that can be had.
fn on_readers(work: impl Fn() + Sync) {
    std::thread::scope(|scope| {
        for _ in 1..crate::default_import_jobs().get() {
            let reader = std::thread::Builder::new()
                .name("fln-olean-reader".to_owned())
                .spawn_scoped(scope, &work);
            if reader.is_err() {
                break;
            }
        }
        work();
    });
}

pub(super) fn load_olean_closure(
    roots: &[Name],
    source_root: &Path,
    keep: Keep,
) -> Result<Vec<OleanImport>, Failure> {
    read_closure(roots, source_root, olean_search_path(), keep)
}

/// The modules that `roots` reach, wave after wave. This loop alone decides on their order, on
/// the limits and on which failure is reported. It finds nearly all of them read already.
fn read_closure(
    roots: &[Name],
    source_root: &Path,
    search: Vec<PathBuf>,
    keep: Keep,
) -> Result<Vec<OleanImport>, Failure> {
    let reader = Reader {
        search,
        decode: fln::OleanCheckLimits::new(
            MAX_OLEAN_BYTES,
            fln::Budget::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES),
        )
        .decode,
        keep,
    };
    let mut ahead = reader.read_ahead(roots);
    let mut pending: Vec<Name> = roots.to_vec();
    let mut seen = BTreeSet::new();
    let mut loaded: Vec<OleanImport> = Vec::new();
    let mut total = 0usize;
    while !pending.is_empty() {
        let mut wave = Vec::new();
        while let Some(name) = pending.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            if loaded.len() + wave.len() >= MAX_OLEAN_MODULES {
                return Err(Failure::resource(format!(
                    ".olean import closure exceeds {MAX_OLEAN_MODULES} modules"
                )));
            }
            wave.push(name);
        }
        let budget = MAX_OLEAN_BYTES.saturating_sub(total);
        for name in wave {
            let read = ahead.remove(&name);
            let module = match read.filter(|module| module.byte_len() <= budget) {
                Some(module) => module,
                None => catch_unwind(AssertUnwindSafe(|| {
                    reader.module(&name, source_root, budget)
                }))
                .unwrap_or_else(|_| {
                    Err(Failure::new(
                        "internal-fault",
                        ".olean reader panicked",
                        false,
                        4,
                    ))
                })?,
            };
            total = total
                .checked_add(module.byte_len())
                .filter(|total| *total <= MAX_OLEAN_BYTES)
                .ok_or_else(|| Failure::resource(".olean import closure exceeds its byte limit"))?;
            pending.extend(module.imports.iter().cloned());
            loaded.push(module);
        }
    }
    Ok(loaded)
}

struct Reader {
    search: Vec<PathBuf>,
    decode: fln::OleanDecodeLimits,
    keep: Keep,
}

/// Space that a thread reads files into.
#[derive(Default)]
struct Buffers {
    whole: Vec<u8>,
    piece: Vec<u8>,
}

/// All of a file.
enum Content<'a> {
    Kept(PartBytes),
    Passing(&'a [u8]),
}

impl std::ops::Deref for Content<'_> {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        match self {
            Self::Kept(bytes) => bytes,
            Self::Passing(bytes) => bytes,
        }
    }
}

impl Content<'_> {
    fn into_part(self, path: PathBuf) -> OleanPart {
        OleanPart {
            path,
            digest: PartDigest::of(&self),
            bytes: match self {
                Self::Kept(bytes) => OnceLock::from(bytes),
                Self::Passing(_) => OnceLock::new(),
            },
        }
    }
}

impl Reader {
    /// One module, by itself.
    fn module(
        &self,
        name: &Name,
        source_root: &Path,
        limit: usize,
    ) -> Result<OleanImport, Failure> {
        let Some(path) = find_olean(&self.search, name)? else {
            return Err(missing_import(name, source_root, &self.search)?);
        };
        let failed = |error: BoundedReadFailure| {
            Failure::new(error.class(), &error.to_string(), false, error.exit_code())
        };
        let (mut total, mut buffers) = (0, Buffers::default());
        let content = self
            .whole(&path, &mut total, limit, &mut buffers.whole)
            .map_err(failed)?;
        let mut companions = [None, None];
        for (part, suffix) in companions.iter_mut().zip(COMPANIONS) {
            let path = path.with_extension(suffix);
            if path.is_file() {
                *part = self
                    .companion(path, &mut total, limit, &mut buffers.piece)
                    .map_err(failed)?;
            }
        }
        let [server, private] = companions;
        Ok(OleanImport {
            name: name.clone(),
            imports: self.imports(&path, &content)?,
            exported: content.into_part(path),
            server,
            private,
        })
    }

    fn imports(&self, path: &Path, artifact: &[u8]) -> Result<Vec<Name>, Failure> {
        fln::olean_module_imports(artifact, self.decode).map_err(|error| {
            let reason = match &error {
                fln::OleanDecodeError::Region(
                    fln::OleanRegionError::BadMagic
                    | fln::OleanRegionError::Truncated { .. }
                    | fln::OleanRegionError::UnsupportedVersion(_)
                    | fln::OleanRegionError::MisalignedBase { .. },
                ) => "invalid header".to_owned(),
                fln::OleanDecodeError::HeaderNotPinned { .. } => "incompatible header".to_owned(),
                _ => error.to_string(),
            };
            Failure::input(format!(
                "{}: cannot read its imports: {error}",
                path.display()
            ))
            .with_lean_diagnostic(
                0,
                "error",
                format!("failed to read file '{}', {reason}", path.display()),
            )
        })
    }

    /// A file that is open to be read once, unless its bytes are kept or it cannot be mapped
    /// later on.
    fn open(
        &self,
        path: &Path,
        total: usize,
        limit: usize,
    ) -> Result<Option<(std::fs::File, usize)>, BoundedReadFailure> {
        if self.keep == Keep::Bytes {
            return Ok(None);
        }
        let file = std::fs::File::open(path).map_err(|error| unreadable("open", path, &error))?;
        let metadata = file
            .metadata()
            .map_err(|error| unreadable("open", path, &error))?;
        if !metadata.is_file() {
            return Ok(None);
        }
        let bytes = usize::try_from(metadata.len()).unwrap_or(usize::MAX);
        let observed = total.saturating_add(bytes);
        if observed > limit {
            return Err(too_large(observed, limit));
        }
        Ok(Some((file, bytes)))
    }

    fn whole<'a>(
        &self,
        path: &Path,
        total: &mut usize,
        limit: usize,
        buffer: &'a mut Vec<u8>,
    ) -> Result<Content<'a>, BoundedReadFailure> {
        let Some((file, bytes)) = self.open(path, *total, limit)? else {
            return PartBytes::load(path, total, limit).map(Content::Kept);
        };
        buffer.clear();
        buffer.reserve(bytes + 1);
        let most = u64::try_from(limit - *total)
            .unwrap_or(u64::MAX)
            .saturating_add(1);
        file.take(most)
            .read_to_end(buffer)
            .map_err(|error| unreadable("read", path, &error))?;
        *total = total.saturating_add(buffer.len());
        if *total > limit {
            return Err(too_large(*total, limit));
        }
        Ok(Content::Passing(buffer))
    }

    /// A file that is needed for its digest alone. An empty one counts as none.
    fn companion(
        &self,
        path: PathBuf,
        total: &mut usize,
        limit: usize,
        buffer: &mut Vec<u8>,
    ) -> Result<Option<OleanPart>, BoundedReadFailure> {
        let Some((mut file, _)) = self.open(&path, *total, limit)? else {
            let content = Content::Kept(PartBytes::load(&path, total, limit)?);
            return Ok((!content.is_empty()).then(|| content.into_part(path)));
        };
        buffer.resize(PIECE, 0);
        let mut hasher = PartHasher::default();
        loop {
            let piece = match file.read(buffer) {
                Ok(0) => break,
                Ok(bytes) => &buffer[..bytes],
                Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(error) => return Err(unreadable("read", &path, &error)),
            };
            *total = total.saturating_add(piece.len());
            if *total > limit {
                return Err(too_large(*total, limit));
            }
            hasher.update(piece);
        }
        let digest = hasher.finish();
        Ok((digest.byte_len() > 0).then(|| OleanPart {
            path,
            digest,
            bytes: OnceLock::new(),
        }))
    }

    /// Read what `roots` reach on several threads, in whatever order it is found. What cannot be
    /// read is left out, and so is what is beyond the limits of a closure.
    fn read_ahead(&self, roots: &[Name]) -> BTreeMap<Name, OleanImport> {
        let mut state = State::default();
        state.find(roots);
        let ahead = Ahead {
            reader: self,
            state: Mutex::new(state),
            changed: Condvar::new(),
        };
        on_readers(|| ahead.work());
        let state = ahead.state.into_inner();
        state
            .unwrap_or_else(PoisonError::into_inner)
            .modules
            .into_iter()
            .filter(|module| module.unread == 0)
            .filter_map(|module| {
                let [server, private] = module.companions;
                let module = OleanImport {
                    name: module.name,
                    imports: module.imports,
                    exported: module.exported?,
                    server,
                    private,
                };
                Some((module.name.clone(), module))
            })
            .collect()
    }
}

/// What the readers of a closure share.
struct Ahead<'a> {
    reader: &'a Reader,
    state: Mutex<State>,
    changed: Condvar,
}

#[derive(Default)]
struct State {
    seen: BTreeSet<Name>,
    /// Found, but not opened yet. They come first, since more is found in them.
    names: Vec<Name>,
    /// By size: none of the large ones should be left for last.
    companions: BinaryHeap<Companion>,
    modules: Vec<Module>,
    /// How many readers may still find something.
    busy: usize,
    bytes: usize,
}

struct Module {
    name: Name,
    imports: Vec<Name>,
    exported: Option<OleanPart>,
    companions: [Option<OleanPart>; 2],
    unread: usize,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Companion {
    bytes: u64,
    module: usize,
    which: usize,
    path: PathBuf,
}

enum Task {
    Open(Name),
    Digest(Companion),
}

impl State {
    fn find(&mut self, names: &[Name]) {
        for name in names {
            if self.seen.len() < MAX_OLEAN_MODULES && self.seen.insert(name.clone()) {
                self.names.push(name.clone());
            }
        }
    }
}

impl Ahead<'_> {
    fn state(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn work(&self) {
        let mut buffers = Buffers::default();
        while let Some(task) = self.next_task() {
            // A module that makes its reader panic has not been read.
            let _ = catch_unwind(AssertUnwindSafe(|| match task {
                Task::Open(name) => self.open(name, &mut buffers),
                Task::Digest(companion) => self.digest(companion, &mut buffers.piece),
            }));
            let mut state = self.state();
            state.busy -= 1;
            if state.busy == 0 {
                self.changed.notify_all();
            }
        }
    }

    /// Something to read. There is nothing left once no other reader can find more.
    fn next_task(&self) -> Option<Task> {
        let mut state = self.state();
        loop {
            if state.bytes > MAX_OLEAN_BYTES {
                return None;
            }
            let name = state.names.pop().map(Task::Open);
            let task = name.or_else(|| state.companions.pop().map(Task::Digest));
            if task.is_some() {
                state.busy += 1;
                return task;
            }
            if state.busy == 0 {
                return None;
            }
            state = self
                .changed
                .wait(state)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }

    fn open(&self, name: Name, buffers: &mut Buffers) -> Option<()> {
        let path = find_olean(&self.reader.search, &name).ok()??;
        let mut bytes = 0;
        let content = self
            .reader
            .whole(&path, &mut bytes, MAX_OLEAN_BYTES, &mut buffers.whole)
            .ok()?;
        let imports = self.reader.imports(&path, &content).ok()?;
        let companions = COMPANIONS.map(|suffix| {
            let path = path.with_extension(suffix);
            let metadata = std::fs::metadata(&path).ok()?;
            metadata.is_file().then_some((metadata.len(), path))
        });
        // What it imports can be read by others while this thread digests it.
        let module = {
            let mut state = self.state();
            let module = state.modules.len();
            state.find(&imports);
            state.bytes = state.bytes.saturating_add(bytes);
            state.modules.push(Module {
                name,
                imports,
                exported: None,
                companions: [None, None],
                unread: 1 + companions.iter().flatten().count(),
            });
            for (which, companion) in companions.into_iter().enumerate() {
                if let Some((bytes, path)) = companion {
                    state.companions.push(Companion {
                        bytes,
                        module,
                        which,
                        path,
                    });
                }
            }
            module
        };
        self.changed.notify_all();
        let part = content.into_part(path);
        let module = &mut self.state().modules[module];
        module.exported = Some(part);
        module.unread -= 1;
        Some(())
    }

    fn digest(&self, companion: Companion, buffer: &mut Vec<u8>) -> Option<()> {
        let mut bytes = 0;
        let part = self
            .reader
            .companion(companion.path, &mut bytes, MAX_OLEAN_BYTES, buffer)
            .ok()?;
        let mut state = self.state();
        state.bytes = state.bytes.saturating_add(bytes);
        let module = &mut state.modules[companion.module];
        module.companions[companion.which] = part;
        module.unread -= 1;
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::scratch::ScratchRoot;

    struct Library(ScratchRoot);

    impl Library {
        fn new(tag: &'static str) -> Self {
            Self(ScratchRoot::suite(tag).expect("a folder for the test"))
        }

        fn path(&self, module: &str) -> PathBuf {
            self.0.path().join(module).with_extension("olean")
        }

        fn write(&self, module: &str, imports: &[&str]) {
            let imports: Vec<_> = imports
                .iter()
                .map(|import| fln::OleanModuleImport {
                    module: name(import),
                    import_all: false,
                    is_exported: true,
                    is_meta: false,
                })
                .collect();
            let encoded = fln::encode_olean_module(
                fln::OleanModuleWriteInput {
                    is_module: false,
                    imports: &imports,
                    constants: &[],
                    extra_const_names: &[name(module)],
                },
                fln::OleanWriteHeader {
                    version: fln::OLEAN_ACCEPTED_VERSIONS[0],
                    flags: 1,
                    lean_version: fln::OLEAN_PIN_TAG.strip_prefix('v').expect("a version"),
                    githash: fln::OLEAN_PIN_COMMIT,
                    base_addr: (fln::OLEAN_REGION_ALIGN as u64) * 2,
                },
                fln::OleanWriteBudget::default(),
            );
            let bytes = encoded.expect("the module encodes").bytes;
            std::fs::write(self.path(module), bytes).expect("the module is written");
        }

        fn companion(&self, module: &str, suffix: &str, bytes: &[u8]) {
            let path = self.path(module).with_extension(suffix);
            std::fs::write(path, bytes).expect("the companion is written");
        }

        fn read(&self, roots: &[&str], keep: Keep) -> Result<Vec<OleanImport>, Failure> {
            let roots: Vec<_> = roots.iter().map(|root| name(root)).collect();
            let root = self.0.path();
            read_closure(&roots, root, vec![root.to_path_buf()], keep)
        }
    }

    fn name(name: &str) -> Name {
        Name::from_components([name])
    }

    fn read(result: Result<Vec<OleanImport>, Failure>) -> Vec<OleanImport> {
        result.unwrap_or_else(|failure| panic!("{}: {}", failure.class, failure.detail))
    }

    fn bytes(modules: &[OleanImport]) -> Vec<OleanModuleInput<'_>> {
        inputs(modules).unwrap_or_else(|failure| panic!("{}: {}", failure.class, failure.detail))
    }

    /// Top imports Left and Right, which import Base.
    fn diamond(tag: &'static str) -> Library {
        let library = Library::new(tag);
        library.write("Top", &["Left", "Right"]);
        library.write("Left", &["Base"]);
        library.write("Right", &["Base"]);
        library.write("Base", &[]);
        library.companion("Base", "olean.server", b"");
        library.companion("Base", "olean.private", &vec![5; 3 * PIECE + 1]);
        library.companion("Left", "olean.server", b"server of Left");
        library
    }

    #[test]
    fn a_closure_is_the_same_whether_its_bytes_are_kept_or_not() {
        let library = diamond("olean-closure");
        let kept = read(library.read(&["Top"], Keep::Bytes));
        let digested = read(library.read(&["Top"], Keep::Digests));
        for modules in [&kept, &digested] {
            let names: Vec<_> = modules
                .iter()
                .map(|module| module.name.to_display_string())
                .collect();
            assert_eq!(names, ["Top", "Right", "Left", "Base"]);
            let base = &modules[3];
            assert!(base.server.is_none(), "an empty companion is none");
            assert_eq!(base.paths().count(), 2);
            assert_eq!(modules[0].imports, [name("Left"), name("Right")]);
        }
        let unread = |module: &OleanImport| module.parts().all(|part| part.bytes.get().is_none());
        assert!(digested.iter().all(unread));

        let digests = |modules: &[OleanImport]| -> Vec<_> {
            let digests = modules.iter().map(OleanImport::digests);
            digests
                .map(|module| (module.exported, module.server, module.private))
                .collect()
        };
        assert_eq!(digests(&digested), digests(&kept));
        for (module, input) in digested.iter().zip(bytes(&digested)) {
            let file = std::fs::read(module.artifact_path()).expect("still there");
            assert_eq!(input.artifact, file);
            assert_eq!(module.exported.digest, PartDigest::of(&file));
            let companions = [input.server_artifact, input.private_artifact];
            let companions: usize = companions.iter().flatten().map(|part| part.len()).sum();
            assert_eq!(module.byte_len(), file.len() + companions);
        }
        assert_eq!(bytes(&digested).len(), bytes(&kept).len());
    }

    #[test]
    fn bytes_that_are_not_those_that_were_digested_are_refused() {
        let library = diamond("olean-changed");
        let kept = read(library.read(&["Top"], Keep::Bytes));
        let digested = read(library.read(&["Top"], Keep::Digests));
        let before = bytes(&kept)[2].server_artifact.map(<[u8]>::to_vec);
        // As a build does it: a new file takes the place of the old one.
        library.companion("Left", "new", b"Server of Left");
        let left = library.path("Left");
        std::fs::rename(
            left.with_extension("new"),
            left.with_extension("olean.server"),
        )
        .expect("it is replaced");
        assert_eq!(bytes(&kept)[2].server_artifact, before.as_deref());
        let Err(failure) = inputs(&digested) else {
            panic!("the file is another one");
        };
        assert_eq!((failure.class, failure.exit), ("io", 2));
        assert!(
            failure.detail.contains("Left.olean.server changed"),
            "{}",
            failure.detail
        );
    }

    #[test]
    fn the_first_failure_in_order_is_the_one_reported() {
        let library = diamond("olean-failures");
        library.write("Right", &["Absent"]);
        std::fs::write(library.path("Base"), b"no module").expect("it is replaced");
        for keep in [Keep::Bytes, Keep::Digests] {
            // Both are found in the last wave, where the import of Left comes first.
            let failure = library.read(&["Top"], keep).err().expect("two are bad");
            assert!(
                failure.detail.contains("cannot read its imports"),
                "{}",
                failure.detail
            );
            let (_, _, message) = failure.lean_diagnostic.expect("the pin's words");
            assert!(message.contains("Base.olean', invalid header"), "{message}");
            let failure = library.read(&["Right"], keep).err().expect("one is absent");
            assert!(
                failure.detail.contains("Absent.lean") && failure.detail.contains("neither"),
                "{}",
                failure.detail
            );
        }
    }
}
