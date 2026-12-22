//! Content-keyed reuse of checked source modules across invocations (bead
//! `franken_lean-z8j.1.1`).
//!
//! A module's [`SourceModuleKey`] covers the checker identity, the options, the
//! session's base logical root, the module's name and source bytes, and the ordered
//! steps that build its imported environment. Each local dependency step carries that
//! dependency's result logical root. So editing a module changes its key and the key
//! of every module whose imported environment changed with it. A dependency whose
//! edit leaves its checked declarations and journals unchanged changes nothing
//! downstream.
//!
//! A record is never an answer by itself. A hit takes the recorded `.olean` artifact
//! and plans its declarations the way `fln check-olean` does. Every unit is then
//! admitted by both engines onto the module's real imported environment, which must
//! have the recorded base root, and the recorded journal rows are replayed. The
//! result must reach the recorded result root, and re-encoding the replayed module
//! must give the recorded artifact byte for byte. Anything else refuses the record
//! and the module is elaborated from source. Disk outputs never take part: the build
//! directory's `.olean` files are neither read nor trusted here.
//!
//! What re-admission cannot show is that the recorded declarations are the ones the
//! source elaborates to. That binding is the record store's: like the import records
//! of `fln-uyuz`, the store is a per-user trust boundary, not a kernel-signed receipt.
use super::reuse::CheckerIdentity;
use super::*;
use crate::{
    ArtifactReadings, OleanCheckLimits, ReadingCheck, decode_olean_artifact,
    plan_olean_declarations,
};
use fln_core::trace_port::{TraceRecord, TraceSink, TraceSinkHandle};
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use fln_hash::domain::{Digest, Domain, DomainHasher};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

const RECORD_MAGIC: &[u8] = b"fln.source-module-record/1\0";
const RECORD_MODULE_TAG: &[u8] = b"module/1\0";
const RECORD_SEAL_PREFIX: &[u8] = b"fln.source-module-record-seal/1\0";
/// A bound on supported artifact journals, not a model of their current count.
const MAX_RECORDED_EXTENSIONS: usize = 64;

/// The `Domain::CacheKey` digest a source module record is stored and found under.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SourceModuleKey(Digest);

/// One step that builds a module's imported environment, in replay order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum KeyStep {
    /// An external module's metadata, from the session's checked import closure.
    External(Name),
    /// A local dependency, identified by the result root(s) of its checked environment(s).
    Source(Name, LogicalRoot, Option<LogicalRoot>),
}

fn field(hasher: &mut DomainHasher, bytes: &[u8]) {
    hasher.update(&u64::try_from(bytes.len()).unwrap_or(u64::MAX).to_le_bytes());
    hasher.update(bytes);
}

impl SourceModuleKey {
    /// Every field is length-prefixed or fixed-width, so distinct inputs never share an
    /// encoding. The session base root identifies the external world; the per-module
    /// base root is checked against the record on every hit. A non-default `mode` is a
    /// trailing fixed-width field after the counted steps: frontier admits recursor
    /// code the default refuses (bead `franken_lean-z8j.1.6.6`), so its records must
    /// never answer a default lookup, while every default key stays what it was.
    pub(super) fn compute(
        checker: CheckerIdentity,
        mode: fln_core::mode::Mode,
        options: &KVMap,
        session_base: LogicalRoot,
        name: &Name,
        source: &[u8],
        steps: &[KeyStep],
    ) -> Self {
        let mut hasher = DomainHasher::new(Domain::CacheKey);
        hasher.update(b"fln.source-module-key/1\0");
        hasher.update(&checker.digest().0);
        field(&mut hasher, &options.to_canonical_bytes());
        hasher.update(&session_base.0.0);
        field(&mut hasher, &name.to_canonical_bytes());
        field(&mut hasher, source);
        hasher.update(&u64::try_from(steps.len()).unwrap_or(u64::MAX).to_le_bytes());
        for step in steps {
            match step {
                KeyStep::External(name) => {
                    hasher.update(&[0]);
                    field(&mut hasher, &name.to_canonical_bytes());
                }
                KeyStep::Source(name, root, _) => {
                    hasher.update(&[1]);
                    field(&mut hasher, &name.to_canonical_bytes());
                    hasher.update(&root.0.0);
                }
            }
        }
        let public_count = steps
            .iter()
            .filter(|step| matches!(step, KeyStep::Source(_, _, Some(_))))
            .count();
        if public_count > 0 {
            hasher.update(b"public\0");
            hasher.update(
                &u64::try_from(public_count)
                    .unwrap_or(u64::MAX)
                    .to_le_bytes(),
            );
            for step in steps {
                if let KeyStep::Source(name, _, Some(public_root)) = step {
                    field(&mut hasher, &name.to_canonical_bytes());
                    hasher.update(&public_root.0.0);
                }
            }
        }
        if mode != fln_core::mode::Mode::DEFAULT {
            hasher.update(b"mode\0");
            hasher.update(&[mode.tag()]);
        }
        SourceModuleKey(hasher.finalize())
    }

    pub fn digest(self) -> Digest {
        self.0
    }

    pub fn to_hex(self) -> String {
        self.0.to_hex()
    }
}

/// Bytes keyed by [`SourceModuleKey`]. The store holds no trust of its own: whatever
/// it returns is parsed strictly, bound to the key, checker and module, and re-admitted.
pub trait SourceModuleStore {
    /// The bytes stored under `key`, `Ok(None)` when there are none.
    fn load(&self, key: SourceModuleKey) -> std::result::Result<Option<Vec<u8>>, String>;
    /// Store `bytes` under `key`, replacing what was there.
    fn save(&self, key: SourceModuleKey, bytes: &[u8]) -> std::result::Result<(), String>;
}

/// Who is checking, and where module records live. Without it a build consults and
/// writes no record.
#[derive(Clone, Copy)]
pub struct PersistedModules<'a> {
    pub checker: CheckerIdentity,
    pub store: &'a dyn SourceModuleStore,
}

/// Why a record was not used. Each refusal leaves the module to be elaborated from
/// source; none is a verdict about the module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ModuleRecordRefusal {
    /// The bytes are not a well-formed record: the reason names the first violation.
    Malformed(&'static str),
    /// The body does not match its seal.
    Seal,
    /// The record was stored under another key.
    Key,
    /// The record was made by another checker identity.
    CheckerIdentity,
    /// The record is for another module.
    Module,
    /// The module's imported environment is not the one the record was made over.
    BaseRoot,
    /// The recorded artifact does not decode.
    Decode,
    /// The recorded declarations cannot be planned as new declarations over the base.
    Plan,
    /// A recorded declaration was refused, or did not finish, under admission.
    Admission,
    /// A recorded journal row cannot be replayed, or is not an artifact journal.
    Extension,
    /// The replayed environment does not reach the recorded result root.
    ResultRoot,
    /// Re-encoding the replayed module does not give the recorded artifact.
    Artifact,
}

impl ModuleRecordRefusal {
    /// The stable code reports carry, as `refused:<code>`.
    pub fn code(&self) -> &'static str {
        match self {
            Self::Malformed(_) => "malformed",
            Self::Seal => "seal",
            Self::Key => "key",
            Self::CheckerIdentity => "checker-identity",
            Self::Module => "module",
            Self::BaseRoot => "base-root",
            Self::Decode => "decode",
            Self::Plan => "plan",
            Self::Admission => "admission",
            Self::Extension => "extension",
            Self::ResultRoot => "result-root",
            Self::Artifact => "artifact",
        }
    }
}

impl std::fmt::Display for ModuleRecordRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed(reason) => write!(f, "malformed record: {reason}"),
            other => f.write_str(other.code()),
        }
    }
}

/// One journal's rows that a module appended, as the artifact-mode export carries them.
#[derive(Debug, Clone, PartialEq, Eq)]
struct RecordedExtension {
    descriptor: ExtensionDescriptor,
    entries: Vec<Vec<u8>>,
}

/// Companion roots, private journals, and `.olean.server`/`.olean.private` regions for a
/// module-system file (`module` header). Absent for legacy source modules.
#[derive(Debug, Clone, PartialEq, Eq)]
struct RecordedModuleWorlds {
    public_base_root: Digest,
    public_result_root: Digest,
    private_extensions: Vec<RecordedExtension>,
    server_artifact: Vec<u8>,
    private_artifact: Vec<u8>,
}

/// What a successful elaboration leaves for a later invocation: the artifact, the
/// journal rows the module appended, its roots, and the counts a hit must charge.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceModuleRecord {
    key: SourceModuleKey,
    checker: Digest,
    name: Vec<u8>,
    base_root: Digest,
    result_root: Digest,
    commands: u64,
    theorems: u64,
    work: u64,
    bytes: u64,
    extensions: Vec<RecordedExtension>,
    artifact: Vec<u8>,
    module_worlds: Option<RecordedModuleWorlds>,
}

fn seal(body: &[u8]) -> Digest {
    let mut hasher = DomainHasher::new(Domain::CacheKey);
    hasher.update(RECORD_SEAL_PREFIX);
    hasher.update(body);
    hasher.finalize()
}

fn merge_code(merge: MergeSemantics) -> u8 {
    match merge {
        MergeSemantics::AppendOrdered => 0,
        MergeSemantics::SetUnion => 1,
        MergeSemantics::ConflictsRequireReview => 2,
    }
}
fn checkpoint_code(checkpoint: CheckpointSemantics) -> u8 {
    match checkpoint {
        CheckpointSemantics::JournalSuffix => 0,
        CheckpointSemantics::FullJournal => 1,
    }
}
fn provenance_code(provenance: PayloadProvenance) -> u8 {
    match provenance {
        PayloadProvenance::Understood => 0,
        PayloadProvenance::Opaque => 1,
    }
}

/// A strict reader: every read is bounded by the bytes that remain.
struct Reader<'a>(&'a [u8]);
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> std::result::Result<&'a [u8], ModuleRecordRefusal> {
        if n > self.0.len() {
            return Err(ModuleRecordRefusal::Malformed("truncated"));
        }
        let (head, tail) = self.0.split_at(n);
        self.0 = tail;
        Ok(head)
    }
    fn u8(&mut self) -> std::result::Result<u8, ModuleRecordRefusal> {
        Ok(self.take(1)?[0])
    }
    fn u32(&mut self) -> std::result::Result<u32, ModuleRecordRefusal> {
        let bytes: [u8; 4] = self.take(4)?.try_into().unwrap_or([0; 4]);
        Ok(u32::from_le_bytes(bytes))
    }
    fn u64(&mut self) -> std::result::Result<u64, ModuleRecordRefusal> {
        let bytes: [u8; 8] = self.take(8)?.try_into().unwrap_or([0; 8]);
        Ok(u64::from_le_bytes(bytes))
    }
    fn digest(&mut self) -> std::result::Result<Digest, ModuleRecordRefusal> {
        let bytes: [u8; 32] = self.take(32)?.try_into().unwrap_or([0; 32]);
        Ok(Digest(bytes))
    }
    fn bytes32(&mut self) -> std::result::Result<&'a [u8], ModuleRecordRefusal> {
        let length =
            usize::try_from(self.u32()?).map_err(|_| ModuleRecordRefusal::Malformed("length"))?;
        self.take(length)
    }
    fn bytes64(&mut self) -> std::result::Result<&'a [u8], ModuleRecordRefusal> {
        let length =
            usize::try_from(self.u64()?).map_err(|_| ModuleRecordRefusal::Malformed("length"))?;
        self.take(length)
    }
}

fn put32(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend(u32::try_from(bytes.len()).unwrap_or(u32::MAX).to_le_bytes());
    out.extend(bytes);
}

fn put64(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend(u64::try_from(bytes.len()).unwrap_or(u64::MAX).to_le_bytes());
    out.extend(bytes);
}

fn write_extensions(out: &mut Vec<u8>, extensions: &[RecordedExtension]) {
    out.extend(
        u32::try_from(extensions.len())
            .unwrap_or(u32::MAX)
            .to_le_bytes(),
    );
    for extension in extensions {
        put32(out, &extension.descriptor.name.to_canonical_bytes());
        out.push(merge_code(extension.descriptor.merge));
        out.push(checkpoint_code(extension.descriptor.checkpoint));
        out.push(provenance_code(extension.descriptor.provenance));
        out.extend(
            u32::try_from(extension.entries.len())
                .unwrap_or(u32::MAX)
                .to_le_bytes(),
        );
        for entry in &extension.entries {
            put32(out, entry);
        }
    }
}

fn read_extensions(
    reader: &mut Reader<'_>,
    journals: &[(Name, Vec<u8>)],
) -> std::result::Result<Vec<RecordedExtension>, ModuleRecordRefusal> {
    let count = usize::try_from(reader.u32()?)
        .map_err(|_| ModuleRecordRefusal::Malformed("extension count"))?;
    if count > MAX_RECORDED_EXTENSIONS {
        return Err(ModuleRecordRefusal::Malformed("extension count"));
    }
    let mut seen = std::collections::BTreeSet::new();
    let mut extensions = Vec::with_capacity(count);
    for _ in 0..count {
        // An artifact-mode module can append only the journals its writer can
        // serialize; the name is checked here and the descriptor below.
        let encoded = reader.bytes32()?;
        let journal = journals
            .iter()
            .find(|(_, bytes)| bytes.as_slice() == encoded)
            .map(|(name, _)| name.clone())
            .ok_or(ModuleRecordRefusal::Extension)?;
        if !seen.insert(journal.clone()) {
            return Err(ModuleRecordRefusal::Extension);
        }
        let merge = match reader.u8()? {
            0 => MergeSemantics::AppendOrdered,
            1 => MergeSemantics::SetUnion,
            2 => MergeSemantics::ConflictsRequireReview,
            _ => return Err(ModuleRecordRefusal::Malformed("merge")),
        };
        let checkpoint = match reader.u8()? {
            0 => CheckpointSemantics::JournalSuffix,
            1 => CheckpointSemantics::FullJournal,
            _ => return Err(ModuleRecordRefusal::Malformed("checkpoint")),
        };
        let provenance = match reader.u8()? {
            0 => PayloadProvenance::Understood,
            1 => PayloadProvenance::Opaque,
            _ => return Err(ModuleRecordRefusal::Malformed("provenance")),
        };
        let descriptor = ExtensionDescriptor {
            name: journal,
            merge,
            checkpoint,
            provenance,
        };
        let is_grammar = descriptor.name == super::super::grammar::journal_name();
        if !is_grammar && !super::replay::supports_artifact_extension(&descriptor) {
            return Err(ModuleRecordRefusal::Extension);
        }
        let rows = usize::try_from(reader.u32()?)
            .map_err(|_| ModuleRecordRefusal::Malformed("row count"))?;
        // Every row costs at least its four length bytes.
        if rows > reader.0.len() / 4 {
            return Err(ModuleRecordRefusal::Malformed("row count"));
        }
        let mut entries = Vec::with_capacity(rows);
        for _ in 0..rows {
            entries.push(reader.bytes32()?.to_vec());
        }
        if is_grammar
            && !super::super::grammar::supports_artifact_journal(
                &descriptor,
                entries.iter().map(Vec::as_slice),
            )
            .unwrap_or(false)
        {
            return Err(ModuleRecordRefusal::Extension);
        }
        extensions.push(RecordedExtension {
            descriptor,
            entries,
        });
    }
    Ok(extensions)
}

impl SourceModuleRecord {
    pub fn key(&self) -> SourceModuleKey {
        self.key
    }

    /// The sealed byte form: a magic line, fixed-width digests and counts,
    /// length-prefixed fields, then the seal over everything before it.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = RECORD_MAGIC.to_vec();
        out.extend(self.key.0.0);
        out.extend(self.checker.0);
        out.extend(self.base_root.0);
        out.extend(self.result_root.0);
        put32(&mut out, &self.name);
        for count in [self.commands, self.theorems, self.work, self.bytes] {
            out.extend(count.to_le_bytes());
        }
        write_extensions(&mut out, &self.extensions);
        put64(&mut out, &self.artifact);
        if let Some(worlds) = &self.module_worlds {
            out.extend(RECORD_MODULE_TAG);
            out.extend(worlds.public_base_root.0);
            out.extend(worlds.public_result_root.0);
            write_extensions(&mut out, &worlds.private_extensions);
            put64(&mut out, &worlds.server_artifact);
            put64(&mut out, &worlds.private_artifact);
        }
        let sealed = seal(&out);
        out.extend(sealed.0);
        out
    }

    /// Parse `bytes` as the record stored under `key` for `module` by `checker`.
    /// Never panics; every malformation is a typed refusal.
    pub fn parse(
        bytes: &[u8],
        key: SourceModuleKey,
        checker: CheckerIdentity,
        module: &Name,
    ) -> std::result::Result<Self, ModuleRecordRefusal> {
        let Some(body_length) = bytes.len().checked_sub(32) else {
            return Err(ModuleRecordRefusal::Malformed("truncated"));
        };
        let (body, sealed) = bytes.split_at(body_length);
        let mut reader = Reader(body);
        if reader.take(RECORD_MAGIC.len())? != RECORD_MAGIC {
            return Err(ModuleRecordRefusal::Malformed("schema"));
        }
        if seal(body).0 != sealed {
            return Err(ModuleRecordRefusal::Seal);
        }
        let recorded_key = SourceModuleKey(reader.digest()?);
        let recorded_checker = reader.digest()?;
        let base_root = reader.digest()?;
        let result_root = reader.digest()?;
        let name = reader.bytes32()?.to_vec();
        let commands = reader.u64()?;
        let theorems = reader.u64()?;
        let work = reader.u64()?;
        let recorded_bytes = reader.u64()?;
        let journals = [
            fln_elab::instances::export::journal_name(),
            fln_elab::instances::defaults::journal_name(),
            fln_elab::aliases::export::journal_name(),
            fln_elab::namespaces::journal_name(),
            fln_elab::protected_names::journal_name(),
            fln_elab::aux_recursors::journal_name(),
            fln_elab::aux_recursors::no_confusion_journal_name(),
            fln_elab::reducibility::export::journal_name(),
            fln_elab::noncomputable::journal_name(),
            fln_elab::original_const_kinds::journal_name(),
            fln_elab::unbox::journal_name(),
            fln_elab::never_extract::journal_name(),
            fln_elab::coe_decl::journal_name(),
            fln_elab::externs::tagged_return::journal_name(),
            fln_elab::computed_fields::journal_name(),
            fln_elab::computed_fields::tags::journal_name(),
            fln_elab::match_pattern::journal_name(),
            fln_elab::symm::journal_name(),
            fln_elab::ext::journal_name(),
            fln_elab::congr::journal_name(),
            fln_elab::custom_eliminators::journal_name(),
            fln_elab::grind_patterns::journal_name(),
            fln_elab::eliminator_tags::journal_name(fln_elab::eliminator_tags::TagKind::ElabAsElim),
            fln_elab::eliminator_tags::journal_name(
                fln_elab::eliminator_tags::TagKind::SparseCasesOn,
            ),
            fln_elab::delaborator_tags::SourceTag::AnonymousConstructor.journal_name(),
            fln_elab::delaborator_tags::SourceTag::NoDot.journal_name(),
            fln_elab::delaborator_tags::coercions::journal_name(),
            fln_elab::source::scope::simp::export::journal_name(),
            fln_elab::source::scope::simp::named::journal_name(),
            fln_elab::source::scope::simp::defeq::journal_name(),
            fln_elab::source::scope::simp::equations::journal_name(),
            fln_elab::csimp::journal_name(),
            fln_elab::csimp::imported_journal_name(),
            fln_elab::deprecations::journal_name(),
            fln_elab::deprecations::syntax_descriptor().name,
            fln_elab::implemented_by::journal_name(),
            fln_elab::externs::journal_name(),
            fln_elab::records::imported::export::journal_name(),
            fln_elab::records::imported::export::parent_journal_name(),
            fln_elab::source::equation_theorems::journal::journal_name(),
            fln_elab::source::matcher::journal::journal_name(),
            super::phase::journal_name(),
            super::super::grammar::journal_name(),
        ]
        .into_iter()
        .chain(fln_elab::macro_inline::Kind::ALL.map(fln_elab::macro_inline::Kind::journal_name))
        .map(|name| {
            let bytes = name.to_canonical_bytes();
            (name, bytes)
        })
        .collect::<Vec<_>>();
        let extensions = read_extensions(&mut reader, &journals)?;
        let artifact = reader.bytes64()?.to_vec();
        let module_worlds = if reader.0.is_empty() {
            None
        } else {
            if !reader.0.starts_with(RECORD_MODULE_TAG) {
                return Err(ModuleRecordRefusal::Malformed("trailing bytes"));
            }
            let _ = reader.take(RECORD_MODULE_TAG.len())?;
            let public_base_root = reader.digest()?;
            let public_result_root = reader.digest()?;
            let private_extensions = read_extensions(&mut reader, &journals)?;
            let server_artifact = reader.bytes64()?.to_vec();
            let private_artifact = reader.bytes64()?.to_vec();
            if !reader.0.is_empty() {
                return Err(ModuleRecordRefusal::Malformed("trailing bytes"));
            }
            Some(RecordedModuleWorlds {
                public_base_root,
                public_result_root,
                private_extensions,
                server_artifact,
                private_artifact,
            })
        };
        if recorded_key != key {
            return Err(ModuleRecordRefusal::Key);
        }
        if recorded_checker != checker.digest() {
            return Err(ModuleRecordRefusal::CheckerIdentity);
        }
        if name != module.to_canonical_bytes() {
            return Err(ModuleRecordRefusal::Module);
        }
        Ok(Self {
            key,
            checker: recorded_checker,
            name,
            base_root,
            result_root,
            commands,
            theorems,
            work,
            bytes: recorded_bytes,
            extensions,
            artifact,
            module_worlds,
        })
    }
}

/// An elaborated module awaiting its record: everything but the encoded artifact,
/// which exists only after the build's encodings succeed.
pub(super) struct PendingRecord {
    pub(super) name: Name,
    pub(super) key: SourceModuleKey,
    pub(super) export: Arc<replay::Export>,
    pub(super) base_root: LogicalRoot,
    pub(super) result_root: LogicalRoot,
    pub(super) public_roots: Option<(LogicalRoot, LogicalRoot)>,
    pub(super) commands: usize,
    pub(super) theorems: usize,
    pub(super) work: usize,
    pub(super) bytes: usize,
}

impl PendingRecord {
    pub(super) fn record(
        &self,
        checker: CheckerIdentity,
        artifact: &artifacts::SourceModuleArtifact,
    ) -> std::result::Result<SourceModuleRecord, &'static str> {
        let count = |n: usize| u64::try_from(n).unwrap_or(u64::MAX);
        let collect_extensions =
            |suffixes: &mut dyn Iterator<Item = (&ExtensionDescriptor, &[Arc<[u8]>])>| {
                suffixes
                    .map(|(descriptor, entries)| RecordedExtension {
                        descriptor: descriptor.clone(),
                        entries: entries.iter().map(|entry| entry.to_vec()).collect(),
                    })
                    .collect::<Vec<_>>()
            };
        let module_worlds = match (
            &self.public_roots,
            &artifact.companions,
            self.export.private_journal_suffixes(),
        ) {
            (None, None, None) => None,
            (
                Some((public_base_root, public_result_root)),
                Some(companions),
                Some(mut private_suffixes),
            ) => Some(RecordedModuleWorlds {
                public_base_root: public_base_root.0,
                public_result_root: public_result_root.0,
                private_extensions: collect_extensions(&mut private_suffixes),
                server_artifact: companions.server.clone(),
                private_artifact: companions.private.clone(),
            }),
            _ => return Err("module record companions do not match its checked worlds"),
        };
        let mut public_suffixes = self.export.journal_suffixes();
        Ok(SourceModuleRecord {
            key: self.key,
            checker: checker.digest(),
            name: self.name.to_canonical_bytes(),
            base_root: self.base_root.0,
            result_root: self.result_root.0,
            commands: count(self.commands),
            theorems: count(self.theorems),
            work: count(self.work),
            bytes: count(self.bytes),
            extensions: collect_extensions(&mut public_suffixes),
            artifact: artifact.bytes.clone(),
            module_worlds,
        })
    }
}

/// A fresh declaration-only successor, never serialized or retained by a session.
pub(super) struct ReadmittedPrefix {
    pub(super) base: Environment,
    pub(super) admission: EngineAdmissionLimits,
    pub(super) engine: Engine,
}

/// A record re-admitted over its module's imported environment.
pub(super) struct RecordHit {
    pub(super) engine: Engine,
    pub(super) public_environment: Option<Environment>,
    pub(super) export: Arc<replay::Export>,
    pub(super) prefixes: [Option<Box<ReadmittedPrefix>>; 2],
    pub(super) artifact: Arc<artifacts::PendingArtifact>,
    /// Our fresh writer output after comparing every region with the record.
    pub(super) image: artifacts::SourceModuleArtifact,
    pub(super) base_root: LogicalRoot,
    pub(super) result_root: LogicalRoot,
    pub(super) commands: usize,
    pub(super) theorems: usize,
    pub(super) work: usize,
    pub(super) bytes: usize,
}

type Verdict = std::result::Result<RecordHit, ModuleRecordRefusal>;
type WorldVerdict =
    std::result::Result<(Engine, LogicalRoot, LogicalRoot, replay::Export), ModuleRecordRefusal>;

struct CheckedUnits {
    engine: Engine,
    base_root: LogicalRoot,
    declarations: Vec<Declaration>,
    reusable: bool,
}

type UnitVerdict = std::result::Result<CheckedUnits, ModuleRecordRefusal>;

fn record_checkpoint(
    meter: &mut Meter,
    cancellation: Option<&dyn CancellationProbe>,
) -> std::result::Result<Option<Inconclusive>, SourceModuleCheckError> {
    meter.work(1)?;
    Ok(cancellation
        .is_some_and(CancellationProbe::is_cancelled)
        .then(|| Inconclusive::cancelled("source-modules/record-declaration")))
}

fn readmit_units(
    artifact_bytes: &[u8],
    expected_base_root: Digest,
    imported: &Engine,
    options: &KVMap,
    meter: &mut Meter,
    cancellation: Option<&dyn CancellationProbe>,
    limits: OleanCheckLimits,
) -> std::result::Result<Outcome<UnitVerdict>, SourceModuleCheckError> {
    let refuse = |refusal| Ok(Outcome::Complete(Err(refusal)));
    let base_root = imported.logical_root(options);
    if base_root.0 != expected_base_root {
        return refuse(ModuleRecordRefusal::BaseRoot);
    }
    let Ok(decoded) = decode_olean_artifact(artifact_bytes, limits.decode) else {
        return refuse(ModuleRecordRefusal::Decode);
    };
    let Ok(plan) = plan_olean_declarations(imported.environment(), &decoded.constants, limits)
    else {
        return refuse(ModuleRecordRefusal::Plan);
    };
    // A module's artifact holds only its own new declarations.
    if !plan.already_present.is_empty() || !plan.subsumed.is_empty() {
        return refuse(ModuleRecordRefusal::Plan);
    }
    // The checker seat judges each declaration as it reads the artifact itself
    // (bead `franken_lean-z8j.1.14`); a record it cannot read is not reused.
    let Ok(readings) =
        ArtifactReadings::for_module(&decoded, meter.limits.source.admission.checker.decode)
    else {
        return refuse(ModuleRecordRefusal::Decode);
    };
    let mut engine = imported.clone();
    let mut reusable = imported.checker_environment.is_none() && !plan.order.is_empty();
    let mut declarations = Vec::with_capacity(plan.order.len());
    for &unit in &plan.order {
        if let Some(reason) = record_checkpoint(meter, cancellation)? {
            return Ok(Outcome::Inconclusive(reason));
        }
        let Some(unit) = plan.units.get(unit) else {
            return Ok(Outcome::InternalFault(InternalFault::new(
                "source module records",
                "a planned unit index left its plan",
            )));
        };
        match engine.admit_declaration_unrooted(
            unit.declaration.clone(),
            options,
            meter.limits.source.admission,
            ReadingCheck::Artifact(&readings),
        ) {
            Ok(Outcome::Complete(admitted)) => {
                // Source replay uses this same admission without the artifact
                // reading, requires actual checker agreement, and additionally
                // installs executable bodies for opaques. Exclude both gaps.
                reusable &= admitted.checker.is_some()
                    && !matches!(admitted.declaration, Declaration::Opaque(_));
                engine = admitted.engine;
                declarations.push(admitted.declaration);
            }
            Ok(Outcome::InternalFault(fault)) => return Ok(Outcome::InternalFault(fault)),
            // A refusal or a resource stop says nothing about the module: elaborating
            // it from source gives that verdict, with its own position.
            Ok(Outcome::Inconclusive(_)) | Err(_) => {
                return refuse(ModuleRecordRefusal::Admission);
            }
        }
    }
    Ok(Outcome::Complete(Ok(CheckedUnits {
        engine,
        base_root,
        declarations,
        reusable,
    })))
}

// One verdict per attempted admission, with an Arc-backed name and fixed detail.
// Keep the original records (including cost and seq=0) until the caller emits them.
#[derive(Default)]
struct DeferredVerdicts(std::sync::Mutex<Vec<TraceRecord>>);

impl TraceSink for DeferredVerdicts {
    fn emit(&self, record: TraceRecord) {
        if let Ok(mut records) = self.0.lock() {
            records.push(record);
        }
    }
}

struct PreparedUnits {
    result: Outcome<UnitVerdict>,
    attempts: usize,
    events: Vec<TraceRecord>,
}

#[cfg(test)]
thread_local! {
    static USED_PREPARED_UNITS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

fn prepare_private(
    artifact: &[u8],
    base: Digest,
    imported: &Engine,
    options: &KVMap,
    mut meter: Meter,
    stop: &AtomicBool,
) -> Option<PreparedUnits> {
    let mut limits = OleanCheckLimits::new(artifact.len(), meter.limits.source.admission.kernel);
    for pass in [
        &mut limits.decode.graph,
        &mut limits.decode.module,
        &mut limits.decode.declarations,
    ] {
        pass.max_objects = pass.max_objects.min(256 << 10);
    }
    limits.max_declarations = limits.max_declarations.min(meter.limits.max_work);
    limits.max_dependency_presentations = limits.max_dependency_presentations.min(256 << 10);
    let sink = Arc::new(DeferredVerdicts::default());
    let private = imported.with_trace_sink(
        imported
            .trace_sink()
            .map(|_| TraceSinkHandle::new(sink.clone())),
    );
    let mut result = readmit_units(
        artifact,
        base,
        &private,
        options,
        &mut meter,
        Some(stop),
        limits,
    )
    .ok()?;
    drop(private);
    match &mut result {
        Outcome::Complete(Ok(units)) => units.engine.trace_sink = imported.trace_sink().cloned(),
        Outcome::InternalFault(_) => {}
        // A tighter speculative ceiling cannot decide a record refusal.
        Outcome::Complete(Err(_)) | Outcome::Inconclusive(_) => return None,
    }
    let events = Arc::try_unwrap(sink).ok()?.0.into_inner().ok()?;
    if imported.trace_sink().is_some()
        && events.len() != meter.work
        && !matches!(result, Outcome::InternalFault(_))
    {
        return None;
    }
    Some(PreparedUnits {
        result,
        attempts: meter.work,
        events,
    })
}

#[allow(clippy::too_many_arguments)]
fn readmit_world(
    artifact_bytes: &[u8],
    extensions: &[RecordedExtension],
    expected_base_root: Digest,
    expected_result_root: Digest,
    module: &Name,
    imported: &Engine,
    options: &KVMap,
    meter: &mut Meter,
    cancellation: Option<&dyn CancellationProbe>,
    prefix: Option<&mut Option<Box<ReadmittedPrefix>>>,
    prepared: Option<PreparedUnits>,
) -> std::result::Result<Outcome<WorldVerdict>, SourceModuleCheckError> {
    let refuse = |refusal| Ok(Outcome::Complete(Err(refusal)));
    let result = if let Some(prepared) = prepared {
        #[cfg(test)]
        USED_PREPARED_UNITS.set(true);
        // The declaration phase charges exactly one work unit per checkpoint,
        // no bytes. A failed plan index faults after the poll, before the trace.
        let mut events = prepared.events.into_iter();
        for _ in 0..prepared.attempts {
            if let Some(reason) = record_checkpoint(meter, cancellation)? {
                return Ok(Outcome::Inconclusive(reason));
            }
            if let (Some(sink), Some(event)) = (imported.trace_sink(), events.next()) {
                sink.emit(event);
            }
        }
        prepared.result
    } else {
        let limits = OleanCheckLimits::new(
            artifact_bytes.len().max(1),
            meter.limits.source.admission.kernel,
        );
        readmit_units(
            artifact_bytes,
            expected_base_root,
            imported,
            options,
            meter,
            cancellation,
            limits,
        )?
    };
    let CheckedUnits {
        mut engine,
        base_root,
        declarations,
        reusable,
    } = match result {
        Outcome::Complete(Ok(units)) => units,
        Outcome::Complete(Err(refusal)) => return refuse(refusal),
        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
    };
    // Importers replay metadata in their own order. Only publish this snapshot
    // with the final RecordHit, after roots, journals and re-encoding all pass.
    if reusable && let Some(slot) = prefix {
        *slot = Some(Box::new(ReadmittedPrefix {
            base: imported.environment.clone(),
            admission: meter.limits.source.admission,
            engine: engine.clone(),
        }));
    }
    for extension in extensions {
        meter.work(1)?;
        let name = &extension.descriptor.name;
        let registered = match engine.environment.extension(name) {
            Some(existing) if existing.descriptor != extension.descriptor => {
                return refuse(ModuleRecordRefusal::Extension);
            }
            Some(_) => Ok(engine.environment.clone()),
            None => engine
                .environment
                .register_extension(extension.descriptor.clone()),
        };
        let Ok(mut environment) = registered else {
            return refuse(ModuleRecordRefusal::Extension);
        };
        for entry in &extension.entries {
            meter.work(1)?;
            meter.bytes(entry.len())?;
            match environment.push_extension_entry(name, Arc::<[u8]>::from(entry.as_slice())) {
                Ok(next) => environment = next,
                Err(_) => return refuse(ModuleRecordRefusal::Extension),
            }
        }
        engine.environment = environment;
    }
    let result_root = engine.environment.logical_root(options);
    if result_root.0 != expected_result_root {
        return refuse(ModuleRecordRefusal::ResultRoot);
    }
    let Ok(export) = replay::Export::capture(
        module,
        imported.environment(),
        engine.environment(),
        declarations,
        meter,
    ) else {
        return refuse(ModuleRecordRefusal::Extension);
    };
    Ok(Outcome::Complete(Ok((
        engine,
        base_root,
        result_root,
        export,
    ))))
}

/// Re-admit `record` for `module` over `imported`, the environment its own steps just
/// built. `Ok(Complete(Err(_)))` is a refused record; cancellation and internal faults
/// keep their typed forms, and a resource stop in the meter is the caller's error.
#[allow(clippy::too_many_arguments)]
pub(super) fn readmit(
    record: &SourceModuleRecord,
    module: &Name,
    header: &SourceHeader,
    imported: &Engine,
    public_imported: Option<&Engine>,
    options: &KVMap,
    write_budget: OleanWriteBudget,
    meter: &mut Meter,
    cancellation: Option<&dyn CancellationProbe>,
) -> std::result::Result<Outcome<Verdict>, SourceModuleCheckError> {
    let refuse = |refusal| Ok(Outcome::Complete(Err(refusal)));
    let mut prefixes = [None, None];
    let (engine, public_environment, base_root, result_root, export, artifact, image) = if header
        .module_system
    {
        let (Some(worlds), Some(public_imported)) = (&record.module_worlds, public_imported) else {
            return refuse(ModuleRecordRefusal::Artifact);
        };
        // Reserve a lane for Lake's other concurrent work. Never speculate
        // on an unbounded image or exceed the caller's calibrated stack.
        const STACK: usize = 64 << 20;
        let sizes = (64 << 10)..=(2 << 20);
        let mut limits = meter.limits;
        limits.max_work = (limits.max_work.saturating_sub(meter.work) / 2).min(2048);
        limits.max_extension_bytes = 0;
        let overlap = header.imports.is_empty()
            && limits.source.worker_threads >= 3
            && limits.source.admission.kernel.depth <= Budget::depth_for_stack_bytes(STACK)
            && limits.max_work > 0
            && sizes.contains(&record.artifact.len())
            && sizes.contains(&worlds.private_artifact.len());
        let mut public = || {
            readmit_world(
                &record.artifact,
                &record.extensions,
                worlds.public_base_root,
                worlds.public_result_root,
                module,
                public_imported,
                options,
                meter,
                cancellation,
                header.imports.is_empty().then_some(&mut prefixes[0]),
                None,
            )
        };
        let mut prepared = None;
        let result = if overlap {
            let stop = AtomicBool::new(false);
            std::thread::scope(|scope| {
                let worker = std::thread::Builder::new()
                    .name("fln-world-check".to_owned())
                    .stack_size(STACK)
                    .spawn_scoped(scope, || {
                        prepare_private(
                            &worlds.private_artifact,
                            record.base_root,
                            imported,
                            options,
                            Meter {
                                limits,
                                work: 0,
                                bytes: 0,
                            },
                            &stop,
                        )
                    });
                let result = public();
                if !matches!(result, Ok(Outcome::Complete(Ok(_)))) {
                    stop.store(true, Ordering::Relaxed);
                }
                if let Ok(worker) = worker {
                    prepared = worker
                        .join()
                        .unwrap_or_else(|e| std::panic::resume_unwind(e));
                }
                result
            })
        } else {
            public()
        };
        let (public_engine, _, _, public_export) = match result? {
            Outcome::Complete(Ok(world)) => world,
            Outcome::Complete(Err(refusal)) => return refuse(refusal),
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let (engine, base_root, result_root, private_export) = match readmit_world(
            &worlds.private_artifact,
            &worlds.private_extensions,
            record.base_root,
            record.result_root,
            module,
            imported,
            options,
            meter,
            cancellation,
            header.imports.is_empty().then_some(&mut prefixes[1]),
            prepared,
        )? {
            Outcome::Complete(Ok(world)) => world,
            Outcome::Complete(Err(refusal)) => return refuse(refusal),
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        // Every exported interface constant must correspond to a checked declaration
        // added by this module's private implementation world with identical signature.
        for (cname, pub_info) in public_engine.environment().constants() {
            meter.work(1)?;
            if public_imported.environment().contains(cname) {
                continue;
            }
            let Some(priv_info) = engine
                .environment()
                .find(cname)
                .filter(|_| !imported.environment().contains(cname))
            else {
                return refuse(ModuleRecordRefusal::Artifact);
            };
            if pub_info.constant_val().level_params != priv_info.constant_val().level_params
                || pub_info.constant_val().type_ != priv_info.constant_val().type_
            {
                return refuse(ModuleRecordRefusal::Artifact);
            }
        }
        let export = public_export
            .with_private(private_export)
            .for_source_imports();
        if export.require_artifact_support(module).is_err() {
            return refuse(ModuleRecordRefusal::Extension);
        }
        // Public interfaces may hide constructor helpers, inlining owners
        // and implemented_by targets. Restore their checked implementations
        // only after both worlds, their roots and public signatures agree.
        // Keep logical lookup public and require exact re-encoding below.
        let mut public = public_engine.environment().clone();
        let structures = fln_elab::records::imported::export::journal_name();
        if record.extensions.iter().any(|row| {
            row.descriptor.name == structures
                || fln_elab::implemented_by::supports(&row.descriptor)
                || fln_elab::csimp::supports_imported(&row.descriptor)
                || fln_elab::macro_inline::supports(&row.descriptor)
        }) {
            let mut limits = crate::IngressLimits::default();
            limits.max_nodes = limits
                .max_nodes
                .min(
                    usize::try_from(meter.limits.source.admission.kernel.steps)
                        .unwrap_or(usize::MAX),
                )
                .min(meter.limits.max_work.saturating_sub(meter.work));
            limits.max_literal_bytes = limits
                .max_literal_bytes
                .min(meter.limits.max_extension_bytes.saturating_sub(meter.bytes));
            let Ok((implementation, work, bytes)) = engine.runtime_environment_with_usage(limits)
            else {
                return refuse(ModuleRecordRefusal::Artifact);
            };
            meter.work(work)?;
            meter.bytes(bytes)?;
            public = public.with_imported_metadata_validation(&implementation.environment);
        }
        let Ok(artifact) = artifacts::PendingArtifact::capture(
            module,
            header,
            artifacts::ArtifactImports {
                environment: imported.environment(),
                parsers: None,
            },
            &engine,
            Some((public_imported.environment(), &public)),
            options,
            meter,
        ) else {
            return refuse(ModuleRecordRefusal::Artifact);
        };
        // Reuse the private admission worker's slot only after it joined.
        // Both images must still match the record byte for byte.
        let encoded = if overlap {
            artifact.encode_parallel(write_budget)
        } else {
            artifact.encode(write_budget)
        };
        let image = match encoded {
            Ok(encoded)
                if encoded.bytes == record.artifact
                    && encoded.companions.as_ref().is_some_and(|companions| {
                        companions.server == worlds.server_artifact
                            && companions.private == worlds.private_artifact
                    }) =>
            {
                encoded
            }
            _ => return refuse(ModuleRecordRefusal::Artifact),
        };
        (
            engine,
            Some(public),
            base_root,
            result_root,
            export,
            artifact,
            image,
        )
    } else {
        if record.module_worlds.is_some() || public_imported.is_some() {
            return refuse(ModuleRecordRefusal::Artifact);
        }
        let (engine, base_root, result_root, export) = match readmit_world(
            &record.artifact,
            &record.extensions,
            record.base_root,
            record.result_root,
            module,
            imported,
            options,
            meter,
            cancellation,
            header.imports.is_empty().then_some(&mut prefixes[1]),
            None,
        )? {
            Outcome::Complete(Ok(world)) => world,
            Outcome::Complete(Err(refusal)) => return refuse(refusal),
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let export = export.for_source_imports();
        if export.require_artifact_support(module).is_err() {
            return refuse(ModuleRecordRefusal::Extension);
        }
        let Ok(artifact) = artifacts::PendingArtifact::capture(
            module,
            header,
            artifacts::ArtifactImports {
                environment: imported.environment(),
                parsers: None,
            },
            &engine,
            None,
            options,
            meter,
        ) else {
            return refuse(ModuleRecordRefusal::Artifact);
        };
        let image = match artifact.encode(write_budget) {
            Ok(encoded) if encoded.bytes == record.artifact && encoded.companions.is_none() => {
                encoded
            }
            _ => return refuse(ModuleRecordRefusal::Artifact),
        };
        (
            engine,
            None,
            base_root,
            result_root,
            export,
            artifact,
            image,
        )
    };
    let count = |n: u64| usize::try_from(n).unwrap_or(usize::MAX);
    Ok(Outcome::Complete(Ok(RecordHit {
        engine,
        public_environment,
        export: Arc::new(export),
        prefixes,
        artifact: Arc::new(artifact),
        image,
        base_root,
        result_root,
        commands: count(record.commands),
        theorems: count(record.theorems),
        work: count(record.work),
        bytes: count(record.bytes),
    })))
}

/// How one module of a build was obtained.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ModuleDecision {
    /// Elaborated from source in this invocation.
    Elaborated,
    /// Reused from an earlier target of this same invocation.
    ReusedInSession,
    /// Re-admitted from a persisted record.
    Cached,
}

impl ModuleDecision {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Elaborated => "elaborated",
            Self::ReusedInSession => "reused-in-session",
            Self::Cached => "cached",
        }
    }
}

/// What the record store said for one module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ModuleRecordLookup {
    /// No store was configured, or the module was reused within this invocation.
    NotConsulted,
    Absent,
    Hit,
    Refused(ModuleRecordRefusal),
    /// The store could not be read; the reason is the store's.
    Unavailable(String),
}

impl ModuleRecordLookup {
    pub fn code(&self) -> Option<String> {
        match self {
            Self::NotConsulted => None,
            Self::Absent => Some("absent".to_owned()),
            Self::Hit => Some("hit".to_owned()),
            Self::Refused(refusal) => Some(format!("refused:{}", refusal.code())),
            Self::Unavailable(_) => Some("unavailable".to_owned()),
        }
    }
}

/// Whether a record was written for an elaborated module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ModuleRecordWrite {
    NotAttempted,
    Stored,
    Failed(String),
}

impl ModuleRecordWrite {
    pub fn code(&self) -> Option<&'static str> {
        match self {
            Self::NotAttempted => None,
            Self::Stored => Some("stored"),
            Self::Failed(_) => Some("failed"),
        }
    }
}

/// One module's provenance in a build, in the build's module order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleProvenance {
    pub name: Name,
    pub decision: ModuleDecision,
    /// Present whenever a record store was configured and consulted.
    pub key: Option<SourceModuleKey>,
    pub record: ModuleRecordLookup,
    pub record_write: ModuleRecordWrite,
    pub result_root: LogicalRoot,
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::RefCell;

    /// Records in memory, so a test can read, forge and re-file them.
    #[derive(Default)]
    struct Memory(RefCell<BTreeMap<SourceModuleKey, Vec<u8>>>);
    impl SourceModuleStore for Memory {
        fn load(&self, key: SourceModuleKey) -> std::result::Result<Option<Vec<u8>>, String> {
            Ok(self.0.borrow().get(&key).cloned())
        }
        fn save(&self, key: SourceModuleKey, bytes: &[u8]) -> std::result::Result<(), String> {
            self.0.borrow_mut().insert(key, bytes.to_vec());
            Ok(())
        }
    }

    fn n(text: &str) -> Name {
        Name::from_components(text.split('.'))
    }

    const GRAPH: [(&str, &str); 4] = [
        ("Base", "prelude\ndef base (P : Prop) (h : P) : P := h\n"),
        (
            "Left",
            "prelude\nimport Base\ndef left (P : Prop) (h : P) : P := base P h\n",
        ),
        (
            "Right",
            "prelude\nimport Base\ndef right (P : Prop) (h : P) : P := base P h\n",
        ),
        (
            "Main",
            "prelude\nimport Left\nimport Right\ntheorem use (P : Prop) (h : P) : P := left P (right P h)\n",
        ),
    ];

    /// One whole invocation: a fresh session, as a new process would have.
    fn build(store: &Memory, checker: CheckerIdentity) -> SourceModuleBuild {
        compile(store, checker, fln_core::mode::Mode::DEFAULT, &GRAPH)
            .unwrap()
            .into_complete()
            .unwrap()
    }

    /// [`build`] of any graph whose entry is `Main`, by an engine in `mode`.
    fn compile(
        store: &Memory,
        checker: CheckerIdentity,
        mode: fln_core::mode::Mode,
        graph: &[(&str, &str)],
    ) -> std::result::Result<Outcome<SourceModuleBuild>, SourceModuleBuildError> {
        let names: Vec<_> = graph.iter().map(|(name, _)| n(name)).collect();
        let inputs: Vec<_> = graph
            .iter()
            .zip(&names)
            .map(|((_, source), name)| SourceModuleInput {
                name,
                source: source.as_bytes(),
            })
            .collect();
        let limits = SourceModuleCheckLimits::new(SourceCheckLimits::new(
            EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
        ));
        let mut session = SourceModuleSession::new(
            Engine::builder().mode(mode).build_empty(),
            KVMap::new(),
            limits,
            SourceModuleCacheLimits::default(),
        );
        session.compile_with_records(
            &inputs,
            &n("Main"),
            OleanWriteBudget::default(),
            Some(PersistedModules { checker, store }),
            None,
        )
    }

    fn rows(build: &SourceModuleBuild) -> Vec<(String, ModuleDecision, Option<String>)> {
        build
            .modules
            .iter()
            .map(|row| {
                (
                    row.name.to_display_string(),
                    row.decision,
                    row.record.code(),
                )
            })
            .collect()
    }

    fn products(build: &SourceModuleBuild) -> Vec<(Name, Vec<u8>)> {
        build
            .artifacts
            .iter()
            .map(|artifact| (artifact.name.clone(), artifact.bytes.clone()))
            .collect()
    }

    fn key_of(build: &SourceModuleBuild, module: &str) -> SourceModuleKey {
        build
            .modules
            .iter()
            .find(|row| row.name == n(module))
            .and_then(|row| row.key)
            .unwrap()
    }

    fn checker(label: &[u8]) -> CheckerIdentity {
        CheckerIdentity::of_executable(label)
    }

    #[test]
    fn private_worker_preserves_ordered_admission_effects() {
        use std::fmt::Write;

        struct Polls {
            trace: Arc<DeferredVerdicts>,
            samples: RefCell<Vec<usize>>,
            stop: usize,
        }
        impl CancellationProbe for Polls {
            fn is_cancelled(&self) -> bool {
                let mut samples = self.samples.borrow_mut();
                samples.push(self.trace.0.lock().unwrap().len());
                samples.len() == self.stop
            }
        }
        let mut source = String::from(
            "module\nprelude\npublic inductive Token where | left | right\n\
             private def hidden (x : Token) : Token := x\n",
        );
        for i in 0..192 {
            writeln!(
                source,
                "@[expose] public def token{i} (x : Token) : Token := x"
            )
            .unwrap();
        }
        let store = Memory::default();
        let id = checker(b"ordered-worlds");
        let cold = compile(
            &store,
            id,
            fln_core::mode::Mode::DEFAULT,
            &[("Main", &source)],
        )
        .unwrap()
        .into_complete()
        .unwrap();
        let key = key_of(&cold, "Main");
        let owner = n("Main");
        let record =
            SourceModuleRecord::parse(&store.load(key).unwrap().unwrap(), key, id, &owner).unwrap();
        let header = parse_source_header(source.as_bytes()).unwrap();
        // Persisted images do not yet carry the compiler's IR signatures.
        // Check their actual lengths, independently of final product sizes.
        let worlds = record.module_worlds.as_ref().unwrap();
        for size in [record.artifact.len(), worlds.private_artifact.len()] {
            assert!(((64 << 10)..=(2 << 20)).contains(&size), "{size}");
        }
        let run = |record: &SourceModuleRecord, jobs, stop, work, bytes, traced: bool| {
            let probe = Polls {
                trace: Arc::default(),
                samples: RefCell::default(),
                stop,
            };
            let sink = traced.then(|| TraceSinkHandle::new(probe.trace.clone()));
            let base = Engine::builder()
                .build_empty()
                .with_trace_sink(sink.clone());
            let mut limits = SourceModuleCheckLimits::new(
                SourceCheckLimits::new(EngineAdmissionLimits::for_stack_bytes(2 << 20))
                    .with_worker_threads(jobs),
            );
            limits.max_work = work;
            limits.max_extension_bytes = bytes;
            let mut meter = Meter {
                limits,
                work: 0,
                bytes: 0,
            };
            USED_PREPARED_UNITS.set(false);
            let result = readmit(
                record,
                &owner,
                &header,
                &base,
                Some(&base),
                &KVMap::new(),
                OleanWriteBudget::default(),
                &mut meter,
                Some(&probe),
            )
            .map_err(|error| error.to_string())
            .map(|outcome| {
                outcome.map_complete(|hit| {
                    hit.map(|hit| {
                        assert_eq!(hit.image.bytes, cold.artifacts[0].bytes);
                        assert_eq!(hit.result_root.0, record.result_root);
                        let check_sink = |engine: &Engine| match (&sink, engine.trace_sink()) {
                            (Some(a), Some(b)) => assert!(Arc::ptr_eq(&a.0, &b.0)),
                            (None, None) => {}
                            _ => panic!("returned engine changed its trace sink"),
                        };
                        check_sink(&hit.engine);
                        for prefix in hit.prefixes {
                            check_sink(&prefix.unwrap().engine);
                        }
                    })
                })
            });
            let mut events = probe.trace.0.lock().unwrap().clone();
            for event in &mut events {
                assert_eq!(event.seq, 0);
                event.elapsed_us = 0;
            }
            let samples = probe.samples.into_inner();
            (result, meter.work, meter.bytes, samples, events)
        };
        let full = usize::MAX;
        let serial = run(&record, 1, 0, full, full, true);
        assert_eq!(serial.0, Ok(Outcome::Complete(Ok(()))));
        assert!(!USED_PREPARED_UNITS.get());
        assert!(serial.3.len() > 384);
        assert_eq!(serial.3, (0..serial.4.len()).collect::<Vec<_>>());
        assert_eq!(run(&record, 2, 0, full, full, true), serial);
        assert!(!USED_PREPARED_UNITS.get());
        assert_eq!(run(&record, 3, 0, full, full, true), serial);
        assert!(USED_PREPARED_UNITS.get());

        let mut bad_private = record.clone();
        bad_private.base_root.0[0] ^= 1;
        let public = run(&bad_private, 1, 0, full, full, true);
        assert_eq!(
            public.0,
            Ok(Outcome::Complete(Err(ModuleRecordRefusal::BaseRoot)))
        );
        let mut bad_both = bad_private.clone();
        let worlds = bad_both.module_worlds.as_mut().unwrap();
        worlds.public_result_root.0[0] ^= 1;
        let stop = public.3.len() + 2;
        for (input, cancel, work, bytes, traced) in [
            (&record, 0, full, full, false),
            (&record, 1, full, full, true),
            (&record, stop, full, full, true),
            (&record, stop, public.1 + 1, full, true),
            (&record, 0, full, public.2, true),
            (&bad_private, 0, full, full, true),
            (&bad_both, 0, full, full, true),
        ] {
            let expected = run(input, 1, cancel, work, bytes, traced);
            assert_eq!(run(input, 8, cancel, work, bytes, traced), expected);
            if cancel == stop && work == full {
                assert!(USED_PREPARED_UNITS.get());
                assert!(matches!(expected.0, Ok(Outcome::Inconclusive(_))));
                assert_eq!((expected.1, expected.4.len()), (public.1 + 2, stop - 1));
            } else if work != full {
                assert!(expected.0.is_err());
                assert_eq!(expected.3.len(), stop - 1);
            }
        }
    }

    #[test]
    fn readmitted_prefix_reuses_checked_definitions_but_replays_opaques() {
        for (source, declarations, opaque) in [
            (GRAPH[0].1, 1, false),
            (
                "prelude\naxiom lcAny : Type\naxiom lcErased : Type\n\
                 opaque sealed.{u} {A : Sort u} (x : A) : A := x\n",
                3,
                true,
            ),
        ] {
            let graph = [("Base", source), ("Main", "prelude\nimport Base\n")];
            let store = Memory::default();
            let run = || {
                compile(
                    &store,
                    checker(b"prefix"),
                    fln_core::mode::Mode::DEFAULT,
                    &graph,
                )
                .unwrap()
                .into_complete()
                .unwrap()
            };
            let cold = run();
            let warm = run();
            assert_eq!(cold.checked.replayed_declarations, declarations);
            assert_eq!(warm.persisted_modules, 2);
            assert_eq!(
                warm.checked.replayed_declarations,
                if opaque { declarations } else { 0 }
            );
            assert_eq!(products(&cold), products(&warm));
            assert_eq!(
                cold.checked.entry_imported_logical_root,
                warm.checked.entry_imported_logical_root
            );
            for build in [&cold, &warm] {
                let engine = &build.checked.checked.engine;
                assert_eq!(
                    matches!(
                        engine.environment.find(&n("sealed")),
                        Some(ConstantInfo::Opaque(_))
                    ),
                    opaque
                );
                assert_eq!(engine.executable_opaques.contains(&n("sealed")), opaque);
            }
        }
    }

    #[test]
    fn readmitted_prefix_charges_before_polling_and_respects_admission_limits() {
        struct Cancel;
        impl CancellationProbe for Cancel {
            fn is_cancelled(&self) -> bool {
                true
            }
        }
        let store = Memory::default();
        let id = checker(b"prefix");
        let cold = build(&store, id);
        let key = key_of(&cold, "Base");
        let owner = n("Base");
        let record =
            SourceModuleRecord::parse(&store.load(key).unwrap().unwrap(), key, id, &owner).unwrap();
        let modules = [SourceModuleInput {
            name: &owner,
            source: GRAPH[0].1.as_bytes(),
        }];
        let base = Engine::builder().build_empty();
        let options = KVMap::new();
        let limits = SourceModuleCheckLimits::new(SourceCheckLimits::new(
            EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
        ));
        let mut meter = Meter::for_imports(limits);
        let plan = graph::Plan::new(&modules, &owner, base.imported_modules(), &mut meter).unwrap();
        let mut hit = readmit(
            &record,
            &owner,
            &plan.headers[0],
            &base,
            None,
            &options,
            OleanWriteBudget::default(),
            &mut meter,
            None,
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .unwrap();
        let mut replay =
            contexts::ImportReplay::new(&base, None, &plan, &modules, &options, Some(&Cancel));
        replay.insert_record(0, &mut hit);
        let steps = [contexts::Step::Source(0, true)];
        let mut meter = Meter::for_imports(limits);
        meter.limits.max_work = 0;
        assert!(matches!(
            replay.declarations(base.clone(), &steps, false, &mut meter),
            Err(SourceModuleCheckError::Limit {
                resource: "module work",
                limit: 0,
            })
        ));
        let mut meter = Meter::for_imports(limits);
        assert!(matches!(
            replay.declarations(base.clone(), &steps, false, &mut meter),
            Ok(Outcome::Inconclusive(reason))
                if reason == Inconclusive::cancelled("source-modules/replay-declaration")
        ));
        assert_eq!(meter.work, 1);
        replay.cancellation = None;
        for expected in [0, 1] {
            let mut meter = Meter::for_imports(limits);
            if expected == 1 {
                meter.limits.source.admission.high_risk_k1_steps ^= 1;
            }
            let (engine, count) = replay
                .declarations(base.clone(), &steps, false, &mut meter)
                .unwrap()
                .into_complete()
                .unwrap();
            assert_eq!(count, expected);
            assert_eq!(meter.work, 1);
            assert!(engine.environment.contains(&n("base")));
            assert!(engine.checker_environment.is_some());
        }
    }

    #[test]
    fn simp_journals_survive_a_fresh_persisted_build_session() {
        for (library, rule) in [
            (
                "prelude\nnoncomputable def wrap.{u} {A : Sort u} (x : A) : A := x\n\
                 attribute [reducible] wrap\nattribute [simp] wrap",
                "wrap",
            ),
            (
                "prelude\ninductive Eq.{u} {A : Sort u} : A -> A -> Prop where | refl (a : A) : Eq a a\n\
                 noncomputable def wrap.{u} {A : Sort u} (x : A) : A := x\n\
                 @[simp 900] theorem unwrap.{u} {A : Sort u} (x : A) : wrap x = x := by rfl\n\
                 attribute [irreducible] wrap",
                "unwrap",
            ),
            (
                "prelude\nnoncomputable def wrap.{u} {A : Sort u} (x : A) : A := x\n\
                 attribute [reducible] wrap\nattribute [simp] wrap\nattribute [-simp] wrap",
                "wrap",
            ),
            (
                "prelude\ninductive Eq.{u} {A : Sort u} : A -> A -> Prop where | refl (a : A) : Eq a a\n\
                 noncomputable def wrap.{u} {A : Sort u} (x : A) : A := x\n\
                 @[simp 900] theorem unwrap.{u} {A : Sort u} (x : A) : wrap x = x := by rfl\n\
                 attribute [irreducible] wrap\nattribute [-simp] unwrap",
                "unwrap",
            ),
        ] {
            let graph = [
                ("Base", library),
                (
                    "Main",
                    "prelude\nimport Base\nnoncomputable def use.{u} {A : Sort u} (x : A) : A := wrap x",
                ),
            ];
            let store = Memory::default();
            let identity = checker(b"simp-journal-replay");
            let run = || {
                compile(&store, identity, fln_core::mode::Mode::DEFAULT, &graph)
                    .unwrap()
                    .into_complete()
                    .unwrap()
            };
            let cold = run();
            assert_eq!((cold.elaborated_modules, cold.persisted_modules), (2, 0));
            let warm = run();
            assert_eq!((warm.elaborated_modules, warm.persisted_modules), (0, 2));
            assert_eq!(products(&warm), products(&cold));
            assert_eq!(
                warm.checked.checked.result_logical_root,
                cold.checked.checked.result_logical_root
            );
            let rules =
                fln_elab::source::scope::simp::read(warm.checked.checked.engine.environment())
                    .unwrap();
            assert_eq!(rules.len(), 1);
            assert_eq!(rules[0].declaration, n(rule));
        }
    }

    #[test]
    fn named_simp_journals_survive_a_fresh_persisted_build_session() {
        let graph = [
            (
                "Base",
                "prelude\n\
                 inductive Eq.{u} {A : Sort u} : A -> A -> Prop where | refl (a : A) : Eq a a\n\
                 noncomputable def wrap.{u} {A : Sort u} (x : A) : A := x\n\
                 @[method_specs_simp] theorem unwrap.{u} {A : Sort u} (x : A) : wrap x = x := by rfl\n\
                 attribute [irreducible] wrap",
            ),
            (
                "Main",
                "prelude\nimport Base\n\
                 theorem use.{u} {A : Sort u} (x : A) : wrap (wrap x) = x := by simp only [method_specs_simp]",
            ),
        ];
        let store = Memory::default();
        let identity = checker(b"named-simp-journal-replay");
        let run = || {
            compile(&store, identity, fln_core::mode::Mode::DEFAULT, &graph)
                .unwrap()
                .into_complete()
                .unwrap()
        };
        let cold = run();
        assert_eq!((cold.elaborated_modules, cold.persisted_modules), (2, 0));
        let warm = run();
        assert_eq!(
            (warm.elaborated_modules, warm.persisted_modules),
            (0, 2),
            "{:?}",
            rows(&warm)
        );
        assert_eq!(products(&warm), products(&cold));
        assert_eq!(
            warm.checked.checked.result_logical_root,
            cold.checked.checked.result_logical_root
        );
    }

    #[test]
    fn source_grammar_journal_validation_in_persisted_records_matches_replay() {
        let graph = [(
            "Main",
            "prelude\nnoncomputable def identity.{u} {A : Sort u} (x : A) : A := x\n",
        )];
        let store = Memory::default();
        let identity = checker(b"grammar-journal-parse");
        let cold = compile(&store, identity, fln_core::mode::Mode::DEFAULT, &graph)
            .unwrap()
            .into_complete()
            .unwrap();
        let main_key = key_of(&cold, "Main");
        let original_bytes = store.0.borrow()[&main_key].clone();
        let original =
            SourceModuleRecord::parse(&original_bytes, main_key, identity, &n("Main")).unwrap();

        // Build a valid complete-module parser journal entry directly via the
        // grammar journal publisher so this test cannot drift from the wire codec.
        let mut syntax_module = fln_parse::extensions::NativeSyntaxModule::default();
        syntax_module
            .declarations
            .push(Arc::new(fln_parse::extensions::SyntaxDecl {
                module: n("Main"),
                decl: Name::from_components(["Main", "atomParser"]),
                category: Some(Name::from_components(["term"])),
                scope: None,
                leading: true,
                priority: 37,
                descr: fln_parse::extensions::Descr::Node {
                    kind: Name::from_components(["Main", "atomParser"]),
                    prec: 37,
                    body: Box::new(fln_parse::extensions::Descr::Symbol("atom%".into())),
                },
            }));
        let published = super::super::grammar::publish_module(
            cold.checked.checked.engine.environment(),
            &syntax_module,
            &std::collections::BTreeMap::new(),
            true,
            true,
        )
        .unwrap();
        let state = published
            .extension(&super::super::grammar::journal_name())
            .expect("published grammar journal");
        let valid_entries: Vec<Vec<u8>> = state
            .entries()
            .map(|entry| entry.payload.to_vec())
            .collect();
        let with_grammar = SourceModuleRecord {
            extensions: vec![RecordedExtension {
                descriptor: state.descriptor.clone(),
                entries: valid_entries.clone(),
            }],
            ..original.clone()
        };
        let parsed =
            SourceModuleRecord::parse(&with_grammar.to_bytes(), main_key, identity, &n("Main"))
                .expect("valid complete-module source grammar journal must parse");
        assert_eq!(parsed.extensions, with_grammar.extensions);

        // Negative controls: corrupted payload, empty rows, and wrong descriptor
        // must all be refused with `ModuleRecordRefusal::Extension`.
        let mut corrupted_entries = valid_entries.clone();
        corrupted_entries[0][0] ^= 0xff;
        let corrupted = SourceModuleRecord {
            extensions: vec![RecordedExtension {
                descriptor: state.descriptor.clone(),
                entries: corrupted_entries,
            }],
            ..original.clone()
        };
        assert_eq!(
            SourceModuleRecord::parse(&corrupted.to_bytes(), main_key, identity, &n("Main")),
            Err(ModuleRecordRefusal::Extension)
        );

        let empty = SourceModuleRecord {
            extensions: vec![RecordedExtension {
                descriptor: state.descriptor.clone(),
                entries: Vec::new(),
            }],
            ..original.clone()
        };
        assert_eq!(
            SourceModuleRecord::parse(&empty.to_bytes(), main_key, identity, &n("Main")),
            Err(ModuleRecordRefusal::Extension)
        );

        let wrong_descriptor = SourceModuleRecord {
            extensions: vec![RecordedExtension {
                descriptor: ExtensionDescriptor {
                    provenance: PayloadProvenance::Opaque,
                    ..state.descriptor.clone()
                },
                entries: valid_entries,
            }],
            ..original
        };
        assert_eq!(
            SourceModuleRecord::parse(&wrong_descriptor.to_bytes(), main_key, identity, &n("Main")),
            Err(ModuleRecordRefusal::Extension)
        );
    }

    #[test]
    fn default_journals_replay_across_persisted_diamond_builds() {
        let graph = [
            (
                "Base",
                "prelude\naxiom lcAny : Type\naxiom lcErased : Type\ninductive First where | mk\ninductive Second where | mk\nclass Choice (A : Type) where\n  value : A\n@[default_instance] def firstChoice : Choice First := Choice.mk First.mk\ndef secondChoice : Choice Second := Choice.mk Second.mk",
            ),
            (
                "Left",
                "prelude\nimport Base\nattribute [default_instance] secondChoice\nattribute [default_instance] secondChoice",
            ),
            ("Right", "prelude\nimport Base"),
            (
                "Main",
                "prelude\nimport Left\nimport Right\ndef bare := @Choice.value\ndef inferred := let value : _ := Choice.value; value\ndef selected (P : Second -> Prop) (h : P Second.mk) : P inferred := h",
            ),
        ];
        let store = Memory::default();
        let identity = checker(b"default-instance-replay");
        let run = || {
            compile(&store, identity, fln_core::mode::Mode::DEFAULT, &graph)
                .unwrap()
                .into_complete()
                .unwrap()
        };
        let cold = run();
        assert_eq!((cold.elaborated_modules, cold.persisted_modules), (4, 0));
        let warm = run();
        assert_eq!((warm.elaborated_modules, warm.persisted_modules), (0, 4));
        assert_eq!(products(&warm), products(&cold));
        assert_eq!(
            warm.checked.checked.result_logical_root,
            cold.checked.checked.result_logical_root
        );
        let env = warm.checked.checked.engine.environment();
        assert!(matches!(
            env.find(&n("bare")).unwrap().constant_val().type_.node(),
            fln_core::expr::ExprNode::ForallE {
                binder_info: fln_core::expr::BinderInfo::Implicit,
                ..
            }
        ));
        assert_eq!(
            env.find(&n("inferred")).unwrap().constant_val().type_,
            fln_core::expr::Expr::const_(n("Second"), vec![])
        );
        let defaults = fln_elab::instances::defaults::read(env).unwrap();
        assert_eq!(defaults.len(), 3);
        assert_eq!(defaults[0].candidate.declaration, n("secondChoice"));
        assert_eq!(defaults[1].candidate.declaration, n("secondChoice"));
        assert_eq!(defaults[0].candidate.order, 2);
        assert_eq!(defaults[1].candidate.order, 1);

        // A cached row gets exactly its registered descriptor and one journal
        // slot. Familiar names do not authorize altered merge semantics or a
        // second journal section containing another copy of the same suffix.
        let key = key_of(&cold, "Left");
        let original = SourceModuleRecord::parse(
            &store.load(key).unwrap().unwrap(),
            key,
            identity,
            &n("Left"),
        )
        .unwrap();
        let index = original
            .extensions
            .iter()
            .position(|row| row.descriptor.name == fln_elab::instances::defaults::journal_name())
            .unwrap();
        let mut altered = original.clone();
        altered.extensions[index].descriptor.merge = MergeSemantics::SetUnion;
        let mut repeated = original.clone();
        repeated.extensions.push(original.extensions[index].clone());
        for record in [altered, repeated] {
            assert!(matches!(
                SourceModuleRecord::parse(&record.to_bytes(), key, identity, &n("Left")),
                Err(ModuleRecordRefusal::Extension)
            ));
        }
    }

    /// A record a frontier session wrote never answers a default lookup: frontier admits
    /// recursor code the default refuses (bead `franken_lean-z8j.1.6.6`), and re-admission
    /// does not elaborate, so the mode is part of the key. The default session misses,
    /// elaborates, and refuses as the pin does.
    #[test]
    fn a_frontier_record_never_answers_a_default_lookup() {
        let graph = [(
            "Main",
            "prelude\ninductive T where | a | b (x : T)\ndef f (t : T) : T := T.rec (motive := fun _ => T) T.a (fun _ ih => T.b ih) t\n",
        )];
        let store = Memory::default();
        let identity = checker(b"one");
        let frontier = compile(&store, identity, fln_core::mode::Mode::Frontier, &graph)
            .unwrap()
            .into_complete()
            .unwrap();
        assert_eq!(frontier.modules[0].record_write, ModuleRecordWrite::Stored);
        let again = compile(&store, identity, fln_core::mode::Mode::Frontier, &graph)
            .unwrap()
            .into_complete()
            .unwrap();
        assert_eq!(again.modules[0].record, ModuleRecordLookup::Hit);
        let refusal = compile(&store, identity, fln_core::mode::Mode::DEFAULT, &graph)
            .expect_err("the default session elaborates the module and refuses it");
        assert!(
            format!("{refusal:?}").contains("UnsupportedRecursor"),
            "{refusal:?}"
        );
    }

    #[test]
    fn generated_field_defaults_keep_the_same_ir_after_record_readmission() {
        let store = Memory::default();
        let graph = [(
            "Main",
            "module\nprelude\npublic section\n\
             inductive Token where | left | right\n\
             structure Parent where\n  value : Token := Token.left\n\
             structure Child extends Parent\n\
             structure Manual where\n  value : Token\n\
             def Manual.value._default : Token := Token.right\n\
             def selected : Token := ({} : Child).value",
        )];
        let run = |hits| {
            let mut build = compile(
                &store,
                checker(b"record-default-ir"),
                fln_core::mode::Mode::DEFAULT,
                &graph,
            )
            .unwrap()
            .into_complete()
            .unwrap();
            assert_eq!(build.persisted_modules, hits);
            let limits = SourceModuleIrLimits::new(crate::EngineExecutionLimits::new(
                Budget::for_stack_bytes(2 * 1024 * 1024),
            ));
            let ir = build.artifacts[0]
                .compile_ir(limits)
                .unwrap()
                .into_complete()
                .unwrap();
            (ir.bytes, products(&build))
        };
        let cold = run(0);
        assert_eq!(run(1), cold);
    }

    #[test]
    fn artifact_journals_replay_structures_aliases_and_macro_inline_across_sessions() {
        let graph = [
            (
                "Base",
                concat!(
                    "prelude\nnamespace Original\ninductive Token where | mk\n",
                    "def identity (x : Token) : Token := x\nend Original\n",
                    "namespace Public\nexport Original (Token identity)\nend Public\n",
                    "structure Parent where\n  value : Original.Token\n",
                    "structure Box extends Parent where\n  extra : Original.Token\n",
                    "@[macro_inline] def choose (x : Original.Token) : Original.Token := x\n",
                    "@[macro_inline, noinline] def strict (x : Original.Token) : Original.Token := x\n",
                    "@[inline_if_reduce] def conditional (x : Original.Token) : Original.Token := x\n",
                    "@[always_inline] def eager (x : Original.Token) : Original.Token := x\n",
                    "@[macro_inline] abbrev short (x : Original.Token) : Original.Token := x",
                ),
            ),
            (
                "Main",
                "prelude\nimport Base\ndef pick (b : Box) : Public.Token := choose (Public.identity b.value)",
            ),
        ];
        let store = Memory::default();
        let identity = checker(b"artifact-journal-replay");
        let run = || {
            compile(&store, identity, fln_core::mode::Mode::DEFAULT, &graph)
                .unwrap()
                .into_complete()
                .unwrap()
        };
        let cold = run();
        assert_eq!((cold.elaborated_modules, cold.persisted_modules), (2, 0));
        let warm = run();
        assert_eq!(
            (warm.elaborated_modules, warm.persisted_modules),
            (0, 2),
            "{:?}",
            rows(&warm)
        );
        assert!(warm.modules.iter().all(|row| {
            row.decision == ModuleDecision::Cached && row.record == ModuleRecordLookup::Hit
        }));
        assert_eq!(products(&warm), products(&cold));
        assert_eq!(
            warm.checked.checked.result_logical_root,
            cold.checked.checked.result_logical_root
        );

        use fln_elab::macro_inline::{Kind, read_kind};
        let env = warm.checked.checked.engine.environment();
        for (kind, name) in [
            (Kind::Inline, "short"),
            (Kind::AlwaysInline, "eager"),
            (Kind::MacroInline, "choose"),
            (Kind::NoInline, "strict"),
            (Kind::InlineIfReduce, "conditional"),
        ] {
            assert_eq!(
                read_kind(env, kind).unwrap(),
                std::collections::BTreeSet::from([n(name)])
            );
        }

        // The parent suffix has its own identity. A valid seal cannot opt
        // it into different merge semantics.
        let key = key_of(&cold, "Base");
        let mut record = SourceModuleRecord::parse(
            &store.load(key).unwrap().unwrap(),
            key,
            identity,
            &n("Base"),
        )
        .unwrap();
        let parents = fln_elab::records::imported::export::parent_journal_name();
        let suffix = record
            .extensions
            .iter_mut()
            .find(|row| row.descriptor.name == parents)
            .expect("Box must persist its Parent subobject");
        assert_eq!(suffix.entries.len(), 1);
        suffix.descriptor.merge = MergeSemantics::SetUnion;
        assert_eq!(
            SourceModuleRecord::parse(&record.to_bytes(), key, identity, &n("Base")),
            Err(ModuleRecordRefusal::Extension)
        );
    }

    fn executable_journal_graph(base: &str) -> [(&str, &str); 4] {
        [
            ("Base", base),
            ("Left", "prelude\nimport Base"),
            ("Right", "prelude\nimport Base"),
            (
                "Main",
                "prelude\nimport Left\nimport Right\ndef use (A : Type) (x y : A) : A := logical A x y",
            ),
        ]
    }

    const IMPLEMENTED_BY_SOURCE: &str = "prelude\n\
        axiom lcAny : Type\n\
        axiom lcErased : Type\n\
        def first.{u} (A : Sort u) (x y : A) : A := x\n\
        def second.{u} (A : Sort u) (x y : A) : A := y\n\
        @[implemented_by second] def logical.{v} (A : Sort v) (x y : A) : A := x";

    const EXTERN_SOURCE: &str = r##"prelude
axiom lcAny : Type
axiom lcErased : Type
@[extern c inline "#1" cpp "foreign_λ"] axiom logical.{u} : (A : Sort u) -> A -> A -> A
@[extern "first", extern "last"] axiom last.{u} : (A : Sort u) -> A -> A
@[extern] axiom adhoc.{u} : (A : Sort u) -> A -> A
"##;

    fn replay_executable_journal(base: &str) -> (SourceModuleBuild, SourceModuleBuild) {
        let graph = executable_journal_graph(base);
        let store = Memory::default();
        let identity = checker(b"executable-journal-replay");
        let run = || {
            compile(&store, identity, fln_core::mode::Mode::DEFAULT, &graph)
                .unwrap()
                .into_complete()
                .unwrap()
        };
        let cold = run();
        assert_eq!((cold.elaborated_modules, cold.persisted_modules), (4, 0));
        assert!(
            cold.modules
                .iter()
                .all(|row| row.record_write == ModuleRecordWrite::Stored)
        );
        let warm = run();
        assert_eq!(
            (warm.elaborated_modules, warm.persisted_modules),
            (0, 4),
            "{:?}",
            rows(&warm)
        );
        assert!(warm.modules.iter().all(|row| {
            row.decision == ModuleDecision::Cached && row.record == ModuleRecordLookup::Hit
        }));
        assert_eq!(products(&warm), products(&cold));
        assert_eq!(
            warm.checked.checked.result_logical_root,
            cold.checked.checked.result_logical_root
        );
        (cold, warm)
    }

    #[test]
    fn no_confusion_tags_survive_a_persisted_diamond_and_stay_in_the_owner() {
        let source = r#"prelude
axiom lcAny : Type
axiom lcErased : Type
axiom lcVoid : Type
universe u
noncomputable def id {A : Sort u} (a : A) : A := a
set_option bootstrap.inductiveCheckResultingUniverse false in
inductive PUnit : Sort u where
  | unit : PUnit
inductive Eq {A : Sort u} : A → A → Prop where
  | refl (a : A) : Eq a a
noncomputable abbrev Eq.ndrec.{u1, u2} {A : Sort u2} {a : A} {motive : A → Sort u1}
    (m : motive a) {b : A} (h : Eq a b) : motive b := h.rec m
inductive HEq : {A : Sort u} → A → {B : Sort u} → B → Prop where
  | refl (a : A) : HEq a a
inductive Chain where
  | stop
  | next (tail : Chain)
def logical (A : Type) (x y : A) : A := x
"#;
        let (cold, warm) = replay_executable_journal(source);
        for build in [&cold, &warm] {
            let env = build.checked.checked.engine.environment();
            let tags = fln_elab::aux_recursors::AuxRecursors::read_no_confusion(env).unwrap();
            let auxiliary = fln_elab::aux_recursors::AuxRecursors::read(env).unwrap();
            assert_eq!(tags.len(), 2);
            for helper in [n("Chain.noConfusion"), n("Chain.next.noConfusion")] {
                assert!(tags.contains(&helper));
                assert!(!auxiliary.contains(&helper));
            }
            for artifact in &build.artifacts {
                let blocks = fln_olean::region::OleanView::parse(&artifact.bytes)
                    .unwrap()
                    .extension_payloads(Default::default(), 1 << 20)
                    .unwrap();
                let decoded =
                    fln_olean::source_extensions::decode(&blocks, Default::default()).unwrap();
                assert_eq!(
                    decoded.no_confusion.len(),
                    if artifact.name == n("Base") { 2 } else { 0 }
                );
            }
        }
    }

    #[test]
    fn csimp_proof_and_selected_constant_survive_a_persisted_diamond() {
        let source = "prelude\n\
            axiom lcAny : Type\n\
            axiom lcErased : Type\n\
            inductive Eq.{u} {A : Sort u} : A -> A -> Prop where | refl (a : A) : Eq a a\n\
            noncomputable def logical (A : Type) (x y : A) : A := x\n\
            def executable (A : Type) (x y : A) : A := x\n\
            @[csimp] theorem redirect : Eq logical executable := Eq.refl logical";
        let (cold, warm) = replay_executable_journal(source);
        for build in [cold, warm] {
            let env = build.checked.checked.engine.environment();
            assert!(env.contains(&n("redirect")));
            assert_eq!(
                fln_elab::csimp::read(env).unwrap().get(&n("logical")),
                Some(&n("executable"))
            );
        }
    }

    #[test]
    fn implemented_by_journals_survive_a_fresh_persisted_diamond_build() {
        use fln_elab::implemented_by::ImplementedByTable;

        let (cold, warm) = replay_executable_journal(IMPLEMENTED_BY_SOURCE);
        let before = ImplementedByTable::read(cold.checked.checked.engine.environment()).unwrap();
        let after = ImplementedByTable::read(warm.checked.checked.engine.environment()).unwrap();
        assert_eq!(after, before);
        assert_eq!(after.get(&n("logical")), Some(&n("second")));
    }

    #[test]
    fn extern_journals_survive_a_fresh_persisted_diamond_build() {
        use fln_elab::externs::{ExternEntry, ExternTable};

        let (cold, warm) = replay_executable_journal(EXTERN_SOURCE);
        let before = ExternTable::read(cold.checked.checked.engine.environment()).unwrap();
        let after = ExternTable::read(warm.checked.checked.engine.environment()).unwrap();
        assert_eq!(after, before);
        assert_eq!(
            after.get(&n("logical")),
            Some(
                [
                    ExternEntry::Inline {
                        backend: n("c"),
                        pattern: "#1".into(),
                    },
                    ExternEntry::Standard {
                        backend: n("cpp"),
                        symbol: "foreign_λ".into(),
                    },
                ]
                .as_slice()
            )
        );
        assert_eq!(
            after.get(&n("last")),
            Some(
                [ExternEntry::Standard {
                    backend: n("all"),
                    symbol: "last".into(),
                }]
                .as_slice()
            )
        );
        assert_eq!(
            after.get(&n("adhoc")),
            Some([ExternEntry::Adhoc { backend: n("all") }].as_slice())
        );
    }

    #[test]
    fn executable_journal_records_still_require_exact_artifact_metadata() {
        for (source, alternate) in [
            (
                IMPLEMENTED_BY_SOURCE,
                IMPLEMENTED_BY_SOURCE.replace("implemented_by second", "implemented_by first"),
            ),
            (
                EXTERN_SOURCE,
                EXTERN_SOURCE.replace("foreign_λ", "different_symbol"),
            ),
        ] {
            let graph = executable_journal_graph(source);
            let store = Memory::default();
            let identity = checker(b"executable-journal-artifact-binding");
            let run = || {
                compile(&store, identity, fln_core::mode::Mode::DEFAULT, &graph)
                    .unwrap()
                    .into_complete()
                    .unwrap()
            };
            let cold = run();
            let key = key_of(&cold, "Base");
            let original =
                SourceModuleRecord::parse(&store.0.borrow()[&key], key, identity, &n("Base"))
                    .unwrap();
            let other = compile(
                &Memory::default(),
                identity,
                fln_core::mode::Mode::DEFAULT,
                &executable_journal_graph(&alternate),
            )
            .unwrap()
            .into_complete()
            .unwrap();
            let different = other
                .artifacts
                .iter()
                .find(|row| row.name == n("Base"))
                .unwrap();
            assert_ne!(different.bytes, original.artifact);
            // The declarations are identical and both artifacts are valid. A
            // forged record combines the original journal/root with another
            // executable attribute map, so only the exact artifact check can
            // establish that its published metadata still matches the replay.
            let forged = SourceModuleRecord {
                artifact: different.bytes.clone(),
                ..original.clone()
            };
            store.save(key, &forged.to_bytes()).unwrap();
            let recovered = run();
            assert_eq!(
                recovered.modules[0].record,
                ModuleRecordLookup::Refused(ModuleRecordRefusal::Artifact),
            );
            assert_eq!(
                (recovered.elaborated_modules, recovered.persisted_modules),
                (1, 3)
            );
            assert_eq!(products(&recovered), products(&cold));
            assert_eq!(store.0.borrow()[&key], original.to_bytes());
        }
    }

    #[test]
    fn a_new_session_re_admits_every_recorded_module_and_reproduces_the_build() {
        let store = Memory::default();
        let cold = build(&store, checker(b"one"));
        assert_eq!((cold.elaborated_modules, cold.persisted_modules), (4, 0));
        assert!(
            cold.modules
                .iter()
                .all(|row| row.record_write == ModuleRecordWrite::Stored)
        );
        let warm = build(&store, checker(b"one"));
        assert_eq!((warm.elaborated_modules, warm.persisted_modules), (0, 4));
        assert!(
            warm.modules
                .iter()
                .all(|row| row.decision == ModuleDecision::Cached
                    && row.record == ModuleRecordLookup::Hit)
        );
        assert_eq!(products(&warm), products(&cold));
        assert_eq!(
            warm.checked.checked.result_logical_root,
            cold.checked.checked.result_logical_root
        );
        assert_eq!(
            warm.checked.checked.base_logical_root,
            cold.checked.checked.base_logical_root
        );
    }

    /// Records whose seals are valid but whose contents were changed. Re-admission must
    /// refuse each one, the module must be elaborated, and the build must equal a cold
    /// one. The last forgery is the old placeholder writer's 24-byte "artifact" (bead
    /// `franken_lean-z8j.1.1`): it cannot come back through a record.
    #[test]
    fn seal_valid_forgeries_are_refused_by_re_admission() {
        let store = Memory::default();
        let identity = checker(b"one");
        let cold = build(&store, identity);
        let base_key = key_of(&cold, "Base");
        let stored = |key| store.0.borrow().get(&key).cloned().unwrap();
        let original =
            SourceModuleRecord::parse(&stored(base_key), base_key, identity, &n("Base")).unwrap();
        let left = SourceModuleRecord::parse(
            &stored(key_of(&cold, "Left")),
            key_of(&cold, "Left"),
            identity,
            &n("Left"),
        )
        .unwrap();
        let journal = ExtensionDescriptor {
            name: fln_elab::instances::export::journal_name(),
            merge: MergeSemantics::AppendOrdered,
            checkpoint: CheckpointSemantics::FullJournal,
            provenance: PayloadProvenance::Understood,
        };
        assert!(fln_elab::instances::export::supports(&journal));
        let flip = |digest: Digest| {
            let mut bytes = digest.0;
            bytes[0] ^= 1;
            Digest(bytes)
        };
        let forgeries: Vec<(&str, SourceModuleRecord)> = vec![
            (
                "result-root",
                SourceModuleRecord {
                    result_root: flip(original.result_root),
                    ..original.clone()
                },
            ),
            (
                "base-root",
                SourceModuleRecord {
                    base_root: flip(original.base_root),
                    ..original.clone()
                },
            ),
            // Left's declarations name `base`, which Base's imported world lacks.
            (
                "plan",
                SourceModuleRecord {
                    artifact: left.artifact.clone(),
                    ..original.clone()
                },
            ),
            (
                "result-root",
                SourceModuleRecord {
                    extensions: vec![RecordedExtension {
                        descriptor: journal,
                        entries: vec![b"a row the module never appended".to_vec()],
                    }],
                    ..original.clone()
                },
            ),
            (
                "decode",
                SourceModuleRecord {
                    artifact: b"fln-olean-artifact:Base".to_vec(),
                    ..original.clone()
                },
            ),
        ];
        for (code, forged) in forgeries {
            store.save(base_key, &forged.to_bytes()).unwrap();
            let rebuilt = build(&store, identity);
            assert_eq!(
                rows(&rebuilt)[0],
                (
                    "Base".to_owned(),
                    ModuleDecision::Elaborated,
                    Some(format!("refused:{code}"))
                ),
                "{code}"
            );
            assert_eq!(rebuilt.modules[0].record_write, ModuleRecordWrite::Stored);
            // Base's elaboration reaches the same root, so its dependents still hit.
            assert_eq!(rebuilt.persisted_modules, 3, "{code}");
            assert_eq!(products(&rebuilt), products(&cold), "{code}");
            assert_eq!(
                stored(base_key),
                original.to_bytes(),
                "{code}: not rewritten"
            );
        }
    }

    #[test]
    fn records_from_another_checker_or_filed_under_another_key_are_refused() {
        let store = Memory::default();
        let one = checker(b"one");
        let two = checker(b"two");
        let first = build(&store, one);
        // Another identity has other keys: nothing of the first build's is consulted.
        let second = build(&store, two);
        assert_eq!(second.elaborated_modules, 4);
        assert!(
            second
                .modules
                .iter()
                .all(|row| row.record == ModuleRecordLookup::Absent)
        );
        let base_one = key_of(&first, "Base");
        let base_two = key_of(&second, "Base");
        assert_ne!(base_one, base_two);
        let record =
            SourceModuleRecord::parse(&store.0.borrow()[&base_one], base_one, one, &n("Base"))
                .unwrap();
        // The first identity's record, re-keyed and re-sealed for the second key.
        let rekeyed = SourceModuleRecord {
            key: base_two,
            ..record.clone()
        };
        store.save(base_two, &rekeyed.to_bytes()).unwrap();
        let refused = build(&store, two);
        assert_eq!(
            refused.modules[0].record,
            ModuleRecordLookup::Refused(ModuleRecordRefusal::CheckerIdentity)
        );
        // The first identity's bytes as they are, filed under the second key.
        store.save(base_two, &record.to_bytes()).unwrap();
        let misfiled = build(&store, two);
        assert_eq!(
            misfiled.modules[0].record,
            ModuleRecordLookup::Refused(ModuleRecordRefusal::Key)
        );
        assert_eq!(products(&misfiled), products(&first));
    }

    #[test]
    fn every_damaged_record_byte_is_refused_without_panicking() {
        let store = Memory::default();
        let identity = checker(b"one");
        let cold = build(&store, identity);
        let key = key_of(&cold, "Main");
        let bytes = store.0.borrow()[&key].clone();
        assert!(SourceModuleRecord::parse(&bytes, key, identity, &n("Main")).is_ok());
        assert_eq!(
            SourceModuleRecord::parse(&bytes, key, identity, &n("Base")),
            Err(ModuleRecordRefusal::Module)
        );
        for index in 0..bytes.len() {
            let mut damaged = bytes.clone();
            damaged[index] ^= 0x40;
            assert!(
                SourceModuleRecord::parse(&damaged, key, identity, &n("Main")).is_err(),
                "byte {index}"
            );
        }
        for length in 0..bytes.len() {
            assert!(
                SourceModuleRecord::parse(&bytes[..length], key, identity, &n("Main")).is_err(),
                "length {length}"
            );
        }
    }

    #[test]
    fn computed_getters_replay_with_their_own_worlds_compiler_types() {
        use crate::source_check::modules::imported::tests as fixture;

        let Some(lib) = fixture::pinned_lib() else {
            return;
        };
        fixture::on_import_stack(|| {
            let closure = fixture::closure(&lib, &["Init.Prelude"]);
            let imports = Engine::builder()
                .build_empty()
                .import_olean_modules_for_source(
                    &fixture::inputs(&closure),
                    &[n("Init.Prelude")],
                    &KVMap::new(),
                    fixture::limits(1),
                )
                .unwrap()
                .into_complete()
                .unwrap();
            let mut session = SourceModuleSession::from_imports(
                imports,
                KVMap::new(),
                SourceModuleCheckLimits::new(SourceCheckLimits::new(EngineAdmissionLimits::new(
                    Budget::for_stack_bytes(2 * 1024 * 1024),
                ))),
                SourceModuleCacheLimits::default(),
            );
            let store = Memory::default();
            let module = n("Digest");
            let source = r#"module
prelude
public import Init.Prelude
public section
inductive Digest where
  | empty
  | add (n : UInt64) (tail : Digest)
with
  @[computed_field, inline] hash : Digest → UInt64
    | .empty => UInt64.ofNatLT 1 (of_decide_eq_true rfl)
    | .add n tail => mixHash tail.hash n
"#;
            let mut run = || {
                session.clear();
                session
                    .compile_with_records(
                        &[SourceModuleInput {
                            name: &module,
                            source: source.as_bytes(),
                        }],
                        &module,
                        OleanWriteBudget::default(),
                        Some(PersistedModules {
                            checker: checker(b"computed-getters"),
                            store: &store,
                        }),
                        None,
                    )
                    .unwrap()
                    .into_complete()
                    .unwrap()
            };
            let cold = run();
            let warm = run();
            assert_eq!(cold.elaborated_modules, 1);
            assert_eq!(warm.modules[0].record, ModuleRecordLookup::Hit);
            assert_eq!(warm.elaborated_modules, 0);
            assert_eq!(products(&warm), products(&cold));
            let first = cold.artifacts[0].companions.as_ref().unwrap();
            let second = warm.artifacts[0].companions.as_ref().unwrap();
            assert_eq!(first.server, second.server);
            assert_eq!(first.private, second.private);
        });
    }

    #[test]
    fn hidden_inline_owners_replay_without_a_structure_journal() {
        use fln_elab::macro_inline::{Kind, read_kind};
        let graph = [(
            "Main",
            "module\nprelude\npublic section\naxiom lcAny : Type\naxiom lcErased : Type\n\
             @[inline] def hidden.{u} {A : Sort u} (x : A) : A := x\n\
             @[noinline] opaque sealed.{u} {A : Sort u} (x : A) : A := x\n",
        )];
        let store = Memory::default();
        let run = || {
            compile(
                &store,
                checker(b"hidden-inline"),
                fln_core::mode::Mode::DEFAULT,
                &graph,
            )
            .unwrap()
            .into_complete()
            .unwrap()
        };
        let cold = run();
        let warm = run();
        assert_eq!(cold.elaborated_modules, 1);
        assert_eq!(warm.modules[0].record, ModuleRecordLookup::Hit);
        assert_eq!(warm.elaborated_modules, 0);
        assert_eq!(products(&warm), products(&cold));
        let first = cold.artifacts[0].companions.as_ref().unwrap();
        let second = warm.artifacts[0].companions.as_ref().unwrap();
        assert_eq!(first.server, second.server);
        assert_eq!(first.private, second.private);
        for build in [&cold, &warm] {
            let public = build.checked.public_environment.as_ref().unwrap();
            let private = build.checked.checked.engine.environment();
            assert!(
                public
                    .extension(&fln_elab::records::imported::export::journal_name())
                    .is_none()
            );
            for (kind, owner) in [(Kind::Inline, n("hidden")), (Kind::NoInline, n("sealed"))] {
                assert!(matches!(public.find(&owner), Some(ConstantInfo::Axiom(_))));
                assert!(matches!(
                    private.find(&owner),
                    Some(ConstantInfo::Defn(_) | ConstantInfo::Opaque(_))
                ));
                for env in [public, private] {
                    assert!(read_kind(env, kind).unwrap().contains(&owner));
                    assert!(!fln_elab::macro_inline::read(env).unwrap().contains(&owner));
                }
            }
        }
    }

    #[test]
    fn private_constructor_tags_replay_without_publishing_their_implementations() {
        // The bootstrap only generates casesOn after PUnit has been admitted.
        let graph = [(
            "Main",
            "module\nprelude\npublic inductive PUnit where | unit\n\
             public inductive Token where | left | right\n\
             public structure Hidden where\n  private mk ::\n  value : Token\n\
             private def secret : Token := Token.left\n",
        )];
        let store = Memory::default();
        let identity = checker(b"record-with-private-constructor");
        let run = || {
            compile(&store, identity, fln_core::mode::Mode::DEFAULT, &graph)
                .unwrap()
                .into_complete()
                .unwrap()
        };
        let cold = run();
        let warm = run();
        assert_eq!(cold.elaborated_modules, 1);
        assert_eq!(warm.modules[0].record, ModuleRecordLookup::Hit);
        assert_eq!(warm.elaborated_modules, 0);
        assert_eq!(products(&warm), products(&cold));
        let first = cold.artifacts[0].companions.as_ref().unwrap();
        let second = warm.artifacts[0].companions.as_ref().unwrap();
        assert_eq!(first.server, second.server);
        assert_eq!(first.private, second.private);
        for build in [&cold, &warm] {
            let public = build.checked.public_environment.as_ref().unwrap();
            let private = build.checked.checked.engine.environment();
            let tags = fln_elab::aux_recursors::AuxRecursors::read(public).unwrap();
            for name in [n("Hidden.recOn"), n("Hidden.casesOn")] {
                assert!(tags.contains(&name), "{name:?}");
                assert!(matches!(public.find(&name), Some(ConstantInfo::Axiom(_))));
                assert!(matches!(private.find(&name), Some(ConstantInfo::Defn(_))));
            }
            let secret = Name::num(n("_private.Main"), 0).append_core(&n("secret"));
            assert!(private.contains(&secret));
            assert!(!public.contains(&secret));
        }
    }

    #[test]
    fn module_system_records_replay_both_worlds_and_refuse_companion_forgeries() {
        let graph = [
            (
                "Base",
                "module\nprelude\n\
                 public inductive Token where | left | right\n\
                 private def privateValue : Token := Token.left\n\
                 public def hidden : Token := privateValue\n\
                 @[expose] public def exposed (x : Token) : Token := x\n\
                 private theorem localProof (P : Prop) (h : P) : P := h\n\
                 public theorem exportedProof (P : Prop) (h : P) : P := localProof P h\n\
                 public section\n\
                 meta structure Badge\n\
                 meta def badge : Badge := Badge.mk\n",
            ),
            (
                "Left",
                "module\nprelude\npublic import Base\n\
                 @[expose] public def fromLeft (x : Token) : Token := exposed x\n\
                 public theorem leftProof (P : Prop) (h : P) : P := exportedProof P h\n",
            ),
            (
                "Right",
                "module\nprelude\npublic import Base\nimport all Base\n\
                 noncomputable def witness (P : Token -> Type) (x : P Token.left) : P hidden := x\n\
                 public def fromRight : Token := hidden\n",
            ),
            (
                "Main",
                "module\nprelude\npublic import Left\nimport Right\n\
                 public def finalToken : Token := fromLeft Token.right\n\
                 private def privateUse : Token := fromRight\n\
                 public theorem mainTheorem (P : Prop) (h : P) : P := leftProof P h\n",
            ),
        ];
        let store = Memory::default();
        let identity = checker(b"module-system-persisted");
        let run = || {
            compile(&store, identity, fln_core::mode::Mode::DEFAULT, &graph)
                .unwrap()
                .into_complete()
                .unwrap()
        };
        type ModuleFamilyBytes = (Name, Vec<u8>, Vec<u8>, Vec<u8>);
        let families = |build: &SourceModuleBuild| -> Vec<ModuleFamilyBytes> {
            build
                .artifacts
                .iter()
                .map(|artifact| {
                    let companions = artifact
                        .companions
                        .as_ref()
                        .expect("module-system artifact has companions");
                    (
                        artifact.name.clone(),
                        artifact.bytes.clone(),
                        companions.server.clone(),
                        companions.private.clone(),
                    )
                })
                .collect()
        };
        let cold = run();
        assert_eq!((cold.elaborated_modules, cold.persisted_modules), (4, 0));
        assert!(
            cold.modules
                .iter()
                .all(|row| row.record_write == ModuleRecordWrite::Stored)
        );
        let warm = run();
        assert_eq!(
            (warm.elaborated_modules, warm.persisted_modules),
            (0, 4),
            "{:?}",
            rows(&warm)
        );
        assert!(warm.modules.iter().all(|row| {
            row.decision == ModuleDecision::Cached && row.record == ModuleRecordLookup::Hit
        }));
        assert_eq!(families(&warm), families(&cold));
        assert_eq!(
            warm.checked.checked.result_logical_root,
            cold.checked.checked.result_logical_root
        );
        assert_eq!(
            warm.checked
                .public_environment
                .as_ref()
                .unwrap()
                .logical_root(&KVMap::new()),
            cold.checked
                .public_environment
                .as_ref()
                .unwrap()
                .logical_root(&KVMap::new())
        );

        let base_key = key_of(&cold, "Base");
        let original_bytes = store.0.borrow()[&base_key].clone();
        let original =
            SourceModuleRecord::parse(&original_bytes, base_key, identity, &n("Base")).unwrap();
        let worlds = original
            .module_worlds
            .clone()
            .expect("module-system record carries companion worlds");
        // Phase restrictions travel with both views of the module. A recognized
        // name alone must never authorize a different extension descriptor.
        let phase = super::super::phase::journal_name();
        for view in [&original.extensions, &worlds.private_extensions] {
            assert!(
                view.iter()
                    .any(|row| row.descriptor.name == phase && !row.entries.is_empty())
            );
        }
        let mut wrong_phase = original.clone();
        wrong_phase
            .extensions
            .iter_mut()
            .find(|row| row.descriptor.name == phase)
            .unwrap()
            .descriptor
            .provenance = PayloadProvenance::Opaque;
        assert_eq!(
            SourceModuleRecord::parse(&wrong_phase.to_bytes(), base_key, identity, &n("Base")),
            Err(ModuleRecordRefusal::Extension)
        );
        let flip = |digest: Digest| {
            let mut bytes = digest.0;
            bytes[0] ^= 1;
            Digest(bytes)
        };
        let journal = ExtensionDescriptor {
            name: fln_elab::instances::export::journal_name(),
            merge: MergeSemantics::AppendOrdered,
            checkpoint: CheckpointSemantics::FullJournal,
            provenance: PayloadProvenance::Understood,
        };
        let forgeries: Vec<(&str, SourceModuleRecord)> = vec![
            (
                "artifact",
                SourceModuleRecord {
                    module_worlds: None,
                    ..original.clone()
                },
            ),
            (
                "base-root",
                SourceModuleRecord {
                    module_worlds: Some(RecordedModuleWorlds {
                        public_base_root: flip(worlds.public_base_root),
                        ..worlds.clone()
                    }),
                    ..original.clone()
                },
            ),
            (
                "result-root",
                SourceModuleRecord {
                    module_worlds: Some(RecordedModuleWorlds {
                        public_result_root: flip(worlds.public_result_root),
                        ..worlds.clone()
                    }),
                    ..original.clone()
                },
            ),
            (
                "artifact",
                SourceModuleRecord {
                    module_worlds: Some(RecordedModuleWorlds {
                        server_artifact: worlds.private_artifact.clone(),
                        ..worlds.clone()
                    }),
                    ..original.clone()
                },
            ),
            (
                "result-root",
                SourceModuleRecord {
                    module_worlds: Some(RecordedModuleWorlds {
                        private_artifact: original.artifact.clone(),
                        ..worlds.clone()
                    }),
                    ..original.clone()
                },
            ),
            (
                "result-root",
                SourceModuleRecord {
                    module_worlds: Some(RecordedModuleWorlds {
                        private_extensions: vec![RecordedExtension {
                            descriptor: journal,
                            entries: vec![b"forged private extension row".to_vec()],
                        }],
                        ..worlds
                    }),
                    ..original.clone()
                },
            ),
        ];
        for (code, forged) in forgeries {
            store.save(base_key, &forged.to_bytes()).unwrap();
            let rebuilt = run();
            assert_eq!(
                rows(&rebuilt)[0],
                (
                    "Base".to_owned(),
                    ModuleDecision::Elaborated,
                    Some(format!("refused:{code}"))
                ),
                "{code}"
            );
            assert_eq!(rebuilt.modules[0].record_write, ModuleRecordWrite::Stored);
            assert_eq!(rebuilt.persisted_modules, 3, "{code}");
            assert_eq!(families(&rebuilt), families(&cold), "{code}");
            assert_eq!(store.0.borrow()[&base_key], original_bytes, "{code}");
        }
        for index in 0..original_bytes.len() {
            let mut damaged = original_bytes.clone();
            damaged[index] ^= 0x40;
            assert!(
                SourceModuleRecord::parse(&damaged, base_key, identity, &n("Base")).is_err(),
                "module record byte {index}"
            );
        }
        for length in 0..original_bytes.len() {
            assert!(
                SourceModuleRecord::parse(
                    &original_bytes[..length],
                    base_key,
                    identity,
                    &n("Base")
                )
                .is_err(),
                "module record length {length}"
            );
        }
    }
}
