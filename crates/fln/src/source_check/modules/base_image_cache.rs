//! Sealed `fln.baseimg/1` live startup cache for `reuse-verified` imports
//! (bead `fln-rc1218-bridge-program-gtxv.13`).
//!
//! # Constitutional Invariants
//! - `#![forbid(unsafe_code)]`: rides exclusively on `fln_olean::base_image::MappedBaseImage`
//!   and `fln_env::environment::Environment::from_sealed_base_layer`.
//! - **Cryptographic admission seal:** Every `.baseimg` file is bound by its
//!   header and full-file BLAKE3 seal to:
//!   1. `authority_digest = CheckerIdentity::admission_authority().digest()`
//!   2. `inputs_digest    = ImportClosureKey` (all `.olean` part bytes + roots + options + checker)
//!   3. `logical_root     = ImportReuseRecord.result_root`
//!   4. `worlds::HOST` within the metadata, for the authority decides only what is admitted:
//!      what else an import knows is worked out by this crate and those below it.
//! - **Fail-closed fallback:** Any missing file, 1-byte tamper, truncation,
//!   version mismatch, or post-restore logical-root mismatch returns `None` and
//!   falls straight through to full `rebuild_reused_olean_set` / council admission.
//! - **Never used by `recheck` or `fln check-olean`:** Strictly invoked under
//!   `ImportPostureRequest::ReuseVerified` with a configured directory or
//!   a custom path returned after metadata preflight.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};

use fln_admission::VerificationPolicy;
use fln_admission::reuse::{CheckerIdentity, ImportClosureKey, ImportReuseRecord};
use fln_core::fast_map::FastMap;
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_env::base_layer::EnvBaseLayer;
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, ExtensionEntry, ExtensionState, MergeSemantics,
    PayloadProvenance,
};
use fln_hash::canon::Canonical;
use fln_hash::domain::Digest;
use fln_hash::root::LogicalRoot;
use fln_olean::base_image::{
    BaseImageAuxBlobs, BaseImageBuildOptions, BaseImageSeal, BaseImageView, MappedBaseImage,
    build_base_image_bytes, write_base_image_atomic,
};
use fln_olean::region::{ModuleImport as OleanModuleImport, OpaqueExtensionBlock};

use super::contexts::{BaseImageModuleMeta, ImageReplay, ImageReplayCost, ImportContexts};
use super::imported::{SourceMetadataReport, SourceOleanImport, SourceOleanImportLimits};
use crate::{Admitted, CheckedOleanSet, Engine};

pub(super) mod bundles;
pub(super) mod worlds;

const META_MAGIC: [u8; 8] = *b"FLNMETA1";
// Version 8 binds journal replay costs, permutations and omitted owner positions.
// Version 9 binds the code that worked the metadata out.
// Version 10 says which rows of the replayed journals each module added.
const META_VERSION: u32 = 10;

/// Lazy, mmap-backed per-module owner table decoded from the cryptographically
/// sealed `FLNMETA1` section on first demand instead of allocating 52K+ `Name`s
/// on every warm CLI startup.
#[derive(Clone, Default)]
pub(super) struct LazyBaseImageOwners {
    names: OwnedNames,
    total_decls: usize,
    order: Arc<[(Name, Vec<usize>)]>,
    decoded: Arc<std::sync::OnceLock<BTreeMap<Name, Vec<Name>>>>,
}

/// Where the names of a [`LazyBaseImageOwners`] are.
#[derive(Clone, Default)]
enum OwnedNames {
    #[default]
    Nowhere,
    /// Written out in the metadata of an image.
    Image {
        layer: Arc<dyn EnvBaseLayer>,
        start: usize,
        end: usize,
    },
    /// Beside the declarations of each module.
    Modules(Arc<[bundles::ModuleNames]>),
}

impl std::fmt::Debug for LazyBaseImageOwners {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LazyBaseImageOwners")
            .field("total_decls", &self.total_decls)
            .field("hydrated", &self.decoded.get().is_some())
            .finish()
    }
}

impl LazyBaseImageOwners {
    pub(super) fn is_empty(&self) -> bool {
        matches!(self.names, OwnedNames::Nowhere) || self.total_decls == 0
    }

    pub(super) fn total_decls(&self) -> usize {
        self.total_decls
    }

    pub(super) fn declaration_owners(&self) -> impl Iterator<Item = (&Name, &Name)> {
        self.order.iter().flat_map(|(module, omitted)| {
            self.get(module)
                .into_iter()
                .flatten()
                .enumerate()
                .filter_map(move |(index, name)| {
                    omitted
                        .binary_search(&index)
                        .is_err()
                        .then_some((name, module))
                })
        })
    }

    pub(super) fn get(&self, module: &Name) -> Option<&[Name]> {
        let map = self.decoded.get_or_init(|| {
            let names = match &self.names {
                OwnedNames::Nowhere => return BTreeMap::new(),
                OwnedNames::Image { layer, start, end } => {
                    let (meta_bytes, _) = layer.base_aux_blobs();
                    let slice = meta_bytes.get(*start..*end);
                    slice
                        .map(decode_owner_map)
                        .transpose()
                        .map(Option::unwrap_or_default)
                }
                OwnedNames::Modules(modules) => {
                    modules.iter().map(bundles::ModuleNames::read).collect()
                }
            };
            names.unwrap_or_default()
        });
        map.get(module).map(Vec::as_slice)
    }
}

fn decode_owner_map(bytes: &[u8]) -> Result<BTreeMap<Name, Vec<Name>>, String> {
    let mut r = Reader::new(bytes);
    let mod_count = r.read_u32()? as usize;
    let mut out = BTreeMap::new();
    for _ in 0..mod_count {
        let mod_name = r.read_name()?;
        let n = r.read_u32()? as usize;
        let mut names = Vec::with_capacity(n);
        for _ in 0..n {
            names.push(r.read_name()?);
        }
        // Macro classification needs every name. The declaration stream
        // independently applies the omissions validated at image open.
        let omitted = r.read_u32()? as usize;
        r.read_slice(omitted.checked_mul(4).ok_or("too many owner omissions")?)?;
        out.insert(mod_name, names);
    }
    Ok(out)
}

/// Monotone resource ceilings under which a sealed `.baseimg` passed
/// `SourceImportHost::prepare`, admission/rebuild, and metadata activation.
///
/// Checked against the caller's `SourceOleanImportLimits` BEFORE consulting
/// the record store or accepting the sealed image: if ANY ceiling in the
/// caller's limits is tighter than what succeeded at publish time (or the
/// `.olean` header pin differs), the fast path refuses without consulting the
/// store so `SourceImportHost::prepare` observes and enforces the exact limit.
#[derive(PartialEq)]
struct SealedImportLimits {
    max_roots: u64,
    max_capture_bytes: u64,
    capture_max_objects: u64,
    meta_max_bytes: u64,
    meta_max_objects: u64,
    meta_max_entries: u64,
    meta_max_indices: u64,
    meta_max_keys: u64,
    meta_max_walk_nodes: u64,
    meta_max_walk_bytes: u64,
    check_max_modules: u64,
    check_max_total_bytes: u64,
    check_max_declarations: u64,
    check_max_dependency_presentations: u64,
    decode_max_bytes: u64,
    decode_graph_max_objects: u64,
    decode_module_max_objects: u64,
    decode_declarations_max_objects: u64,
    header_pin_flags: u8,
    header_pin_version: Vec<u8>,
    header_pin_githash: Vec<u8>,
    kernel_steps: u64,
    kernel_depth: u32,
    decl_max_level_params: u64,
    decl_max_mutual_rows: u64,
    decl_max_constructor_rows: u64,
    decl_max_recursor_rules: u64,
    decl_max_canonical_bytes: u64,
    decl_max_expr_nodes: u64,
    decl_max_expanded_weight: u64,
    coll_max_entries: u64,
    coll_max_expanded_weight: u64,
    coll_max_fresh_nodes: u64,
}

/// Whether both limits admit the same imports. Neither the number of threads nor the size of
/// their stacks decides that.
pub(super) fn same_bounds(a: &SourceOleanImportLimits, b: &SourceOleanImportLimits) -> bool {
    let policy = |limits: &SourceOleanImportLimits| limits.check.admission.policy;
    policy(a) == policy(b)
        && SealedImportLimits::from_limits(a) == SealedImportLimits::from_limits(b)
}

impl SealedImportLimits {
    fn from_limits(limits: &SourceOleanImportLimits) -> Self {
        let pin = limits.check.decode.header_pin.identity();
        Self {
            max_roots: limits.max_roots as u64,
            max_capture_bytes: limits.max_capture_bytes as u64,
            capture_max_objects: limits.capture.max_objects,
            meta_max_bytes: limits.metadata.max_bytes as u64,
            meta_max_objects: limits.metadata.max_objects,
            meta_max_entries: limits.metadata.max_entries as u64,
            meta_max_indices: limits.metadata.max_indices as u64,
            meta_max_keys: limits.metadata.max_keys as u64,
            meta_max_walk_nodes: limits.metadata.max_walk_nodes as u64,
            meta_max_walk_bytes: limits.metadata.max_walk_bytes as u64,
            check_max_modules: limits.check.max_modules as u64,
            check_max_total_bytes: limits.check.max_total_bytes as u64,
            check_max_declarations: limits.check.max_declarations as u64,
            check_max_dependency_presentations: limits.check.max_dependency_presentations as u64,
            decode_max_bytes: limits.check.decode.max_bytes as u64,
            decode_graph_max_objects: limits.check.decode.graph.max_objects,
            decode_module_max_objects: limits.check.decode.module.max_objects,
            decode_declarations_max_objects: limits.check.decode.declarations.max_objects,
            header_pin_flags: pin.flags,
            header_pin_version: pin.lean_version.as_bytes().to_vec(),
            header_pin_githash: pin.githash.as_bytes().to_vec(),
            kernel_steps: limits.check.admission.kernel.steps,
            kernel_depth: limits.check.admission.kernel.depth,
            decl_max_level_params: limits.check.admission.declaration.max_level_params,
            decl_max_mutual_rows: limits.check.admission.declaration.max_mutual_rows,
            decl_max_constructor_rows: limits.check.admission.declaration.max_constructor_rows,
            decl_max_recursor_rules: limits.check.admission.declaration.max_recursor_rules,
            decl_max_canonical_bytes: limits.check.admission.declaration.max_canonical_bytes,
            decl_max_expr_nodes: limits.check.admission.declaration.max_expr_nodes,
            decl_max_expanded_weight: limits.check.admission.declaration.max_expanded_weight,
            coll_max_entries: limits.check.admission.collisions.max_collision_entries as u64,
            coll_max_expanded_weight: limits.check.admission.collisions.max_expanded_weight,
            coll_max_fresh_nodes: limits.check.admission.collisions.max_fresh_nodes as u64,
        }
    }

    fn write_to(&self, out: &mut Vec<u8>) {
        for &v in &[
            self.max_roots,
            self.max_capture_bytes,
            self.capture_max_objects,
            self.meta_max_bytes,
            self.meta_max_objects,
            self.meta_max_entries,
            self.meta_max_indices,
            self.meta_max_keys,
            self.meta_max_walk_nodes,
            self.meta_max_walk_bytes,
            self.check_max_modules,
            self.check_max_total_bytes,
            self.check_max_declarations,
            self.check_max_dependency_presentations,
            self.decode_max_bytes,
            self.decode_graph_max_objects,
            self.decode_module_max_objects,
            self.decode_declarations_max_objects,
            self.kernel_steps,
            u64::from(self.kernel_depth),
            self.decl_max_level_params,
            self.decl_max_mutual_rows,
            self.decl_max_constructor_rows,
            self.decl_max_recursor_rules,
            self.decl_max_canonical_bytes,
            self.decl_max_expr_nodes,
            self.decl_max_expanded_weight,
            self.coll_max_entries,
            self.coll_max_expanded_weight,
            self.coll_max_fresh_nodes,
        ] {
            write_u64(out, v);
        }
        out.push(self.header_pin_flags);
        write_bytes(out, &self.header_pin_version);
        write_bytes(out, &self.header_pin_githash);
    }

    fn read_from(r: &mut Reader<'_>) -> Result<Self, String> {
        let mut vals = [0u64; 30];
        for slot in &mut vals {
            *slot = r.read_u64()?;
        }
        let kernel_depth =
            u32::try_from(vals[19]).map_err(|_| "sealed kernel_depth overflow".to_owned())?;
        let header_pin_flags = r.read_u8()?;
        let vlen = r.read_u32()? as usize;
        let header_pin_version = r.read_slice(vlen)?.to_vec();
        let glen = r.read_u32()? as usize;
        let header_pin_githash = r.read_slice(glen)?.to_vec();
        Ok(Self {
            max_roots: vals[0],
            max_capture_bytes: vals[1],
            capture_max_objects: vals[2],
            meta_max_bytes: vals[3],
            meta_max_objects: vals[4],
            meta_max_entries: vals[5],
            meta_max_indices: vals[6],
            meta_max_keys: vals[7],
            meta_max_walk_nodes: vals[8],
            meta_max_walk_bytes: vals[9],
            check_max_modules: vals[10],
            check_max_total_bytes: vals[11],
            check_max_declarations: vals[12],
            check_max_dependency_presentations: vals[13],
            decode_max_bytes: vals[14],
            decode_graph_max_objects: vals[15],
            decode_module_max_objects: vals[16],
            decode_declarations_max_objects: vals[17],
            kernel_steps: vals[18],
            kernel_depth,
            decl_max_level_params: vals[20],
            decl_max_mutual_rows: vals[21],
            decl_max_constructor_rows: vals[22],
            decl_max_recursor_rules: vals[23],
            decl_max_canonical_bytes: vals[24],
            decl_max_expr_nodes: vals[25],
            decl_max_expanded_weight: vals[26],
            coll_max_entries: vals[27],
            coll_max_expanded_weight: vals[28],
            coll_max_fresh_nodes: vals[29],
            header_pin_flags,
            header_pin_version,
            header_pin_githash,
        })
    }

    /// True iff `caller` is at least as generous as `self` on every monotone
    /// resource ceiling and enforces the identical `.olean` header pin and
    /// `VerificationPolicy::Release`.
    fn is_subsumed_by(&self, caller: &SourceOleanImportLimits) -> bool {
        if caller.check.admission.policy != VerificationPolicy::Release {
            return false;
        }
        let pin = caller.check.decode.header_pin.identity();
        if pin.flags != self.header_pin_flags
            || pin.lean_version.as_bytes() != self.header_pin_version.as_slice()
            || pin.githash.as_bytes() != self.header_pin_githash.as_slice()
        {
            return false;
        }
        (caller.max_roots as u64) >= self.max_roots
            && (caller.max_capture_bytes as u64) >= self.max_capture_bytes
            && caller.capture.max_objects >= self.capture_max_objects
            && (caller.metadata.max_bytes as u64) >= self.meta_max_bytes
            && caller.metadata.max_objects >= self.meta_max_objects
            && (caller.metadata.max_entries as u64) >= self.meta_max_entries
            && (caller.metadata.max_indices as u64) >= self.meta_max_indices
            && (caller.metadata.max_keys as u64) >= self.meta_max_keys
            && (caller.metadata.max_walk_nodes as u64) >= self.meta_max_walk_nodes
            && (caller.metadata.max_walk_bytes as u64) >= self.meta_max_walk_bytes
            && (caller.check.max_modules as u64) >= self.check_max_modules
            && (caller.check.max_total_bytes as u64) >= self.check_max_total_bytes
            && (caller.check.max_declarations as u64) >= self.check_max_declarations
            && (caller.check.max_dependency_presentations as u64)
                >= self.check_max_dependency_presentations
            && (caller.check.decode.max_bytes as u64) >= self.decode_max_bytes
            && caller.check.decode.graph.max_objects >= self.decode_graph_max_objects
            && caller.check.decode.module.max_objects >= self.decode_module_max_objects
            && caller.check.decode.declarations.max_objects >= self.decode_declarations_max_objects
            && caller.check.admission.kernel.steps >= self.kernel_steps
            && caller.check.admission.kernel.depth >= self.kernel_depth
            && caller.check.admission.declaration.max_level_params >= self.decl_max_level_params
            && caller.check.admission.declaration.max_mutual_rows >= self.decl_max_mutual_rows
            && caller.check.admission.declaration.max_constructor_rows
                >= self.decl_max_constructor_rows
            && caller.check.admission.declaration.max_recursor_rules >= self.decl_max_recursor_rules
            && caller.check.admission.declaration.max_canonical_bytes
                >= self.decl_max_canonical_bytes
            && caller.check.admission.declaration.max_expr_nodes >= self.decl_max_expr_nodes
            && caller.check.admission.declaration.max_expanded_weight
                >= self.decl_max_expanded_weight
            && (caller.check.admission.collisions.max_collision_entries as u64)
                >= self.coll_max_entries
            && caller.check.admission.collisions.max_expanded_weight
                >= self.coll_max_expanded_weight
            && (caller.check.admission.collisions.max_fresh_nodes as u64)
                >= self.coll_max_fresh_nodes
    }
}

fn write_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn write_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn write_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    write_u32(out, u32::try_from(bytes.len()).unwrap_or(u32::MAX));
    out.extend_from_slice(bytes);
}

fn write_name(out: &mut Vec<u8>, name: &Name) {
    let bytes = name.to_canonical_bytes();
    write_bytes(out, &bytes);
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
    /// The modules named so far.
    modules: FastMap<&'a [u8], Name>,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self {
            bytes,
            pos: 0,
            modules: FastMap::default(),
        }
    }

    fn read_u8(&mut self) -> Result<u8, String> {
        let b = *self
            .bytes
            .get(self.pos)
            .ok_or_else(|| "meta blob truncated (u8)".to_owned())?;
        self.pos += 1;
        Ok(b)
    }

    fn read_u32(&mut self) -> Result<u32, String> {
        let s = self
            .bytes
            .get(self.pos..self.pos + 4)
            .ok_or_else(|| "meta blob truncated (u32)".to_owned())?;
        self.pos += 4;
        Ok(u32::from_le_bytes(s.try_into().expect("4 bytes")))
    }

    fn read_u64(&mut self) -> Result<u64, String> {
        let s = self
            .bytes
            .get(self.pos..self.pos + 8)
            .ok_or_else(|| "meta blob truncated (u64)".to_owned())?;
        self.pos += 8;
        Ok(u64::from_le_bytes(s.try_into().expect("8 bytes")))
    }

    fn read_digest(&mut self) -> Result<Digest, String> {
        let s = self
            .bytes
            .get(self.pos..self.pos + 32)
            .ok_or_else(|| "meta blob truncated (digest)".to_owned())?;
        self.pos += 32;
        Ok(Digest(s.try_into().expect("32 bytes")))
    }

    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], String> {
        let end = self
            .pos
            .checked_add(len)
            .ok_or_else(|| "meta blob length overflow".to_owned())?;
        let s = self
            .bytes
            .get(self.pos..end)
            .ok_or_else(|| "meta blob truncated (slice)".to_owned())?;
        self.pos = end;
        Ok(s)
    }

    fn read_name(&mut self) -> Result<Name, String> {
        let len = self.read_u32()? as usize;
        let s = self.read_slice(len)?;
        Name::from_canonical_bytes(s).map_err(|e| format!("invalid name in meta blob: {e:?}"))
    }

    /// [`Self::read_name`] for a module. An image names each of them many times over.
    fn read_module(&mut self) -> Result<Name, String> {
        let start = self.pos;
        let len = self.read_u32()? as usize;
        let bytes = self.read_slice(len)?;
        if let Some(name) = self.modules.get(bytes) {
            return Ok(name.clone());
        }
        self.pos = start;
        let name = self.read_name()?;
        self.modules.insert(bytes, name.clone());
        Ok(name)
    }
}

fn encode_merge(m: MergeSemantics) -> u8 {
    match m {
        MergeSemantics::AppendOrdered => 0,
        MergeSemantics::SetUnion => 1,
        MergeSemantics::ConflictsRequireReview => 2,
    }
}

fn decode_merge(b: u8) -> Result<MergeSemantics, String> {
    match b {
        0 => Ok(MergeSemantics::AppendOrdered),
        1 => Ok(MergeSemantics::SetUnion),
        2 => Ok(MergeSemantics::ConflictsRequireReview),
        _ => Err(format!("invalid MergeSemantics tag {b}")),
    }
}

fn encode_checkpoint(c: CheckpointSemantics) -> u8 {
    match c {
        CheckpointSemantics::JournalSuffix => 0,
        CheckpointSemantics::FullJournal => 1,
    }
}

fn decode_checkpoint(b: u8) -> Result<CheckpointSemantics, String> {
    match b {
        0 => Ok(CheckpointSemantics::JournalSuffix),
        1 => Ok(CheckpointSemantics::FullJournal),
        _ => Err(format!("invalid CheckpointSemantics tag {b}")),
    }
}

fn encode_provenance(p: PayloadProvenance) -> u8 {
    match p {
        PayloadProvenance::Understood => 0,
        PayloadProvenance::Opaque => 1,
    }
}

fn decode_provenance(b: u8) -> Result<PayloadProvenance, String> {
    match b {
        0 => Ok(PayloadProvenance::Understood),
        1 => Ok(PayloadProvenance::Opaque),
        _ => Err(format!("invalid PayloadProvenance tag {b}")),
    }
}

fn write_descriptor(out: &mut Vec<u8>, descriptor: &ExtensionDescriptor) {
    write_name(out, &descriptor.name);
    out.push(encode_merge(descriptor.merge));
    out.push(encode_checkpoint(descriptor.checkpoint));
    out.push(encode_provenance(descriptor.provenance));
}

fn read_descriptor(r: &mut Reader<'_>) -> Result<ExtensionDescriptor, String> {
    Ok(ExtensionDescriptor {
        name: r.read_name()?,
        merge: decode_merge(r.read_u8()?)?,
        checkpoint: decode_checkpoint(r.read_u8()?)?,
        provenance: decode_provenance(r.read_u8()?)?,
    })
}

fn write_replay_order(
    out: &mut Vec<u8>,
    state: &ExtensionState,
    other: &ExtensionState,
) -> Result<(), String> {
    if state == other {
        out.push(0);
        return Ok(());
    }
    if state.descriptor != other.descriptor || state.len() != other.len() {
        return Err("incompatible replay extension".into());
    }
    out.push(1);
    let mut indices = BTreeMap::<&[u8], Vec<u32>>::new();
    for (i, entry) in state.entries().enumerate() {
        indices
            .entry(&entry.payload)
            .or_default()
            .push(u32::try_from(i).map_err(|_| "too many journal entries")?);
    }
    for entry in other.entries() {
        let i = indices
            .get_mut(entry.payload.as_ref())
            .and_then(Vec::pop)
            .ok_or("replay entry outside complete journal")?;
        write_u32(out, i);
    }
    Ok(())
}

fn read_replay_order(r: &mut Reader<'_>, state: &ExtensionState) -> Result<ExtensionState, String> {
    match r.read_u8()? {
        0 => Ok(state.clone()),
        1 => {
            let mut slots: Vec<_> = state.entries().map(Some).collect();
            let mut entries = Vec::with_capacity(slots.len());
            for _ in 0..slots.len() {
                let index = r.read_u32()? as usize;
                let entry = slots
                    .get_mut(index)
                    .and_then(Option::take)
                    .ok_or("invalid replay permutation")?;
                entries.push(entry.clone());
            }
            Ok(ExtensionState::from_entries(
                state.descriptor.clone(),
                entries,
            ))
        }
        _ => Err("invalid replay order tag".into()),
    }
}

#[test]
fn private_replay_preserves_multiplicity_and_requires_a_permutation() {
    let journal = |payloads: &[u8]| {
        ExtensionState::from_entries(
            ExtensionDescriptor {
                name: Name::from_components(["Order"]),
                merge: MergeSemantics::AppendOrdered,
                checkpoint: CheckpointSemantics::JournalSuffix,
                provenance: PayloadProvenance::Understood,
            },
            payloads.iter().map(|b| ExtensionEntry {
                payload: Arc::from([*b]),
            }),
        )
    };
    let full = journal(&[1, 1, 2]);
    let mixed = journal(&[1, 2, 1]);
    let mut bytes = Vec::new();
    write_replay_order(&mut bytes, &full, &mixed).unwrap();
    assert_eq!(
        read_replay_order(&mut Reader::new(&bytes), &full).unwrap(),
        mixed
    );
    assert!(write_replay_order(&mut Vec::new(), &full, &journal(&[1, 2, 2])).is_err());
    assert!(read_replay_order(&mut Reader::new(&bytes[..12]), &full).is_err());
    bytes.copy_within(1..5, 5);
    assert!(read_replay_order(&mut Reader::new(&bytes), &full).is_err());
    bytes[5..9].copy_from_slice(&3u32.to_le_bytes());
    assert!(read_replay_order(&mut Reader::new(&bytes), &full).is_err());
}

/// Every journal of an environment, by name.
fn sorted_extensions(environment: &Environment) -> Vec<(&Name, &ExtensionState)> {
    let mut extensions: Vec<_> = environment.extensions().collect();
    extensions.sort_by(|a, b| a.0.cmp(b.0));
    extensions
}

fn write_extensions(
    out: &mut Vec<u8>,
    extensions: &[(&Name, &ExtensionState)],
) -> Result<(), String> {
    write_u32(
        out,
        u32::try_from(extensions.len()).map_err(|_| "too many extensions")?,
    );
    for &(_, state) in extensions {
        write_descriptor(out, &state.descriptor);
        let entries: Vec<&ExtensionEntry> = state.entries().collect();
        write_u32(
            out,
            u32::try_from(entries.len()).map_err(|_| "too many ext entries")?,
        );
        for entry in entries {
            write_bytes(out, &entry.payload);
        }
    }
    Ok(())
}

fn write_names<'a>(
    out: &mut Vec<u8>,
    names: impl ExactSizeIterator<Item = &'a Name>,
) -> Result<(), String> {
    write_u32(
        out,
        u32::try_from(names.len()).map_err(|_| "too many names")?,
    );
    for name in names {
        write_name(out, name);
    }
    Ok(())
}

fn read_names(r: &mut Reader<'_>) -> Result<BTreeSet<Name>, String> {
    (0..r.read_u32()?).map(|_| r.read_name()).collect()
}

/// A journal as it lies in sealed files: `len` entries that fill `pieces`, one after the other.
struct RawJournal<'a> {
    descriptor: ExtensionDescriptor,
    len: usize,
    pieces: Vec<&'a [u8]>,
}

impl<'a> RawJournal<'a> {
    fn read(r: &mut Reader<'a>) -> Result<Self, String> {
        let descriptor = read_descriptor(r)?;
        let len = r.read_u32()? as usize;
        let mut rest = Reader::new(&r.bytes[r.pos..]);
        for _ in 0..len {
            let bytes = rest.read_u32()? as usize;
            rest.read_slice(bytes)?;
        }
        Ok(Self {
            descriptor,
            len,
            pieces: vec![r.read_slice(rest.pos)?],
        })
    }

    fn bytes(&self) -> usize {
        self.pieces.iter().map(|piece| piece.len()).sum()
    }

    /// The journal with its hash chain.
    fn decode(&self) -> Result<ExtensionState, String> {
        let mut entries = Vec::with_capacity(self.len);
        for piece in &self.pieces {
            let mut r = Reader::new(piece);
            while r.pos < piece.len() {
                let len = r.read_u32()? as usize;
                let payload = Arc::from(r.read_slice(len)?);
                entries.push(ExtensionEntry { payload });
            }
        }
        if entries.len() != self.len {
            return Err("a journal of another length".into());
        }
        Ok(ExtensionState::from_entries(
            self.descriptor.clone(),
            entries,
        ))
    }
}

/// The journals of an image, for several threads to decode.
struct Journals<'a> {
    raw: Vec<RawJournal<'a>>,
    /// How many entries they have together.
    entries: usize,
    /// The largest first, so that no thread is alone with one of them in the end.
    order: Vec<usize>,
    next: AtomicUsize,
    decoded: Vec<OnceLock<Result<ExtensionState, String>>>,
}

impl<'a> Journals<'a> {
    fn read(r: &mut Reader<'a>) -> Result<Self, String> {
        let raw: Result<Vec<_>, String> = (0..r.read_u32()?).map(|_| RawJournal::read(r)).collect();
        Ok(Self::of(raw?))
    }

    fn of(raw: Vec<RawJournal<'a>>) -> Self {
        let mut order: Vec<_> = (0..raw.len()).collect();
        order.sort_by_key(|&index| std::cmp::Reverse(raw[index].bytes()));
        Self {
            entries: raw.iter().map(|journal| journal.len).sum(),
            decoded: raw.iter().map(|_| OnceLock::new()).collect(),
            raw,
            order,
            next: AtomicUsize::new(0),
        }
    }

    /// Decode journals until each has its thread.
    fn take_part(&self) {
        while let Some(&index) = self.order.get(self.next.fetch_add(1, Ordering::Relaxed)) {
            // Nobody else has this index.
            let _ = self.decoded[index].set(self.raw[index].decode());
        }
    }

    /// Decode all of them, on this thread and some others.
    fn decode(&self) {
        let threads = std::thread::available_parallelism().map_or(1, usize::from);
        let others = if self.entries < 1024 {
            0
        } else {
            (threads - 1).min(7)
        };
        fln_parse::shares::in_shares(&mut vec![(); others + 1], others, 1, |_| self.take_part());
    }

    /// The journals in the order of the file, once [`Self::decode`] is over.
    fn finish(self) -> Result<Vec<ExtensionState>, String> {
        self.decoded
            .into_iter()
            .map(|state| state.into_inner().ok_or("a journal was not decoded")?)
            .collect()
    }
}

/// What an engine remembers of its imports beside their declarations.
struct ImportSets {
    modules: BTreeSet<Name>,
    dependencies: BTreeMap<Name, Vec<Name>>,
    executable_opaques: BTreeSet<Name>,
    runtime_initializers: BTreeSet<Name>,
}

fn write_import_sets(out: &mut Vec<u8>, admitted: &Admitted) -> Result<(), String> {
    write_names(out, admitted.imported_modules.iter())?;
    let dependencies = &admitted.imported_module_dependencies;
    write_u32(
        out,
        u32::try_from(dependencies.len()).map_err(|_| "too many dep rows")?,
    );
    for (module, names) in dependencies.iter() {
        write_name(out, module);
        write_names(out, names.iter())?;
    }
    write_names(out, admitted.executable_opaques.iter())?;
    write_names(out, admitted.runtime_initializers.iter())
}

fn read_import_sets(r: &mut Reader<'_>) -> Result<ImportSets, String> {
    let modules: Result<_, String> = (0..r.read_u32()?).map(|_| r.read_module()).collect();
    let modules = modules?;
    let mut dependencies = BTreeMap::new();
    for _ in 0..r.read_u32()? {
        let module = r.read_module()?;
        let names: Result<_, String> = (0..r.read_u32()?).map(|_| r.read_module()).collect();
        dependencies.insert(module, names?);
    }
    Ok(ImportSets {
        modules,
        dependencies,
        executable_opaques: read_names(r)?,
        runtime_initializers: read_names(r)?,
    })
}

/// What was found in a module, but for its name.
fn write_report(out: &mut Vec<u8>, report: &SourceMetadataReport) -> Result<(), String> {
    for &count in &[
        report.classes,
        report.instances,
        report.defaults,
        report.scoped_instances,
        report.aliases,
        report.namespaces,
        report.protected,
        report.aux_recursors,
        report.original_const_kinds,
        report.elab_as_elim,
        report.sparse_cases_on,
        report.noncomputable,
        report.unbox,
        report.never_extract,
        report.coe_decls,
        report.tagged_returns,
        report.meta,
        report.computed_fields,
        report.match_patterns,
        report.symms,
        report.exts,
        report.congrs,
        report.custom_eliminators,
        report.grind_entries,
        report.grind_patterns,
        report.deferred_grind,
        report.defeq,
        report.backward_defeq,
        report.structures,
        report.reducibility,
        report.reducibility_extra,
        report.externs,
        report.implemented_by,
        report.csimps,
        report.inline,
        report.regular_initializers,
        report.builtin_initializers,
        report.simps,
        report.activated_simps,
        report.pp_anonymous_constructor,
        report.pp_nodot,
        report.app_unexpanders,
        report.coercions,
        report.deprecations,
        report.syntax_deprecations,
        report.equation_options,
        report.matcher_infos,
        report.deferred_simps,
        report.method_specs_simps,
        report.norm_cast_up_simps,
        report.norm_cast_down_simps,
        report.norm_cast_squash_simps,
        report.push_cast_simps,
        report.bitvec_to_nat_simps,
        report.bool_to_prop_simps,
    ] {
        write_u32(
            out,
            u32::try_from(count).map_err(|_| "metadata counter overflow")?,
        );
    }
    write_u32(
        out,
        u32::try_from(report.uninterpreted.len()).map_err(|_| "too many uninterpreted exts")?,
    );
    for name in &report.uninterpreted {
        write_name(out, name);
    }
    Ok(())
}

/// [`write_report`] of `module`.
fn read_report(r: &mut Reader<'_>, module: Name) -> Result<SourceMetadataReport, String> {
    let mut c = [0usize; 55];
    for slot in &mut c {
        *slot = r.read_u32()? as usize;
    }
    let ulen = r.read_u32()? as usize;
    let mut uninterpreted = Vec::with_capacity(ulen);
    for _ in 0..ulen {
        uninterpreted.push(r.read_name()?);
    }
    Ok(SourceMetadataReport {
        module,
        classes: c[0],
        instances: c[1],
        defaults: c[2],
        scoped_instances: c[3],
        aliases: c[4],
        namespaces: c[5],
        protected: c[6],
        aux_recursors: c[7],
        original_const_kinds: c[8],
        elab_as_elim: c[9],
        sparse_cases_on: c[10],
        noncomputable: c[11],
        unbox: c[12],
        never_extract: c[13],
        coe_decls: c[14],
        tagged_returns: c[15],
        meta: c[16],
        computed_fields: c[17],
        match_patterns: c[18],
        symms: c[19],
        exts: c[20],
        congrs: c[21],
        custom_eliminators: c[22],
        grind_entries: c[23],
        grind_patterns: c[24],
        deferred_grind: c[25],
        defeq: c[26],
        backward_defeq: c[27],
        structures: c[28],
        reducibility: c[29],
        reducibility_extra: c[30],
        externs: c[31],
        implemented_by: c[32],
        csimps: c[33],
        inline: c[34],
        regular_initializers: c[35],
        builtin_initializers: c[36],
        simps: c[37],
        activated_simps: c[38],
        pp_anonymous_constructor: c[39],
        pp_nodot: c[40],
        app_unexpanders: c[41],
        coercions: c[42],
        deprecations: c[43],
        syntax_deprecations: c[44],
        equation_options: c[45],
        matcher_infos: c[46],
        deferred_simps: c[47],
        method_specs_simps: c[48],
        norm_cast_up_simps: c[49],
        norm_cast_down_simps: c[50],
        norm_cast_squash_simps: c[51],
        push_cast_simps: c[52],
        bitvec_to_nat_simps: c[53],
        bool_to_prop_simps: c[54],
        uninterpreted,
    })
}

fn write_imports(out: &mut Vec<u8>, imports: &[OleanModuleImport]) -> Result<(), String> {
    write_u32(
        out,
        u32::try_from(imports.len()).map_err(|_| "too many specs")?,
    );
    for import in imports {
        write_name(out, &import.module);
        out.push(
            u8::from(import.import_all)
                | (u8::from(import.is_exported) << 1)
                | (u8::from(import.is_meta) << 2),
        );
    }
    Ok(())
}

fn read_imports(r: &mut Reader<'_>) -> Result<Vec<OleanModuleImport>, String> {
    (0..r.read_u32()?)
        .map(|_| {
            let module = r.read_module()?;
            let flags = r.read_u8()?;
            Ok(OleanModuleImport {
                module,
                import_all: (flags & 1) != 0,
                is_exported: (flags & 2) != 0,
                is_meta: (flags & 4) != 0,
            })
        })
        .collect()
}

fn write_blocks(out: &mut Vec<u8>, blocks: &[OpaqueExtensionBlock]) -> Result<(), String> {
    write_u32(
        out,
        u32::try_from(blocks.len()).map_err(|_| "too many blocks")?,
    );
    for block in blocks {
        write_name(out, &block.name);
        write_u32(
            out,
            u32::try_from(block.entries.len()).map_err(|_| "too many block entries")?,
        );
        for entry in &block.entries {
            write_bytes(out, entry);
        }
    }
    Ok(())
}

fn read_blocks(r: &mut Reader<'_>) -> Result<Vec<OpaqueExtensionBlock>, String> {
    (0..r.read_u32()?)
        .map(|_| {
            let name = r.read_name()?;
            let entries: Result<_, String> = (0..r.read_u32()?)
                .map(|_| {
                    let len = r.read_u32()? as usize;
                    Ok(r.read_slice(len)?.to_vec())
                })
                .collect();
            Ok(OpaqueExtensionBlock {
                name,
                entries: entries?,
            })
        })
        .collect()
}

fn encode_metadata_blob(
    import: &SourceOleanImport,
    decls_merkle_root: Digest,
    limits: &SourceOleanImportLimits,
    host: &str,
) -> Result<Vec<u8>, String> {
    let mut out = Vec::with_capacity(256 * 1024);
    out.extend_from_slice(&META_MAGIC);
    write_u32(&mut out, META_VERSION);
    write_bytes(&mut out, host.as_bytes());
    SealedImportLimits::from_limits(limits).write_to(&mut out);
    out.extend_from_slice(&decls_merkle_root.0);
    out.extend_from_slice(&import.checked.base_logical_root.0.0);
    out.extend_from_slice(&import.checked.result_logical_root.0.0);
    out.extend_from_slice(&import.result_logical_root.0.0);
    write_u64(&mut out, import.imported_declaration_count() as u64);

    // 1. Activated extensions (in canonical sorted order by Name)
    let exts = sorted_extensions(import.engine.environment());
    write_extensions(&mut out, &exts)?;

    // Ordinarily both orders agree and a single tag suffices. A different
    // order must use exactly the same payloads, including their multiplicity.
    let replay = import.contexts.complete_replay(limits.check.admission)?;
    let mut replay_states: BTreeMap<_, _> = replay
        .extensions
        .iter()
        .map(|state| (&state.descriptor.name, state))
        .collect();
    for (name, state) in exts {
        let other = replay_states
            .remove(name)
            .ok_or("missing replay extension")?;
        write_replay_order(&mut out, state, other)?;
    }
    if !replay_states.is_empty() {
        return Err("unexpected replay extension".into());
    }

    // 2. Engine imported sets & dependencies
    write_import_sets(&mut out, &import.engine.admitted())?;

    // 3. ImportContexts complete_order & per-module graph metadata
    let (complete_order, module_metas) = import.contexts.export_base_image_modules();
    write_u32(
        &mut out,
        u32::try_from(complete_order.len()).map_err(|_| "too many ordered modules")?,
    );
    for m in &complete_order {
        write_name(&mut out, m);
    }

    write_u32(
        &mut out,
        u32::try_from(module_metas.len()).map_err(|_| "too many module metas")?,
    );
    if replay.costs.len() != module_metas.len() {
        return Err("incomplete module replay inventory".into());
    }
    for (meta, cost) in module_metas.iter().zip(&replay.costs) {
        write_name(&mut out, &meta.name);
        write_u64(&mut out, cost.work as u64);
        write_u64(&mut out, cost.bytes as u64);
        write_u32(
            &mut out,
            u32::try_from(cost.extension_polls).map_err(|_| "too many journal polls")?,
        );
        write_u32(
            &mut out,
            u32::try_from(cost.declaration_polls).map_err(|_| "too many declaration polls")?,
        );
        out.push(u8::from(meta.is_module));
        out.push(u8::from(meta.companion_parts_loaded));
        write_imports(&mut out, &meta.import_specs)?;
    }
    replay.marks.write_to(&mut out)?;

    // 4. Full SourceMetadataReport rows (bit-identical oleanMetadata reporting)
    write_u32(
        &mut out,
        u32::try_from(import.modules.len()).map_err(|_| "too many reports")?,
    );
    for rep in &import.modules {
        write_name(&mut out, &rep.module);
        write_report(&mut out, rep)?;
    }

    // 5. Macro & parser opaque extension journals (for imported-macro sessions)
    let write_journals =
        |out: &mut Vec<u8>, journals: &[(Name, Vec<OpaqueExtensionBlock>)]| -> Result<(), String> {
            write_u32(
                out,
                u32::try_from(journals.len()).map_err(|_| "too many journals")?,
            );
            for (mod_name, blocks) in journals {
                write_name(out, mod_name);
                write_blocks(out, blocks)?;
            }
            Ok(())
        };
    write_journals(&mut out, &import.macro_journals)?;
    write_journals(&mut out, &import.parser_journals)?;

    // 5b. Exact sealed set of base constants transitively depending on `sorryAx`
    //     so warm `#eval` never hydrates sorry-free `Init` bodies to check sorry.
    let sorry_dependents =
        crate::source_execution::compute_sorry_dependent_base_names(import.engine.environment())
            .map_err(|error| format!("cannot index base sorry dependencies: {error:?}"))?;
    write_names(&mut out, sorry_dependents.iter())?;

    // 6. Per-module owned constant names (for imported-macro owner classification)
    write_u32(
        &mut out,
        u32::try_from(import.checked.modules.len()).map_err(|_| "too many owner modules")?,
    );
    for cm in &import.checked.modules {
        write_name(&mut out, &cm.name);
        write_u32(
            &mut out,
            u32::try_from(cm.decoded.constants.len()).map_err(|_| "too many owned decls")?,
        );
        for c in &cm.decoded.constants {
            write_name(&mut out, c.name());
        }
        let omitted = import.contexts.omitted_entries(&cm.name)?;
        write_u32(
            &mut out,
            u32::try_from(omitted.len()).map_err(|_| "too many owner omissions")?,
        );
        for index in omitted {
            write_u32(
                &mut out,
                u32::try_from(index).map_err(|_| "invalid owner omission")?,
            );
        }
    }

    Ok(out)
}

/// Atomically build and publish a cryptographically sealed `fln.baseimg/1`
/// beside the `reuse-verified` record. Non-fatal on error: the cache is purely
/// an accelerator and never grants authority.
pub(super) fn try_publish_sealed_base_image(
    path: &Path,
    key: ImportClosureKey,
    checker: CheckerIdentity,
    limits: &SourceOleanImportLimits,
    import: &SourceOleanImport,
) -> Result<(), String> {
    publish_image_of(worlds::HOST, path, key, checker, limits, import)
}

/// [`try_publish_sealed_base_image`] by the code that `host` stands for.
pub(super) fn publish_image_of(
    host: &str,
    path: &Path,
    key: ImportClosureKey,
    checker: CheckerIdentity,
    limits: &SourceOleanImportLimits,
    import: &SourceOleanImport,
) -> Result<(), String> {
    let env = import.engine.environment();
    if env.has_assumptions() || env.has_base_layer() {
        return Ok(());
    }
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).map_err(|e| format!("create baseimg dir: {e}"))?;
    }
    let (decls_merkle_root, digests_blob) = env.export_declaration_digests_blob();
    let meta_blob = encode_metadata_blob(import, decls_merkle_root, limits, host)?;
    let constants: Vec<_> = env.constants().map(|(_, info)| info.clone()).collect();
    let seal = BaseImageSeal {
        authority_digest: checker.digest().0,
        inputs_digest: key.0.0,
        logical_root: import.result_logical_root.0.0,
    };
    let aux = BaseImageAuxBlobs {
        grammar_bytes: &meta_blob,
        discr_tree_bytes: &digests_blob,
    };
    let (bytes, _stats) =
        build_base_image_bytes(&constants, seal, aux, BaseImageBuildOptions::default())
            .map_err(|e| e.to_string())?;
    write_base_image_atomic(path, &bytes).map_err(|e| e.to_string())
}

/// Pass over what [`write_replay_order`] wrote for a journal of `len` entries, for
/// [`read_replay_order`] to read.
fn skip_replay_order<'a>(r: &mut Reader<'a>, len: usize) -> Result<&'a [u8], String> {
    let start = r.pos;
    if r.read_u8()? != 0 {
        r.read_slice(len.checked_mul(4).ok_or("too many journal entries")?)?;
    }
    Ok(&r.bytes[start..r.pos])
}

/// What an image says of the modules it was made of, up to the owners of their declarations.
struct ModuleSection {
    sets: ImportSets,
    complete_order: Vec<Name>,
    module_metas: Vec<BaseImageModuleMeta>,
    image_replay: Vec<ImageReplayCost>,
    marks: Arc<worlds::JournalMarks>,
    /// The declarations that no module's replay counts.
    declaration_budget: usize,
    reports: Vec<SourceMetadataReport>,
    macro_journals: Vec<(Name, Vec<OpaqueExtensionBlock>)>,
    parser_journals: Vec<(Name, Vec<OpaqueExtensionBlock>)>,
    sorry_dependents: BTreeSet<Name>,
}

impl ModuleSection {
    fn read<'a>(
        r: &mut Reader<'a>,
        journals: &Journals<'_>,
        declarations: usize,
    ) -> Result<Self, String> {
        // 1. Decode Engine import sets & dependencies
        let sets = read_import_sets(r)?;

        // 2. Decode ImportContexts complete_order & module graph metadata
        let ord_count = r.read_u32()? as usize;
        let mut complete_order = Vec::new();
        for _ in 0..ord_count {
            complete_order.push(r.read_module()?);
        }

        let meta_count = r.read_u32()? as usize;
        if meta_count != complete_order.len() {
            return Err("incomplete image replay inventory".into());
        }
        let mut module_metas = Vec::with_capacity(meta_count);
        let mut image_replay = Vec::with_capacity(meta_count);
        let mut journal_budget = journals.entries;
        let mut declaration_budget = declarations;
        for expected in &complete_order {
            let name = r.read_module()?;
            if &name != expected {
                return Err("image replay order mismatch".into());
            }
            let cost = ImageReplayCost {
                work: usize::try_from(r.read_u64()?).map_err(|_| "image work overflow")?,
                bytes: usize::try_from(r.read_u64()?).map_err(|_| "image bytes overflow")?,
                extension_polls: r.read_u32()? as usize,
                declaration_polls: r.read_u32()? as usize,
            };
            journal_budget = journal_budget
                .checked_sub(cost.extension_polls)
                .ok_or("image replay exceeds the journal inventory")?;
            declaration_budget = declaration_budget
                .checked_sub(cost.declaration_polls)
                .ok_or("image replay exceeds the declaration inventory")?;
            image_replay.push(cost);
            let is_module = r.read_u8()? != 0;
            let companion_parts_loaded = r.read_u8()? != 0;
            let import_specs = read_imports(r)?;
            module_metas.push(BaseImageModuleMeta {
                name,
                is_module,
                companion_parts_loaded,
                import_specs,
            });
        }
        let lengths = (journals.raw.iter())
            .map(|journal| (&journal.descriptor.name, journal.len))
            .collect();
        let marks = worlds::JournalMarks::read_from(r, meta_count, &lengths)?;

        let rep_count = r.read_u32()? as usize;
        if journal_budget != 0 || rep_count != complete_order.len() {
            return Err("incomplete image journal inventory".into());
        }
        let mut reports = Vec::with_capacity(rep_count);
        for expected in &complete_order {
            let module = r.read_module()?;
            if &module != expected {
                return Err("image report order mismatch".into());
            }
            reports.push(read_report(r, module)?);
        }

        let read_journals =
            |r: &mut Reader<'a>| -> Result<Vec<(Name, Vec<OpaqueExtensionBlock>)>, String> {
                let count = r.read_u32()? as usize;
                let mut out = Vec::with_capacity(count);
                for _ in 0..count {
                    out.push((r.read_module()?, read_blocks(r)?));
                }
                Ok(out)
            };
        let macro_journals = read_journals(r)?;
        let parser_journals = read_journals(r)?;

        let sorry_dependents = read_names(r)?;

        Ok(Self {
            sets,
            complete_order,
            module_metas,
            image_replay,
            marks,
            declaration_budget,
            reports,
            macro_journals,
            parser_journals,
            sorry_dependents,
        })
    }
}

/// Attempt to open, verify, and hydrate a `SourceOleanImport` directly from a
/// cryptographically sealed `fln.baseimg/1` file.
///
/// Fails closed (`Ok(None)` or `Err(_)`) on ANY seal, authority, input-key,
/// format, or logical-root discrepancy so the caller falls cleanly through to
/// the standard `rebuild_reused_olean_set` / council path.
pub(super) fn try_open_sealed_base_image(
    engine: &Engine,
    path: &Path,
    key: ImportClosureKey,
    checker: CheckerIdentity,
    limits: &SourceOleanImportLimits,
    options: &KVMap,
    load_record: impl FnOnce() -> Result<Option<Vec<u8>>, String>,
) -> Result<Option<SourceOleanImport>, String> {
    if !path.is_file() {
        return Ok(None);
    }
    // 1. Open and cryptographically verify the sealed image (magic, version,
    //    section bounds, and full-file BLAKE3 payload seal) BEFORE consulting
    //    the record store.
    let mapped = MappedBaseImage::open(path, None).map_err(|e| e.to_string())?;
    let image_seal = mapped.seal();
    if image_seal.authority_digest != checker.digest().0 || image_seal.inputs_digest != key.0.0 {
        return Err("sealed base-image authority or inputs digest mismatch".to_owned());
    }
    let mapped_arc: Arc<dyn EnvBaseLayer> = Arc::new(mapped);
    let (meta_bytes, _digests_bytes) = mapped_arc.base_aux_blobs();

    let mut r = Reader::new(meta_bytes);
    if r.read_slice(8)? != META_MAGIC {
        return Err("bad FLNMETA1 magic".to_owned());
    }
    if r.read_u32()? != META_VERSION {
        return Err("unsupported FLNMETA1 version".to_owned());
    }
    let host = r.read_u32()? as usize;
    if r.read_slice(host)? != worlds::HOST.as_bytes() {
        return Err("this image was made by other code".to_owned());
    }
    // 2. Enforce strict limit subsumption BEFORE calling `store.load(key)`:
    //    if any budget ceiling in `limits` is tighter than what succeeded when
    //    this image was published, return Ok(None) with ZERO store lookups so
    //    `SourceImportHost::prepare` observes and enforces the exact limit.
    let sealed_limits = SealedImportLimits::read_from(&mut r)?;
    if !sealed_limits.is_subsumed_by(limits) {
        return Ok(None);
    }

    let decls_merkle_root = r.read_digest()?;
    let base_logical_root = LogicalRoot(r.read_digest()?);
    let declaration_logical_root = LogicalRoot(r.read_digest()?);
    let result_logical_root = LogicalRoot(r.read_digest()?);
    let mut remaining_decls = usize::try_from(r.read_u64()?)
        .map_err(|_| "FLNMETA1 declaration count overflow".to_owned())?;
    let journals = Journals::read(&mut r)?;
    let replay_orders: Result<Vec<_>, String> = (journals.raw.iter())
        .map(|journal| skip_replay_order(&mut r, journal.len))
        .collect();
    let replay_orders = replay_orders?;

    // 3. Caller's limits strictly subsume the verified publish limits for this
    //    exact byte-identical closure; now consult the reuse record store and
    //    verify full agreement across key, checker, base_root, and result_root.
    //    Meanwhile other threads decode the journals and their hash chains
    //    (exact deterministic order preserved; verified against `result_root`).
    let (record, section) = std::thread::scope(|scope| {
        scope.spawn(|| journals.decode());
        let Some(record) = load_record()? else {
            return Ok::<_, String>((None, None));
        };
        let record = scope.spawn(move || ImportReuseRecord::parse(&record));
        let section = ModuleSection::read(&mut r, &journals, remaining_decls);
        journals.take_part();
        let record = record
            .join()
            .map_err(|_| "the reader of the record panicked")?;
        Ok((Some(record.map_err(|e| format!("{e:?}"))?), Some(section)))
    })?;
    let (Some(record), Some(section)) = (record, section) else {
        return Ok(None);
    };
    if record.checker != checker.digest()
        || record.key != key.0
        || record.base_root != engine.logical_root(options).0
        || image_seal.logical_root != record.result_root.0
    {
        return Err("ImportReuseRecord disagrees with sealed base image".to_owned());
    }
    if base_logical_root.0 != record.base_root
        || declaration_logical_root.0 != record.declaration_root
        || result_logical_root.0 != record.result_root
    {
        return Err("FLNMETA1 roots disagree with ImportReuseRecord".to_owned());
    }

    let ext_states = journals.finish()?;
    let replay_extensions: Result<Vec<_>, String> = (ext_states.iter().zip(replay_orders))
        .map(|(state, order)| read_replay_order(&mut Reader::new(order), state))
        .collect();
    let replay_extensions = replay_extensions?;
    let ModuleSection {
        sets,
        complete_order,
        module_metas,
        image_replay,
        marks,
        mut declaration_budget,
        reports,
        macro_journals,
        parser_journals,
        sorry_dependents,
    } = section?;
    if complete_order.len() != record.modules.len() {
        return Err("image order disagrees with the recorded module count".into());
    }

    let owners_start = r.pos;
    let total_owner_decls = remaining_decls;
    let owner_mod_count = r.read_u32()? as usize;
    if owner_mod_count != record.modules.len() {
        return Err("FLNMETA1 owner module count disagrees with ImportReuseRecord".to_owned());
    }
    let mut seen_owner_mods = BTreeSet::new();
    let mut order = Vec::with_capacity(owner_mod_count);
    let mut owner_counts: BTreeMap<_, _> = complete_order
        .iter()
        .zip(&image_replay)
        .map(|(name, cost)| (name, cost.declaration_polls))
        .collect();
    // Validate the exact module order, canonical module-name bytes, per-module
    // row counts, and name-slice framing without eagerly allocating 52K+ `Name`s
    // on startup; `LazyBaseImageOwners` hydrates the map on first demand.
    for module in &record.modules {
        let mod_len = r.read_u32()? as usize;
        let mod_name_bytes = r.read_slice(mod_len)?;
        let n = r.read_u32()? as usize;
        if mod_name_bytes != module.name.as_slice() || n != module.rows.len() {
            return Err("FLNMETA1 owner module disagrees with ImportReuseRecord".to_owned());
        }
        if !seen_owner_mods.insert(mod_name_bytes) {
            return Err("duplicate FLNMETA1 owner module".to_owned());
        }
        let name =
            Name::from_canonical_bytes(mod_name_bytes).map_err(|_| "invalid image owner module")?;
        let retained = owner_counts.remove(&name).ok_or("missing owner count")?;
        remaining_decls = remaining_decls
            .checked_sub(n)
            .ok_or_else(|| "FLNMETA1 declaration count too small".to_owned())?;
        for _ in 0..n {
            let name_len = r.read_u32()? as usize;
            let _ = r.read_slice(name_len)?;
        }
        let skipped = r.read_u32()? as usize;
        if n.checked_sub(skipped) != Some(retained) {
            return Err("image replay disagrees with declaration owners".into());
        }
        declaration_budget = declaration_budget
            .checked_sub(skipped)
            .ok_or("too many owner omissions")?;
        let mut omitted = Vec::with_capacity(skipped);
        for _ in 0..skipped {
            let index = r.read_u32()? as usize;
            if index >= n || omitted.last().is_some_and(|&previous| previous >= index) {
                return Err("invalid owner omission order".into());
            }
            omitted.push(index);
        }
        order.push((name, omitted));
    }
    if remaining_decls != 0 || declaration_budget != 0 {
        return Err("FLNMETA1 declaration count too large".to_owned());
    }
    if r.pos != meta_bytes.len() {
        return Err("trailing bytes in FLNMETA1 blob".to_owned());
    }
    let module_owners = LazyBaseImageOwners {
        names: OwnedNames::Image {
            layer: Arc::clone(&mapped_arc),
            start: owners_start,
            end: r.pos,
        },
        total_decls: total_owner_decls,
        order: order.into(),
        decoded: Arc::new(std::sync::OnceLock::new()),
    };

    // 4. Construct the import over the sealed base layer (ZERO ConstantInfo decode, ZERO
    //    digests_blob copy!). It must have the roots of the record.
    Restored {
        layer: mapped_arc,
        decls_merkle_root,
        journals: ext_states,
        sets,
        complete_order,
        module_metas,
        replay: ImageReplay {
            costs: image_replay,
            extensions: replay_extensions,
            marks,
            owners: module_owners,
        },
        reports,
        macro_journals,
        parser_journals,
        sorry_dependents,
    }
    .into_import(
        engine,
        options,
        Some([declaration_logical_root, result_logical_root]),
    )
    .map(Some)
}

/// An import as sealed files give it back.
struct Restored {
    layer: Arc<dyn EnvBaseLayer>,
    decls_merkle_root: Digest,
    journals: Vec<ExtensionState>,
    sets: ImportSets,
    complete_order: Vec<Name>,
    module_metas: Vec<BaseImageModuleMeta>,
    replay: ImageReplay,
    reports: Vec<SourceMetadataReport>,
    macro_journals: Vec<(Name, Vec<OpaqueExtensionBlock>)>,
    parser_journals: Vec<(Name, Vec<OpaqueExtensionBlock>)>,
    sorry_dependents: BTreeSet<Name>,
}

impl Restored {
    /// The import. If `roots` are given, they are those that its declarations and then all of it
    /// must have.
    fn into_import(
        self,
        engine: &Engine,
        options: &KVMap,
        roots: Option<[LogicalRoot; 2]>,
    ) -> Result<SourceOleanImport, String> {
        let decls_env =
            Environment::from_sealed_base_layer_mapped(self.layer, self.decls_merkle_root);
        decls_env.set_base_sorry_dependents(Arc::new(self.sorry_dependents));
        let declaration_root = decls_env.logical_root(options);
        if roots.is_some_and(|[expected, _]| declaration_root != expected) {
            return Err("sealed base-layer declaration_root mismatch".to_owned());
        }
        let full_env = decls_env
            .with_extensions_bulk(self.journals)
            .map_err(|e| format!("restore extensions: {e}"))?;
        let result_logical_root = full_env.logical_root(options);
        if roots.is_some_and(|[_, expected]| result_logical_root != expected) {
            return Err("sealed base-layer result_root mismatch".to_owned());
        }

        let imported_modules = Arc::new(self.sets.modules);
        let imported_module_dependencies = Arc::new(self.sets.dependencies);
        let admitted_decls = Admitted {
            environment: decls_env.clone(),
            checker_environment: None,
            imported_modules: Arc::clone(&imported_modules),
            imported_environment: Some(decls_env),
            imported_module_dependencies: Arc::clone(&imported_module_dependencies),
            executable_opaques: Arc::default(),
            runtime_initializers: Arc::default(),
            options: options.clone(),
        };
        let admitted_full = Admitted {
            environment: full_env.clone(),
            checker_environment: None,
            imported_modules,
            imported_environment: Some(full_env),
            imported_module_dependencies,
            executable_opaques: Arc::new(self.sets.executable_opaques),
            runtime_initializers: Arc::new(self.sets.runtime_initializers),
            options: options.clone(),
        };
        let decls_engine = engine.with_admitted(admitted_decls);
        let complete_engine = engine.with_admitted(admitted_full);
        let module_owners = self.replay.owners.clone();
        let contexts = ImportContexts::from_base_image_complete(
            engine,
            &decls_engine,
            &complete_engine,
            self.complete_order,
            self.module_metas,
            self.replay,
        );
        let checked = CheckedOleanSet {
            engine: decls_engine,
            base_logical_root: engine.logical_root(options),
            result_logical_root: declaration_root,
            modules: Vec::new(),
        };
        Ok(SourceOleanImport::from_base_image_snapshot(
            contexts,
            complete_engine,
            checked,
            result_logical_root,
            self.reports,
            self.macro_journals,
            self.parser_journals,
            module_owners,
        ))
    }
}
