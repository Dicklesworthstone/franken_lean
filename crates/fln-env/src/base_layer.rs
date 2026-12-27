//! Read-only bottom-layer environment port (`EnvBaseLayer`), wait-free
//! 2-level `OnceLock` overlay cache (`BaseLayerOverlay`), and layered
//! `LayeredEnvironment<B>` wrapper (plan §7.1–§7.4; bead
//! `fln-rc1218-bridge-program-gtxv.13`).
//!
//! `fln-env` (rank 4) stays completely decoupled from `fln-olean` (rank 5)
//! and `fln-unsafe-region` (rank 2): any sealed immutable image (such as
//! `fln_olean::base_image::MappedBaseImage`) implements [`EnvBaseLayer`],
//! allowing a small persistent HAMT delta (`Environment`) to overlay 50,000+
//! `mmap`'d base declarations without materializing or refcounting them.

use std::fmt;
use std::sync::{Arc, OnceLock};

use fln_core::name::Name;
use fln_hash::domain::Digest;
use fln_hash::root::LogicalRoot;

use crate::constants::{ConstantInfo, ConstantVal};
use crate::environment::{DeclarationMerkleAccumulator, Environment};

const SLOT_CHUNK_SHIFT: u32 = 6;
const SLOT_CHUNK_SIZE: usize = 1 << SLOT_CHUNK_SHIFT;

/// Constant kind tag values stored in `fln.baseimg/1` constant headers.
pub const BASE_KIND_DEFN: u8 = 1;
pub const BASE_KIND_THM: u8 = 2;
pub const BASE_KIND_OPAQUE: u8 = 3;
pub const BASE_KIND_INDUCT: u8 = 5;
pub const BASE_KIND_CTOR: u8 = 6;

/// Result of inspecting a constant slot's syntactic return-head directly from
/// a sealed base image without hydrating `ConstantInfo` or `Expr` values.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BaseInstanceTypeHead {
    /// Declaration kind/safety is not a supported instance declaration.
    UnsupportedDecl,
    /// Supported declaration whose syntactic `ForallE*`/`MData*`/`App*` spine
    /// ended in `Const { name, .. }` (caller still checks `!is_safe_abbrev_defn`).
    HeadConst(Vec<fln_core::expr::BinderInfo>, Name),
    /// Budget exhausted while walking the syntactic spine.
    BudgetExhausted,
}

/// Cryptographic binding metadata exposed by an immutable base-environment layer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BaseLayerSeal {
    pub authority_digest: [u8; 32],
    pub inputs_digest: [u8; 32],
    pub logical_root: LogicalRoot,
}

/// Result of scanning a sealed base layer's constant names for macro-hygiene
/// `._hyg.<num>*` suffixes without allocating `Name` trees for ordinary names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BaseHygienicScan {
    /// Exact work units consumed scanning all base constant suffixes (`1 + suffix_depth`
    /// per constant), matching `reserve_admitted_macro_scopes`.
    pub suffix_work: usize,
    /// Only the base constant names whose stripped numeric suffix ends in `._hyg`.
    pub hygienic_names: Vec<Name>,
}

/// Resource stop observed while scanning sealed base constant names.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BaseHygienicScanError {
    WorkLimit,
    DepthLimit,
}

/// Read-only bottom-layer port implemented by sealed `mmap`'d environment images
/// (`fln.baseimg/1`).
pub trait EnvBaseLayer: Send + Sync + fmt::Debug {
    fn base_seal(&self) -> BaseLayerSeal;
    fn base_constant_count(&self) -> usize;
    fn base_contains_constant(&self, name: &Name) -> Result<bool, String>;
    fn base_get_constant(&self, name: &Name) -> Result<Option<ConstantInfo>, String>;
    fn base_prefix_search(&self, prefix: &str, limit: usize) -> Result<Vec<String>, String>;

    /// O(1) BBHash MPHF slot lookup (verifying exact name digest, decoding zero
    /// `ConstantInfo` / `Expr` nodes).
    fn base_lookup_slot(&self, name: &Name) -> Result<Option<u32>, String>;

    /// Zero-copy single-slot constant decode directly from the sealed `mmap`.
    fn base_decode_slot(&self, slot: u32) -> Result<ConstantInfo, String>;

    /// Decode only the canonical `Name` at `slot` without touching its `Expr`s.
    fn base_slot_name(&self, slot: u32) -> Result<Name, String>;

    /// Whether the constant at `slot` has exactly this name, without decoding its own
    /// (`None`: this layer cannot tell).
    fn base_slot_has_name(&self, _slot: u32, _name: &Name) -> Option<bool> {
        None
    }

    /// The digest of the constant at `slot`, if this layer has it at hand. Otherwise it is
    /// looked up in the tree of [`Self::base_aux_blobs`].
    fn base_slot_digest(&self, _slot: u32) -> Option<Digest> {
        None
    }

    /// The tree of the digests of all its constants, if this layer keeps it in memory.
    /// Otherwise it is decoded from [`Self::base_aux_blobs`].
    fn base_digest_tree(&self) -> Option<&DeclarationMerkleAccumulator> {
        None
    }

    /// Read the 1-byte constant kind tag at `slot` (`5 = Induct`, `6 = Ctor`, ...)
    /// without decoding `Name` or `Expr` payloads.
    fn base_slot_kind_tag(&self, slot: u32) -> Result<u8, String>;

    /// Borrow the leaf string component of `slot`'s canonical `Name` directly
    /// from the sealed `mmap` without heap allocation (`Some(Some(s))` for a
    /// `Str` leaf, `Some(None)` for `Num`/`Anonymous`, `None` if unsupported
    /// or corrupt).
    fn base_slot_leaf_str(&self, _slot: u32) -> Option<Option<&str>> {
        None
    }

    /// How many numbers end the name at `slot`, and whether `_hyg` stands before them
    /// (`None`: this layer cannot tell). [`Self::base_scan_hygienic_names`] asks this of
    /// every constant.
    fn base_slot_numeric_suffix(&self, _slot: u32) -> Option<(usize, bool)> {
        None
    }

    /// Raw bytes of the sealed auxiliary sections (`TAG_GRAMMAR_BLOB`,
    /// `TAG_DISCR_TREE_BLOB`).
    fn base_aux_blobs(&self) -> (&[u8], &[u8]);

    /// Decode only the name, universe parameters and type at `slot`, not its value or proof
    /// (`None`: this layer cannot).
    fn base_decode_statement(&self, _slot: u32) -> Option<Result<ConstantVal, String>> {
        None
    }

    /// Zero-decode check for whether `slot` is a safe `Induct` or `Axiom` class.
    fn base_slot_is_valid_class(&self, _slot: u32) -> Option<bool> {
        None
    }

    /// Zero-decode check for whether `slot` is a `Safe` `Abbrev` `Defn`.
    fn base_slot_is_safe_abbrev_defn(&self, _slot: u32) -> Option<bool> {
        None
    }

    /// Zero-decode check for whether `slot` is a non-mutual `Defn` (`all.len() == 1`).
    fn base_slot_is_non_mutual_defn(&self, _slot: u32) -> Option<bool> {
        None
    }

    /// Zero-decode syntactic return-head walk for instance validation.
    fn base_slot_instance_type_head(
        &self,
        _slot: u32,
        _remaining: &mut usize,
    ) -> Option<BaseInstanceTypeHead> {
        None
    }

    /// Zero-decode `ForallE*`/`MData*` -> `Sort` arity walk for class validation.
    fn base_slot_class_forall_sort_arity(
        &self,
        _slot: u32,
        _remaining: &mut usize,
    ) -> Option<Result<Option<u32>, ()>> {
        None
    }

    /// Zero-allocation scan across all base constant names to collect only
    /// `._hyg.<num>*` macro-hygiene names while accounting exact suffix work.
    fn base_scan_hygienic_names(
        &self,
        _max_work: usize,
        _max_components: usize,
    ) -> Option<Result<BaseHygienicScan, BaseHygienicScanError>> {
        None
    }
}

/// Lazily allocated chunks of per-slot `OnceLock` cells.
type LazySlotChunks<T> = Box<[OnceLock<Box<[OnceLock<T>]>>]>;

/// Wait-free 2-level `OnceLock` lazy materialization cache over a sealed
/// `Arc<dyn EnvBaseLayer>` (`fln.baseimg/1`).
///
/// Startup allocation is `ceil(N / 64)` outer `OnceLock` pointers (~13 KiB for
/// all 52,084 `Init` constants, ~1 us). Each accessed constant is decoded from
/// the `mmap`'d `u32` `ExprId` slab at most once and thereafter served as a
/// borrowed `&ConstantInfo` in O(1) with zero locks and `#![forbid(unsafe_code)]`.
pub struct BaseLayerOverlay {
    layer: Arc<dyn EnvBaseLayer>,
    count: usize,
    decls_merkle_root: Digest,
    const_chunks: LazySlotChunks<Option<Arc<ConstantInfo>>>,
    /// Statements read without the proof, for theorems not decoded whole.
    statement_chunks: LazySlotChunks<Option<Arc<ConstantVal>>>,
    digest_chunks: LazySlotChunks<Digest>,
    name_chunks: LazySlotChunks<Option<Name>>,
    hygienic_scan_cache: OnceLock<(
        usize,
        usize,
        Result<BaseHygienicScan, BaseHygienicScanError>,
    )>,
    /// Precomputed exact set of base constant names that transitively depend on
    /// `sorryAx` inside this sealed base image (`None` when not populated).
    sorry_dependents: OnceLock<Arc<std::collections::BTreeSet<Name>>>,
}

impl fmt::Debug for BaseLayerOverlay {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BaseLayerOverlay")
            .field("count", &self.count)
            .field("seal", &self.layer.base_seal())
            .finish()
    }
}

impl BaseLayerOverlay {
    pub fn new(layer: Arc<dyn EnvBaseLayer>, decls_merkle_root: Digest) -> Self {
        fn make_outer<T>(num_chunks: usize) -> LazySlotChunks<T> {
            let mut v = Vec::with_capacity(num_chunks);
            v.resize_with(num_chunks, OnceLock::new);
            v.into_boxed_slice()
        }
        let count = layer.base_constant_count();
        let num_chunks = count.div_ceil(SLOT_CHUNK_SIZE);
        Self {
            layer,
            count,
            decls_merkle_root,
            const_chunks: make_outer(num_chunks),
            statement_chunks: make_outer(num_chunks),
            digest_chunks: make_outer(num_chunks),
            name_chunks: make_outer(num_chunks),
            hygienic_scan_cache: OnceLock::new(),
            sorry_dependents: OnceLock::new(),
        }
    }

    /// Attach the exact sealed set of base constants that transitively depend on
    /// `sorryAx`, computed once from the full base image at publish time.
    pub fn set_sorry_dependents(&self, dependents: Arc<std::collections::BTreeSet<Name>>) {
        let _ = self.sorry_dependents.set(dependents);
    }

    /// Borrow the sealed `sorryAx` dependent name set if populated.
    pub fn sorry_dependents(&self) -> Option<&std::collections::BTreeSet<Name>> {
        self.sorry_dependents.get().map(Arc::as_ref)
    }

    #[inline]
    pub fn count(&self) -> usize {
        self.count
    }

    #[inline]
    pub fn seal(&self) -> BaseLayerSeal {
        self.layer.base_seal()
    }

    #[inline]
    pub fn decls_merkle_root(&self) -> Digest {
        self.decls_merkle_root
    }

    #[inline]
    pub fn layer(&self) -> &Arc<dyn EnvBaseLayer> {
        &self.layer
    }

    #[inline]
    pub fn aux_blobs(&self) -> (&[u8], &[u8]) {
        self.layer.base_aux_blobs()
    }

    #[inline]
    pub fn prefix_search(&self, prefix: &str, limit: usize) -> Result<Vec<String>, String> {
        self.layer.base_prefix_search(prefix, limit)
    }

    #[inline]
    pub fn lookup_slot(&self, name: &Name) -> Option<u32> {
        self.layer.base_lookup_slot(name).ok().flatten()
    }

    #[inline]
    pub fn contains(&self, name: &Name) -> bool {
        self.lookup_slot(name).is_some()
    }

    fn const_cell(&self, slot: u32) -> Option<&OnceLock<Option<Arc<ConstantInfo>>>> {
        let idx = usize::try_from(slot).ok()?;
        if idx >= self.count {
            return None;
        }
        let chunk_idx = idx >> SLOT_CHUNK_SHIFT;
        let in_chunk = idx & (SLOT_CHUNK_SIZE - 1);
        let chunk = self.const_chunks.get(chunk_idx)?.get_or_init(|| {
            let len = (self.count - (chunk_idx << SLOT_CHUNK_SHIFT)).min(SLOT_CHUNK_SIZE);
            let mut v = Vec::with_capacity(len);
            v.resize_with(len, OnceLock::new);
            v.into_boxed_slice()
        });
        chunk.get(in_chunk)
    }

    fn statement_cell(&self, slot: u32) -> Option<&OnceLock<Option<Arc<ConstantVal>>>> {
        let idx = usize::try_from(slot).ok()?;
        if idx >= self.count {
            return None;
        }
        let chunk_idx = idx >> SLOT_CHUNK_SHIFT;
        let in_chunk = idx & (SLOT_CHUNK_SIZE - 1);
        let chunk = self.statement_chunks.get(chunk_idx)?.get_or_init(|| {
            let len = (self.count - (chunk_idx << SLOT_CHUNK_SHIFT)).min(SLOT_CHUNK_SIZE);
            let mut v = Vec::with_capacity(len);
            v.resize_with(len, OnceLock::new);
            v.into_boxed_slice()
        });
        chunk.get(in_chunk)
    }

    /// Borrow the statement of `name`. A theorem's proof is not decoded for it.
    pub fn statement(&self, name: &Name) -> Option<&ConstantVal> {
        let slot = self.lookup_slot(name)?;
        if let Some(whole) = self.const_cell(slot)?.get() {
            return whole.as_deref().map(ConstantInfo::constant_val);
        }
        if self.slot_kind_tag(slot)? == BASE_KIND_THM {
            let cell = self.statement_cell(slot)?;
            if let Some(statement) = cell.get() {
                return statement.as_deref();
            }
            if let Some(decoded) = self.layer.base_decode_statement(slot) {
                return cell.get_or_init(|| decoded.ok().map(Arc::new)).as_deref();
            }
        }
        self.slot_arc(slot).map(|info| info.constant_val())
    }

    fn digest_cell(&self, slot: u32) -> Option<&OnceLock<Digest>> {
        let idx = usize::try_from(slot).ok()?;
        if idx >= self.count {
            return None;
        }
        let chunk_idx = idx >> SLOT_CHUNK_SHIFT;
        let in_chunk = idx & (SLOT_CHUNK_SIZE - 1);
        let chunk = self.digest_chunks.get(chunk_idx)?.get_or_init(|| {
            let len = (self.count - (chunk_idx << SLOT_CHUNK_SHIFT)).min(SLOT_CHUNK_SIZE);
            let mut v = Vec::with_capacity(len);
            v.resize_with(len, OnceLock::new);
            v.into_boxed_slice()
        });
        chunk.get(in_chunk)
    }

    fn name_cell(&self, slot: u32) -> Option<&OnceLock<Option<Name>>> {
        let idx = usize::try_from(slot).ok()?;
        if idx >= self.count {
            return None;
        }
        let chunk_idx = idx >> SLOT_CHUNK_SHIFT;
        let in_chunk = idx & (SLOT_CHUNK_SIZE - 1);
        let chunk = self.name_chunks.get(chunk_idx)?.get_or_init(|| {
            let len = (self.count - (chunk_idx << SLOT_CHUNK_SHIFT)).min(SLOT_CHUNK_SIZE);
            let mut v = Vec::with_capacity(len);
            v.resize_with(len, OnceLock::new);
            v.into_boxed_slice()
        });
        chunk.get(in_chunk)
    }

    /// Borrow the materialized `Arc<ConstantInfo>` at `slot`, decoding from the
    /// `mmap`'d `ExprId` slab on first access only.
    pub fn slot_arc(&self, slot: u32) -> Option<&Arc<ConstantInfo>> {
        let cell = self.const_cell(slot)?;
        cell.get_or_init(|| self.layer.base_decode_slot(slot).ok().map(Arc::new))
            .as_ref()
    }

    /// Read the 1-byte constant kind tag for `name` without decoding `ConstantInfo` / `Expr`s.
    pub fn kind_tag(&self, name: &Name) -> Option<u8> {
        let slot = self.lookup_slot(name)?;
        self.slot_kind_tag(slot)
    }

    /// Zero-decode check for whether `name` is a safe `Induct` or `Axiom` class.
    pub fn is_valid_class(&self, name: &Name) -> Option<bool> {
        let slot = self.lookup_slot(name)?;
        self.layer.base_slot_is_valid_class(slot)
    }

    /// Zero-decode check for whether `name` is a `Safe` `Abbrev` `Defn`.
    pub fn is_safe_abbrev_defn(&self, name: &Name) -> Option<bool> {
        let slot = self.lookup_slot(name)?;
        self.layer.base_slot_is_safe_abbrev_defn(slot)
    }

    /// Zero-decode check for whether `name` is a non-mutual `Defn` (`all.len() == 1`).
    pub fn is_non_mutual_defn(&self, name: &Name) -> Option<bool> {
        let slot = self.lookup_slot(name)?;
        self.layer.base_slot_is_non_mutual_defn(slot)
    }

    /// Zero-decode syntactic return-head walk for instance validation.
    pub fn instance_type_head(
        &self,
        name: &Name,
        remaining: &mut usize,
    ) -> Option<BaseInstanceTypeHead> {
        let slot = self.lookup_slot(name)?;
        self.layer.base_slot_instance_type_head(slot, remaining)
    }

    /// Zero-decode `ForallE*`/`MData*` -> `Sort` arity walk for class validation.
    pub fn class_forall_sort_arity(
        &self,
        name: &Name,
        remaining: &mut usize,
    ) -> Option<Result<Option<u32>, ()>> {
        let slot = self.lookup_slot(name)?;
        self.layer
            .base_slot_class_forall_sort_arity(slot, remaining)
    }

    /// Cached zero-allocation scan for `._hyg.<num>*` base constant names.
    pub fn scan_hygienic_names(
        &self,
        max_work: usize,
        max_components: usize,
    ) -> Option<Result<BaseHygienicScan, BaseHygienicScanError>> {
        if let Some((cached_work, cached_comp, cached_res)) = self.hygienic_scan_cache.get()
            && *cached_comp == max_components
        {
            match cached_res {
                Ok(scan) if scan.suffix_work <= max_work => return Some(Ok(scan.clone())),
                Err(BaseHygienicScanError::DepthLimit) if max_work >= *cached_work => {
                    return Some(Err(BaseHygienicScanError::DepthLimit));
                }
                Err(BaseHygienicScanError::WorkLimit) if max_work <= *cached_work => {
                    return Some(Err(BaseHygienicScanError::WorkLimit));
                }
                _ => {}
            }
        }
        let res = self
            .layer
            .base_scan_hygienic_names(max_work, max_components)?;
        let _ = self
            .hygienic_scan_cache
            .set((max_work, max_components, res.clone()));
        Some(res)
    }

    /// Borrow `&ConstantInfo` for `name` via O(1) BBHash MPHF + wait-free slot cache.
    pub fn find(&self, name: &Name) -> Option<&ConstantInfo> {
        let slot = self.lookup_slot(name)?;
        self.slot_arc(slot).map(Arc::as_ref)
    }

    /// Borrow `(&Name, &ConstantInfo)` at `slot` (zero extra name allocation).
    pub fn slot_pair(&self, slot: u32) -> Option<(&Name, &ConstantInfo)> {
        let info = self.slot_arc(slot)?.as_ref();
        Some((info.name(), info))
    }

    /// Borrow only `&Name` at `slot` without decoding `ConstantInfo` / `Expr`s.
    pub fn slot_name(&self, slot: u32) -> Option<&Name> {
        // If the constant was already materialized, reuse its `Name` without a second decode.
        let idx = usize::try_from(slot).ok()?;
        let chunk_idx = idx >> SLOT_CHUNK_SHIFT;
        let in_chunk = idx & (SLOT_CHUNK_SIZE - 1);
        if let Some(chunk) = self.const_chunks.get(chunk_idx).and_then(OnceLock::get)
            && let Some(Some(info)) = chunk.get(in_chunk).and_then(OnceLock::get)
        {
            return Some(info.name());
        }
        let cell = self.name_cell(slot)?;
        cell.get_or_init(|| self.layer.base_slot_name(slot).ok())
            .as_ref()
    }

    /// Read the 1-byte constant kind tag at `slot` without decoding its payload.
    #[inline]
    pub fn slot_kind_tag(&self, slot: u32) -> Option<u8> {
        self.layer.base_slot_kind_tag(slot).ok()
    }

    /// Borrow the leaf string component of `slot`'s `Name` without heap allocation.
    #[inline]
    pub fn slot_leaf_str(&self, slot: u32) -> Option<Option<&str>> {
        self.layer.base_slot_leaf_str(slot)
    }

    /// Return a previously cached digest for `slot` if already populated.
    #[inline]
    pub fn cached_digest(&self, slot: u32) -> Option<Digest> {
        let idx = usize::try_from(slot).ok()?;
        let chunk_idx = idx >> SLOT_CHUNK_SHIFT;
        let in_chunk = idx & (SLOT_CHUNK_SIZE - 1);
        self.digest_chunks
            .get(chunk_idx)?
            .get()?
            .get(in_chunk)?
            .get()
            .copied()
    }

    /// Record and return a verified pre-hashed digest for `slot` without decoding
    /// `ConstantInfo` or re-running `decl_content_digest`.
    #[inline]
    pub fn cache_digest(&self, slot: u32, digest: Digest) -> Digest {
        if let Some(cell) = self.digest_cell(slot) {
            return *cell.get_or_init(|| digest);
        }
        digest
    }

    /// Return `(Arc<ConstantInfo>, Digest)` for `name`, computing and caching
    /// `Environment::decl_content_digest` on first access only.
    pub fn entry(&self, name: &Name) -> Option<(Arc<ConstantInfo>, Digest)> {
        let slot = self.lookup_slot(name)?;
        let info = Arc::clone(self.slot_arc(slot)?);
        let digest = *self
            .digest_cell(slot)?
            .get_or_init(|| Environment::decl_content_digest(&info));
        Some((info, digest))
    }

    /// Return `(Arc<ConstantInfo>, Digest)` for `name`, supplying an already
    /// verified `Digest` (e.g. from the sealed `pmap-merkle/2` blob) so
    /// `Environment::decl_content_digest` need not re-hash the constant.
    pub fn entry_with_digest(
        &self,
        name: &Name,
        digest: Digest,
    ) -> Option<(Arc<ConstantInfo>, Digest)> {
        let slot = self.lookup_slot(name)?;
        let info = Arc::clone(self.slot_arc(slot)?);
        let digest = self.cache_digest(slot, digest);
        Some((info, digest))
    }
}

/// Layered environment combining an immutable `Arc<B>` base layer (`mmap`'d
/// `fln.baseimg/1`) with a small persistent HAMT `Environment` delta for the
/// current file or package.
///
/// Cloning is O(1) (`Arc::clone` on the base layer + persistent HAMT root copy).
#[derive(Clone, Debug)]
pub struct LayeredEnvironment<B: EnvBaseLayer> {
    base: Arc<B>,
    delta: Environment,
}

impl<B: EnvBaseLayer> LayeredEnvironment<B> {
    pub fn new(base: Arc<B>) -> Self {
        Self {
            base,
            delta: Environment::new(),
        }
    }

    pub fn with_delta(base: Arc<B>, delta: Environment) -> Self {
        Self { base, delta }
    }

    pub fn base(&self) -> &B {
        &self.base
    }

    pub fn delta(&self) -> &Environment {
        &self.delta
    }

    pub fn replace_delta(&self, delta: Environment) -> Self {
        Self {
            base: Arc::clone(&self.base),
            delta,
        }
    }

    /// Check whether `name` exists in either the persistent delta or the
    /// sealed `mmap`'d base layer (O(1) BBHash MPHF lookup on base).
    pub fn contains(&self, name: &Name) -> Result<bool, String> {
        if self.delta.contains(name) {
            return Ok(true);
        }
        self.base.base_contains_constant(name)
    }

    /// Look up `name`, preferring the mutable delta over the immutable base
    /// layer and materializing only the single requested constant on a base hit.
    pub fn find_owned(&self, name: &Name) -> Result<Option<ConstantInfo>, String> {
        if let Some(info) = self.delta.find(name) {
            return Ok(Some(info.clone()));
        }
        self.base.base_get_constant(name)
    }

    /// Fast namespace prefix completion combining the base FST index and delta keys.
    pub fn prefix_search(&self, prefix: &str, limit: usize) -> Result<Vec<String>, String> {
        let mut hits = self.base.base_prefix_search(prefix, limit)?;
        for (name, _) in self.delta.constants() {
            let disp = name.to_display_string();
            if disp.starts_with(prefix) && !hits.contains(&disp) {
                hits.push(disp);
            }
        }
        hits.sort();
        hits.truncate(limit);
        Ok(hits)
    }

    pub fn base_constant_count(&self) -> usize {
        self.base.base_constant_count()
    }

    pub fn delta_constant_count(&self) -> usize {
        self.delta.len()
    }
}
