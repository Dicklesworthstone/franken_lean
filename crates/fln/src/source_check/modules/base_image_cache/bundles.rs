//! Sealed modules that imports are put together from (bead `fln-rc1218-bridge-program-gtxv.13`).
//!
//! The image of a closure serves the one list of imports it was made for, and to make it takes
//! over half a minute for anything that imports `Init`. Most lists reach the same modules, so
//! here every module of an import is sealed by itself. A *bundle* is an image of the constants
//! that an import kept. Beside them it has a *unit* for each of their modules: which constants
//! are the module's, and everything else that the import knew of it. A *set* names all units of
//! one finished import, in the order they were admitted in, and the bounds it was held to.
//!
//! # What can be put together
//!
//! Modules of one set that are closed under imports. All of them were admitted and activated
//! together, so fewer of them are within the same bounds (every bound is on a sum that only
//! grows) and do not disagree with each other. What a module adds to the journals does not
//! depend on what else is imported, but for its reflexivity tags: such a tag counts for the
//! first module that has it, which is worked out again. Of a constant that several modules
//! declare, the import kept one copy. An import that lacks the module this copy came from would
//! keep another one, so it cannot be put together here. It is made as if there were no units.
//!
//! # What is trusted
//!
//! The rule is the one for the image of a closure. Only an import whose modules were each
//! admitted over their own imports and nothing else ([`ModuleReuseRecord`]) leaves units, and a
//! unit is found only under the digests of the module, of all it imports, of the options and of
//! the code that admitted and read them. Before the first use the whole set is put together and
//! compared with the import it was made of. Whatever is missing, damaged or made by other code
//! is as good as absent.
use super::super::imported::{self, ModuleTags};
use super::super::phase;
use super::worlds::{HOST, JournalMarks};
use super::*;
use crate::{CheckedOleanModule, EngineAdmissionLimits, OleanModuleInput};
use fln_admission::reuse::{ImportReuseStore, ModuleDigests, ModuleReuseRecord, module_reuse_key};
use fln_core::fast_map::FastSet;
use fln_elab::source::scope::simp::{defeq, export, named};
use fln_env::base_layer::{
    BaseHygienicScan, BaseHygienicScanError, BaseInstanceTypeHead, BaseLayerSeal,
};
use fln_env::constants::{ConstantInfo, ConstantVal};
use fln_env::environment::DeclarationMerkleAccumulator;
use fln_hash::domain::{Domain, DomainHasher, hash};
use std::path::PathBuf;

const BUNDLE_MAGIC: [u8; 8] = *b"FLNUNIT1";
const SET_MAGIC: [u8; 8] = *b"FLNUSET1";
const LIST_MAGIC: [u8; 8] = *b"FLNULST1";
const VERSION: u32 = 1;

/// The slot of a constant that the import kept another copy of.
const LEFT_OUT: u32 = u32::MAX;

/// How many sets are looked through, the newest first, and how many that have all modules of an
/// import are tried.
const MAX_SETS: usize = 32;
const MAX_TRIES: usize = 4;

/// Bytes of a set or a list. One of all modules there are is far smaller.
const MAX_LIST_BYTES: u64 = 16 << 20;

type Result<T> = std::result::Result<T, String>;

/// Where the units of imports with these options lie, and what is asked of them.
#[derive(Clone, Copy)]
pub(in crate::source_check::modules) struct Shelf<'a> {
    pub(in crate::source_check::modules) directory: &'a Path,
    pub(in crate::source_check::modules) checker: CheckerIdentity,
    pub(in crate::source_check::modules) options: &'a KVMap,
    pub(in crate::source_check::modules) limits: &'a SourceOleanImportLimits,
}

/// One finished import.
struct Set {
    id: Digest,
    limits: SealedImportLimits,
    bundles: Vec<Digest>,
    units: Vec<UnitPlace>,
}

#[derive(Clone, Copy)]
struct UnitPlace {
    key: Digest,
    /// A position in [`Set::bundles`], and one in the table of that bundle.
    bundle: usize,
    index: usize,
}

/// The modules of an import, as positions in a set.
struct Selection {
    set: Set,
    members: Vec<usize>,
    roots: Vec<Name>,
    /// What it comes to, if it was put together before.
    known: Option<Roots>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Roots {
    declarations: Digest,
    logical: [LogicalRoot; 2],
}

/// What every one of these files begins with. Those of other code are not read.
fn write_header(out: &mut Vec<u8>, magic: [u8; 8], checker: CheckerIdentity) {
    out.extend_from_slice(&magic);
    write_u32(out, VERSION);
    write_bytes(out, HOST.as_bytes());
    out.extend_from_slice(&checker.digest().0);
}

fn read_header(r: &mut Reader<'_>, magic: [u8; 8], checker: CheckerIdentity) -> Result<()> {
    let known = r.read_slice(8)? == magic && r.read_u32()? == VERSION;
    let host = r.read_u32()? as usize;
    if !known || r.read_slice(host)? != HOST.as_bytes() || r.read_digest()? != checker.digest() {
        return Err("sealed by other code".into());
    }
    Ok(())
}

fn small(number: usize) -> Result<u32> {
    u32::try_from(number).map_err(|_| "too many entries of a sealed module".into())
}

fn write_positions(out: &mut Vec<u8>, positions: &[usize]) -> Result<()> {
    write_u32(out, small(positions.len())?);
    for position in positions {
        write_u32(out, small(*position)?);
    }
    Ok(())
}

/// Positions in something of `len` entries, in ascending order.
fn read_positions(r: &mut Reader<'_>, len: usize) -> Result<Vec<usize>> {
    let positions: Result<Vec<_>> = (0..r.read_u32()?)
        .map(|_| Ok(r.read_u32()? as usize))
        .collect();
    let positions = positions?;
    let ascending = positions.is_sorted_by(|a, b| a < b);
    if !ascending || positions.last().is_some_and(|last| *last >= len) {
        return Err("positions out of order".into());
    }
    Ok(positions)
}

/// A small file with the digest of its contents before them. One that was not written to its end
/// is as good as none, so nobody has to wait until the disk has it.
fn write_sealed(path: &Path, body: &[u8]) -> Result<()> {
    let mut bytes = hash(Domain::CacheKey, body).0.to_vec();
    bytes.extend_from_slice(body);
    crate::publish_file_atomic(&bytes, path).map_err(|error| error.to_string())
}

fn read_sealed(path: &Path) -> Result<(Digest, Vec<u8>)> {
    let read = || {
        if std::fs::metadata(path)?.len() > MAX_LIST_BYTES {
            return Err(std::io::ErrorKind::FileTooLarge.into());
        }
        std::fs::read(path)
    };
    let mut bytes = read().map_err(|error: std::io::Error| error.to_string())?;
    let body = bytes.split_off(bytes.len().min(32));
    let digest = hash(Domain::CacheKey, &body);
    if bytes != digest.0 {
        return Err("a damaged list of sealed modules".into());
    }
    Ok((digest, body))
}

fn bundle_file(directory: &Path, id: Digest) -> PathBuf {
    directory.join(format!("{id}.baseimg"))
}

fn sets_in(directory: &Path) -> PathBuf {
    directory.join("sets")
}

fn list_file(directory: &Path, key: ImportClosureKey) -> PathBuf {
    directory.join(format!("{}.list", key.to_hex()))
}

/// The modules by their names, if each of them has its own.
fn by_name<'a>(names: impl Iterator<Item = &'a Name>) -> FastMap<&'a Name, usize> {
    names.enumerate().map(|(at, name)| (name, at)).collect()
}

impl Set {
    fn read(shelf: &Shelf<'_>, id: Digest, body: &[u8]) -> Result<Self> {
        let mut r = Reader::new(body);
        read_header(&mut r, SET_MAGIC, shelf.checker)?;
        let limits = SealedImportLimits::read_from(&mut r)?;
        let bundles: Result<Vec<_>> = (0..r.read_u32()?).map(|_| r.read_digest()).collect();
        let bundles = bundles?;
        let units: Result<Vec<_>> = (0..r.read_u32()?)
            .map(|_| {
                Ok(UnitPlace {
                    key: r.read_digest()?,
                    bundle: r.read_u32()? as usize,
                    index: r.read_u32()? as usize,
                })
            })
            .collect();
        let units = units?;
        if r.pos != body.len() || units.iter().any(|unit| unit.bundle >= bundles.len()) {
            return Err("a malformed set of sealed modules".into());
        }
        Ok(Self {
            id,
            limits,
            bundles,
            units,
        })
    }

    fn body(&self, shelf: &Shelf<'_>) -> Result<Vec<u8>> {
        let mut out = Vec::new();
        write_header(&mut out, SET_MAGIC, shelf.checker);
        self.limits.write_to(&mut out);
        write_u32(&mut out, small(self.bundles.len())?);
        for bundle in &self.bundles {
            out.extend_from_slice(&bundle.0);
        }
        write_u32(&mut out, small(self.units.len())?);
        for unit in &self.units {
            out.extend_from_slice(&unit.key.0);
            write_u32(&mut out, small(unit.bundle)?);
            write_u32(&mut out, small(unit.index)?);
        }
        Ok(out)
    }
}

/// An open bundle.
struct Bundle {
    layer: Arc<dyn EnvBaseLayer>,
    descriptors: Vec<ExtensionDescriptor>,
    /// The key of each unit, and where it lies in the metadata.
    units: Vec<(Digest, usize, usize)>,
}

impl Bundle {
    fn open(shelf: &Shelf<'_>, id: Digest) -> Result<Self> {
        let path = bundle_file(shelf.directory, id);
        let image = MappedBaseImage::open(&path, None).map_err(|error| error.to_string())?;
        let seal = image.seal();
        if seal.authority_digest != shelf.checker.digest().0 || seal.inputs_digest != id.0 {
            return Err("another image under the name of a bundle".into());
        }
        let layer: Arc<dyn EnvBaseLayer> = Arc::new(image);
        let mut r = Reader::new(layer.base_aux_blobs().0);
        read_header(&mut r, BUNDLE_MAGIC, shelf.checker)?;
        let descriptors: Result<Vec<_>> = (0..r.read_u32()?)
            .map(|_| read_descriptor(&mut r))
            .collect();
        let table: Result<Vec<_>> = (0..r.read_u32()?)
            .map(|_| Ok((r.read_digest()?, r.read_u64()?)))
            .collect();
        let mut units = Vec::new();
        for (key, len) in table? {
            let start = r.pos;
            r.read_slice(usize::try_from(len).map_err(|_| "a sealed module is too large")?)?;
            units.push((key, start, r.pos));
        }
        let (descriptors, whole) = (descriptors?, r.pos == r.bytes.len());
        whole
            .then_some(Self {
                layer,
                descriptors,
                units,
            })
            .ok_or_else(|| "more in a bundle than its modules".into())
    }

    fn unit(&self, place: &UnitPlace) -> Result<Unit<'_>> {
        let &(_, start, end) = (self.units.get(place.index))
            .filter(|(key, ..)| *key == place.key)
            .ok_or("another module where a set expects one")?;
        Unit::read(&self.layer.base_aux_blobs().0[start..end])
    }
}

/// The rows of a module in one journal.
struct Rows<'a> {
    /// A position among the descriptors of the bundle.
    journal: usize,
    len: usize,
    bytes: &'a [u8],
}

/// A reflexivity tag: the row that records it, and whether it is recorded at all.
struct Tag<'a> {
    row: &'a [u8],
    kept: bool,
}

/// All that an import knew of one module.
struct Unit<'a> {
    meta: BaseImageModuleMeta,
    /// But for the reflexivity tags, of which it does not say how many count for this module.
    report: SourceMetadataReport,
    /// For each constant, in the order of the module: its slot, the hash of its name and the
    /// digest of what it declares. The digest of one that was left out is zero.
    slots: &'a [[u8; 4]],
    hashes: &'a [[u8; 8]],
    digests: &'a [[u8; 32]],
    left_out: Vec<(usize, Name)>,
    executable_opaques: Vec<usize>,
    runtime_initializers: Vec<usize>,
    sorry_dependents: Vec<usize>,
    macros: Vec<OpaqueExtensionBlock>,
    parsers: Vec<OpaqueExtensionBlock>,
    journals: Vec<Rows<'a>>,
    strict: Vec<Tag<'a>>,
    backward: Vec<Tag<'a>>,
}

impl<'a> Unit<'a> {
    fn read(bytes: &'a [u8]) -> Result<Self> {
        fn column<'a, const N: usize>(r: &mut Reader<'a>, len: usize) -> Result<&'a [[u8; N]]> {
            let bytes = len
                .checked_mul(N)
                .ok_or("too many constants of a sealed module")?;
            Ok(r.read_slice(bytes)?.as_chunks().0)
        }
        fn tags<'a>(r: &mut Reader<'a>) -> Result<Vec<Tag<'a>>> {
            (0..r.read_u32()?)
                .map(|_| {
                    let kept = r.read_u8()? != 0;
                    let len = r.read_u32()? as usize;
                    let row = r.read_slice(len)?;
                    Ok(Tag { row, kept })
                })
                .collect()
        }
        let mut r = Reader::new(bytes);
        let name = r.read_name()?;
        let meta = BaseImageModuleMeta {
            is_module: r.read_u8()? != 0,
            companion_parts_loaded: r.read_u8()? != 0,
            import_specs: read_imports(&mut r)?,
            name: name.clone(),
        };
        let report = read_report(&mut r, name)?;
        let len = r.read_u32()? as usize;
        let slots: &[[u8; 4]] = column(&mut r, len)?;
        let (hashes, digests) = (column(&mut r, len)?, column(&mut r, len)?);
        let left_out: Result<Vec<_>> = (0..r.read_u32()?)
            .map(|_| Ok((r.read_u32()? as usize, r.read_name()?)))
            .collect();
        let left_out = left_out?;
        let positions = (slots.iter().enumerate())
            .filter(|(_, slot)| u32::from_le_bytes(**slot) == LEFT_OUT)
            .map(|(at, _)| at);
        if !positions.eq(left_out.iter().map(|(at, _)| *at)) {
            return Err("the constants that were left out are not those named".into());
        }
        let unit = Self {
            meta,
            report,
            slots,
            hashes,
            digests,
            left_out,
            executable_opaques: read_positions(&mut r, len)?,
            runtime_initializers: read_positions(&mut r, len)?,
            sorry_dependents: read_positions(&mut r, len)?,
            macros: read_blocks(&mut r)?,
            parsers: read_blocks(&mut r)?,
            journals: (0..r.read_u32()?)
                .map(|_| {
                    let journal = r.read_u32()? as usize;
                    let len = r.read_u32()? as usize;
                    let bytes = r.read_u32()? as usize;
                    let bytes = r.read_slice(bytes)?;
                    Ok(Rows {
                        journal,
                        len,
                        bytes,
                    })
                })
                .collect::<Result<_>>()?,
            strict: tags(&mut r)?,
            backward: tags(&mut r)?,
        };
        if r.pos != bytes.len() {
            return Err("more in a sealed module than its parts".into());
        }
        Ok(unit)
    }

    fn slot(&self, at: usize) -> u32 {
        u32::from_le_bytes(self.slots[at])
    }

    /// The name of the constant at `at`. `layer` has the constants of the bundle.
    fn name(&self, layer: &dyn EnvBaseLayer, at: usize) -> Result<Name> {
        match self.slot(at) {
            LEFT_OUT => (self.left_out.iter())
                .find(|(other, _)| *other == at)
                .map(|(_, name)| name.clone())
                .ok_or_else(|| "a constant without a name".into()),
            slot => layer.base_slot_name(slot),
        }
    }

    /// How many constants are the module's in the import.
    fn placed(&self) -> usize {
        self.slots.len() - self.left_out.len()
    }
}

/// The names of the constants of one module, where a bundle has them.
pub(super) struct ModuleNames {
    layer: Arc<dyn EnvBaseLayer>,
    start: usize,
    end: usize,
}

impl ModuleNames {
    pub(super) fn read(&self) -> Result<(Name, Vec<Name>)> {
        let unit = Unit::read(&self.layer.base_aux_blobs().0[self.start..self.end])?;
        let names: Result<_> = (0..unit.slots.len())
            .map(|at| unit.name(&*self.layer, at))
            .collect();
        Ok((unit.meta.name, names?))
    }
}

/// Where a constant is: which bundle, and which slot there.
#[derive(Debug, Clone, Copy)]
struct Place {
    bundle: u32,
    slot: u32,
}

/// Some of the constants of some bundles, as one layer.
struct Gathered {
    layers: Vec<Arc<dyn EnvBaseLayer>>,
    places: Vec<Place>,
    digests: Vec<Digest>,
    /// Open addressing by the hashes of the names: the upper half of one, and which place it has,
    /// counted from one. Zero is free, and at least half of the entries are.
    table: Vec<(u32, u32)>,
    seal: BaseLayerSeal,
    tree: OnceLock<DeclarationMerkleAccumulator>,
    blob: OnceLock<Vec<u8>>,
}

impl std::fmt::Debug for Gathered {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Gathered")
            .field("layers", &self.layers)
            .field("constants", &self.places.len())
            .finish_non_exhaustive()
    }
}

impl Gathered {
    /// Room for this many constants.
    fn new(layers: Vec<Arc<dyn EnvBaseLayer>>, constants: usize, seal: BaseLayerSeal) -> Self {
        Self {
            layers,
            places: Vec::with_capacity(constants),
            digests: Vec::with_capacity(constants),
            table: vec![(0, 0); (constants * 2).next_power_of_two()],
            seal,
            tree: OnceLock::new(),
            blob: OnceLock::new(),
        }
    }

    /// The constant whose name has this hash and that `is_it`, or else where in the table it
    /// belongs. `None` if a name cannot be read.
    fn probe(
        &self,
        hash: u64,
        is_it: impl Fn(Place) -> Option<bool>,
    ) -> Option<std::result::Result<usize, usize>> {
        let (tag, mut at) = ((hash >> 32) as u32, hash as usize);
        loop {
            at &= self.table.len() - 1;
            let (other, index) = self.table[at];
            let Some(index) = (index as usize).checked_sub(1) else {
                return Some(Err(at));
            };
            if other == tag && is_it(self.places[index])? {
                return Some(Ok(index));
            }
            at += 1;
        }
    }

    fn layer(&self, place: Place) -> &dyn EnvBaseLayer {
        &*self.layers[place.bundle as usize]
    }

    /// Put this constant in, unless one of its name is there.
    fn add(&mut self, hash: u64, place: Place, digest: Digest) -> Result<()> {
        let same = |other: Place| {
            if other.bundle == place.bundle {
                // An image has every name once.
                return Some(other.slot == place.slot);
            }
            let name = self.layer(place).base_slot_name(place.slot).ok()?;
            self.layer(other).base_slot_has_name(other.slot, &name)
        };
        match self.probe(hash, same).ok_or("an unreadable name")? {
            Ok(_) => {}
            Err(free) => {
                self.places.push(place);
                self.digests.push(digest);
                self.table[free] = ((hash >> 32) as u32, small(self.places.len())?);
            }
        }
        Ok(())
    }

    fn position(&self, name: &Name) -> Result<Option<usize>> {
        self.probe(name.hash(), |place| {
            self.layer(place).base_slot_has_name(place.slot, name)
        })
        .map(std::result::Result::ok)
        .ok_or_else(|| "an unreadable name in a bundle".into())
    }

    fn place(&self, slot: u32) -> Result<(&dyn EnvBaseLayer, u32)> {
        (self.places.get(slot as usize))
            .map(|place| (self.layer(*place), place.slot))
            .ok_or_else(|| "no such constant".into())
    }

    /// The tree of the digests of all declarations. Only what asks for a logical root needs it.
    fn tree(&self) -> Result<&DeclarationMerkleAccumulator> {
        if let Some(tree) = self.tree.get() {
            return Ok(tree);
        }
        let mut names: Vec<_> = (self.places.iter())
            .map(|place| (*place, Ok(Name::default())))
            .collect();
        on_threads(&mut names, |(place, name)| {
            *name = self.layer(*place).base_slot_name(place.slot);
        });
        let names: Vec<Name> = (names.into_iter())
            .map(|(_, name)| name)
            .collect::<Result<_>>()?;
        let mut parts: Vec<_> = (0..DeclarationMerkleAccumulator::PARTS)
            .map(|part| (part, DeclarationMerkleAccumulator::new()))
            .collect();
        on_threads(&mut parts, |(part, tree)| {
            for (name, digest) in names.iter().zip(&self.digests) {
                if DeclarationMerkleAccumulator::part_of(name) == *part {
                    *tree = tree.insert(name.clone(), *digest);
                }
            }
            tree.merkle_root();
        });
        let tree = DeclarationMerkleAccumulator::join(parts.into_iter().map(|(_, tree)| tree))
            .ok_or("parts of a tree that overlap")?;
        Ok(self.tree.get_or_init(|| tree))
    }

    /// The hygienic names among these, after the work that looking for them takes and the numbers
    /// of the longest suffix. `None` if a name cannot be read.
    fn hygienic_names_of(&self, places: &[Place]) -> Option<(usize, usize, Vec<Name>)> {
        let (mut work, mut longest, mut names) = (0, 0, Vec::new());
        for place in places {
            let layer = self.layer(*place);
            let (numbers, hygienic) = layer.base_slot_numeric_suffix(place.slot)?;
            work += numbers + 1;
            longest = longest.max(numbers);
            if hygienic {
                names.push(layer.base_slot_name(place.slot).ok()?);
            }
        }
        Some((work, longest, names))
    }

    /// What [`EnvBaseLayer::base_scan_hygienic_names`] asks for if no bound is met, which it
    /// says as the numbers of the longest suffix. `None` if a name cannot be read.
    fn hygienic_names(&self) -> Option<(BaseHygienicScan, usize)> {
        let mut shares: Vec<_> = (self.places.chunks(1024))
            .map(|places| (places, None))
            .collect();
        on_threads(&mut shares, |(places, found)| {
            *found = self.hygienic_names_of(places);
        });
        let mut all = BaseHygienicScan {
            suffix_work: 0,
            hygienic_names: Vec::new(),
        };
        let mut longest_of_all = 0;
        for (_, found) in shares {
            let (work, longest, names) = found?;
            all.suffix_work += work;
            all.hygienic_names.extend(names);
            longest_of_all = longest_of_all.max(longest);
        }
        Some((all, longest_of_all))
    }
}

impl EnvBaseLayer for Gathered {
    fn base_seal(&self) -> BaseLayerSeal {
        self.seal
    }

    fn base_constant_count(&self) -> usize {
        self.places.len()
    }

    fn base_contains_constant(&self, name: &Name) -> Result<bool> {
        Ok(self.position(name)?.is_some())
    }

    fn base_get_constant(&self, name: &Name) -> Result<Option<ConstantInfo>> {
        self.position(name)?
            .map(|at| {
                let place = self.places[at];
                self.layer(place).base_decode_slot(place.slot)
            })
            .transpose()
    }

    fn base_prefix_search(&self, prefix: &str, limit: usize) -> Result<Vec<String>> {
        let names: Result<Vec<_>> = (self.places.iter())
            .map(|place| Ok((self.layer(*place).base_slot_name(place.slot)?).to_display_string()))
            .collect();
        let mut names = names?;
        names.retain(|name| name.starts_with(prefix));
        names.sort_unstable();
        names.truncate(limit);
        Ok(names)
    }

    fn base_lookup_slot(&self, name: &Name) -> Result<Option<u32>> {
        self.position(name)?.map(small).transpose()
    }

    fn base_decode_slot(&self, slot: u32) -> Result<ConstantInfo> {
        let (layer, slot) = self.place(slot)?;
        layer.base_decode_slot(slot)
    }

    fn base_slot_name(&self, slot: u32) -> Result<Name> {
        let (layer, slot) = self.place(slot)?;
        layer.base_slot_name(slot)
    }

    fn base_slot_has_name(&self, slot: u32, name: &Name) -> Option<bool> {
        let (layer, slot) = self.place(slot).ok()?;
        layer.base_slot_has_name(slot, name)
    }

    fn base_slot_digest(&self, slot: u32) -> Option<Digest> {
        self.digests.get(slot as usize).copied()
    }

    fn base_digest_tree(&self) -> Option<&DeclarationMerkleAccumulator> {
        self.tree().ok()
    }

    fn base_slot_kind_tag(&self, slot: u32) -> Result<u8> {
        let (layer, slot) = self.place(slot)?;
        layer.base_slot_kind_tag(slot)
    }

    fn base_slot_leaf_str(&self, slot: u32) -> Option<Option<&str>> {
        let (layer, slot) = self.place(slot).ok()?;
        layer.base_slot_leaf_str(slot)
    }

    fn base_slot_numeric_suffix(&self, slot: u32) -> Option<(usize, bool)> {
        let (layer, slot) = self.place(slot).ok()?;
        layer.base_slot_numeric_suffix(slot)
    }

    /// No metadata: that of the bundles is about more modules than these.
    fn base_aux_blobs(&self) -> (&[u8], &[u8]) {
        let tree = || {
            self.tree()
                .map_or_else(|_| Vec::new(), |tree| tree.to_blob())
        };
        (&[], self.blob.get_or_init(tree))
    }

    fn base_decode_statement(&self, slot: u32) -> Option<Result<ConstantVal>> {
        let (layer, slot) = self.place(slot).ok()?;
        layer.base_decode_statement(slot)
    }

    fn base_slot_is_valid_class(&self, slot: u32) -> Option<bool> {
        let (layer, slot) = self.place(slot).ok()?;
        layer.base_slot_is_valid_class(slot)
    }

    fn base_slot_is_safe_abbrev_defn(&self, slot: u32) -> Option<bool> {
        let (layer, slot) = self.place(slot).ok()?;
        layer.base_slot_is_safe_abbrev_defn(slot)
    }

    fn base_slot_is_non_mutual_defn(&self, slot: u32) -> Option<bool> {
        let (layer, slot) = self.place(slot).ok()?;
        layer.base_slot_is_non_mutual_defn(slot)
    }

    fn base_slot_instance_type_head(
        &self,
        slot: u32,
        remaining: &mut usize,
    ) -> Option<BaseInstanceTypeHead> {
        let (layer, slot) = self.place(slot).ok()?;
        layer.base_slot_instance_type_head(slot, remaining)
    }

    fn base_slot_class_forall_sort_arity(
        &self,
        slot: u32,
        remaining: &mut usize,
    ) -> Option<std::result::Result<Option<u32>, ()>> {
        let (layer, slot) = self.place(slot).ok()?;
        layer.base_slot_class_forall_sort_arity(slot, remaining)
    }

    fn base_scan_hygienic_names(
        &self,
        max_work: usize,
        max_components: usize,
    ) -> Option<std::result::Result<BaseHygienicScan, BaseHygienicScanError>> {
        if let Some((all, longest)) = self.hygienic_names()
            && all.suffix_work <= max_work
            && longest <= max_components
        {
            return Some(Ok(all));
        }
        // One after another, to find the bound that is met first.
        let mut scan = BaseHygienicScan {
            suffix_work: 0,
            hygienic_names: Vec::new(),
        };
        for place in &self.places {
            let layer = self.layer(*place);
            let (numbers, hygienic) = layer.base_slot_numeric_suffix(place.slot)?;
            // One for the name and one for each number, which are counted before they are paid for.
            for number in 0..=numbers {
                if number > max_components {
                    return Some(Err(BaseHygienicScanError::DepthLimit));
                }
                if scan.suffix_work >= max_work {
                    return Some(Err(BaseHygienicScanError::WorkLimit));
                }
                scan.suffix_work += 1;
            }
            if hygienic {
                (scan.hygienic_names).push(layer.base_slot_name(place.slot).ok()?);
            }
        }
        Some(Ok(scan))
    }
}

/// `work` on every item, on this thread and on some others if there are many.
fn on_threads<T: Send>(items: &mut [T], work: impl Fn(&mut T) + Sync) {
    let threads = std::thread::available_parallelism().map_or(1, usize::from);
    let others = if items.len() < 32 {
        0
    } else {
        (threads - 1).min(7)
    };
    fln_parse::shares::in_shares(items, others, 4, |share| share.iter_mut().for_each(&work));
}

/// The journals that the rows of units are put into.
#[derive(Default)]
struct Joined<'a> {
    journals: Vec<RawJournal<'a>>,
    known: BTreeMap<Name, usize>,
}

impl<'a> Joined<'a> {
    /// Append `len` rows, and say which journal that was and how long it is now.
    fn append(
        &mut self,
        descriptor: &ExtensionDescriptor,
        len: usize,
        bytes: &'a [u8],
    ) -> Result<(usize, usize)> {
        let at = *(self.known.entry(descriptor.name.clone())).or_insert_with(|| {
            self.journals.push(RawJournal {
                descriptor: descriptor.clone(),
                len: 0,
                pieces: Vec::new(),
            });
            self.journals.len() - 1
        });
        let journal = &mut self.journals[at];
        if journal.descriptor != *descriptor || len == 0 {
            return Err("sealed modules that disagree on a journal".into());
        }
        journal.len += len;
        journal.pieces.push(bytes);
        Ok((at, journal.len))
    }
}

/// The reflexivity tags that count for each module, and the rows of those that are recorded.
struct Reflexivity {
    /// By the order of replay: strict tags, backward tags, rows, and where those are in `rows`.
    modules: Vec<(usize, usize, usize, std::ops::Range<usize>)>,
    rows: Vec<u8>,
}

impl Reflexivity {
    fn of(units: &[Unit<'_>], order: &[usize]) -> Result<Self> {
        let [mut strict, mut backward, mut recorded] = [(); 3].map(|()| FastSet::default());
        let (mut modules, mut rows) = (Vec::with_capacity(order.len()), Vec::new());
        for &at in order {
            let (start, mut count) = (rows.len(), 0);
            let mut record = |tag: &Tag<'_>| {
                if tag.kept {
                    write_bytes(&mut rows, tag.row);
                    count += 1;
                }
            };
            let name = |row| defeq::name_in_row(row).ok_or("a malformed reflexivity tag");
            let before = (strict.len(), backward.len());
            for tag in &units[at].strict {
                let name = name(tag.row)?;
                if strict.insert(name) {
                    record(tag);
                    recorded.insert(name);
                }
            }
            for tag in &units[at].backward {
                let name = name(tag.row)?;
                if backward.insert(name) && recorded.insert(name) {
                    record(tag);
                }
            }
            let range = start..rows.len();
            modules.push((
                strict.len() - before.0,
                backward.len() - before.1,
                count,
                range,
            ));
        }
        Ok(Self { modules, rows })
    }
}

/// The names at these positions of a unit.
fn names_at(
    unit: &Unit<'_>,
    layer: &dyn EnvBaseLayer,
    positions: &[usize],
    names: &mut BTreeSet<Name>,
) -> Result<()> {
    for at in positions {
        names.insert(unit.name(layer, *at)?);
    }
    Ok(())
}

impl Shelf<'_> {
    /// The import with this key, if it was put together before.
    pub(in crate::source_check::modules) fn open(
        &self,
        key: ImportClosureKey,
        origin: &Engine,
    ) -> Result<SourceOleanImport> {
        let selection = self.read_list(key)?;
        Ok(self.compose(&selection, key, origin)?.0)
    }

    /// The import of these modules, if some earlier one had all of them. `imports` are those of
    /// each module, in its order.
    pub(in crate::source_check::modules) fn find(
        &self,
        key: ImportClosureKey,
        modules: &[ModuleDigests<'_>],
        imports: &[&[Name]],
        roots: &[Name],
        origin: &Engine,
    ) -> Result<SourceOleanImport> {
        let keys = self.keys(modules, imports)?;
        let candidates = self.sets().into_iter().filter_map(|set| {
            let places: FastMap<Digest, usize> = (set.units.iter().enumerate())
                .map(|(at, unit)| (unit.key, at))
                .collect();
            let members: Option<Vec<_>> = keys.iter().map(|key| places.get(key).copied()).collect();
            let mut members = members?;
            members.sort_unstable();
            Some(Selection {
                set,
                members,
                roots: roots.to_vec(),
                known: None,
            })
        });
        let mut reason = "no import had all of these modules".to_owned();
        for mut selection in candidates.take(MAX_TRIES) {
            match self.compose(&selection, key, origin) {
                Ok((import, known)) => {
                    selection.known = Some(known);
                    // The next run only has to look again if this fails.
                    let _ = self.write_list(key, &selection);
                    return Ok(import);
                }
                Err(error) => reason = error,
            }
        }
        Err(reason)
    }

    /// What each module is sealed under: a digest of it and of everything it imports.
    fn keys(&self, modules: &[ModuleDigests<'_>], imports: &[&[Name]]) -> Result<Vec<Digest>> {
        let places = by_name(modules.iter().map(|module| module.name));
        if places.len() != modules.len() || imports.len() != modules.len() {
            return Err("modules without their own names or imports".into());
        }
        let imports: Option<Vec<Vec<usize>>> = (imports.iter())
            .map(|names| names.iter().map(|name| places.get(name).copied()).collect())
            .collect();
        let imports = imports.ok_or("an import of modules that are not all there")?;
        let mut keys: Vec<Option<Digest>> = vec![None; modules.len()];
        let mut begun = vec![false; modules.len()];
        for first in 0..modules.len() {
            let mut path = vec![first];
            while let Some(&at) = path.last() {
                if keys[at].is_some() {
                    path.pop();
                    continue;
                }
                begun[at] = true;
                if let Some(&next) = imports[at].iter().find(|import| keys[**import].is_none()) {
                    if begun[next] {
                        return Err("modules that import each other".into());
                    }
                    path.push(next);
                    continue;
                }
                let own = ImportClosureKey::of_digests(
                    std::slice::from_ref(&modules[at]),
                    &[],
                    self.options,
                    self.checker,
                );
                let mut hash = DomainHasher::new(Domain::CacheKey);
                hash.update(b"fln.import-unit/1\0");
                hash.update(&hash_of_host().0);
                hash.update(&own.0.0);
                for import in &imports[at] {
                    // Every key is as long as the others.
                    hash.update(&keys[*import].expect("found above").0);
                }
                keys[at] = Some(hash.finalize());
            }
        }
        Ok(keys.into_iter().flatten().collect())
    }

    /// The newest sets. Which of them is used decides only how long an import takes.
    fn sets(&self) -> Vec<Set> {
        let Ok(files) = std::fs::read_dir(sets_in(self.directory)) else {
            return Vec::new();
        };
        let mut files: Vec<_> = files
            .filter_map(|file| {
                let file = file.ok()?;
                let path = file.path();
                let time = file.metadata().ok()?.modified().ok()?;
                (path.extension()? == "set").then_some((time, path))
            })
            .collect();
        files.sort_unstable_by(|a, b| b.cmp(a));
        (files.iter().take(MAX_SETS))
            .filter_map(|(_, path)| {
                let (id, body) = read_sealed(path).ok()?;
                let set = Set::read(self, id, &body).ok()?;
                set.limits.is_subsumed_by(self.limits).then_some(set)
            })
            .collect()
    }

    fn write_list(&self, key: ImportClosureKey, selection: &Selection) -> Result<()> {
        let known = selection.known.ok_or("not put together yet")?;
        let mut out = Vec::new();
        write_header(&mut out, LIST_MAGIC, self.checker);
        out.extend_from_slice(&key.0.0);
        out.extend_from_slice(&selection.set.id.0);
        out.extend_from_slice(&known.declarations.0);
        for root in known.logical {
            out.extend_from_slice(&root.0.0);
        }
        write_positions(&mut out, &selection.members)?;
        write_names(&mut out, selection.roots.iter())?;
        write_sealed(&list_file(self.directory, key), &out)
    }

    fn read_list(&self, key: ImportClosureKey) -> Result<Selection> {
        let (_, body) = read_sealed(&list_file(self.directory, key))?;
        let mut r = Reader::new(&body);
        read_header(&mut r, LIST_MAGIC, self.checker)?;
        if r.read_digest()? != key.0 {
            return Err("the list of another import".into());
        }
        let set = r.read_digest()?;
        let known = Roots {
            declarations: r.read_digest()?,
            logical: [LogicalRoot(r.read_digest()?), LogicalRoot(r.read_digest()?)],
        };
        let (id, set) = read_sealed(&sets_in(self.directory).join(format!("{set}.set"))).and_then(
            |(id, body)| {
                if id != set {
                    return Err("another set under the name of this one".into());
                }
                Ok((id, body))
            },
        )?;
        let set = Set::read(self, id, &set)?;
        let members = read_positions(&mut r, set.units.len())?;
        let roots: Result<Vec<_>> = (0..r.read_u32()?).map(|_| r.read_name()).collect();
        let roots = roots?;
        if r.pos != body.len() {
            return Err("more in a list than its modules".into());
        }
        Ok(Selection {
            set,
            members,
            roots,
            known: Some(known),
        })
    }

    /// Put these modules together.
    fn compose(
        &self,
        selection: &Selection,
        key: ImportClosureKey,
        origin: &Engine,
    ) -> Result<(SourceOleanImport, Roots)> {
        let set = &selection.set;
        if !set.limits.is_subsumed_by(self.limits) {
            return Err("sealed under wider limits".into());
        }
        let members: Vec<&UnitPlace> = selection.members.iter().map(|at| &set.units[*at]).collect();
        let mut wanted = vec![false; set.bundles.len()];
        for unit in &members {
            wanted[unit.bundle] = true;
        }
        // Only those that are wanted, but under the numbers that they have in the set.
        let bundles: Vec<Option<Result<Bundle>>> = std::thread::scope(|scope| {
            let open: Vec<_> = (set.bundles.iter().zip(wanted))
                .map(|(id, wanted)| wanted.then(|| scope.spawn(|| Bundle::open(self, *id))))
                .collect();
            open.into_iter()
                .map(|bundle| {
                    let bundle = bundle?.join();
                    Some(bundle.unwrap_or_else(|_| Err("the reader of a bundle panicked".into())))
                })
                .collect()
        });
        let bundles: Result<Vec<Option<Bundle>>> =
            bundles.into_iter().map(Option::transpose).collect();
        let bundles = bundles?;
        let bundle = |unit: &UnitPlace| bundles[unit.bundle].as_ref().expect("opened above");
        let mut units: Vec<(&UnitPlace, Option<Result<Unit<'_>>>)> =
            members.iter().map(|unit| (*unit, None)).collect();
        on_threads(&mut units, |(place, unit)| {
            *unit = Some(bundle(place).unit(place));
        });
        let units: Result<Vec<Unit<'_>>> = (units.into_iter())
            .map(|(_, unit)| unit.ok_or("a module that nobody read")?)
            .collect();
        let mut units = units?;
        let order = imported::replay_order(
            (units.iter()).map(|unit| (&unit.meta.name, unit.meta.import_specs.as_slice())),
            &selection.roots,
        )
        .map_err(|error| error.to_string())?;

        // The constants, in the order the modules were admitted in.
        let layers: Vec<_> = (bundles.iter().flatten())
            .map(|bundle| Arc::clone(&bundle.layer))
            .collect();
        let mut numbers = vec![0u32; bundles.len()];
        let opened = (bundles.iter().enumerate()).filter(|(_, bundle)| bundle.is_some());
        for (number, (at, _)) in opened.enumerate() {
            numbers[at] = small(number)?;
        }
        let mut constants = Gathered::new(
            layers,
            units.iter().map(|unit| unit.slots.len()).sum(),
            BaseLayerSeal {
                authority_digest: self.checker.digest().0,
                inputs_digest: key.0.0,
                logical_root: LogicalRoot(set.id),
            },
        );
        let mut sets = ImportSets {
            modules: BTreeSet::new(),
            dependencies: BTreeMap::new(),
            executable_opaques: BTreeSet::new(),
            runtime_initializers: BTreeSet::new(),
        };
        let mut sorry_dependents = BTreeSet::new();
        for (unit, place) in units.iter().zip(&members) {
            for (_, name) in &unit.left_out {
                if constants.position(name)?.is_none() {
                    return Err("the copy of a constant that was kept is not among these".into());
                }
            }
            for at in 0..unit.slots.len() {
                let slot = unit.slot(at);
                if slot != LEFT_OUT {
                    let bundle = numbers[place.bundle];
                    constants.add(
                        u64::from_le_bytes(unit.hashes[at]),
                        Place { bundle, slot },
                        Digest(unit.digests[at]),
                    )?;
                }
            }
            let layer = &*bundle(place).layer;
            for (positions, names) in [
                (&unit.executable_opaques, &mut sets.executable_opaques),
                (&unit.runtime_initializers, &mut sets.runtime_initializers),
                (&unit.sorry_dependents, &mut sorry_dependents),
            ] {
                names_at(unit, layer, positions, names)?;
            }
            sets.modules.insert(unit.meta.name.clone());
            let imports = unit.meta.import_specs.iter();
            sets.dependencies.insert(
                unit.meta.name.clone(),
                imports.map(|import| import.module.clone()).collect(),
            );
        }

        // The journals, in the order of replay, with what replaying them is charged.
        let reflexivity = Reflexivity::of(&units, &order)?;
        let later = [
            export::journal_name(),
            named::journal_name(),
            phase::journal_name(),
        ];
        let own_reflexivity = defeq::descriptor();
        let mut joined = Joined::default();
        let (mut costs, mut marks) = (Vec::new(), Vec::new());
        // The journals that every module after them finds. The three that are activated last are
        // seen by nobody but their own module.
        let mut found = BTreeSet::new();
        for (&at, (strict, backward, tagged, range)) in order.iter().zip(&reflexivity.modules) {
            let (unit, place) = (&units[at], members[at]);
            let before = found.len();
            let (mut touched, mut rows, mut bytes, mut own) = (Vec::new(), 0, 0, 0);
            let mut append =
                |descriptor: &ExtensionDescriptor, len: usize, entries| -> Result<()> {
                    let entries: &[u8] = entries;
                    touched.push(joined.append(descriptor, len, entries)?);
                    rows += len;
                    // Each entry has its length before it.
                    bytes += (entries.len())
                        .checked_sub(4 * len)
                        .ok_or("too many rows")?;
                    if later.contains(&descriptor.name) {
                        own += 1;
                    } else {
                        found.insert(descriptor.name.clone());
                    }
                    Ok(())
                };
            let descriptors = &bundle(place).descriptors;
            for journal in &unit.journals {
                let descriptor = (descriptors.get(journal.journal)).ok_or("no such journal")?;
                append(descriptor, journal.len, journal.bytes)?;
            }
            if *tagged > 0 {
                append(&own_reflexivity, *tagged, &reflexivity.rows[range.clone()])?;
            }
            costs.push(ImageReplayCost {
                work: before + found.len() + own + touched.len() + 2 * rows + unit.placed(),
                bytes: 2 * bytes,
                extension_polls: rows,
                declaration_polls: unit.placed(),
            });
            marks.push(touched);
            units[at].report.defeq = *strict;
            units[at].report.backward_defeq = *backward;
        }
        let names = (joined.journals.iter())
            .map(|journal| journal.descriptor.name.clone())
            .collect();
        let journals = Journals::of(joined.journals);
        let constants = Arc::new(constants);
        // Other threads make what takes long.
        let declarations = std::thread::scope(|scope| {
            scope.spawn(|| journals.decode());
            let declarations = match selection.known {
                Some(known) => known.declarations,
                None => constants.tree()?.merkle_root(),
            };
            journals.take_part();
            Ok::<_, String>(declarations)
        })?;
        let journals = journals.finish()?;

        let owners = LazyBaseImageOwners {
            names: OwnedNames::Modules(
                (members.iter())
                    .map(|place| {
                        let bundle = bundle(place);
                        let (_, start, end) = bundle.units[place.index];
                        let layer = Arc::clone(&bundle.layer);
                        ModuleNames { layer, start, end }
                    })
                    .collect(),
            ),
            total_decls: units.iter().map(|unit| unit.slots.len()).sum(),
            order: (units.iter())
                .map(|unit| {
                    let omitted = unit.left_out.iter().map(|(at, _)| *at).collect();
                    (unit.meta.name.clone(), omitted)
                })
                .collect(),
            decoded: Arc::default(),
        };
        let mut units: Vec<Option<Unit<'_>>> = units.into_iter().map(Some).collect();
        let mut restored = Restored {
            layer: constants,
            decls_merkle_root: declarations,
            replay: ImageReplay {
                costs,
                extensions: journals.clone(),
                marks: JournalMarks::of(names, marks),
                owners,
            },
            journals,
            sets,
            complete_order: Vec::with_capacity(order.len()),
            module_metas: Vec::with_capacity(order.len()),
            reports: Vec::with_capacity(order.len()),
            macro_journals: Vec::with_capacity(order.len()),
            parser_journals: Vec::with_capacity(order.len()),
            sorry_dependents,
        };
        for at in order {
            let unit = units[at].take().ok_or("a module that is replayed twice")?;
            let name = &unit.meta.name;
            restored.complete_order.push(name.clone());
            restored.macro_journals.push((name.clone(), unit.macros));
            restored.parser_journals.push((name.clone(), unit.parsers));
            restored.reports.push(unit.report);
            restored.module_metas.push(unit.meta);
        }
        let logical = selection.known.map(|known| known.logical);
        let import = restored.into_import(origin, self.options, logical)?;
        let logical = [
            import.checked.result_logical_root,
            import.result_logical_root,
        ];
        let roots = Roots {
            declarations,
            logical,
        };
        Ok((import, roots))
    }
}

fn hash_of_host() -> Digest {
    hash(Domain::CacheKey, HOST.as_bytes())
}

/// What units are made from.
struct Sealing<'a> {
    import: &'a SourceOleanImport,
    replay: &'a ImageReplay,
    /// The modules in the order of replay, and where each is in it.
    metas: Vec<BaseImageModuleMeta>,
    positions: BTreeMap<Name, usize>,
    states: BTreeMap<&'a Name, &'a ExtensionState>,
    /// Which position among the journals of the bundle each has.
    journals: BTreeMap<&'a Name, usize>,
    sorry_dependents: BTreeSet<Name>,
}

impl<'a> Sealing<'a> {
    fn new(import: &'a SourceOleanImport, limits: &SourceOleanImportLimits) -> Result<Self> {
        let replay = import.contexts.complete_replay(limits.check.admission)?;
        let (order, metas) = import.contexts.export_base_image_modules();
        let states: BTreeMap<_, _> = (replay.extensions.iter())
            .map(|state| (&state.descriptor.name, state))
            .collect();
        let environment = import.engine.environment();
        let sorry_dependents =
            crate::source_execution::compute_sorry_dependent_base_names(environment)
                .map_err(|error| format!("cannot index base sorry dependencies: {error:?}"))?;
        let sealing = Self {
            import,
            replay,
            positions: (order.into_iter().enumerate())
                .map(|(at, name)| (name, at))
                .collect(),
            metas,
            journals: (states.keys().enumerate())
                .map(|(at, name)| (*name, at))
                .collect(),
            states,
            sorry_dependents,
        };
        sealing.check_marked_names()?;
        Ok(sealing)
    }

    /// Whether code of an opaque constant can run is said once for its name. That is what every
    /// module that declares it says of it only if there is one such module.
    fn check_marked_names(&self) -> Result<()> {
        let complete = &self.import.engine;
        let mut owners: FastMap<&Name, usize> = (complete.executable_opaques.iter())
            .chain(complete.runtime_initializers.iter())
            .chain(&self.sorry_dependents)
            .map(|name| (name, 0))
            .collect();
        for module in &self.import.checked.modules {
            for constant in &module.decoded.constants {
                if let Some(count) = owners.get_mut(constant.name()) {
                    *count += 1;
                }
            }
        }
        let once = owners.values().all(|count| *count == 1);
        once.then_some(())
            .ok_or_else(|| "a marked constant that is not of one module".into())
    }

    /// The positions of the constants of `module` that the import kept another copy of.
    fn left_out(&self, module: &CheckedOleanModule) -> Result<Vec<usize>> {
        self.import.contexts.omitted_entries(&module.name)
    }

    /// Everything about `module`, whose constants lie in these `slots`.
    fn write_unit(
        &self,
        out: &mut Vec<u8>,
        module: &CheckedOleanModule,
        slots: &FastMap<&Name, u32>,
    ) -> Result<()> {
        let environment = self.import.engine.environment();
        let position = *(self.positions.get(&module.name)).ok_or("a module nobody replays")?;
        let meta = &self.metas[position];
        write_name(out, &meta.name);
        out.push(u8::from(meta.is_module));
        out.push(u8::from(meta.companion_parts_loaded));
        write_imports(out, &meta.import_specs)?;
        let report = &self.import.modules[position];
        let (macro_module, macros) = &self.import.macro_journals[position];
        let (parser_module, parsers) = &self.import.parser_journals[position];
        if [&meta.name, &report.module, macro_module, parser_module] != [&module.name; 4] {
            return Err("reports in another order than the modules".into());
        }
        write_report(out, report)?;

        let constants = &module.decoded.constants;
        let left_out = self.left_out(module)?;
        let (mut places, mut hashes, mut digests) = (Vec::new(), Vec::new(), Vec::new());
        let mut omitted = left_out.iter().copied().peekable();
        for (at, constant) in constants.iter().enumerate() {
            let name = constant.name();
            let (slot, digest) = if omitted.next_if_eq(&at).is_some() {
                (LEFT_OUT, [0; 32])
            } else {
                let slot = *slots.get(name).ok_or("a constant without a slot")?;
                let digest = environment
                    .decl_digest(name)
                    .ok_or("a constant nobody has")?;
                (slot, digest.0)
            };
            write_u32(&mut places, slot);
            write_u64(&mut hashes, name.hash());
            digests.extend_from_slice(&digest);
        }
        write_u32(out, small(constants.len())?);
        for column in [places, hashes, digests] {
            out.extend_from_slice(&column);
        }
        write_u32(out, small(left_out.len())?);
        for at in left_out {
            write_u32(out, small(at)?);
            write_name(out, constants[at].name());
        }
        for marked in [
            &*self.import.engine.executable_opaques,
            &*self.import.engine.runtime_initializers,
            &self.sorry_dependents,
        ] {
            let positions: Vec<_> = (constants.iter().enumerate())
                .filter(|(_, constant)| marked.contains(constant.name()))
                .map(|(at, _)| at)
                .collect();
            write_positions(out, &positions)?;
        }
        write_blocks(out, macros)?;
        write_blocks(out, parsers)?;

        let reflexivity = defeq::journal_name();
        let rows: Vec<_> = (self.replay.marks.rows_of(position))
            .filter(|(journal, _)| **journal != reflexivity)
            .collect();
        write_u32(out, small(rows.len())?);
        for (journal, rows) in rows {
            let state = (self.states.get(journal)).ok_or("marks of a journal nobody has")?;
            if rows.is_empty() {
                return Err("a journal that was begun without a row".into());
            }
            write_u32(out, small(self.journals[journal])?);
            write_u32(out, small(rows.len())?);
            let mut entries = Vec::new();
            for entry in state.entries_from(rows.start).take(rows.len()) {
                write_bytes(&mut entries, &entry.payload);
            }
            write_bytes(out, &entries);
        }
        let ModuleTags { strict, backward } =
            (self.import.reflexivity.get(&module.name)).ok_or("a module without its tags")?;
        for (names, is_strict) in [(strict, true), (backward, false)] {
            write_u32(out, small(names.len())?);
            for name in names {
                out.push(u8::from(defeq::keeps_tags(environment, name)));
                let row = defeq::row(name, is_strict).map_err(|error| error.to_string())?;
                write_bytes(out, &row);
            }
        }
        Ok(())
    }
}

impl Shelf<'_> {
    /// Seal the modules of `import`, which has this key and was made of the bytes in `modules`.
    /// Those that are sealed already stay where they are.
    pub(in crate::source_check::modules) fn publish(
        &self,
        key: ImportClosureKey,
        store: &dyn ImportReuseStore,
        modules: &[OleanModuleInput<'_>],
        roots: &[Name],
        import: &SourceOleanImport,
    ) -> Result<()> {
        let environment = import.engine.environment();
        if environment.has_assumptions() || environment.has_base_layer() {
            return Err("only modules that were admitted here can be sealed".into());
        }
        let checked = &import.checked.modules;
        let given: BTreeMap<_, _> = modules.iter().map(|module| (module.name, module)).collect();
        let inputs: Option<Vec<_>> = (checked.iter())
            .map(|module| given.get(&module.name).map(|input| **input))
            .collect();
        let inputs = inputs.ok_or("a module without its parts")?;
        let imports: Vec<Vec<Name>> = (checked.iter())
            .map(|module| {
                let imports = module.decoded.module.imports.iter();
                imports.map(|import| import.module.clone()).collect()
            })
            .collect();
        self.check_records(store, &inputs, &imports)?;
        let imports: Vec<&[Name]> = imports.iter().map(Vec::as_slice).collect();
        let keys = self.keys(&ModuleDigests::of(&inputs), &imports)?;

        let sealing = Sealing::new(import, self.limits)?;
        let (mut bundles, known) = self.sealed_before(&sealing, checked, &keys)?;
        let fresh: Vec<usize> = (0..checked.len())
            .filter(|at| known[*at].is_none())
            .collect();
        if !fresh.is_empty() {
            bundles.push(self.seal_modules(&sealing, checked, &keys, &fresh)?);
        }
        let (last, mut next) = (bundles.len().wrapping_sub(1), 0);
        let units = (keys.iter().zip(known))
            .map(|(&key, known)| {
                let (bundle, index) = known.unwrap_or_else(|| {
                    next += 1;
                    (last, next - 1)
                });
                UnitPlace { key, bundle, index }
            })
            .collect();
        let mut set = Set {
            id: Digest([0; 32]),
            limits: SealedImportLimits::from_limits(self.limits),
            bundles,
            units,
        };
        let body = set.body(self)?;
        set.id = hash(Domain::CacheKey, &body);
        let path = sets_in(self.directory).join(format!("{}.set", set.id));
        let mut selection = Selection {
            members: (0..set.units.len()).collect(),
            set,
            roots: roots.to_vec(),
            known: None,
        };
        let origin = Engine::from_environment(Environment::new());
        let (again, known) = self.compose(&selection, key, &origin)?;
        same_import(&sealing, &again, self.limits.check.admission)?;
        selection.known = Some(known);
        std::fs::create_dir_all(sets_in(self.directory)).map_err(|error| error.to_string())?;
        write_sealed(&path, &body)?;
        self.write_list(key, &selection)
    }

    /// Whether each module, in the order of admission, has the record that it was admitted over
    /// its own imports and nothing else. The record of a whole closure does not say that.
    fn check_records(
        &self,
        store: &dyn ImportReuseStore,
        modules: &[OleanModuleInput<'_>],
        imports: &[Vec<Name>],
    ) -> Result<()> {
        let mut keys = BTreeMap::new();
        for (module, imports) in modules.iter().zip(imports) {
            let dependencies: Option<Vec<_>> =
                imports.iter().map(|name| keys.get(name).copied()).collect();
            let dependencies = dependencies.ok_or("a module before its imports")?;
            let key = module_reuse_key(module, &dependencies, self.options, self.checker);
            let record = store.load(key)?.ok_or("a module without its own record")?;
            let ModuleReuseRecord(record) =
                ModuleReuseRecord::parse(&record).map_err(|error| format!("{error:?}"))?;
            if record.key != key.0 || record.checker != self.checker.digest() {
                return Err("the record of another module".into());
            }
            keys.insert(module.name, key);
        }
        Ok(())
    }

    /// The bundles that have some of these modules, and where they have them. A unit serves
    /// another import only if both kept the same of its constants.
    #[allow(clippy::type_complexity)]
    fn sealed_before(
        &self,
        sealing: &Sealing<'_>,
        checked: &[CheckedOleanModule],
        keys: &[Digest],
    ) -> Result<(Vec<Digest>, Vec<Option<(usize, usize)>>)> {
        let mut known: FastMap<Digest, (Digest, usize)> = FastMap::default();
        for set in self.sets() {
            for unit in &set.units {
                (known.entry(unit.key)).or_insert((set.bundles[unit.bundle], unit.index));
            }
        }
        let mut opened: BTreeMap<Digest, Option<(usize, Bundle)>> = BTreeMap::new();
        let (mut ids, mut places) = (Vec::new(), Vec::with_capacity(checked.len()));
        for (module, key) in checked.iter().zip(keys) {
            let Some(&(id, index)) = known.get(key) else {
                places.push(None);
                continue;
            };
            let bundle = opened.entry(id).or_insert_with(|| {
                let bundle = Bundle::open(self, id).ok()?;
                ids.push(id);
                Some((ids.len() - 1, bundle))
            });
            let left_out = sealing.left_out(module)?;
            let place = bundle.as_ref().and_then(|(number, bundle)| {
                let (key, bundle_number) = (*key, *number);
                let unit = bundle.unit(&UnitPlace {
                    key,
                    bundle: bundle_number,
                    index,
                });
                let same = |unit: &Unit<'_>| unit.left_out.iter().map(|(at, _)| at).eq(&left_out);
                unit.is_ok_and(|unit| same(&unit))
                    .then_some((bundle_number, index))
            });
            places.push(place);
        }
        Ok((ids, places))
    }

    /// One new bundle for the modules at these positions.
    fn seal_modules(
        &self,
        sealing: &Sealing<'_>,
        checked: &[CheckedOleanModule],
        keys: &[Digest],
        fresh: &[usize],
    ) -> Result<Digest> {
        let mut seen: FastSet<&Name> = FastSet::default();
        let mut constants: Vec<ConstantInfo> = Vec::new();
        for at in fresh {
            let module = &checked[*at];
            let left_out = sealing.left_out(module)?;
            for (position, constant) in module.decoded.constants.iter().enumerate() {
                if left_out.binary_search(&position).is_err() && seen.insert(constant.name()) {
                    constants.push(constant.clone());
                }
            }
        }
        let slots = fln_olean::base_image::constant_slots(constants.iter().map(ConstantInfo::name))
            .map_err(|error| error.to_string())?;
        let slots: FastMap<&Name, u32> =
            (constants.iter().map(ConstantInfo::name).zip(slots)).collect();
        let mut units = vec![(0, Ok(Vec::new())); fresh.len()];
        for (unit, at) in units.iter_mut().zip(fresh) {
            unit.0 = *at;
        }
        on_threads(&mut units, |(at, unit)| {
            let mut out = Vec::new();
            *unit = sealing
                .write_unit(&mut out, &checked[*at], &slots)
                .map(|()| out);
        });
        let mut blob = Vec::new();
        write_header(&mut blob, BUNDLE_MAGIC, self.checker);
        write_u32(&mut blob, small(sealing.states.len())?);
        for state in sealing.states.values() {
            write_descriptor(&mut blob, &state.descriptor);
        }
        write_u32(&mut blob, small(units.len())?);
        for (at, unit) in &units {
            let unit = unit.as_ref().map_err(String::clone)?;
            blob.extend_from_slice(&keys[*at].0);
            write_u64(&mut blob, unit.len() as u64);
        }
        for (_, unit) in units {
            blob.extend_from_slice(&unit?);
        }
        let id = hash(Domain::CacheKey, &blob);
        let seal = BaseImageSeal {
            authority_digest: self.checker.digest().0,
            inputs_digest: id.0,
            logical_root: [0; 32],
        };
        let aux = BaseImageAuxBlobs {
            grammar_bytes: &blob,
            discr_tree_bytes: &[],
        };
        let (bytes, _) =
            build_base_image_bytes(&constants, seal, aux, BaseImageBuildOptions::default())
                .map_err(|error| error.to_string())?;
        write_base_image_atomic(&bundle_file(self.directory, id), &bytes)
            .map_err(|error| error.to_string())?;
        Ok(id)
    }
}

/// Whether `again`, put together from units, is the import that they were made of.
fn same_import(
    sealing: &Sealing<'_>,
    again: &SourceOleanImport,
    admission: EngineAdmissionLimits,
) -> Result<()> {
    let import = sealing.import;
    let (engine, other) = (&import.engine, &again.engine);
    // The roots are those of every declaration and of every journal with its order.
    let same_roots = import.checked.base_logical_root == again.checked.base_logical_root
        && import.checked.result_logical_root == again.checked.result_logical_root
        && import.result_logical_root == again.result_logical_root;
    let same_sets = engine.imported_modules == other.imported_modules
        && engine.imported_module_dependencies == other.imported_module_dependencies
        && engine.executable_opaques == other.executable_opaques
        && engine.runtime_initializers == other.runtime_initializers
        && Some(&sealing.sorry_dependents) == other.environment().base_sorry_dependents();
    let same_metadata = import.modules == again.modules
        && import.macro_journals == again.macro_journals
        && import.parser_journals == again.parser_journals;
    let contexts = [&import.contexts, &again.contexts];
    let [a, b] = contexts.map(|contexts| contexts.export_base_image_modules());
    let replay = sealing.replay;
    let composed = again.contexts.complete_replay(admission)?;
    let same_replay = a == b
        && replay.costs == composed.costs
        && sealing.states.len() == composed.extensions.len()
        && (composed.extensions.iter())
            .all(|state| sealing.states.get(&state.descriptor.name) == Some(&state))
        && (0..a.0.len()).all(|at| {
            let rows = |marks: &JournalMarks| -> BTreeMap<Name, std::ops::Range<usize>> {
                (marks.rows_of(at))
                    .map(|(name, rows)| (name.clone(), rows))
                    .collect()
            };
            rows(&replay.marks) == rows(&composed.marks)
        });
    let same_owners = (contexts[0].declaration_owners()).eq(contexts[1].declaration_owners());
    for (same, what) in [
        (same_roots, "roots"),
        (same_sets, "names"),
        (same_metadata, "reports"),
        (same_replay, "replay"),
        (same_owners, "owners"),
    ] {
        if !same {
            return Err(format!("sealed modules give an import with other {what}"));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests;
