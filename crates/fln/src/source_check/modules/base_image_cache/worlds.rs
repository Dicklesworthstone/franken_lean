//! Sealed import worlds of `module` files (bead `fln-1pbj7`).
//!
//! A plain file sees everything its imports declare, which is what the image of their closure
//! holds. A `module` file sees what they export: other declarations (a proof or an unexposed
//! body is only a statement there) and other journals, chosen by the `public`, `meta` and `all`
//! of every import on the way. Making such a world admits each exported part again, which takes
//! over a minute for `Init`. A world is a function of the admitted closure, the imports that are
//! looked at and the code that looks, so it is kept under a digest of these three.
//!
//! The rule is the one for the image of the closure. Whoever wrote the file had admitted the
//! world with the same admission authority; here its seal, its key and both of its logical roots
//! are checked, and a file that fails any of that is as good as none. The image of the closure
//! and a world never pass for each other: their contents begin differently, and each is sealed
//! to its own key.

use super::super::contexts::Step;
use super::*;
use crate::EngineAdmissionLimits;
use fln_hash::domain::{Domain, DomainHasher};
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::sync::{Mutex, PoisonError};

const WORLD_MAGIC: [u8; 8] = *b"FLNWRLD1";
const WORLD_VERSION: u32 = 1;

/// The code that makes a world out of admitted modules (`build.rs`).
pub(in crate::source_check::modules) const HOST: &str = env!("FLN_IMPORT_HOST");

/// What a world is stored under.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WorldKey(pub Digest);

/// Which modules a world is made of, in order, and whether it has their private part.
pub(in crate::source_check::modules) type WorldSteps = Vec<(Name, bool)>;

/// The steps of a world, unless a source file takes part in it.
pub(in crate::source_check::modules) fn world_steps(steps: &[Step]) -> Option<WorldSteps> {
    steps
        .iter()
        .map(|step| match step {
            Step::External(name, private) => Some((name.clone(), *private)),
            Step::Source(..) => None,
        })
        .collect()
}

/// A finished import world: its declarations, and the metadata of every module in it.
#[derive(Debug, Clone)]
pub(in crate::source_check::modules) struct World {
    key: WorldKey,
    steps: WorldSteps,
    admission: EngineAdmissionLimits,
    /// What making it was charged.
    pub(in crate::source_check::modules) work: usize,
    pub(in crate::source_check::modules) bytes: usize,
    pub(in crate::source_check::modules) engine: Engine,
}

/// Where the worlds over one admitted closure are kept.
#[derive(Debug, Clone)]
pub(in crate::source_check::modules) struct WorldStore {
    pub(in crate::source_check::modules) directory: PathBuf,
    pub(in crate::source_check::modules) closure: ImportClosureKey,
    pub(in crate::source_check::modules) checker: CheckerIdentity,
    pub(in crate::source_check::modules) limits: SourceOleanImportLimits,
}

/// The worlds that a run needs, and those of them that are there.
#[derive(Debug)]
pub(in crate::source_check::modules) struct Worlds {
    store: WorldStore,
    needed: Vec<WorldKey>,
    known: Mutex<Vec<World>>,
    validated: Vec<Validated>,
}

/// Worlds opened before anyone asks for them.
#[derive(Debug, Default)]
pub(in crate::source_check::modules) struct Opened {
    pub(in crate::source_check::modules) worlds: Vec<World>,
    pub(in crate::source_check::modules) validated: Vec<Validated>,
}

/// `interface` with its imported journals validated against `implementation`. What is read from
/// an environment is kept for that environment and not for an equal one, so whoever reads ahead
/// has to do it from the one that the file will be elaborated in.
#[derive(Debug, Clone)]
pub(in crate::source_check::modules) struct Validated {
    interface: Environment,
    pub(in crate::source_check::modules) implementation: Environment,
    pub(in crate::source_check::modules) result: Environment,
}

impl Validated {
    /// For the file that `worlds` are for: the world it is elaborated in, and the one its
    /// importers will see it in. The code of each is compiled in a world of whole modules that has
    /// all of its modules, or in the `complete` import. Which one that is was not written down, so
    /// this is a guess, and [`Worlds::validated`] uses it only where it is right.
    pub(in crate::source_check::modules) fn of(
        worlds: &[World],
        complete: &Environment,
    ) -> Vec<Self> {
        let is_whole = |world: &World| world.steps.iter().all(|(_, private)| *private);
        let (whole, interfaces): (Vec<_>, Vec<_>) =
            worlds.iter().partition(|world| is_whole(world));
        let modules = |world: &World| -> BTreeSet<Name> {
            world.steps.iter().map(|(name, _)| name.clone()).collect()
        };
        let whole: Vec<_> = whole
            .into_iter()
            .map(|world| (modules(world), world.engine.environment()))
            .collect();
        interfaces
            .into_iter()
            .map(|world| {
                let needed = modules(world);
                let interface = world.engine.environment().clone();
                let implementation = whole
                    .iter()
                    .find(|(modules, _)| modules.is_superset(&needed))
                    .map_or(complete, |(_, environment)| *environment)
                    .clone();
                Self {
                    result: interface.with_imported_metadata_validation(&implementation),
                    interface,
                    implementation,
                }
            })
            .collect()
    }
}

impl WorldStore {
    pub(in crate::source_check::modules) fn key(&self, steps: &[(Name, bool)]) -> WorldKey {
        let mut hash = DomainHasher::new(Domain::CacheKey);
        let mut field = |bytes: &[u8]| {
            hash.update(&(bytes.len() as u64).to_le_bytes());
            hash.update(bytes);
        };
        field(b"fln.import-world/1");
        field(&self.closure.0.0);
        field(HOST.as_bytes());
        for (name, private) in steps {
            field(&name.to_canonical_bytes());
            field(&[u8::from(*private)]);
        }
        WorldKey(hash.finalize())
    }

    fn path(&self, key: WorldKey) -> PathBuf {
        self.directory.join(format!("{}.baseimg", key.0))
    }

    /// The bounds under which a file is admitted, for the parts that it admits again.
    fn bounds(&self, admission: EngineAdmissionLimits) -> SourceOleanImportLimits {
        let mut limits = self.limits;
        limits.check.admission = admission;
        limits
    }

    fn publish(&self, world: &World) -> Result<(), String> {
        let path = self.path(world.key);
        let options = KVMap::new();
        let admitted = world.engine.admitted();
        let environment = &admitted.environment;
        let declarations = admitted
            .imported_environment
            .as_ref()
            .filter(|declarations| declarations.extensions().next().is_none())
            .ok_or("a world that is not made of imports alone")?;
        if environment.has_assumptions() || environment.has_base_layer() {
            return Err("a world that rests on another image".into());
        }
        let (decls_merkle_root, digests) = environment.export_declaration_digests_blob();
        let root = environment.logical_root(&options);

        let mut out = Vec::with_capacity(256 * 1024);
        out.extend_from_slice(&WORLD_MAGIC);
        write_u32(&mut out, WORLD_VERSION);
        SealedImportLimits::from_limits(&self.bounds(world.admission)).write_to(&mut out);
        out.extend_from_slice(&decls_merkle_root.0);
        out.extend_from_slice(&declarations.logical_root(&options).0.0);
        out.extend_from_slice(&root.0.0);
        write_u64(&mut out, world.work as u64);
        write_u64(&mut out, world.bytes as u64);
        write_u32(
            &mut out,
            u32::try_from(world.steps.len()).map_err(|_| "too many modules")?,
        );
        for (name, private) in &world.steps {
            write_name(&mut out, name);
            out.push(u8::from(*private));
        }
        write_extensions(&mut out, &sorted_extensions(environment))?;
        write_import_sets(&mut out, &admitted)?;
        let sorry = crate::source_execution::compute_sorry_dependent_base_names(environment)
            .map_err(|error| format!("cannot index sorry dependencies: {error:?}"))?;
        write_names(&mut out, sorry.iter())?;

        let constants: Vec<_> = environment
            .constants()
            .map(|(_, info)| info.clone())
            .collect();
        let seal = BaseImageSeal {
            authority_digest: self.checker.digest().0,
            inputs_digest: world.key.0.0,
            logical_root: root.0.0,
        };
        let aux = BaseImageAuxBlobs {
            grammar_bytes: &out,
            discr_tree_bytes: &digests,
        };
        let (bytes, _) =
            build_base_image_bytes(&constants, seal, aux, BaseImageBuildOptions::default())
                .map_err(|error| error.to_string())?;
        std::fs::create_dir_all(&self.directory).map_err(|error| error.to_string())?;
        write_base_image_atomic(&path, &bytes).map_err(|error| error.to_string())
    }

    /// Open the world stored under `key`, over the empty engine `origin`.
    pub(in crate::source_check::modules) fn open(
        &self,
        key: WorldKey,
        admission: EngineAdmissionLimits,
        origin: &Engine,
    ) -> Result<World, String> {
        let options = KVMap::new();
        let mapped =
            MappedBaseImage::open(&self.path(key), None).map_err(|error| error.to_string())?;
        let seal = mapped.seal();
        if seal.authority_digest != self.checker.digest().0 || seal.inputs_digest != key.0.0 {
            return Err("this image is sealed to something else".into());
        }
        let layer: Arc<dyn EnvBaseLayer> = Arc::new(mapped);
        let (contents, _) = layer.base_aux_blobs();
        let mut r = Reader::new(contents);
        if r.read_slice(WORLD_MAGIC.len())? != WORLD_MAGIC || r.read_u32()? != WORLD_VERSION {
            return Err("this image does not hold an import world".into());
        }
        if !SealedImportLimits::read_from(&mut r)?.is_subsumed_by(&self.bounds(admission)) {
            return Err("this world was made under wider bounds".into());
        }
        let decls_merkle_root = r.read_digest()?;
        let declaration_root = LogicalRoot(r.read_digest()?);
        let root = LogicalRoot(r.read_digest()?);
        let work = usize::try_from(r.read_u64()?).map_err(|_| "work overflow")?;
        let bytes = usize::try_from(r.read_u64()?).map_err(|_| "bytes overflow")?;
        let mut steps = Vec::new();
        for _ in 0..r.read_u32()? {
            let name = r.read_name()?;
            let private = match r.read_u8()? {
                0 => false,
                1 => true,
                _ => return Err("damaged world steps".into()),
            };
            steps.push((name, private));
        }
        if self.key(&steps) != key {
            return Err("this world is made of other modules".into());
        }
        let journals = Journals::read(&mut r)?;
        journals.decode();
        let extensions = journals.finish()?;
        let sets = read_import_sets(&mut r)?;
        let sorry = read_names(&mut r)?;
        if r.pos != contents.len() {
            return Err("trailing bytes in a world".into());
        }

        let declarations =
            Environment::from_sealed_base_layer_mapped(Arc::clone(&layer), decls_merkle_root);
        declarations.set_base_sorry_dependents(Arc::new(sorry));
        if declarations.logical_root(&options) != declaration_root {
            return Err("the declarations of a world have another root".into());
        }
        let environment = declarations
            .with_extensions_bulk(extensions)
            .map_err(|error| format!("restore extensions: {error}"))?;
        if environment.logical_root(&options) != root || seal.logical_root != root.0.0 {
            return Err("a world has another root".into());
        }
        let engine = origin.with_admitted(Admitted {
            environment,
            checker_environment: None,
            imported_modules: Arc::new(sets.modules),
            imported_environment: Some(declarations),
            imported_module_dependencies: Arc::new(sets.dependencies),
            executable_opaques: Arc::new(sets.executable_opaques),
            runtime_initializers: Arc::new(sets.runtime_initializers),
            options,
        });
        Ok(World {
            key,
            steps,
            admission,
            work,
            bytes,
            engine,
        })
    }
}

impl World {
    fn is_for(&self, steps: &[(Name, bool)], admission: EngineAdmissionLimits) -> bool {
        self.admission == admission && self.steps == steps
    }
}

impl Worlds {
    /// All worlds that a run needs: `opened` are there already, the others are in the store.
    /// `None` if one of them is not.
    pub(in crate::source_check::modules) fn open(
        store: WorldStore,
        needed: &[WorldSteps],
        admission: EngineAdmissionLimits,
        opened: &Opened,
    ) -> Option<Self> {
        let origin = Engine::from_environment(Environment::new());
        let known: Option<Vec<World>> = needed
            .iter()
            .map(|steps| {
                opened
                    .worlds
                    .iter()
                    .find(|world| world.is_for(steps, admission))
                    .cloned()
                    .or_else(|| store.open(store.key(steps), admission, &origin).ok())
            })
            .collect();
        Some(Self {
            known: Mutex::new(known?),
            validated: opened.validated.clone(),
            ..Self::to_be_made(store, needed)
        })
    }

    /// The worlds that a run needs and will make.
    pub(in crate::source_check::modules) fn to_be_made(
        store: WorldStore,
        needed: &[WorldSteps],
    ) -> Self {
        Self {
            needed: needed.iter().map(|steps| store.key(steps)).collect(),
            store,
            known: Mutex::default(),
            validated: Vec::new(),
        }
    }

    /// `interface` with its imported journals validated against `implementation`, if that was done
    /// ahead for just these two.
    pub(in crate::source_check::modules) fn validated(
        &self,
        interface: &Environment,
        implementation: &Environment,
    ) -> Option<Environment> {
        let known = self.validated.iter().find(|known| {
            known.interface.has_same_snapshot(interface)
                && known.implementation.has_same_snapshot(implementation)
        })?;
        Some(known.result.clone())
    }

    /// The world of `steps`, if it is there for these bounds.
    pub(in crate::source_check::modules) fn find(
        &self,
        steps: &[(Name, bool)],
        admission: EngineAdmissionLimits,
    ) -> Option<World> {
        self.known
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .iter()
            .find(|world| world.is_for(steps, admission))
            .cloned()
    }

    /// Keep a world that was just made, here and for later runs, if it is one of those needed.
    /// That it cannot be written costs those runs their head start and this one nothing.
    pub(in crate::source_check::modules) fn keep(
        &self,
        steps: WorldSteps,
        admission: EngineAdmissionLimits,
        (work, bytes): (usize, usize),
        engine: &Engine,
    ) {
        let key = self.store.key(&steps);
        if !self.needed.contains(&key) || self.find(&steps, admission).is_some() {
            return;
        }
        let world = World {
            key,
            steps,
            admission,
            work,
            bytes,
            engine: engine.clone(),
        };
        let _ = self.store.publish(&world);
        self.known
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(world);
    }

    pub(in crate::source_check::modules) fn keys(&self) -> &[WorldKey] {
        &self.needed
    }

    /// How many of them are there.
    #[cfg(test)]
    pub(in crate::source_check::modules) fn ready(&self) -> usize {
        self.known
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .len()
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::path::Path;

    /// The crates that `name` is compiled against, read from the raw lines of the manifests.
    fn closure(crates: &Path, name: &str, seen: &mut BTreeSet<String>) {
        if !seen.insert(name.to_owned()) {
            return;
        }
        let manifest = std::fs::read_to_string(crates.join(name).join("Cargo.toml")).unwrap();
        let table = manifest.split("\n[dependencies]\n").nth(1).unwrap_or("");
        for line in table.lines().take_while(|line| !line.starts_with('[')) {
            if line.starts_with("fln-") {
                closure(crates, line.split([' ', '=', '.']).next().unwrap(), seen);
            }
        }
    }

    /// A world is kept for a build of the same code. All crates of that code are in its digest.
    #[test]
    fn the_digest_of_the_host_covers_every_crate_it_is_built_from() {
        let manifest = fln_core::checked_manifest_dir!();
        let mut compiled = BTreeSet::new();
        closure(manifest.parent().unwrap(), "fln", &mut compiled);
        for member in ["fln", "fln-elab", "fln-env", "fln-kernel", "fln-parse"] {
            assert!(compiled.contains(member), "not a whole scan: {compiled:?}");
        }
        let digested = env!("FLN_IMPORT_HOST_CLOSURE").split(',');
        assert_eq!(
            digested.map(str::to_owned).collect::<BTreeSet<_>>(),
            compiled
        );
    }
}
