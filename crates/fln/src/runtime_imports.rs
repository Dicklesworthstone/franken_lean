//! Checked executable implementations, separate from logical source visibility.
//!
//! Module imports and paired source predecessors bind immutable checked views.
//! Compiler dependency analysis may inspect their complete implementations;
//! logical elaboration and admission keep using the exported declarations.
use super::*;
use fln_env::extensions::{ExtensionEntry, ExtensionState, MergeSemantics, PayloadProvenance};
use std::sync::{Arc, Mutex};

pub(crate) struct CheckedRuntimeImports {
    public: Environment,
    private: RuntimeEnvironment,
    projection: Mutex<Option<Arc<JournalProjection>>>,
    // One persistent map over the fixed private base, before replaying any
    // local journals. No predecessor chain or speculative compiler candidate.
    predecessor: Mutex<Option<Arc<CheckedPredecessor>>>,
}

struct CheckedPredecessor {
    environment: Environment,
    // Local declarations only, in HAMT order. The map above owns every
    // allocation for as long as its address can be compared. Addresses are
    // never dereferenced, ordered, or emitted into a compiler artifact.
    locals: Vec<usize>,
}

impl std::fmt::Debug for CheckedRuntimeImports {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CheckedRuntimeImports")
            .field("public", &self.public)
            .field("private", &self.private)
            .finish()
    }
}

/// One input journal and its replay on this binding's fixed private prefix.
/// Keep the input to compare local rows without scanning a potentially much
/// longer private prefix. The slot contains no declarations or other journals.
struct JournalProjection {
    input: ExtensionState,
    slot: Environment,
}

/// One public source command may depend on earlier hidden local bodies as well
/// as imported implementations. These checked predecessor snapshots supply only
/// advisory compiler dependency analysis, never logical elaboration or admission.
#[derive(Debug, Clone)]
struct CheckedSourceComputability {
    public: Environment,
    private: Environment,
    private_imports: Option<Arc<CheckedRuntimeImports>>,
}

#[derive(Debug, Clone)]
pub(crate) struct RuntimeEnvironment {
    pub(crate) environment: Environment,
    pub(crate) executable_opaques: Arc<BTreeSet<Name>>,
    pub(crate) runtime_initializers: Arc<BTreeSet<Name>>,
}

fn same_checked_theorem(local: &ConstantInfo, private: &ConstantInfo) -> bool {
    let (ConstantInfo::Thm(l), ConstantInfo::Thm(p)) = (local, private) else {
        return false;
    };
    if l.base.level_params.len() != p.base.level_params.len() {
        return false;
    }
    if l.base.level_params == p.base.level_params {
        return l.base.type_.is_alpha_equiv(&p.base.type_);
    }
    let canonical_levels: Vec<Level> = (0..l.base.level_params.len())
        .map(|i| Level::param(Name::num(Name::from_components(["_fln_u"]), i as u64)))
        .collect();
    let Ok(l_ty) = fln_elab::universe::parameters::instantiate(
        || Ok::<(), ()>(()),
        || (),
        &l.base.type_,
        &l.base.level_params,
        &canonical_levels,
    ) else {
        return false;
    };
    let Ok(p_ty) = fln_elab::universe::parameters::instantiate(
        || Ok::<(), ()>(()),
        || (),
        &p.base.type_,
        &p.base.level_params,
        &canonical_levels,
    ) else {
        return false;
    };
    l_ty.is_alpha_equiv(&p_ty)
}

struct Meter {
    limits: IngressLimits,
    work: usize,
    bytes: usize,
}

impl Meter {
    fn work(&mut self, amount: usize) -> Result<(), IngressError> {
        self.work = self.work.saturating_add(amount);
        if self.work > self.limits.max_nodes {
            return Err(IngressError::ResourceLimit {
                resource: IngressResource::Nodes,
                limit: self.limits.max_nodes,
                observed: self.work,
            });
        }
        Ok(())
    }

    fn bytes(&mut self, bytes: usize) -> Result<(), IngressError> {
        self.bytes = self.bytes.saturating_add(bytes);
        if self.bytes > self.limits.max_literal_bytes {
            return Err(IngressError::ResourceLimit {
                resource: IngressResource::LiteralBytes,
                limit: self.limits.max_literal_bytes,
                observed: self.bytes,
            });
        }
        Ok(())
    }
}

fn unsupported(kind: &'static str) -> IngressError {
    IngressError::UnsupportedNode { kind }
}

impl Engine {
    pub(crate) fn computability_provider(
        &self,
    ) -> Option<fln_elab::source::scope::computability::ComputabilityProvider> {
        self.checked_runtime_imports.as_ref().map(|imports| {
            let provider: Arc<
                dyn fln_elab::source::scope::computability::ComputabilityEnvironment,
            > = imports.clone();
            fln_elab::source::scope::computability::ComputabilityProvider(provider)
        })
    }

    /// Bind the exact checked public/private predecessors for one source
    /// admission. The caller retains the public logical environment throughout
    /// elaboration; only dependency analysis may inspect hidden implementations.
    pub(crate) fn public_computability_provider(
        &self,
        private: &Engine,
    ) -> fln_elab::source::scope::computability::ComputabilityProvider {
        fln_elab::source::scope::computability::ComputabilityProvider(Arc::new(
            CheckedSourceComputability {
                public: self.environment.clone(),
                private: private.environment.clone(),
                private_imports: private.checked_runtime_imports.clone(),
            },
        ))
    }

    /// This engine with a memory of its own for the views of its runtime imports. What one loop
    /// leaves there is of no use to another that declares the same constants itself.
    pub(crate) fn with_own_runtime_views(&self) -> Self {
        let mut engine = self.clone();
        engine.checked_runtime_imports = self.checked_runtime_imports.as_ref().map(|imports| {
            Arc::new(CheckedRuntimeImports {
                public: imports.public.clone(),
                private: imports.private.clone(),
                projection: Mutex::new(None),
                predecessor: Mutex::new(None),
            })
        });
        engine
    }

    pub(crate) fn has_checked_runtime_imports(&self) -> bool {
        self.checked_runtime_imports.is_some()
    }

    /// What the sealed index says of the declaration that [`Self::execution_dependency`] reads for
    /// `name`. The index of a sealed layer covers every declaration of that layer, and those refer
    /// to nothing outside it. So the layer that holds the implementation answers, and it need not
    /// be the one that holds the interface. A name the interface has changed or shares with a
    /// hidden import still goes through the checks there.
    pub(super) fn sealed_sorry_dependency(&self, name: &Name) -> Option<bool> {
        let logical = &self.environment;
        let read = match &self.checked_runtime_imports {
            None => logical,
            Some(imports) => {
                let as_imported = if imports.public.is_pure_base_constant(name) {
                    imports.public.has_same_base_layer(logical) && !logical.has_delta_constant(name)
                } else {
                    !imports.public.contains(name) && !logical.contains(name)
                };
                if !as_imported {
                    return None;
                }
                &imports.private.environment
            }
        };
        let dependents = read.base_sorry_dependents()?;
        read.is_pure_base_constant(name)
            .then(|| dependents.contains(name))
    }

    /// Inspect a reached execution dependency in its complete checked view.
    /// Public module interfaces can hide definition and theorem bodies, so
    /// dependency checks such as `#eval`'s axiom walk must read the same private
    /// implementation that execution will use. This never changes the logical
    /// environment or grants a private name to source elaboration.
    ///
    /// Reuse the overlay's exact declaration-identity and collision rules on
    /// the reached name. Unrelated imported declarations need not be scanned
    /// again for every dependency query.
    pub(crate) fn execution_dependency(
        &self,
        name: &Name,
    ) -> Result<Option<&ConstantInfo>, IngressError> {
        let logical = self.environment.find(name);
        let Some(imports) = &self.checked_runtime_imports else {
            return Ok(logical);
        };
        let private = imports.private.environment.find(name);
        if let Some(imported) = imports.public.find(name) {
            let Some(logical) = logical else {
                return Err(unsupported("removed checked runtime import declaration"));
            };
            if !std::ptr::eq(imported, logical) {
                return Err(unsupported("changed checked runtime import declaration"));
            }
            return private
                .map(Some)
                .ok_or_else(|| unsupported("missing checked runtime import implementation"));
        }
        if let (Some(local_decl), Some(private_decl)) = (logical, private) {
            if same_checked_theorem(local_decl, private_decl) {
                return Ok(Some(private_decl));
            }
            return Err(unsupported(
                "local declaration collides with a private runtime import",
            ));
        }
        Ok(logical.or(private))
    }

    /// `public_base` is the exact projected import prefix of `self`; `private`
    /// is the independently checked complete implementation of that same
    /// selected transitive closure. No receipt's unrelated roots belong here.
    pub(crate) fn with_checked_runtime_imports(
        mut self,
        public_base: Environment,
        private: &Engine,
    ) -> Self {
        self.checked_runtime_imports = Some(Arc::new(CheckedRuntimeImports {
            public: public_base,
            projection: Mutex::new(None),
            predecessor: Mutex::new(None),
            private: RuntimeEnvironment {
                environment: private.environment.clone(),
                executable_opaques: Arc::clone(&private.executable_opaques),
                runtime_initializers: Arc::clone(&private.runtime_initializers),
            },
        }));
        self
    }

    /// The environment with the bodies of what this engine imports: its own, unless it sees only
    /// their exported declarations.
    pub(crate) fn compiled_in(&self) -> &Environment {
        let imports = self.checked_runtime_imports.as_deref();
        imports.map_or(&self.environment, |imports| &imports.private.environment)
    }

    /// Overlay only subsequently checked local declarations and journal rows.
    /// Unchanged exported headers keep their checked private implementations;
    /// a local declaration colliding with a hidden import is never substituted.
    pub(crate) fn runtime_environment(
        &self,
        limits: IngressLimits,
    ) -> Result<RuntimeEnvironment, IngressError> {
        self.runtime_environment_metered(limits)
            .map(|(environment, _)| environment)
    }

    /// The same exact checked implementation overlay, with its actual work
    /// exposed to bounded dependency analyses before executable preparation.
    pub(crate) fn runtime_environment_metered(
        &self,
        limits: IngressLimits,
    ) -> Result<(RuntimeEnvironment, usize), IngressError> {
        self.runtime_environment_with_usage(limits)
            .map(|(environment, work, _)| (environment, work))
    }

    /// Preserve both allowance dimensions when a checked implementation view
    /// feeds another bounded analysis. Journal comparisons and copied suffixes
    /// spend bytes independently of declaration and journal-row visits.
    pub(crate) fn runtime_environment_with_usage(
        &self,
        limits: IngressLimits,
    ) -> Result<(RuntimeEnvironment, usize, usize), IngressError> {
        let Some(imports) = &self.checked_runtime_imports else {
            return Ok((
                RuntimeEnvironment {
                    environment: self.environment.clone(),
                    executable_opaques: Arc::clone(&self.executable_opaques),
                    runtime_initializers: Arc::clone(&self.runtime_initializers),
                },
                0,
                0,
            ));
        };
        let mut meter = Meter {
            limits,
            work: 0,
            bytes: 0,
        };
        let mut result = imports.private.clone();
        result.environment = imports
            .overlay(&self.environment, &mut |work, bytes| {
                meter.work(work)?;
                meter.bytes(bytes)
            })
            .map_err(|error| match error {
                OverlayError::Budget(error) => error,
                OverlayError::Unsupported(kind) => unsupported(kind),
            })?;
        for name in self.executable_opaques.iter() {
            meter.work(1)?;
            if !result.executable_opaques.contains(name) {
                Arc::make_mut(&mut result.executable_opaques).insert(name.clone());
            }
        }
        for name in self.runtime_initializers.iter() {
            meter.work(1)?;
            if !result.runtime_initializers.contains(name) {
                Arc::make_mut(&mut result.runtime_initializers).insert(name.clone());
            }
        }
        Ok((result, meter.work, meter.bytes))
    }
}

#[derive(Debug)]
enum OverlayError<E> {
    Budget(E),
    Unsupported(&'static str),
}

impl RuntimeEnvironment {
    /// The compiler's view of this environment, before it has looked at anything.
    pub(crate) fn preparation(
        &self,
        limits: crate::EngineExecutionLimits,
    ) -> crate::runtime::Preparation<'_> {
        crate::runtime::Preparation::new(&self.environment, limits.ingress)
            .with_kernel_budget(limits.kernel)
            .with_executable_opaques(&self.executable_opaques)
            .with_runtime_initializers(&self.runtime_initializers)
    }
}

impl CheckedRuntimeImports {
    /// Shared by executable preparation and advisory compiler dependency checks.
    /// This returned view never replaces the source context's logical environment.
    fn overlay<E>(
        &self,
        logical: &Environment,
        charge: &mut dyn FnMut(usize, usize) -> Result<(), E>,
    ) -> Result<Environment, OverlayError<E>> {
        overlay_environment(OverlayBase::Imports(self), logical, charge)
    }

    fn remember(&self, input: &ExtensionState, projected: &Environment) {
        let Ok(slot) = Environment::new()
            .register_extension(input.descriptor.clone())
            .and_then(|env| env.reset_extension_from(projected, &input.descriptor.name))
        else {
            return;
        };
        let next = Arc::new(JournalProjection {
            input: input.clone(),
            slot,
        });
        // Contention or poisoning only costs a miss. Drop displaced history
        // outside the lock, and never hold it across a charge callback.
        if let Ok(mut projection) = self.projection.try_lock() {
            let previous = projection.replace(next);
            drop(projection);
            drop(previous);
        }
    }
}

enum OverlayBase<'a> {
    Imports(&'a CheckedRuntimeImports),
    Predecessor(&'a CheckedRuntimeImports),
    Source(&'a Environment, &'a Environment),
}

fn overlay_declarations<E>(
    public: &Environment,
    private: &Environment,
    logical: &Environment,
    cache: Option<&CheckedRuntimeImports>,
    charge: &mut dyn FnMut(usize, usize) -> Result<(), E>,
) -> Result<(Environment, Vec<usize>), OverlayError<E>> {
    let saved = cache
        .and_then(|imports| imports.predecessor.try_lock().ok()?.clone())
        .filter(|saved| saved.locals.len() <= logical.len().saturating_sub(public.len()));
    let mut environment = saved
        .as_ref()
        .map_or_else(|| private.clone(), |saved| saved.environment.clone());
    let mut remaining = saved
        .as_ref()
        .map_or(&[][..], |saved| saved.locals.as_slice());
    let mut locals = Vec::new();
    let append_local = |env: &Environment, name: &Name| {
        let entry = logical.entry(name).ok_or_else(|| {
            OverlayError::Unsupported("missing checked local runtime declaration")
        })?;
        env.with_entry(entry).map_err(|_| {
            OverlayError::Unsupported("could not overlay checked local runtime declaration")
        })
    };
    // Neither side can redeclare what a sealed layer holds, except as an assumption. So with one
    // layer below both, its declarations are the same allocations on both sides, and only the
    // others are left to compare.
    let sealed = if logical.has_base_layer()
        && logical.has_same_base_layer(public)
        && !logical.is_provisional()
        && !public.is_provisional()
    {
        logical.len() - logical.delta_constant_names().count()
    } else {
        0
    };
    let mut above = (sealed != 0).then(|| {
        logical
            .delta_constant_names()
            .filter_map(|name| logical.find(name).map(|declaration| (name, declaration)))
    });
    let mut every = (sealed == 0).then(|| logical.constants());
    let declarations = std::iter::from_fn(|| match &mut above {
        Some(above) => above.next(),
        None => every.as_mut()?.next(),
    });
    let mut retained = 0;
    for (name, declaration) in declarations {
        charge(1, 0).map_err(OverlayError::Budget)?;
        // An insertion may interleave with earlier locals, but cannot
        // reorder them. The identical immutable declaration already passed
        // both collision checks against this binding's fixed import maps.
        let address = std::ptr::from_ref(declaration).addr();
        if remaining.first() == Some(&address) {
            locals.push(address);
            remaining = &remaining[1..];
            continue;
        }
        if let Some(imported) = public.find(name) {
            // Ordinary immutable admission shares this exact declaration.
            // A rebuilt or replaced prefix needs a fresh checked import
            // binding; a digest does not authorize implementation reuse.
            if !std::ptr::eq(imported, declaration) {
                return Err(OverlayError::Unsupported(
                    "changed checked runtime import declaration",
                ));
            }
            retained += 1;
            continue;
        }
        if let Some(private_decl) = private.find(name) {
            if same_checked_theorem(declaration, private_decl) {
                continue;
            }
            return Err(OverlayError::Unsupported(
                "local declaration collides with a private runtime import",
            ));
        }
        if cache.is_some() {
            locals.push(address);
        }
        // Each key occurs once. A saved key out of sequence or with
        // a new allocation leaves an unmatched entry and forces replay.
        if !remaining.is_empty() && environment.contains(name) {
            continue;
        }
        environment = append_local(&environment, name)?;
    }
    for _ in 0..sealed {
        charge(1, 0).map_err(OverlayError::Budget)?;
    }
    retained += sealed;
    if retained != public.len() {
        return Err(OverlayError::Unsupported(
            "removed checked runtime import declaration",
        ));
    }
    if !remaining.is_empty() {
        // A replacement or deletion invalidates the entire saved map. Replay
        // exactly the locals already charged above. HAMT iteration depends
        // only on keys, including within full-hash collision buckets.
        environment = private.clone();
        for name in logical.constant_names() {
            if !public.contains(name) && !private.contains(name) {
                environment = append_local(&environment, name)?;
            }
        }
    }
    Ok((environment, locals))
}

fn overlay_environment<E>(
    base: OverlayBase<'_>,
    logical: &Environment,
    charge: &mut dyn FnMut(usize, usize) -> Result<(), E>,
) -> Result<Environment, OverlayError<E>> {
    let (public, private, imports) = match base {
        OverlayBase::Imports(imports) | OverlayBase::Predecessor(imports) => {
            (&imports.public, &imports.private.environment, Some(imports))
        }
        OverlayBase::Source(public, private) => (public, private, None),
    };
    // Copying says nothing about the result. What its readers ask of it is asked of `source`.
    let source = logical;
    let logical = &source.unobserved();
    let cache = imports.filter(|_| {
        matches!(base, OverlayBase::Predecessor(_))
            && !logical.is_provisional()
            && !public.is_provisional()
            && !private.is_provisional()
    });
    let shared_source =
        matches!(base, OverlayBase::Source(..)) && logical.has_same_declarations(public);
    let (mut environment, locals) = if shared_source {
        // A shared immutable root proves every public name and allocation
        // survived, with no locals. Keep each budget stop and check journals
        // independently against the current private predecessor below.
        for _ in 0..logical.len() {
            charge(1, 0).map_err(OverlayError::Budget)?;
        }
        (private.clone(), Vec::new())
    } else {
        overlay_declarations(public, private, logical, cache, charge)?
    };
    let predecessor = cache.map(|imports| {
        let snapshot = Arc::new(CheckedPredecessor {
            environment: environment.clone(),
            locals,
        });
        (imports, snapshot)
    });
    for (name, _) in public.extensions() {
        charge(1, 0).map_err(OverlayError::Budget)?;
        if logical.extension(name).is_none() {
            return Err(OverlayError::Unsupported(
                "removed checked runtime import journal",
            ));
        }
    }
    let previous = imports.and_then(|imports| imports.projection.try_lock().ok()?.clone());
    let mut longest = 0;
    let mut candidate = None;
    for (name, current) in logical.extensions() {
        charge(1, 0).map_err(OverlayError::Budget)?;
        let prior = public.extension(name);
        let base_len = prior.map_or(0, |state| state.len());
        if let Some(prior) = prior {
            if current.descriptor != prior.descriptor || current.len() < base_len {
                return Err(OverlayError::Unsupported(
                    "changed checked runtime import journal",
                ));
            }
            if current.shares_structural_prefix(prior) {
                // Every payload in this immutable prefix is pointer-identical.
                // A charge may stop or reenter the overlay, so preserve each
                // callback even though no entry bytes need to be visited.
                for _ in 0..base_len {
                    charge(1, 0).map_err(OverlayError::Budget)?;
                }
            } else {
                for (old, new) in prior.entries().zip(current.entries()) {
                    charge(1, 0).map_err(OverlayError::Budget)?;
                    if Arc::ptr_eq(&old.payload, &new.payload) {
                        continue;
                    }
                    charge(0, old.payload.len()).map_err(OverlayError::Budget)?;
                    charge(0, new.payload.len()).map_err(OverlayError::Budget)?;
                    if old != new {
                        return Err(OverlayError::Unsupported(
                            "rewritten checked runtime import metadata",
                        ));
                    }
                }
            }
        }
        if prior.is_some() && current.len() == base_len {
            continue;
        }
        if current.descriptor.merge != MergeSemantics::AppendOrdered
            || current.descriptor.provenance != PayloadProvenance::Understood
        {
            return Err(OverlayError::Unsupported(
                "runtime import journal is not native append-ordered data",
            ));
        }
        match environment.extension(name) {
            Some(private) if private.descriptor != current.descriptor => {
                return Err(OverlayError::Unsupported(
                    "runtime import journal descriptor conflict",
                ));
            }
            Some(_) => {}
            None => {
                environment = environment
                    .register_extension(current.descriptor.clone())
                    .map_err(|_| {
                        OverlayError::Unsupported("could not register local runtime journal")
                    })?;
            }
        }
        let mut visit = |entry: &ExtensionEntry| {
            charge(1, 0).map_err(OverlayError::Budget)?;
            charge(0, entry.payload.len()).map_err(OverlayError::Budget)
        };
        let append = |env: &Environment, entry: &ExtensionEntry| {
            env.push_extension_entry(name, Arc::clone(&entry.payload))
                .map_err(|_| OverlayError::Unsupported("could not append local runtime metadata"))
        };
        let mut suffix = current.entries_from(base_len);
        let mut exact_hit = false;
        if let Some(saved) = previous.as_ref().filter(|saved| {
            saved.input.descriptor == current.descriptor && saved.input.len() <= current.len()
        }) {
            // The public prefix was checked above. Only the local rows must
            // match the earlier replay, in order and by allocation identity.
            let mut identical = true;
            for (old, entry) in saved.input.entries_from(base_len).zip(&mut suffix) {
                visit(entry)?;
                identical &= Arc::ptr_eq(&old.payload, &entry.payload);
            }
            if identical && let Ok(restored) = environment.reset_extension_from(&saved.slot, name) {
                environment = restored;
                exact_hit = saved.input.len() == current.len();
            } else {
                // Replay the already charged rows on a fork, including a
                // byte-equal replacement that owns a different allocation.
                let replay = saved.input.len().saturating_sub(base_len);
                for entry in current.entries_from(base_len).take(replay) {
                    environment = append(&environment, entry)?;
                }
            }
        }
        for entry in suffix {
            visit(entry)?;
            environment = append(&environment, entry)?;
        }
        let added = current.len() - base_len;
        if added > longest {
            longest = added;
            candidate = (!exact_hit).then_some(current);
        }
    }
    if let (Some(imports), Some(input)) = (imports, candidate) {
        imports.remember(input, &environment);
    }
    if let Some((imports, snapshot)) = predecessor
        && let Ok(mut slot) = imports.predecessor.try_lock()
    {
        let previous = slot.replace(snapshot);
        drop(slot);
        drop(previous);
    }
    Ok(environment.reporting_to(source))
}

impl fln_elab::source::scope::computability::ComputabilityEnvironment for CheckedRuntimeImports {
    fn environment(
        &self,
        logical: &Environment,
        charge: &mut dyn FnMut(usize) -> Result<(), fln_elab::NatDefinitionElabError>,
    ) -> Result<Environment, fln_elab::NatDefinitionElabError> {
        self.overlay(logical, &mut |work, bytes| {
            charge(work.saturating_add(bytes))
        })
        .map_err(|error| match error {
            OverlayError::Budget(error) => error,
            OverlayError::Unsupported(expected) => {
                fln_elab::NatDefinitionElabError::UnexpectedSyntax { expected }
            }
        })
    }
}

impl CheckedSourceComputability {
    fn overlay<E>(
        &self,
        logical: &Environment,
        charge: &mut dyn FnMut(usize, usize) -> Result<(), E>,
    ) -> Result<Environment, OverlayError<E>> {
        // The private source predecessor may itself expose only imported
        // headers. Recover that exact checked closure before adding local
        // implementations; never substitute an unrelated receipt's roots.
        let private = match &self.private_imports {
            Some(imports) => {
                overlay_environment(OverlayBase::Predecessor(imports), &self.private, charge)?
            }
            None => self.private.clone(),
        };
        // Preserve the public predecessor's exact declarations and journal
        // prefix. Current checked candidates and compiler metadata suffixes
        // enter through the same guarded overlay used by runtime preparation.
        overlay_environment(OverlayBase::Source(&self.public, &private), logical, charge)
    }
}

impl fln_elab::source::scope::computability::ComputabilityEnvironment
    for CheckedSourceComputability
{
    fn environment(
        &self,
        logical: &Environment,
        charge: &mut dyn FnMut(usize) -> Result<(), fln_elab::NatDefinitionElabError>,
    ) -> Result<Environment, fln_elab::NatDefinitionElabError> {
        self.overlay(logical, &mut |work, bytes| {
            charge(work.saturating_add(bytes))
        })
        .map_err(|error| match error {
            OverlayError::Budget(error) => error,
            OverlayError::Unsupported(expected) => {
                fln_elab::NatDefinitionElabError::UnexpectedSyntax { expected }
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_env::extensions::{CheckpointSemantics, ExtensionDescriptor};

    fn name() -> Name {
        Name::from_components(["Journal"])
    }

    fn journal(rows: &[&[u8]]) -> Environment {
        let mut env = Environment::new()
            .register_extension(ExtensionDescriptor {
                name: name(),
                merge: MergeSemantics::AppendOrdered,
                checkpoint: CheckpointSemantics::JournalSuffix,
                provenance: PayloadProvenance::Understood,
            })
            .unwrap();
        for &row in rows {
            env = env.push_extension_entry(&name(), row).unwrap();
        }
        env
    }

    fn bind(public: &Environment, private: &Environment, logical: &Environment) -> Engine {
        Engine::from_environment(logical.clone()).with_checked_runtime_imports(
            public.clone(),
            &Engine::from_environment(private.clone()),
        )
    }

    fn state(env: &Environment) -> &ExtensionState {
        env.extension(&name()).unwrap()
    }

    fn axiom(label: &str) -> ConstantInfo {
        ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: Name::from_components([label]),
                level_params: Vec::new(),
                type_: Expr::sort(Level::zero()),
            },
            is_unsafe: false,
        })
    }

    fn source(
        imports: &Arc<CheckedRuntimeImports>,
        private: &Environment,
    ) -> CheckedSourceComputability {
        CheckedSourceComputability {
            public: Environment::new(),
            private: private.clone(),
            private_imports: Some(Arc::clone(imports)),
        }
    }

    #[test]
    fn sorry_index_follows_transitive_references_and_excludes_unrelated_names() {
        let mut env = Environment::new().add_decl(axiom("sorryAx")).unwrap();
        env = env.add_decl(axiom("unrelated")).unwrap();
        for (name, target) in [("direct", "sorryAx"), ("transitive", "direct")] {
            env = env
                .add_decl(ConstantInfo::Axiom(AxiomVal {
                    base: ConstantVal {
                        name: Name::from_components([name]),
                        level_params: Vec::new(),
                        type_: Expr::const_(Name::from_components([target]), Vec::new()),
                    },
                    is_unsafe: false,
                }))
                .unwrap();
        }
        let names = crate::source_execution::compute_sorry_dependent_base_names(&env).unwrap();
        assert_eq!(
            names,
            ["sorryAx", "direct", "transitive"]
                .map(|name| Name::from_components([name]))
                .into_iter()
                .collect()
        );
    }

    /// A sealed layer in memory that counts the declarations it has to decode.
    #[derive(Debug)]
    struct Layer {
        rows: Vec<ConstantInfo>,
        decoded: Arc<std::sync::atomic::AtomicUsize>,
    }

    impl fln_env::base_layer::EnvBaseLayer for Layer {
        fn base_seal(&self) -> fln_env::base_layer::BaseLayerSeal {
            unreachable!("nobody asks for the seal here")
        }
        fn base_constant_count(&self) -> usize {
            self.rows.len()
        }
        fn base_contains_constant(&self, name: &Name) -> Result<bool, String> {
            Ok(self.rows.iter().any(|row| row.name() == name))
        }
        fn base_get_constant(&self, name: &Name) -> Result<Option<ConstantInfo>, String> {
            let slot = self.base_lookup_slot(name)?;
            slot.map(|slot| self.base_decode_slot(slot)).transpose()
        }
        fn base_prefix_search(&self, _: &str, _: usize) -> Result<Vec<String>, String> {
            Err("no search".into())
        }
        fn base_lookup_slot(&self, name: &Name) -> Result<Option<u32>, String> {
            let slot = self.rows.iter().position(|row| row.name() == name);
            Ok(slot.map(|slot| u32::try_from(slot).unwrap()))
        }
        fn base_decode_slot(&self, slot: u32) -> Result<ConstantInfo, String> {
            self.decoded
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            Ok(self.rows[slot as usize].clone())
        }
        fn base_slot_name(&self, slot: u32) -> Result<Name, String> {
            Ok(self.rows[slot as usize].name().clone())
        }
        fn base_slot_kind_tag(&self, _: u32) -> Result<u8, String> {
            Err("no tags".into())
        }
        fn base_aux_blobs(&self) -> (&[u8], &[u8]) {
            (&[], &[])
        }
    }

    /// The rows of `env` as a sealed layer, and how many of them have been decoded.
    fn sealed(env: &Environment) -> (Environment, Arc<std::sync::atomic::AtomicUsize>) {
        let decoded = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let (root, digests) = env.export_declaration_digests_blob();
        let layer = Layer {
            rows: env.constants().map(|(_, row)| row.clone()).collect(),
            decoded: Arc::clone(&decoded),
        };
        let sealed = Environment::from_sealed_base_layer(Arc::new(layer), root, digests);
        sealed.set_base_sorry_dependents(Arc::new(
            crate::source_execution::compute_sorry_dependent_base_names(env).unwrap(),
        ));
        (sealed, decoded)
    }

    #[test]
    fn a_layer_below_both_views_is_charged_for_and_not_decoded() {
        let rows = |labels: &[&str]| {
            labels.iter().fold(Environment::new(), |env, label| {
                env.add_decl(axiom(label)).unwrap()
            })
        };
        let interface = rows(&["a", "b", "c"]);
        let (public, decoded) = sealed(&interface);
        let (private, implementations) = sealed(&rows(&["a", "b", "c", "hidden"]));
        let logical = public
            .add_decl(axiom("x"))
            .unwrap()
            .add_decl(axiom("y"))
            .unwrap();
        let engine = bind(&public, &private, &logical);
        let imports = engine.checked_runtime_imports.as_ref().unwrap();
        for cached in [false, true, true] {
            let run = |stop: usize| {
                let base = if cached {
                    OverlayBase::Predecessor(imports)
                } else {
                    OverlayBase::Imports(imports)
                };
                let mut visits = 0;
                let result = overlay_environment(base, &logical, &mut |work, bytes| {
                    visits += 1;
                    assert_eq!((work, bytes), (1, 0));
                    if visits == stop { Err(visits) } else { Ok(()) }
                });
                (result, visits)
            };
            for stop in 1..=logical.len() {
                let (result, visits) = run(stop);
                assert_eq!(visits, stop);
                assert!(matches!(result, Err(OverlayError::Budget(at)) if at == stop));
            }
            let (result, visits) = run(usize::MAX);
            assert_eq!(visits, logical.len());
            let view = result.unwrap();
            assert_eq!(view.len(), private.len() + 2);
            for label in ["x", "y"] {
                let name = Name::from_components([label]);
                assert!(std::ptr::eq(
                    view.find(&name).unwrap(),
                    logical.find(&name).unwrap()
                ));
            }
        }
        for count in [&decoded, &implementations] {
            assert_eq!(count.load(std::sync::atomic::Ordering::Relaxed), 0);
        }

        // Another layer with the same rows is another prefix, and a collision is still one.
        let refused =
            |logical: &Environment| match imports.overlay(logical, &mut |_, _| Ok::<_, ()>(())) {
                Err(OverlayError::Unsupported(reason)) => reason,
                other => panic!("{other:?}"),
            };
        let (other, _) = sealed(&interface);
        assert_eq!(
            refused(&other),
            "changed checked runtime import declaration"
        );
        assert_eq!(
            refused(&public.add_decl(axiom("hidden")).unwrap()),
            "local declaration collides with a private runtime import"
        );
        // Only an assumption can stand in front of a sealed declaration, and then it is compared.
        let assumed = fln_env::environment::ProvisionalEnvironment::from_admitted(public.clone())
            .assume_constants(&[axiom("a")])
            .unwrap();
        assert_eq!(
            refused(assumed.as_check_environment()),
            "changed checked runtime import declaration"
        );
    }

    #[test]
    fn the_layer_that_holds_the_implementation_says_whether_it_uses_sorry() {
        let uses = |label: &str, target: &str| {
            ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: Name::from_components([label]),
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::zero()),
                },
                value: Expr::const_(Name::from_components([target]), Vec::new()),
                all: Vec::new(),
            })
        };
        let base = Environment::new().add_decl(axiom("sorryAx")).unwrap();
        let interface = base
            .add_decl(axiom("claimed"))
            .unwrap()
            .add_decl(axiom("proved"))
            .unwrap();
        let implementation = base
            .add_decl(uses("claimed", "helper"))
            .unwrap()
            .add_decl(uses("helper", "sorryAx"))
            .unwrap()
            .add_decl(uses("proved", "lemma"))
            .unwrap()
            .add_decl(axiom("lemma"))
            .unwrap();
        let (public, _) = sealed(&interface);
        let (private, decoded) = sealed(&implementation);
        let says = |engine: &Engine, label: &str| {
            engine.sealed_sorry_dependency(&Name::from_components([label]))
        };

        let engine = bind(&public, &private, &public.add_decl(axiom("local")).unwrap());
        // The interface alone would call both of the first two proved.
        assert_eq!(says(&engine, "claimed"), Some(true));
        assert_eq!(says(&engine, "helper"), Some(true));
        assert_eq!(says(&engine, "proved"), Some(false));
        assert_eq!(says(&engine, "lemma"), Some(false));
        assert_eq!(says(&engine, "local"), None);
        assert_eq!(says(&engine, "nowhere"), None);
        assert_eq!(decoded.load(std::sync::atomic::Ordering::Relaxed), 0);

        // A name taken by a local declaration, and an interface from elsewhere, are not answered.
        let taken = bind(&public, &private, &public.add_decl(axiom("lemma")).unwrap());
        assert_eq!(says(&taken, "lemma"), None);
        let (other, _) = sealed(&interface);
        assert_eq!(says(&bind(&public, &private, &other), "proved"), None);
        // Nor is anything the implementation has on top of its sealed layer.
        let above = private.add_decl(uses("late", "sorryAx")).unwrap();
        assert_eq!(says(&bind(&public, &above, &public), "late"), None);
        // Without a separate implementation, the environment's own layer answers.
        assert_eq!(
            says(&Engine::from_environment(private.clone()), "claimed"),
            Some(true)
        );
        assert_eq!(
            says(&Engine::from_environment(public.clone()), "claimed"),
            Some(false)
        );
    }

    #[test]
    fn compiler_reuses_only_the_exact_checked_predecessor_across_forks() {
        let public = Environment::new().add_decl(axiom("import")).unwrap();
        let theorem = ConstantInfo::Thm(TheoremVal {
            base: ConstantVal {
                name: Name::from_components(["proof"]),
                level_params: Vec::new(),
                type_: Expr::const_(axiom("import").name().clone(), Vec::new()),
            },
            value: Expr::const_(axiom("hidden").name().clone(), Vec::new()),
            all: Vec::new(),
        });
        let private = public
            .add_decl(axiom("hidden"))
            .unwrap()
            .add_decl(theorem.clone())
            .unwrap()
            .with_imported_metadata_validation(&public);
        let engine = bind(&public, &private, &public);
        let imports = engine.checked_runtime_imports.as_ref().unwrap();
        let project = |input: &Environment| {
            let projected = source(imports, input)
                .overlay(&Environment::new(), &mut |_, _| Ok::<_, ()>(()))
                .unwrap();
            let fresh = imports.overlay(input, &mut |_, _| Ok::<_, ()>(())).unwrap();
            assert_eq!(projected, fresh);
            assert!(projected.has_same_metadata_validation(&private));
            for ((name, actual), (key, expected)) in projected.constants().zip(fresh.constants()) {
                assert_eq!(name, key);
                assert!(std::ptr::eq(actual, expected));
            }
            projected
        };

        // Select the insertion order from the actual HAMT order. The new
        // name must be visited before the saved local on the growing hit.
        let pair = Environment::new()
            .add_decl(axiom("x"))
            .unwrap()
            .add_decl(axiom("y"))
            .unwrap();
        let mut order = pair.constants();
        let (early, declaration) = order.next().unwrap();
        let (late, _) = order.next().unwrap();
        let first = public
            .add_decl(theorem.clone())
            .unwrap()
            .with_entry(pair.entry(late).unwrap())
            .unwrap();
        let grown = first.with_entry(pair.entry(early).unwrap()).unwrap();
        let prior = project(&first);
        assert!(std::ptr::eq(
            prior.find(theorem.name()).unwrap(),
            private.find(theorem.name()).unwrap()
        ));
        assert!(prior.has_same_declarations(&project(&first)));
        let extended = project(&grown);
        assert!(extended.has_same_declarations(&project(&grown)));

        let detached = first.add_decl(declaration.clone()).unwrap();
        let replaced = project(&detached);
        assert!(!std::ptr::eq(replaced.find(early).unwrap(), declaration));
        let fork = first.add_decl(axiom("new")).unwrap();
        assert!(!project(&fork).contains(early));
        assert_eq!(project(&first), prior);
        assert_eq!(project(&public), private);
    }

    #[test]
    fn interleaved_locals_keep_exact_allocations_and_charge_each_visit() {
        let public = Environment::new().add_decl(axiom("import")).unwrap();
        let private = public.add_decl(axiom("hidden")).unwrap();
        let engine = bind(&public, &private, &public);
        let imports = engine.checked_runtime_imports.as_ref().unwrap();
        let mut rows = Environment::new();
        for label in ["a", "b", "c", "d", "e"] {
            rows = rows.add_decl(axiom(label)).unwrap();
        }
        let keys: Vec<_> = rows.constants().map(|(key, _)| key).collect();
        let build = |indices: &[usize]| {
            indices.iter().fold(public.clone(), |env, &index| {
                env.with_entry(rows.entry(keys[index]).unwrap()).unwrap()
            })
        };
        let initial = build(&[0, 2, 4]);
        let grown = build(&[0, 1, 2, 3, 4]);
        // Replace the middle local with equal contents at a different
        // allocation. Later entries still share their exact allocations.
        let detached = build(&[0, 1, 3, 4])
            .add_decl(rows.find(keys[2]).unwrap().clone())
            .unwrap();
        let project = |input: &Environment, stop: usize| {
            let mut visits = 0;
            let result =
                overlay_environment(OverlayBase::Predecessor(imports), input, &mut |w, b| {
                    visits += 1;
                    assert_eq!((w, b), (1, 0));
                    if visits == stop { Err(visits) } else { Ok(()) }
                });
            assert_eq!(visits, stop.min(input.len()));
            result
        };
        for input in [&initial, &grown, &detached, &grown] {
            for stop in 1..=input.len() {
                assert!(matches!(project(input, stop), Err(OverlayError::Budget(n)) if n == stop));
            }
            let actual = project(input, usize::MAX).unwrap();
            let fresh = imports.overlay(input, &mut |_, _| Ok::<_, ()>(())).unwrap();
            assert_eq!(actual, fresh);
            for (key, declaration) in fresh.constants() {
                assert!(std::ptr::eq(actual.find(key).unwrap(), declaration));
            }
            let saved = imports.predecessor.try_lock().unwrap();
            let saved = saved.as_ref().unwrap();
            assert_eq!(saved.locals.len(), input.len() - public.len());
            assert!(saved.environment.has_same_declarations(&actual));
        }
    }

    #[test]
    fn predecessor_checks_and_charges_survive_hits_failures_and_reentry() {
        let public = journal(&[b"base"]).add_decl(axiom("import")).unwrap();
        let private = public.add_decl(axiom("hidden")).unwrap();
        let engine = bind(&public, &private, &public);
        let imports = engine.checked_runtime_imports.as_ref().unwrap();
        let input = public
            .add_decl(axiom("local"))
            .unwrap()
            .push_extension_entry(&name(), b"end".as_slice())
            .unwrap();
        let candidate = Environment::new().add_decl(axiom("candidate")).unwrap();
        let compiler = source(imports, &input);
        let run = |stop: usize| {
            let mut calls = 0;
            let result = compiler.overlay(&candidate, &mut |work, bytes| {
                calls += 1;
                assert_eq!((work, bytes), if calls == 7 { (0, 3) } else { (1, 0) });
                if calls == stop { Err(calls) } else { Ok(()) }
            });
            assert_eq!(calls, stop.min(8));
            result
        };
        for stop in 1..=7 {
            assert!(matches!(run(stop), Err(OverlayError::Budget(n)) if n == stop));
            assert!(imports.predecessor.try_lock().unwrap().is_none());
        }
        let expected = run(usize::MAX).unwrap();
        let saved = imports.predecessor.try_lock().unwrap().clone().unwrap();
        assert!(saved.environment.has_same_extensions(&private));
        assert!(!saved.environment.contains(axiom("candidate").name()));
        assert!(expected.contains(axiom("candidate").name()));
        for stop in 1..=8 {
            assert!(matches!(run(stop), Err(OverlayError::Budget(n)) if n == stop));
        }
        let mut nested = None;
        let result = compiler
            .overlay(&candidate, &mut |_, _| {
                if nested.is_none() {
                    assert!(imports.predecessor.try_lock().is_ok());
                    nested = Some(
                        source(imports, &public)
                            .overlay(&Environment::new(), &mut |_, _| Ok::<_, ()>(()))?,
                    );
                }
                Ok::<_, OverlayError<()>>(())
            })
            .unwrap();
        assert_eq!(nested.unwrap(), private);
        assert_eq!(result, expected);

        let check = |branch: &Environment| {
            source(imports, branch).overlay(&candidate, &mut |_, _| Ok::<_, ()>(()))
        };
        assert!(matches!(
            check(&input.add_decl(axiom("hidden")).unwrap()),
            Err(OverlayError::Unsupported(
                "local declaration collides with a private runtime import"
            ))
        ));
        let replaced = journal(&[b"base"])
            .add_decl(axiom("import"))
            .unwrap()
            .with_entry(input.entry(axiom("local").name()).unwrap())
            .unwrap();
        assert!(matches!(
            check(&replaced),
            Err(OverlayError::Unsupported(
                "changed checked runtime import declaration"
            ))
        ));
        assert!(matches!(
            check(&Environment::new()),
            Err(OverlayError::Unsupported(
                "removed checked runtime import declaration"
            ))
        ));
        let rewritten = input
            .reset_extension_from(&journal(&[b"fork"]), &name())
            .unwrap()
            .add_decl(axiom("other"))
            .unwrap();
        assert!(matches!(
            check(&rewritten),
            Err(OverlayError::Unsupported(
                "rewritten checked runtime import metadata"
            ))
        ));
        let provisional = fln_env::environment::ProvisionalEnvironment::from_admitted(input)
            .assume_constants(&[axiom("assumed")])
            .unwrap();
        check(provisional.as_check_environment()).unwrap();
        let retained = imports.predecessor.try_lock().unwrap();
        let retained = retained.as_ref().unwrap();
        assert!(saved.environment.has_same_snapshot(&retained.environment));
        assert_eq!(saved.locals, retained.locals);
    }

    #[test]
    fn shared_journal_prefix_keeps_all_stops_and_seeks_to_the_first_local_row() {
        for width in [0, 1, 31, 32, 33, 1024, 1025] {
            let rows = vec![b"row".as_slice(); width];
            let public = journal(&rows);
            let private = journal(&[b"hidden"]);
            let compiler = CheckedSourceComputability {
                public: public.clone(),
                private,
                private_imports: None,
            };
            let extend = |env: &Environment| {
                env.push_extension_entry(&name(), b"local".as_slice())
                    .unwrap()
            };
            let shared = extend(&public);
            assert!(state(&shared).shares_structural_prefix(state(&public)));
            let mut expected = vec![(1, 0); width + 3];
            expected.push((0, 5));
            for stop in 1..=expected.len() + 1 {
                let mut seen = 0;
                let result = compiler.overlay(&shared, &mut |work, bytes| {
                    assert_eq!((work, bytes), expected[seen]);
                    seen += 1;
                    if seen == stop { Err(seen) } else { Ok(()) }
                });
                assert_eq!(seen, stop.min(expected.len()));
                if stop <= expected.len() {
                    assert!(matches!(result, Err(OverlayError::Budget(n)) if n == stop));
                } else {
                    assert_eq!(result.unwrap(), extend(&compiler.private));
                }
            }
            // Equal payload bytes alone must still charge both observations.
            let detached = extend(&journal(&rows));
            let mut charges = Vec::new();
            let result = compiler.overlay(&detached, &mut |work, bytes| {
                charges.push((work, bytes));
                Ok::<_, ()>(())
            });
            assert_eq!(result.unwrap(), extend(&compiler.private));
            let mut detached_expected = vec![(1, 0); 2];
            for _ in 0..width {
                detached_expected.extend([(1, 0), (0, 3), (0, 3)]);
            }
            detached_expected.extend([(1, 0), (0, 5)]);
            assert_eq!(charges, detached_expected);
        }
    }

    #[test]
    fn shared_source_declarations_keep_budget_stops_and_independent_journal_checks() {
        let public = journal(&[b"base"])
            .add_decl(axiom("a"))
            .unwrap()
            .add_decl(axiom("b"))
            .unwrap();
        let private = public.add_decl(axiom("hidden")).unwrap();
        let compiler = CheckedSourceComputability {
            public: public.clone(),
            private: private.clone(),
            private_imports: None,
        };
        let append = |env: &Environment| {
            env.push_extension_entry(&name(), b"end".as_slice())
                .unwrap()
        };
        let logical = append(&public);
        assert!(logical.has_same_declarations(&public));
        // Two declarations, two journals, the prefix row and the suffix row,
        // then the suffix payload. Each callback can stop the overlay.
        for stop in 1..=8 {
            let mut calls = 0;
            let result = compiler.overlay(&logical, &mut |work, bytes| {
                calls += 1;
                assert_eq!((work, bytes), if calls == 7 { (0, 3) } else { (1, 0) });
                if calls == stop { Err(calls) } else { Ok(()) }
            });
            assert_eq!(calls, stop.min(7));
            if stop <= 7 {
                assert!(matches!(result, Err(OverlayError::Budget(n)) if n == stop));
            } else {
                assert_eq!(result.unwrap(), append(&private));
            }
        }
        let rewritten = public
            .reset_extension_from(&journal(&[b"fork"]), &name())
            .unwrap();
        assert!(matches!(
            compiler.overlay(&rewritten, &mut |_, _| Ok::<_, ()>(())),
            Err(OverlayError::Unsupported(
                "rewritten checked runtime import metadata"
            ))
        ));
        let rebuilt = journal(&[b"base"])
            .add_decl(axiom("a"))
            .unwrap()
            .add_decl(axiom("b"))
            .unwrap();
        assert_eq!(rebuilt, public);
        assert!(matches!(
            compiler.overlay(&rebuilt, &mut |_, _| Ok::<_, ()>(())),
            Err(OverlayError::Unsupported(
                "changed checked runtime import declaration"
            ))
        ));
    }

    #[test]
    fn public_compiler_extends_the_previous_private_journal_across_unequal_prefixes() {
        let public = journal(&[b"header"]);
        let private = journal(&[b"body", b"hidden"]);
        let mut logical = public.clone();
        let mut expected = private.clone();
        // Grow past a full persistent journal leaf. Replaying the entire
        // suffix would allocate a new leaf even with identical payload Arcs.
        for i in 0..64_u8 {
            let row: Arc<[u8]> = Arc::from([i]);
            logical = logical.push_extension_entry(&name(), row.clone()).unwrap();
            expected = expected.push_extension_entry(&name(), row).unwrap();
        }
        let next = logical.push_extension_entry(&name(), vec![64]).unwrap();
        let engine = bind(&public, &private, &next);
        let provider = engine.computability_provider().unwrap();
        let first = provider.0.environment(&logical, &mut |_| Ok(())).unwrap();
        assert_eq!(first, expected);

        // The public pass first reconstructs the checked private predecessor,
        // then supplies its own candidate. Only the first stage can be reused.
        let public_engine = Engine::from_environment(public.clone());
        let compiler = public_engine.public_computability_provider(&engine);
        let outer = public.push_extension_entry(&name(), vec![65]).unwrap();
        let result = compiler.0.environment(&outer, &mut |_| Ok(())).unwrap();
        let extended = expected.push_extension_entry(&name(), vec![64]).unwrap();
        assert_eq!(
            result,
            extended.push_extension_entry(&name(), vec![65]).unwrap()
        );
        assert!(std::ptr::eq(
            state(&first).entries().nth(2).unwrap(),
            state(&result).entries().nth(2).unwrap(),
        ));
        let (runtime, nodes, bytes) = engine
            .runtime_environment_with_usage(Default::default())
            .unwrap();
        assert_eq!((nodes, bytes), (68, 65));
        assert_eq!(runtime.environment, extended);
        let again = provider.0.environment(&next, &mut |_| Ok(())).unwrap();
        assert!(std::ptr::eq(state(&runtime.environment), state(&again)));
        assert_eq!(engine.environment(), &next);
    }

    #[test]
    fn detached_and_divergent_rows_and_rollback_replay_only_the_current_branch() {
        let public = Environment::new();
        let private = journal(&[b"hidden"]);
        let first = journal(&[b"x"]);
        let original = first.push_extension_entry(&name(), vec![8]).unwrap();
        let engine = bind(&public, &private, &original);
        let imports = engine.checked_runtime_imports.as_ref().unwrap();
        let project =
            |input: &Environment| imports.overlay(input, &mut |_, _| Ok::<_, ()>(())).unwrap();
        let prior = project(&original);
        assert!(std::ptr::eq(state(&prior), state(&project(&original))));
        for branch in [
            first.push_extension_entry(&name(), vec![8]).unwrap(),
            first.push_extension_entry(&name(), vec![9]).unwrap(),
            journal(&[b"y", &[9]]),
            first,
            journal(&[]),
        ] {
            let projected = project(&branch);
            assert!(!std::ptr::eq(state(&prior), state(&projected)));
            let mut expected = private.clone();
            for row in state(&branch).entries() {
                expected = expected
                    .push_extension_entry(&name(), row.payload.clone())
                    .unwrap();
            }
            assert_eq!(projected, expected);
            for (actual, wanted) in state(&projected).entries().zip(state(&expected).entries()) {
                assert!(Arc::ptr_eq(&actual.payload, &wanted.payload));
            }
        }
        assert_eq!(project(&public), private);
    }

    #[test]
    fn every_charge_can_stop_a_hit_and_callbacks_can_reenter_the_same_binding() {
        let public = journal(&[b"aa"]);
        let private = journal(&[]);
        let logical = journal(&[b"aa", b"", b"row"]);
        let engine = bind(&public, &private, &logical);
        let imports = engine.checked_runtime_imports.as_ref().unwrap();
        // Detached public prefix, zero-byte entry, nonempty entry.
        let costs = [
            (1, 0),
            (1, 0),
            (1, 0),
            (0, 2),
            (0, 2),
            (1, 0),
            (0, 0),
            (1, 0),
            (0, 3),
        ];
        let run = |stop| {
            let mut calls = 0;
            let result = imports.overlay(&logical, &mut |work, bytes| {
                assert_eq!((work, bytes), costs[calls]);
                calls += 1;
                if calls == stop { Err(calls) } else { Ok(()) }
            });
            assert_eq!(calls, stop.min(costs.len()));
            result
        };
        for stop in 1..=costs.len() {
            assert!(matches!(run(stop), Err(OverlayError::Budget(n)) if n == stop));
            assert!(imports.projection.try_lock().unwrap().is_none());
        }
        let prior = run(usize::MAX).unwrap();
        for stop in 1..=costs.len() {
            assert!(matches!(run(stop), Err(OverlayError::Budget(n)) if n == stop));
        }
        let other = journal(&[b"aa", b"", b"fork"]);
        let mut nested = None;
        let result = imports
            .overlay(&logical, &mut |work, bytes| {
                if (work, bytes) == (0, 0) {
                    assert!(imports.projection.try_lock().is_ok());
                    nested = Some(
                        imports
                            .overlay(&other, &mut |_, _| Ok::<_, ()>(()))
                            .unwrap(),
                    );
                }
                Ok::<_, ()>(())
            })
            .unwrap();
        assert_eq!(nested.unwrap(), journal(&[b"", b"fork"]));
        assert!(std::ptr::eq(state(&prior), state(&result)));
        assert!(matches!(
            imports.overlay(&journal(&[b"bb"]), &mut |_, _| Ok::<_, ()>(())),
            Err(OverlayError::Unsupported(
                "rewritten checked runtime import metadata"
            ))
        ));
    }
}
