//! Registered imported macros over caller-supplied native Syntax.
//!
//! Registration order comes from the caller's checked import replay, never a
//! sorted module inventory. Scoped registrations remain inactive until an
//! explicit activation produces an immutable successor. This bounded embedding
//! door does not install parser descriptions or execute module initializers.
use super::{
    CompiledMacro, MacroContext, MacroExecutionError, MacroInvocation, MacroLimits, MacroResult,
    MacroState, StateBudget, compile, conversion_outcome, inject_state,
};
use crate::imported_ir::{IrExecutionLimits, ReferenceFunction, VerifiedPartition};
use crate::{CheckedOleanModule, Environment};
use fln_core::diag::{ResourceReason, StructuralUnit};
use fln_core::expr::ExprNode;
use fln_core::name::Name;
use fln_core::outcome::{Inconclusive, Outcome, ResourceUsage};
use fln_env::constants::ConstantInfo;
use fln_olean::ir::IrModule;
use fln_olean::region::OpaqueExtensionBlock;
use fln_olean::source_extensions::{DecodeError, DecodeLimits, macros};
use fln_syntax::source::SourceText;
use fln_syntax::tree::Syntax;
use fln_vm::interpreter::{CancellationProbe, ExecutionUsage};
use fln_vm::macro_native::MacroLookup;

mod recursive;
#[cfg(test)]
#[path = "registrations/runtime_lifetime_tests.rs"]
mod runtime_lifetime_tests;
mod templates;
use recursive::{ExpansionWork, RegistryExpansion, add_tree_usage, add_vm_usage};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::{Arc, OnceLock};

/// A checked module and its complete captured extension journal. For a
/// module-system artifact, capture the final private part with its public and
/// server dependencies, rather than concatenating cumulative companion rows.
///
/// The caller supplies the same artifacts it checked. Every selected owner is
/// additionally compared with its exact declaration in `admitted`; a matching
/// display name or ambient declaration alone is insufficient.
pub struct MacroRegistrationModule<'a> {
    pub checked: &'a CheckedOleanModule,
    pub extensions: &'a [OpaqueExtensionBlock],
}

#[derive(Debug, Clone, Copy)]
pub struct MacroRegistryLimits {
    pub max_modules: usize,
    pub max_declarations: usize,
    pub max_macros: usize,
    pub metadata: DecodeLimits,
    pub compilation: IrExecutionLimits,
}

impl Default for MacroRegistryLimits {
    fn default() -> Self {
        Self {
            max_modules: 4096,
            max_declarations: 1 << 20,
            max_macros: 4096,
            metadata: DecodeLimits::default(),
            compilation: IrExecutionLimits::default(),
        }
    }
}

#[derive(Debug)]
pub enum MacroRegistrationError {
    Limit(&'static str),
    DuplicateModule(Name),
    ImportOrder {
        module: Name,
        dependency: Name,
    },
    MissingImport {
        module: Name,
        dependency: Name,
    },
    MissingPrivateJournal(Name),
    Decode {
        module: Name,
        error: DecodeError,
    },
    Owner {
        module: Name,
        declaration: Name,
        reason: &'static str,
    },
    Compile {
        module: Name,
        declaration: Name,
        error: Box<MacroExecutionError>,
    },
}

impl MacroRegistrationError {
    pub fn is_resource(&self) -> bool {
        match self {
            Self::Limit(_) => true,
            Self::Decode { error, .. } => error.is_resource(),
            Self::Compile { error, .. } => {
                matches!(error.as_ref(), MacroExecutionError::Compile(error) if error.is_resource())
            }
            _ => false,
        }
    }
}

impl fmt::Display for MacroRegistrationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Limit(resource) => write!(f, "registered macro preparation exhausted {resource}"),
            Self::DuplicateModule(module) => {
                write!(f, "duplicate macro module {}", module.to_display_string())
            }
            Self::ImportOrder { module, dependency } => write!(
                f,
                "macro module {} precedes dependency {}",
                module.to_display_string(),
                dependency.to_display_string()
            ),
            Self::MissingImport { module, dependency } => write!(
                f,
                "projected macro module {} is missing retained import {}",
                module.to_display_string(),
                dependency.to_display_string()
            ),
            Self::MissingPrivateJournal(module) => write!(
                f,
                "macro module {} requires its complete private journal",
                module.to_display_string()
            ),
            Self::Decode { module, error } => write!(
                f,
                "macro metadata in {}: {error}",
                module.to_display_string()
            ),
            Self::Owner {
                module,
                declaration,
                reason,
            } => write!(
                f,
                "macro owner {} in {}: {reason}",
                declaration.to_display_string(),
                module.to_display_string()
            ),
            Self::Compile {
                module,
                declaration,
                error,
            } => write!(
                f,
                "registered macro {} in {}: {error}",
                declaration.to_display_string(),
                module.to_display_string()
            ),
        }
    }
}

impl std::error::Error for MacroRegistrationError {}

/// Owned, immutable inputs shared by demand-compiled macro closures.
///
/// Construction moves the decoded IR, verified partition and explicit user
/// declarations into shared storage. It neither clones IR bodies nor grants
/// execution authority: each selected closure still passes `compile`.
#[derive(Debug, Clone)]
pub struct MacroCompilationInputs {
    code: Arc<[IrModule]>,
    partition: Arc<VerifiedPartition>,
    user_declarations: Arc<BTreeSet<Name>>,
}

impl MacroCompilationInputs {
    pub fn new(
        code: Vec<IrModule>,
        partition: impl Into<Arc<VerifiedPartition>>,
        user_declarations: BTreeSet<Name>,
    ) -> Self {
        Self {
            code: Arc::from(code),
            partition: partition.into(),
            user_declarations: Arc::new(user_declarations),
        }
    }
}

#[derive(Debug)]
struct MacroCode {
    compiled: OnceLock<CompiledMacro>,
    deferred: Option<(MacroCompilationInputs, IrExecutionLimits)>,
    native: Option<super::native_tactics::NativeTacticMacro>,
    template: Option<Arc<fln_parse::extensions::NotationRule>>,
}

impl MacroCode {
    fn eager(compiled: CompiledMacro) -> Self {
        Self {
            compiled: OnceLock::from(compiled),
            deferred: None,
            native: None,
            template: None,
        }
    }

    fn deferred(inputs: MacroCompilationInputs, limits: IrExecutionLimits) -> Self {
        Self {
            compiled: OnceLock::new(),
            deferred: Some((inputs, limits)),
            native: None,
            template: None,
        }
    }

    fn native(native: super::native_tactics::NativeTacticMacro) -> Self {
        Self {
            compiled: OnceLock::new(),
            deferred: None,
            native: Some(native),
            template: None,
        }
    }

    fn resolve(&self, declaration: &Name) -> Result<&CompiledMacro, MacroExecutionError> {
        if let Some(compiled) = self.compiled.get() {
            return Ok(compiled);
        }
        let (inputs, limits) = self
            .deferred
            .as_ref()
            .expect("uncompiled macro has retained inputs");
        let result = compile(
            &inputs.code,
            declaration,
            &inputs.partition,
            &inputs.user_declarations,
            *limits,
        )?;
        // A concurrent caller may have completed the same immutable closure.
        // Only successes are retained; resource stops remain retryable and
        // no lock is held across macro execution.
        let _ = self.compiled.set(result);
        Ok(self.compiled.get().expect("successful macro compilation"))
    }
}

#[derive(Debug, Clone)]
struct RegisteredMacro {
    module: Name,
    declaration: Name,
    scope: Option<Name>,
    compiled: Arc<MacroCode>,
    no_fallback: bool,
}

type CandidateTable = BTreeMap<Name, Arc<[RegisteredMacro]>>;

/// Prepared global and scoped registrations. Every candidate, including inactive
/// scoped candidates, has passed exact owner validation. Eager preparation also
/// compiles every candidate; deferred preparation compiles a candidate before
/// its first invocation through the same census-authorized imported-IR compiler.
/// Clones share candidate chains and successful compilation cells.
#[derive(Debug, Clone)]
pub struct RegisteredMacros {
    candidates: Arc<CandidateTable>,
    /// The unactivated table, retained so projecting a module world cannot
    /// inherit a caller's lexical `open scoped` state.
    global: Arc<CandidateTable>,
    scoped: Arc<BTreeMap<Name, CandidateTable>>,
    active_scopes: BTreeSet<Name>,
    /// Includes checked modules with no registrations. Their presence still
    /// matters when validating a projected dependency order.
    modules: Arc<BTreeMap<Name, Vec<Name>>>,
    /// Exact checked owners retained for binding an embedding registry to a
    /// later source-checking engine. Scope activation shares this provenance.
    owners: Arc<BTreeMap<Name, (Name, ConstantInfo)>>,
}

fn dispatch_order(table: BTreeMap<Name, Vec<RegisteredMacro>>) -> CandidateTable {
    table
        .into_iter()
        .map(|(kind, mut entries)| {
            entries.reverse();
            (kind, Arc::from(entries))
        })
        .collect()
}

/// Owned invocation state and borrowed inputs for one registered expansion.
///
/// Lookup authority is supplied for this invocation only. Registries and their
/// scoped successors retain no provider; legacy entry points supply `None`.
pub struct MacroDispatchInvocation<'a> {
    pub source: &'a SourceText,
    pub context: &'a MacroContext,
    pub state: MacroState,
    pub lookup: Option<&'a dyn MacroLookup>,
}

struct ExpansionContext<'a> {
    source: &'a SourceText,
    context: &'a MacroContext,
    reference: Option<&'a Syntax>,
    lookup: Option<&'a dyn MacroLookup>,
    cancellation: Option<&'a dyn CancellationProbe>,
}

/// The traversal policies used by term, source, and command expansion.
#[derive(Clone, Copy)]
enum MacroTreeTraversal {
    Full,
    Source,
    CommandRoot,
}

impl RegisteredMacros {
    /// A registry with no imported macro registrations.
    ///
    /// Source-checking sessions can still register their own quoted templates.
    pub fn empty() -> Self {
        let global = Arc::new(BTreeMap::new());
        Self {
            candidates: global.clone(),
            global,
            scoped: Arc::new(BTreeMap::new()),
            active_scopes: BTreeSet::new(),
            modules: Arc::new(BTreeMap::new()),
            owners: Arc::new(BTreeMap::new()),
        }
    }

    /// Prepare a supplied registration subset in actual dependency-first import
    /// order. Dependencies absent from this subset contribute no registrations;
    /// dependencies present in it must precede their consumers. This does not
    /// claim that the supplied subset is the complete environment macro table.
    ///
    /// Entries within a module retain the pin's stored order, with later
    /// registrations tried first. Unknown extension families remain uninterpreted.
    /// Scoped entries are checked and compiled too, but remain inactive until
    /// [`Self::activate_scoped`] is called with their exact namespace.
    pub fn prepare(
        ordered_modules: &[MacroRegistrationModule<'_>],
        admitted: &Environment,
        code: &[IrModule],
        partition: &VerifiedPartition,
        user_declarations: &BTreeSet<Name>,
        limits: MacroRegistryLimits,
    ) -> Result<Self, MacroRegistrationError> {
        Self::prepare_with(ordered_modules, admitted, limits, |module, declaration| {
            if let Some(native) =
                super::native_tactics::NativeTacticMacro::identify(module, declaration, partition)
            {
                return Ok(MacroCode::native(native));
            }
            compile(
                code,
                declaration,
                partition,
                user_declarations,
                limits.compilation,
            )
            .map(MacroCode::eager)
        })
    }

    /// Validate the complete supplied registration table without compiling
    /// unused candidates. Missing or unsupported code is reported only when
    /// its candidate is selected, and stops the chain rather than falling back.
    /// Inactive scoped owners and all metadata still undergo the same checks
    /// and consume the same registration limits as eager preparation.
    pub fn prepare_deferred(
        ordered_modules: &[MacroRegistrationModule<'_>],
        admitted: &Environment,
        inputs: MacroCompilationInputs,
        limits: MacroRegistryLimits,
    ) -> Result<Self, MacroRegistrationError> {
        Self::prepare_with(ordered_modules, admitted, limits, |module, declaration| {
            match super::native_tactics::NativeTacticMacro::identify(
                module,
                declaration,
                &inputs.partition,
            ) {
                Some(native) => Ok(MacroCode::native(native)),
                None => Ok(MacroCode::deferred(inputs.clone(), limits.compilation)),
            }
        })
    }

    fn prepare_with(
        ordered_modules: &[MacroRegistrationModule<'_>],
        admitted: &Environment,
        limits: MacroRegistryLimits,
        mut prepare: impl FnMut(&Name, &Name) -> Result<MacroCode, MacroExecutionError>,
    ) -> Result<Self, MacroRegistrationError> {
        if ordered_modules.len() > limits.max_modules {
            return Err(MacroRegistrationError::Limit("modules"));
        }
        let mut positions = BTreeMap::new();
        let mut declaration_count = 0usize;
        for (index, input) in ordered_modules.iter().enumerate() {
            let checked = input.checked;
            if positions.insert(&checked.name, index).is_some() {
                return Err(MacroRegistrationError::DuplicateModule(
                    checked.name.clone(),
                ));
            }
            declaration_count = declaration_count
                .checked_add(checked.decoded.constants.len())
                .filter(|count| *count <= limits.max_declarations)
                .ok_or(MacroRegistrationError::Limit("owner declarations"))?;
            if checked.decoded.module.is_module && !checked.decoded.companion_parts_loaded {
                return Err(MacroRegistrationError::MissingPrivateJournal(
                    checked.name.clone(),
                ));
            }
        }
        for (index, input) in ordered_modules.iter().enumerate() {
            for dependency in &input.checked.decoded.module.imports {
                if positions
                    .get(&dependency.module)
                    .is_some_and(|position| *position >= index)
                {
                    return Err(MacroRegistrationError::ImportOrder {
                        module: input.checked.name.clone(),
                        dependency: dependency.module.clone(),
                    });
                }
            }
        }
        let mut decoder = macros::Decoder::new(limits.metadata);
        let mut candidates: BTreeMap<Name, Vec<RegisteredMacro>> = BTreeMap::new();
        let mut scoped: BTreeMap<Name, BTreeMap<Name, Vec<RegisteredMacro>>> = BTreeMap::new();
        let mut compiled: BTreeMap<Name, (Name, ConstantInfo, Arc<MacroCode>)> = BTreeMap::new();
        for input in ordered_modules {
            let module = &input.checked.name;
            let rows = decoder.decode(input.extensions).map_err(|error| {
                MacroRegistrationError::Decode {
                    module: module.clone(),
                    error,
                }
            })?;
            let no_fallback = decoder
                .decode_no_fallback(input.extensions)
                .map_err(|error| MacroRegistrationError::Decode {
                    module: module.clone(),
                    error,
                })?;
            let mut owners = BTreeMap::new();
            for declaration in &input.checked.decoded.constants {
                if owners.insert(declaration.name(), declaration).is_some() {
                    return Err(MacroRegistrationError::Owner {
                        module: module.clone(),
                        declaration: declaration.name().clone(),
                        reason: "checked module repeats a declaration owner",
                    });
                }
            }
            for tagged in &no_fallback {
                let owner = owners
                    .get(tagged)
                    .ok_or_else(|| MacroRegistrationError::Owner {
                        module: module.clone(),
                        declaration: tagged.clone(),
                        reason: "no_fallback tag is not owned by this checked module",
                    })?;
                if admitted.find(tagged) != Some(*owner) {
                    return Err(MacroRegistrationError::Owner {
                        module: module.clone(),
                        declaration: tagged.clone(),
                        reason: "no_fallback owner differs from checked declaration",
                    });
                }
            }
            for row in rows {
                let error = |reason| MacroRegistrationError::Owner {
                    module: module.clone(),
                    declaration: row.declaration.clone(),
                    reason,
                };
                let owner = owners
                    .get(&row.declaration)
                    .ok_or_else(|| error("registration is not owned by this checked module"))?;
                if admitted.find(&row.declaration) != Some(*owner) {
                    return Err(error(
                        "active admitted declaration differs from checked owner",
                    ));
                }
                if !matches!(owner, ConstantInfo::Defn(_) | ConstantInfo::Opaque(_))
                    || !matches!(owner.constant_val().type_.node(), ExprNode::Const { name, levels }
                        if *name == Name::from_components(["Lean", "Macro"]) && levels.is_empty())
                {
                    return Err(error(
                        "registered owner is not an executable declaration of exact type Lean.Macro",
                    ));
                }
                let callable =
                    if let Some((previous_module, _, callable)) = compiled.get(&row.declaration) {
                        if previous_module != module {
                            return Err(error("registration has multiple checked module owners"));
                        }
                        Arc::clone(callable)
                    } else {
                        if compiled.len() >= limits.max_macros {
                            return Err(MacroRegistrationError::Limit("compiled macros"));
                        }
                        let callable =
                            Arc::new(prepare(module, &row.declaration).map_err(|error| {
                                MacroRegistrationError::Compile {
                                    module: module.clone(),
                                    declaration: row.declaration.clone(),
                                    error: Box::new(error),
                                }
                            })?);
                        compiled.insert(
                            row.declaration.clone(),
                            (module.clone(), (**owner).clone(), Arc::clone(&callable)),
                        );
                        callable
                    };
                let table = match &row.scope {
                    Some(namespace) => scoped.entry(namespace.clone()).or_default(),
                    None => &mut candidates,
                };
                let chain = table.entry(row.key).or_default();
                chain
                    .try_reserve(1)
                    .map_err(|_| MacroRegistrationError::Limit("candidate allocation"))?;
                chain.push(RegisteredMacro {
                    module: module.clone(),
                    no_fallback: no_fallback.contains(&row.declaration),
                    declaration: row.declaration,
                    scope: row.scope,
                    compiled: callable,
                });
            }
        }
        let global = Arc::new(dispatch_order(candidates));
        Ok(Self {
            candidates: Arc::clone(&global),
            global,
            scoped: Arc::new(
                scoped
                    .into_iter()
                    .map(|(namespace, entries)| (namespace, dispatch_order(entries)))
                    .collect(),
            ),
            active_scopes: BTreeSet::new(),
            modules: Arc::new(
                ordered_modules
                    .iter()
                    .map(|input| {
                        (
                            input.checked.name.clone(),
                            input
                                .checked
                                .decoded
                                .module
                                .imports
                                .iter()
                                .map(|import| import.module.clone())
                                .collect(),
                        )
                    })
                    .collect(),
            ),
            owners: Arc::new(
                compiled
                    .into_iter()
                    .map(|(declaration, (module, owner, _))| (declaration, (module, owner)))
                    .collect(),
            ),
        })
    }

    /// Select a checked source module's actual external import world. A graph's
    /// union may have a different import order, so filtering its candidate
    /// chains alone is insufficient. Restore global registrations, order each
    /// chain by the requested postorder, and preserve every within-module tie.
    /// All scoped registrations remain validated but start inactive.
    pub(crate) fn project_imports(
        &self,
        ordered_modules: &[Name],
    ) -> Result<Self, MacroRegistrationError> {
        if ordered_modules.len() > self.modules.len() {
            return Err(MacroRegistrationError::Limit("projected modules"));
        }
        let mut positions = BTreeMap::new();
        for (index, module) in ordered_modules.iter().enumerate() {
            if !self.modules.contains_key(module) {
                return Err(MacroRegistrationError::Owner {
                    module: module.clone(),
                    declaration: Name::anonymous(),
                    reason: "projected module has no retained macro journal",
                });
            }
            if positions.insert(module, index).is_some() {
                return Err(MacroRegistrationError::DuplicateModule(module.clone()));
            }
        }
        for (module, &index) in &positions {
            for dependency in &self.modules[*module] {
                if self.modules.contains_key(dependency) && !positions.contains_key(dependency) {
                    return Err(MacroRegistrationError::MissingImport {
                        module: (*module).clone(),
                        dependency: dependency.clone(),
                    });
                }
                if positions
                    .get(dependency)
                    .is_some_and(|&position| position >= index)
                {
                    return Err(MacroRegistrationError::ImportOrder {
                        module: (*module).clone(),
                        dependency: dependency.clone(),
                    });
                }
            }
        }
        let project = |table: &CandidateTable| -> Result<CandidateTable, MacroRegistrationError> {
            let mut selected = CandidateTable::new();
            for (kind, chain) in table {
                let mut ordered = Vec::new();
                ordered
                    .try_reserve(chain.len())
                    .map_err(|_| MacroRegistrationError::Limit("projected candidate allocation"))?;
                for (ordinal, candidate) in chain.iter().enumerate() {
                    if let Some(&position) = positions.get(&candidate.module) {
                        ordered.push((std::cmp::Reverse(position), ordinal, candidate));
                    }
                }
                if ordered.is_empty() {
                    continue;
                }
                // The ordinal makes the sort key unique and preserves the pin's
                // original entry order without an allocating stable sort.
                ordered.sort_unstable_by_key(|(module, ordinal, _)| (*module, *ordinal));
                let mut candidates = Vec::new();
                candidates
                    .try_reserve_exact(ordered.len())
                    .map_err(|_| MacroRegistrationError::Limit("projected candidate allocation"))?;
                candidates.extend(
                    ordered
                        .into_iter()
                        .map(|(_, _, candidate)| candidate.clone()),
                );
                selected.insert(kind.clone(), Arc::from(candidates));
            }
            Ok(selected)
        };
        let global = Arc::new(project(&self.global)?);
        let mut scoped = BTreeMap::new();
        for (namespace, table) in self.scoped.iter() {
            let table = project(table)?;
            if !table.is_empty() {
                scoped.insert(namespace.clone(), table);
            }
        }
        Ok(Self {
            candidates: Arc::clone(&global),
            global,
            scoped: Arc::new(scoped),
            active_scopes: BTreeSet::new(),
            modules: Arc::new(
                ordered_modules
                    .iter()
                    .map(|module| (module.clone(), self.modules[module].clone()))
                    .collect(),
            ),
            owners: Arc::new(
                self.owners
                    .iter()
                    .filter(|(_, (module, _))| positions.contains_key(module))
                    .map(|(declaration, owner)| (declaration.clone(), owner.clone()))
                    .collect(),
            ),
        })
    }

    /// A prepared registry is not transferable authority. An Engine source
    /// invocation must still have imported each owner module and retain its
    /// exact checked executable declaration, including inactive registrations.
    /// Public interfaces may hide the body; the existing runtime receipt binds
    /// their unchanged declarations to the complete checked implementation.
    pub(crate) fn validate_source_engine(
        &self,
        engine: &crate::Engine,
    ) -> Result<(), MacroRegistrationError> {
        struct ValidatedEngineCache {
            owners: std::sync::Weak<BTreeMap<Name, (Name, ConstantInfo)>>,
            imported_modules: std::sync::Weak<BTreeSet<Name>>,
            checked_runtime_imports:
                Option<std::sync::Weak<crate::runtime_imports::CheckedRuntimeImports>>,
            env: Environment,
        }
        thread_local! {
            static VALIDATED_MACRO_ENGINE: std::cell::RefCell<Option<ValidatedEngineCache>> =
                const { std::cell::RefCell::new(None) };
        }

        if self.owners.is_empty() {
            return Ok(());
        }

        let check_one = |declaration: &Name,
                         module: &Name,
                         owner: &ConstantInfo|
         -> Result<(), MacroRegistrationError> {
            let reason = if !engine.imported_modules().contains(module) {
                Some("macro module is not an admitted import of the source engine")
            } else {
                match engine.execution_dependency(declaration) {
                    Ok(Some(actual)) if std::ptr::eq(actual, owner) || actual == owner => None,
                    Ok(_) => Some("source engine declaration differs from the checked macro owner"),
                    Err(_) => Some("source macro implementation differs from its checked imports"),
                }
            };
            if let Some(reason) = reason {
                return Err(MacroRegistrationError::Owner {
                    module: module.clone(),
                    declaration: declaration.clone(),
                    reason,
                });
            }
            Ok(())
        };

        // Fast path: if this exact `owners` table was already validated against an
        // ancestor engine with the exact same `imported_modules` and
        // `checked_runtime_imports` receipt, every declaration present in `cached.env`
        // is guaranteed identical in `engine.environment()`. Only newly added local
        // declarations (if any) can collide with a hidden private macro owner, so
        // checking `constants_added_since(&cached.env)` against `self.owners` is
        // mathematically identical to re-validating every owner.
        let cached_base = VALIDATED_MACRO_ENGINE.with(|cell| {
            let borrow = cell.borrow();
            let cached = borrow.as_ref()?;
            let owners_alive = cached.owners.upgrade()?;
            if !Arc::ptr_eq(&owners_alive, &self.owners) {
                return None;
            }
            let modules_alive = cached.imported_modules.upgrade()?;
            if !Arc::ptr_eq(&modules_alive, &engine.imported_modules) {
                return None;
            }
            let runtime_matches = match (
                &cached.checked_runtime_imports,
                &engine.checked_runtime_imports,
            ) {
                (None, None) => true,
                (Some(prev_weak), Some(cur)) => prev_weak
                    .upgrade()
                    .is_some_and(|prev| Arc::ptr_eq(&prev, cur)),
                _ => false,
            };
            if !runtime_matches
                || !engine
                    .environment()
                    .is_declaration_extension_of(&cached.env)
            {
                return None;
            }
            Some(cached.env.clone())
        });

        if let Some(prev_env) = cached_base {
            if engine.environment().has_same_declarations(&prev_env) {
                return Ok(());
            }
            for (new_name, _) in engine.environment().constants_added_since(&prev_env) {
                if let Some((module, owner)) = self.owners.get(new_name) {
                    check_one(new_name, module, owner)?;
                }
            }
            VALIDATED_MACRO_ENGINE.with(|cell| {
                if let Some(cached) = cell.borrow_mut().as_mut() {
                    cached.env = engine.environment().clone();
                }
            });
            return Ok(());
        }

        for (declaration, (module, owner)) in self.owners.iter() {
            check_one(declaration, module, owner)?;
        }

        VALIDATED_MACRO_ENGINE.with(|cell| {
            *cell.borrow_mut() = Some(ValidatedEngineCache {
                owners: Arc::downgrade(&self.owners),
                imported_modules: Arc::downgrade(&engine.imported_modules),
                checked_runtime_imports: engine
                    .checked_runtime_imports
                    .as_ref()
                    .map(Arc::downgrade),
                env: engine.environment().clone(),
            });
        });
        Ok(())
    }

    /// Activate exactly one namespace in an immutable successor, following
    /// `ScopedEnvExtension.activateScoped` at the pin. Later activations take
    /// precedence over earlier ones; each namespace retains its reverse import
    /// and entry order. Reopening an active namespace does not reorder it.
    ///
    /// Retain the original registry to leave a lexical scope or roll back an
    /// alternative. Neither a successful activation nor an allocation refusal
    /// changes it. Unknown namespaces are no-ops: this prepared registry cannot
    /// acquire additional registrations after activation.
    pub fn activate_scoped(&self, namespace: &Name) -> Result<Self, MacroRegistrationError> {
        if self.active_scopes.contains(namespace) {
            return Ok(self.clone());
        }
        let Some(entries) = self.scoped.get(namespace) else {
            return Ok(self.clone());
        };
        let mut candidates = self.candidates.as_ref().clone();
        for (kind, additions) in entries {
            let previous = self.candidates.get(kind);
            let count = additions
                .len()
                .checked_add(previous.map_or(0, |chain| chain.len()))
                .ok_or(MacroRegistrationError::Limit("scoped candidates"))?;
            let mut chain = Vec::new();
            chain
                .try_reserve_exact(count)
                .map_err(|_| MacroRegistrationError::Limit("scoped candidate allocation"))?;
            chain.extend(additions.iter().cloned());
            if let Some(previous) = previous {
                chain.extend(previous.iter().cloned());
            }
            candidates.insert(kind.clone(), Arc::from(chain));
        }
        let mut active_scopes = self.active_scopes.clone();
        active_scopes.insert(namespace.clone());
        Ok(Self {
            candidates: Arc::new(candidates),
            global: Arc::clone(&self.global),
            scoped: Arc::clone(&self.scoped),
            active_scopes,
            modules: Arc::clone(&self.modules),
            owners: Arc::clone(&self.owners),
        })
    }

    /// Registered declarations in the exact order this syntax kind will try.
    pub fn declarations(&self, kind: &Name) -> impl Iterator<Item = &Name> {
        self.candidates
            .get(kind)
            .into_iter()
            .flat_map(|chain| chain.iter())
            .map(|entry| &entry.declaration)
    }

    /// Namespaces with scoped registrations, including ones with no public
    /// declaration of their own. Source drivers use these exact anchors for
    /// lexical name resolution; observing a namespace does not activate it.
    pub fn scoped_namespaces(&self) -> impl Iterator<Item = &Name> {
        self.scoped.keys()
    }

    /// Expand one root, without recursively expanding its children or result.
    /// Every attempt gets a fresh scope; unsupported syntax retains the returned
    /// state and tries the next registration. A diagnostic stops the chain.
    ///
    /// `max_steps` is one cumulative allowance across candidates. Stack and
    /// arithmetic-result ceilings remain per invocation. Incomplete execution
    /// publishes no syntax or successor state, and never falls back to an older
    /// registration. All state is invocation-local, so the registry is reusable.
    pub fn expand_root(
        &self,
        input: &Syntax,
        source: &SourceText,
        context: &MacroContext,
        state: MacroState,
        limits: MacroDispatchLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> MacroDispatch {
        self.expand_root_with_context(
            input,
            MacroDispatchInvocation {
                source,
                context,
                state,
                lookup: None,
            },
            limits,
            cancellation,
        )
    }

    /// Expand one root with optional invocation-local native lookup authority.
    /// The same provider is available to every candidate in the chain; state
    /// and the cumulative work allowance follow the ordinary dispatch rules.
    pub fn expand_root_with_context(
        &self,
        input: &Syntax,
        invocation: MacroDispatchInvocation<'_>,
        limits: MacroDispatchLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> MacroDispatch {
        let MacroDispatchInvocation {
            source,
            context,
            state,
            lookup,
        } = invocation;
        let mut report = MacroDispatch::empty();
        let mut work = ExpansionWork::new(MacroTreeLimits {
            dispatch: limits,
            max_visits: u64::MAX,
            generation: limits.execution.syntax,
        });
        report.outcome = self.expand(
            input,
            ExpansionContext {
                source,
                context,
                reference: None,
                lookup,
                cancellation,
            },
            state,
            &mut report,
            &mut work,
            None,
        );
        report
    }

    pub(crate) fn tactic_candidate_no_fallback(&self, kind: &Name, index: usize) -> Option<bool> {
        self.candidates
            .get(kind)?
            .get(index)
            .map(|candidate| candidate.no_fallback)
    }

    /// A tactic evaluator must interleave one macro with elaborating its
    /// expansion before trying the next. Selecting a candidate here retains
    /// this complete registry for nested MacroM.expandMacro? callbacks.
    /// A selected candidate uses evalTactic's already fresh reader scope;
    /// ordinary term dispatch continues allocating one scope per candidate.
    pub(crate) fn expand_runtime_root(
        &self,
        input: &Syntax,
        invocation: MacroDispatchInvocation<'_>,
        limits: MacroTreeLimits,
        candidate: Option<usize>,
    ) -> (MacroDispatch, MacroTreeUsage) {
        let MacroDispatchInvocation {
            source,
            context,
            state,
            lookup,
        } = invocation;
        let mut report = MacroDispatch::empty();
        let mut work = ExpansionWork::new(limits);
        work.usage.visits = 1;
        report.outcome = if limits.max_visits == 0 {
            stopped("runtime macro syntax visits", 0, 1)
        } else {
            self.expand(
                input,
                ExpansionContext {
                    source,
                    context,
                    reference: None,
                    lookup,
                    cancellation: None,
                },
                state,
                &mut report,
                &mut work,
                candidate,
            )
        };
        (report, work.usage)
    }

    /// The pin's default `Init.Meta.Defs.expandMacros` traversal: expand a node
    /// at its root first, revisit a successful result, otherwise visit children
    /// left to right. Leaves and `Lean.Parser.Term.byTactic` are left alone.
    /// Tactic alternatives require the tactic evaluator's backtracking semantics.
    ///
    /// This expands only this registry's supplied registration subset. It does
    /// not install parsers or claim that every macro in an environment is known.
    /// Attempts and VM steps are shared across the whole tree. Recursion depth
    /// comes from `context`; `max_visits` additionally bounds repeated results
    /// and macro-free trees. Stops publish neither a partial tree nor state.
    /// `generation` bounds the sum of converted macro results, including results
    /// later discarded, so expanding wide sibling trees cannot retain an
    /// unbounded collection of individually bounded results.
    pub fn expand_tree(
        &self,
        input: &Syntax,
        source: &SourceText,
        context: &MacroContext,
        state: MacroState,
        limits: MacroTreeLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> MacroTreeDispatch {
        self.expand_tree_with_context(
            input,
            MacroDispatchInvocation {
                source,
                context,
                state,
                lookup: None,
            },
            limits,
            cancellation,
        )
    }

    /// Expand a complete tree using one explicit native lookup snapshot.
    /// Authority follows every candidate and revisited result without being
    /// installed in the registry or copied into a Syntax or Macro.Context value.
    pub fn expand_tree_with_context(
        &self,
        input: &Syntax,
        invocation: MacroDispatchInvocation<'_>,
        limits: MacroTreeLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> MacroTreeDispatch {
        self.expand_tree_mode(
            input,
            invocation,
            limits,
            cancellation,
            MacroTreeTraversal::Full,
        )
    }

    /// Source commands contain literal data as well as terms: universe levels,
    /// projection indices and quoted names must reach their native consumers
    /// unchanged. Parser choices also remain whole: their macro diagnostics
    /// belong to separate elaboration trials, not to this command-wide pass.
    /// The owned elaborator provider expands deferred nodes only when their
    /// term or literal-pattern consumers actually visit them.
    pub(crate) fn expand_source_tree_with_context(
        &self,
        input: &Syntax,
        invocation: MacroDispatchInvocation<'_>,
        limits: MacroTreeLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> MacroTreeDispatch {
        self.expand_tree_mode(
            input,
            invocation,
            limits,
            cancellation,
            MacroTreeTraversal::Source,
        )
    }

    /// Expand command-root macros iteratively (`Command.lean:507-565`) without
    /// descending into the resulting declaration's children, so Stage 2
    /// declaration hygiene (`withInitQuotContext` over declaration names) runs
    /// before term/body macros inside the declaration expand.
    pub(crate) fn expand_command_root_with_context(
        &self,
        input: &Syntax,
        invocation: MacroDispatchInvocation<'_>,
        limits: MacroTreeLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> MacroTreeDispatch {
        self.expand_tree_mode(
            input,
            invocation,
            limits,
            cancellation,
            MacroTreeTraversal::CommandRoot,
        )
    }

    fn expand_tree_mode(
        &self,
        input: &Syntax,
        invocation: MacroDispatchInvocation<'_>,
        limits: MacroTreeLimits,
        cancellation: Option<&dyn CancellationProbe>,
        traversal: MacroTreeTraversal,
    ) -> MacroTreeDispatch {
        let MacroDispatchInvocation {
            source,
            context,
            state,
            lookup,
        } = invocation;
        let mut report = MacroDispatch::empty();
        let mut work = ExpansionWork::new(limits);
        let outcome = self.expand_tree_impl(
            input,
            ExpansionContext {
                source,
                context,
                reference: None,
                lookup,
                cancellation,
            },
            state,
            &mut report,
            &mut work,
            traversal,
        );
        MacroTreeDispatch {
            outcome,
            attempts: report.attempts,
            completed_vm_usage: report.completed_vm_usage,
            usage: work.usage,
        }
    }

    fn expand_tree_impl(
        &self,
        input: &Syntax,
        invocation: ExpansionContext<'_>,
        mut state: MacroState,
        report: &mut MacroDispatch,
        work: &mut ExpansionWork,
        traversal: MacroTreeTraversal,
    ) -> Outcome<Result<MacroTreeResult, MacroExecutionError>> {
        let ExpansionContext {
            source,
            context,
            reference,
            lookup,
            cancellation,
        } = invocation;
        let limits = work.limits;
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Outcome::Inconclusive(Inconclusive::cancelled("before macro tree conversion"));
        }
        // Validate and bound the complete input before cloning it, including a
        // macro-free tree. A root-only invocation would never inspect its leaves.
        if let Err(error) = super::syntax::inject(input, source, limits.dispatch.execution.syntax) {
            return conversion_outcome(error).map_complete(|result| {
                result.map(|_| unreachable!("failed input conversion cannot produce a tree"))
            });
        }
        enum Task {
            Visit(Syntax, u64),
            Finish(Syntax, usize),
        }
        let mut tasks = vec![Task::Visit(input.clone(), context.current_recursion_depth)];
        let mut built = Vec::new();
        let tactic = Name::from_components(["Lean", "Parser", "Term", "byTactic"]);
        let choice = Name::from_components(["choice"]);
        while let Some(task) = tasks.pop() {
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Outcome::Inconclusive(Inconclusive::cancelled("macro tree traversal"));
            }
            match task {
                Task::Finish(mut parent, start) => {
                    let Syntax::Node { args, .. } = &mut parent else {
                        unreachable!("only nodes have a finish task")
                    };
                    *args = built.split_off(start);
                    built.push(parent);
                }
                Task::Visit(mut syntax, depth) => {
                    if work.usage.visits >= limits.max_visits {
                        return stopped(
                            "macro tree visits",
                            limits.max_visits,
                            work.usage.visits.saturating_add(1),
                        );
                    }
                    work.usage.visits += 1;
                    let Some(kind) = syntax.kind() else {
                        built.push(syntax);
                        continue;
                    };
                    if *kind == tactic
                        || (matches!(traversal, MacroTreeTraversal::Source) && *kind == choice)
                        || (!matches!(traversal, MacroTreeTraversal::Full)
                            && fln_parse::extensions::is_atomic_macro_kind(kind))
                    {
                        built.push(syntax);
                        continue;
                    }
                    let mut current = context.clone();
                    current.current_recursion_depth = depth;
                    match self.expand(
                        &syntax,
                        ExpansionContext {
                            source,
                            context: &current,
                            reference,
                            lookup,
                            cancellation,
                        },
                        state,
                        report,
                        work,
                        None,
                    ) {
                        Outcome::Complete(Ok(RegisteredExpansion::Expanded {
                            syntax: next,
                            state: successor,
                            ..
                        })) => {
                            state = successor;
                            tasks.push(Task::Visit(next, depth));
                            continue;
                        }
                        Outcome::Complete(Ok(RegisteredExpansion::Unsupported {
                            state: successor,
                        })) => {
                            state = successor;
                            if matches!(traversal, MacroTreeTraversal::CommandRoot) {
                                built.push(syntax);
                                continue;
                            }
                        }
                        Outcome::Complete(Ok(RegisteredExpansion::Error {
                            module,
                            declaration,
                            reference,
                            message,
                            state,
                        })) => {
                            return Outcome::Complete(Ok(MacroTreeResult::Error {
                                module,
                                declaration,
                                reference,
                                message,
                                state,
                            }));
                        }
                        Outcome::Complete(Err(error)) => return Outcome::Complete(Err(error)),
                        Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
                        Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
                    }
                    if depth >= context.max_recursion_depth {
                        return Outcome::Inconclusive(
                            Inconclusive::resource(ResourceUsage {
                                reason: ResourceReason::RecursionDepth {
                                    limit: context.max_recursion_depth,
                                },
                                allowed: context.max_recursion_depth,
                                observed: depth.saturating_add(1),
                            })
                            .with_progress("macro tree children"),
                        );
                    }
                    let Syntax::Node { args, .. } = &mut syntax else {
                        unreachable!("Syntax::kind is present only on nodes")
                    };
                    if tasks.try_reserve(args.len().saturating_add(1)).is_err()
                        || built.try_reserve(args.len().saturating_add(1)).is_err()
                    {
                        return Outcome::Inconclusive(Inconclusive::dependency_unavailable(
                            "host allocation for macro tree traversal",
                        ));
                    }
                    let children = std::mem::take(args);
                    tasks.push(Task::Finish(syntax, built.len()));
                    tasks.extend(
                        children
                            .into_iter()
                            .rev()
                            .map(|child| Task::Visit(child, depth + 1)),
                    );
                }
            }
        }
        let syntax = built.pop().expect("one completed root");
        // Individual VM results are bounded already, but siblings together can
        // exceed that ceiling. Validate the assembled result before publishing.
        if let Err(error) = super::syntax::inject(&syntax, source, limits.dispatch.execution.syntax)
        {
            return conversion_outcome(error).map_complete(|result| {
                result.map(|_| unreachable!("failed output conversion cannot produce a tree"))
            });
        }
        Outcome::Complete(Ok(MacroTreeResult::Expanded { syntax, state }))
    }

    fn expand(
        &self,
        input: &Syntax,
        invocation: ExpansionContext<'_>,
        mut state: MacroState,
        report: &mut MacroDispatch,
        work: &mut ExpansionWork,
        selected: Option<usize>,
    ) -> Outcome<Result<RegisteredExpansion, MacroExecutionError>> {
        let ExpansionContext {
            source,
            context,
            reference,
            lookup,
            cancellation,
        } = invocation;
        let limits = work.limits.dispatch;
        let kind = match input {
            Syntax::Node { kind, .. } => kind.clone(),
            Syntax::Ident { .. } => Name::from_components(["ident"]),
            Syntax::Missing => Name::from_components(["missing"]),
            Syntax::Atom { val, .. } => {
                let allowed = limits.execution.syntax.max_bytes as u64;
                if val.len() as u64 > allowed {
                    return Outcome::Inconclusive(
                        Inconclusive::resource(ResourceUsage {
                            reason: ResourceReason::Memory {
                                limit_bytes: allowed,
                            },
                            allowed,
                            observed: val.len() as u64,
                        })
                        .with_progress("registered macro atom kind"),
                    );
                }
                Name::str(Name::anonymous(), val)
            }
        };
        for (_, candidate) in self
            .candidates
            .get(&kind)
            .into_iter()
            .flat_map(|chain| chain.iter())
            .enumerate()
            .filter(|(index, _)| selected.is_none_or(|selected| selected == *index))
        {
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Outcome::Inconclusive(Inconclusive::cancelled(
                    "registered macro before candidate",
                ));
            }
            if report.attempts.len() as u64 >= limits.max_attempts {
                return stopped(
                    "registered macro attempts",
                    limits.max_attempts,
                    (report.attempts.len() as u64).saturating_add(1),
                );
            }
            if report.attempts.try_reserve(1).is_err() {
                return Outcome::Inconclusive(Inconclusive::dependency_unavailable(
                    "host allocation for macro attempts",
                ));
            }
            let mut current = context.clone();
            if selected.is_none() {
                let fresh_scope = state.macro_scope;
                let Some(next_scope) = fresh_scope.checked_add(1) else {
                    return stopped("registered macro scope counter", u64::MAX - 1, u64::MAX);
                };
                state.macro_scope = next_scope;
                current.current_macro_scope = fresh_scope;
            }
            let mut execution = limits.execution;
            execution.vm.max_steps -= report.completed_vm_usage.steps;
            // Reserve the outer attempt before re-entry so observations retain
            // invocation order, even when a nested macro fails or is cancelled.
            let attempt = report.attempts.len();
            report.attempts.push(MacroAttempt {
                module: candidate.module.clone(),
                declaration: candidate.declaration.clone(),
                vm_usage: None,
                reference_functions: Vec::new(),
                native_functions: Vec::new(),
            });
            let callback = RegistryExpansion::new(
                self,
                source,
                lookup,
                work.remaining(report.attempts.len()),
                work.callback_depth,
                work.conversions.clone(),
            );
            let invocation = MacroInvocation {
                source,
                context: &current,
                state: &state,
                lookup,
            };
            let result = if let Some(template) = &candidate.compiled.template {
                templates::execute(
                    template,
                    input,
                    invocation,
                    execution,
                    cancellation,
                    reference,
                )
            } else if let Some(native) = candidate.compiled.native {
                // Native toolchain macros occupy their actual registration
                // position. A failed expanded tactic may still reach a later
                // user candidate, while recursive Macro.expandMacro? observes
                // this same immutable registry and native expansion shape.
                native.execute(input, invocation, execution, cancellation, reference)
            } else {
                let uncompiled = candidate.compiled.compiled.get().is_none();
                let resolved = candidate.compiled.resolve(&candidate.declaration);
                if uncompiled && cancellation.is_some_and(CancellationProbe::is_cancelled) {
                    return Outcome::Inconclusive(Inconclusive::cancelled(
                        "registered macro after compilation",
                    ));
                }
                let compiled = match resolved {
                    Ok(compiled) => compiled,
                    Err(MacroExecutionError::Compile(error)) if error.is_resource() => {
                        // The compiler's limit errors do not expose consumption
                        // counters. Preserve the dependency's non-answer without
                        // inventing usage or converting it to a callback refusal.
                        return Outcome::Inconclusive(Inconclusive::dependency_unavailable(
                            format!("imported macro compilation resource stop: {error}"),
                        ));
                    }
                    Err(error) => return Outcome::Complete(Err(error)),
                };
                compiled.execute_with_methods(
                    input,
                    invocation,
                    execution,
                    cancellation,
                    Some(&callback),
                    reference,
                )
            };
            let nested = callback.into_progress();
            add_tree_usage(&mut work.usage, nested.tree_usage);
            if let Some(usage) = result.vm_usage {
                // The VM already charged the callbacks to this terminal run.
                add_vm_usage(&mut report.completed_vm_usage, usage);
            } else {
                // A nonterminal outer run has no complete usage record, but
                // successful nested VM calls remain real completed work.
                add_vm_usage(&mut report.completed_vm_usage, nested.vm_usage);
            }
            report.attempts[attempt].vm_usage = result.vm_usage;
            report.attempts[attempt].reference_functions = result.reference_functions;
            report.attempts[attempt].native_functions = result.native_functions;
            if report.attempts.try_reserve(nested.attempts.len()).is_err() {
                return Outcome::Inconclusive(Inconclusive::dependency_unavailable(
                    "host allocation for recursive macro attempt observations",
                ));
            }
            report.attempts.extend(nested.attempts);
            match result.outcome {
                Outcome::Complete(Ok(MacroResult::Unsupported { state: next })) => state = next,
                Outcome::Complete(Ok(MacroResult::Expanded {
                    syntax,
                    state: mut next,
                })) => {
                    if let Err(error) = work.generated(&syntax, source) {
                        return conversion_outcome(error).map_complete(|result| {
                            result
                                .map(|_| unreachable!("failed generated conversion cannot expand"))
                        });
                    }
                    if candidate.compiled.template.is_none()
                        && next.expanded_macro_declarations.try_reserve(1).is_err()
                    {
                        return Outcome::Inconclusive(Inconclusive::dependency_unavailable(
                            "host allocation for expanded macro declarations",
                        ));
                    }
                    if candidate.compiled.template.is_none() {
                        next.expanded_macro_declarations
                            .insert(0, candidate.declaration.clone());
                    }
                    if let Err(error) =
                        inject_state(&next, &mut StateBudget::new(limits.execution.syntax))
                    {
                        return conversion_outcome(error).map_complete(|result| {
                            result.map(|_| unreachable!("conversion failure cannot expand syntax"))
                        });
                    }
                    return Outcome::Complete(Ok(RegisteredExpansion::Expanded {
                        module: candidate.module.clone(),
                        declaration: candidate.declaration.clone(),
                        syntax,
                        state: next,
                    }));
                }
                Outcome::Complete(Ok(MacroResult::Error {
                    reference,
                    message,
                    state,
                })) => {
                    return Outcome::Complete(Ok(RegisteredExpansion::Error {
                        module: candidate.module.clone(),
                        declaration: candidate.declaration.clone(),
                        reference,
                        message,
                        state,
                    }));
                }
                Outcome::Complete(Err(error)) => return Outcome::Complete(Err(error)),
                Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
                Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
            }
        }
        Outcome::Complete(Ok(RegisteredExpansion::Unsupported { state }))
    }
}

#[derive(Debug, Clone, Copy)]
pub struct MacroDispatchLimits {
    pub max_attempts: u64,
    /// Per-invocation VM/conversion limits. The syntax allowance additionally
    /// bounds cumulative callback projection and reinjection work across this
    /// entire root/tree dispatch, including queries with no matching macro.
    pub execution: MacroLimits,
}

#[derive(Debug, Clone, Copy)]
pub struct MacroTreeLimits {
    pub dispatch: MacroDispatchLimits,
    pub max_visits: u64,
    pub generation: super::SyntaxLimits,
}

impl Default for MacroTreeLimits {
    fn default() -> Self {
        Self {
            dispatch: MacroDispatchLimits::default(),
            max_visits: 1_000_000,
            generation: super::SyntaxLimits::default(),
        }
    }
}

/// Work charged by the complete traversal, including intermediate expansion
/// results that are revisited or discarded. The counters survive typed stops
/// so callers can account for completed work without inspecting a partial tree.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct MacroTreeUsage {
    /// Visited syntax nodes and leaves, including macro-free input.
    pub visits: u64,
    /// Sum of bounded conversion node counts for every successful expansion.
    /// This includes names and pre-resolved lists, not only Syntax nodes.
    pub generated_nodes: usize,
    /// Sum of copied name, atom and field-name bytes for every successful
    /// expansion. The shared source backing is excluded from this count.
    pub generated_bytes: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MacroTreeResult {
    Expanded {
        syntax: Syntax,
        state: MacroState,
    },
    Error {
        module: Name,
        declaration: Name,
        reference: Syntax,
        message: String,
        state: MacroState,
    },
}

#[derive(Debug)]
pub struct MacroTreeDispatch {
    pub outcome: Outcome<Result<MacroTreeResult, MacroExecutionError>>,
    pub attempts: Vec<MacroAttempt>,
    pub completed_vm_usage: ExecutionUsage,
    pub usage: MacroTreeUsage,
}

impl Default for MacroDispatchLimits {
    fn default() -> Self {
        Self {
            max_attempts: 4096,
            execution: MacroLimits::default(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegisteredExpansion {
    Expanded {
        module: Name,
        declaration: Name,
        syntax: Syntax,
        state: MacroState,
    },
    Unsupported {
        state: MacroState,
    },
    Error {
        module: Name,
        declaration: Name,
        reference: Syntax,
        message: String,
        state: MacroState,
    },
}

#[derive(Debug)]
pub struct MacroAttempt {
    pub module: Name,
    /// Callable owner for imported macros. Native quoted templates use an
    /// explicitly synthetic `_fln.sourceTemplate.<kind>` label: no compiled
    /// Lean declaration or checked owner is claimed for their source data.
    pub declaration: Name,
    /// Inclusive of completed recursive callbacks made by this invocation.
    /// Use the dispatch total, not a sum of attempts, for aggregate work.
    pub vm_usage: Option<ExecutionUsage>,
    /// The conservative linked closure, not a claim that every function ran.
    pub reference_functions: Vec<ReferenceFunction>,
    pub native_functions: Vec<String>,
}

#[derive(Debug)]
pub struct MacroDispatch {
    pub outcome: Outcome<Result<RegisteredExpansion, MacroExecutionError>>,
    pub attempts: Vec<MacroAttempt>,
    /// Completed VM work with recursive calls counted once. An inconclusive
    /// invocation reports its stop usage in `outcome` and ends dispatch.
    pub completed_vm_usage: ExecutionUsage,
}

impl MacroDispatch {
    fn empty() -> Self {
        Self {
            outcome: Outcome::Complete(Ok(RegisteredExpansion::Unsupported {
                state: MacroState::default(),
            })),
            attempts: Vec::new(),
            completed_vm_usage: ExecutionUsage {
                steps: 0,
                system_polls: 0,
                peak_stack_depth: 0,
            },
        }
    }
}

fn stopped<T>(what: &'static str, allowed: u64, observed: u64) -> Outcome<T> {
    Outcome::Inconclusive(
        Inconclusive::resource(ResourceUsage {
            reason: ResourceReason::StructuralBudget {
                unit: StructuralUnit::ProducedNodes,
            },
            allowed,
            observed,
        })
        .with_progress(what),
    )
}

#[cfg(test)]
mod tests;
