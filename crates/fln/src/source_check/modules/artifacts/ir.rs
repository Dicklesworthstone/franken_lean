//! Native executable companions from a module's exact checked implementation.
//! This facet never interprets emitted `.olean` bytes as admission authority.
use super::*;
use crate::EngineExecutionLimits;
use crate::ir::{CompileError, CompileLimits, DefinitionCompileError};
use fln_olean::ir::IrModule;
use fln_olean::ir::write::{
    IrWriteError, IrWriteInput, IrWriteLimits, encode_empty_ir_sig, encode_ir,
};

#[derive(Debug)]
pub(super) struct CompilerInput {
    pub engine: Engine,
    /// The checked downstream interface, including its inherited journals.
    /// Runtime-only validation witnesses do not make hidden edges visible here.
    pub public_environment: Environment,
    pub options: KVMap,
    pub name: Name,
    pub is_module: bool,
    /// A checked native cache-bearing family owned by this implementation
    /// world. Inherited families are guarded by each definition's actual ABI
    /// and complete runtime preparation, rather than blocking unrelated code.
    pub owned_computed_family: Option<Name>,
    /// Compile-time-only names from checked native parser journals and standard
    /// metaExt import receipts. Types, spellings and caller artifact reports grant
    /// no phase authority. Only checked local producers are scheduled specially.
    pub meta_names: BTreeSet<Name>,
    pub imports: Vec<OleanModuleImport>,
    pub constants: Vec<ConstantInfo>,
    pub public: Arc<ArtifactData>,
    pub private: Option<Arc<ArtifactData>>,
}

/// Each definition uses independent compiler/preparation bounds. The writer's
/// entry and node limits bound the complete IR, including helpers. Its container
/// budget covers IR plus all refreshed logical companions and compiler metadata.
#[derive(Debug, Clone, Copy)]
pub struct SourceModuleIrLimits {
    pub execution: EngineExecutionLimits,
    pub compiler: CompileLimits,
    pub writer: IrWriteLimits,
}

impl SourceModuleIrLimits {
    pub fn new(execution: EngineExecutionLimits) -> Self {
        Self {
            execution,
            compiler: CompileLimits::default(),
            writer: IrWriteLimits::default(),
        }
    }
}

#[derive(Debug)]
pub enum SourceModuleIrError {
    Limit {
        module: Name,
        resource: &'static str,
    },
    Unsupported {
        module: Name,
        declaration: Name,
        reason: &'static str,
    },
    Compile {
        module: Name,
        declaration: Name,
        error: Box<DefinitionCompileError>,
    },
    Encode {
        module: Name,
        error: IrWriteError,
    },
    Logical(SourceModuleBuildError),
}

impl std::fmt::Display for SourceModuleIrError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Limit { module, resource } => write!(
                f,
                "compiling module `{}` exhausted {resource}",
                module.to_display_string()
            ),
            Self::Unsupported {
                module,
                declaration,
                reason,
            } => write!(
                f,
                "compiling `{}` in module `{}`: {reason}",
                declaration.to_display_string(),
                module.to_display_string()
            ),
            Self::Compile {
                module,
                declaration,
                error,
            } => write!(
                f,
                "compiling `{}` in module `{}`: {error}",
                declaration.to_display_string(),
                module.to_display_string()
            ),
            Self::Encode { module, error } => write!(
                f,
                "encoding executable module `{}`: {error}",
                module.to_display_string()
            ),
            Self::Logical(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for SourceModuleIrError {}

impl SourceModuleIrError {
    pub fn disposition(&self) -> (&'static str, bool, u8) {
        match self {
            Self::Limit { .. } => ("resource", false, 3),
            Self::Unsupported { .. } => ("unsupported", false, 5),
            Self::Compile { error, .. } => match error.as_ref() {
                DefinitionCompileError::Engine(error) => crate::source_check::classify(error),
                DefinitionCompileError::Ir(error) => match error {
                    CompileError::Unsupported { .. } => ("unsupported", false, 5),
                    CompileError::Limit | CompileError::Allocation => ("resource", false, 3),
                    CompileError::Lowering(error) if error.is_resource_exhaustion() => {
                        ("resource", false, 3)
                    }
                    CompileError::Lowering(error) if error.is_internal_fault() => {
                        ("internal-fault", false, 4)
                    }
                    CompileError::Lowering(_) => ("unsupported", false, 5),
                    CompileError::Validation(error) if error.is_resource() => {
                        ("resource", false, 3)
                    }
                    CompileError::Invariant { .. } | CompileError::Validation(_) => {
                        ("internal-fault", false, 4)
                    }
                },
            },
            Self::Encode { error, .. } => match error {
                IrWriteError::Limit { .. }
                | IrWriteError::Write(OleanWriteError::Budget { .. }) => ("resource", false, 3),
                IrWriteError::Write(OleanWriteError::Unsupported { .. }) => {
                    ("unsupported", false, 5)
                }
                _ => ("internal-fault", false, 4),
            },
            Self::Logical(error) => error.disposition(),
        }
    }
}

/// The pin adds these logical constructions after scheduling an inductive's
/// executable declarations. Unlike recOn/casesOn, not all carry the auxiliary
/// recursor tag. A name, reducibility hint or eliminator tag cannot establish
/// that origin: reconstruct the complete definition from its checked family.
fn logical_inductive_auxiliary(
    input: &CompilerInput,
    constant: &ConstantInfo,
    limits: CompileLimits,
) -> Result<bool, CompileError> {
    use fln_core::name::LeafView;
    use fln_elab::inductive::auxiliaries::{
        AuxiliaryError, below_declaration, brec_on_declarations, cases_on_declaration,
        ctor_elim_declarations, no_confusion_declarations,
    };
    use fln_elab::records::RecordBudget;
    use fln_env::constants::{DefinitionSafety, ReducibilityHints};

    let ConstantInfo::Defn(definition) = constant else {
        return Ok(false);
    };
    let (family, kind) = match definition.base.name.leaf_view() {
        LeafView::Str(kind @ ("noConfusion" | "noConfusionType" | "ctorElimType")) => {
            (definition.base.name.parent(), kind)
        }
        LeafView::Str("_sizeOf_inst") => (definition.base.name.parent(), "_sizeOf"),
        LeafView::Str(leaf)
            if leaf.strip_prefix("_sizeOf_").is_some_and(|suffix| {
                !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit())
            }) =>
        {
            (definition.base.name.parent(), "_sizeOf")
        }
        LeafView::Str("go")
            if definition.base.name.parent().leaf_view() == LeafView::Str("brecOn") =>
        {
            (definition.base.name.parent().parent(), "brecOn.go")
        }
        _ => return Ok(false),
    };
    if definition.safety != DefinitionSafety::Safe || definition.hints != ReducibilityHints::Abbrev
    {
        return Ok(false);
    }
    let environment = input.engine.environment();
    let family = if kind == "noConfusion"
        && let Some(ConstantInfo::Ctor(ctor)) = environment.find(&family)
    {
        ctor.induct.clone()
    } else {
        family
    };
    let Some(ConstantInfo::Induct(inductive)) = environment.find(&family) else {
        return Ok(false);
    };
    let mut remaining = limits.max_work;
    let charge = |remaining: &mut u64, amount: usize| {
        *remaining = remaining
            .checked_sub(u64::try_from(amount).map_err(|_| CompileError::Limit)?)
            .ok_or(CompileError::Limit)?;
        Ok::<(), CompileError>(())
    };
    // Keep this omission profile aligned with the data layouts the standalone
    // compiler actually exports. Mutual, indexed and nested families retain
    // the ordinary compiler's explicit refusal until their ABI is supported.
    if CompilerData::from_inductive(
        inductive,
        |name| environment.find(name),
        |amount| charge(&mut remaining, amount),
    )?
    .is_none()
    {
        return Ok(false);
    }
    let Some(ConstantInfo::Rec(recursor)) = environment.find(&Name::str(family.clone(), "rec"))
    else {
        return Ok(false);
    };
    let Some(ConstantInfo::Defn(cases_on)) =
        environment.find(&Name::str(family.clone(), "casesOn"))
    else {
        return Ok(false);
    };
    // Reserve bounded work before each native construction and its comparison.
    // The generator's own node/binder counters remain active as usual.
    let reserve = |remaining: &mut u64| {
        let defaults = RecordBudget::default();
        let max_nodes = defaults
            .max_nodes
            .min(usize::try_from(*remaining / 2).unwrap_or(usize::MAX));
        if max_nodes == 0 {
            return Err(CompileError::Limit);
        }
        charge(remaining, max_nodes)?;
        charge(remaining, max_nodes)?;
        Ok(RecordBudget {
            max_nodes,
            max_binders: defaults.max_binders.min(max_nodes),
        })
    };
    fn candidate<T>(generated: Result<T, AuxiliaryError>) -> Result<Option<T>, CompileError> {
        match generated {
            Ok(value) => Ok(Some(value)),
            Err(AuxiliaryError::ResourceLimit) => Err(CompileError::Limit),
            Err(_) => Ok(None),
        }
    }
    let families = std::slice::from_ref(inductive);
    let Some(canonical_cases) = candidate(cases_on_declaration(
        inductive,
        recursor,
        families,
        reserve(&mut remaining)?,
    ))?
    else {
        return Ok(false);
    };
    if &canonical_cases != cases_on {
        return Ok(false);
    }
    let constructors: Vec<_> = inductive
        .ctors
        .iter()
        .filter_map(|name| match environment.find(name) {
            Some(ConstantInfo::Ctor(constructor)) => Some(constructor.clone()),
            _ => None,
        })
        .collect();
    let matches = match kind {
        "noConfusion" | "noConfusionType" => {
            let mut matches = false;
            let enum_helper_available = constructors
                .iter()
                .all(|constructor| constructor.num_fields == 0)
                && [
                    "noConfusionEnum",
                    "noConfusionTypeEnum",
                    "Nat",
                    "instDecidableEqNat",
                ]
                .into_iter()
                .all(|name| environment.contains(&Name::from_components([name])));
            // Early bootstrap families precede the enum helper. Either native
            // construction must still match the admitted definition exactly.
            // Prefer the available compact enum form before constructing its
            // potentially much larger ordinary case-analysis alternative.
            for use_enum_helper in [enum_helper_available, !enum_helper_available] {
                if use_enum_helper && !enum_helper_available {
                    continue;
                }
                let Some(Some(generated)) = candidate(no_confusion_declarations(
                    inductive,
                    &constructors,
                    cases_on,
                    use_enum_helper,
                    reserve(&mut remaining)?,
                    |name| environment.find(name),
                ))?
                else {
                    continue;
                };
                let canonical = if kind == "noConfusion" {
                    &generated.no_confusion == definition
                        || generated.constructors.contains(definition)
                } else {
                    &generated.no_confusion_type == definition
                };
                if canonical {
                    matches = true;
                    break;
                }
            }
            matches
        }
        "ctorElimType" => candidate(ctor_elim_declarations(
            inductive,
            &constructors,
            cases_on,
            reserve(&mut remaining)?,
            |name| environment.find(name),
        ))?
        .flatten()
        .is_some_and(|generated| &generated.ctor_elim_type == definition),
        "_sizeOf" => {
            let mut kernel = Budget::for_stack_bytes(2 * 1024 * 1024);
            kernel.steps = kernel.steps.min(remaining);
            match fln_elab::source::size_of::reconstruct_inductive_size_of_defs(
                environment,
                families,
                kernel,
            ) {
                Ok(Some(generated)) => {
                    charge(&mut remaining, generated.len())?;
                    generated.iter().any(|canonical| canonical == definition)
                }
                Ok(None) => false,
                Err(error) => {
                    if crate::source_check::classify(&crate::EngineExecutionError::Frontend(
                        fln_elab::NatDefinitionFrontendError::Elaborate(error),
                    ))
                    .0 == "resource"
                    {
                        return Err(CompileError::Limit);
                    }
                    false
                }
            }
        }
        "brecOn.go" if inductive.is_rec => {
            let Some(ConstantInfo::Defn(below)) = environment.find(&Name::str(family, "below"))
            else {
                return Ok(false);
            };
            let Some(canonical_below) = candidate(below_declaration(
                recursor,
                families,
                reserve(&mut remaining)?,
            ))?
            else {
                return Ok(false);
            };
            &canonical_below == below
                && candidate(brec_on_declarations(
                    recursor,
                    families,
                    reserve(&mut remaining)?,
                ))?
                .is_some_and(|[go, _]| &go == definition)
        }
        _ => false,
    };
    if !matches {
        return Ok(false);
    }
    // A later explicit executable replacement is not a logical construction.
    let externs = fln_elab::externs::ExternTable::read_metered(environment, |amount| {
        charge(&mut remaining, amount)
    })
    .map_err(|error| match error {
        fln_elab::externs::ExternReadError::Budget(error) => error,
        fln_elab::externs::ExternReadError::Registry(fln_elab::externs::ExternError::Limit) => {
            CompileError::Limit
        }
        _ => CompileError::Unsupported {
            what: "invalid source extern metadata",
        },
    })?;
    let replacements =
        fln_elab::implemented_by::ImplementedByTable::read_metered(environment, |amount| {
            charge(&mut remaining, amount)
        })
        .map_err(|error| match error {
            fln_elab::implemented_by::ImplementedByReadError::Budget(error) => error,
            fln_elab::implemented_by::ImplementedByReadError::Registry(
                fln_elab::implemented_by::ImplementedByError::Limit,
            ) => CompileError::Limit,
            _ => CompileError::Unsupported {
                what: "invalid source executable replacement metadata",
            },
        })?;
    Ok(externs.get(&definition.base.name).is_none()
        && replacements.get(&definition.base.name).is_none())
}

/// Lean's `Structural/Main.lean:99-107` adds each `<fn>._f` `brecOn` functional
/// with `addDecl` and never calls `compileDecl` on it: the owner `<fn>` compiles
/// via `<fn>._unsafe_rec`. Verify structurally that `constant` is actually an
/// `Abbrev` safe definition applied as an argument to `<I>.brecOn` in its local
/// parent's body, never trusting the `_f` suffix alone.
fn is_checked_brecon_functional(
    environment: &Environment,
    local_names: &BTreeSet<&Name>,
    constant: &ConstantInfo,
    externs: &fln_elab::externs::ExternTable,
    replacements: &fln_elab::implemented_by::ImplementedByTable,
) -> bool {
    use fln_core::expr::ExprNode;
    use fln_core::name::LeafView;
    use fln_env::constants::{DefinitionSafety, ReducibilityHints};

    let ConstantInfo::Defn(definition) = constant else {
        return false;
    };
    if definition.safety != DefinitionSafety::Safe
        || definition.hints != ReducibilityHints::Abbrev
        || definition.base.name.leaf_view() != LeafView::Str("_f")
        || externs.get(&definition.base.name).is_some()
        || replacements.get(&definition.base.name).is_some()
    {
        return false;
    }
    let parent = definition.base.name.parent();
    if !local_names.contains(&parent) {
        return false;
    }
    let owner_value = match environment.find(&parent) {
        Some(ConstantInfo::Defn(owner)) => &owner.value,
        Some(ConstantInfo::Thm(owner)) => &owner.value,
        _ => return false,
    };
    let mut cursor = owner_value;
    loop {
        match cursor.node() {
            ExprNode::Lam { body, .. } | ExprNode::LetE { body, .. } => cursor = body,
            ExprNode::MData { expr, .. } => cursor = expr,
            _ => break,
        }
    }
    let mut head = cursor;
    let mut args = Vec::new();
    while let ExprNode::App { f, a } = head.node() {
        args.push(a);
        head = f;
    }
    let ExprNode::Const {
        name: head_name, ..
    } = head.node()
    else {
        return false;
    };
    if head_name.leaf_view() != LeafView::Str("brecOn")
        || !matches!(
            environment.find(&head_name.parent()),
            Some(ConstantInfo::Induct(_))
        )
    {
        return false;
    }
    args.into_iter().any(|mut arg| {
        loop {
            match arg.node() {
                ExprNode::App { f, .. } => arg = f,
                ExprNode::MData { expr, .. } => arg = expr,
                ExprNode::Const { name, .. } => return name == &definition.base.name,
                _ => return false,
            }
        }
    })
}

/// Follow actual computational identities before generic lowering can inline
/// away a compile-time reference. Checked type/proof erasure omits static slots;
/// replacement selection and extern precedence match executable scheduling.
fn check_runtime_phase(
    input: &CompilerInput,
    declaration: &Name,
    replacements: &fln_elab::implemented_by::ImplementedByTable,
    externs: &fln_elab::externs::ExternTable,
    ingress_limits: fln_comp::ingress::IngressLimits,
    limits: &mut CompileLimits,
) -> Result<(), DefinitionCompileError> {
    if input.meta_names.is_empty() {
        return Ok(());
    }
    let ingress_error =
        |error| DefinitionCompileError::Engine(crate::EngineExecutionError::Ingress(error));
    let bounded_ingress = |remaining: u64| {
        let mut bounded = ingress_limits;
        bounded.max_nodes = bounded
            .max_nodes
            .min(usize::try_from(remaining).unwrap_or(usize::MAX));
        bounded
    };
    // Hidden imported bodies may use private types in erased arguments. Their
    // exact checked view is required for the same erasure classification as
    // execution; the public Axiom view cannot recover that telescope.
    let (runtime, work) = input
        .engine
        .runtime_environment_metered(bounded_ingress(limits.max_work))
        .map_err(ingress_error)?;
    limits.max_work = limits
        .max_work
        .checked_sub(u64::try_from(work).unwrap_or(u64::MAX))
        .ok_or(DefinitionCompileError::Ir(CompileError::Limit))?;
    let mut visited = BTreeSet::new();
    let mut pending = vec![declaration.clone()];
    while let Some(name) = pending.pop() {
        limits.max_work = limits
            .max_work
            .checked_sub(1)
            .ok_or(DefinitionCompileError::Ir(CompileError::Limit))?;
        if input.meta_names.contains(&name) {
            return Err(DefinitionCompileError::Ir(CompileError::Unsupported {
                what: "runtime definition depends on compile-time parser data",
            }));
        }
        let (name, work) = crate::runtime::Preparation::new(
            &runtime.environment,
            bounded_ingress(limits.max_work),
        )
        .with_executable_opaques(&runtime.executable_opaques)
        .with_runtime_initializers(&runtime.runtime_initializers)
        .runtime_phase_reference(&name)
        .map_err(ingress_error)?;
        limits.max_work = limits
            .max_work
            .checked_sub(u64::try_from(work).unwrap_or(u64::MAX))
            .ok_or(DefinitionCompileError::Ir(CompileError::Limit))?;
        if input.meta_names.contains(&name) {
            return Err(DefinitionCompileError::Ir(CompileError::Unsupported {
                what: "runtime definition depends on compile-time parser data",
            }));
        }
        if !visited.insert(name.clone()) || externs.get(&name).is_some() {
            continue;
        }
        if let Some(implementation) = replacements.implementation(&name) {
            pending.push(implementation.clone());
            continue;
        }
        // This lookup also checks the imported public/private identity; an
        // unrelated local declaration cannot borrow a hidden import's body.
        let dependency = input
            .engine
            .execution_dependency(&name)
            .map_err(ingress_error)?;
        let body = match dependency {
            Some(ConstantInfo::Defn(definition)) => {
                Some((&definition.value, &definition.base.type_))
            }
            Some(ConstantInfo::Opaque(definition)) => {
                Some((&definition.value, &definition.base.type_))
            }
            _ => None,
        };
        if let Some((value, type_)) = body {
            // Source compilation selects a validated recursive companion before
            // using the logical safe/opaque fallback. Its actual Partial body
            // must cross the same phase check even though it is not scheduled
            // as a separate public source export.
            let (companion, work) = crate::runtime::Preparation::new(
                &runtime.environment,
                bounded_ingress(limits.max_work),
            )
            .with_executable_opaques(&runtime.executable_opaques)
            .with_runtime_initializers(&runtime.runtime_initializers)
            .source_recursive_companion(&name)
            .map_err(ingress_error)?;
            limits.max_work = limits
                .max_work
                .checked_sub(u64::try_from(work).unwrap_or(u64::MAX))
                .ok_or(DefinitionCompileError::Ir(CompileError::Limit))?;
            let (value, type_) = if let Some(companion) = &companion {
                if input.meta_names.contains(&companion.base.name) {
                    return Err(DefinitionCompileError::Ir(CompileError::Unsupported {
                        what: "runtime definition depends on compile-time parser data",
                    }));
                }
                // Analyze this actual body inline, under the visited logical
                // owner. Recursive references normalize back to that owner;
                // queueing the companion as a new reference would skip it.
                (&companion.value, &companion.base.type_)
            } else {
                (value, type_)
            };
            let (dependencies, work) = crate::runtime::Preparation::runtime_phase_dependencies(
                &runtime.environment,
                value,
                type_,
                bounded_ingress(limits.max_work),
            )
            .map_err(ingress_error)?;
            limits.max_work = limits
                .max_work
                .checked_sub(u64::try_from(work).unwrap_or(u64::MAX))
                .ok_or(DefinitionCompileError::Ir(CompileError::Limit))?;
            pending.extend(dependencies);
        }
    }
    Ok(())
}

struct CompiledIrDeclarations {
    module: IrModule,
    public_signatures: Vec<CompilerSignature>,
    signatures: Vec<CompilerSignature>,
}

impl SourceModuleArtifact {
    fn compile_ir_declarations(
        &self,
        limits: SourceModuleIrLimits,
    ) -> Result<Outcome<CompiledIrDeclarations>, SourceModuleIrError> {
        let input = &self.compiler;
        let refuse = |declaration: &Name, reason| SourceModuleIrError::Unsupported {
            module: input.name.clone(),
            declaration: declaration.clone(),
            reason,
        };
        let limit = |resource| SourceModuleIrError::Limit {
            module: input.name.clone(),
            resource,
        };
        if self.name != input.name {
            return Err(refuse(
                &self.name,
                "artifact name differs from its checked compiler input",
            ));
        }
        if let Some(family) = &input.owned_computed_family {
            return Err(refuse(
                family,
                "computed-field source IR requires cached constructor and replacement ABI lowering",
            ));
        }
        if input.constants.len() > limits.writer.max_entries {
            return Err(limit("source declaration count"));
        }
        // Replacement selection is part of scheduling, not a reason to
        // compile the owner's logical body. Validate complete journals before
        // omitting any owner, including overwritten registrations and cycles.
        let mut metadata_work = 0_u64;
        let mut charge_metadata = |work: usize| {
            metadata_work = metadata_work
                .checked_add(u64::try_from(work).unwrap_or(u64::MAX))
                .filter(|work| *work <= limits.compiler.max_work)
                .ok_or_else(|| limit("executable metadata work"))?;
            Ok::<_, SourceModuleIrError>(())
        };
        let replacements = fln_elab::implemented_by::ImplementedByTable::read_metered(
            input.engine.environment(),
            &mut charge_metadata,
        )
        .map_err(|error| {
            use fln_elab::implemented_by::{ImplementedByError, ImplementedByReadError};
            match error {
                ImplementedByReadError::Budget(error) => error,
                ImplementedByReadError::Registry(ImplementedByError::Limit) => {
                    limit("executable replacement metadata")
                }
                ImplementedByReadError::Registry(_) => {
                    refuse(&input.name, "invalid executable replacement metadata")
                }
            }
        })?;
        let public_replacements = fln_elab::implemented_by::ImplementedByTable::read_metered(
            &input.public_environment,
            &mut charge_metadata,
        )
        .map_err(|error| {
            use fln_elab::implemented_by::{ImplementedByError, ImplementedByReadError};
            match error {
                ImplementedByReadError::Budget(error) => error,
                ImplementedByReadError::Registry(ImplementedByError::Limit) => {
                    limit("public executable replacement metadata")
                }
                ImplementedByReadError::Registry(_) => refuse(
                    &input.name,
                    "invalid public executable replacement metadata",
                ),
            }
        })?;
        let externs = fln_elab::externs::ExternTable::read_metered(
            input.engine.environment(),
            &mut charge_metadata,
        )
        .map_err(|error| {
            use fln_elab::externs::{ExternError, ExternReadError};
            match error {
                ExternReadError::Budget(error) => error,
                ExternReadError::Registry(ExternError::Limit) => limit("extern metadata"),
                ExternReadError::Registry(_) => refuse(&input.name, "invalid extern metadata"),
            }
        })?;
        let noncomputable =
            fln_elab::noncomputable::read(input.engine.environment()).map_err(|error| {
                if matches!(error, fln_elab::noncomputable::NoncomputableError::Limit) {
                    limit("noncomputable metadata")
                } else {
                    refuse(&input.name, "invalid noncomputable metadata")
                }
            })?;
        let auxiliary_recursors = fln_elab::aux_recursors::AuxRecursors::read(
            input.engine.environment(),
        )
        .map_err(|error| {
            if matches!(error, fln_elab::aux_recursors::AuxRecursorError::Limit) {
                limit("auxiliary-recursor metadata")
            } else {
                refuse(&input.name, "invalid auxiliary-recursor metadata")
            }
        })?;
        // The pin's exportIREntries writes every local IR entry, including the
        // meta closure already retained in .olean. Reuse the dedicated checked
        // data producers; generic source lowering must not compile them again.
        let meta_ir = &input.public.metadata.meta_ir;
        charge_metadata(meta_ir.len())?;
        if meta_ir.len() > limits.writer.max_entries {
            return Err(limit("compiled declaration count"));
        }
        let own_meta_names: BTreeSet<_> = meta_ir
            .iter()
            .map(|declaration| declaration.name().clone())
            .collect();
        let mut module = IrModule {
            decls: meta_ir.clone(),
            ..IrModule::default()
        };
        let mut names = std::collections::BTreeSet::new();
        for declaration in &module.decls {
            if !input.meta_names.contains(declaration.name())
                || !names.insert(declaration.name().clone())
            {
                return Err(refuse(
                    declaration.name(),
                    "embedded parser IR has no unique checked compile-time owner",
                ));
            }
        }
        let declared_public: BTreeSet<_> = input
            .public
            .constants
            .iter()
            .map(ConstantInfo::name)
            .collect();
        let mut public_names = declared_public.clone();
        let local_names: BTreeSet<_> = input.constants.iter().map(ConstantInfo::name).collect();
        charge_metadata(input.constants.len())?;
        let mut ingress = limits.execution.ingress;
        ingress.max_nodes = ingress
            .max_nodes
            .min(usize::try_from(limits.compiler.max_work).unwrap_or(usize::MAX));
        let (structure_helpers, work) = crate::runtime::Preparation::module_structure_helpers(
            input.engine.environment(),
            &input.constants,
            ingress,
        )
        .map_err(|error| SourceModuleIrError::Compile {
            module: input.name.clone(),
            declaration: input.name.clone(),
            error: Box::new(DefinitionCompileError::Engine(
                crate::EngineExecutionError::Ingress(error),
            )),
        })?;
        charge_metadata(work)?;
        // Projections are unfolded, so the ordinary executable-entry check
        // below never sees their signatures. Check the exported fields before
        // auxiliary scheduling can mask an unsupported inherited cache layout.
        let environment = input.engine.environment();
        if !input.public.metadata.projections.is_empty()
            && environment
                .extension(&fln_elab::computed_fields::journal_name())
                .is_some()
        {
            // The public header identifies the slot. Only the checked runtime
            // overlay contains the imported family's implementation witnesses.
            let (runtime, work, bytes) = input
                .engine
                .runtime_environment_with_usage(ingress)
                .map_err(|error| SourceModuleIrError::Compile {
                    module: input.name.clone(),
                    declaration: input.name.clone(),
                    error: Box::new(DefinitionCompileError::Engine(
                        crate::EngineExecutionError::Ingress(error),
                    )),
                })?;
            charge_metadata(work)?;
            ingress.max_nodes = ingress.max_nodes.saturating_sub(work);
            ingress.max_literal_bytes = ingress.max_literal_bytes.saturating_sub(bytes);
            let mut preparation = crate::runtime::Preparation::new(&runtime.environment, ingress)
                .with_kernel_budget(limits.execution.kernel)
                .with_executable_opaques(&runtime.executable_opaques)
                .with_runtime_initializers(&runtime.runtime_initializers);
            for projection in &input.public.metadata.projections {
                charge_metadata(1)?;
                let name = &projection.declaration;
                if !structure_helpers.contains(name)
                    || externs.get(name).is_some()
                    || replacements.get(name).is_some()
                    || noncomputable.contains(name)
                {
                    continue;
                }
                let field = environment
                    .find(name)
                    .ok_or_else(|| refuse(name, "missing checked structure projection"))?;
                let failure = |error| SourceModuleIrError::Compile {
                    module: input.name.clone(),
                    declaration: name.clone(),
                    error: Box::new(error),
                };
                let (cached, work) = preparation
                    .projection_uses_computed_carrier(&field.constant_val().type_)
                    .map_err(|error| {
                        failure(DefinitionCompileError::Engine(
                            crate::EngineExecutionError::Ingress(error),
                        ))
                    })?;
                charge_metadata(work)?;
                if cached {
                    return Err(failure(DefinitionCompileError::Ir(
                        CompileError::Unsupported {
                            what: "source export carrier",
                        },
                    )));
                }
            }
        }
        // The pin promotes local implementation signatures even for a private
        // owner. This is compiler visibility only; ArtifactData encodes these
        // names as extra constants without adding logical declarations.
        for constant in &input.constants {
            if let Some(target) = replacements.get(constant.name())
                && local_names.contains(target)
            {
                public_names.insert(target);
            }
        }
        let mut public_signatures: Vec<_> = module
            .decls
            .iter()
            .map(|declaration| CompilerSignature::from_ir(declaration, false))
            .collect();
        let mut signatures = public_signatures.clone();
        for constant in &input.constants {
            // The checked data producers above already supply these entries.
            // Their presence in .ir grants no permission for runtime references.
            if own_meta_names.contains(constant.name()) {
                continue;
            }
            if input.meta_names.contains(constant.name()) {
                // Local phase-only entries are validated at marker capture.
                // This excludes inherited names and preserves their collision refusal.
                if input
                    .public
                    .metadata
                    .meta
                    .binary_search_by(|n| n.quick_cmp(constant.name()))
                    .is_ok()
                {
                    continue;
                }
                return Err(refuse(
                    constant.name(),
                    "source declaration collides with an imported compile-time declaration",
                ));
            }
            let mut compiler_limits = limits.compiler;
            compiler_limits.max_work = compiler_limits
                .max_work
                .checked_sub(metadata_work)
                .ok_or_else(|| limit("executable metadata work"))?;
            // The pin unfolds auxiliary recursors and generated structure
            // projections, flat constructors and defaults into their callers.
            // Require checked metadata. A similarly named user declaration
            // still needs an executable entry.
            let is_extern = externs.get(constant.name()).is_some();
            if !is_extern
                && (auxiliary_recursors.contains(constant.name())
                    || structure_helpers.contains(constant.name()))
            {
                continue;
            }
            if matches!(constant, ConstantInfo::Defn(_) | ConstantInfo::Opaque(_))
                || replacements.get(constant.name()).is_some()
                || is_extern
            {
                let mut ingress = limits.execution.ingress;
                ingress.max_nodes = ingress
                    .max_nodes
                    .min(usize::try_from(compiler_limits.max_work).unwrap_or(usize::MAX));
                let (irrelevant, work) =
                    crate::runtime::Preparation::computationally_irrelevant_header(
                        input.engine.environment(),
                        &constant.constant_val().type_,
                        ingress,
                    )
                    .map_err(|error| SourceModuleIrError::Compile {
                        module: input.name.clone(),
                        declaration: constant.name().clone(),
                        error: Box::new(DefinitionCompileError::Engine(
                            crate::EngineExecutionError::Ingress(error),
                        )),
                    })?;
                compiler_limits.max_work = compiler_limits
                    .max_work
                    .checked_sub(u64::try_from(work).unwrap_or(u64::MAX))
                    .ok_or_else(|| limit("source header classification"))?;
                // LCNF.shouldGenerateCode omits proof-valued definitions and
                // type formers, including opaque declarations. Their original
                // checked declarations stay in every logical companion; only
                // executable scheduling is affected by this type-only query.
                if irrelevant {
                    continue;
                }
            }
            // LCNF.shouldGenerateCode and ToDecl select extern metadata before
            // implemented_by, auxiliary-recursors or logical body eligibility.
            // The target still owns its independently scheduled executable entry.
            if !is_extern && replacements.get(constant.name()).is_some() {
                check_runtime_phase(
                    input,
                    constant.name(),
                    &replacements,
                    &externs,
                    limits.execution.ingress,
                    &mut compiler_limits,
                )
                .map_err(|error| SourceModuleIrError::Compile {
                    module: input.name.clone(),
                    declaration: constant.name().clone(),
                    error: Box::new(error),
                })?;
                // Resolve in the actual checked public world, including
                // imports. A validation witness can authorize a hidden target
                // without publishing an intermediate replacement edge. Such a
                // chain would call omitted code downstream, even when its
                // hidden intermediate belongs to a different module.
                if input.public_environment.contains(constant.name()) {
                    let implementation =
                        replacements
                            .implementation(constant.name())
                            .ok_or_else(|| {
                                refuse(constant.name(), "unresolved executable replacement")
                            })?;
                    if public_replacements.implementation(constant.name()) != Some(implementation) {
                        return Err(refuse(
                            constant.name(),
                            "private intermediate executable replacement is not exported",
                        ));
                    }
                    if matches!(
                        input.engine.environment().find(implementation),
                        Some(ConstantInfo::Defn(definition))
                            if definition.safety == fln_env::constants::DefinitionSafety::Partial
                    ) {
                        return Err(refuse(
                            implementation,
                            "standalone partial executable replacement ABI",
                        ));
                    }
                    if !local_names.contains(implementation)
                        && !input.public_environment.contains(implementation)
                    {
                        return Err(refuse(
                            implementation,
                            "imported private executable replacement requires compiler signature provenance",
                        ));
                    }
                }
                // Owner attributes, including noncomputable, do not describe
                // the selected implementation. It is scheduled independently.
                continue;
            }
            // A generated unfolding equation has no inherited modifier,
            // but cannot provide a runtime entry for a noncomputable owner.
            if noncomputable.contains(constant.name())
                || (!is_extern
                    && noncomputable.contains(&constant.name().parent())
                    && local_names.contains(&constant.name().parent())
                    && fln_elab::source::scope::SourceScope::is_smart_unfolding_helper(
                        input.engine.environment(),
                        constant.name(),
                    ))
            {
                continue;
            }
            if !is_extern
                && logical_inductive_auxiliary(input, constant, compiler_limits).map_err(
                    |error| SourceModuleIrError::Compile {
                        module: input.name.clone(),
                        declaration: constant.name().clone(),
                        error: Box::new(DefinitionCompileError::Ir(error)),
                    },
                )?
            {
                continue;
            }
            if !is_extern
                && is_checked_brecon_functional(
                    input.engine.environment(),
                    &local_names,
                    constant,
                    &externs,
                    &replacements,
                )
            {
                continue;
            }
            if !is_extern
                && matches!(constant,
                    ConstantInfo::Defn(definition)
                        if definition.safety == fln_env::constants::DefinitionSafety::Partial)
                && local_names.contains(&constant.name().parent())
                && !noncomputable.contains(&constant.name().parent())
                && crate::ir::is_checked_recursive_companion(
                    &input.engine,
                    constant.name(),
                    limits.execution,
                    compiler_limits,
                )
                .map_err(|error| SourceModuleIrError::Compile {
                    module: input.name.clone(),
                    declaration: constant.name().clone(),
                    error: Box::new(error),
                })?
            {
                // The owned logical declaration is compiled separately under
                // its source ABI. Its exact executable companion is selected
                // by runtime preparation, not emitted as an unsafe source API.
                continue;
            }
            if !is_extern {
                match constant {
                    ConstantInfo::Defn(_) | ConstantInfo::Opaque(_) => {}
                    ConstantInfo::Thm(_)
                    | ConstantInfo::Axiom(_)
                    | ConstantInfo::Quot(_)
                    | ConstantInfo::Induct(_)
                    | ConstantInfo::Ctor(_)
                    | ConstantInfo::Rec(_) => continue,
                }
            }
            check_runtime_phase(
                input,
                constant.name(),
                &replacements,
                &externs,
                limits.execution.ingress,
                &mut compiler_limits,
            )
            .map_err(|error| SourceModuleIrError::Compile {
                module: input.name.clone(),
                declaration: constant.name().clone(),
                error: Box::new(error),
            })?;
            let compiled = if is_extern {
                crate::ir::compile_checked_source_extern(
                    &input.engine,
                    constant.name(),
                    &input.options,
                    limits.execution,
                    compiler_limits,
                )
            } else {
                crate::ir::compile_checked_source_definition(
                    &input.engine,
                    constant.name(),
                    &input.options,
                    limits.execution,
                    compiler_limits,
                )
            }
            .map_err(|error| SourceModuleIrError::Compile {
                module: input.name.clone(),
                declaration: constant.name().clone(),
                error: Box::new(error),
            })?;
            let compiled = match compiled {
                Outcome::Complete(compiled) => compiled,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            if !compiled.initializers.is_empty() || !compiled.uninterpreted.is_empty() {
                return Err(refuse(
                    constant.name(),
                    "definition compiler returned unbound module effects",
                ));
            }
            for declaration in compiled.decls {
                if names.len() >= limits.writer.max_entries {
                    return Err(limit("compiled declaration count"));
                }
                if !names.insert(declaration.name().clone()) {
                    return Err(refuse(
                        declaration.name(),
                        "compiled declarations have colliding names",
                    ));
                }
                // A generated helper may not replace an unrelated admitted
                // declaration, even when no body for that declaration is emitted.
                if declaration.name() != constant.name()
                    && (input.engine.environment().contains(declaration.name())
                        || input.meta_names.contains(declaration.name()))
                {
                    return Err(refuse(
                        declaration.name(),
                        "compiler helper collides with an admitted declaration",
                    ));
                }
                // Export the source-facing ABI and its generated adapters.
                // A replacement target's compiler signatures are public even
                // when its source declaration remains private. When the target
                // itself is absent from the public constant table, also publish
                // its opaque pure LCNF declaration so downstream Lean consumers
                // can resolve `implemented_by` without looking up a private constant.
                let mut signature = if is_extern {
                    CompilerSignature::from_extern_ir(&declaration, false)
                } else {
                    CompilerSignature::from_ir(&declaration, false)
                };
                if !is_extern
                    && declaration.name() == constant.name()
                    && public_names.contains(constant.name())
                    && !declared_public.contains(constant.name())
                {
                    signature.pure_signature =
                        pure_compiler_signature(constant, signature.params.len());
                }
                if public_names.contains(constant.name()) {
                    public_signatures.push(signature.clone());
                }
                signatures.push(signature);
                module.decls.push(declaration);
            }
        }
        module.decls.sort_by(|a, b| a.name().quick_cmp(b.name()));
        Ok(Outcome::Complete(CompiledIrDeclarations {
            module,
            public_signatures,
            signatures,
        }))
    }

    /// Compile every computable definition owned by this module and encode the
    /// pinned `.ir` companion. The compiler sees the exact checked implementation
    /// world, including private definitions, on cold, reused and persisted builds.
    /// On success, refresh all logical companions with the exact compiler
    /// signatures needed by downstream Lean compilation. Both code and logical
    /// products come from the saved checked snapshots, never caller-edited bytes.
    /// No runtime evaluation occurs, no partially compiled module is returned,
    /// and failure leaves every member of this artifact unchanged.
    ///
    /// This supports module-system files with checked scalar, enum and boxed-data
    /// signatures. Legacy files require IR embedded in their `.olean`
    /// ([`Self::compile_embedded_ir`]), so a standalone companion is refused.
    /// Unsupported executable definitions refuse the entire facet. Safe opaque
    /// bodies use their checked implementation without changing the logical
    /// declaration. Proofs, type formers, declaration-only constants, tagged
    /// auxiliary recursors, generated structure helpers and logical inductive
    /// auxiliaries need no standalone executable entries; explicit
    /// `noncomputable` definitions are omitted as at the pin. A checked extern
    /// declaration retains its native signature and attribute entries without
    /// compiling or evaluating its logical body. Externs take precedence over
    /// `implemented_by`; other replacement owners have no executable entry and
    /// their owned implementations compile under their own names and conventions.
    /// An implementation's compiler signatures may be exported without exposing
    /// its logical declaration.
    /// Ordinary `.olean` compilation does not require this facet.
    pub fn compile_ir(
        &mut self,
        limits: SourceModuleIrLimits,
    ) -> Result<Outcome<fln_olean::write::EncodedModule>, SourceModuleIrError> {
        let input = &self.compiler;
        if !input.is_module {
            return Err(SourceModuleIrError::Unsupported {
                module: input.name.clone(),
                declaration: input.name.clone(),
                reason: "standalone IR requires a module-system file; legacy modules require executable entries embedded in their .olean",
            });
        }
        let compiled = match self.compile_ir_declarations(limits)? {
            Outcome::Complete(compiled) => compiled,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let input = &self.compiler;
        let limit = |resource| SourceModuleIrError::Limit {
            module: input.name.clone(),
            resource,
        };
        let extra_names: Vec<_> = compiled
            .module
            .decls
            .iter()
            .map(|declaration| declaration.name().clone())
            .collect();
        let encoded = encode_ir(
            IrWriteInput {
                module: OleanModuleWriteInput {
                    is_module: input.is_module,
                    imports: &input.imports,
                    constants: &[],
                    extra_const_names: &extra_names,
                },
                declarations: &compiled.module.decls,
                initializers: &[],
                additional_extensions: &[],
            },
            OleanWriteHeader {
                version: OLEAN_ACCEPTED_VERSIONS[0],
                flags: 1,
                lean_version: OLEAN_PIN_TAG.strip_prefix('v').unwrap_or(OLEAN_PIN_TAG),
                githash: OLEAN_PIN_COMMIT,
                base_addr: (OLEAN_REGION_ALIGN as u64) * 2,
            },
            limits.writer,
        )
        .map_err(|error| SourceModuleIrError::Encode {
            module: input.name.clone(),
            error,
        })?;
        let mut budget = limits.writer.container;
        budget.max_bytes = budget
            .max_bytes
            .checked_sub(encoded.report.file_bytes)
            .ok_or_else(|| limit("executable artifact bytes"))?;
        budget.max_objects = budget
            .max_objects
            .checked_sub(encoded.report.runtime_objects)
            .ok_or_else(|| limit("executable artifact objects"))?;
        let pending = PendingArtifact {
            public: Arc::clone(&input.public),
            private: input.private.as_ref().map(Arc::clone),
            compiler: Arc::clone(&self.compiler),
        };
        let rebuilt = pending
            .encode_with_compiler_signatures(
                budget,
                &compiled.public_signatures,
                &compiled.signatures,
            )
            .map_err(SourceModuleIrError::Logical)?;
        *self = rebuilt;
        Ok(Outcome::Complete(encoded))
    }

    /// Compile every computable definition of a legacy (non-`module`) file and
    /// embed its IR declarations and compiler signatures directly inside its
    /// single `.olean` artifact (`Lean.IR.declMapExt` + `Lean.Compiler.LCNF.impureSigExt`),
    /// matching `lean -o` on legacy files at the pin.
    pub fn compile_embedded_ir(
        &mut self,
        limits: SourceModuleIrLimits,
    ) -> Result<Outcome<()>, SourceModuleIrError> {
        let input = &self.compiler;
        if input.is_module {
            return Err(SourceModuleIrError::Unsupported {
                module: input.name.clone(),
                declaration: input.name.clone(),
                reason: "embedded .olean IR applies only to legacy (non-module) files",
            });
        }
        let compiled = match self.compile_ir_declarations(limits)? {
            Outcome::Complete(compiled) => compiled,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let input = &self.compiler;
        let pending = PendingArtifact {
            public: Arc::clone(&input.public),
            private: None,
            compiler: Arc::clone(&self.compiler),
        };
        let rebuilt = pending
            .encode_with_embedded_ir(
                limits.writer.container,
                &compiled.signatures,
                &compiled.module.decls,
            )
            .map_err(SourceModuleIrError::Logical)?;
        *self = rebuilt;
        Ok(Outcome::Complete(()))
    }
}

/// Construct an opaque pure LCNF signature for a monomorphic private
/// `implemented_by` target whose full logical type and parameter domains are
/// closed expressions.
fn pure_compiler_signature(
    constant: &ConstantInfo,
    arity: usize,
) -> Option<fln_olean::write::source::PureCompilerSignature> {
    let val = constant.constant_val();
    if !val.level_params.is_empty() {
        return None;
    }
    let is_closed = |expr: &fln_core::expr::Expr| {
        !expr.has_fvar()
            && !expr.has_loose_bvars()
            && !expr.has_expr_mvar()
            && !expr.has_level_mvar()
            && !expr.has_level_param()
    };
    if !is_closed(&val.type_) {
        return None;
    }
    let mut param_types = Vec::with_capacity(arity);
    let mut current = &val.type_;
    for _ in 0..arity {
        let fln_core::expr::ExprNode::ForallE {
            binder_type, body, ..
        } = current.node()
        else {
            return None;
        };
        if !is_closed(binder_type) {
            return None;
        }
        param_types.push(binder_type.clone());
        current = body;
    }
    Some(fln_olean::write::source::PureCompilerSignature {
        type_: val.type_.clone(),
        param_types,
    })
}

/// Emit the empty `default : ModuleData` `.ir.sig` companion required by Lean
/// v4.36.0's `Lean.readIRPartsOfMod` (`Environment.lean:2255-2257`, `:2458-2470`)
/// before it opens a module-system `.ir` companion.
pub fn empty_ir_sig_bytes(module: &Name, max_bytes: u64) -> Result<Vec<u8>, SourceModuleIrError> {
    let budget = fln_olean::write::WriteBudget {
        max_bytes,
        ..fln_olean::write::WriteBudget::default()
    };
    let encoded = encode_empty_ir_sig(
        OleanWriteHeader {
            version: OLEAN_ACCEPTED_VERSIONS[0],
            flags: 1,
            lean_version: OLEAN_PIN_TAG.strip_prefix('v').unwrap_or(OLEAN_PIN_TAG),
            githash: OLEAN_PIN_COMMIT,
            // Disjoint from `.olean*` (1 << 40) and `.ir` (2 * OLEAN_REGION_ALIGN)
            // and safely above any local file offset in `.ir`.
            base_addr: 1u64 << 41,
        },
        budget,
    )
    .map_err(|error| SourceModuleIrError::Encode {
        module: module.clone(),
        error,
    })?;
    Ok(encoded.bytes)
}

#[cfg(test)]
mod phase_tests;
