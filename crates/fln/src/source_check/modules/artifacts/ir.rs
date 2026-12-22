//! Native executable companions from a module's exact checked implementation.
//! This facet never interprets emitted `.olean` bytes as admission authority.
use super::*;
use crate::EngineExecutionLimits;
use crate::ir::{CompileError, CompileLimits, DefinitionCompileError, SourceAliases};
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
    /// Only models regenerated against this module's checked implementation.
    /// Inherited families are validated by each consumer during preparation.
    pub owned_computed: Vec<computed::Family>,
    /// Checked local matchers are unfolded into their callers.
    pub matchers: BTreeSet<Name>,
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
    /// Maximum concurrent compilers or writers, including the calling thread.
    pub jobs: std::num::NonZeroUsize,
}

impl SourceModuleIrLimits {
    pub fn new(execution: EngineExecutionLimits) -> Self {
        Self {
            execution,
            compiler: CompileLimits::default(),
            writer: IrWriteLimits::default(),
            jobs: std::num::NonZeroUsize::MIN,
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
    local_names: &BTreeSet<&Name>,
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
    // A structure with parameters or nested data can export a projection
    // without having a closed FIR data layout. Its logical noConfusion
    // construction still has no runtime entry. Require local ownership and
    // the actual generated tag, then rederive casesOn and the entire helper
    // below. This grants no permission to compile values of the family.
    let tagged_structure = if kind == "noConfusion"
        && local_names.contains(&family)
        && inductive.num_indices == 0
        && inductive.num_nested == 0
        && !inductive.is_rec
        && !inductive.is_unsafe
        && inductive.ctors.len() == 1
        && inductive.all.len() == 1
    {
        let tags = &input.public.metadata.no_confusion;
        charge(&mut remaining, tags.len())?;
        tags.iter()
            .any(|row| row.declaration == definition.base.name)
    } else {
        false
    };
    // A locally declared uniform sum also schedules logical eliminators.
    // Check its parameter-independent representation before reconstructing
    // the declarations below. No applied source signature is inferred here.
    let uniform_sum = local_names.contains(&family)
        && inductive.num_params != 0
        && inductive.ctors.len() > 1
        && CompilerData::from_uniform_sum(
            inductive,
            |name| environment.find(name),
            |amount| charge(&mut remaining, amount),
        )?
        .is_some();
    if !tagged_structure
        && !uniform_sum
        && CompilerData::from_inductive(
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
            let (companion, work) = crate::runtime::Preparation::source_recursive_companion(
                &runtime,
                &name,
                bounded_ingress(limits.max_work),
                None,
            )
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

struct CompiledDefinition<'a> {
    constant: &'a ConstantInfo,
    is_extern: bool,
    generated: bool,
    compiled: Result<Outcome<IrModule>, DefinitionCompileError>,
    required: Vec<fln_olean::ir::IrDecl>,
}

/// Only the thread holding this borrow can schedule or accept a definition.
/// Each pass visits workers in the same order, so the previous job on this
/// thread is always the next result to accept.
struct CompilerTurn<Work, Accept> {
    work: Option<Work>,
    accept: Accept,
    result: Result<Outcome<()>, SourceModuleIrError>,
}

fn compile_worker<'a, 's, Job, Work, Accept>(
    aliases: &SourceAliases<'_>,
    turns: std::sync::mpsc::Receiver<&'s mut CompilerTurn<Work, Accept>>,
    next: std::sync::mpsc::SyncSender<&'s mut CompilerTurn<Work, Accept>>,
) where
    Job: FnOnce(&SourceAliases<'_>) -> CompiledDefinition<'a>,
    Work: Iterator<Item = Result<Job, SourceModuleIrError>>,
    Accept: FnMut(CompiledDefinition<'a>) -> Result<Outcome<()>, SourceModuleIrError>,
{
    let mut pending = None;
    for turn in turns {
        if let Some(previous) = pending {
            match (turn.accept)(previous) {
                Ok(Outcome::Complete(())) => {}
                stop => {
                    turn.result = stop;
                    return;
                }
            }
        }
        match turn.work.as_mut().and_then(Iterator::next) {
            Some(Ok(job)) => {
                next.send(turn).expect("scoped compiler turn");
                pending = Some(job(aliases));
            }
            end => {
                // Stop polling. Pass once more to drain all earlier results.
                // Any of their failures takes priority over a scheduling error.
                if let Some(Err(error)) = end {
                    turn.result = Err(error);
                }
                turn.work = None;
                let _ = next.send(turn);
                return;
            }
        }
    }
}

/// One outstanding definition per thread bounds speculation, including on
/// early refusal. Each worker keeps its own aliases across successive turns.
fn compile_in_order<'a, Job>(
    engine: &Engine,
    jobs: usize,
    work: impl Iterator<Item = Result<Job, SourceModuleIrError>> + Send,
    mut accept: impl FnMut(CompiledDefinition<'a>) -> Result<Outcome<()>, SourceModuleIrError> + Send,
) -> Result<Outcome<()>, SourceModuleIrError>
where
    Job: FnOnce(&SourceAliases<'_>) -> CompiledDefinition<'a> + Send,
{
    let aliases = SourceAliases::new(engine);
    if jobs <= 1 {
        for job in work {
            let outcome = accept(job?(&aliases))?;
            if !matches!(outcome, Outcome::Complete(())) {
                return Ok(outcome);
            }
        }
        return Ok(Outcome::Complete(()));
    }
    let mut turn = CompilerTurn {
        work: Some(work),
        accept,
        result: Ok(Outcome::Complete(())),
    };
    std::thread::scope(|scope| {
        // Build backwards from the caller. The single borrow fits in any
        // channel, even with no helpers. Returning or unwinding drops the
        // only sender to the next worker, waking every remaining receiver.
        let (mut first, local) = std::sync::mpsc::sync_channel(1);
        for _ in 1..jobs {
            let (submit, turns) = std::sync::mpsc::sync_channel(1);
            let next = first.clone();
            // Match Lake's compiler stack without changing the kernel budget.
            let worker = std::thread::Builder::new()
                .stack_size(64 * 1024 * 1024)
                .spawn_scoped(scope, move || {
                    compile_worker(&SourceAliases::new(engine), turns, next)
                });
            if worker.is_err() {
                // The previous first worker is still connected.
                break;
            }
            first = submit;
        }
        first.send(&mut turn).expect("initial compiler turn");
        compile_worker(&aliases, local, first);
    });
    turn.result
}

/// A constructor helper has no free variables. Only its caller and later
/// helpers in the same checked definition can refer to its generated name.
/// Record the group before the final sort, while that ownership is known.
struct ConstructorGroup {
    root: usize,
    helpers: Vec<usize>,
    constant: bool,
    direct_alias: bool,
    references: Vec<Name>,
}

impl ConstructorGroup {
    fn recognize(source: &ConstantInfo, offset: usize, ir: &IrModule) -> Option<Self> {
        use fln_core::expr::ExprNode;
        use fln_olean::ir::{IrDecl, IrExpr, IrStmt, IrType};
        let owner = source.name();
        if ir.decls.len() < 2 || !matches!(source, ConstantInfo::Defn(_)) {
            return None;
        }
        let mut root = None;
        let mut helpers = Vec::new();
        for (i, decl) in ir.decls.iter().enumerate() {
            let IrDecl::Function {
                name,
                params,
                body,
                result: IrType::TObject,
                sorry_dep: None,
            } = decl
            else {
                return None;
            };
            if name == owner {
                root = Some((offset + i, params.is_empty()));
            } else {
                if !params.is_empty() || name.parent() != *owner {
                    return None;
                }
                let fln_core::name::LeafView::Str(leaf) = name.leaf_view() else {
                    return None;
                };
                let n = leaf.strip_prefix("_closed_")?.parse::<usize>().ok()?;
                if !matches!(body.stmts.last(), Some(IrStmt::VDecl {
                    ty: IrType::Object, expr: IrExpr::Ctor { args, .. }, ..
                }) if !args.is_empty())
                {
                    return None;
                }
                helpers.push((n, offset + i));
            }
        }
        helpers.sort_unstable();
        let (root, constant) = root?;
        let helpers = helpers
            .into_iter()
            .enumerate()
            .map(|(i, (n, index))| {
                (n == i
                    && ir.decls[index - offset].name()
                        == &Name::str(owner.clone(), format!("_closed_{n}")))
                    .then_some(index)
            })
            .collect::<Option<Vec<_>>>()?;
        // Preserve explicit calls to a named value only when the target
        // actually exports this same closed graph. The syntax supplies a
        // preferred name, never a value or a replacement implementation.
        let ConstantInfo::Defn(definition) = source else {
            return None;
        };
        let mut term = &definition.value;
        let mut references = Vec::new();
        let direct_alias = matches!(term.node(), ExprNode::Const { .. });
        while let ExprNode::Lam { body, .. } = term.node() {
            term = body;
        }
        while let ExprNode::App { f, a } = term.node() {
            if let ExprNode::Const { name, .. } = a.node() {
                references.push(name.clone());
            }
            term = f;
        }
        if direct_alias && let ExprNode::Const { name, .. } = term.node() {
            references.push(name.clone());
        }
        Some(Self {
            root,
            helpers,
            constant,
            direct_alias,
            references,
        })
    }
}

/// Share checked, effect-free constructor constants across legacy exports.
/// Prefer standalone producers, then the smallest graph and a stable name.
/// Re-admission can reconstruct declarations in a different order than
/// elaboration. Never let that order select the owner of a shared helper.
fn share_constructor_constants(
    module: &mut IrModule,
    signatures: &mut Vec<CompilerSignature>,
    public: &mut Vec<CompilerSignature>,
    mut groups: Vec<ConstructorGroup>,
) {
    use fln_olean::ir::{IrDecl, IrExpr, IrStmt};
    if groups.len() < 2 {
        return;
    }
    groups.sort_by_key(|g| {
        (
            !g.constant,
            g.direct_alias,
            g.helpers.len(),
            module.decls[g.root].name().clone(),
        )
    });
    let mut pool = BTreeMap::<_, usize>::new();
    let mut removed = BTreeSet::new();
    let mut renamed = BTreeMap::new();
    let mut exports = BTreeMap::new();
    for group in groups {
        let owner = module.decls[group.root].name().clone();
        // A nullary constructor lifts its final allocation into the last
        // helper. A source argument such as `more pooled` belongs there,
        // while a direct alias or an open constructor loads it in the root.
        let reference_site = if group.constant && !group.direct_alias {
            group.helpers.last().copied()
        } else {
            Some(group.root)
        };
        let mut ordinal = 0;
        for index in group.helpers.into_iter().chain([group.root]) {
            let IrDecl::Function { body, .. } = &mut module.decls[index] else {
                continue;
            };
            let mut operands = Vec::new();
            let mut fields = Vec::new();
            for stmt in &mut body.stmts {
                if let IrStmt::VDecl {
                    expr: IrExpr::Ctor { info, args },
                    ..
                } = stmt
                {
                    fields.push(info.cidx);
                    fields.extend(args.iter().filter_map(|arg| match arg {
                        fln_olean::ir::IrArg::Var(x) => Some(*x),
                        _ => None,
                    }));
                }
                if let IrStmt::VDecl {
                    expr: IrExpr::Fap { function, .. },
                    ..
                } = stmt
                {
                    if let Some(target) = renamed.get(function) {
                        *function = Name::clone(target);
                    }
                    if Some(index) == reference_site
                        && let Some(target) = group
                            .references
                            .iter()
                            .find(|name| exports.get(*name) == Some(&*function))
                    {
                        *function = target.clone();
                    } else if index == group.root && group.constant {
                        exports.insert(owner.clone(), function.clone());
                    }
                    operands.push(function.clone());
                }
            }
            if index == group.root {
                continue;
            }
            // This key is an index only. Compare the entire normalized body
            // before sharing, including tags, field order and every retain.
            let Some(IrStmt::VDecl {
                expr: IrExpr::Ctor { info, .. },
                ..
            }) = body.stmts.last()
            else {
                continue;
            };
            let key = (info.name.clone(), operands, fields);
            let decl = &module.decls[index];
            if let Some(&prior) = pool.get(&key)
                && let (IrDecl::Function { body: a, .. }, IrDecl::Function { body: b, .. }) =
                    (&module.decls[prior], decl)
                && a == b
            {
                removed.insert(decl.name().clone());
                let target = module.decls[prior].name();
                renamed.insert(
                    decl.name().clone(),
                    renamed.get(target).unwrap_or(target).clone(),
                );
                continue;
            }
            let name = Name::str(owner.clone(), format!("_closed_{ordinal}"));
            ordinal += 1;
            renamed.insert(decl.name().clone(), name);
            pool.insert(key, index);
        }
    }
    module.decls.retain_mut(|decl| {
        if removed.contains(decl.name()) {
            return false;
        }
        if let IrDecl::Function { name, .. } = decl
            && let Some(new) = renamed.get(name)
        {
            *name = new.clone();
        }
        true
    });
    for rows in [signatures, public] {
        rows.retain_mut(|row| {
            if removed.contains(&row.name) {
                return false;
            }
            if let Some(new) = renamed.get(&row.name) {
                row.name = new.clone();
            }
            true
        });
    }
}

/// The downstream compiler generates a tag lookup for new sums. A logical
/// public axiom alone loses the calling convention of its private opaque
/// extern. Export the same checked interface as the executable facet, even
/// when the defining module cannot yet produce all of its executable code.
pub(super) fn capture_observer_externs(
    public: &mut ArtifactData,
    private: &mut ArtifactData,
    engine: &Engine,
    options: &KVMap,
    meter: &mut Meter,
) -> Result<(), SourceModuleCheckError> {
    let environment = engine.environment();
    if public.metadata.externs.is_empty() {
        return Ok(());
    }
    let Some(ConstantInfo::Induct(nat)) = environment.find(&Name::from_components(["Nat"])) else {
        return Ok(());
    };
    if !matches!(nat.base.type_.node(), fln_core::expr::ExprNode::Sort { level }
        if level.is_never_zero())
    {
        return Ok(());
    }
    let mut excluded = BTreeSet::new();
    for name in private
        .metadata
        .noncomputable
        .iter()
        .chain(&private.metadata.meta)
    {
        meter.work(1)?;
        excluded.insert(name);
    }
    let mut signatures = Vec::new();
    for binding in &public.metadata.externs {
        meter.work(1)?;
        let owner = &binding.declaration;
        let Some(ConstantInfo::Opaque(value)) = environment.find(owner) else {
            continue;
        };
        if excluded.contains(owner)
            || !crate::ir::is_polymorphic_nat_observer(&value.base.type_)
            || environment.contains(&Name::str(owner.clone(), "_boxed"))
        {
            continue;
        }
        let mut limits = CompileLimits::default();
        limits.max_work = limits
            .max_work
            .min(meter.limits.max_work.saturating_sub(meter.work) as u64);
        let exhausted = || SourceModuleCheckError::Limit {
            resource: "extern interface compilation",
            limit: limits.max_work as usize,
        };
        let (module, work) = crate::ir::compile_checked_source_extern(
            engine,
            owner,
            options,
            EngineExecutionLimits::new(meter.limits.source.admission.kernel),
            limits,
        )
        .map_err(|error| match error {
            DefinitionCompileError::Engine(error) => SourceModuleCheckError::Replay {
                module: public.name.clone(),
                error: Box::new(error),
            },
            DefinitionCompileError::Ir(CompileError::Limit | CompileError::Allocation) => {
                exhausted()
            }
            DefinitionCompileError::Ir(CompileError::Validation(error)) if error.is_resource() => {
                exhausted()
            }
            _ => SourceModuleCheckError::ImportContext {
                module: public.name.clone(),
                reason: "invalid checked extern interface",
            },
        })?;
        meter.work(work)?;
        for declaration in &module.decls {
            signatures.push(CompilerSignature::from_extern_ir(declaration, false));
        }
    }
    for data in [public, private] {
        data.metadata
            .compiler_signatures
            .extend(signatures.iter().cloned());
        data.metadata
            .compiler_signatures
            .sort_by(|a, b| a.name.quick_cmp(&b.name));
    }
    Ok(())
}

/// Ordinary imports need the mono body before a downstream compiler can
/// eliminate a numeral's dictionary. Capture only public, locally checked
/// definitions whose executable implementation is their constructor body.
/// No reference to the private source body is stored in the public artifact.
pub(super) fn capture_indexed_wrappers(
    public: &mut ArtifactData,
    private: &mut ArtifactData,
    environment: &Environment,
    meter: &mut Meter,
) -> Result<(), SourceModuleCheckError> {
    use fln_olean::write::source::PureCompilerSignature;

    if !environment.contains(&Name::from_components(["Nat"])) {
        return Ok(());
    }
    let metadata = &private.metadata;
    let mut excluded = BTreeSet::new();
    for owner in metadata
        .noncomputable
        .iter()
        .chain(&metadata.meta)
        .chain(&metadata.aux_recursors)
        .chain(metadata.externs.iter().map(|row| &row.declaration))
        .chain(metadata.implemented_by.iter().map(|row| &row.declaration))
        .chain(metadata.inline.iter().map(|row| &row.declaration))
    {
        meter.work(1)?;
        excluded.insert(owner);
    }
    let mut signatures = Vec::new();
    for header in &public.constants {
        meter.work(1)?;
        // A public axiom can hide a checked definition in the private
        // environment. Never publish that implementation for inlining.
        if !matches!(header, ConstantInfo::Defn(_)) {
            continue;
        }
        let owner = header.name();
        if excluded.contains(owner) {
            continue;
        }
        let Some(ConstantInfo::Defn(definition)) = environment.find(owner) else {
            continue;
        };
        let (compiled, work) = crate::ir::indexed_nat_identity(
            definition,
            environment,
            meter.limits.max_work.saturating_sub(meter.work),
        )
        .map_err(|error| match error {
            CompileError::Limit | CompileError::Allocation => SourceModuleCheckError::Limit {
                resource: "indexed wrapper compilation",
                limit: meter.limits.max_work,
            },
            _ => SourceModuleCheckError::ImportContext {
                module: public.name.clone(),
                reason: "invalid checked indexed wrapper IR",
            },
        })?;
        meter.work(work)?;
        let Some(identity) = compiled else {
            continue;
        };
        if identity
            .module
            .decls
            .iter()
            .any(|d| d.name() != owner && environment.contains(d.name()))
        {
            // An occupied helper name is not an available compiler product.
            // Full IR compilation reports the collision at the usual gate.
            continue;
        }
        for declaration in &identity.module.decls {
            let mut row = CompilerSignature::from_ir(declaration, false);
            if declaration.name() == owner {
                row.pure_signature = Some(PureCompilerSignature::NatIdentity {
                    binder: identity.binder.clone(),
                });
            }
            signatures.push(row);
        }
    }
    if !signatures.is_empty() {
        for data in [public, private] {
            data.metadata
                .compiler_signatures
                .extend(signatures.iter().cloned());
            data.metadata
                .compiler_signatures
                .sort_by(|a, b| a.name.quick_cmp(&b.name));
        }
    }
    Ok(())
}

impl SourceModuleArtifact {
    /// Include the checked public signature when the backend cannot represent
    /// an export. The compiler may have seen a private implementation or a
    /// normalized type that is unavailable to downstream users.
    pub fn describe_ir_error(&self, error: &SourceModuleIrError) -> String {
        let mut detail = error.to_string();
        if let SourceModuleIrError::Compile {
            module,
            declaration,
            error,
        } = error
            && module == &self.compiler.name
            && matches!(
                error.as_ref(),
                DefinitionCompileError::Ir(CompileError::Unsupported { .. })
            )
            && let Some(info) = self.compiler.public_environment.find(declaration)
            && let Ok(signature) = crate::pretty::Printer::new(&self.compiler.public_environment)
                .signature(declaration, &info.constant_val().type_)
        {
            detail.push_str("\n  ");
            detail.push_str(&signature);
        }
        detail
    }

    /// Process-local identity of the immutable input to `compile_ir`. Repeated
    /// session hits share it. Equal source text or equal public bytes in two
    /// independent checks do not. Compare only for the same compiler limits.
    /// The token keeps the allocation identity unique without retaining the
    /// checked environment or giving callers access to it.
    pub fn compiler_input_identity(&self) -> impl Eq + use<> {
        struct Identity(std::sync::Weak<CompilerInput>);
        impl PartialEq for Identity {
            fn eq(&self, other: &Self) -> bool {
                self.0.ptr_eq(&other.0)
            }
        }
        impl Eq for Identity {}
        Identity(Arc::downgrade(&self.compiler))
    }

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
        if let Some(state) = input
            .engine
            .environment()
            .extension(&fln_elab::macro_inline::journal_name())
        {
            for entry in state.entries() {
                charge_metadata(entry.payload.len().saturating_add(1))?;
            }
        }
        let macro_inline = fln_elab::macro_inline::read(input.engine.environment()).map_err(
            |error| match error {
                fln_elab::macro_inline::MacroInlineError::Limit => limit("macro_inline metadata"),
                _ => refuse(&input.name, "invalid macro_inline metadata"),
            },
        )?;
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
        let mut computed_entries = BTreeMap::new();
        let mut computed_recursors = BTreeSet::new();
        let mut source_layouts = crate::ir::computed::SourceLayouts::default();
        let mut boxed_families = BTreeMap::new();
        if !input.owned_computed.is_empty() {
            // A module must supply every replacement, with exactly the headers
            // already published for downstream calls. Never fall back to the
            // logical constructor layout for an unsupported family.
            let metadata = &input.public.metadata;
            charge_metadata(metadata.compiler_signatures.len())?;
            charge_metadata(metadata.compiler_data.len())?;
            let headers: BTreeMap<_, _> = metadata
                .compiler_signatures
                .iter()
                .map(|row| (&row.name, row))
                .collect();
            let layouts: BTreeMap<_, _> = metadata
                .compiler_data
                .iter()
                .map(|row| (row.name(), row))
                .collect();
            for model in &input.owned_computed {
                let incomplete = || {
                    refuse(
                        &model.family,
                        "computed-field source IR requires cached constructor and replacement ABI lowering",
                    )
                };
                let physical = *layouts.get(&model.implementation).ok_or_else(incomplete)?;
                let logical = *layouts.get(&model.family).ok_or_else(incomplete)?;
                let mut word_cache = false;
                for ((_, fields), ctor) in physical.constructors().zip(&model.constructors) {
                    charge_metadata(1 + fields.len())?;
                    // Only a generated cache slot has a checked word adapter.
                    // The original telescope must still use ordinary carriers.
                    let prefix = if ctor.cached { model.fields.len() } else { 0 };
                    if !fields.iter().enumerate().all(|(index, ty)| {
                        matches!(
                            ty,
                            fln_olean::ir::IrType::Object
                                | fln_olean::ir::IrType::TObject
                                | fln_olean::ir::IrType::UInt8
                        ) || (index < prefix && *ty == fln_olean::ir::IrType::UInt64)
                    }) {
                        return Err(incomplete());
                    }
                    word_cache |= fields.contains(&fln_olean::ir::IrType::UInt64);
                }
                if word_cache && source_layouts.word_families.is_empty() {
                    // The verified private overlay, unlike public signatures,
                    // contains the bodies certifying the UInt64/BitVec/Fin
                    // record representation used by the native mixer.
                    let failure = |error| SourceModuleIrError::Compile {
                        module: input.name.clone(),
                        declaration: model.family.clone(),
                        error: Box::new(DefinitionCompileError::Engine(
                            crate::EngineExecutionError::Ingress(error),
                        )),
                    };
                    let (runtime, mut work, _) = input
                        .engine
                        .runtime_environment_with_usage(ingress)
                        .map_err(failure)?;
                    if !crate::source_intrinsics::hash::matches(
                        &runtime.environment,
                        &Name::from_components(["mixHash"]),
                        &mut None,
                        &mut work,
                        ingress,
                    )
                    .map_err(failure)?
                    {
                        return Err(incomplete());
                    }
                    charge_metadata(work)?;
                }
                if word_cache {
                    source_layouts.word_families.insert(model.family.clone());
                }
                let mut register = |owner: &Name, target: &Name| {
                    charge_metadata(1)?;
                    let header = *headers.get(target).ok_or_else(incomplete)?;
                    if replacements.get(owner) != Some(target)
                        || !local_names.contains(target)
                        || externs.get(owner).is_some()
                        || externs.get(target).is_some()
                        || replacements.get(target).is_some()
                        || computed_entries
                            .insert(
                                &header.name,
                                crate::ir::computed::Entry {
                                    owner: owner.clone(),
                                    header,
                                    logical,
                                    physical,
                                    model,
                                    word_cache,
                                },
                            )
                            .is_some()
                    {
                        return Err(incomplete());
                    }
                    Ok(())
                };
                for ctor in &model.constructors {
                    register(&ctor.logical, &ctor.override_)?;
                }
                // An enclosing record stores a reference, never the cache
                // slots themselves. Only the logical family can escape, and
                // the physical layout must preserve its reference kind.
                if logical.unboxed_field().is_none()
                    && physical.unboxed_field().is_none()
                    && matches!(
                        logical.carrier(),
                        fln_olean::ir::IrType::Object | fln_olean::ir::IrType::TObject
                    )
                    && logical.carrier() == physical.carrier()
                {
                    boxed_families.insert(&model.family, logical.carrier());
                }
                for field in &model.fields {
                    register(&field.name, &Name::str(field.name.clone(), "_override"))?;
                }
                register(&model.cases_on, &model.cases_on_override)?;
                for field in &model.fields {
                    if let Some(aux) =
                        computed::logical_recursor(environment, &field.name, &mut charge_metadata)?
                        && local_names.contains(aux)
                        && externs.get(aux).is_none()
                        && replacements.get(aux).is_none()
                    {
                        computed_recursors.insert(aux);
                    }
                }
            }
        }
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
            // ProjectionEntry.field_index includes erased and packed fields.
            // It is a physical pointer offset only for all-reference records.
            use fln_olean::ir::IrType;
            let mut records = BTreeMap::new();
            // A public axiom can conceal a transparent private definition.
            // Require the defining module's two views to agree on every slot.
            for (index, view) in std::iter::once(&input.public)
                .chain(input.private.as_ref())
                .enumerate()
            {
                for layout in &view.metadata.compiler_data {
                    charge_metadata(1)?;
                    let mut constructors = layout.constructors();
                    if layout.is_recursive()
                        || layout.unboxed_field().is_some()
                        || layout.carrier() != &IrType::Object
                        || constructors.len() != 1
                    {
                        continue;
                    }
                    if let Some((ctor, fields)) = constructors.next() {
                        charge_metadata(fields.len())?;
                        if fields
                            .iter()
                            .all(|ty| matches!(ty, IrType::Object | IrType::TObject))
                        {
                            let views = records.entry(ctor).or_insert([None, None]);
                            views[index] = Some((layout.name(), fields));
                        }
                    }
                }
            }
            if input.private.is_some() {
                records.retain(|_, [public, private]| public == private);
            }
            let mut cached_records = BTreeSet::new();
            let mut candidates = Vec::new();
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
                let slot = records
                    .get(&projection.constructor)
                    .and_then(|[public, _]| {
                        if projection.num_params != 0
                            || projection.from_class
                            || runtime.runtime_initializers.contains(name)
                        {
                            return None;
                        }
                        let (record, fields) = (*public)?;
                        let ty = fields.get(projection.field_index as usize)?;
                        Some((record, ty))
                    });
                if cached {
                    use fln_core::expr::ExprNode;
                    let unsupported = || {
                        failure(DefinitionCompileError::Ir(CompileError::Unsupported {
                            what: "source export carrier",
                        }))
                    };
                    let (record, ty) = slot.ok_or_else(unsupported)?;
                    let ExprNode::ForallE { body, .. } = field.constant_val().type_.node() else {
                        return Err(unsupported());
                    };
                    match body.node() {
                        ExprNode::Const { name, levels }
                            if levels.is_empty() && boxed_families.get(name) == Some(&ty) => {}
                        // The field holds a closure, not the cached argument.
                        // Check the complete arrow before exporting its slot.
                        ExprNode::ForallE {
                            binder_type, body, ..
                        } if *ty == IrType::Object => {
                            let ExprNode::Const { name, levels } = binder_type.node() else {
                                return Err(unsupported());
                            };
                            let carrier = boxed_families.get(name).ok_or_else(unsupported)?;
                            if !levels.is_empty()
                                || crate::ir::computed::callback_result(
                                    name,
                                    carrier,
                                    body,
                                    environment,
                                    &mut charge_metadata,
                                )?
                                .is_none()
                            {
                                return Err(unsupported());
                            }
                        }
                        _ => return Err(unsupported()),
                    }
                    cached_records.insert(record);
                }
                if let Some((record, ty)) = slot {
                    candidates.push((projection, record, ty));
                }
            }
            charge_metadata(candidates.len())?;
            for (projection, record, ty) in candidates {
                if cached_records.contains(record) {
                    source_layouts.record_fields.insert(
                        projection.declaration.clone(),
                        (
                            record.clone(),
                            u64::from(projection.field_index),
                            ty.clone(),
                        ),
                    );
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
        let pure_exports: BTreeMap<_, _> = input
            .public
            .metadata
            .compiler_signatures
            .iter()
            .filter_map(|row| Some((&row.name, row.pure_signature.as_ref()?)))
            .collect();
        let mut required = Vec::new();
        let mut constructor_groups = Vec::new();
        // Some marked recursors also have callable entries at the pin.
        // Validate each group together, then publish each member through
        // the ordinary phase, visibility, collision and signature checks.
        let mut eliminators = BTreeMap::new();
        for constant in &input.constants {
            let ConstantInfo::Induct(family) = constant else {
                continue;
            };
            let eligible = |name: &Name| {
                local_names.contains(name)
                    && auxiliary_recursors.contains(name)
                    && !noncomputable.contains(name)
                    && !macro_inline.contains(name)
                    && replacements.get(name).is_none()
                    && externs.get(name).is_none()
                    && !input.meta_names.contains(name)
            };
            let group = crate::ir::uniform_sums::eliminators(
                family,
                environment,
                eligible,
                limits.compiler.max_work.saturating_sub(metadata_work),
            )
            .map_err(|error| SourceModuleIrError::Compile {
                module: input.name.clone(),
                declaration: family.base.name.clone(),
                error: Box::new(DefinitionCompileError::Ir(error)),
            })?;
            for (name, compiled) in group {
                if eliminators.insert(name.clone(), compiled).is_some() {
                    return Err(refuse(&name, "overlapping constructor eliminators"));
                }
            }
        }
        let source_layouts = &source_layouts;
        let mut schedule = |index: usize| {
            let constant = &input.constants[index];
            // The checked data producers above already supply these entries.
            // Their presence in .ir grants no permission for runtime references.
            if own_meta_names.contains(constant.name()) {
                return Ok(None);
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
                    return Ok(None);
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
                && !eliminators.contains_key(constant.name())
                && (auxiliary_recursors.contains(constant.name())
                    || computed_recursors.contains(constant.name())
                    || input.matchers.contains(constant.name())
                    || structure_helpers.contains(constant.name()))
            {
                return Ok(None);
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
                    return Ok(None);
                }
            }
            // LCNF.shouldGenerateCode expands macro_inline bodies only at
            // their uses. This includes the generated single-constructor
            // ctorIdx. Preserve extern precedence and the logical body.
            if !is_extern && macro_inline.contains(constant.name()) {
                return Ok(None);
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
                return Ok(None);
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
                return Ok(None);
            }
            if !is_extern
                && logical_inductive_auxiliary(input, &local_names, constant, compiler_limits)
                    .map_err(|error| SourceModuleIrError::Compile {
                        module: input.name.clone(),
                        declaration: constant.name().clone(),
                        error: Box::new(DefinitionCompileError::Ir(error)),
                    })?
            {
                return Ok(None);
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
                return Ok(None);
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
                return Ok(None);
            }
            if !is_extern {
                match constant {
                    ConstantInfo::Defn(_) | ConstantInfo::Opaque(_) => {}
                    ConstantInfo::Thm(_)
                    | ConstantInfo::Axiom(_)
                    | ConstantInfo::Quot(_)
                    | ConstantInfo::Induct(_)
                    | ConstantInfo::Ctor(_)
                    | ConstantInfo::Rec(_) => return Ok(None),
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
            let computed = computed_entries.remove(constant.name());
            let generated = computed.is_some();
            let eliminator = if generated {
                None
            } else {
                eliminators.remove(constant.name())
            };
            Ok(Some(move |aliases: &SourceAliases<'_>| {
                let mut required = Vec::new();
                let compiled = if let Some(entry) = computed {
                    entry.compile(aliases, &input.options, limits.execution, compiler_limits)
                } else if let Some(compiled) = eliminator {
                    Ok(Outcome::Complete(compiled))
                } else if is_extern {
                    crate::ir::compile_checked_source_extern(
                        &input.engine,
                        constant.name(),
                        &input.options,
                        limits.execution,
                        compiler_limits,
                    )
                    .map(|(module, _)| Outcome::Complete(module))
                } else {
                    crate::ir::compile_checked_source_definition(
                        aliases,
                        constant.name(),
                        source_layouts,
                        &mut required,
                        &input.options,
                        limits.execution,
                        compiler_limits,
                    )
                };
                CompiledDefinition {
                    constant,
                    is_extern,
                    generated,
                    compiled,
                    required,
                }
            }))
        };
        let accept = |result: CompiledDefinition<'_>| {
            let CompiledDefinition {
                constant,
                is_extern,
                generated,
                compiled,
                required: obligations,
            } = result;
            let failure = |error| SourceModuleIrError::Compile {
                module: input.name.clone(),
                declaration: constant.name().clone(),
                error: Box::new(error),
            };
            let compiled = match compiled.map_err(failure)? {
                Outcome::Complete(compiled) => compiled,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            // Projected methods append obligations only. Their actual bodies
            // are checked against the complete, sorted module below.
            required
                .try_reserve(obligations.len())
                .map_err(|_| failure(DefinitionCompileError::Ir(CompileError::Allocation)))?;
            required.extend(obligations);
            if !compiled.initializers.is_empty() || !compiled.uninterpreted.is_empty() {
                return Err(refuse(
                    constant.name(),
                    "definition compiler returned unbound module effects",
                ));
            }
            if !input.is_module
                && let Some(group) =
                    ConstructorGroup::recognize(constant, module.decls.len(), &compiled)
            {
                constructor_groups.push(group);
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
                    && !generated
                    && declaration.name() == constant.name()
                    && public_names.contains(constant.name())
                    && !declared_public.contains(constant.name())
                {
                    signature.pure_signature =
                        pure_compiler_signature(constant, signature.params.len());
                } else if let Some(pure) = pure_exports.get(declaration.name()) {
                    // Encoding compares the complete signature to the
                    // previously captured interface, including ownership.
                    signature.pure_signature = Some((*pure).clone());
                }
                if public_names.contains(constant.name()) {
                    public_signatures.push(signature.clone());
                }
                signatures.push(signature);
                module.decls.push(declaration);
            }
            Ok(Outcome::Complete(()))
        };
        // Amortize the private overlay and stack over a substantial module.
        // Never allocate a worker per user-supplied job.
        let jobs = limits.jobs.get().min(4).min(input.constants.len() / 32);
        let work = (0..input.constants.len()).filter_map(|index| schedule(index).transpose());
        match compile_in_order(&input.engine, jobs, work, accept)? {
            Outcome::Complete(()) => {}
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        }
        if let Some((name, _)) = computed_entries.first_key_value() {
            return Err(refuse(name, "incomplete computed-field replacement group"));
        }
        if let Some((name, _)) = eliminators.first_key_value() {
            return Err(refuse(name, "incomplete constructor eliminator group"));
        }
        share_constructor_constants(
            &mut module,
            &mut signatures,
            &mut public_signatures,
            constructor_groups,
        );
        module.decls.sort_by(|a, b| a.name().quick_cmp(b.name()));
        // Declaration order need not be dependency order. Every local
        // callee used to validate a partial application must have actually
        // been emitted, with the very same body and calling convention.
        for entry in required {
            let actual = module
                .decls
                .binary_search_by(|decl| decl.name().quick_cmp(entry.name()))
                .ok()
                .map(|i| &module.decls[i]);
            if actual != Some(&entry) {
                return Err(refuse(
                    entry.name(),
                    "missing local projected method implementation",
                ));
            }
        }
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
        Ok(self
            .compile_standalone_ir(limits)?
            .map_complete(|(file, _)| file))
    }

    /// Compile once for both the standalone file and the native C backend.
    /// The latter cannot yet partition local compile-time values from runtime
    /// initializers. Keep the ordinary IR facet available for those modules.
    pub fn compile_ir_for_c(
        &mut self,
        limits: SourceModuleIrLimits,
    ) -> Result<Outcome<(fln_olean::write::EncodedModule, IrModule)>, SourceModuleIrError> {
        if let Some(decl) = self.compiler.public.metadata.meta_ir.first() {
            return Err(SourceModuleIrError::Unsupported {
                module: self.compiler.name.clone(),
                declaration: decl.name().clone(),
                reason: "C initialization of local meta declarations is unavailable",
            });
        }
        self.compile_standalone_ir(limits)
    }

    fn compile_standalone_ir(
        &mut self,
        limits: SourceModuleIrLimits,
    ) -> Result<Outcome<(fln_olean::write::EncodedModule, IrModule)>, SourceModuleIrError> {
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
        let write_ir = |container| {
            encode_ir(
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
                IrWriteLimits {
                    container,
                    ..limits.writer
                },
            )
        };
        let pending = PendingArtifact {
            public: Arc::clone(&input.public),
            private: input.private.as_ref().map(Arc::clone),
            compiler: Arc::clone(input),
        };
        let write_logical = |budget, overlap_private| {
            pending.encode_with_compiler_payload(
                budget,
                &compiled.public_signatures,
                &compiled.signatures,
                &[],
                overlap_private,
            )
        };
        // Definition workers have joined. The IR and logical writers now
        // share only immutable input. Give each half the container budget:
        // success under that share also fits the serial residual, including
        // any transient preflight charge. Never expose a speculative limit.
        let mut budget = limits.writer.container;
        let overlap = if limits.jobs.get() > 1 && compiled.module.decls.len() >= 64 {
            let share = OleanWriteBudget {
                max_bytes: budget.max_bytes / 2,
                max_objects: budget.max_objects / 2,
            };
            std::thread::scope(|scope| {
                let worker = std::thread::Builder::new()
                    .name("fln-ir-write".to_owned())
                    .stack_size(64 * 1024 * 1024)
                    .spawn_scoped(scope, || write_ir(share))
                    .ok()?;
                // A third writer only helps when the public side also has
                // enough signatures to overlap a private encode.
                let overlap_private =
                    limits.jobs.get() >= 3 && compiled.public_signatures.len() >= 64;
                let logical = write_logical(share, overlap_private);
                let ir = worker
                    .join()
                    .unwrap_or_else(|e| std::panic::resume_unwind(e));
                match ir {
                    // A larger IR charge can reduce the logical share.
                    // Discard both and retry in the original order.
                    Err(IrWriteError::Write(OleanWriteError::Budget { .. })) => None,
                    _ => Some((ir, Some(logical))),
                }
            })
        } else {
            None
        };
        let (ir, logical) = overlap.unwrap_or_else(|| (write_ir(budget), None));
        let encoded = ir.map_err(|error| SourceModuleIrError::Encode {
            module: input.name.clone(),
            error,
        })?;
        budget.max_bytes = budget
            .max_bytes
            .checked_sub(encoded.report.file_bytes)
            .ok_or_else(|| limit("executable artifact bytes"))?;
        budget.max_objects = budget
            .max_objects
            .checked_sub(encoded.report.runtime_objects)
            .ok_or_else(|| limit("executable artifact objects"))?;
        *self = match logical {
            None
            | Some(Err(SourceModuleBuildError::Encode {
                error: OleanWriteError::Budget { .. },
                ..
            })) => write_logical(budget, false),
            Some(result) => result,
        }
        .map_err(SourceModuleIrError::Logical)?;
        Ok(Outcome::Complete((encoded, compiled.module)))
    }

    /// Compile every computable definition of a legacy (non-`module`) file and
    /// embed its IR declarations and compiler signatures directly inside its
    /// single `.olean` artifact (`Lean.IR.declMapExt` + `Lean.Compiler.LCNF.impureSigExt`),
    /// matching `lean -o` on legacy files at the pin. Return the exact compiled
    /// module so other backends need neither a second lowering nor a re-decode.
    pub fn compile_embedded_ir(
        &mut self,
        limits: SourceModuleIrLimits,
    ) -> Result<Outcome<IrModule>, SourceModuleIrError> {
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
        Ok(Outcome::Complete(compiled.module))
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
    Some(fln_olean::write::source::PureCompilerSignature::Opaque {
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
