//! Bounded post-admission erasure into executable scalar control flow.
//!
//! This never changes the declaration sent to either checker. Special forms
//! are recognized only against exact admitted seed declarations, not by name
//! alone. Unsupported dependent result representations remain typed refusals.
mod array_fold;
mod array_iteration;
mod arrays;
mod callables;
mod compiler_types;
pub(super) use compiler_types::{
    PreludeDiagnostic, check as check_source_compiler_prerequisites, check_prelude_constructions,
};
mod computed_fields;
mod conditionals;
mod data_recursion;
mod decisions;
pub(super) use decisions::source_nat_equality_contract;
mod diagnostics;
mod empty;
mod evaluation;
mod floats;
mod fs;
mod generic_records;
mod global;
mod implemented_by;
mod indexed;
mod io;
mod io_result;
mod mutual;
mod nat;
mod native_intrinsics;
mod noncomputable;
mod partial;
mod phases;
pub(crate) use phases::source::{ImportPhase, ImportPhases, check_evaluation, check_example};
mod projections;
mod proofs;
mod records;
mod specialize;
mod st;
mod stdout;
mod string_bootstrap;
mod string_bytes;
mod string_from_list;
mod string_push;
mod tasks;
mod thunks;
mod transport;
mod variants;
mod well_founded;
mod words;

use super::*;
use fln_comp::ingress::{
    BoolCaseBinding, CallableBindings, ConstructorCaseBinding, NatCaseBinding,
};
use std::collections::HashSet;

pub(super) struct Preparation<'a> {
    environment: &'a Environment,
    limits: IngressLimits,
    pub(super) visited: usize,
    /// Set only at construction of a source-signature prerequisite query,
    /// before any type cache is populated. Ordinary executable preparation
    /// keeps unsafe definitions opaque to type normalization.
    compiler_signature_type_aliases: bool,
    // One immutable admitted environment per preparation; cache only successful reads.
    pub(super) externs: Option<fln_elab::externs::ExternTable>,
    implementations: Option<fln_elab::implemented_by::ImplementedByTable>,
    csimp: Option<fln_elab::csimp::Rules>,
    imported_csimp: Option<fln_elab::csimp::Rules>,
    csimp_owner: Option<Name>,
    name_model_checked: bool,
    computed_fields: computed_fields::Store,
    /// Supplied by the execution caller; never infer a kernel stack budget
    /// from ingress limits or use an uncalibrated default during validation.
    computed_field_kernel: Option<Budget>,
    noncomputable: Option<BTreeSet<Name>>,
    /// `@[macro_inline]` definitions, read once from this immutable environment.
    macro_inline: Option<BTreeSet<Name>>,
    /// Opaques whose values may run; see `Engine::executable_opaques`. None
    /// unless the caller names its engine's set.
    executable_opaques: Option<&'a BTreeSet<Name>>,
    /// Globals with initialized runtime values; their stored bodies cannot run.
    runtime_initializers: Option<&'a BTreeSet<Name>>,
    native_intrinsics: native_intrinsics::Store,
    pub(super) lambdas: Vec<LambdaBinding>,
    pub(super) cases: Vec<BoolCaseBinding>,
    nat_cases: Vec<NatCaseBinding>,
    variant_cases: Vec<ConstructorCaseBinding>,
    empty_cases: Vec<fln_comp::ingress::EmptyCaseBinding>,
    false_family_checked: bool,
    next_variant: u64,
    next_mutual: u32,
    lambda_keys: HashSet<Expr>,
    bool_recursor_checked: bool,
    io_world_checked: bool,
    equality_family_checked: bool,
    heterogeneous_equality_family_checked: bool,
    well_founded_fix_checked: bool,
    quotient_family_checked: bool,
    conditional_contracts: [bool; 2],
    next_branch: usize,
    next_local: u64,
    next_nat: u64,
    nat_family_checked: bool,
    nat_primitives: [Option<IntrinsicBinding>; 2],
    value_types: ExecutableValueTypes,
    proposition_queries: proofs::query::Store,
    interfaces: Vec<fln_comp::ingress::ClosureSignature>,
    partial_stages: global::PartialStages,
    specializations: specialize::Store,
    text_decisions: decisions::Store,
    array_fold: array_fold::Store,
    array_iteration: array_iteration::Store,
    arrays: arrays::Store,
    diagnostics: diagnostics::Store,
    st: st::Store,
    tasks: tasks::Store,
    thunks: thunks::Store,
    words: words::Store,
    io: io::Store,
    fs: fs::Store,
    floats: floats::Store,
    stdout: stdout::Store,
    string_bootstrap: string_bootstrap::Store,
    string_bytes: string_bytes::Store,
    string_push: string_push::Store,
    string_from_list: string_from_list::Store,
    data_shapes: std::collections::HashMap<Expr, records::Shape>,
    pub(super) constructors: Vec<fln_comp::ingress::ConstructorBinding>,
}

enum Task {
    ConstructorCase {
        name: Name,
        result: ValueType,
        branches: usize,
    },
    RecursiveLambda {
        parameters: Vec<ValueType>,
        result: ValueType,
    },
    AdaptRecursion {
        type_: Expr,
        adapter: Expr,
    },
    BindRecursionAdapter {
        type_: Expr,
        value: Expr,
    },
    MutualLambdas {
        group: u32,
        selected: usize,
        signatures: Vec<(Vec<ValueType>, ValueType)>,
    },
    Visit(Expr),
    VisitFixedLambdas {
        value: Expr,
        remaining: usize,
        boxed_result: bool,
    },
    Callee(Expr),
    Apply(usize),
    PartialOperand(Box<global::PartialCallPlan>),
    PartialBody(Box<global::PartialCallPlan>),
    Lam {
        name: Name,
        type_: Expr,
        info: BinderInfo,
    },
    Let {
        name: Name,
        type_: Expr,
        nondep: bool,
    },
    Proj {
        name: Name,
        index: u64,
    },
    Case {
        name: Name,
        parameter: ValueType,
        result: ValueType,
    },
}

impl<'a> Preparation<'a> {
    pub(super) fn new(environment: &'a Environment, limits: IngressLimits) -> Self {
        Self {
            environment,
            limits,
            visited: 0,
            compiler_signature_type_aliases: false,
            externs: None,
            implementations: None,
            csimp: None,
            imported_csimp: None,
            csimp_owner: None,
            name_model_checked: false,
            computed_fields: computed_fields::Store::default(),
            computed_field_kernel: None,
            noncomputable: None,
            macro_inline: None,
            executable_opaques: None,
            runtime_initializers: None,
            native_intrinsics: native_intrinsics::Store::default(),
            lambdas: Vec::new(),
            cases: Vec::new(),
            nat_cases: Vec::new(),
            variant_cases: Vec::new(),
            empty_cases: Vec::new(),
            false_family_checked: false,
            next_variant: 0,
            next_mutual: 0,
            lambda_keys: HashSet::new(),
            bool_recursor_checked: false,
            io_world_checked: false,
            equality_family_checked: false,
            heterogeneous_equality_family_checked: false,
            well_founded_fix_checked: false,
            quotient_family_checked: false,
            conditional_contracts: [false; 2],
            next_branch: 0,
            next_local: 0,
            next_nat: 0,
            nat_family_checked: false,
            nat_primitives: [None, None],
            value_types: ExecutableValueTypes::bounded_source(environment),
            proposition_queries: proofs::query::Store::default(),
            interfaces: Vec::new(),
            partial_stages: global::PartialStages::default(),
            specializations: specialize::Store::default(),
            text_decisions: decisions::Store::default(),
            array_fold: array_fold::Store::default(),
            array_iteration: array_iteration::Store::default(),
            arrays: arrays::Store::default(),
            diagnostics: diagnostics::Store::default(),
            st: st::Store::default(),
            tasks: tasks::Store::default(),
            thunks: thunks::Store::default(),
            words: words::Store::default(),
            io: io::Store::default(),
            fs: fs::Store::default(),
            floats: floats::Store::default(),
            stdout: stdout::Store::default(),
            string_bootstrap: string_bootstrap::Store::default(),
            string_bytes: string_bytes::Store::default(),
            string_push: string_push::Store::default(),
            string_from_list: string_from_list::Store::default(),
            data_shapes: std::collections::HashMap::new(),
            constructors: Vec::new(),
        }
    }

    /// Permit the named opaques' values to run, as the pin's compiler does for
    /// an opaque with no extern or init attribute.
    pub(super) fn with_executable_opaques(mut self, names: &'a BTreeSet<Name>) -> Self {
        self.executable_opaques = Some(names);
        self
    }

    pub(super) fn with_runtime_initializers(mut self, names: &'a BTreeSet<Name>) -> Self {
        self.runtime_initializers = Some(names);
        self.name_model_checked = false;
        self.computed_fields = computed_fields::Store::default();
        self
    }

    pub(super) fn with_kernel_budget(mut self, budget: Budget) -> Self {
        self.computed_field_kernel = Some(budget);
        self
    }

    fn tick(&mut self) -> Result<(), IngressError> {
        charge_catalog_node(&mut self.visited, self.limits)
    }

    fn thunk(&mut self, body: &Expr, parameter: ValueType) -> Result<Expr, IngressError> {
        let observed = self.next_branch.saturating_add(1);
        if observed > self.limits.max_lambda_bindings {
            return Err(IngressError::ResourceLimit {
                resource: IngressResource::LambdaBindings,
                limit: self.limits.max_lambda_bindings,
                observed,
            });
        }
        let id = u64::try_from(self.next_branch).map_err(|_| unsupported("branch identity"))?;
        self.next_branch = observed;
        let lifted = body
            .lift_loose(0, 1)
            .map_err(|_| unsupported("branch capture scope"))?;
        // The compiler keys annotations by exact lambda syntax. Identical
        // relative bodies can close over different types at different sites;
        // deterministic site identities keep those annotations separate.
        Ok(Expr::lam(
            Name::num(name("_fln_runtime_branch"), id),
            Expr::const_(
                name(match parameter {
                    ValueType::Bool => "Bool",
                    ValueType::Nat => "Nat",
                    _ => return Err(unsupported("scalar branch parameter")),
                }),
                vec![],
            ),
            lifted,
            BinderInfo::Default,
        ))
    }

    fn check_bool_recursor(&mut self) -> Result<(), IngressError> {
        if self.bool_recursor_checked {
            return Ok(());
        }
        let Declaration::Inductive(block) = fln_elab::seed::bool_seed_declaration() else {
            return Err(unsupported("Boolean recursor seed"));
        };
        let expected = block
            .recursors
            .iter()
            .find(|r| r.base.name == name("Bool.rec"))
            .ok_or_else(|| unsupported("Boolean recursor seed"))?;
        if !matches!(self.environment.find(&expected.base.name),
            Some(ConstantInfo::Rec(actual)) if actual == expected)
        {
            return Err(unsupported("noncanonical Boolean recursor"));
        }
        self.bool_recursor_checked = true;
        Ok(())
    }

    fn branch_name(
        &mut self,
        result: ValueType,
        parameter: ValueType,
    ) -> Result<Name, IngressError> {
        let index = match result {
            ValueType::Nat => 0,
            ValueType::String => 1,
            ValueType::Bool => 2,
            ValueType::Constructor => 3,
            ValueType::Float => u64::MAX,
            ValueType::Float32 => u64::MAX - 1,
            ValueType::UInt32 => u64::MAX - 2,
            ValueType::UInt64 => u64::MAX - 3,
            ValueType::Array => u64::MAX - 4,
            ValueType::Closure(id) => 4 + u64::from(id.get()),
            _ => return Err(unsupported("conditional result representation")),
        };
        let prefix = match parameter {
            ValueType::Bool => "_fln_runtime_bool_case",
            ValueType::Nat => "_fln_runtime_nat_case",
            _ => return Err(unsupported("scalar branch parameter")),
        };
        let name = Name::num(Name::from_components([prefix]), index);
        if self.environment.contains(&name) {
            return Err(unsupported("runtime case name collision"));
        }
        if parameter == ValueType::Nat {
            if !self.nat_cases.iter().any(|case| case.name == name) {
                reserve(&mut self.nat_cases, self.limits.fir.max_functions)?;
                self.nat_cases.push(NatCaseBinding {
                    name: name.clone(),
                    result,
                });
            }
        } else if !self.cases.iter().any(|case| case.name == name) {
            reserve(&mut self.cases, self.limits.fir.max_functions)?;
            self.cases.push(BoolCaseBinding {
                name: name.clone(),
                result,
            });
        }
        Ok(name)
    }

    fn register_branch(
        &mut self,
        lambda: &Expr,
        parameter: ValueType,
        result: ValueType,
    ) -> Result<(), IngressError> {
        if self.lambda_keys.contains(lambda) {
            return Ok(());
        }
        reserve(&mut self.lambdas, self.limits.max_lambda_bindings)?;
        self.lambda_keys
            .try_reserve(1)
            .map_err(|_| IngressError::AllocationFailure {
                resource: IngressResource::LambdaBindings,
                requested: self.lambda_keys.len() + 1,
            })?;
        self.lambda_keys.insert(lambda.clone());
        self.lambdas.push(LambdaBinding {
            lambda: lambda.clone(),
            parameters: vec![parameter],
            parameter_ownership: borrowed_runtime_parameters(1)?,
            result,
            result_ownership: result_ownership(result),
            recursion: LambdaRecursion::NonRecursive,
        });
        Ok(())
    }

    /// Derive the compiler's local-closure metadata from a checked let type.
    /// This runs after admission, and the ordinary FIR ingress still validates
    /// captures, calls and ownership. Unsupported erasures remain refusals.
    fn local_function(&mut self, value: &Expr, type_: &Expr) -> Result<Expr, IngressError> {
        if !matches!(value.node(), ExprNode::LetE { .. }) {
            return self.local_lambda(value, type_);
        }
        if !matches!(self.value_type(type_)?, Some(ValueType::Closure(_))) {
            return Ok(value.clone());
        }
        // Reducing a literal application may expose a function-producing let
        // after its outer annotation was visited. Keep every strict binding
        // and register the resulting lambda in its actual lexical scope.
        let mut tail = value.clone();
        let mut bindings = Vec::new();
        while let ExprNode::LetE {
            decl_name,
            type_,
            value: initializer,
            body,
            non_dep,
        } = tail.node()
        {
            self.tick()?;
            reserve(&mut bindings, self.limits.max_context_depth)?;
            bindings.push((
                decl_name.clone(),
                type_.clone(),
                initializer.clone(),
                *non_dep,
            ));
            tail = body.clone();
        }
        if !matches!(tail.node(), ExprNode::Lam { .. }) {
            return Ok(value.clone());
        }
        let depth =
            u32::try_from(bindings.len()).map_err(|_| unsupported("local initializer scope"))?;
        let type_ = self.lift(type_, depth)?;
        tail = self.local_lambda(&tail, &type_)?;
        for (name, type_, value, non_dep) in bindings.into_iter().rev() {
            self.tick()?;
            tail = Expr::let_e(name, type_, value, tail, non_dep);
        }
        Ok(tail)
    }

    fn local_lambda(&mut self, value: &Expr, type_: &Expr) -> Result<Expr, IngressError> {
        if !matches!(value.node(), ExprNode::Lam { .. }) {
            return Ok(value.clone());
        }
        // Late unfolding can leave a value-only gap after this initializer's
        // children have already registered. Keep the exact closed child as an
        // executable call target; never revisit or beta-inline the forwarding
        // wrapper and invalidate its metadata.
        let forwarded = self.forward_closed_administrative_tail(value)?;
        let value = forwarded.as_ref().unwrap_or(value);
        let ExprNode::Lam {
            binder_type,
            body,
            binder_info,
            ..
        } = value.node()
        else {
            return Ok(value.clone());
        };
        let definition = DefinitionVal {
            base: fln_env::constants::ConstantVal {
                name: Name::anonymous(),
                level_params: Vec::new(),
                type_: type_.clone(),
            },
            value: value.clone(),
            hints: fln_env::constants::ReducibilityHints::Abbrev,
            safety: fln_env::constants::DefinitionSafety::Safe,
            all: Vec::new(),
        };
        // Task::Let registers this value after visiting its entire initializer;
        // every lambda domain and the surrounding let type are normalized.
        // Derive the interface directly when those exact prepared telescopes
        // agree. Re-erasing each nested continuation body here would repeat
        // work whose transformed copy local registration never consumes.
        let signature = match self.prepared_signature(&definition, false)? {
            Some(signature) => Some(signature),
            None => self.signature(&definition, false)?,
        };
        let Some(mut signature) = signature else {
            return Ok(value.clone());
        };
        if signature.parameters.is_empty() {
            return Ok(value.clone());
        }
        self.refine_local_result(&mut signature, value)?;
        reserve(&mut self.lambdas, self.limits.max_lambda_bindings)?;
        let id = self.next_local;
        self.next_local = id
            .checked_add(1)
            .ok_or_else(|| unsupported("local closure identity"))?;
        // Equal relative bodies at different sites may capture values of
        // different types. Give metadata keys distinct deterministic identities
        // without changing de Bruijn indices or lifting already prepared bodies.
        let lambda = Expr::lam(
            Name::num(name("_fln_runtime_local"), id),
            binder_type.clone(),
            body.clone(),
            *binder_info,
        );
        let parameter_ownership = borrowed_runtime_parameters(signature.parameters.len())?;
        self.lambdas.push(LambdaBinding {
            lambda: lambda.clone(),
            parameters: signature.parameters,
            parameter_ownership,
            result: signature.result,
            result_ownership: signature.result_ownership,
            recursion: LambdaRecursion::NonRecursive,
        });
        Ok(lambda)
    }

    /// Explicit work frames preserve lexical scope, including branches nested
    /// in let values and functions. Branch binders are inserted *before* their
    /// bodies are transformed so nested closure annotations cannot go stale
    /// under a later de Bruijn lift.
    pub(super) fn expression(&mut self, input: &Expr) -> Result<Expr, IngressError> {
        self.expression_at_type(input, None)
    }

    /// The caller's body has already selected the callee. A newly installed
    /// rule must not change its identity while linking the function catalog.
    pub(super) fn catalog_definition(
        &mut self,
        name: &Name,
    ) -> Result<Option<DefinitionVal>, IngressError> {
        let previous = self.csimp_owner.replace(name.clone());
        let result = self.executable_definition(name);
        self.csimp_owner = previous;
        result
    }

    pub(super) fn definition_body(
        &mut self,
        name: &Name,
        body: &Expr,
    ) -> Result<Expr, IngressError> {
        let previous = self.csimp_owner.replace(name.clone());
        let result = self.expression(body);
        self.csimp_owner = previous;
        result
    }

    pub(super) fn expression_at_type(
        &mut self,
        input: &Expr,
        expected: Option<Expr>,
    ) -> Result<Expr, IngressError> {
        // Catalog bodies have already had their original binder telescope
        // removed. Their projections are selected by signature normalization;
        // closed roots still carry the source context needed for selection.
        let input = if input.has_loose_bvars() {
            input.clone()
        } else {
            let runtime_expected = expected
                .as_ref()
                .map(|type_| self.erase_runtime_type(type_))
                .transpose()?;
            let erased = self.erase_proofs(input, expected)?;
            let erased = if let Some(type_) = runtime_expected {
                self.annotate_execution_value(erased, type_)?
            } else {
                erased
            };
            self.lower_projections(&erased)?
        };
        // Finish proof erasure before entering the traversal's host frame.
        // Its dispatch temporaries are large in unoptimized builds; retaining
        // them during native-model validation can exhaust a small host stack.
        self.expression_worklist(input)
    }

    fn expression_worklist(&mut self, input: Expr) -> Result<Expr, IngressError> {
        let prof_on = std::env::var_os("FLN_DIAG_PROF").is_some();
        let prof_start = self.visited;
        let mut prof_handlers: BTreeMap<(&'static str, String), (usize, usize)> = BTreeMap::new();
        let mut tasks = vec![Task::Visit(input.clone())];
        let mut values = Vec::<Expr>::new();
        let limit = self.limits.max_nodes.saturating_mul(3).saturating_add(1);
        while let Some(task) = tasks.pop() {
            self.tick()?;
            tasks
                .try_reserve(4)
                .map_err(|_| IngressError::AllocationFailure {
                    resource: IngressResource::PendingTasks,
                    requested: tasks.len().saturating_add(4),
                })?;
            if tasks.len().saturating_add(4) > limit {
                return Err(IngressError::ResourceLimit {
                    resource: IngressResource::PendingTasks,
                    limit,
                    observed: tasks.len().saturating_add(4),
                });
            }
            reserve(&mut values, self.limits.max_nodes.saturating_add(1))?;
            match task {
                Task::Visit(expr) => {
                    if !matches!(expr.node(), ExprNode::App { .. }) {
                        self.check_initialized_head(&expr)?;
                    }
                    if matches!(expr.node(), ExprNode::App { .. }) {
                        let t_app0 = self.visited;
                        let (head, args) = self.spine(&expr)?;
                        let head_label = if prof_on {
                            match head.node() {
                                ExprNode::Const { name, .. } => name.to_display_string(),
                                ExprNode::Lam { .. } => "<Lam>".to_owned(),
                                ExprNode::BVar { idx } => format!("#{}", idx),
                                ExprNode::Proj {
                                    struct_name, idx, ..
                                } => {
                                    format!("proj:{}.{}", struct_name.to_display_string(), idx)
                                }
                                _ => "<other>".to_owned(),
                            }
                        } else {
                            String::new()
                        };
                        let mut record = |tag: &'static str, before: usize, now: usize| {
                            if prof_on {
                                let d = now.saturating_sub(before);
                                if d >= 100 {
                                    let e = prof_handlers
                                        .entry((tag, head_label.clone()))
                                        .or_insert((0, 0));
                                    e.0 += 1;
                                    e.1 += d;
                                }
                            }
                        };
                        self.check_initialized_head(&head)?;
                        if let Some((case, result)) = self.nat_case(&head)? {
                            if args.len() != 3 {
                                return Err(unsupported("Nat case arity"));
                            }
                            tasks.push(Task::Case {
                                name: case,
                                parameter: ValueType::Nat,
                                result,
                            });
                            tasks.push(Task::VisitFixedLambdas {
                                value: self.thunk(&args[2], ValueType::Nat)?,
                                remaining: 1,
                                boxed_result: false,
                            });
                            tasks.push(Task::VisitFixedLambdas {
                                value: self.thunk(&args[1], ValueType::Nat)?,
                                remaining: 1,
                                boxed_result: false,
                            });
                            tasks.push(Task::Visit(args[0].clone()));
                            continue;
                        }
                        let t0 = self.visited;
                        if let Some(replacement) = self.implemented_by_call(&head, &args)? {
                            record("impl_by", t0, self.visited);
                            tasks.push(Task::Visit(replacement));
                            continue;
                        }
                        record("impl_by_miss", t0, self.visited);
                        // Scoped dictionary specialization can expose a method
                        // after the initial projection pass. Instantiate its
                        // polymorphic type arguments and reapply the proof and
                        // projection barriers before visiting its body.
                        let t0 = self.visited;
                        if let Some(projected) =
                            self.inline_generated_projection_for_execution(&head, &args)?
                        {
                            record("inline_gen_proj", t0, self.visited);
                            tasks.push(Task::Visit(projected));
                            continue;
                        }
                        record("inline_gen_proj_miss", t0, self.visited);
                        let t0 = self.visited;
                        if let Some(decision) = self.native_natural_decision_call(&head, &args)? {
                            record("nat_dec", t0, self.visited);
                            tasks.push(Task::Visit(decision));
                            continue;
                        }
                        if let Some(value) = self.char_of_nat_call(&head, &args)? {
                            tasks.push(Task::Visit(value));
                            continue;
                        }
                        if let Some(value) = self.array_call(&head, &args)? {
                            tasks.push(Task::Visit(value));
                            continue;
                        }
                        if let Some(value) = self.array_access_call(&head, &args)? {
                            tasks.push(Task::Visit(value));
                            continue;
                        }
                        if let Some(value) = self.diagnostic_call(&head, &args)? {
                            tasks.push(Task::Visit(value));
                            continue;
                        }
                        if let Some(value) = self.thunk_call(&head, &args)? {
                            tasks.push(Task::Visit(value));
                            continue;
                        }
                        if let Some(value) = self.task_call(&head, &args)? {
                            tasks.push(Task::Visit(value));
                            continue;
                        }
                        if let Some(value) = self.word_call(&head, &args)? {
                            tasks.push(Task::Visit(value));
                            continue;
                        }
                        if let Some(decision) = self.nat_equality_decision(&head, &args)? {
                            tasks.push(Task::Visit(decision));
                            continue;
                        }
                        if let Some(action) = self.st_call(&head, &args)? {
                            tasks.push(Task::Visit(action));
                            continue;
                        }
                        if let Some(action) = self.io_call(&head, &args)? {
                            tasks.push(Task::Visit(action));
                            continue;
                        }
                        if let Some(action) = self.fs_call(&head, &args)? {
                            tasks.push(Task::Visit(action));
                            continue;
                        }
                        if let Some(value) = self.imported_float_call(&head, &args)? {
                            tasks.push(Task::Visit(value));
                            continue;
                        }
                        if let Some(action) = self.stdout_call(&head, &args)? {
                            tasks.push(Task::Visit(action));
                            continue;
                        }
                        if let Some(value) = self.string_from_list_call(&head, &args)? {
                            tasks.push(Task::Visit(value));
                            continue;
                        }
                        if let Some(value) = self.string_push_call(&head, &args)? {
                            tasks.push(Task::Visit(value));
                            continue;
                        }
                        if let Some(value) = self.string_bootstrap_call(&head, &args)? {
                            tasks.push(Task::Visit(value));
                            continue;
                        }
                        if let Some(value) = self.string_bytes_call(&head, &args)? {
                            tasks.push(Task::Visit(value));
                            continue;
                        }
                        record("builtins_miss", t0, self.visited);
                        let t0 = self.visited;
                        if let Some(projected) = self.projection_call(&head, &args)? {
                            record("projection_call", t0, self.visited);
                            tasks.push(Task::Visit(projected));
                            continue;
                        }
                        if let Some(literal) = self.float_literal(&head, &args)? {
                            tasks.push(Task::Visit(literal));
                            continue;
                        }
                        if let Some(empty) = self.empty_recursor(&head, &args)? {
                            tasks.push(Task::Visit(empty));
                            continue;
                        }
                        if let Some(transported) = self.equality_transport(&head, &args)? {
                            record("eq_transport", t0, self.visited);
                            tasks.push(Task::Visit(transported));
                            continue;
                        }
                        if let Some(constructor) = self.specialize_constructor(&head, &args)? {
                            record("spec_ctor", t0, self.visited);
                            tasks.push(Task::Visit(constructor));
                            continue;
                        }
                        let t0 = self.visited;
                        if let Some(specialized) = self.specialize_call(&head, &args)? {
                            record("specialize_call", t0, self.visited);
                            tasks.push(Task::Visit(specialized));
                            continue;
                        }
                        record("specialize_call_miss", t0, self.visited);
                        let t0 = self.visited;
                        if let Some(reduced) = self.static_apply(&head, &args)? {
                            record("static_apply", t0, self.visited);
                            tasks.push(Task::Visit(reduced));
                            continue;
                        }
                        record("static_apply_miss", t0, self.visited);
                        let t0 = self.visited;
                        if let Some(plan) = self.partial_stage_plan(&head, &args)? {
                            let (continuation, operand) = self.next_partial_stage(plan)?;
                            record("partial_stage", t0, self.visited);
                            tasks.push(continuation);
                            tasks.push(Task::Visit(operand));
                            continue;
                        }
                        if let Some(producer) = self.global_producer(&head, &args)? {
                            record("global_producer", t0, self.visited);
                            tasks.push(Task::Visit(producer));
                            continue;
                        }
                        if let Some(partial) = self.partial_call(&head, &args)? {
                            record("partial_call", t0, self.visited);
                            tasks.push(Task::Visit(partial));
                            continue;
                        }
                        if let Some(annotated) = self.annotate_call(&head, &args)? {
                            record("annotate_call", t0, self.visited);
                            tasks.push(Task::Visit(annotated));
                            continue;
                        }
                        if let Some(applied) = self.overapplied_data_recursor(&head, &args)? {
                            record("overapplied_rec", t0, self.visited);
                            tasks.push(Task::Visit(applied));
                            continue;
                        }
                        if let Some(eliminated) = self.singleton_proof_recursor(&head, &args)? {
                            record("singleton_rec", t0, self.visited);
                            tasks.push(Task::Visit(eliminated));
                            continue;
                        }
                        record("mid_miss", t0, self.visited);
                        let _ = t_app0;
                        if matches!(head.node(), ExprNode::Const { name: n, levels }
                            if n == &name("Bool.rec") && levels.len() == 1)
                            && args.len() >= 4
                        {
                            self.check_bool_recursor()?;
                            let motive = self
                                .indexed_motive(&args[0], &[], &Expr::const_(name("Bool"), vec![]))?
                                .ok_or_else(|| unsupported("dependent Boolean motive"))?;
                            let applied = &args[4..];
                            let (result_type, result) = if applied.is_empty() {
                                let result = self
                                    .value_type(&motive)?
                                    .ok_or_else(|| unsupported("dependent Boolean motive"))?;
                                (motive.clone(), result)
                            } else {
                                self.variant_application_type(&motive, applied.len())?
                                    .ok_or_else(|| unsupported("dependent Boolean motive"))?
                            };
                            let case = self.branch_name(result, ValueType::Bool)?;
                            let yes = if applied.is_empty() {
                                self.typed_callable_result(args[2].clone(), motive.clone(), result)?
                            } else {
                                let body = self
                                    .apply_producer(args[2].clone(), motive.clone(), applied, 0)?
                                    .ok_or_else(|| {
                                        unsupported("dependent Boolean recursor application")
                                    })?;
                                self.typed_callable_result(body, result_type.clone(), result)?
                            };
                            let no = if applied.is_empty() {
                                self.typed_callable_result(args[1].clone(), motive.clone(), result)?
                            } else {
                                let body = self
                                    .apply_producer(args[1].clone(), motive.clone(), applied, 0)?
                                    .ok_or_else(|| {
                                        unsupported("dependent Boolean recursor application")
                                    })?;
                                self.typed_callable_result(body, result_type.clone(), result)?
                            };
                            tasks.push(Task::Case {
                                name: case,
                                parameter: ValueType::Bool,
                                result,
                            });
                            tasks.push(Task::VisitFixedLambdas {
                                value: self.thunk(&yes, ValueType::Bool)?,
                                remaining: 1,
                                boxed_result: false,
                            });
                            tasks.push(Task::VisitFixedLambdas {
                                value: self.thunk(&no, ValueType::Bool)?,
                                remaining: 1,
                                boxed_result: false,
                            });
                            tasks.push(Task::Visit(args[3].clone()));
                            continue;
                        }
                        if matches!(head.node(), ExprNode::Const { name: n, levels }
                            if n == &name("Nat.rec") && levels.len() == 1)
                            && args.len() >= 4
                        {
                            if let Some(zero) = self.zero_nat_recursion(&args)? {
                                tasks.push(Task::Visit(zero));
                                continue;
                            }
                            let recursion = self.nat_recursion(&args)?;
                            let required = args.len().saturating_add(1);
                            if tasks.len().saturating_add(required) > limit {
                                return Err(IngressError::ResourceLimit {
                                    resource: IngressResource::PendingTasks,
                                    limit,
                                    observed: tasks.len().saturating_add(required),
                                });
                            }
                            tasks.try_reserve(required).map_err(|_| {
                                IngressError::AllocationFailure {
                                    resource: IngressResource::PendingTasks,
                                    requested: tasks.len().saturating_add(required),
                                }
                            })?;
                            tasks.push(Task::Apply(args.len() - 3));
                            tasks.extend(args[3..].iter().rev().cloned().map(Task::Visit));
                            let fixed = recursion.parameters.len().saturating_add(1);
                            tasks.push(Task::RecursiveLambda {
                                parameters: recursion.parameters,
                                result: recursion.result,
                            });
                            tasks.push(Task::VisitFixedLambdas {
                                value: recursion.lambda,
                                remaining: fixed,
                                boxed_result: false,
                            });
                            continue;
                        }
                        if let Some(successor) = self.nat_successor_call(&head, &args)? {
                            tasks.push(Task::Visit(successor));
                            continue;
                        }
                        let t0 = self.visited;
                        if let ExprNode::Const { name, levels } = head.node()
                            && let Some(case) = self.mutual_case(name, levels, &args)?
                        {
                            record("mutual_case", t0, self.visited);
                            self.schedule_constructor_case(case, &mut tasks, limit)?;
                            continue;
                        }
                        let t0 = self.visited;
                        if let ExprNode::Const { name, levels } = head.node()
                            && let Some(fold) = self.mutual_fold(name, levels, &args)?
                        {
                            record("mutual_fold", t0, self.visited);
                            self.schedule_mutual_fold(fold, &mut tasks, limit)?;
                            continue;
                        }
                        let t0 = self.visited;
                        if let ExprNode::Const { name, levels } = head.node()
                            && let Some(recursion) = self.data_recursion(name, levels, &args)?
                        {
                            record("data_recursion", t0, self.visited);
                            let required = recursion
                                .arguments
                                .len()
                                .saturating_add(recursion.domains.len())
                                .saturating_add(4)
                                .saturating_add(usize::from(recursion.adapter.is_some()));
                            if tasks.len().saturating_add(required) > limit {
                                return Err(IngressError::ResourceLimit {
                                    resource: IngressResource::PendingTasks,
                                    limit,
                                    observed: tasks.len().saturating_add(required),
                                });
                            }
                            tasks.try_reserve(required).map_err(|_| {
                                IngressError::AllocationFailure {
                                    resource: IngressResource::PendingTasks,
                                    requested: tasks.len().saturating_add(required),
                                }
                            })?;
                            tasks.push(Task::Apply(recursion.arguments.len()));
                            tasks.extend(recursion.arguments.into_iter().rev().map(Task::Visit));
                            if let Some(adapter) = recursion.adapter {
                                tasks.push(Task::AdaptRecursion {
                                    type_: recursion.self_type.clone(),
                                    adapter,
                                });
                            }
                            tasks.push(Task::RecursiveLambda {
                                parameters: recursion.parameters,
                                result: recursion.case.result,
                            });
                            tasks.push(Task::Lam {
                                name: recursion.name,
                                type_: recursion.self_type,
                                info: BinderInfo::Default,
                            });
                            for domain in recursion.domains {
                                tasks.push(Task::Lam {
                                    name: Name::anonymous(),
                                    type_: domain,
                                    info: BinderInfo::Default,
                                });
                            }
                            self.schedule_constructor_case(recursion.case, &mut tasks, limit)?;
                            continue;
                        }
                        let t0 = self.visited;
                        if let ExprNode::Const { name, levels } = head.node()
                            && let Some(case) = self.variant_recursor(name, levels, &args)?
                        {
                            record("variant_recursor", t0, self.visited);
                            self.schedule_constructor_case(case, &mut tasks, limit)?;
                            continue;
                        }
                        let t0 = self.visited;
                        if let ExprNode::Const { name, levels } = head.node()
                            && let Some(eliminated) = self.record_recursor(name, levels, &args)?
                        {
                            record("record_recursor", t0, self.visited);
                            tasks.push(Task::Visit(eliminated));
                            continue;
                        }
                        let t0 = self.visited;
                        let args = if matches!(head.node(), ExprNode::Const { .. }) {
                            self.eta_expand_callbacks(&head, args)?
                        } else {
                            args
                        };
                        record("eta_expand", t0, self.visited);
                        let required = args.len().saturating_add(2);
                        if tasks.len().saturating_add(required) > limit {
                            return Err(IngressError::ResourceLimit {
                                resource: IngressResource::PendingTasks,
                                limit,
                                observed: tasks.len().saturating_add(required),
                            });
                        }
                        tasks.try_reserve(required).map_err(|_| {
                            IngressError::AllocationFailure {
                                resource: IngressResource::PendingTasks,
                                requested: tasks.len().saturating_add(required),
                            }
                        })?;
                        tasks.push(Task::Apply(args.len()));
                        tasks.extend(args.into_iter().rev().map(Task::Visit));
                        tasks.push(if matches!(head.node(), ExprNode::Const { .. }) {
                            Task::Callee(head)
                        } else {
                            Task::Visit(head)
                        });
                        continue;
                    }
                    if let Some(replacement) = self.implemented_by_call(&expr, &[])? {
                        tasks.push(Task::Visit(replacement));
                        continue;
                    }
                    match expr.node() {
                        ExprNode::Const { name: n, levels }
                            if n == &name("Nat.zero") && levels.is_empty() =>
                        {
                            self.check_nat_family()?;
                            values.push(nat::literal(0));
                        }
                        ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            // Ordinary callback syntax can become literal only
                            // after a projection or application is exposed.
                            // Contract its inert gap before descendants acquire
                            // closure/recursion identities. Synthetic fixed
                            // prefixes take VisitFixedLambdas instead.
                            let body = if matches!(
                                body.node(),
                                ExprNode::LetE { .. } | ExprNode::MData { .. }
                            ) {
                                self.administrative_callable_gap(body)?
                                    .unwrap_or_else(|| body.clone())
                            } else {
                                body.clone()
                            };
                            tasks.push(Task::Lam {
                                name: binder_name.clone(),
                                type_: self.normalize_runtime_type(binder_type)?,
                                info: *binder_info,
                            });
                            tasks.push(Task::Visit(body));
                        }
                        ExprNode::LetE {
                            decl_name: name,
                            type_,
                            value,
                            body,
                            non_dep: nondep,
                        } => {
                            if self.type_parameter(type_)? {
                                // Inlining and recursor specialization can expose
                                // a motive binding after proof erasure has run.
                                // Its checked Sort-valued telescope is static:
                                // substitute it before runtime closure discovery,
                                // preserving outer captures and dependent types.
                                tasks.push(Task::Visit(self.substitution(body, value)?));
                                continue;
                            }
                            if let Some(exposed) =
                                self.expose_callable_binding(type_, value, body)?
                            {
                                tasks.push(Task::Visit(exposed));
                                continue;
                            }
                            tasks.push(Task::Let {
                                name: name.clone(),
                                type_: self.normalize_runtime_type(type_)?,
                                nondep: *nondep,
                            });
                            tasks.push(Task::Visit(body.clone()));
                            // This checked local annotation owns its lambda's
                            // actual prefix arity. Normalize value-only gaps
                            // before any nested closure metadata is created.
                            // Synthetic case/recursor lambdas instead keep the
                            // fixed stage boundary supplied by their scheduler.
                            let value = self.administrative_callable_value(value)?;
                            tasks.push(Task::Visit(self.annotate_callable_tail(&value, type_)?));
                        }
                        ExprNode::MData { expr, .. } => tasks.push(Task::Visit(expr.clone())),
                        ExprNode::Proj {
                            struct_name: type_name,
                            idx,
                            expr,
                        } => {
                            if let Some(selected) =
                                self.executable_projection(type_name, *idx, expr)?
                            {
                                tasks.push(Task::Visit(selected));
                                continue;
                            }
                            self.value_type(&Expr::const_(type_name.clone(), vec![]))?;
                            tasks.push(Task::Proj {
                                name: type_name.clone(),
                                index: *idx,
                            });
                            tasks.push(Task::Visit(expr.clone()));
                        }
                        ExprNode::Const { name, levels } => {
                            if let Some(value) = self.array_call(&expr, &[])? {
                                tasks.push(Task::Visit(value));
                                continue;
                            }
                            if let Some(value) = self.array_access_call(&expr, &[])? {
                                tasks.push(Task::Visit(value));
                                continue;
                            }
                            if let Some(decision) = self.native_natural_decision_call(&expr, &[])? {
                                tasks.push(Task::Visit(decision));
                                continue;
                            }
                            if let Some(value) = self.char_of_nat_call(&expr, &[])? {
                                tasks.push(Task::Visit(value));
                                continue;
                            }
                            if let Some(value) = self.word_call(&expr, &[])? {
                                tasks.push(Task::Visit(value));
                                continue;
                            }
                            // No source or private callable means no constructor,
                            // producer or partial-application transformation can
                            // apply. Preserve the unresolved name for ingress to
                            // diagnose, rather than repeat those catalog searches.
                            if !self.environment.contains(name) && !self.has_private_callable(name)
                            {
                                values.push(expr.clone());
                                continue;
                            }
                            if let Some(successor) = self.nat_successor_call(&expr, &[])? {
                                tasks.push(Task::Visit(successor));
                                continue;
                            }
                            if let Some(action) = self.io_call(&expr, &[])? {
                                tasks.push(Task::Visit(action));
                                continue;
                            }
                            if let Some(action) = self.fs_call(&expr, &[])? {
                                tasks.push(Task::Visit(action));
                                continue;
                            }
                            if let Some(value) = self.imported_float_call(&expr, &[])? {
                                tasks.push(Task::Visit(value));
                                continue;
                            }
                            if let Some(action) = self.stdout_call(&expr, &[])? {
                                tasks.push(Task::Visit(action));
                                continue;
                            }
                            if let Some(value) = self.string_from_list_call(&expr, &[])? {
                                tasks.push(Task::Visit(value));
                                continue;
                            }
                            if let Some(value) = self.string_push_call(&expr, &[])? {
                                tasks.push(Task::Visit(value));
                                continue;
                            }
                            if let Some(value) = self.string_bootstrap_call(&expr, &[])? {
                                tasks.push(Task::Visit(value));
                                continue;
                            }
                            if let Some(value) = self.string_bytes_call(&expr, &[])? {
                                tasks.push(Task::Visit(value));
                                continue;
                            }
                            if let Some(constructor) = self.specialize_constructor(&expr, &[])? {
                                tasks.push(Task::Visit(constructor));
                                continue;
                            }
                            // Ground universes are static arguments even when no
                            // term argument is supplied. Use the ordinary checked
                            // specialization cache before deriving a callable or
                            // collecting this value's executable dependencies.
                            if !levels.is_empty()
                                && let Some(specialized) = self.specialize_call(&expr, &[])?
                            {
                                tasks.push(Task::Visit(specialized));
                                continue;
                            }
                            if let Some(plan) = self.partial_stage_plan(&expr, &[])? {
                                let (continuation, operand) = self.next_partial_stage(plan)?;
                                tasks.push(continuation);
                                tasks.push(Task::Visit(operand));
                                continue;
                            }
                            if let Some(producer) = self.global_producer(&expr, &[])? {
                                tasks.push(Task::Visit(producer));
                                continue;
                            }
                            if let Some(partial) = self.partial_call(&expr, &[])? {
                                tasks.push(Task::Visit(partial));
                                continue;
                            }
                            self.constructor(name)?;
                            values.push(expr.clone());
                        }
                        _ => values.push(expr.clone()),
                    }
                }
                Task::VisitFixedLambdas {
                    value,
                    remaining,
                    boxed_result,
                } => {
                    // The scheduler, rather than source spelling, owns this
                    // exact branch/recursive prefix. Keep its return anchor
                    // and normalize only ordinary callbacks inside its body.
                    self.producer_depth(remaining)?;
                    let ExprNode::Lam {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } = value.node()
                    else {
                        return Err(unsupported("fixed runtime lambda prefix"));
                    };
                    if remaining == 0 {
                        return Err(unsupported("empty fixed runtime lambda prefix"));
                    }
                    tasks.push(Task::Lam {
                        name: binder_name.clone(),
                        type_: self.normalize_runtime_type(binder_type)?,
                        info: *binder_info,
                    });
                    tasks.push(if remaining == 1 {
                        let body = if boxed_result {
                            self.boxed_equality_transport(body)?
                                .unwrap_or_else(|| body.clone())
                        } else {
                            body.clone()
                        };
                        Task::Visit(body)
                    } else {
                        Task::VisitFixedLambdas {
                            value: body.clone(),
                            remaining: remaining - 1,
                            boxed_result,
                        }
                    });
                }
                Task::Callee(expr) => {
                    if let ExprNode::Const { name, .. } = expr.node() {
                        self.constructor(name)?;
                    }
                    values.push(expr);
                }
                Task::ConstructorCase {
                    name,
                    result,
                    branches,
                } => {
                    let start = values
                        .len()
                        .checked_sub(branches.saturating_add(1))
                        .ok_or_else(|| unsupported("constructor case stack"))?;
                    for branch in &values[start + 1..] {
                        self.register_constructor_branch(branch, result)?;
                    }
                    let term = values
                        .drain(start..)
                        .fold(Expr::const_(name, vec![]), Expr::app);
                    values.push(term);
                }
                Task::RecursiveLambda { parameters, result } => {
                    let lambda = pop(&mut values)?;
                    values.push(self.register_recursion(lambda, parameters, result)?);
                }
                Task::AdaptRecursion { type_, adapter } => {
                    let value = pop(&mut values)?;
                    tasks.push(Task::BindRecursionAdapter { type_, value });
                    tasks.push(Task::Visit(adapter));
                }
                Task::BindRecursionAdapter { type_, value } => {
                    let body = pop(&mut values)?;
                    // The self-binder lambda is already registered. Preserve
                    // its exact identity instead of revisiting it as an
                    // ordinary, nonrecursive local function.
                    values.push(Expr::let_e(Name::anonymous(), type_, value, body, false));
                }
                Task::MutualLambdas {
                    group,
                    selected,
                    signatures,
                } => {
                    let count = signatures.len();
                    let start = values
                        .len()
                        .checked_sub(count)
                        .ok_or_else(|| unsupported("mutual lambda result stack"))?;
                    let selected = values
                        .get(start + selected)
                        .ok_or_else(|| unsupported("mutual selected result"))?
                        .clone();
                    let members =
                        u16::try_from(count).map_err(|_| unsupported("mutual member count"))?;
                    for (index, (lambda, (parameters, result))) in
                        values.drain(start..).zip(signatures).enumerate()
                    {
                        self.tick()?;
                        reserve(&mut self.lambdas, self.limits.max_lambda_bindings)?;
                        self.lambdas.push(LambdaBinding {
                            lambda,
                            parameter_ownership: borrowed_runtime_parameters(parameters.len())?,
                            parameters,
                            result,
                            result_ownership: result_ownership(result),
                            recursion: LambdaRecursion::MutualMember {
                                group,
                                member: u16::try_from(index)
                                    .map_err(|_| unsupported("mutual member index"))?,
                                members,
                            },
                        });
                    }
                    values.push(selected);
                }
                Task::PartialOperand(mut plan) => {
                    let value = pop(&mut values)?;
                    self.accept_partial_operand(&mut plan, value)?;
                    let (continuation, input) = self.next_partial_stage(plan)?;
                    tasks.push(continuation);
                    tasks.push(Task::Visit(input));
                }
                Task::PartialBody(plan) => {
                    let body = pop(&mut values)?;
                    // These operands were prepared in their final let scopes.
                    // Re-visiting or lifting them would invalidate the exact
                    // local closure identities used to select this call.
                    values.push(self.finish_partial_stage(plan, body)?);
                }
                Task::Apply(count) => {
                    let start = values
                        .len()
                        .checked_sub(count.saturating_add(1))
                        .ok_or_else(|| unsupported("runtime application stack"))?;
                    let mut parts = values.drain(start..);
                    let function = parts
                        .next()
                        .ok_or_else(|| unsupported("runtime application head"))?;
                    let value = parts.fold(function, Expr::app);
                    values.push(value);
                }
                Task::Lam { name, type_, info } => {
                    let body = pop(&mut values)?;
                    values.push(Expr::lam(name, type_, body, info));
                }
                Task::Let {
                    name,
                    type_,
                    nondep,
                } => {
                    let body = pop(&mut values)?;
                    let value = pop(&mut values)?;
                    let t0 = self.visited;
                    let value = self.local_function(&value, &type_)?;
                    if prof_on && self.visited.saturating_sub(t0) >= 100 {
                        let e = prof_handlers
                            .entry(("local_fn", name.to_display_string()))
                            .or_insert((0, 0));
                        e.0 += 1;
                        e.1 += self.visited - t0;
                    }
                    values.push(Expr::let_e(name, type_, value, body, nondep));
                }
                Task::Proj { name, index } => {
                    let value = pop(&mut values)?;
                    values.push(Expr::proj(name, index, value));
                }
                Task::Case {
                    name,
                    parameter,
                    result,
                } => {
                    let yes = pop(&mut values)?;
                    let no = pop(&mut values)?;
                    let condition = pop(&mut values)?;
                    self.register_branch(&no, parameter, result)?;
                    self.register_branch(&yes, parameter, result)?;
                    values.push(
                        [condition, no, yes]
                            .into_iter()
                            .fold(Expr::const_(name, vec![]), Expr::app),
                    );
                }
            }
        }
        if prof_on && self.visited.saturating_sub(prof_start) >= 200_000 {
            let mut rows: Vec<_> = prof_handlers.into_iter().collect();
            rows.sort_by_key(|(_, (_, ticks))| std::cmp::Reverse(*ticks));
            eprintln!(
                "[WORKLIST_PROF] owner={:?} total={}",
                self.csimp_owner.as_ref().map(|n| n.to_display_string()),
                self.visited - prof_start
            );
            for ((tag, head), (calls, ticks)) in rows.into_iter().take(20) {
                eprintln!("  {:>8} ({:>5}x)  {:<20} {}", ticks, calls, tag, head);
            }
        }
        if values.len() != 1 {
            return Err(unsupported("runtime preparation result"));
        }
        pop(&mut values)
    }

    /// All members are prepared under their complete peer/argument telescopes
    /// before registration. The compiler creates their shared acyclic capture
    /// environment; preparation never recurses on the Rust stack for a fold.
    fn schedule_mutual_fold(
        &mut self,
        fold: mutual::Fold,
        tasks: &mut Vec<Task>,
        limit: usize,
    ) -> Result<(), IngressError> {
        let mut required = fold.arguments.len().saturating_add(2);
        let mut peers = Vec::new();
        let mut signatures = Vec::new();
        for member in &fold.members {
            self.tick()?;
            required = required
                .saturating_add(fold.members.len())
                .saturating_add(member.domains.len())
                .saturating_add(member.case.branches.len())
                .saturating_add(2);
            reserve(&mut peers, self.limits.max_context_depth)?;
            peers.push((member.name.clone(), member.self_type.clone()));
            reserve(&mut signatures, self.limits.max_lambda_bindings)?;
            signatures.push((member.parameters.clone(), member.case.result));
        }
        if tasks.len().saturating_add(required) > limit {
            return Err(IngressError::ResourceLimit {
                resource: IngressResource::PendingTasks,
                limit,
                observed: tasks.len().saturating_add(required),
            });
        }
        tasks
            .try_reserve(required)
            .map_err(|_| IngressError::AllocationFailure {
                resource: IngressResource::PendingTasks,
                requested: tasks.len().saturating_add(required),
            })?;
        tasks.push(Task::Apply(fold.arguments.len()));
        tasks.extend(fold.arguments.into_iter().rev().map(Task::Visit));
        tasks.push(Task::MutualLambdas {
            group: fold.group,
            selected: fold.selected,
            signatures,
        });
        for member in fold.members.into_iter().rev() {
            for (name, type_) in &peers {
                tasks.push(Task::Lam {
                    name: name.clone(),
                    type_: type_.clone(),
                    info: BinderInfo::Default,
                });
            }
            for domain in member.domains {
                tasks.push(Task::Lam {
                    name: Name::anonymous(),
                    type_: domain,
                    info: BinderInfo::Default,
                });
            }
            self.schedule_constructor_case(member.case, tasks, limit)?;
        }
        Ok(())
    }

    fn schedule_constructor_case(
        &mut self,
        case: variants::Case,
        tasks: &mut Vec<Task>,
        limit: usize,
    ) -> Result<(), IngressError> {
        let required = case.branches.len().saturating_add(2);
        if tasks.len().saturating_add(required) > limit {
            return Err(IngressError::ResourceLimit {
                resource: IngressResource::PendingTasks,
                limit,
                observed: tasks.len().saturating_add(required),
            });
        }
        tasks
            .try_reserve(required)
            .map_err(|_| IngressError::AllocationFailure {
                resource: IngressResource::PendingTasks,
                requested: tasks.len().saturating_add(required),
            })?;
        tasks.push(Task::ConstructorCase {
            name: case.name,
            result: case.result,
            branches: case.branches.len(),
        });
        tasks.extend(
            case.branches
                .into_iter()
                .rev()
                .map(|value| Task::VisitFixedLambdas {
                    value,
                    remaining: 1,
                    boxed_result: case.boxed_result,
                }),
        );
        tasks.push(Task::Visit(case.major));
        Ok(())
    }

    fn spine(&mut self, expr: &Expr) -> Result<(Expr, Vec<Expr>), IngressError> {
        let mut head = expr.clone();
        let mut args = Vec::new();
        loop {
            self.tick()?;
            match head.node() {
                ExprNode::App { f, a } => {
                    let observed = args.len().saturating_add(1);
                    if observed > self.limits.max_application_args {
                        return Err(IngressError::ResourceLimit {
                            resource: IngressResource::ApplicationArguments,
                            limit: self.limits.max_application_args,
                            observed,
                        });
                    }
                    args.try_reserve(1)
                        .map_err(|_| IngressError::AllocationFailure {
                            resource: IngressResource::ApplicationArguments,
                            requested: observed,
                        })?;
                    args.push(a.clone());
                    head = f.clone();
                }
                ExprNode::MData { expr, .. } => head = expr.clone(),
                _ => break,
            }
        }
        args.reverse();
        Ok((head, args))
    }

    pub(super) fn callables<'b>(
        &'b self,
        functions: &'b [FunctionBinding],
    ) -> CallableBindings<'b> {
        CallableBindings {
            functions,
            lambdas: &self.lambdas,
            bool_cases: &self.cases,
            nat_cases: &self.nat_cases,
            constructor_cases: &self.variant_cases,
            empty_cases: &self.empty_cases,
        }
    }
}
fn reserve<T>(v: &mut Vec<T>, limit: usize) -> Result<(), IngressError> {
    let observed = v.len().saturating_add(1);
    if observed > limit {
        return Err(IngressError::ResourceLimit {
            resource: IngressResource::ProgramTables,
            limit,
            observed,
        });
    }
    v.try_reserve(1)
        .map_err(|_| IngressError::AllocationFailure {
            resource: IngressResource::ProgramTables,
            requested: observed,
        })
}
fn pop(values: &mut Vec<Expr>) -> Result<Expr, IngressError> {
    values
        .pop()
        .ok_or_else(|| unsupported("runtime preparation stack"))
}
fn unsupported(kind: &'static str) -> IngressError {
    IngressError::UnsupportedNode { kind }
}
fn name(s: &str) -> Name {
    crate::spelled::name(s)
}
fn scalar_type(expr: &Expr) -> Option<ValueType> {
    match expr.node() {
        ExprNode::Const { name: n, levels } if levels.is_empty() => {
            if n == &name("Nat") {
                Some(ValueType::Nat)
            } else if n == &name("String") {
                Some(ValueType::String)
            } else if n == &name("Float") {
                Some(ValueType::Float)
            } else if n == &name("Float32") {
                Some(ValueType::Float32)
            } else if n == &name("UInt32") {
                Some(ValueType::UInt32)
            } else if n == &name("UInt64") {
                Some(ValueType::UInt64)
            } else if n == &name("Bool") {
                Some(ValueType::Bool)
            } else {
                None
            }
        }
        _ => None,
    }
}
fn result_ownership(result: ValueType) -> CallableResultOwnership {
    match result {
        ValueType::Unit | ValueType::Bool | ValueType::UInt32 => CallableResultOwnership::Scalar,
        ValueType::Nat => CallableResultOwnership::OwnedOrScalar,
        ValueType::Abi => CallableResultOwnership::Erased,
        _ => CallableResultOwnership::Owned,
    }
}

/// Purely syntactic template classification. Inspect the whole parameter
/// telescope, including type parameters accepted by a runtime callback.
/// This does not turn a compilation refusal into success. Every template is
/// still admitted, and each concrete evaluation must compile and execute.
pub(super) fn is_template(definition: &DefinitionVal) -> bool {
    if !definition.base.level_params.is_empty() {
        return true;
    }
    let mut type_ = &definition.base.type_;
    loop {
        match type_.node() {
            ExprNode::MData { expr, .. } => type_ = expr,
            ExprNode::Sort { .. } => return true,
            ExprNode::ForallE {
                binder_type,
                binder_info,
                body,
                ..
            } => {
                if *binder_info == BinderInfo::InstImplicit
                    || type_constructor_kind(binder_type)
                    || polymorphic_callback_kind(binder_type)
                {
                    return true;
                }
                type_ = body;
            }
            _ => return false,
        }
    }
}
/// A record can hide a type-polymorphic method behind an ordinary explicit
/// parameter or result. Discover that requirement from admitted field types,
/// before deciding whether this declaration is a standalone executable entry.
pub(super) fn is_record_template(
    environment: &Environment,
    definition: &DefinitionVal,
    limits: IngressLimits,
) -> Result<bool, IngressError> {
    Preparation::new(environment, limits).contains_generic_record(&definition.base.type_)
}
fn polymorphic_callback_kind(mut type_: &Expr) -> bool {
    loop {
        match type_.node() {
            ExprNode::MData { expr, .. } => type_ = expr,
            ExprNode::ForallE {
                binder_type, body, ..
            } => {
                if type_constructor_kind(binder_type) {
                    return true;
                }
                type_ = body;
            }
            _ => return false,
        }
    }
}
fn type_constructor_kind(mut type_: &Expr) -> bool {
    loop {
        match type_.node() {
            ExprNode::MData { expr, .. } => type_ = expr,
            ExprNode::ForallE { body, .. } => type_ = body,
            ExprNode::Sort { .. } => return true,
            _ => return false,
        }
    }
}

#[cfg(test)]
mod templates;

#[cfg(test)]
mod late_types_tests;

#[cfg(test)]
mod annotation_tests;

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn long_application_spines_are_prepared_once_and_remain_bounded() {
        let environment = Environment::new();
        let mut limits = IngressLimits {
            max_nodes: 15_000,
            max_application_args: 4_000,
            ..IngressLimits::default()
        };
        let expression = (0..3_000).fold(Expr::const_(name("f"), vec![]), |f, _| {
            Expr::app(f, Expr::const_(name("x"), vec![]))
        });
        let mut preparation = Preparation::new(&environment, limits);
        assert_eq!(preparation.expression(&expression).unwrap(), expression);
        assert!(
            preparation.visited < 13_000,
            "projection discovery adds one linear pass, not a quadratic spine rewalk"
        );
        limits.max_nodes = 50;
        assert!(matches!(
            Preparation::new(&environment, limits).expression(&expression),
            Err(IngressError::ResourceLimit {
                resource: IngressResource::Nodes,
                ..
            })
        ));
    }
    #[test]
    fn a_familiar_recursor_name_does_not_supply_admission_authority() {
        let environment = Environment::new();
        let motive = Expr::lam(
            name("b"),
            Expr::const_(name("Bool"), vec![]),
            Expr::const_(name("Nat"), vec![]),
            BinderInfo::Default,
        );
        let expression = [
            motive,
            Expr::const_(name("x"), vec![]),
            Expr::const_(name("y"), vec![]),
            Expr::const_(name("Bool.true"), vec![]),
        ]
        .into_iter()
        .fold(
            Expr::const_(name("Bool.rec"), vec![Level::one()]),
            Expr::app,
        );
        assert!(matches!(
            Preparation::new(&environment, IngressLimits::default()).expression(&expression),
            Err(IngressError::UnsupportedNode {
                kind: "noncanonical Boolean recursor"
            })
        ));
    }

    #[test]
    fn overapplied_bool_rec_distributes_operands_into_lazy_branches_before_joining() {
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(Budget::for_stack_bytes(
            2 * 1024 * 1024,
        )))
        .unwrap()
        .into_complete()
        .unwrap();
        let bool_ty = Expr::const_(name("Bool"), vec![]);
        let nat_ty = Expr::const_(name("Nat"), vec![]);
        let arrow =
            |dom: Expr, cod: Expr| Expr::forall_e(Name::anonymous(), dom, cod, BinderInfo::Default);
        let lam =
            |dom: Expr, body: Expr| Expr::lam(Name::anonymous(), dom, body, BinderInfo::Default);
        let b = |i| Expr::bvar(i).unwrap();

        // Motive `fun (_ : Bool) => Bool -> Nat -> Nat`, overapplied to `Bool.false`.
        // False branch has strict work (`let paid := Nat.add 1 2`) before its inner
        // `Nat -> Nat` lambda (staged), while true branch is a flat 2-arg lambda.
        let motive = lam(
            bool_ty.clone(),
            arrow(bool_ty.clone(), arrow(nat_ty.clone(), nat_ty.clone())),
        );
        let strict_staged_no = lam(
            bool_ty.clone(),
            Expr::let_e(
                name("paid"),
                nat_ty.clone(),
                Expr::app(
                    Expr::app(Expr::const_(name("Nat.add"), vec![]), nat::literal(1)),
                    nat::literal(2),
                ),
                lam(
                    nat_ty.clone(),
                    Expr::app(Expr::app(Expr::const_(name("Nat.add"), vec![]), b(0)), b(1)),
                ),
                false,
            ),
        );
        let flat_yes = lam(bool_ty.clone(), lam(nat_ty.clone(), b(0)));
        let overapplied = [
            motive.clone(),
            strict_staged_no.clone(),
            flat_yes.clone(),
            Expr::const_(name("Bool.false"), vec![]),
            Expr::const_(name("Bool.false"), vec![]),
        ]
        .into_iter()
        .fold(
            Expr::const_(name("Bool.rec"), vec![Level::one()]),
            Expr::app,
        );

        let mut prep = Preparation::new(engine.environment(), IngressLimits::default());
        let prepared = prep.expression(&overapplied).unwrap();
        let residual = prep
            .value_type(&arrow(nat_ty.clone(), nat_ty.clone()))
            .unwrap()
            .unwrap();
        assert_eq!(prep.cases.len(), 1);
        assert_eq!(
            prep.cases[0].result, residual,
            "overapplied Bool.rec must join at the residual `Nat -> Nat` interface"
        );
        let (head, _) = prep.spine(&prepared).unwrap();
        assert_eq!(head, Expr::const_(prep.cases[0].name.clone(), vec![]));

        // Noncanonical environment still refuses overapplied Bool.rec.
        assert!(matches!(
            Preparation::new(&Environment::new(), IngressLimits::default())
                .expression(&overapplied),
            Err(IngressError::UnsupportedNode {
                kind: "noncanonical Boolean recursor"
            })
        ));
    }
}
