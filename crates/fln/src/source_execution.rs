//! Admission-only source commands share the execution stream, but never acquire
//! fabricated VM results. Module visibility includes every generated constant,
//! constructor telescope, projection, recursor rule and retained theorem proof.
use super::*;
use fln_core::fast_map::FastSet;
use fln_env::constants::ConstantVal;

// Minimal Init.Prelude declarations for the native source runner.
const AUTO_PARAM_QUOTATION_SEED: &str = "\
structure Array.{u} (α : Type u) where\n\
  toList : List α\n\
structure String.Pos.Raw where\n\
  byteIdx : Nat\n\
structure Substring.Raw where\n\
  str : String\n\
  startPos : String.Pos.Raw\n\
  stopPos : String.Pos.Raw\n\
inductive Lean.Name where\n\
  | anonymous\n\
  | str (pre : Lean.Name) (str : String)\n\
  | num (pre : Lean.Name) (i : Nat)\n\
inductive Lean.SourceInfo where\n\
  | original (leading : Substring.Raw) (pos : String.Pos.Raw) (trailing : Substring.Raw) (endPos : String.Pos.Raw)\n\
  | synthetic (pos : String.Pos.Raw) (endPos : String.Pos.Raw) (canonical : Bool)\n\
  | none\n\
inductive Lean.Syntax.Preresolved where\n\
  | namespace (ns : Lean.Name)\n\
  | decl (name : Lean.Name) (fields : List String)\n\
inductive Lean.Syntax where\n\
  | missing\n\
  | node (info : Lean.SourceInfo) (kind : Lean.Name) (args : Array Lean.Syntax)\n\
  | atom (info : Lean.SourceInfo) (val : String)\n\
  | ident (info : Lean.SourceInfo) (rawVal : Substring.Raw) (val : Lean.Name) (preresolved : List Lean.Syntax.Preresolved)\n\
abbrev autoParam.{u} (α : Sort u) (tactic : Lean.Syntax) : Sort u := α\n";

impl Engine {
    /// Extend a fresh source seed with the quotation declarations used by
    /// `fln run`. A deferred tactic default such as a field's `:= by rfl`
    /// needs a checked `Lean.Syntax` value and an `autoParam` binder.
    ///
    /// This is an explicit, ordinary source admission. The original engine
    /// stays unchanged. Engines that already import Init should use their
    /// imported declarations instead of redeclaring these names.
    pub fn admit_auto_param_quotations(
        &self,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<Self>, SourceCheckError> {
        self.check_source_files(
            &[AUTO_PARAM_QUOTATION_SEED.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        )
        .map(|outcome| outcome.map_complete(|checked| checked.engine))
    }
}

enum Part<'a> {
    Declared(&'a Name),
    Expression(&'a Expr),
    Reference(&'a Name),
}

fn constant<'a>(
    base: &'a ConstantVal,
    visit: &mut impl FnMut(Part<'a>) -> Result<(), EngineExecutionError>,
) -> Result<(), EngineExecutionError> {
    visit(Part::Declared(&base.name))?;
    visit(Part::Expression(&base.type_))
}

/// Source currently emits definitions, theorems and inductive blocks. Cover the
/// complete declaration enum so adding another admission consumer cannot omit
/// its dependency edges or silently grant sibling-module access.
fn parts<'a>(
    declaration: &'a Declaration,
    visit: &mut impl FnMut(Part<'a>) -> Result<(), EngineExecutionError>,
) -> Result<(), EngineExecutionError> {
    match declaration {
        Declaration::Axiom(value) => constant(&value.base, visit)?,
        Declaration::Defn(value) => {
            constant(&value.base, visit)?;
            visit(Part::Expression(&value.value))?;
            for name in &value.all {
                visit(Part::Reference(name))?;
            }
        }
        Declaration::Thm(value) => {
            constant(&value.base, visit)?;
            visit(Part::Expression(&value.value))?;
            for name in &value.all {
                visit(Part::Reference(name))?;
            }
        }
        Declaration::Opaque(value) => {
            constant(&value.base, visit)?;
            visit(Part::Expression(&value.value))?;
            for name in &value.all {
                visit(Part::Reference(name))?;
            }
        }
        Declaration::Mutual(values) => {
            for value in values {
                constant(&value.base, visit)?;
                visit(Part::Expression(&value.value))?;
                for name in &value.all {
                    visit(Part::Reference(name))?;
                }
            }
        }
        Declaration::Quotient(values) => {
            for value in values {
                constant(&value.base, visit)?;
            }
        }
        Declaration::Inductive(block) => {
            for family in &block.types {
                constant(&family.base, visit)?;
                for name in family.all.iter().chain(&family.ctors) {
                    visit(Part::Reference(name))?;
                }
            }
            for constructor in &block.ctors {
                constant(&constructor.base, visit)?;
                visit(Part::Reference(&constructor.induct))?;
            }
            for recursor in &block.recursors {
                constant(&recursor.base, visit)?;
                for name in &recursor.all {
                    visit(Part::Reference(name))?;
                }
                for rule in &recursor.rules {
                    visit(Part::Reference(&rule.ctor))?;
                    visit(Part::Expression(&rule.rhs))?;
                }
            }
        }
    }
    Ok(())
}

/// What the warnings and linters after a stream ask of a declaration's terms.
pub(super) struct Terms {
    /// [`uses_sorry`]; an error is the size of an allocation that failed.
    uses_sorry: Result<bool, usize>,
    /// Whether one of its values applies a well-founded fixpoint
    /// ([`unused_variables::applies_well_founded_fixpoint`]).
    pub(super) applies_fixpoint: bool,
}

impl Terms {
    pub(super) fn uses_sorry(&self) -> Result<bool, EngineExecutionError> {
        self.uses_sorry.map_err(sorry_walk_failure)
    }

    fn of(declaration: &Declaration) -> Self {
        let sorry = Name::from_components(["sorryAx"]);
        let values: Vec<&Expr> = match declaration {
            Declaration::Defn(value) => vec![&value.value],
            Declaration::Thm(value) => vec![&value.value],
            Declaration::Opaque(value) => vec![&value.value],
            Declaration::Mutual(values) => values.iter().map(|value| &value.value).collect(),
            Declaration::Axiom(_) | Declaration::Quotient(_) | Declaration::Inductive(_) => {
                Vec::new()
            }
        };
        Self {
            uses_sorry: mentions_in(declaration, &sorry),
            applies_fixpoint: values
                .into_iter()
                .any(unused_variables::applies_well_founded_fixpoint),
        }
    }

    /// Those of each of `declarations`, read on up to `workers` threads besides this one.
    pub(super) fn of_all(declarations: &mut [(usize, &Declaration)], workers: usize) -> Vec<Self> {
        shares::in_shares(declarations, workers, 64, |share| {
            share
                .iter()
                .map(|(_, declaration)| Self::of(declaration))
                .collect::<Vec<_>>()
        })
        .into_iter()
        .flatten()
        .collect()
    }
}

fn sorry_walk_failure(requested: usize) -> EngineExecutionError {
    EngineExecutionError::AllocationFailure {
        resource: "sorry detection worklist",
        requested,
    }
}

/// Whether `declaration` mentions `sorryAx` anywhere, the pin's `Declaration.hasSorry`
/// (`Lean/Util/Sorry.lean`), which decides its "declaration uses `sorry`" warning
/// (`warnIfUsesSorry`, `Lean/AddDecl.lean`).
///
/// Unbudgeted, as the pin's is: the walk visits each distinct node of a declaration the
/// kernel already admitted once. It must not spend the command's ingress budget, or a
/// small one would stop here rather than at the preparation it bounds.
pub(super) fn uses_sorry(declaration: &Declaration) -> Result<bool, EngineExecutionError> {
    mentions_in(declaration, &Name::from_components(["sorryAx"])).map_err(sorry_walk_failure)
}

/// Whether `constant` occurs in a term of `declaration`. An error is as [`mentions`] has it.
fn mentions_in(declaration: &Declaration, constant: &Name) -> Result<bool, usize> {
    let mut found = Ok(false);
    let mut seen = FastSet::default();
    let visited = parts(declaration, &mut |part| {
        if let Part::Expression(expr) = part
            && found == Ok(false)
        {
            found = mentions(expr, constant, &mut seen);
        }
        Ok(())
    });
    debug_assert!(visited.is_ok(), "the visitor never fails");
    found
}

/// Whether `constant` occurs in `expr`, outside the nodes in `seen`, to which it adds those it
/// visits. An error is the size of an allocation that failed.
fn mentions<'a>(
    expr: &'a Expr,
    constant: &Name,
    seen: &mut FastSet<*const ExprNode>,
) -> Result<bool, usize> {
    let mut pending: Vec<&'a Expr> = vec![expr];
    while let Some(expr) = pending.pop() {
        let node = expr.node();
        // A leaf is looked at faster than it is looked up.
        match node {
            ExprNode::Const { name, .. } => {
                if name == constant {
                    return Ok(true);
                }
                continue;
            }
            ExprNode::BVar { .. }
            | ExprNode::FVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Lit { .. } => continue,
            _ => {}
        }
        seen.try_reserve(1).map_err(|_| seen.len() + 1)?;
        if !seen.insert(std::ptr::from_ref(node)) {
            continue;
        }
        pending.try_reserve(3).map_err(|_| pending.len() + 3)?;
        match node {
            ExprNode::App { f, a } => pending.extend([a, f]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => pending.extend([body, binder_type]),
            ExprNode::LetE {
                type_, value, body, ..
            } => pending.extend([body, value, type_]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
            _ => {}
        }
    }
    Ok(false)
}

fn collect_constant_info_sorry_edges(
    info: &ConstantInfo,
    out: &mut Vec<Name>,
    spent: &mut usize,
) -> Result<(), EngineExecutionError> {
    let mut references = |expr: &Expr, pending: &mut Vec<Name>| {
        let mut found = BTreeSet::new();
        collect_constant_references(expr, &mut found, spent, usize::MAX).map_err(|error| {
            match error {
                ConstantReferenceCollectionError::PresentationLimit { observed, limit } => {
                    EngineExecutionError::SourceDependencyPresentationLimit { observed, limit }
                }
                ConstantReferenceCollectionError::AllocationFailure { requested } => {
                    EngineExecutionError::AllocationFailure {
                        resource: "evaluation sorry dependency worklist",
                        requested,
                    }
                }
            }
        })?;
        pending.extend(found);
        Ok::<(), EngineExecutionError>(())
    };
    match info {
        ConstantInfo::Axiom(fln_env::constants::AxiomVal { base, .. })
        | ConstantInfo::Ctor(fln_env::constants::ConstructorVal { base, .. })
        | ConstantInfo::Rec(fln_env::constants::RecursorVal { base, .. }) => {
            references(&base.type_, out)
        }
        ConstantInfo::Defn(value) => {
            references(&value.base.type_, out)?;
            references(&value.value, out)
        }
        ConstantInfo::Thm(value) => {
            references(&value.base.type_, out)?;
            references(&value.value, out)
        }
        ConstantInfo::Opaque(value) => {
            references(&value.base.type_, out)?;
            references(&value.value, out)
        }
        ConstantInfo::Induct(value) => {
            references(&value.base.type_, out)?;
            out.extend(value.ctors.iter().cloned());
            Ok(())
        }
        ConstantInfo::Quot(_) => Ok(()),
    }
}

/// Compute the exact set of constants in a closed base `Environment` that
/// transitively reach `sorryAx` under the identical edge set traversed by
/// [`evaluation_depends_on_sorry`]. Computed once when sealing a `fln.baseimg/1`
/// image so warm `#eval` never decodes sorry-free imported constants.
pub(crate) fn compute_sorry_dependent_base_names(
    env: &Environment,
) -> Result<BTreeSet<Name>, EngineExecutionError> {
    let sorry = Name::from_components(["sorryAx"]);
    let mut reverse_edges: std::collections::HashMap<Name, Vec<Name>> =
        std::collections::HashMap::new();
    let mut edges = Vec::new();
    let mut spent = 0usize;
    for (name, info) in env.constants() {
        edges.clear();
        // An omitted edge can turn a reachable sorryAx into a false negative
        // on every subsequent load. Publish only a complete index.
        collect_constant_info_sorry_edges(info, &mut edges, &mut spent)?;
        for target in edges.drain(..) {
            reverse_edges.entry(target).or_default().push(name.clone());
        }
    }
    let mut dependents = BTreeSet::new();
    let mut queue = Vec::new();
    if env.contains(&sorry) {
        dependents.insert(sorry.clone());
    }
    queue.push(sorry);
    while let Some(node) = queue.pop() {
        if let Some(callers) = reverse_edges.get(&node) {
            for caller in callers {
                if dependents.insert(caller.clone()) {
                    queue.push(caller.clone());
                }
            }
        }
    }
    Ok(dependents)
}

/// Whether evaluating `declarations` depends on `sorryAx`: the pin's `collectAxioms` test before
/// `#eval` runs anything (`addAndCompileExprForEval`, vendored
/// `Lean/Elab/BuiltinEvalCommand.lean:104-113`). That walk follows every constant reached, through
/// an axiom's, a constructor's and a recursor's type, a definition's, theorem's and opaque's type
/// and value, and an inductive's type and constructors (`Lean/Util/CollectAxioms.lean:52-61`).
///
/// Inspect reached imported bodies as well as local ones. A module name is not
/// evidence of its axiom dependencies, and a public interface may hide a body
/// that execution reads from its separately checked private import. The visited
/// set belongs to this immutable engine snapshot and this walk only, so neither
/// recursive dependencies nor repeated references cause repeated traversal, and
/// a similarly named declaration in another environment cannot reuse a result.
/// Unbudgeted, as [`uses_sorry`] is; compiler limits still apply at ingress.
pub(super) fn evaluation_depends_on_sorry<'a>(
    engine: &Engine,
    declarations: impl IntoIterator<Item = &'a Declaration>,
) -> Result<bool, EngineExecutionError> {
    let sorry = Name::from_components(["sorryAx"]);
    let mut spent = 0;
    let mut pending = Vec::new();
    let mut references = |expr: &Expr, pending: &mut Vec<Name>| {
        let mut found = BTreeSet::new();
        collect_constant_references(expr, &mut found, &mut spent, usize::MAX).map_err(|error| {
            match error {
                ConstantReferenceCollectionError::PresentationLimit { observed, limit } => {
                    EngineExecutionError::SourceDependencyPresentationLimit { observed, limit }
                }
                ConstantReferenceCollectionError::AllocationFailure { requested } => {
                    EngineExecutionError::AllocationFailure {
                        resource: "evaluation sorry dependency worklist",
                        requested,
                    }
                }
            }
        })?;
        pending.extend(found);
        Ok::<(), EngineExecutionError>(())
    };
    for declaration in declarations {
        parts(declaration, &mut |part| match part {
            Part::Expression(expr) => references(expr, &mut pending),
            Part::Reference(name) => {
                pending.push(name.clone());
                Ok(())
            }
            Part::Declared(_) => Ok(()),
        })?;
    }
    let mut seen = BTreeSet::new();
    while let Some(name) = pending.pop() {
        if name == sorry {
            return Ok(true);
        }
        if !seen.insert(name.clone()) {
            continue;
        }
        if let Some(depends) = engine.sealed_sorry_dependency(&name) {
            if depends {
                return Ok(true);
            }
            continue;
        }
        if let Some(info) = engine
            .execution_dependency(&name)
            .map_err(EngineExecutionError::Ingress)?
        {
            collect_constant_info_sorry_edges(info, &mut pending, &mut spent)?;
        }
    }
    Ok(false)
}

fn published(
    subjects: &SourceModuleVisibilitySubjects<'_>,
    visit: &mut impl FnMut(&Declaration, usize) -> Result<(), EngineExecutionError>,
) -> Result<(), EngineExecutionError> {
    for (execution, &owner) in subjects
        .completed
        .executions
        .iter()
        .zip(subjects.execution_owners)
    {
        visit(&execution.declaration, owner)?;
    }
    let mut previous = None;
    for command in &subjects.completed.source_admissions {
        if previous.is_some_and(|index| index >= command.command_index) {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "source admission indices are not strictly increasing",
            });
        }
        previous = Some(command.command_index);
        let Some(&owner) = subjects.command_owners.get(command.command_index) else {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "source admission escaped its command ownership table",
            });
        };
        for admission in &command.admission.admissions {
            visit(&admission.declaration, owner)?;
        }
    }
    Ok(())
}

fn tick(spent: &mut usize, limit: usize) -> Result<(), EngineExecutionError> {
    *spent = spent.saturating_add(1);
    if *spent > limit {
        Err(EngineExecutionError::SourceDependencyPresentationLimit {
            observed: *spent,
            limit,
        })
    } else {
        Ok(())
    }
}

pub(super) fn verify_declarations(
    modules: &[SourceModuleInput<'_>],
    subjects: SourceModuleVisibilitySubjects<'_>,
    visible: &[u64],
    words: usize,
    limit: usize,
) -> Result<(), EngineExecutionError> {
    let mut owners = BTreeMap::new();
    let mut spent = 0;
    published(&subjects, &mut |declaration, owner| {
        if owner >= modules.len() {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "source admission names an unknown module",
            });
        }
        parts(declaration, &mut |part| {
            if let Part::Declared(name) = part {
                tick(&mut spent, limit)?;
                if owners.insert(name.clone(), owner).is_some() {
                    return Err(EngineExecutionError::UnexpectedPublication {
                        detail: "source stream published a duplicate constant",
                    });
                }
            }
            Ok(())
        })
    })?;
    let mut check = |declaration: &Declaration, owner: usize| {
        let mut name = None;
        let mut references = BTreeSet::new();
        parts(declaration, &mut |part| {
            match part {
                Part::Declared(current) => {
                    name.get_or_insert_with(|| current.clone());
                }
                Part::Reference(referenced) => {
                    tick(&mut spent, limit)?;
                    references.insert(referenced.clone());
                }
                Part::Expression(expr) => {
                    collect_constant_references(expr, &mut references, &mut spent, limit).map_err(
                        |error| match error {
                            ConstantReferenceCollectionError::PresentationLimit {
                                observed,
                                limit,
                            } => EngineExecutionError::SourceDependencyPresentationLimit {
                                observed,
                                limit,
                            },
                            ConstantReferenceCollectionError::AllocationFailure { requested } => {
                                EngineExecutionError::AllocationFailure {
                                    resource: "source declaration dependency worklist",
                                    requested,
                                }
                            }
                        },
                    )?;
                }
            }
            Ok(())
        })?;
        let name = name.ok_or(EngineExecutionError::UnexpectedPublication {
            detail: "source admission has no constants",
        })?;
        for referenced in references {
            let Some(&referenced_owner) = owners.get(&referenced) else {
                continue;
            };
            let bit = 1_u64 << (referenced_owner % u64::BITS as usize);
            if visible[owner * words + referenced_owner / u64::BITS as usize] & bit == 0 {
                return Err(EngineExecutionError::SourceModuleVisibility {
                    module: modules[owner].name.clone(),
                    declaration: name,
                    referenced,
                    owner: modules[referenced_owner].name.clone(),
                });
            }
        }
        Ok(())
    };
    published(&subjects, &mut check)?;
    for (query, &owner) in subjects.checks.iter().zip(subjects.check_owners) {
        check(&query.declaration, owner)?;
    }
    Ok(())
}

/// Accumulated stream output from `native_decide` evaluations in one `lean`-presented command.
pub(super) struct NativeCaptureBuffer {
    pub(super) text: String,
    pub(super) used_bytes: usize,
    pub(super) follows_output: bool,
}

impl NativeCaptureBuffer {
    pub(super) fn new(
        used_bytes: usize,
        follows_output: bool,
    ) -> std::sync::Arc<std::sync::Mutex<Self>> {
        std::sync::Arc::new(std::sync::Mutex::new(Self {
            text: String::new(),
            used_bytes,
            follows_output,
        }))
    }
}

/// `native_decide`'s evaluator for one source command (`fln_elab::native`). The command's own
/// engine admits the elaborator's closed `Bool` definition into a scratch successor, compiles it
/// and runs it on Golem through the door `#eval`'s values use, and discards the successor: the
/// pin's `addAndCompile` and `evalConst` under `withoutModifyingEnv` (vendored
/// `Lean/Meta/Native.lean:43-69`). It decides nothing about the proposition itself.
pub(super) struct CommandEvaluator {
    engine: Engine,
    options: KVMap,
    limits: EngineExecutionLimits,
    capture: Option<std::sync::Arc<std::sync::Mutex<NativeCaptureBuffer>>>,
}

impl CommandEvaluator {
    /// The provider a command's scope carries, for `engine` as the command finds it.
    pub(super) fn provider(
        engine: &Engine,
        options: &KVMap,
        limits: EngineExecutionLimits,
        capture: Option<std::sync::Arc<std::sync::Mutex<NativeCaptureBuffer>>>,
    ) -> fln_elab::native::NativeProvider {
        fln_elab::native::NativeProvider(std::sync::Arc::new(Self {
            engine: engine.clone(),
            options: options.clone(),
            limits,
            capture,
        }))
    }
}

fn native_capture_failure(
    error: fln_rt::obj::StdoutCaptureError,
) -> fln_elab::native::NativeEvaluation {
    use fln_elab::native::NativeEvaluation;
    match source_evaluation::capture_failure::<()>(error) {
        Outcome::Inconclusive(reason) => NativeEvaluation::Inconclusive(reason),
        Outcome::InternalFault(fault) => NativeEvaluation::InternalFault(fault),
        Outcome::Complete(()) => NativeEvaluation::InternalFault(InternalFault::new(
            "native evaluation",
            "stdout capture error produced complete outcome",
        )),
    }
}

impl fln_elab::native::NativeEvaluator for CommandEvaluator {
    fn evaluate_bool(
        &self,
        definition: &fln_env::constants::DefinitionVal,
    ) -> fln_elab::native::NativeEvaluation {
        use fln_elab::native::NativeEvaluation;
        let capture = if let Some(sink) = &self.capture {
            let used_bytes = match sink.lock() {
                Ok(guard) => guard.used_bytes,
                Err(_) => {
                    return NativeEvaluation::InternalFault(InternalFault::new(
                        "native evaluation",
                        "native capture buffer mutex poisoned",
                    ));
                }
            };
            let remaining = self
                .limits
                .max_evaluation_output_bytes
                .saturating_sub(used_bytes);
            let allowance = remaining.min(LEAN_EVALUATION_STDOUT_LIMIT);
            match fln_rt::obj::StdoutCapture::begin_evaluation(allowance) {
                Ok(capture) => Some(capture),
                Err(error) => return native_capture_failure(error),
            }
        } else {
            None
        };
        let executed = self.engine.execute_definition_entry(
            Declaration::Defn(definition.clone()),
            &self.options,
            self.limits,
            source_evaluation::Entry::Value,
        );
        let captured = capture.map(fln_rt::obj::StdoutCapture::finish);
        if let Some(error) = captured.as_ref().and_then(|captured| captured.error) {
            return native_capture_failure(error);
        }
        let execution = match executed {
            Ok(Outcome::Complete(execution)) => execution,
            Ok(Outcome::Inconclusive(reason)) => return NativeEvaluation::Inconclusive(reason),
            Ok(Outcome::InternalFault(fault)) => return NativeEvaluation::InternalFault(fault),
            Err(EngineExecutionError::Ingress(IngressError::NoncomputableDependency { name })) => {
                return NativeEvaluation::NoncomputableDependency(name);
            }
            // This engine's compiler covers a subset of the pin's: a refusal here is its own
            // limit, never the pin's `addAndCompile` error.
            Err(error) if source_check::classify(&error).0 == "internal-fault" => {
                return NativeEvaluation::InternalFault(InternalFault::new(
                    "native evaluation",
                    error.to_string(),
                ));
            }
            Err(error) => return NativeEvaluation::Unsupported(error.to_string()),
        };
        let value = match &execution.exit {
            VmExit::Returned(_) => match closed_vm_value(&execution.exit) {
                Ok(Some(ClosedVmValue::Scalar(1))) => true,
                Ok(Some(ClosedVmValue::Scalar(0))) => false,
                other => {
                    return NativeEvaluation::InternalFault(InternalFault::new(
                        "native evaluation",
                        format!("a closed `Bool` definition returned {other:?}"),
                    ));
                }
            },
            // The pin's `panic` reports and continues with the default value; Golem stops.
            VmExit::Panicked { message, .. } => {
                return NativeEvaluation::Unsupported(format!(
                    "the evaluation panicked (`{message}`), which the pin reports and continues past"
                ));
            }
            VmExit::Refused { refusal, .. } => {
                return NativeEvaluation::Unsupported(format!(
                    "the VM refused the evaluation: {refusal}"
                ));
            }
        };
        if let (Some(sink), Some(finished)) = (&self.capture, captured)
            && !finished.bytes.is_empty()
        {
            let Ok(chunk) = String::from_utf8(finished.bytes) else {
                return NativeEvaluation::InternalFault(InternalFault::new(
                    "native evaluation",
                    "evaluation capture violated its UTF-8 contract",
                ));
            };
            let Ok(mut guard) = sink.lock() else {
                return NativeEvaluation::InternalFault(InternalFault::new(
                    "native evaluation",
                    "native capture buffer mutex poisoned",
                ));
            };
            let Some(next_used) = guard.used_bytes.checked_add(chunk.len()) else {
                return NativeEvaluation::InternalFault(InternalFault::new(
                    "native evaluation",
                    "evaluation output accounting overflow",
                ));
            };
            guard.used_bytes = next_used;
            guard.text.push_str(&chunk);
        }
        NativeEvaluation::Value(value)
    }
}
