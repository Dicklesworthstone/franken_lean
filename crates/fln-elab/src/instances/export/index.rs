//! Exact, bounded indexing for immutable direct instance type telescopes.
//!
//! Telescope variables represent the pin's fresh assignable metavariables and
//! index as Star. Definition, recursor, projection, eta and unknown annotation
//! normalization are explicit unsupported results, never guessed paths. This
//! keeps an exported path independent of later reducibility changes.
//! Local registrations can additionally capture reducible alias keys once;
//! those keys must travel with their lexical registration, never be re-derived.
//! Native registration captures additionally normalize direct reducible
//! telescopes and retain known non-reducible definition heads in that world.
//! Their canonical borrowed-type annotations are transparent to this index,
//! while the admitted expressions retain the annotations for the compiler.
use super::*;
use fln_core::expr::{FVarId, Literal, NatLit};

enum Error {
    Unsupported,
    Registry(InstanceRegistryError),
}
impl From<InstanceRegistryError> for Error {
    fn from(error: InstanceRegistryError) -> Self {
        Self::Registry(error)
    }
}
type Result<T> = std::result::Result<T, Error>;

struct Local {
    id: FVarId,
    type_: Expr,
    binder: BinderInfo,
}
struct Indexer<'a> {
    env: &'a Environment,
    classes: &'a BTreeSet<Name>,
    imported_classes: &'a BTreeMap<Name, imported::ClassParameters>,
    remaining: &'a mut usize,
    locals: Vec<Local>,
    capture_aliases: bool,
    registration: bool,
}

/// The source driver keeps an ascription `(e : T)` as the identity let `let _ : T := e; #0`
/// (inductive.rs `without_ascription`); the pin's elaborated term, which it indexes, is `e`.
fn without_ascription(expr: &Expr) -> Expr {
    let mut expr = expr;
    while let ExprNode::LetE {
        decl_name,
        value,
        body,
        ..
    } = expr.node()
        && decl_name.is_anonymous()
        && matches!(body.node(), ExprNode::BVar { idx: 0 })
    {
        expr = value;
    }
    expr.clone()
}

pub(super) fn derive(
    env: &Environment,
    classes: &BTreeSet<Name>,
    imported_classes: &BTreeMap<Name, imported::ClassParameters>,
    expected_class: Option<&Name>,
    declaration: &Name,
    remaining: &mut usize,
) -> std::result::Result<Option<DerivedIndex>, InstanceRegistryError> {
    let mut indexer = Indexer {
        env,
        classes,
        imported_classes,
        remaining,
        locals: Vec::new(),
        capture_aliases: false,
        registration: false,
    };
    match indexer.instance(expected_class, declaration) {
        Ok(result) => Ok(Some(result)),
        Err(Error::Unsupported) => Ok(None),
        Err(Error::Registry(error)) => Err(error),
    }
}

pub(super) fn derive_local(
    env: &Environment,
    classes: &BTreeSet<Name>,
    imported_classes: &BTreeMap<Name, imported::ClassParameters>,
    declaration: &Name,
    remaining: &mut usize,
) -> std::result::Result<Option<DerivedIndex>, InstanceRegistryError> {
    let mut indexer = Indexer {
        env,
        classes,
        imported_classes,
        remaining,
        locals: Vec::new(),
        capture_aliases: true,
        registration: false,
    };
    match indexer.instance(None, declaration) {
        Ok(result) => Ok(Some(result)),
        Err(Error::Unsupported) => Ok(None),
        Err(Error::Registry(error)) => Err(error),
    }
}

pub(super) fn derive_registration(
    env: &Environment,
    classes: &BTreeSet<Name>,
    imported_classes: &BTreeMap<Name, imported::ClassParameters>,
    declaration: &Name,
    remaining: &mut usize,
) -> std::result::Result<Option<DerivedIndex>, InstanceRegistryError> {
    let mut indexer = Indexer {
        env,
        classes,
        imported_classes,
        remaining,
        locals: Vec::new(),
        capture_aliases: false,
        registration: true,
    };
    match indexer.instance(None, declaration) {
        Ok(result) => Ok(Some(result)),
        Err(Error::Unsupported) => Ok(None),
        Err(Error::Registry(error)) => Err(error),
    }
}

impl Indexer<'_> {
    fn tick(&mut self) -> Result<()> {
        tick(self.remaining).map_err(Error::from)
    }

    /// `mkBorrowedAnnotation` is exactly `mkAnnotation borrowed`: a singleton
    /// boolean-true map (Lean/Compiler/BorrowedAnnotation.lean). `whnfCore`
    /// consumes it before discrimination-tree indexing. Do not generalize this
    /// to arbitrary metadata: in particular, `noindex` has a distinct wildcard
    /// meaning that this bounded registration model does not yet implement.
    fn transparent_metadata(&self, data: &fln_core::options::KVMap) -> bool {
        data.is_empty()
            || (self.registration
                && data.len() == 1
                && data.get_bool(&Name::from_components(["borrowed"]), false))
    }

    fn instance(
        &mut self,
        expected_class: Option<&Name>,
        declaration: &Name,
    ) -> Result<DerivedIndex> {
        self.tick()?;
        let info = self
            .env
            .find(declaration)
            .ok_or_else(|| InstanceRegistryError::UnknownDeclaration(declaration.clone()))?;
        if !instance_declaration_is_supported(info) {
            return Err(InstanceRegistryError::InvalidInstance(declaration.clone()).into());
        }
        let mut target = info.constant_val().type_.clone();
        // The pin's computeSynthOrder treats a generated projection's self
        // binder as ready even when its implicit dictionary parameters are not
        // assigned yet. Establish the exact admitted field/constructor/body
        // identity before granting that exception; a lookalike is insufficient.
        let projection = match info {
            ConstantInfo::Defn(definition) => {
                crate::records::projection::class_projection(self.env, definition, || {
                    tick(self.remaining).map_err(Error::from)
                })?
            }
            ConstantInfo::Thm(theorem) => {
                let definition = fln_env::constants::DefinitionVal {
                    base: theorem.base.clone(),
                    value: theorem.value.clone(),
                    hints: ReducibilityHints::Abbrev,
                    safety: DefinitionSafety::Safe,
                    all: theorem.all.clone(),
                };
                crate::records::projection::class_projection(self.env, &definition, || {
                    tick(self.remaining).map_err(Error::from)
                })?
            }
            _ => None,
        };
        let projection_self = projection
            .filter(|projection| self.classes.contains(&projection.structure))
            .map(|projection| projection.parameters);
        let definition_value = match info {
            ConstantInfo::Defn(definition) => Some(definition.value.clone()),
            ConstantInfo::Thm(theorem) => Some(theorem.value.clone()),
            _ => None,
        };
        if let Some(definition_value) = definition_value {
            let mut value = &definition_value;
            loop {
                self.tick()?;
                match value.node() {
                    ExprNode::Lam { body, .. } => value = body,
                    ExprNode::MData { data, expr } if self.transparent_metadata(data) => {
                        value = expr
                    }
                    ExprNode::App { f, .. } => value = f,
                    ExprNode::Proj { .. } if projection_self.is_none() => {
                        return Err(Error::Unsupported);
                    }
                    _ => break,
                }
            }
        }
        loop {
            self.tick()?;
            if self.registration {
                target = self.registration_head(&target, false)?;
            }
            match target.node() {
                ExprNode::ForallE {
                    binder_type,
                    binder_info,
                    body,
                    ..
                } => {
                    let id = FVarId(Name::num(
                        Name::from_components(["FrankenLean", "exportInstanceIndex"]),
                        self.locals.len() as u64,
                    ));
                    let argument = Expr::fvar(id.clone());
                    let body = body.clone();
                    self.locals.push(Local {
                        id,
                        type_: binder_type.clone(),
                        binder: *binder_info,
                    });
                    target = self.substitute(&body, &argument)?;
                }
                ExprNode::MData { data, expr } if self.transparent_metadata(data) => {
                    target = expr.clone();
                }
                _ => break,
            }
        }
        let (class, _) = self.class_application(&target)?;
        if expected_class.is_some_and(|expected| expected != &class) {
            return Err(InstanceRegistryError::InvalidInstance(declaration.clone()).into());
        }
        let synth_order = self.synth_order(&target, projection_self)?;
        let keys = self.path(&target)?;
        Ok(DerivedIndex { keys, synth_order })
    }

    // Meter the DAG before core capture-preserving substitution allocates it.
    fn walk(&mut self, root: &Expr) -> Result<()> {
        let mut todo = vec![root];
        let mut seen = HashSet::new();
        while let Some(expr) = todo.pop() {
            self.tick()?;
            if !seen.insert(expr.allocation_identity()) {
                continue;
            }
            match expr.node() {
                ExprNode::App { f, a } => todo.extend([f, a]),
                ExprNode::ForallE {
                    binder_type, body, ..
                }
                | ExprNode::Lam {
                    binder_type, body, ..
                } => todo.extend([binder_type, body]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => todo.extend([type_, value, body]),
                ExprNode::Proj { expr, .. } | ExprNode::MData { expr, .. } => todo.push(expr),
                _ => {}
            }
        }
        Ok(())
    }

    fn substitute(&mut self, body: &Expr, argument: &Expr) -> Result<Expr> {
        self.walk(body)?;
        body.subst_loose(0, std::slice::from_ref(argument))
            .map_err(|_| Error::Registry(InstanceRegistryError::Limit))
    }

    fn spine(&mut self, expr: &Expr) -> Result<(Expr, Vec<Expr>)> {
        let mut args = Vec::new();
        let mut head = expr;
        loop {
            self.tick()?;
            match head.node() {
                ExprNode::App { f, a } => {
                    args.push(without_ascription(a));
                    head = f;
                }
                ExprNode::MData { data, expr } if self.transparent_metadata(data) => head = expr,
                ExprNode::MData { .. } => return Err(Error::Unsupported),
                _ => {
                    args.reverse();
                    return Ok((head.clone(), args));
                }
            }
        }
    }

    fn class_application(&mut self, expr: &Expr) -> Result<(Name, Vec<Expr>)> {
        let (head, args) = self.spine(expr)?;
        let ExprNode::Const { name, .. } = head.node() else {
            return Err(Error::Unsupported);
        };
        if !self.classes.contains(name) {
            return Err(Error::Unsupported);
        }
        validate_class(self.env, name)?;
        Ok((name.clone(), args))
    }

    fn local_index(&self, id: &FVarId) -> Result<usize> {
        let LeafView::Num(index) = id.0.leaf_view() else {
            return Err(Error::Unsupported);
        };
        let index = usize::try_from(index).map_err(|_| Error::Unsupported)?;
        self.locals
            .get(index)
            .filter(|local| &local.id == id)
            .map(|_| index)
            .ok_or(Error::Unsupported)
    }

    fn dependencies(&mut self, root: &Expr) -> Result<BTreeSet<usize>> {
        let mut result = BTreeSet::new();
        let mut todo = vec![root];
        let mut seen = HashSet::new();
        while let Some(expr) = todo.pop() {
            self.tick()?;
            if !seen.insert(expr.allocation_identity()) {
                continue;
            }
            match expr.node() {
                ExprNode::FVar { id } => {
                    result.insert(self.local_index(id)?);
                }
                ExprNode::App { f, a } => todo.extend([f, a]),
                ExprNode::ForallE {
                    binder_type, body, ..
                }
                | ExprNode::Lam {
                    binder_type, body, ..
                } => todo.extend([binder_type, body]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => todo.extend([type_, value, body]),
                ExprNode::Proj { expr, .. } | ExprNode::MData { expr, .. } => todo.push(expr),
                ExprNode::MVar { .. } => return Err(Error::Unsupported),
                _ => {}
            }
        }
        Ok(result)
    }

    // The pin's assignMVarsAt also assigns variables in a variable's type.
    fn assign(&mut self, initial: BTreeSet<usize>, assigned: &mut BTreeSet<usize>) -> Result<()> {
        let mut todo: Vec<_> = initial.into_iter().collect();
        while let Some(index) = todo.pop() {
            self.tick()?;
            if assigned.insert(index) {
                let type_ = self.locals[index].type_.clone();
                todo.extend(self.dependencies(&type_)?);
            }
        }
        Ok(())
    }

    fn input_dependencies(&mut self, type_: &Expr) -> Result<BTreeSet<usize>> {
        // computeSynthOrder opens each prerequisite's forall telescope before
        // inspecting the terminal class arguments (Lean/Meta/Instances.lean).
        // Those inner binders are rigid, unlike the instance's outer argument
        // metavariables. Keeping their bound variables here preserves exactly
        // that distinction: dependencies collects only our outer local FVars.
        // Once a prerequisite is selected, synth_order still assigns from its
        // complete original type, including dependencies of these domains.
        let mut target = type_.clone();
        loop {
            self.tick()?;
            if self.registration {
                target = self.registration_head(&target, false)?;
            }
            match target.node() {
                ExprNode::ForallE { body, .. } => target = body.clone(),
                ExprNode::MData { data, expr } if self.transparent_metadata(data) => {
                    target = expr.clone();
                }
                _ => break,
            }
        }
        let (class, args) = self.class_application(&target)?;
        let class_type = self
            .env
            .find(&class)
            .ok_or(Error::Unsupported)?
            .constant_val()
            .type_
            .clone();
        let params = match self.imported_classes.get(&class) {
            Some(parameters) => {
                *self.remaining = self
                    .remaining
                    .checked_sub(parameters.out_params.len() + parameters.out_level_params.len())
                    .ok_or(InstanceRegistryError::Limit)?;
                parameters.clone()
            }
            None => parameters_with_budget(self.env, &class, self.remaining)?,
        };
        let mut outputs = BTreeSet::new();
        for index in params.out_params {
            self.tick()?;
            outputs.insert(index);
        }
        // Lean/Meta/Instances.lean: computeSynthOrder adds semiOutParam
        // positions to the ordinary outputs for readiness only. The class
        // extension and discrimination keys retain their original policies.
        let mut telescope = &class_type;
        let mut input = BTreeSet::new();
        for (index, arg) in args.iter().enumerate() {
            self.tick()?;
            while let ExprNode::MData { expr, .. } = telescope.node() {
                self.tick()?;
                telescope = expr;
            }
            let ExprNode::ForallE {
                binder_type, body, ..
            } = telescope.node()
            else {
                return Err(Error::Unsupported);
            };
            let mut head = binder_type;
            while let ExprNode::App { f, .. } = head.node() {
                self.tick()?;
                head = f;
            }
            let semi_output = matches!(head.node(), ExprNode::Const { name, .. }
                if *name == Name::from_components(["semiOutParam"]));
            if !semi_output && !outputs.contains(&(index as u32)) {
                input.extend(self.dependencies(arg)?);
            }
            telescope = body;
        }
        Ok(input)
    }

    fn synth_order(&mut self, target: &Expr, projection_self: Option<usize>) -> Result<Vec<u32>> {
        // checkImpossibleInstance: every ordinary argument must be reachable
        // from the result or a prerequisite, transitively through their types.
        let mut possible = self.dependencies(target)?;
        possible.extend(self.locals.iter().enumerate().filter_map(|(index, local)| {
            (local.binder == BinderInfo::InstImplicit).then_some(index)
        }));
        let mut reachable = BTreeSet::new();
        self.assign(possible, &mut reachable)?;
        if reachable.len() != self.locals.len() {
            return Err(Error::Unsupported);
        }
        let mut assigned = BTreeSet::new();
        let input = self.input_dependencies(target)?;
        self.assign(input, &mut assigned)?;
        let mut pending: BTreeSet<_> = self
            .locals
            .iter()
            .enumerate()
            .filter_map(|(index, local)| {
                (local.binder == BinderInfo::InstImplicit).then_some(index)
            })
            .collect();
        let mut order = Vec::new();
        while !pending.is_empty() {
            self.tick()?;
            let mut ready = None;
            for &index in &pending {
                self.tick()?;
                let type_ = self.locals[index].type_.clone();
                if projection_self == Some(index)
                    || self.input_dependencies(&type_)?.is_subset(&assigned)
                {
                    ready = Some((index, type_));
                    break;
                }
            }
            let Some((index, type_)) = ready else {
                // No option-disabled fallback order when this checked
                // direct-class schedule stalls.
                return Err(Error::Unsupported);
            };
            pending.remove(&index);
            let mut values = self.dependencies(&type_)?;
            values.insert(index);
            self.assign(values, &mut assigned)?;
            order.push(u32::try_from(index).map_err(|_| InstanceRegistryError::Limit)?);
        }
        if !self.dependencies(target)?.is_subset(&assigned) {
            return Err(Error::Unsupported);
        }
        Ok(order)
    }

    // Inference of admitted type fragments only, for the pin's ignoreArg.
    // This is metadata construction and makes no declaration-admission claim.
    fn infer(&mut self, expr: &Expr, depth: usize) -> Result<Expr> {
        self.tick()?;
        if depth >= 128 {
            return Err(Error::Unsupported);
        }
        match expr.node() {
            ExprNode::Sort { level } => Ok(Expr::sort(
                level
                    .clone()
                    .succ()
                    .map_err(|_| InstanceRegistryError::Limit)?,
            )),
            ExprNode::FVar { id } => Ok(self.locals[self.local_index(id)?].type_.clone()),
            ExprNode::Const { name, levels } => {
                let base = self
                    .env
                    .find(name)
                    .ok_or(Error::Unsupported)?
                    .constant_val();
                *self.remaining = self
                    .remaining
                    .checked_sub(base.level_params.len())
                    .ok_or(InstanceRegistryError::Limit)?;
                let type_ = base.type_.clone();
                let parameters = base.level_params.clone();
                crate::universe::parameters::instantiate(
                    || tick(self.remaining).map_err(Error::from),
                    || Error::Unsupported,
                    &type_,
                    &parameters,
                    levels,
                )
            }
            ExprNode::App { f, a } => {
                let mut type_ = self.infer(f, depth + 1)?;
                if self.registration {
                    type_ = self.registration_head(&type_, false)?;
                }
                let ExprNode::ForallE { body, .. } = type_.node() else {
                    return Err(Error::Unsupported);
                };
                self.substitute(body, a)
            }
            ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } => {
                let domain_sort = self.infer(binder_type, depth + 1)?;
                let ExprNode::Sort {
                    level: domain_level,
                } = domain_sort.node()
                else {
                    return Err(Error::Unsupported);
                };
                let id = FVarId(Name::num(
                    Name::from_components(["FrankenLean", "exportInstanceIndex"]),
                    self.locals.len() as u64,
                ));
                let opened = self.substitute(body, &Expr::fvar(id.clone()))?;
                self.locals.push(Local {
                    id,
                    type_: binder_type.clone(),
                    binder: *binder_info,
                });
                let range_sort = self.infer(&opened, depth + 1);
                self.locals.pop();
                let range_sort = range_sort?;
                let ExprNode::Sort { level: range_level } = range_sort.node() else {
                    return Err(Error::Unsupported);
                };
                Ok(Expr::sort(
                    fln_core::level::Level::try_kernel_imax(
                        domain_level.clone(),
                        range_level.clone(),
                    )
                    .map_err(|_| InstanceRegistryError::Limit)?,
                ))
            }
            ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let id = FVarId(Name::num(
                    Name::from_components(["FrankenLean", "exportInstanceIndex"]),
                    self.locals.len() as u64,
                ));
                let opened = self.substitute(body, &Expr::fvar(id.clone()))?;
                self.locals.push(Local {
                    id: id.clone(),
                    type_: binder_type.clone(),
                    binder: *binder_info,
                });
                let body_type = self.infer(&opened, depth + 1);
                self.locals.pop();
                let body_type = body_type?;
                let abstracted = body_type
                    .abstract_fvar(&id, 0)
                    .map_err(|_| Error::Unsupported)?;
                Ok(Expr::forall_e(
                    binder_name.clone(),
                    binder_type.clone(),
                    abstracted,
                    *binder_info,
                ))
            }
            ExprNode::Lit { literal } => Ok(Expr::const_(
                Name::from_components([match literal {
                    Literal::Nat(_) => "Nat",
                    Literal::Str(_) => "String",
                }]),
                Vec::new(),
            )),
            ExprNode::MData { data, expr } if self.transparent_metadata(data) => {
                self.infer(expr, depth + 1)
            }
            _ => Err(Error::Unsupported),
        }
    }

    /// `isClass?` of a binder's type (vendored Lean/Meta/Basic.lean): the final
    /// result of its function telescope, where a head that is a definition and
    /// not itself a class is first reduced at reducible transparency. So the
    /// binder `{γ : outParam (Type w)}` of `HAdd.hAdd` holds a type, not a
    /// dictionary.
    fn is_class_type(&mut self, domain: &Expr) -> Result<bool> {
        let mut domain = domain.clone();
        loop {
            self.tick()?;
            let (head, _) = self.spine(&domain)?;
            if let ExprNode::Const { name, .. } = head.node()
                && self.classes.contains(name)
            {
                return Ok(true);
            }
            if self.registration {
                domain = self.registration_head(&domain, false)?;
                if let ExprNode::ForallE { body, .. } = domain.node() {
                    domain = body.clone();
                    continue;
                }
            }
            let (head, _) = self.spine(&domain)?;
            return match head.node() {
                ExprNode::Const { name, .. } => {
                    if !self.registration
                        && matches!(self.env.find(name), Some(ConstantInfo::Defn(_)))
                    {
                        return Err(Error::Unsupported);
                    }
                    Ok(self.classes.contains(name))
                }
                ExprNode::Sort { .. } | ExprNode::FVar { .. } | ExprNode::BVar { .. } => Ok(false),
                _ => Err(Error::Unsupported),
            };
        }
    }

    fn ignored_arguments(&mut self, head: &Expr, args: &[Expr]) -> Result<Vec<bool>> {
        let mut type_ = self.infer(head, 0)?;
        let mut ignored = Vec::with_capacity(args.len());
        for arg in args {
            self.tick()?;
            let ExprNode::ForallE {
                binder_type,
                binder_info,
                body,
                ..
            } = type_.node()
            else {
                return Err(Error::Unsupported);
            };
            let binder = *binder_info;
            let body = body.clone();
            let domain = binder_type.clone();
            let instance = binder != BinderInfo::Default && self.is_class_type(&domain)?;
            let ignore = if instance {
                true
            } else {
                let mut arg_type = self.infer(arg, 0)?;
                if self.registration {
                    arg_type = self.registration_head(&arg_type, false)?;
                }
                if matches!(binder, BinderInfo::Implicit | BinderInfo::StrictImplicit) {
                    match arg_type.node() {
                        ExprNode::Sort { .. } => false,
                        // An applied inductive type such as `List A` is its own
                        // weak head normal form, and is not a sort.
                        ExprNode::App { .. }
                            if matches!(self.spine(&arg_type)?.0.node(),
                                ExprNode::Const { name, .. }
                                    if matches!(self.env.find(name), Some(ConstantInfo::Induct(_)))) =>
                        {
                            true
                        }
                        ExprNode::Const { name, .. }
                            if matches!(self.env.find(name), Some(ConstantInfo::Defn(_))) =>
                        {
                            return Err(Error::Unsupported);
                        }
                        ExprNode::App { .. } | ExprNode::LetE { .. } | ExprNode::MData { .. } => {
                            return Err(Error::Unsupported);
                        }
                        _ => true,
                    }
                } else if matches!(arg_type.node(), ExprNode::Sort { .. }) {
                    false
                } else {
                    let mut sort = self.infer(&arg_type, 0)?;
                    if self.registration {
                        sort = self.registration_head(&sort, false)?;
                    }
                    let ExprNode::Sort { level } = sort.node() else {
                        return Err(Error::Unsupported);
                    };
                    level.is_zero()
                }
            };
            ignored.push(ignore);
            // FunInfo classifies the original telescope opened with fresh
            // variables, not with the actual earlier application arguments.
            // Keeping its bound-variable spine prevents an actual class type
            // from turning a polymorphic implicit parameter into an instance.
            type_ = body;
        }
        Ok(ignored)
    }

    /// DiscrTree recognizes numeral syntax before inspecting a constant's
    /// reduction policy (vendored Lean/Meta/DiscrTree/Main.lean `toNatLit?`).
    /// In particular, an elaborated `OfNat.ofNat` numeral is one literal key,
    /// including when its dictionary is an ordinary definition. Failing to
    /// index it changes equal-priority instance order against indexed rows.
    fn numeral(&mut self, expr: &Expr) -> Result<Option<Literal>> {
        let mut current = expr.clone();
        let mut successors = 0u64;
        let value = loop {
            self.tick()?;
            let (head, args) = self.spine(&current)?;
            match head.node() {
                ExprNode::Lit {
                    literal: Literal::Nat(value),
                } if args.is_empty() => {
                    *self.remaining = self
                        .remaining
                        .checked_sub(value.limbs_le().len())
                        .ok_or(InstanceRegistryError::Limit)?;
                    break value.clone();
                }
                ExprNode::Const { name, .. }
                    if *name == Name::from_components(["Nat", "zero"]) && args.is_empty() =>
                {
                    break NatLit::from_u64(0);
                }
                ExprNode::Const { name, .. }
                    if *name == Name::from_components(["Nat", "succ"]) && args.len() == 1 =>
                {
                    successors = successors
                        .checked_add(1)
                        .ok_or(InstanceRegistryError::Limit)?;
                    current = args[0].clone();
                }
                ExprNode::Const { name, .. }
                    if *name == Name::from_components(["OfNat", "ofNat"]) && args.len() == 3 =>
                {
                    current = args[1].clone();
                }
                _ => return Ok(None),
            }
        };
        if successors == 0 {
            return Ok(Some(Literal::Nat(value)));
        }
        *self.remaining = self
            .remaining
            .checked_sub(value.limbs_le().len().saturating_add(1))
            .ok_or(InstanceRegistryError::Limit)?;
        let value = fln_bignum::interop::bignat_from_literal(&value)
            .add(&fln_bignum::nat::BigNat::from_u64(successors));
        Ok(Some(Literal::Nat(
            fln_bignum::interop::literal_from_bignat(&value),
        )))
    }

    /// `isOffset` (vendored Lean/Meta/DiscrTree/Main.lean): `n + k` and
    /// `Nat.succ n` on `Nat` are stored as a wildcard, so that the numerals they
    /// match still reach the instance.
    fn offset(&mut self, function: &Name, args: &[Expr]) -> Result<bool> {
        self.tick()?;
        let named = |path: [&str; 2]| *function == Name::from_components(path);
        let carrier = match args.len() {
            1 if named(["Nat", "succ"]) => return Ok(true),
            2 if named(["Nat", "add"]) => None,
            4 if named(["Add", "add"]) => Some(&args[0]),
            6 if named(["HAdd", "hAdd"]) => Some(&args[1]),
            _ => return Ok(false),
        };
        if let Some(carrier) = carrier {
            let carrier = if self.registration {
                self.registration_head(carrier, false)?
            } else {
                carrier.clone()
            };
            if !matches!(carrier.node(), ExprNode::Const { name, .. }
                if *name == Name::from_components(["Nat"]))
            {
                return Ok(false);
            }
        }
        let last = args[args.len() - 1].clone();
        Ok(self.numeral(&last)?.is_some())
    }

    /// The reducible delta/beta fragment of the pin's nested `reduceDT`.
    /// Universe arguments are substituted before the definition is applied.
    /// Ordinary definitions, projections, recursors and unapplied lambdas
    /// retain their existing unsupported result; no wildcard is invented.
    fn local_alias(&mut self, expr: &Expr) -> Result<Expr> {
        let mut current = expr.clone();
        loop {
            self.tick()?;
            let (head, args) = self.spine(&current)?;
            let ExprNode::Const { name, levels } = head.node() else {
                return Ok(current);
            };
            let Some(ConstantInfo::Defn(definition)) = self.env.find(name) else {
                return Ok(current);
            };
            if definition.safety != DefinitionSafety::Safe
                || definition.hints != ReducibilityHints::Abbrev
                || self.env.contains(&Name::str(name.clone(), "_sunfold"))
            {
                return Ok(current);
            }
            let status = crate::reducibility::known_status(self.env, name).map_err(|error| {
                Error::Registry(match error {
                    crate::reducibility::ReducibilityError::Limit => InstanceRegistryError::Limit,
                    crate::reducibility::ReducibilityError::Instances(error) => error,
                    _ => InstanceRegistryError::Malformed,
                })
            })?;
            if status != Some(crate::reducibility::Reducibility::Reducible) {
                return Ok(current);
            }
            *self.remaining = self
                .remaining
                .checked_sub(definition.base.level_params.len())
                .ok_or(InstanceRegistryError::Limit)?;
            let parameters = definition.base.level_params.clone();
            let value = definition.value.clone();
            let mut value = crate::universe::parameters::instantiate(
                || tick(self.remaining).map_err(Error::from),
                || Error::Unsupported,
                &value,
                &parameters,
                levels,
            )?;
            let mut arguments = args.into_iter();
            while let Some(argument) = arguments.next() {
                self.tick()?;
                value = without_ascription(&value);
                let ExprNode::Lam { body, .. } = value.node() else {
                    value = Expr::app(value, argument);
                    for argument in arguments {
                        self.tick()?;
                        value = Expr::app(value, argument);
                    }
                    break;
                };
                value = self.substitute(body, &argument)?;
            }
            current = without_ascription(&value);
        }
    }

    fn known_status(&mut self, name: &Name) -> Result<Option<crate::reducibility::Reducibility>> {
        self.tick()?;
        crate::reducibility::known_status(self.env, name).map_err(|error| {
            Error::Registry(match error {
                crate::reducibility::ReducibilityError::Limit => InstanceRegistryError::Limit,
                crate::reducibility::ReducibilityError::Instances(error) => error,
                _ => InstanceRegistryError::Malformed,
            })
        })
    }

    /// The reducible delta/beta/zeta fragment used only while capturing a new
    /// registration. Hints alone never authorize unfolding: class projections
    /// have Abbrev hints too, but stay folded at their semireducible status.
    /// Recursors, projections, smart unfolding and eta reduction are not
    /// implemented here; their resulting shapes keep the typed refusal.
    fn registration_head(&mut self, expr: &Expr, literal_key: bool) -> Result<Expr> {
        let mut current = without_ascription(expr);
        loop {
            self.tick()?;
            if let ExprNode::MData { data, expr } = current.node() {
                if !self.transparent_metadata(data) {
                    return Err(Error::Unsupported);
                }
                current = without_ascription(expr);
                continue;
            }
            // A nested numeral has its literal key independently of the
            // OfNat dictionary's reducibility. Stop before inspecting that
            // projection's policy, including when delta/beta just revealed
            // the numeral through an alias. Telescope/type reduction never
            // uses this indexing-only exception.
            if literal_key && self.numeral(&current)?.is_some() {
                return Ok(current);
            }
            let (head, args) = self.spine(&current)?;
            let value = match head.node() {
                ExprNode::LetE { value, body, .. } => {
                    self.walk(value)?;
                    self.substitute(body, value)?
                }
                ExprNode::Lam { .. } if !args.is_empty() => head,
                ExprNode::Const { name, levels } => {
                    let Some(ConstantInfo::Defn(definition)) = self.env.find(name) else {
                        return Ok(current);
                    };
                    if definition.safety != DefinitionSafety::Safe {
                        return Err(Error::Unsupported);
                    }
                    let parameters = definition.base.level_params.clone();
                    let value = definition.value.clone();
                    // `getUnfoldableConst?` asks for the status first: a function
                    // that is not reducible stays folded, whether or not it has a
                    // smart unfolding.
                    match self.known_status(name)? {
                        Some(crate::reducibility::Reducibility::Reducible) => {}
                        Some(_) => return Ok(current),
                        None => return Err(Error::Unsupported),
                    }
                    if self.env.contains(&Name::str(name.clone(), "_sunfold")) {
                        return Err(Error::Unsupported);
                    }
                    *self.remaining = self
                        .remaining
                        .checked_sub(parameters.len())
                        .ok_or(InstanceRegistryError::Limit)?;
                    crate::universe::parameters::instantiate(
                        || tick(self.remaining).map_err(Error::from),
                        || Error::Unsupported,
                        &value,
                        &parameters,
                        levels,
                    )?
                }
                _ => return Ok(current),
            };
            let mut value = value;
            for argument in args {
                self.tick()?;
                value = without_ascription(&value);
                value = match value.node() {
                    ExprNode::Lam { body, .. } => self.substitute(body, &argument)?,
                    _ => Expr::app(value, argument),
                };
            }
            current = without_ascription(&value);
        }
    }

    fn path(&mut self, target: &Expr) -> Result<Vec<discr_tree::Key>> {
        use discr_tree::Key;
        let mut keys = Vec::new();
        let mut todo = vec![(Some(target.clone()), true)];
        while let Some((expr, root)) = todo.pop() {
            self.tick()?;
            let Some(expr) = expr else {
                keys.push(Key::Star);
                continue;
            };
            let mut expr = without_ascription(&expr);
            if self.registration {
                expr = self.registration_head(&expr, !root)?;
            } else if self.capture_aliases && !root {
                expr = self.local_alias(&expr)?;
            }
            if !root && let Some(literal) = self.numeral(&expr)? {
                keys.push(Key::Lit(literal));
                continue;
            }
            // `reduce` keys an eta expansion as its function.
            if let ExprNode::Lam { .. } = expr.node() {
                self.walk(&expr)?;
                if let Some(function) = discr_tree::eta_expanded_strict(&expr) {
                    todo.push((Some(function), root));
                    continue;
                }
            }
            let (head, args) = self.spine(&expr)?;
            let arity = u32::try_from(args.len()).map_err(|_| InstanceRegistryError::Limit)?;
            let key = match head.node() {
                ExprNode::FVar { id } => {
                    self.local_index(id)?;
                    Key::Star
                }
                ExprNode::Sort { .. } | ExprNode::Lam { .. } if args.is_empty() => Key::Other,
                ExprNode::Lit { literal } if args.is_empty() => Key::Lit(literal.clone()),
                ExprNode::ForallE { binder_type, .. } if args.is_empty() => {
                    todo.push((Some(binder_type.clone()), false));
                    Key::Arrow
                }
                // `shouldAddAsStar`; a numeral already has its literal key.
                ExprNode::Const { name, .. } if !root && self.offset(name, &args)? => Key::Star,
                ExprNode::Const { name, .. } => {
                    match self.env.find(name) {
                        Some(ConstantInfo::Axiom(value)) if !value.is_unsafe => {}
                        Some(ConstantInfo::Induct(value)) if !value.is_unsafe => {}
                        Some(ConstantInfo::Ctor(value)) if !value.is_unsafe => {}
                        Some(ConstantInfo::Defn(value))
                            if self.registration && value.safety == DefinitionSafety::Safe =>
                        {
                            if !self.known_status(name)?.is_some_and(|status| {
                                status != crate::reducibility::Reducibility::Reducible
                            }) {
                                return Err(Error::Unsupported);
                            }
                        }
                        _ => return Err(Error::Unsupported),
                    }
                    let ignored = self.ignored_arguments(&head, &args)?;
                    for (arg, ignore) in args.into_iter().zip(ignored).rev() {
                        todo.push(((!ignore).then_some(arg), false));
                    }
                    Key::Const(name.clone(), arity)
                }
                _ => return Err(Error::Unsupported),
            };
            keys.push(key);
        }
        Ok(keys)
    }
}
