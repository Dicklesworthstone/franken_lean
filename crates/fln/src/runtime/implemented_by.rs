//! Resolve explicit executable replacements after admission and before code
//! specialization. Type reduction, dictionaries used as type metadata, and the
//! original environments seen by either checker keep their logical definitions.
use super::*;
use fln_elab::implemented_by::{ImplementedByError, ImplementedByReadError, ImplementedByTable};

// Generated from the actual decoded pin, including declaration bodies, explicit
// implementation edges, extern presence and recursive companions. Reproduce:
// FLN_DUMP_NATIVE_NAME_CONTRACTS=1 cargo test -p fln --lib
// runtime::implemented_by::tests::pinned_name_contract_rows_come_from_the_actual_decoded_closure
// -- --exact --nocapture
const NAME_CONTRACT: &str = include_str!("implemented_by_names.txt");
const NAME_OPERATIONS: [&str; 4] = [
    "Lean.Name.anonymous",
    "Lean.Name.str",
    "Lean.Name.num",
    "Lean.Name.casesOn",
];

impl Preparation<'_> {
    /// Closed parser data uses the logical Name layout, just as ordinary
    /// native constructor lowering does. Recognize only an actual Name
    /// constructor backed by the complete pinned computed-field adapter;
    /// this is not permission to ignore arbitrary executable replacements.
    /// Consume this bounded preparation so callers can debit every metadata
    /// read and model visit before continuing their own analysis.
    pub(crate) fn checked_logical_name_constructor(
        mut self,
        requested: &Name,
    ) -> Result<(bool, usize, usize), IngressError> {
        if !NAME_OPERATIONS[..3]
            .iter()
            .any(|label| requested == &name(label))
            || !matches!(self.environment.find(requested), Some(ConstantInfo::Ctor(value))
                if !value.is_unsafe && value.induct == name("Lean.Name"))
        {
            return Ok((false, 0, 0));
        }
        let mut bytes = 0usize;
        for journal in [
            fln_elab::externs::journal_name(),
            fln_elab::implemented_by::journal_name(),
            fln_elab::noncomputable::journal_name(),
            fln_elab::computed_fields::journal_name(),
        ] {
            self.tick()?;
            if let Some(state) = self.environment.extension(&journal) {
                for entry in state.entries() {
                    self.tick()?;
                    bytes = bytes.saturating_add(entry.payload.len());
                    if bytes > self.limits.max_literal_bytes {
                        return Err(IngressError::ResourceLimit {
                            resource: IngressResource::LiteralBytes,
                            limit: self.limits.max_literal_bytes,
                            observed: bytes,
                        });
                    }
                }
            }
        }
        // This is inert parser data, never a request to execute an override
        // or change its ABI. Native Prelude has its own complete generated
        // closure. A mismatch within that closure must not try another model.
        self.tick()?;
        if let Some(initializers) = self.runtime_initializers
            && let Some(work) = crate::source_check::grammar::validate_native_parser_names(
                self.environment,
                initializers,
                self.limits.max_nodes.saturating_sub(self.visited),
            )
            .map_err(|error| match error {
                EngineExecutionError::SourceScopeLimit { .. } => {
                    IngressError::MetadataResourceExhausted {
                        kind: "native parser Name model",
                    }
                }
                _ => unsupported("native parser Name implementation differs from its model"),
            })?
        {
            self.visited += work;
            return Ok((true, self.visited, bytes));
        }
        let matched = self.logical_name_implementation(requested)?;
        Ok((matched, self.visited, bytes))
    }

    /// Inert-value inspection may retain an extern name but must not replace it
    /// with its logical body. Actual execution still needs a complete native
    /// contract; this query grants no implementation or ABI authority.
    pub(super) fn has_extern_attribute(&mut self, name: &Name) -> Result<bool, IngressError> {
        source_intrinsics::read_extern_attributes(
            self.environment,
            &mut self.externs,
            &mut self.visited,
            self.limits,
        )?;
        Ok(self
            .externs
            .as_ref()
            .is_some_and(|table| table.get(name).is_some()))
    }

    pub(super) fn implementations(&mut self) -> Result<&ImplementedByTable, IngressError> {
        if self.implementations.is_none() {
            let table = ImplementedByTable::read_metered(self.environment, |amount| {
                let observed = self.visited.saturating_add(amount);
                if observed > self.limits.max_nodes {
                    return Err(IngressError::ResourceLimit {
                        resource: IngressResource::Nodes,
                        limit: self.limits.max_nodes,
                        observed,
                    });
                }
                self.visited = observed;
                Ok(())
            })
            .map_err(|error| match error {
                ImplementedByReadError::Budget(error) => error,
                ImplementedByReadError::Registry(ImplementedByError::Limit) => {
                    IngressError::MetadataResourceExhausted {
                        kind: "native implemented_by journal capacity or validation",
                    }
                }
                ImplementedByReadError::Registry(ImplementedByError::Cycle(_)) => {
                    unsupported("implemented_by replacement cycle")
                }
                ImplementedByReadError::Registry(_) => {
                    unsupported("invalid native implemented_by journal")
                }
            })?;
            self.implementations = Some(table);
        }
        Ok(self
            .implementations
            .as_ref()
            .expect("only validated implementation tables are cached"))
    }

    /// Static dictionaries cannot unfold a logical body replaced by an
    /// initializer, explicit implementation, or recursive executable companion.
    /// Leave these values on the execution path; neither body may replace
    /// dependent type metadata or become an inert projected field.
    pub(super) fn has_implementation(&mut self, name: &Name) -> Result<bool, IngressError> {
        Ok(self
            .runtime_initializers
            .is_some_and(|names| names.contains(name))
            || self.implementations()?.get(name).is_some()
            || self.csimp_target(name)?.is_some()
            || self.has_recursive_companion(name)?
            || self.well_founded_fix_target(name)?.is_some())
    }

    /// Computed Name fields are a cache, not part of its source data layout.
    /// The pin's unsafe constructor/eliminator overrides store hashes in another
    /// inductive and cast between it and Name. Our ordinary constructors and
    /// recursor use the logical layout. Hash execution keeps its own explicit
    /// implementation selection and is outside this representation adapter.
    /// Select that representation only for the complete pinned implementation
    /// model; an arbitrary implemented_by edge is never a body fallback.
    fn logical_name_implementation(&mut self, requested: &Name) -> Result<bool, IngressError> {
        if !NAME_OPERATIONS
            .iter()
            .any(|label| requested == &name(label))
        {
            return Ok(false);
        }
        // Native source computed fields carry a regenerated implementation
        // inventory and an augmented physical layout. Preserve the historical
        // complete-pin logical adapter only for imported Name worlds without
        // that native provenance.
        if self.native_computed_operation(requested)? {
            return Ok(false);
        }
        let expected = Name::str(requested.clone(), "_override");
        if self.implementations()?.get(requested) != Some(&expected) {
            return Ok(false);
        }
        // Selection still observes the executable target's computability
        // contract before replacing its representation-specific body.
        self.check_noncomputable_head(&Expr::const_(expected, vec![]))?;
        self.tick()?;
        if !self.name_model_checked {
            // This checker walks the same five-column contract format as the
            // Array adapters. It is independent of the inventory's subject.
            source_intrinsics::array_iteration::matches_inventory(
                NAME_CONTRACT,
                self.environment,
                self.implementations.as_ref().expect("validated selections"),
                self.runtime_initializers,
                &mut self.externs,
                &mut self.visited,
                self.limits,
            )
            .map_err(|error| match error {
                IngressError::UnsupportedNode { .. } => {
                    unsupported("computed Name implementation differs from its pinned contract")
                }
                other => other,
            })?;
            self.name_model_checked = true;
        }
        Ok(true)
    }

    /// `List.attachWith` and its `Array`, `Option` and `Vector` forms (vendored
    /// `Init/Data/List/Attach.lean:37-47`) are implemented at the pin by `unsafeCast`: there a
    /// subtype `{x // p x}` is stored as `x` itself. Here it is a record holding `x`, so the cast
    /// would hand out the wrong representation. The checked definition builds the same list with
    /// `pmap Subtype.mk`, in linear time instead of constant. Only the pin's own four edges
    /// select it; any other `unsafeCast` implementation is still refused.
    fn logical_attach_implementation(&mut self, requested: &Name) -> Result<bool, IngressError> {
        const OWNERS: [&str; 4] = ["List", "Array", "Option", "Vector"];
        if !matches!(
            requested.leaf_view(),
            fln_core::name::LeafView::Str("attachWith")
        ) {
            return Ok(false);
        }
        let Some(owner) = OWNERS
            .into_iter()
            .find(|owner| requested.parent() == name(owner))
        else {
            return Ok(false);
        };
        let private = Name::num(name(&format!("_private.Init.Data.{owner}.Attach")), 0);
        let cast = Name::str(Name::str(private, owner), "attachWithImpl");
        if self.implementations()?.get(requested) != Some(&cast) {
            return Ok(false);
        }
        // `Init/Data/List/Attach.lean` itself later replaces `pmap` by a function that calls
        // `attachWith`. Under that rule the definition would call itself forever.
        Ok(self.csimp_target(&name("List.pmap"))?.is_none())
    }

    /// Lean v4.36+ (`Lean/Meta/Constructions/CtorIdx.lean:40-69,129-140`) attaches
    /// `@[implemented_by T.ctorIdx._impl]` to every non-builtin inductive with
    /// `numCtors != 1` (including 0-constructor inductives), where `T.ctorIdx._impl`
    /// is solely the C-runtime shortcut `fun params indices (x : T ...) => getObjTagNat x`.
    /// When the admitted edge, body, and `getObjTagNat` extern match that exact
    /// pinned construction, retain `T.ctorIdx`'s own safe kernel-checked `T.casesOn`
    /// logical definition instead of failing ingress on `getObjTagNat`.
    fn logical_ctor_idx_implementation(&mut self, requested: &Name) -> Result<bool, IngressError> {
        if !matches!(
            requested.leaf_view(),
            fln_core::name::LeafView::Str("ctorIdx")
        ) {
            return Ok(false);
        }
        let ind_name = requested.parent();
        if ind_name.is_anonymous() {
            return Ok(false);
        }
        let env = self.environment;
        let Some(ConstantInfo::Induct(ind)) = env.find(&ind_name) else {
            return Ok(false);
        };
        if ind.is_unsafe || ind.ctors.len() == 1 {
            return Ok(false);
        }
        let impl_name = Name::str(requested.clone(), "_impl");
        let get_tag_name = name("getObjTagNat");
        if self.runtime_initializers.is_some_and(|names| {
            names.contains(requested) || names.contains(&impl_name) || names.contains(&get_tag_name)
        }) {
            return Ok(false);
        }
        {
            let table = self.implementations()?;
            if table.get(requested) != Some(&impl_name)
                || table.get(&impl_name).is_some()
                || table.get(&get_tag_name).is_some()
            {
                return Ok(false);
            }
        }
        let Some(ConstantInfo::Defn(logical)) = env.find(requested) else {
            return Ok(false);
        };
        if logical.safety != DefinitionSafety::Safe
            || logical.base.level_params != ind.base.level_params
            || self.is_noncomputable_name(requested)?
        {
            return Ok(false);
        }
        let Some(ConstantInfo::Defn(impl_def)) = env.find(&impl_name) else {
            return Ok(false);
        };
        if impl_def.safety != DefinitionSafety::Unsafe
            || impl_def.base.level_params != logical.base.level_params
            || !crate::olean_imports::expr_eqv(&impl_def.base.type_, &logical.base.type_)
        {
            return Ok(false);
        }
        let Some(expected_binders) = (ind.num_params as usize)
            .checked_add(ind.num_indices as usize)
            .and_then(|count| count.checked_add(1))
        else {
            return Ok(false);
        };
        let Some(ConstantInfo::Opaque(get_tag_opaque)) = env.find(&get_tag_name) else {
            return Ok(false);
        };
        if !get_tag_opaque.is_unsafe {
            return Ok(false);
        }
        let mut cursor = &impl_def.value;
        for _ in 0..expected_binders {
            while let ExprNode::MData { expr, .. } = cursor.node() {
                self.tick()?;
                cursor = expr;
            }
            self.tick()?;
            let ExprNode::Lam { body, .. } = cursor.node() else {
                return Ok(false);
            };
            cursor = body;
        }
        while let ExprNode::MData { expr, .. } = cursor.node() {
            self.tick()?;
            cursor = expr;
        }
        let ExprNode::App { f, a: discr } = cursor.node() else {
            return Ok(false);
        };
        let mut discr = discr;
        while let ExprNode::MData { expr, .. } = discr.node() {
            self.tick()?;
            discr = expr;
        }
        if !matches!(discr.node(), ExprNode::BVar { idx: 0 }) {
            return Ok(false);
        }
        let mut f = f;
        while let ExprNode::MData { expr, .. } = f.node() {
            self.tick()?;
            f = expr;
        }
        let ExprNode::App { f: head, a: ind_ty } = f.node() else {
            return Ok(false);
        };
        let mut head = head;
        while let ExprNode::MData { expr, .. } = head.node() {
            self.tick()?;
            head = expr;
        }
        if !matches!(
            head.node(),
            ExprNode::Const { name: constant, levels }
                if constant == &get_tag_name && levels.len() == 1
        ) {
            return Ok(false);
        }
        let mut ty_head = ind_ty;
        loop {
            self.tick()?;
            match ty_head.node() {
                ExprNode::App { f, .. } => ty_head = f,
                ExprNode::MData { expr, .. } => ty_head = expr,
                _ => break,
            }
        }
        if !matches!(
            ty_head.node(),
            ExprNode::Const { name: constant, .. } if constant == &ind_name
        ) {
            return Ok(false);
        }
        // Verify the logical body itself matches `mkCtorIdx`'s exact `T.casesOn`
        // dispatch returning each constructor's ordinal `cidx`, so using the
        // logical definition is provably equivalent to `getObjTagNat`.
        let mut logical_cursor = &logical.value;
        for _ in 0..expected_binders {
            while let ExprNode::MData { expr, .. } = logical_cursor.node() {
                self.tick()?;
                logical_cursor = expr;
            }
            self.tick()?;
            let ExprNode::Lam { body, .. } = logical_cursor.node() else {
                return Ok(false);
            };
            logical_cursor = body;
        }
        let (logical_head, logical_args) = self.spine(logical_cursor)?;
        let cases_on_name = Name::str(ind_name.clone(), "casesOn");
        let Some(expected_args) = expected_binders
            .checked_add(1)
            .and_then(|count| count.checked_add(ind.ctors.len()))
        else {
            return Ok(false);
        };
        if !matches!(
            logical_head.node(),
            ExprNode::Const { name: constant, levels }
                if constant == &cases_on_name
                    && levels.len() == ind.base.level_params.len().saturating_add(1)
        ) || logical_args.len() != expected_args
        {
            return Ok(false);
        }
        let major_idx = (ind.num_params as usize)
            .saturating_add(1)
            .saturating_add(ind.num_indices as usize);
        let mut major = &logical_args[major_idx];
        while let ExprNode::MData { expr, .. } = major.node() {
            self.tick()?;
            major = expr;
        }
        if !matches!(major.node(), ExprNode::BVar { idx: 0 }) {
            return Ok(false);
        }
        for (cidx, ctor_name) in ind.ctors.iter().enumerate() {
            let Some(ConstantInfo::Ctor(ctor)) = env.find(ctor_name) else {
                return Ok(false);
            };
            if ctor.induct != ind_name || usize::try_from(ctor.cidx).ok() != Some(cidx) {
                return Ok(false);
            }
            let mut minor = &logical_args[major_idx + 1 + cidx];
            for _ in 0..ctor.num_fields {
                while let ExprNode::MData { expr, .. } = minor.node() {
                    self.tick()?;
                    minor = expr;
                }
                self.tick()?;
                let ExprNode::Lam { body, .. } = minor.node() else {
                    return Ok(false);
                };
                minor = body;
            }
            while let ExprNode::MData { expr, .. } = minor.node() {
                self.tick()?;
                minor = expr;
            }
            let Ok(expected_cidx) = u64::try_from(cidx) else {
                return Ok(false);
            };
            if minor != &nat::literal(expected_cidx) {
                return Ok(false);
            }
        }
        source_intrinsics::read_extern_attributes(
            self.environment,
            &mut self.externs,
            &mut self.visited,
            self.limits,
        )?;
        let externs = self.externs.as_ref();
        if externs
            .is_some_and(|table| table.get(requested).is_some() || table.get(&impl_name).is_some())
        {
            return Ok(false);
        }
        let has_tag_extern = externs
            .and_then(|table| table.get(&get_tag_name))
            .is_some_and(|entries| {
                !entries.is_empty()
                    && entries.iter().all(|entry| {
                        matches!(
                            entry,
                            fln_elab::externs::ExternEntry::Standard { backend, symbol }
                                if (backend == &name("all") || backend == &name("c"))
                                    && symbol == "lean_obj_tag_nat"
                        )
                    })
            });
        if !has_tag_extern {
            return Ok(false);
        }
        self.check_noncomputable_head(&Expr::const_(impl_name, vec![]))?;
        Ok(true)
    }

    /// When compiling a module-owned `<T>.ctorIdx._impl` to `.ir`, verify the
    /// complete pinned `ctorIdx -> ctorIdx._impl -> getObjTagNat` contract and
    /// return `<T>.ctorIdx`'s safe kernel-checked logical definition whose ABI
    /// and constructor-tag semantics are provably identical.
    /// Defer the fresh runtime preparation until the name qualifies.
    /// Other leaves need no initializer lookup and consume zero work.
    pub(crate) fn checked_logical_ctor_idx_for_impl(
        impl_name: &Name,
        prepare: impl FnOnce() -> Self,
    ) -> Result<(Option<fln_env::constants::DefinitionVal>, usize), IngressError> {
        if !matches!(
            impl_name.leaf_view(),
            fln_core::name::LeafView::Str("_impl")
        ) {
            return Ok((None, 0));
        }
        let ctor_idx = impl_name.parent();
        let mut preparation = prepare();
        if !preparation.logical_ctor_idx_implementation(&ctor_idx)? {
            return Ok((None, preparation.visited));
        }
        let Some(ConstantInfo::Defn(logical)) = preparation.environment.find(&ctor_idx) else {
            return Ok((None, preparation.visited));
        };
        Ok((Some(logical.clone()), preparation.visited))
    }

    /// Lean v4.36+ marks `Bool.and`, `Bool.or`, and `Bool.not` `noncomputable`
    /// with `@[csimp]` theorems equating them to computable `Bool.Internal.{and,or,not}`.
    /// Replace only when the admitted equation theorem and safe computable target exist.
    pub(super) fn bool_internal_csimp_target(
        &mut self,
        requested: &Name,
    ) -> Result<Option<Name>, IngressError> {
        let (target_label, thm_label, binary) = if requested == &name("Bool.and") {
            ("Bool.Internal.and", "Bool.and_eq_internalAnd", true)
        } else if requested == &name("Bool.or") {
            ("Bool.Internal.or", "Bool.or_eq_internalOr", true)
        } else if requested == &name("Bool.not") {
            ("Bool.Internal.not", "Bool.not_eq_internalNot", false)
        } else {
            return Ok(None);
        };
        let target = name(target_label);
        let thm = name(thm_label);
        let Some(ConstantInfo::Defn(src_def)) = self.environment.find(requested) else {
            return Ok(None);
        };
        let Some(ConstantInfo::Defn(tgt_def)) = self.environment.find(&target) else {
            return Ok(None);
        };
        let Some(ConstantInfo::Thm(eq_thm)) = self.environment.find(&thm) else {
            return Ok(None);
        };
        if !src_def.base.level_params.is_empty()
            || !tgt_def.base.level_params.is_empty()
            || !eq_thm.base.level_params.is_empty()
            || tgt_def.safety != DefinitionSafety::Safe
        {
            return Ok(None);
        }
        let bool_ty = Expr::const_(name("Bool"), vec![]);
        let fn_ty = if binary {
            Expr::forall_e(
                Name::anonymous(),
                bool_ty.clone(),
                Expr::forall_e(
                    Name::anonymous(),
                    bool_ty.clone(),
                    bool_ty,
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            )
        } else {
            Expr::forall_e(
                Name::anonymous(),
                bool_ty.clone(),
                bool_ty,
                BinderInfo::Default,
            )
        };
        let expected_eq = Expr::app(
            Expr::app(
                Expr::app(
                    Expr::const_(name("Eq"), vec![fln_core::level::Level::one()]),
                    fn_ty,
                ),
                Expr::const_(requested.clone(), vec![]),
            ),
            Expr::const_(target.clone(), vec![]),
        );
        if !crate::olean_imports::expr_eqv(&eq_thm.base.type_, &expected_eq) {
            return Ok(None);
        }
        if self.is_noncomputable_name(&target)? {
            return Ok(None);
        }
        Ok(Some(target))
    }

    pub(super) fn csimp_target(&mut self, requested: &Name) -> Result<Option<Name>, IngressError> {
        if self.csimp.is_none() {
            self.compiler_metadata_work(&fln_elab::csimp::journal_name())?;
            let rules = fln_elab::csimp::read(self.environment).map_err(|error| match error {
                fln_elab::csimp::Error::Limit => IngressError::MetadataResourceExhausted {
                    kind: "native csimp journal capacity",
                },
                _ => unsupported("invalid csimp constant replacement"),
            })?;
            self.csimp = Some(rules);
        }
        if let Some(rules) = &self.csimp
            && let Some(target) = rules
                .resolve(self.csimp_owner.as_ref(), requested)
                .map_err(|_| IngressError::MetadataResourceExhausted {
                    kind: "csimp replacement depth",
                })?
        {
            return Ok(Some(target));
        }
        self.bool_internal_csimp_target(requested)
    }

    pub(super) fn imported_csimp_target(
        &mut self,
        requested: &Name,
    ) -> Result<Option<Name>, IngressError> {
        if self.imported_csimp.is_none() {
            self.compiler_metadata_work(&fln_elab::csimp::imported_journal_name())?;
            let rules =
                fln_elab::csimp::read_imported(self.environment).map_err(|error| match error {
                    fln_elab::csimp::Error::Limit => IngressError::MetadataResourceExhausted {
                        kind: "imported csimp journal capacity",
                    },
                    _ => unsupported("invalid imported csimp constant replacement"),
                })?;
            self.imported_csimp = Some(rules);
        }
        if let Some(rules) = &self.imported_csimp
            && let Some(target) = rules.resolve(None, requested).map_err(|_| {
                IngressError::MetadataResourceExhausted {
                    kind: "imported csimp replacement depth",
                }
            })?
        {
            return Ok(Some(target));
        }
        Ok(None)
    }

    /// Compiler simplification precedes implementation lookup. The admitted fixpoint equation is
    /// consulted only for its exact source, and a present recursive companion
    /// retains ordinary linkage validation and selection at the call site.
    pub(super) fn executable_replacement(
        &mut self,
        requested: &Name,
    ) -> Result<Option<Name>, IngressError> {
        match self.csimp_target(requested)? {
            Some(target) => Ok(Some(target)),
            None => match self.implementation_target(requested)? {
                Some(target) => Ok(Some(target)),
                None => match self.well_founded_fix_target(requested)? {
                    Some(target) => Ok(Some(target)),
                    None if self.is_noncomputable_name(requested)? => {
                        self.imported_csimp_target(requested)
                    }
                    None => Ok(None),
                },
            },
        }
    }

    /// An attribute selects a target without granting new execution authority.
    /// Admitted unsafe definitions use the same body, initializer and companion
    /// checks as direct calls. Opaque targets still require their existing
    /// authority; unknown externs and foreign IR never become body fallbacks.
    pub(super) fn implementation_target(
        &mut self,
        requested: &Name,
    ) -> Result<Option<Name>, IngressError> {
        if self.logical_name_implementation(requested)?
            || self.logical_ctor_idx_implementation(requested)?
            || self.logical_attach_implementation(requested)?
        {
            return Ok(None);
        }
        if matches!(
            requested.leaf_view(),
            fln_core::name::LeafView::Str("_impl")
        ) {
            let ctor_idx = requested.parent();
            if self.logical_ctor_idx_implementation(&ctor_idx)? {
                return Ok(Some(ctor_idx));
            }
        }
        let parent = self.recursive_parent_candidate(requested);
        if self
            .implementations()?
            .get(parent.as_ref().unwrap_or(requested))
            .is_none()
        {
            return Ok(None);
        }
        let mut target = requested.clone();
        let mut replaced = false;
        let mut seen = HashSet::new();
        loop {
            self.tick()?;
            if let Some(parent) = self.recursive_parent(&target)? {
                target = parent;
            }
            seen.try_reserve(1)
                .map_err(|_| IngressError::AllocationFailure {
                    resource: IngressResource::ProgramTables,
                    requested: seen.len().saturating_add(1),
                })?;
            if !seen.insert(target.clone()) {
                return Err(unsupported("implemented_by recursive companion cycle"));
            }
            let Some(next) = self.implementations()?.get(&target).cloned() else {
                break;
            };
            // Only these exact explicit edges admit checked logical Array
            // adapters. Other replacements retain generic selection of their
            // own executable bodies, without acquiring an Array adapter.
            if array_iteration::canonical_pair(&target, &next) {
                return self.array_iteration_target().map(Some);
            }
            if array_fold::canonical_pair(&target, &next) {
                return self.array_fold_target().map(Some);
            }
            if arrays::canonical_modify_pair(&target, &next) {
                return self.array_modify_target().map(Some);
            }
            if arrays::canonical_map_pair(&target, &next) {
                return self.array_map_target().map(Some);
            }
            replaced = true;
            target = next;
        }
        if !replaced {
            return Ok(None);
        }
        self.tick()?;
        let executable_target = match self.environment.find(&target) {
            // The pin's principal use of `implemented_by` is an unsafe
            // implementation behind a safe logical interface. Selection does
            // not unfold that implementation in either checker: below it must
            // pass the ordinary executable-body and selected-extern gates.
            Some(ConstantInfo::Defn(_)) => true,
            Some(ConstantInfo::Opaque(value)) => !value.is_unsafe,
            Some(ConstantInfo::Axiom(value)) => !value.is_unsafe,
            Some(ConstantInfo::Ctor(value)) => !value.is_unsafe,
            _ => false,
        };
        if !executable_target {
            return Err(unsupported(
                "implemented_by target has no supported executable body",
            ));
        }
        if matches!(self.environment.find(&target), Some(ConstantInfo::Ctor(_))) {
            // A constructor such as Nat.succ has no definition body. Preserve
            // its extern gate, then use ordinary constructor/native lowering.
            source_intrinsics::check_selected_extern_attribute(
                self.environment,
                &target,
                &mut self.externs,
                &mut self.visited,
                self.limits,
            )?;
            return Ok(Some(target));
        }
        // A replacement retains the target's ordinary execution authority.
        // Generic intrinsics compare their complete admitted models. File IO
        // uses a separate checked adapter, including the opaque declaration,
        // extern ownership, world/result models and binary conversion closure.
        // Pure word adapters have their own exact data/dependency contract.
        // Recognizer errors remain refusals; none may fall back to an opaque
        // default or an ordinary body after a failed native contract.
        let native = self.native_intrinsic_binding(&target)?.is_some()
            || self.native_natural_decision_target(&target)?.is_some()
            || self.native_char_of_nat_target(&target)?.is_some()
            || self.native_array_operation(&target)?
            || self.legacy_array_access_target(&target)?.is_some()
            || self.bounded_word_contract(&target)?
            || self.hash_mixer_contract(&target)?
            || match source_intrinsics::io::fs::Operation::from_name(&target) {
                Some(operation) => source_intrinsics::io::fs::primitive_matches(
                    self.environment,
                    operation,
                    &mut self.externs,
                    &mut self.visited,
                    self.limits,
                )?,
                None => source_intrinsics::io::fs::word_matches(
                    self.environment,
                    &target,
                    &mut self.externs,
                    &mut self.visited,
                    self.limits,
                )?,
            }
            || source_intrinsics::string_from_list::contract_matches(
                self.environment,
                &target,
                &mut self.externs,
                &mut self.visited,
                self.limits,
            )?;
        if native {
            return Ok(Some(target));
        }
        // Attribute and companion-parent edges were resolved iteratively above.
        // Only the raw body/linkage gate runs here, never recursive lookup.
        if self.recursive_definition(&target)?.is_none() {
            return Err(unsupported(
                "implemented_by target has no supported executable body",
            ));
        }
        source_intrinsics::check_selected_extern_attribute(
            self.environment,
            &target,
            &mut self.externs,
            &mut self.visited,
            self.limits,
        )?;
        if self
            .externs
            .as_ref()
            .is_some_and(|table| table.get(&target).is_some())
        {
            return Err(unsupported(
                "implemented_by target extern has no supported native implementation",
            ));
        }
        Ok(Some(target))
    }

    /// Rewrite only the executable head, giving explicit attributes precedence
    /// over a recursive companion. Universes and argument order are retained;
    /// type and proof syntax are never traversed by this selector.
    pub(super) fn implemented_by_call(
        &mut self,
        head: &Expr,
        args: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let target = match self.executable_replacement(name)? {
            Some(target) => Some(target),
            None => self.recursive_companion_target(name)?,
        };
        let Some(target) = target else {
            return Ok(None);
        };
        let source = self
            .environment
            .find(name)
            .ok_or_else(|| unsupported("implemented_by source is absent"))?;
        if levels.len() != source.constant_val().level_params.len() {
            return Err(unsupported("implemented_by call universe arity"));
        }
        if args.len() > self.limits.max_application_args {
            return Err(IngressError::ResourceLimit {
                resource: IngressResource::ApplicationArguments,
                limit: self.limits.max_application_args,
                observed: args.len(),
            });
        }
        Ok(Some(
            args.iter()
                .cloned()
                .fold(Expr::const_(target, levels.clone()), Expr::app),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pinned_name_contract_rows_come_from_the_actual_decoded_closure() {
        crate::runtime::array_iteration::with_fixture(|environment| {
            let rows = crate::runtime::arrays::extraction::rows_from(
                environment,
                NAME_OPERATIONS.into_iter().chain(["Lean.Name.hash"]),
            );
            assert!(!rows.is_empty());
            if std::env::var_os("FLN_DUMP_NATIVE_NAME_CONTRACTS").is_some() {
                for row in &rows {
                    println!("NAME_CONTRACT\t{row}");
                }
            }
            assert_eq!(rows.join("\n") + "\n", NAME_CONTRACT);
        });
    }

    #[test]
    fn pinned_computed_names_keep_logical_layout_without_changing_declarations() {
        crate::runtime::array_iteration::with_fixture(|environment| {
            let count = environment.constants().count();
            let originals: Vec<_> = NAME_OPERATIONS
                .iter()
                .map(|label| environment.find(&name(label)).unwrap().clone())
                .collect();
            let mut preparation = Preparation::new(environment, IngressLimits::default());
            assert!(!preparation.name_model_checked);
            for label in NAME_OPERATIONS {
                assert_eq!(
                    preparation.implementation_target(&name(label)).unwrap(),
                    None
                );
                assert!(preparation.name_model_checked);
            }
            assert!(
                !preparation
                    .logical_name_implementation(&name("Lean.Name.hash"))
                    .unwrap()
            );
            assert_eq!(environment.constants().count(), count);
            for original in originals {
                assert_eq!(environment.find(original.name()), Some(&original));
            }
            assert!(preparation.lambdas.is_empty());
            assert!(preparation.constructors.is_empty());
        });
    }

    fn refused_name_model(environment: &Environment) {
        let mut preparation = Preparation::new(environment, IngressLimits::default());
        assert!(matches!(
            preparation.implementation_target(&name("Lean.Name.str")),
            Err(IngressError::UnsupportedNode {
                kind: "computed Name implementation differs from its pinned contract",
            })
        ));
        assert!(!preparation.name_model_checked);
        assert!(preparation.lambdas.is_empty());
        assert!(preparation.constructors.is_empty());
    }

    #[test]
    fn changed_computed_name_bodies_and_execution_metadata_are_refused() {
        use crate::runtime::array_iteration::replace;
        use fln_elab::externs::{self, ExternEntry};
        use fln_elab::implemented_by;

        crate::runtime::array_iteration::with_fixture(|environment| {
            let Some(ConstantInfo::Defn(original)) =
                environment.find(&name("Lean.Name.str._override"))
            else {
                panic!("the actual computed constructor override is a definition");
            };
            let mut changed = original.clone();
            changed.value = Expr::app(
                Expr::lam(
                    Name::anonymous(),
                    changed.base.type_.clone(),
                    Expr::bvar(0).unwrap(),
                    BinderInfo::Default,
                ),
                changed.value,
            );
            refused_name_model(&replace(environment, ConstantInfo::Defn(changed)));

            let Some(ConstantInfo::Opaque(original)) = environment.find(&name("mixHash")) else {
                panic!("the actual hash mixer is opaque");
            };
            let mut alternate = original.clone();
            alternate.base.name = name("alternateNameHashMixer");
            alternate.all = vec![alternate.base.name.clone()];
            let alternate_name = alternate.base.name.clone();
            let changed = environment
                .add_decl(ConstantInfo::Opaque(alternate))
                .unwrap();
            let changed =
                implemented_by::register(&changed, &name("mixHash"), &alternate_name).unwrap();
            assert_eq!(
                environment.entry(&name("mixHash")).unwrap().digest(),
                changed.entry(&name("mixHash")).unwrap().digest()
            );
            refused_name_model(&changed);

            let changed = externs::register(
                environment,
                &name("Lean.Name.str._override"),
                vec![ExternEntry::Standard {
                    backend: name("all"),
                    symbol: "foreign_computed_name_constructor".to_owned(),
                }],
            )
            .unwrap();
            refused_name_model(&changed);

            let Some(ConstantInfo::Defn(original)) = environment.find(&name("Lean.Name.hash"))
            else {
                panic!("the admitted logical hash has a body");
            };
            let mut companion = original.clone();
            companion.base.name = name("Lean.Name.hash._unsafe_rec");
            companion.all = vec![companion.base.name.clone()];
            assert!(!environment.contains(&companion.base.name));
            let changed = environment.add_decl(ConstantInfo::Defn(companion)).unwrap();
            refused_name_model(&changed);

            // A changed family layout is refused even when the selected edge
            // and every name still match. This is a private model-boundary
            // mutant, not a declaration admitted by either public checker.
            let Some(ConstantInfo::Ctor(original)) = environment.find(&name("Lean.Name.str"))
            else {
                panic!("the logical Name string node is a constructor");
            };
            let mut changed = original.clone();
            changed.num_fields += 1;
            refused_name_model(&replace(environment, ConstantInfo::Ctor(changed)));
        });
    }

    #[test]
    fn computed_name_validation_preserves_budget_and_initializer_refusals() {
        crate::runtime::array_iteration::with_fixture(|environment| {
            let mut preparation = Preparation::new(environment, IngressLimits::default());
            preparation.implementations().unwrap();
            preparation.limits.max_nodes = preparation.visited;
            assert!(matches!(
                preparation.implementation_target(&name("Lean.Name.str")),
                Err(IngressError::ResourceLimit { .. })
            ));
            assert!(!preparation.name_model_checked);
            preparation.limits = IngressLimits::default();
            assert_eq!(
                preparation
                    .implementation_target(&name("Lean.Name.str"))
                    .unwrap(),
                None
            );
            assert!(preparation.name_model_checked);

            let initializers = BTreeSet::from([name("mixHash")]);
            let mut preparation = preparation.with_runtime_initializers(&initializers);
            assert!(!preparation.name_model_checked);
            assert!(matches!(
                preparation.implementation_target(&name("Lean.Name.str")),
                Err(IngressError::UnsupportedNode {
                    kind: "computed Name implementation differs from its pinned contract",
                })
            ));
            assert!(!preparation.name_model_checked);
        });
    }

    #[test]
    fn noncomputable_computed_name_targets_are_not_hidden_by_the_adapter() {
        crate::runtime::array_iteration::with_fixture(|environment| {
            let changed =
                fln_elab::noncomputable::register(environment, &name("Lean.Name.str._override"))
                    .unwrap();
            let mut preparation = Preparation::new(&changed, IngressLimits::default());
            assert!(matches!(
                preparation.implementation_target(&name("Lean.Name.str")),
                Err(IngressError::NoncomputableDependency { name: dependency })
                    if dependency == name("Lean.Name.str._override")
            ));
            assert!(!preparation.name_model_checked);
            assert!(preparation.lambdas.is_empty());
            assert!(preparation.constructors.is_empty());
        });
    }

    #[test]
    fn ctor_idx_skips_preparation_for_non_impl_leaves() {
        for export in [
            name("Bool.ctorIdx"),
            Name::str(name("Bool"), "ctorIdx._impl"),
            Name::num(name("Bool.ctorIdx._impl"), 0),
        ] {
            let result = Preparation::checked_logical_ctor_idx_for_impl(&export, || {
                panic!("unexpected runtime preparation for {export:?}")
            });
            assert_eq!(result.unwrap(), (None, 0));
        }
    }

    #[test]
    fn pinned_ctor_idx_impls_use_logical_body_unless_mutated_or_redirected() {
        use crate::runtime::array_iteration::replace;
        use fln_elab::implemented_by;

        crate::runtime::array_iteration::with_fixture(|environment| {
            for label in ["Bool.ctorIdx", "Option.ctorIdx", "List.ctorIdx"] {
                let mut preparation = Preparation::new(environment, IngressLimits::default());
                assert!(
                    preparation
                        .logical_ctor_idx_implementation(&name(label))
                        .unwrap(),
                    "{label}"
                );
                assert_eq!(
                    preparation.implementation_target(&name(label)).unwrap(),
                    None,
                    "{label}"
                );
            }

            // Mutating `Bool.ctorIdx._impl`'s body disqualifies the logical shortcut.
            let ConstantInfo::Defn(mut mutated_impl) = environment
                .find(&name("Bool.ctorIdx._impl"))
                .unwrap()
                .clone()
            else {
                panic!("Bool.ctorIdx._impl must be a definition");
            };
            mutated_impl.value = Expr::lam(
                Name::anonymous(),
                Expr::const_(name("Bool"), vec![]),
                nat::literal(0),
                fln_core::expr::BinderInfo::Default,
            );
            let mutated_env = replace(environment, ConstantInfo::Defn(mutated_impl));
            let mut prep = Preparation::new(&mutated_env, IngressLimits::default());
            assert!(
                !prep
                    .logical_ctor_idx_implementation(&name("Bool.ctorIdx"))
                    .unwrap()
            );
            assert_eq!(
                prep.implementation_target(&name("Bool.ctorIdx")).unwrap(),
                Some(name("Bool.ctorIdx._impl"))
            );

            // Redirecting `Bool.ctorIdx` to a different target disqualifies it too.
            let ConstantInfo::Defn(mut alt) = environment
                .find(&name("Bool.ctorIdx._impl"))
                .unwrap()
                .clone()
            else {
                unreachable!();
            };
            let alt_name = name("customBoolCtorIdx");
            alt.base.name = alt_name.clone();
            alt.all = vec![alt_name.clone()];
            let redirected = environment.add_decl(ConstantInfo::Defn(alt)).unwrap();
            let redirected =
                implemented_by::register(&redirected, &name("Bool.ctorIdx"), &alt_name).unwrap();
            let mut prep = Preparation::new(&redirected, IngressLimits::default());
            assert!(
                !prep
                    .logical_ctor_idx_implementation(&name("Bool.ctorIdx"))
                    .unwrap()
            );

            // Mutating `Bool.ctorIdx`'s logical body so it disagrees with constructor
            // ordinals must disqualify the logical shortcut.
            let ConstantInfo::Defn(mut mutated_logical) =
                environment.find(&name("Bool.ctorIdx")).unwrap().clone()
            else {
                panic!("Bool.ctorIdx must be a definition");
            };
            mutated_logical.value = Expr::lam(
                Name::anonymous(),
                Expr::const_(name("Bool"), vec![]),
                nat::literal(0),
                fln_core::expr::BinderInfo::Default,
            );
            let bad_logical_env = replace(environment, ConstantInfo::Defn(mutated_logical));
            assert!(
                !Preparation::new(&bad_logical_env, IngressLimits::default())
                    .logical_ctor_idx_implementation(&name("Bool.ctorIdx"))
                    .unwrap()
            );

            // A runtime initializer or extern on `Bool.ctorIdx` disqualifies it too.
            let initializers = BTreeSet::from([name("Bool.ctorIdx")]);
            assert!(
                !Preparation::new(environment, IngressLimits::default())
                    .with_runtime_initializers(&initializers)
                    .logical_ctor_idx_implementation(&name("Bool.ctorIdx"))
                    .unwrap()
            );
            let extern_env = fln_elab::externs::register(
                environment,
                &name("Bool.ctorIdx"),
                vec![fln_elab::externs::ExternEntry::Standard {
                    backend: name("all"),
                    symbol: "custom_bool_ctor_idx".to_owned(),
                }],
            )
            .unwrap();
            assert!(
                !Preparation::new(&extern_env, IngressLimits::default())
                    .logical_ctor_idx_implementation(&name("Bool.ctorIdx"))
                    .unwrap()
            );

            // A mixed/poisoned extern table on `getObjTagNat` disqualifies the shortcut too.
            let poisoned_tag_env = fln_elab::externs::register(
                environment,
                &name("getObjTagNat"),
                vec![
                    fln_elab::externs::ExternEntry::Standard {
                        backend: name("c"),
                        symbol: "lean_obj_tag_nat".to_owned(),
                    },
                    fln_elab::externs::ExternEntry::Standard {
                        backend: name("all"),
                        symbol: "custom_tag_override".to_owned(),
                    },
                ],
            )
            .unwrap();
            assert!(
                !Preparation::new(&poisoned_tag_env, IngressLimits::default())
                    .logical_ctor_idx_implementation(&name("Bool.ctorIdx"))
                    .unwrap()
            );

            // Direct calls to `Bool.ctorIdx._impl` and `.ir` compilation resolve back
            // to the verified safe logical `Bool.ctorIdx` definition, while mutated
            // environments refuse to do so.
            assert_eq!(
                Preparation::new(environment, IngressLimits::default())
                    .implementation_target(&name("Bool.ctorIdx._impl"))
                    .unwrap(),
                Some(name("Bool.ctorIdx"))
            );
            let implementation = name("Bool.ctorIdx._impl");
            let (resolved, work) =
                Preparation::checked_logical_ctor_idx_for_impl(&implementation, || {
                    Preparation::new(environment, IngressLimits::default())
                })
                .unwrap();
            assert!(work > 0);
            assert_eq!(
                resolved.map(|def| def.base.name),
                Some(name("Bool.ctorIdx"))
            );
            assert_eq!(
                Preparation::checked_logical_ctor_idx_for_impl(&implementation, || {
                    Preparation::new(&bad_logical_env, IngressLimits::default())
                })
                .unwrap()
                .0,
                None
            );
            let limited = IngressLimits {
                max_nodes: 0,
                ..IngressLimits::default()
            };
            let check = |initializers| {
                Preparation::checked_logical_ctor_idx_for_impl(&implementation, || {
                    Preparation::new(environment, limited).with_runtime_initializers(initializers)
                })
            };
            assert_eq!(check(&initializers).unwrap(), (None, 0));
            assert!(matches!(
                check(&BTreeSet::new()),
                Err(IngressError::ResourceLimit {
                    resource: IngressResource::Nodes,
                    limit: 0,
                    observed: 1,
                })
            ));

            // Zero-constructor inductives (e.g., `Empty`) also qualify when their
            // pinned `ctorIdx -> ctorIdx._impl -> getObjTagNat` contract is intact.
            if environment.contains(&name("Empty.ctorIdx._impl")) {
                assert!(
                    Preparation::new(environment, IngressLimits::default())
                        .logical_ctor_idx_implementation(&name("Empty.ctorIdx"))
                        .unwrap()
                );
                assert_eq!(
                    Preparation::new(environment, IngressLimits::default())
                        .implementation_target(&name("Empty.ctorIdx._impl"))
                        .unwrap(),
                    Some(name("Empty.ctorIdx"))
                );
            }
        });
    }
}
