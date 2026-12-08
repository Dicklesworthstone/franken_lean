//! Nested auxiliaries are applications, not new datatype declarations. Recover
//! their identities and order from the admitted recursor's motive telescope,
//! then reuse the ordinary mutual case/fold lowering and checked layout graph.
use super::*;

impl Preparation<'_> {
    pub(in crate::runtime) fn nested_group(
        &mut self,
        rec: &RecursorVal,
        levels: &[Level],
        args: &[Expr],
    ) -> Result<Option<Group>, IngressError> {
        let Some(owner) = rec.all.first() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Induct(owner)) = self.environment.find(owner) else {
            return Ok(None);
        };
        if rec.is_unsafe
            || owner.is_unsafe
            || owner.num_nested == 0
            || owner.all != rec.all
            || owner.num_params != rec.num_params
            || rec.num_motives as usize != rec.all.len().saturating_add(owner.num_nested as usize)
            || levels.len() != rec.base.level_params.len()
        {
            return Ok(None);
        }
        let prefix = (rec.num_params as usize)
            .checked_add(rec.num_motives as usize)
            .ok_or_else(|| unsupported("nested recursor prefix"))?;
        let major = prefix
            .checked_add(rec.num_minors as usize)
            .and_then(|n| n.checked_add(rec.num_indices as usize))
            .ok_or_else(|| unsupported("nested recursor arity"))?;
        let arity = major
            .checked_add(1)
            .ok_or_else(|| unsupported("nested recursor arity"))?;
        if args.len() < arity {
            return Ok(None);
        }
        let mut telescope =
            self.universe_instance(&rec.base.type_, &rec.base.level_params, levels)?;
        let mut shapes = Vec::new();
        let mut families = Vec::new();
        let mut constructor_counts = Vec::new();
        let mut constructor_families: Vec<Expr> = Vec::new();
        let mut indices = Vec::new();
        let mut first_member = std::collections::HashMap::<Expr, usize>::new();
        let mut shared_layouts =
            std::collections::HashMap::<Expr, std::collections::HashMap<Expr, usize>>::new();
        for (position, argument) in args[..major].iter().enumerate() {
            self.tick()?;
            let normal = self.type_head(&telescope)?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = normal.node()
            else {
                return Ok(None);
            };
            if (rec.num_params as usize..prefix).contains(&position) {
                let Some(member) = self.nested_member(binder_type)? else {
                    return Ok(None);
                };
                let index = position - rec.num_params as usize;
                let source = member.layout;
                if index < rec.all.len() && member.name != rec.all[index] {
                    return Ok(None);
                }
                if let Some(&first) = first_member.get(&source) {
                    let peers = shared_layouts.entry(source.clone()).or_default();
                    peers
                        .entry(constructor_families[first].clone())
                        .or_insert(first);
                    if peers
                        .insert(member.constructor_family.clone(), index)
                        .is_some()
                    {
                        // Even the full logical parameters fail to distinguish
                        // these motives. Neither constructor names nor ordering
                        // can supply the missing peer identity.
                        return Ok(None);
                    }
                } else {
                    first_member.insert(source.clone(), index);
                }
                let constructor_count = member.constructor_count;
                reserve(&mut constructor_families, self.limits.max_context_depth)?;
                constructor_families.push(member.constructor_family);
                reserve(&mut indices, self.limits.max_context_depth)?;
                indices.push(member.indices);
                let shape = match self.value_type(&source)? {
                    Some(ValueType::Constructor) => {
                        let Some(shape) = self.record_shape(&source)? else {
                            return Ok(None);
                        };
                        Some(shape)
                    }
                    // Retain the checked native representation; it cannot be
                    // projected or folded as a constructor object.
                    Some(_) => None,
                    None => return Ok(None),
                };
                reserve(&mut shapes, self.limits.max_context_depth)?;
                shapes.push(shape);
                reserve(&mut families, self.limits.max_context_depth)?;
                families.push(source);
                reserve(&mut constructor_counts, self.limits.max_context_depth)?;
                constructor_counts.push(constructor_count);
            }
            telescope = self.substitution(body, argument)?;
        }
        let normal = self.type_head(&telescope)?;
        let ExprNode::ForallE { binder_type, .. } = normal.node() else {
            return Ok(None);
        };
        let source = self.erase_data_indices(binder_type)?;
        // List (List Tree) and List Tree share constructor names. The actual
        // major TYPE selects the member, never a recursor spelling or a first
        // matching constructor name which would conflate those instantiations.
        let selected = if let Some(peers) = shared_layouts.get(&source) {
            self.logical_nested_peer(peers, binder_type)?
        } else {
            first_member.get(&source).copied()
        };
        let Some(selected) = selected else {
            return Ok(None);
        };
        // An unindexed, unambiguous group consumes only physical parameters.
        // Keep its existing treatment of open, erased value parameters. A
        // logical static parameter retained for codegen must be closed in
        // the peer closure, which is built in a different local scope.
        let constructor_families = if shared_layouts.is_empty() && indices.iter().all(Vec::is_empty)
        {
            None
        } else if constructor_families
            .iter()
            .any(|ty| ty.has_fvar() || ty.has_loose_bvars())
        {
            return Ok(None);
        } else {
            Some(constructor_families)
        };
        if indices[selected].len() != rec.num_indices as usize {
            return Ok(None);
        }
        let mut total = 0usize;
        let mut minor_offset = 0usize;
        for (index, count) in constructor_counts.into_iter().enumerate() {
            self.tick()?;
            if index == selected {
                minor_offset = total;
            }
            total = total
                .checked_add(count)
                .ok_or_else(|| unsupported("nested constructor count"))?;
        }
        let Some(shape) = &shapes[selected] else {
            return Ok(None);
        };
        if total != rec.num_minors as usize || rec.rules.len() != shape.constructors.len() {
            return Ok(None);
        }
        for (rule, constructor) in rec.rules.iter().zip(&shape.constructors) {
            self.tick()?;
            if rule.ctor != constructor.original
                || rule.nfields as usize != constructor.fields.len()
            {
                return Ok(None);
            }
        }
        Ok(Some(Group {
            shapes,
            families,
            constructor_families,
            shared_layouts,
            selected,
            indices,
            minor_offset,
            arity,
        }))
    }

    /// A constructor field may return a member after additional arguments.
    /// Use its admitted parameter application, before index erasure, to
    /// distinguish e.g. Children (Tree 0) from Children (Tree 1).
    pub(super) fn logical_nested_peer(
        &mut self,
        candidates: &std::collections::HashMap<Expr, usize>,
        type_: &Expr,
    ) -> Result<Option<usize>, IngressError> {
        let mut result = self.type_head(type_)?;
        while let ExprNode::ForallE { body, .. } = result.node() {
            self.tick()?;
            result = self.type_head(body)?;
        }
        let (head, args) = self.spine(&result)?;
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Induct(family)) = self.environment.find(name) else {
            return Ok(None);
        };
        let parameters = family.num_params as usize;
        if args.len() != parameters.saturating_add(family.num_indices as usize) {
            return Ok(None);
        }
        let key = args.into_iter().take(parameters).fold(head, Expr::app);
        Ok(candidates.get(&key).copied())
    }

    /// Recover each member's index telescope from its own admitted motive.
    /// The primary family and its container auxiliaries may have different
    /// numbers of indices. Only independent, supported data-index domains
    /// with the actual index binders in the major premise are executable.
    fn nested_member(&mut self, motive: &Expr) -> Result<Option<NestedMember>, IngressError> {
        let mut cursor = self.type_head(motive)?;
        let mut domains = Vec::new();
        loop {
            self.tick()?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = cursor.node()
            else {
                return Ok(None);
            };
            let tail = self.type_head(body)?;
            if matches!(tail.node(), ExprNode::Sort { .. }) {
                let family = self.type_head(binder_type)?;
                let (head, arguments) = self.spine(&family)?;
                let ExprNode::Const { name, levels } = head.node() else {
                    return Ok(None);
                };
                let Some(ConstantInfo::Induct(info)) = self.environment.find(name) else {
                    return Ok(None);
                };
                let parameters = info.num_params as usize;
                if info.is_unsafe
                    || info.num_indices as usize != domains.len()
                    || arguments.len() != parameters.saturating_add(domains.len())
                {
                    return Ok(None);
                }
                let (parameters, indices) = arguments.split_at(parameters);
                for (position, index) in indices.iter().rev().enumerate() {
                    self.tick()?;
                    if !matches!(index.node(), ExprNode::BVar { idx } if *idx as usize == position)
                    {
                        return Ok(None);
                    }
                }
                let Some(expected) = self.index_domains(info, levels, parameters)? else {
                    return Ok(None);
                };
                if expected != domains {
                    return Ok(None);
                }
                // Preserve logical static parameters such as List (Tree 0)
                // for reconstructing child indices. Layout discovery separately
                // erases that 0, so reading the physical key would lose it.
                let constructor_family = parameters.iter().cloned().fold(head.clone(), Expr::app);
                return Ok(Some(NestedMember {
                    name: name.clone(),
                    constructor_count: info.ctors.len(),
                    indices: domains,
                    constructor_family,
                    layout: self.erase_data_indices(&family)?,
                }));
            }
            let domain = self.normalize_type(binder_type)?;
            // The mutual runtime interface carries scalar indices. Type
            // indices require erased slots which this lane does not provide.
            if domain.has_loose_bvars()
                || domain.has_fvar()
                || matches!(domain.node(), ExprNode::Sort { .. })
            {
                return Ok(None);
            }
            reserve(&mut domains, self.limits.max_context_depth)?;
            domains.push(domain);
            cursor = tail;
        }
    }
}

struct NestedMember {
    name: Name,
    constructor_count: usize,
    indices: Vec<Expr>,
    constructor_family: Expr,
    layout: Expr,
}

#[cfg(test)]
mod tests {
    use super::*;
    fn environment() -> Environment {
        let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
        Engine::with_source_seed(limits).unwrap().into_complete().unwrap()
            .check_source_files(&[b"inductive Seq (A : Type) where | nil | cons (head : A) (tail : Seq A)\ninductive Rose (A : Type) where | node (value : A) (children : Seq (Rose A))"],
                &KVMap::new(), SourceCheckLimits::new(limits))
            .unwrap().into_complete().unwrap().engine.environment().clone()
    }
    fn rose(element: &str) -> Expr {
        Expr::app(
            Expr::const_(name("Rose"), vec![]),
            Expr::const_(name(element), vec![]),
        )
    }
    #[test]
    fn nested_layouts_close_the_cycle_without_conflating_element_specializations() {
        let env = environment();
        let mut prep = Preparation::new(&env, IngressLimits::default());
        assert_eq!(
            prep.value_type(&rose("Nat")).unwrap(),
            Some(ValueType::Constructor)
        );
        assert_eq!(prep.constructors.len(), 3);
        let original = prep.constructors.clone();
        let list = Expr::app(Expr::const_(name("Seq"), vec![]), rose("Nat"));
        assert_eq!(
            prep.value_type(&list).unwrap(),
            Some(ValueType::Constructor)
        );
        assert_eq!(prep.constructors, original);
        assert_eq!(
            prep.value_type(&rose("String")).unwrap(),
            Some(ValueType::Constructor)
        );
        assert_eq!(prep.constructors.len(), 6);
        assert!(
            prep.constructors
                .iter()
                .any(|ctor| ctor.fields.first() == Some(&ValueType::String))
        );
        assert!(
            prep.constructors
                .iter()
                .any(|ctor| ctor.fields.first() == Some(&ValueType::Nat))
        );
    }
    #[test]
    fn nested_discovery_exhaustion_rolls_back_every_executable_anchor() {
        let env = environment();
        for bound in [0, 1, 2] {
            let mut prep = Preparation::new(
                &env,
                IngressLimits {
                    fir: fln_comp::fir::ValidationLimits {
                        max_constructors: bound,
                        ..IngressLimits::default().fir
                    },
                    ..IngressLimits::default()
                },
            );
            assert!(matches!(
                prep.value_type(&rose("Nat")),
                Err(IngressError::ResourceLimit { .. })
            ));
            assert!(prep.value_types.records.is_empty());
            assert!(prep.value_types.closures.is_empty());
            assert!(prep.constructors.is_empty() && prep.interfaces.is_empty());
            prep.limits = IngressLimits::default();
            assert_eq!(
                prep.value_type(&rose("Nat")).unwrap(),
                Some(ValueType::Constructor)
            );
            let mut clean = Preparation::new(&env, IngressLimits::default());
            assert_eq!(
                clean.value_type(&rose("Nat")).unwrap(),
                Some(ValueType::Constructor)
            );
            assert_eq!(prep.constructors, clean.constructors);
            assert_eq!(prep.interfaces, clean.interfaces);
        }
    }
}
