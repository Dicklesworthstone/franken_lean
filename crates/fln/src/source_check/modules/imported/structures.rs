//! Imported structure metadata uses the declaring module's actual checked
//! constructors/projections. Parent targets belong to that module's import world.
use super::*;
use fln_elab::records::RecordError;
use fln_elab::records::imported::{StructureEntry, StructureField, StructureParent};

/// Both values came from checked declarations, but decoding does not preserve
/// allocation identity. Charge the exact structural comparison before using it
/// as metadata ownership evidence.
fn same_interface(left: &ConstantInfo, right: &ConstantInfo, work_left: &mut u64) -> Result<bool> {
    let mut remaining = usize::try_from(*work_left)
        .map_err(|_| SourceOleanImportError::Limit("structure interface comparison work"))?;
    let result = fln_elab::records::imported::same_interface(left, right, &mut remaining);
    *work_left = remaining as u64;
    result.map_err(|problem| {
        if problem == RecordError::ResourceLimit {
            SourceOleanImportError::Limit("structure interface comparison work")
        } else {
            SourceOleanImportError::Internal("structure interface comparison")
        }
    })
}

fn validate_owner(
    owners: &mut AttributeOwners<'_>,
    active: &Environment,
    module: &Name,
    declaration: &Name,
    work_left: &mut u64,
) -> Result<()> {
    let error = |reason| SourceOleanImportError::Metadata {
        module: module.clone(),
        declaration: declaration.clone(),
        reason,
    };
    let position = owners
        .declarations
        .binary_search_by(|info| info.constant_val().name.cmp(declaration))
        .map_err(|_| {
            error("a structure interface does not belong to this module's checked declarations")
        })?;
    let admitted = active
        .find(declaration)
        .ok_or_else(|| error("a structure interface has no active admitted declaration"))?;
    if !same_interface(owners.declarations[position], admitted, work_left)? {
        return Err(error(
            "a structure interface differs from its active admitted declaration",
        ));
    }
    if !owners.seen.insert(declaration.clone()) {
        return Err(error("duplicate structure interface ownership row"));
    }
    Ok(())
}

/// Memoized per-module transitive import-closure bitsets over a `CheckedOleanSet`.
///
/// Each module's reachability bitset is materialized at most once in post-order
/// over its direct imports (O(V + E) total ticks across an entire 10,976-module
/// Mathlib closure) so checking whether a candidate owner lies inside a module's
/// checked import closure is O(1) instead of repeating a full DFS per row.
pub(super) struct ModuleReachCache {
    closures: Vec<Option<Vec<u64>>>,
    words: usize,
    work_label: &'static str,
    alloc_label: &'static str,
    graph_label: &'static str,
}

impl ModuleReachCache {
    pub(super) fn new(
        module_count: usize,
        work_label: &'static str,
        alloc_label: &'static str,
        graph_label: &'static str,
    ) -> Self {
        Self {
            closures: Vec::new(),
            words: module_count.div_ceil(64),
            work_label,
            alloc_label,
            graph_label,
        }
    }

    fn tick(&self, work_left: &mut u64) -> Result<()> {
        *work_left = work_left
            .checked_sub(1)
            .ok_or(SourceOleanImportError::Limit(self.work_label))?;
        Ok(())
    }

    pub(super) fn closure<'s>(
        &'s mut self,
        checked: &CheckedOleanSet,
        indices: &BTreeMap<&Name, usize>,
        root: usize,
        work_left: &mut u64,
    ) -> Result<&'s [u64]> {
        if self.closures.is_empty() && !checked.modules.is_empty() {
            self.closures
                .try_reserve_exact(checked.modules.len())
                .map_err(|_| SourceOleanImportError::Limit(self.alloc_label))?;
            self.closures.resize_with(checked.modules.len(), || None);
        }
        if self.closures.get(root).is_some_and(Option::is_some) {
            return self.closures[root]
                .as_deref()
                .ok_or(SourceOleanImportError::Internal(self.graph_label));
        }
        let mut stack = vec![(root, false)];
        let mut visiting = HashSet::new();
        while let Some((node, ready)) = stack.pop() {
            if self.closures.get(node).is_some_and(Option::is_some) {
                continue;
            }
            if ready {
                visiting.remove(&node);
                let mut bits = Vec::new();
                bits.try_reserve_exact(self.words)
                    .map_err(|_| SourceOleanImportError::Limit(self.alloc_label))?;
                bits.resize(self.words, 0);
                bitset_insert(&mut bits, node);
                for import in &checked.modules[node].decoded.module.imports {
                    let dependency = indices
                        .get(&import.module)
                        .copied()
                        .ok_or(SourceOleanImportError::Internal(self.graph_label))?;
                    if let Some(dep_bits) = self.closures.get(dependency).and_then(Option::as_ref) {
                        bitset_union_into(&mut bits, dep_bits);
                    } else {
                        bitset_insert(&mut bits, dependency);
                    }
                }
                if let Some(slot) = self.closures.get_mut(node) {
                    *slot = Some(bits);
                }
                continue;
            }
            self.tick(work_left)?;
            visiting
                .try_reserve(1)
                .map_err(|_| SourceOleanImportError::Limit(self.alloc_label))?;
            if !visiting.insert(node) {
                continue;
            }
            stack
                .try_reserve(1)
                .map_err(|_| SourceOleanImportError::Limit(self.alloc_label))?;
            stack.push((node, true));
            for import in &checked.modules[node].decoded.module.imports {
                self.tick(work_left)?;
                let dependency = indices
                    .get(&import.module)
                    .copied()
                    .ok_or(SourceOleanImportError::Internal(self.graph_label))?;
                if self.closures.get(dependency).is_none_or(Option::is_none)
                    && !visiting.contains(&dependency)
                {
                    stack
                        .try_reserve(1)
                        .map_err(|_| SourceOleanImportError::Limit(self.alloc_label))?;
                    stack.push((dependency, false));
                }
            }
        }
        self.closures
            .get(root)
            .and_then(Option::as_deref)
            .ok_or(SourceOleanImportError::Internal(self.graph_label))
    }

    pub(super) fn contains(bits: &[u64], index: usize) -> bool {
        bitset_contains(bits, index)
    }
}

pub(super) struct Scopes<'a> {
    indices: BTreeMap<&'a Name, usize>,
    owners: BTreeMap<Name, Vec<(usize, &'a ConstantInfo)>>,
    reach: ModuleReachCache,
    work_left: u64,
}

fn bitset_contains(bits: &[u64], index: usize) -> bool {
    bits.get(index / 64)
        .is_some_and(|word| (*word & (1_u64 << (index % 64))) != 0)
}

fn bitset_insert(bits: &mut [u64], index: usize) {
    if let Some(word) = bits.get_mut(index / 64) {
        *word |= 1_u64 << (index % 64);
    }
}

fn bitset_union_into(dst: &mut [u64], src: &[u64]) {
    for (target, source) in dst.iter_mut().zip(src) {
        *target |= *source;
    }
}

impl<'a> Scopes<'a> {
    pub(super) fn new(
        checked: &'a CheckedOleanSet,
        rows: &[metadata::StructureEntry],
        work_left: u64,
    ) -> Result<Self> {
        let mut result = Self {
            indices: BTreeMap::new(),
            owners: BTreeMap::new(),
            reach: ModuleReachCache::new(
                checked.modules.len(),
                "structure parent import-closure work",
                "structure parent import-closure allocation",
                "structure parent import graph is incomplete",
            ),
            work_left,
        };
        if rows.is_empty() {
            return Ok(result);
        }
        for row in rows {
            result.tick()?;
            for parent in row
                .fields
                .iter()
                .filter_map(|field| field.subobject.as_ref())
                .chain(row.parents.iter().map(|parent| &parent.name))
            {
                result.tick()?;
                result.owners.entry(parent.clone()).or_default();
            }
        }
        for (index, module) in checked.modules.iter().enumerate() {
            result.tick()?;
            result.indices.insert(&module.name, index);
            for constant in &module.decoded.constants {
                result.tick()?;
                if let Some(owners) = result.owners.get_mut(constant.name()) {
                    owners.try_reserve(1).map_err(|_| {
                        SourceOleanImportError::Limit("structure parent ownership allocation")
                    })?;
                    owners.push((index, constant));
                }
            }
        }
        Ok(result)
    }

    fn tick(&mut self) -> Result<()> {
        self.work_left = self
            .work_left
            .checked_sub(1)
            .ok_or(SourceOleanImportError::Limit(
                "structure parent import-closure work",
            ))?;
        Ok(())
    }

    fn validate(
        &mut self,
        checked: &CheckedOleanSet,
        origin: &Environment,
        active: &Environment,
        module: usize,
        record: &Name,
        parent: &Name,
    ) -> Result<()> {
        self.tick()?;
        let error = |reason| SourceOleanImportError::Metadata {
            module: checked.modules[module].name.clone(),
            declaration: record.clone(),
            reason,
        };
        let target = active
            .find(parent)
            .ok_or_else(|| error("a structure parent is not admitted"))?;
        if let Some(original) = origin.find(parent)
            && same_interface(original, target, &mut self.work_left)?
        {
            return Ok(());
        }
        let reachable = self
            .reach
            .closure(checked, &self.indices, module, &mut self.work_left)?;
        if let Some(owners) = self.owners.get(parent) {
            for &(owner, constant) in owners {
                self.work_left =
                    self.work_left
                        .checked_sub(1)
                        .ok_or(SourceOleanImportError::Limit(
                            "structure parent owner comparison",
                        ))?;
                if ModuleReachCache::contains(reachable, owner)
                    && same_interface(constant, target, &mut self.work_left)?
                {
                    return Ok(());
                }
            }
        }
        Err(error(
            "a structure parent is outside this module's checked import closure",
        ))
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn module(
    checked: &CheckedOleanSet,
    origin: &Environment,
    active: &Environment,
    index: usize,
    count: usize,
    rows: &mut impl Iterator<Item = metadata::StructureEntry>,
    scopes: &mut Scopes<'_>,
    limits: &SourceOleanImportLimits,
    cancellation: Option<&dyn CancellationProbe>,
) -> Result<Outcome<Vec<StructureEntry>>> {
    let module = &checked.modules[index].name;
    let mut pending = Vec::new();
    pending
        .try_reserve_exact(count)
        .map_err(|_| SourceOleanImportError::Limit("structure metadata allocation"))?;
    let mut ownership = BTreeSet::new();
    let mut previous: Option<Name> = None;
    for _ in 0..count {
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "source-olean/structure",
            )));
        }
        let row = rows.next().ok_or(SourceOleanImportError::Internal(
            "structure count changed during decode",
        ))?;
        if previous
            .as_ref()
            .is_some_and(|previous| !previous.quick_lt(&row.name))
        {
            return Err(SourceOleanImportError::Metadata {
                module: module.clone(),
                declaration: row.name,
                reason: "this module's structure metadata is not strictly sorted",
            });
        }
        previous = Some(row.name.clone());
        ownership.insert(row.name.clone());
        // Bind the complete physical interface to declarations in this same
        // module, including constructors and private generated projections.
        if let Some(ConstantInfo::Induct(family)) = active.find(&row.name) {
            for constructor in &family.ctors {
                ownership.insert(constructor.clone());
            }
        }
        for projection in row
            .fields
            .iter()
            .map(|field| &field.projection)
            .chain(row.parents.iter().map(|parent| &parent.projection))
        {
            ownership.insert(projection.clone());
        }
        if ownership.len() > limits.metadata.max_entries {
            return Err(SourceOleanImportError::Limit(
                "structure interface ownership rows",
            ));
        }
        let mut parents = BTreeSet::new();
        for parent in row
            .fields
            .iter()
            .filter_map(|field| field.subobject.as_ref())
            .chain(row.parents.iter().map(|parent| &parent.name))
        {
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                    "source-olean/structure-parent",
                )));
            }
            if parents.insert(parent.clone()) {
                scopes.validate(checked, origin, active, index, &row.name, parent)?;
            }
        }
        pending.push(StructureEntry {
            name: row.name,
            fields: row
                .fields
                .into_iter()
                .map(|field| StructureField {
                    name: field.name,
                    projection: field.projection,
                    subobject: field.subobject,
                    binder_info: field.binder_info,
                })
                .collect(),
            parents: row
                .parents
                .into_iter()
                .map(|parent| StructureParent {
                    name: parent.name,
                    subobject: parent.subobject,
                    projection: parent.projection,
                })
                .collect(),
        });
    }
    let mut owners = AttributeOwners::new(
        &checked.modules[index].decoded.constants,
        ownership.len(),
        limits.check.max_declarations,
        limits.metadata.max_entries,
    )?;
    for declaration in ownership {
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "source-olean/structure-owner",
            )));
        }
        validate_owner(
            &mut owners,
            active,
            module,
            &declaration,
            &mut scopes.work_left,
        )?;
    }
    Ok(Outcome::Complete(pending))
}

pub(super) fn error(module: &Name, record: &Name, error: RecordError) -> SourceOleanImportError {
    if error == RecordError::ResourceLimit {
        return SourceOleanImportError::Limit("imported structure journal");
    }
    SourceOleanImportError::Metadata {
        module: module.clone(),
        declaration: record.clone(),
        reason: "structure metadata disagrees with its admitted constructor, projections or parents",
    }
}

#[cfg(test)]
#[path = "structures/tests.rs"]
mod tests;

#[cfg(test)]
mod memoized_closure_tests {
    use super::*;

    #[test]
    fn memoized_transitive_closures_check_deep_chains_in_linear_work() {
        let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
        let engine = Engine::with_source_seed(limits)
            .unwrap()
            .into_complete()
            .unwrap()
            .check_source_files(
                &[b"structure Parent where\n  value : Nat\nstructure Child extends Parent where\n  extra : Nat"],
                &KVMap::new(),
                SourceCheckLimits::new(limits),
            )
            .unwrap()
            .into_complete()
            .unwrap()
            .engine;
        let root = engine.logical_root(&KVMap::new());
        let mk_mod =
            |name: String, imports: Vec<Name>, constants: Vec<ConstantInfo>| CheckedOleanModule {
                name: Name::from_components([name.as_str()]),
                decoded: DecodedOlean {
                    header: OleanHeader {
                        version: OLEAN_ACCEPTED_VERSIONS[0],
                        flags: 0,
                        lean_version: OLEAN_PIN_TAG.into(),
                        githash: OLEAN_PIN_COMMIT.into(),
                        base_addr: 0,
                    },
                    walk: OleanWalkReport::default(),
                    module: OleanModuleData {
                        is_module: false,
                        imports: imports
                            .into_iter()
                            .map(|module| OleanModuleImport {
                                module,
                                import_all: false,
                                is_exported: true,
                                is_meta: false,
                            })
                            .collect(),
                        const_names: constants
                            .iter()
                            .map(|info| info.name().to_display_string())
                            .collect(),
                        constants: constants.len() as u64,
                        extra_const_names: 0,
                        extensions: vec![],
                    },
                    constants,
                    independent: IndependentReading::Unread("synthetic chain test".into()),
                    companion_parts_loaded: false,
                },
                base_logical_root: root,
                result_logical_root: root,
                declarations: vec![],
            };
        let parent_name = Name::from_components(["Parent"]);
        let child_name = Name::from_components(["Child"]);
        let parent_const = engine.environment.find(&parent_name).unwrap().clone();
        let run_chain = |n: usize| -> u64 {
            let mut modules = Vec::with_capacity(n + 1);
            modules.push(mk_mod("M0".into(), vec![], vec![parent_const.clone()]));
            for i in 1..n {
                modules.push(mk_mod(
                    format!("M{i}"),
                    vec![Name::from_components([format!("M{}", i - 1).as_str()])],
                    vec![],
                ));
            }
            modules.push(mk_mod("Unrelated".into(), vec![], vec![]));
            let checked = CheckedOleanSet {
                engine: engine.clone(),
                base_logical_root: root,
                result_logical_root: root,
                modules,
            };
            let row = metadata::StructureEntry {
                name: child_name.clone(),
                fields: vec![],
                parents: vec![metadata::StructureParent {
                    name: parent_name.clone(),
                    subobject: true,
                    projection: Name::from_components(["Child", "toParent"]),
                }],
            };
            let mut scopes = Scopes::new(&checked, std::slice::from_ref(&row), 200_000).unwrap();
            let start_work = scopes.work_left;
            for i in 0..n {
                scopes
                    .validate(
                        &checked,
                        &Environment::new(),
                        &engine.environment,
                        i,
                        &child_name,
                        &parent_name,
                    )
                    .unwrap();
            }
            let spent = start_work - scopes.work_left;
            assert!(
                scopes
                    .validate(
                        &checked,
                        &Environment::new(),
                        &engine.environment,
                        n,
                        &child_name,
                        &parent_name,
                    )
                    .is_err(),
                "unrelated sibling must remain outside the transitive closure"
            );
            spent
        };
        let spent_160 = run_chain(160);
        let spent_320 = run_chain(320);
        // Quadratic DFS would scale ~4x; memoized closures + per-query
        // interface comparison scale linearly (~2x).
        assert!(
            spent_320 * 10 < spent_160 * 22,
            "memoized reachability should scale linearly: 160={spent_160}, 320={spent_320}"
        );
    }
}
