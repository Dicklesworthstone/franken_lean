use super::*;

pub(super) struct Plan {
    pub(super) headers: Vec<SourceHeader>,
    pub(super) order: Vec<usize>,
    pub(super) entry: usize,
}
impl Plan {
    pub(super) fn new(
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        provided: &std::collections::BTreeSet<Name>,
        meter: &mut Meter,
    ) -> Result<Self, SourceModuleCheckError> {
        Self::with_implicit_init(modules, entry, provided, meter, false)
    }

    pub(super) fn with_implicit_init(
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        provided: &std::collections::BTreeSet<Name>,
        meter: &mut Meter,
        implicit_init: bool,
    ) -> Result<Self, SourceModuleCheckError> {
        Self::for_targets(modules, entry, &[], provided, meter, implicit_init)
    }

    /// Visit targets in request order with one set of DFS colors. Shared
    /// imports execute once, without introducing any edges between siblings.
    pub(super) fn for_targets(
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        additional: &[Name],
        provided: &std::collections::BTreeSet<Name>,
        meter: &mut Meter,
        implicit_init: bool,
    ) -> Result<Self, SourceModuleCheckError> {
        if modules.is_empty() {
            return Err(SourceModuleCheckError::EmptyInput);
        }
        if modules.len() > meter.limits.max_modules {
            return Err(SourceModuleCheckError::Limit {
                resource: "modules",
                limit: meter.limits.max_modules,
            });
        }
        let mut by_name = BTreeMap::new();
        let mut total_bytes = 0usize;
        for (index, module) in modules.iter().enumerate() {
            validate_name(module.name, meter)?;
            if by_name.insert(module.name.clone(), index).is_some() {
                return Err(SourceModuleCheckError::DuplicateModule(module.name.clone()));
            }
            total_bytes = total_bytes
                .checked_add(module.source.len())
                .filter(|n| *n <= meter.limits.source.max_bytes)
                .ok_or(SourceModuleCheckError::Limit {
                    resource: "source bytes",
                    limit: meter.limits.source.max_bytes,
                })?;
        }
        let mut roots = Vec::new();
        for name in std::iter::once(entry).chain(additional) {
            validate_name(name, meter)?;
            roots.push(*by_name.get(name).ok_or_else(|| {
                SourceModuleCheckError::MissingModule {
                    importer: name.clone(),
                    module: name.clone(),
                }
            })?);
        }
        let mut headers = Vec::new();
        let mut dependencies = Vec::new();
        let mut imports = 0usize;
        for module in modules {
            meter.work(1)?;
            let mut header = parse_source_header(module.source).map_err(|error| {
                SourceModuleCheckError::Header {
                    module: module.name.clone(),
                    error,
                }
            })?;
            validate_source_header(module.name, &header)?;
            let has_init = (implicit_init || header.module_system) && !header.prelude;
            if has_init {
                // The two implicit Import rows have one graph dependency.
                // Preserve the original explicit rows, including duplicates.
                header.imports.insert(0, Name::from_components(["Init"]));
            }
            imports = imports
                .checked_add(header.imports.len())
                .filter(|n| *n <= meter.limits.max_imports)
                .ok_or(SourceModuleCheckError::Limit {
                    resource: "imports",
                    limit: meter.limits.max_imports,
                })?;
            let mut direct = Vec::new();
            for name in &header.imports {
                validate_name(name, meter)?;
                // An import the base engine already admitted from `.olean`
                // artifacts is satisfied there and adds no source edge.
                if !by_name.contains_key(name) && provided.contains(name) {
                    continue;
                }
                direct.push(by_name.get(name).copied().ok_or_else(|| {
                    SourceModuleCheckError::MissingModule {
                        importer: module.name.clone(),
                        module: name.clone(),
                    }
                })?);
            }
            headers.push(header);
            dependencies.push(direct);
        }
        let order = postorder_roots(&roots, &dependencies, modules, meter)?;
        if order.len() != modules.len() {
            let reached: std::collections::BTreeSet<_> = order.iter().copied().collect();
            let missing = by_name
                .iter()
                .find_map(|(name, &index)| (!reached.contains(&index)).then_some(name))
                .expect("unreachable module");
            return Err(SourceModuleCheckError::UnreachableModule(missing.clone()));
        }
        Ok(Self {
            headers,
            order,
            entry: roots[0],
        })
    }
}

pub(super) fn validate_name(name: &Name, meter: &mut Meter) -> Result<(), SourceModuleCheckError> {
    let mut cursor = name.clone();
    let mut depth = 0usize;
    let mut bytes = 0usize;
    while !cursor.is_anonymous() {
        meter.work(1)?;
        depth += 1;
        if depth > meter.limits.max_name_depth {
            return Err(SourceModuleCheckError::Limit {
                resource: "module name depth",
                limit: meter.limits.max_name_depth,
            });
        }
        match cursor.leaf_view() {
            LeafView::Str(component) if !component.is_empty() => {
                bytes = bytes
                    .checked_add(component.len())
                    .filter(|n| *n <= meter.limits.source.max_bytes)
                    .ok_or(SourceModuleCheckError::Limit {
                        resource: "module name bytes",
                        limit: meter.limits.source.max_bytes,
                    })?;
            }
            _ => return Err(SourceModuleCheckError::InvalidName(name.clone())),
        }
        cursor = cursor.parent();
    }
    if depth == 0 {
        return Err(SourceModuleCheckError::InvalidName(name.clone()));
    }
    Ok(())
}

/// Iterative DFS preserves direct-import order without recursive host stack use.
pub(super) fn postorder(
    root: usize,
    dependencies: &[Vec<usize>],
    modules: &[SourceModuleInput<'_>],
    meter: &mut Meter,
) -> Result<Vec<usize>, SourceModuleCheckError> {
    postorder_roots(&[root], dependencies, modules, meter)
}

fn postorder_roots(
    roots: &[usize],
    dependencies: &[Vec<usize>],
    modules: &[SourceModuleInput<'_>],
    meter: &mut Meter,
) -> Result<Vec<usize>, SourceModuleCheckError> {
    meter.work(modules.len())?;
    let mut colors = vec![0u8; modules.len()];
    let mut stack = Vec::new();
    let mut order = Vec::new();
    for &root in roots {
        if colors[root] == 2 {
            continue;
        }
        colors[root] = 1;
        stack.push((root, 0usize));
        while let Some((module, cursor)) = stack.last_mut() {
            meter.work(1)?;
            if let Some(&dependency) = dependencies[*module].get(*cursor) {
                *cursor += 1;
                match colors[dependency] {
                    0 => {
                        colors[dependency] = 1;
                        stack.push((dependency, 0));
                    }
                    1 => {
                        return Err(SourceModuleCheckError::Cycle(
                            modules[dependency].name.clone(),
                        ));
                    }
                    _ => {}
                }
            } else {
                colors[*module] = 2;
                order.push(*module);
                stack.pop();
            }
        }
    }
    Ok(order)
}
