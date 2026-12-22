//! Lake's library build. C emission consumes the same native IR that
//! was just encoded into the checked module. Never read IR from a build tree.
use super::*;
use fln::{IrArg, IrDecl, IrExpr, IrLit, IrModule, IrNat, IrStmt, IrTerminal, IrType};
use fln_core::lean_hash::{mix_hash, murmur_hash_64a};
use local_dependencies::{Package, Sources};
use std::fmt::Write as _;

pub(super) fn resolve<'a>(
    sources: &'a Sources,
    selector: &str,
) -> Result<Option<(&'a Package, Library)>, Failure> {
    let (packages, target) = match selector.split_once('/') {
        Some((package, target)) => {
            let owner = sources.package(package.strip_prefix('@').unwrap_or(package))?;
            (std::slice::from_ref(owner), target)
        }
        None => (sources.packages.as_slice(), selector),
    };
    let identity = fln_lake::canonical_package_name(target);
    for owner in packages {
        if let Some(target) = owner.config.targets.iter().find(|item| {
            item.kind == TargetKind::Library
                && fln_lake::canonical_package_name(&item.name) == identity
        }) {
            return Ok(Some((
                owner,
                library_source(&owner.root, &owner.config, target)?,
            )));
        }
    }
    Ok(None)
}

// In publication and snapshot order. Scan the full set even for legacy
// modules so an old module-only hash cannot survive a source format change.
pub(super) const LEGACY_FILES: usize = 6;
pub(super) const MODULE_FILES: usize = LEGACY_FILES + 4;

pub(super) fn paths(
    module: &Name,
    olean: &Path,
) -> Result<Option<[PathBuf; MODULE_FILES]>, Failure> {
    let relative = source_import_relative_path(module)?.with_extension("olean");
    let suffix = Path::new("lib/lean").join(&relative);
    if !olean.ends_with(&suffix) {
        return Ok(None);
    }
    let build = olean
        .ancestors()
        .nth(suffix.components().count())
        .ok_or_else(|| Failure::new("internal-fault", "missing library build directory"))?;
    let ir = build.join("ir").join(relative);
    Ok(Some([
        ir.with_extension("c"),
        ir.with_extension("setup.json"),
        ir.with_extension("c.hash"),
        olean.with_extension("olean.hash"),
        olean.with_extension("ilean.hash"),
        olean.with_extension("trace"),
        olean.with_extension("olean.server.hash"),
        olean.with_extension("olean.private.hash"),
        olean.with_extension("ir.sig.hash"),
        olean.with_extension("ir.hash"),
    ]))
}

pub(super) struct Inputs {
    package: String,
    module: Name,
    module_system: bool,
    imports: Vec<(String, bool)>,
    setup: Vec<u8>,
}

/// The setup follows visibility, unlike the build closure. A private edge
/// is visible one hop from an all-import, and only another all edge carries
/// private access farther. Revisit a shared node if a later path widens it.
fn setup_imports<'a>(
    source: &'a Module,
    modules: &'a BTreeMap<Name, Module>,
) -> BTreeMap<&'a Name, bool> {
    let legacy = !source.module_system;
    let mut pending = vec![(source, true)];
    let mut visible = BTreeMap::new();
    while let Some((module, all)) = pending.pop() {
        for edge in &module.import_specs {
            if !all && edge.public_at.is_none() {
                continue;
            }
            let Some(child) = modules.get(&edge.module) else {
                continue;
            };
            let private = legacy || (all && edge.all_at.is_some());
            if visible
                .get(&edge.module)
                .is_some_and(|old| *old || !private)
            {
                continue;
            }
            visible.insert(&edge.module, private);
            pending.push((child, private));
        }
    }
    visible
}

pub(super) fn prepare(
    plan: &BuildPlan<'_>,
    modules: &BTreeMap<Name, Module>,
    sources: &Sources,
    destinations: &BTreeMap<Name, (PathBuf, PathBuf)>,
) -> Result<BTreeMap<Name, Inputs>, Failure> {
    let mut roots = plan.libraries.clone();
    let mut objects = BTreeMap::new();
    for (name, (root, directory)) in destinations {
        let object = directory
            .join(source_import_relative_path(name)?)
            .with_extension("olean");
        let files = paths(name, &object)?
            .ok_or_else(|| Failure::new("internal-fault", "unexpected Lake object path"))?;
        // A partial old family also requires a full rebuild. Publication checks
        // again under the lock in case another invocation raced this scan.
        for file in files {
            check_path(root, &file, true)?;
            match std::fs::symlink_metadata(&file) {
                Ok(info) if info.is_file() => {
                    roots.insert(name.clone());
                }
                Ok(_) => {
                    return Err(Failure::input(format!(
                        "output is not a regular file: {}",
                        file.display()
                    )));
                }
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
                Err(error) => return Err(Failure::io(&file, error)),
            }
        }
        objects.insert(name, object);
    }
    let mut prepared = BTreeMap::new();
    let mut remaining = MAX_ARTIFACT_BYTES;
    let owner = |name: &Name| {
        sources
            .resolve_build_package(name, &plan.owners)?
            .map(|(package, _)| package)
            .ok_or_else(|| Failure::new("internal-fault", "unresolved library module owner"))
    };
    for name in companion_modules(&roots, modules) {
        let source = &modules[&name];
        // Package.id? uses the package's original name, not a dependency alias.
        let package = owner(&name)?.config.name.clone();
        let mut objects_json = Vec::new();
        for (dependency, private) in setup_imports(source, modules) {
            let path = objects
                .get(dependency)
                .ok_or_else(|| Failure::new("internal-fault", "missing library dependency path"))?;
            let file = |suffix| {
                artifact_part_path(path, suffix)
                    .to_str()
                    .map(json_string)
                    .ok_or_else(|| Failure::input("module setup requires a UTF-8 object path"))
            };
            let mut logical = vec![file("olean")?];
            let mut executable = String::new();
            if modules[dependency].module_system {
                logical.push(file("olean.server")?);
                if private {
                    logical.push(file("olean.private")?);
                }
                executable = format!(",[{},{}]", file("ir.sig")?, file("ir")?);
            }
            objects_json.push(format!(
                "{}:[[{}]{executable}]",
                json_string(&dependency.to_display_string()),
                logical.join(",")
            ));
        }
        // Only direct imports get C calls, in source order. The implicit
        // Init import contributes one runtime and one meta edge.
        let mut imports = Vec::new();
        let implicit = source.imports.len() - source.import_specs.len();
        for (index, import) in source.imports.iter().enumerate() {
            let prefix = if objects.contains_key(import) {
                if source.module_system && !modules[import].module_system {
                    return Err(Failure::unsupported(
                        "a module file cannot initialize a legacy import",
                    ));
                }
                format!("{}_", mangle(&owner(import)?.config.name))
            } else {
                // The toolchain's own libraries have unprefixed initializers.
                // A foreign package needs its actual package identity.
                let parts = source_module_components(import)
                    .ok_or_else(|| Failure::input("invalid import name"))?;
                if !matches!(
                    parts.first().map(String::as_str),
                    Some("Init" | "Lean" | "Std")
                ) {
                    return Err(Failure::unsupported(format!(
                        "C initializer package unavailable for {}",
                        import.to_display_string()
                    )));
                }
                String::new()
            };
            let call = format!("initialize_{prefix}{}", symbol(import)?);
            if index < implicit && source.module_system {
                imports.push((call.clone(), false));
                imports.push((call, true));
            } else {
                let meta =
                    index >= implicit && source.import_specs[index - implicit].meta_at.is_some();
                imports.push((call, meta));
            }
        }
        let setup = format!(
            "{{\"plugins\":[],\"package\":{},\"options\":{{}},\"name\":{},\"isModule\":{},\"importArts\":{{{}}},\"dynlibs\":[]}}\n",
            json_string(&package), json_string(&name.to_display_string()), source.module_system, objects_json.join(",")
        ).into_bytes();
        remaining = remaining.checked_sub(setup.len()).ok_or_else(too_large)?;
        prepared.insert(
            name.clone(),
            Inputs {
                package,
                module: name,
                module_system: source.module_system,
                imports,
                setup,
            },
        );
    }
    Ok(prepared)
}

fn too_large() -> Failure {
    Failure::new(
        "resource",
        "library artifacts exceed the module byte budget",
    )
}

// Lean.Compiler.NameMangling encodes scalar values, not their UTF-8 bytes.
fn mangle(text: &str) -> String {
    let mut out = String::new();
    for c in text.chars() {
        match c {
            'a'..='z' | 'A'..='Z' | '0'..='9' => out.push(c),
            '_' => out.push_str("__"),
            _ => {
                let n = u32::from(c);
                if n < 256 {
                    write!(out, "_x{n:02x}").unwrap();
                } else if n < 65536 {
                    write!(out, "_u{n:04x}").unwrap();
                } else {
                    write!(out, "_U{n:08x}").unwrap();
                }
            }
        }
    }
    out
}

fn symbol(name: &Name) -> Result<String, Failure> {
    let mut cursor = name.clone();
    let mut parts = Vec::new();
    while !cursor.is_anonymous() {
        parts.push(cursor.clone());
        cursor = cursor.parent();
    }
    if parts.is_empty() {
        return Err(Failure::unsupported("anonymous C symbol"));
    }
    let mut out = String::new();
    let mut prev_underscore = false;
    for component in parts.iter().rev() {
        if !out.is_empty() {
            out.push('_');
        }
        // Private names contain a numeric discriminator. Its trailing
        // separator distinguishes it from a text component starting in a digit.
        let part = match component.leaf_view() {
            fln::LeafView::Str(text) if !text.is_empty() => text,
            fln::LeafView::Num(n) if !component.component_overflowed() => {
                write!(out, "{n}_").unwrap();
                prev_underscore = false;
                continue;
            }
            _ => return Err(Failure::unsupported("invalid C name component")),
        };
        let encoded = mangle(part);
        let start = encoded.trim_start_matches('_');
        let hex = |prefix, width| {
            start
                .strip_prefix(prefix)
                .and_then(|rest| rest.get(..width))
                .is_some_and(|s| {
                    s.bytes()
                        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
                })
        };
        if prev_underscore
            || start.is_empty()
            || start.as_bytes()[0].is_ascii_digit()
            || hex('x', 2)
            || hex('u', 4)
            || hex('U', 8)
        {
            out.push_str("00");
        }
        out.push_str(&encoded);
        prev_underscore = part.ends_with('_');
    }
    Ok(out)
}

fn hash(bytes: &[u8]) -> u64 {
    // Lake/Build/Trace.lean: Hash.ofHashable mixes the runtime ByteArray
    // hash into Hash.nil, which the pin defines as Name.anonymous.hash.
    mix_hash(Name::anonymous().hash(), murmur_hash_64a(bytes, 11))
}

/// Recognize a borrowed object projection by the complete instruction stream.
/// No allocation, work, or release can be discarded when forwarding the input.
fn projection_slot(decl: &IrDecl) -> Option<u64> {
    let IrDecl::Function {
        params,
        result,
        body,
        sorry_dep: None,
        ..
    } = decl
    else {
        return None;
    };
    let [
        IrStmt::Inc {
            x,
            n: 1,
            checked,
            persistent: false,
        },
    ] = body.stmts.as_slice()
    else {
        return None;
    };
    (params
        .iter()
        .all(|p| p.borrow && matches!(p.ty, IrType::Object | IrType::TObject))
        && *checked == (*result == IrType::TObject)
        && params.iter().any(|p| p.x == *x && p.ty == *result)
        && *body.terminal == IrTerminal::Ret(IrArg::Var(*x)))
    .then_some(*x)
}

enum BorrowedBody<'a> {
    Projection(u64),
    Arithmetic {
        statements: &'a [IrStmt],
        result: u64,
    },
}

fn borrowed_body(decl: &IrDecl) -> Option<BorrowedBody<'_>> {
    if let Some(x) = projection_slot(decl) {
        return Some(BorrowedBody::Projection(x));
    }
    let IrDecl::Function {
        params,
        result: IrType::TObject,
        body,
        sorry_dep: None,
        ..
    } = decl
    else {
        return None;
    };
    if params.is_empty()
        || params
            .iter()
            .enumerate()
            .any(|(i, p)| !p.borrow || p.ty != IrType::TObject || p.x != i as u64 + 1)
    {
        return None;
    }
    let IrTerminal::Ret(IrArg::Var(result)) = body.terminal.as_ref() else {
        return None;
    };
    Some(BorrowedBody::Arithmetic {
        statements: &body.stmts,
        result: *result,
    })
}

/// Emit only authenticated binary calls, immediate literals and exact checked
/// releases. A worker borrows the inputs of both entry points. Each call
/// creates one owner, which must be released exactly once or returned.
fn emit_arithmetic(
    out: &mut String,
    arity: usize,
    statements: &[IrStmt],
    result: u64,
    cancellation: Option<&dyn fln::CancellationProbe>,
    unsupported: impl Fn() -> Failure,
) -> Result<(), Failure> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Slot {
        Borrowed,
        Owned,
        Released,
    }
    let mut slots = vec![(Slot::Borrowed, false); arity + 1];
    slots[0] = (Slot::Released, true);
    for statement in statements {
        if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
            return Err(Failure::new("cancelled", "library C emission cancelled"));
        }
        match statement {
            IrStmt::VDecl {
                x,
                ty: IrType::Tagged,
                expr: IrExpr::Lit(IrLit::Num(IrNat::Small(n))),
            } if *x == slots.len() as u64 && *n <= (usize::MAX >> 1) as u64 => {
                writeln!(
                    out,
                    "  lean_object *x{x} = lean_uint64_to_nat(UINT64_C({n}));"
                )
                .unwrap();
                slots.push((Slot::Borrowed, false));
            }
            IrStmt::VDecl {
                x,
                ty: IrType::TObject,
                expr: IrExpr::Fap { function, args },
            } if *x == slots.len() as u64 => {
                let symbol =
                    fln::ir::borrowed_nat_binary_symbol(function).ok_or_else(&unsupported)?;
                let [IrArg::Var(left), IrArg::Var(right)] = args.as_slice() else {
                    return Err(unsupported());
                };
                for operand in [*left, *right] {
                    let index = usize::try_from(operand).map_err(|_| unsupported())?;
                    let (slot, used) = slots.get_mut(index).ok_or_else(&unsupported)?;
                    if *slot == Slot::Released {
                        return Err(unsupported());
                    }
                    *used = true;
                }
                writeln!(out, "  lean_object *x{x} = {symbol}(x{left}, x{right});").unwrap();
                slots.push((Slot::Owned, false));
            }
            IrStmt::Dec {
                x,
                n: 1,
                checked: true,
                persistent: false,
            } => {
                let index = usize::try_from(*x).map_err(|_| unsupported())?;
                let Some((slot @ Slot::Owned, true)) = slots.get_mut(index) else {
                    return Err(unsupported());
                };
                writeln!(out, "  lean_dec(x{x});").unwrap();
                *slot = Slot::Released;
            }
            _ => return Err(unsupported()),
        }
        if out.len() > MAX_ARTIFACT_BYTES {
            return Err(too_large());
        }
    }
    let index = usize::try_from(result).map_err(|_| unsupported())?;
    let Some((owner @ Slot::Owned, _)) = slots.get_mut(index) else {
        return Err(unsupported());
    };
    *owner = Slot::Released;
    if slots
        .iter()
        .enumerate()
        .any(|(i, &(slot, used))| slot == Slot::Owned || (i != index && !used))
    {
        return Err(unsupported());
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum ConstantField {
    Tag(u64),
    Heap(usize),
}

/// Validate the entire nullary producer, including the retains of previously
/// initialized fields. A heap slot starts borrowed and each store consumes a
/// retain. Tagged values need no retain but must actually be used.
fn constant_fields(
    prefix: &[IrStmt],
    args: &[IrArg],
    initialized: &BTreeMap<&Name, usize>,
) -> Option<Vec<ConstantField>> {
    let mut slots = Vec::new();
    for statement in prefix {
        match statement {
            IrStmt::VDecl {
                x,
                ty: IrType::Tagged,
                expr: IrExpr::Ctor { info, args },
            } if *x == slots.len() as u64 + 1
                && args.is_empty()
                && fln::ir::is_object_constructor(info, 0) =>
            {
                slots.push((ConstantField::Tag(info.cidx), None));
            }
            IrStmt::VDecl {
                x,
                ty: IrType::TObject,
                expr: IrExpr::Fap { function, args },
            } if *x == slots.len() as u64 + 1 && args.is_empty() => {
                slots.push((ConstantField::Heap(*initialized.get(function)?), None));
            }
            IrStmt::Inc {
                x,
                n,
                checked: true,
                persistent: true,
            } if *n > 0 => {
                let (ConstantField::Heap(_), owners) =
                    slots.get_mut(usize::try_from(x.checked_sub(1)?).ok()?)?
                else {
                    return None;
                };
                if owners.replace(*n).is_some() {
                    return None;
                }
            }
            _ => return None,
        }
    }
    let mut fields = Vec::with_capacity(args.len());
    for arg in args {
        let IrArg::Var(v) = arg else { return None };
        let (field, owners) = slots.get_mut(usize::try_from(v.checked_sub(1)?).ok()?)?;
        *owners = Some(match field {
            ConstantField::Tag(_) => 0,
            ConstantField::Heap(_) => (*owners)?.checked_sub(1)?,
        });
        fields.push(*field);
    }
    slots.iter().all(|(_, n)| *n == Some(0)).then_some(fields)
}

/// A public value can refer to a private producer or another public value.
/// Only a complete persistent return transfers the same cached pointer.
fn persistent_target(decl: &IrDecl) -> Option<&Name> {
    let IrDecl::Function {
        params,
        result: IrType::TObject,
        body,
        sorry_dep: None,
        ..
    } = decl
    else {
        return None;
    };
    let [
        IrStmt::VDecl {
            x: 1,
            ty: IrType::TObject,
            expr: IrExpr::Fap { function, args },
        },
        IrStmt::Inc {
            x: 1,
            n: 1,
            checked: true,
            persistent: true,
        },
    ] = body.stmts.as_slice()
    else {
        return None;
    };
    (params.is_empty() && args.is_empty() && *body.terminal == IrTerminal::Ret(IrArg::Var(1)))
        .then_some(function)
}

/// IR is name sorted. Order the closed constructor graph by actual Fap
/// dependencies, and intern by constructor identity and canonical children.
/// This also shares equal subgraphs across independent source definitions.
fn emit_constants<'a>(
    ir: &'a IrModule,
    out: &mut String,
    init: &mut String,
    cancellation: Option<&dyn fln::CancellationProbe>,
) -> Result<BTreeMap<&'a Name, usize>, Failure> {
    let invalid = || Failure::unsupported("invalid native C constructor initializer");
    let mut pending = BTreeMap::new();
    let mut aliases = BTreeMap::<&Name, Vec<&Name>>::new();
    let mut dependents = BTreeMap::<&Name, Vec<&Name>>::new();
    let mut ready = BTreeSet::new();
    for decl in &ir.decls {
        let IrDecl::Function {
            name,
            params,
            result: IrType::TObject,
            body,
            sorry_dep: None,
        } = decl
        else {
            continue;
        };
        if !params.is_empty() {
            continue;
        }
        if let Some(target) = persistent_target(decl) {
            aliases.entry(target).or_default().push(name);
            continue;
        }
        let Some((
            IrStmt::VDecl {
                x,
                ty: IrType::Object,
                expr: IrExpr::Ctor { info, args },
            },
            prefix,
        )) = body.stmts.split_last()
        else {
            continue;
        };
        if args.is_empty()
            || !fln::ir::is_object_constructor(info, args.len())
            || *body.terminal != IrTerminal::Ret(IrArg::Var(*x))
        {
            return Err(invalid());
        }
        let mut missing = 0usize;
        let mut next = 1;
        for stmt in prefix {
            if let IrStmt::VDecl { expr, .. } = stmt {
                next += 1;
                if let IrExpr::Fap { function, .. } = expr {
                    missing += 1;
                    dependents.entry(function).or_default().push(name);
                }
            }
        }
        if *x != next
            || pending
                .insert(name, (missing, info, args, prefix))
                .is_some()
        {
            return Err(invalid());
        }
        if missing == 0 {
            ready.insert(name);
        }
    }
    let mut initialized = BTreeMap::new();
    let mut pool = BTreeMap::new();
    while let Some(name) = ready.pop_first() {
        if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
            return Err(Failure::new("cancelled", "library C emission cancelled"));
        }
        let (_, info, args, prefix) = pending.remove(name).ok_or_else(invalid)?;
        let fields = constant_fields(prefix, args, &initialized).ok_or_else(invalid)?;
        let key = (&info.name, info.cidx, fields);
        let index = if let Some(index) = pool.get(&key) {
            *index
        } else {
            let index = pool.len();
            // Reserve the complete flexible array in static storage, as in
            // the pinned C backend. The zero-initialized reference count
            // denotes a persistent object (ABI_CONTRACT §3). Populate tags
            // through lean_box so the emitter never encodes pointer bits.
            let n = args.len();
            writeln!(
                out,
                "static lean_ctor_object fln_storage_{index} = {{\n  .m_header = {{ .m_cs_sz = sizeof(lean_ctor_object) + {n} * sizeof(lean_object *), .m_other = {n}, .m_tag = {} }},\n  .m_objs = {{ {} }}\n}};\nstatic lean_object *const fln_closed_{index} = &fln_storage_{index}.m_header;",
                info.cidx, "NULL, ".repeat(n)
            )
            .unwrap();
            for (i, field) in key.2.iter().enumerate() {
                let value = match field {
                    ConstantField::Tag(tag) => format!("lean_box({tag})"),
                    ConstantField::Heap(child) => format!("fln_closed_{child}"),
                };
                writeln!(init, "  lean_ctor_set(fln_closed_{index}, {i}, {value});").unwrap();
            }
            if out.len().saturating_add(init.len()) > MAX_ARTIFACT_BYTES {
                return Err(too_large());
            }
            pool.insert(key, index);
            index
        };
        // Notify users of every alias, even when a consumer sorts before
        // the exported name. An alias cycle has no initialized root.
        let mut resolved = vec![name];
        while let Some(value) = resolved.pop() {
            if initialized.insert(value, index).is_some() {
                return Err(invalid());
            }
            if let Some(names) = aliases.remove(value) {
                resolved.extend(names);
            }
            for user in dependents.remove(value).unwrap_or_default() {
                let missing = &mut pending.get_mut(user).ok_or_else(invalid)?.0;
                *missing = missing.checked_sub(1).ok_or_else(invalid)?;
                if *missing == 0 {
                    ready.insert(user);
                }
            }
        }
    }
    if !pending.is_empty() || !aliases.is_empty() {
        return Err(invalid());
    }
    Ok(initialized)
}

/// Constructor stores consume one owner each, including when the same slot
/// occurs twice. Tagged values can be reused without a retain. No caller
/// cleanup follows this body, so every other owner must move exactly once.
fn emit_constructors(
    out: &mut String,
    decl: &IrDecl,
    constants: &BTreeMap<&Name, usize>,
    cancellation: Option<&dyn fln::CancellationProbe>,
    unsupported: impl Fn() -> Failure,
) -> Result<(), Failure> {
    let IrDecl::Function {
        params,
        body,
        result: IrType::Object | IrType::TObject,
        sorry_dep: None,
        ..
    } = decl
    else {
        return Err(unsupported());
    };
    // A persistent load starts without a retain budget. Distinguish an
    // unused load (None) from a fully consumed budget (Some(0)).
    let mut slots = vec![(&IrType::Erased, Some(0_u64), false)];
    for param in params {
        if param.borrow
            || param.x != slots.len() as u64
            || !matches!(param.ty, IrType::Object | IrType::TObject)
        {
            return Err(unsupported());
        }
        slots.push((&param.ty, Some(1), false));
    }
    for statement in &body.stmts {
        if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
            return Err(Failure::new("cancelled", "library C emission cancelled"));
        }
        match statement {
            IrStmt::VDecl {
                x,
                ty: IrType::TObject,
                expr: IrExpr::Fap { function, args },
            } if *x == slots.len() as u64 && args.is_empty() => {
                let index = constants.get(function).ok_or_else(&unsupported)?;
                writeln!(out, "  lean_object *x{x} = fln_closed_{index};").unwrap();
                slots.push((&IrType::TObject, None, true));
            }
            IrStmt::Inc {
                x,
                n,
                checked,
                persistent,
            } if *n > 0 => {
                let index = usize::try_from(*x).map_err(|_| unsupported())?;
                let (ty, owners, cached) = slots.get_mut(index).ok_or_else(&unsupported)?;
                if persistent != cached
                    || **ty == IrType::Tagged
                    || *checked != (**ty == IrType::TObject)
                {
                    return Err(unsupported());
                }
                if *cached {
                    if owners.replace(*n).is_some() {
                        return Err(unsupported());
                    }
                    continue;
                }
                let live = owners
                    .as_mut()
                    .filter(|count| **count != 0)
                    .ok_or_else(&unsupported)?;
                *live = live.checked_add(*n).ok_or_else(&unsupported)?;
                let suffix = if *checked { "" } else { "_ref" };
                if *n == 1 {
                    writeln!(out, "  lean_inc{suffix}(x{x});").unwrap();
                } else {
                    writeln!(out, "  lean_inc{suffix}_n(x{x}, {n});").unwrap();
                }
            }
            IrStmt::VDecl {
                x,
                ty,
                expr: IrExpr::Ctor { info, args },
            } if *x == slots.len() as u64 && fln::ir::is_object_constructor(info, args.len()) => {
                let tag = info.cidx;
                if args.is_empty() && *ty == IrType::Tagged {
                    writeln!(out, "  lean_object *x{x} = lean_box({tag});").unwrap();
                } else if !args.is_empty() && *ty == IrType::Object {
                    writeln!(
                        out,
                        "  lean_object *x{x} = lean_alloc_ctor({tag}, {}, 0);",
                        args.len()
                    )
                    .unwrap();
                    for (field, arg) in args.iter().enumerate() {
                        let IrArg::Var(v) = arg else {
                            return Err(unsupported());
                        };
                        let index = usize::try_from(*v).map_err(|_| unsupported())?;
                        let (kind, owners, _) = slots.get_mut(index).ok_or_else(&unsupported)?;
                        if **kind == IrType::Tagged {
                            *owners = Some(0);
                        } else {
                            let live = owners.as_mut().ok_or_else(&unsupported)?;
                            *live = live.checked_sub(1).ok_or_else(&unsupported)?;
                        }
                        writeln!(out, "  lean_ctor_set(x{x}, {field}, x{v});").unwrap();
                    }
                } else {
                    return Err(unsupported());
                }
                slots.push((ty, Some(1), false));
            }
            _ => return Err(unsupported()),
        }
        if out.len() > MAX_ARTIFACT_BYTES {
            return Err(too_large());
        }
    }
    let returned = slots.len() - 1;
    if returned <= params.len()
        || slots[returned] != (&IrType::Object, Some(1), false)
        || slots[..returned]
            .iter()
            .any(|(_, owners, _)| *owners != Some(0))
        || *body.terminal != IrTerminal::Ret(IrArg::Var(returned as u64))
    {
        return Err(unsupported());
    }
    writeln!(out, "  return x{returned};\n}}").unwrap();
    Ok(())
}

/// The owned adapter calls the borrowed entry with every input in order, then
/// releases every owner. Inline only this exact call to a local definition.
fn boxed_body<'a>(ir: &'a IrModule, decl: &IrDecl) -> Option<BorrowedBody<'a>> {
    let IrDecl::Function {
        name,
        params,
        result,
        body,
        sorry_dep: None,
    } = decl
    else {
        return None;
    };
    let [
        IrStmt::VDecl {
            x,
            ty,
            expr: IrExpr::Fap { function, args },
        },
        drops @ ..,
    ] = body.stmts.as_slice()
    else {
        return None;
    };
    let index = ir
        .decls
        .binary_search_by(|d| d.name().quick_cmp(function))
        .ok()?;
    let target = ir.decls.get(index)?;
    let IrDecl::Function {
        params: inputs,
        result: output,
        ..
    } = target
    else {
        return None;
    };
    if *name != Name::str(function.clone(), "_boxed")
        || *x != params.len() as u64 + 1
        || ty != result
        || output != result
        || *body.terminal != IrTerminal::Ret(IrArg::Var(*x))
        || [inputs.len(), args.len(), drops.len()] != [params.len(); 3]
    {
        return None;
    }
    for ((param, input), (arg, drop)) in params
        .iter()
        .zip(inputs)
        .zip(args.iter().zip(drops.iter().rev()))
    {
        if param.borrow
            || param.ty != input.ty
            || param.x != input.x
            || *arg != IrArg::Var(param.x)
            || !matches!(drop, IrStmt::Dec { x, n: 1, checked, persistent: false }
                if *x == param.x && *checked == (param.ty == IrType::TObject))
        {
            return None;
        }
    }
    borrowed_body(target)
}

/// A byte projection returns one argument, with no work or ownership change.
/// For its boxed entry, verify every unbox, call operand and final box before
/// forwarding the immediate. Never infer a body from a wrapper's name.
fn byte_projection(ir: &IrModule, decl: &IrDecl) -> Option<u64> {
    let IrDecl::Function {
        name,
        params,
        result,
        body,
        sorry_dep: None,
    } = decl
    else {
        return None;
    };
    let IrTerminal::Ret(IrArg::Var(ret)) = body.terminal.as_ref() else {
        return None;
    };
    if params.is_empty()
        || params
            .iter()
            .enumerate()
            .any(|(i, p)| p.borrow || p.x != i as u64 + 1 || p.ty != *result)
    {
        return None;
    }
    if *result == IrType::UInt8 {
        return (body.stmts.is_empty() && params.iter().any(|p| p.x == *ret)).then_some(*ret);
    }
    let [
        unbox @ ..,
        IrStmt::VDecl {
            x: call,
            ty: IrType::UInt8,
            expr: IrExpr::Fap { function, args },
        },
        IrStmt::VDecl {
            x: boxed,
            ty: IrType::Tagged,
            expr: IrExpr::Box {
                ty: IrType::UInt8,
                x,
            },
        },
    ] = body.stmts.as_slice()
    else {
        return None;
    };
    let arity = params.len() as u64;
    if *result != IrType::Tagged
        || *name != Name::str(function.clone(), "_boxed")
        || unbox.len() != params.len()
        || args.len() != params.len()
        || *call != 2 * arity + 1
        || x != call
        || *boxed != call + 1
        || ret != boxed
    {
        return None;
    }
    for ((p, stmt), arg) in params.iter().zip(unbox).zip(args) {
        if !matches!(stmt, IrStmt::VDecl { x, ty: IrType::UInt8, expr: IrExpr::Unbox { x: input } }
            if *input == p.x && *x == arity + p.x && *arg == IrArg::Var(*x))
        {
            return None;
        }
    }
    let index = ir
        .decls
        .binary_search_by(|d| d.name().quick_cmp(function))
        .ok()?;
    let target = ir.decls.get(index)?;
    if !matches!(target, IrDecl::Function { params: inputs, result: IrType::UInt8, .. }
        if inputs.len() == params.len())
    {
        return None;
    }
    byte_projection(ir, target)
}

impl Inputs {
    pub(super) fn emit(
        &self,
        ir: &IrModule,
        family: &ModuleArtifacts,
        source: &[u8],
        checked: fln::LogicalRoot,
        cancellation: Option<&dyn fln::CancellationProbe>,
    ) -> Result<Vec<Vec<u8>>, Failure> {
        let ilean = family
            .ilean
            .as_deref()
            .ok_or_else(|| Failure::new("internal-fault", "library lacks editor metadata"))?;
        let c = self.emit_c(ir, cancellation)?;
        let o = hash(&family.exported);
        let i = hash(ilean);
        let h = hash(&c);
        // This is deliberately a native build identity. Lake's own compiler
        // must not mistake our output for a hit on its toolchain trace.
        let inputs = [
            ("FrankenLean C/2", hash(b"fln.lake.c/2")),
            ("source", hash(source)),
            ("setup", hash(&self.setup)),
            ("checked environment", hash(checked.to_string().as_bytes())),
        ];
        let dep = inputs
            .iter()
            .fold(Name::anonymous().hash(), |total, (_, next)| {
                mix_hash(total, *next)
            });
        let inputs = inputs
            .map(|(label, value)| format!("[\"{label}\",\"{value:016x}\"]"))
            .join(",");
        let mut logical = format!("\"{o:016x}.olean\"");
        let mut executable = String::new();
        let extra = match (
            self.module_system,
            &family.companions,
            &family.ir_sig,
            &family.ir,
        ) {
            (true, Some(parts), Some(sig), Some(code)) => {
                let server = hash(&parts.server);
                let private = hash(&parts.private);
                let rs = hash(sig);
                let r = hash(code);
                write!(
                    logical,
                    ",\"{server:016x}.olean.server\",\"{private:016x}.olean.private\""
                )
                .unwrap();
                executable = format!("\"rs\":\"{rs:016x}.ir.sig\",\"r\":\"{r:016x}.ir\",");
                Some([server, private, rs, r])
            }
            (false, None, None, None) => None,
            _ => {
                return Err(Failure::new(
                    "internal-fault",
                    "inconsistent library IR family",
                ));
            }
        };
        let trace = format!(
            "{{\"synthetic\":false,\"schemaVersion\":\"2025-09-10\",\"outputs\":{{{executable}\"o\":[{logical}],\"m\":{},\"i\":\"{i:016x}.ilean\",\"c\":\"{h:016x}.c\"}},\"log\":[],\"inputs\":[{inputs}],\"depHash\":\"{dep:016x}\"}}\n",
            self.module_system
        );
        let mut files = vec![
            c,
            self.setup.clone(),
            format!("{h:016x}").into_bytes(),
            format!("{o:016x}").into_bytes(),
            format!("{i:016x}").into_bytes(),
            trace.into_bytes(),
        ];
        if let Some(hashes) = extra {
            files.extend(hashes.map(|digest| format!("{digest:016x}").into_bytes()));
        }
        Ok(files)
    }

    fn emit_c(
        &self,
        ir: &IrModule,
        cancellation: Option<&dyn fln::CancellationProbe>,
    ) -> Result<Vec<u8>, Failure> {
        if !ir.initializers.is_empty() || !ir.uninterpreted.is_empty() {
            return Err(Failure::unsupported(
                "C emission for module initialization actions is unavailable",
            ));
        }
        let package = mangle(&self.package);
        let mut out = String::from(
            "#include <lean/lean.h>\n#ifdef __cplusplus\nextern \"C\" {\n#endif\nvoid lean_initialize_runtime_module(void);\n",
        );
        let mut init = String::new();
        let mut meta = String::new();
        let mut combined = String::new();
        for (import, is_meta) in &self.imports {
            writeln!(out, "lean_object *{import}(uint8_t);").unwrap();
            if self.module_system {
                let runtime = format!("runtime_{import}");
                writeln!(out, "lean_object *{runtime}(uint8_t);").unwrap();
                call_initializer(if *is_meta { &mut meta } else { &mut init }, &runtime);
                call_initializer(&mut combined, import);
            } else {
                call_initializer(&mut init, import);
            }
        }
        let values = emit_constants(ir, &mut out, &mut init, cancellation)?;
        // IR is name sorted, not dependency sorted. Nullary value producers
        // become persistent before any export borrows their cached value.
        let mut literals = BTreeMap::new();
        let mut aliases = Vec::new();
        for decl in &ir.decls {
            if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
                return Err(Failure::new("cancelled", "library C emission cancelled"));
            }
            let unsupported = || {
                Failure::unsupported(format!(
                    "native C lowering unavailable for {} in {}",
                    decl.name().to_display_string(),
                    self.module.to_display_string()
                ))
            };
            let IrDecl::Function {
                name,
                params,
                result,
                body,
                sorry_dep: None,
            } = decl
            else {
                return Err(unsupported());
            };
            if let Some(index) = values.get(name) {
                if persistent_target(decl).is_some() {
                    let symbol = symbol(name).map_err(|_| unsupported())?;
                    writeln!(out, "LEAN_EXPORT lean_object *lp_{package}_{symbol} = &fln_storage_{index}.m_header;").unwrap();
                    if out.len().saturating_add(init.len()) > MAX_ARTIFACT_BYTES {
                        return Err(too_large());
                    }
                }
                continue;
            }
            // An unsupported body can introduce a numbered helper before
            // its public entry. Identify the declaration in either order.
            let symbol = format!("lp_{package}_{}", symbol(name).map_err(|_| unsupported())?);
            let IrTerminal::Ret(IrArg::Var(ret)) = body.terminal.as_ref() else {
                return Err(unsupported());
            };
            if matches!(result, IrType::UInt8 | IrType::Tagged) {
                let selected = byte_projection(ir, decl).ok_or_else(unsupported)?;
                let ty = if *result == IrType::UInt8 {
                    "uint8_t "
                } else {
                    "lean_object *"
                };
                write!(out, "LEAN_EXPORT {ty}{symbol}(").unwrap();
                for (i, p) in params.iter().enumerate() {
                    if i != 0 {
                        out.push_str(", ");
                    }
                    write!(out, "{ty}x{}", p.x).unwrap();
                }
                out.push_str(") {\n");
                for p in params.iter().filter(|p| p.x != selected) {
                    writeln!(out, "  (void)x{};", p.x).unwrap();
                }
                writeln!(out, "  return x{selected};\n}}").unwrap();
                if out.len().saturating_add(init.len()) > MAX_ARTIFACT_BYTES {
                    return Err(too_large());
                }
                continue;
            }
            if !matches!(result, IrType::Object | IrType::TObject) {
                return Err(unsupported());
            }
            if !params.is_empty() {
                write!(out, "LEAN_EXPORT lean_object *{symbol}(").unwrap();
                for (index, param) in params.iter().enumerate() {
                    if index != 0 {
                        out.push_str(", ");
                    }
                    write!(out, "lean_object *x{}", param.x).unwrap();
                }
                out.push_str(") {\n");
                let Some(operation) = borrowed_body(decl).or_else(|| boxed_body(ir, decl)) else {
                    emit_constructors(&mut out, decl, &values, cancellation, unsupported)?;
                    if out.len().saturating_add(init.len()) > MAX_ARTIFACT_BYTES {
                        return Err(too_large());
                    }
                    continue;
                };
                // Secure an owned result before any release, including when
                // arguments alias. The primitive already returns one owner.
                let suffix = |ty: &IrType| if *ty == IrType::Object { "_ref" } else { "" };
                let returned = match operation {
                    BorrowedBody::Projection(x) => {
                        writeln!(out, "  lean_inc{}(x{x});", suffix(result)).unwrap();
                        x
                    }
                    BorrowedBody::Arithmetic { statements, result } => {
                        // The adapter's result slot can differ from the worker's.
                        emit_arithmetic(
                            &mut out,
                            params.len(),
                            statements,
                            result,
                            cancellation,
                            unsupported,
                        )?;
                        result
                    }
                };
                for param in params.iter().rev() {
                    if !param.borrow {
                        writeln!(out, "  lean_dec{}(x{});", suffix(&param.ty), param.x).unwrap();
                    } else if matches!(operation, BorrowedBody::Projection(_))
                        && param.x != returned
                    {
                        writeln!(out, "  (void)x{};", param.x).unwrap();
                    }
                }
                writeln!(out, "  return x{returned};\n}}").unwrap();
                if out.len().saturating_add(init.len()) > MAX_ARTIFACT_BYTES {
                    return Err(too_large());
                }
                continue;
            }
            writeln!(out, "LEAN_EXPORT lean_object *{symbol};").unwrap();
            let (ty, value) = match body.stmts.as_slice() {
                [
                    IrStmt::VDecl {
                        x: 1,
                        ty: IrType::Tagged,
                        expr: IrExpr::Ctor { info, args },
                    },
                ] if *ret == 1
                    && *result == IrType::TObject
                    && args.is_empty()
                    && fln::ir::is_object_constructor(info, 0) =>
                {
                    writeln!(init, "  {symbol} = lean_box({});", info.cidx).unwrap();
                    literals.insert(name, (symbol, &IrType::Tagged));
                    if out.len().saturating_add(init.len()) > MAX_ARTIFACT_BYTES {
                        return Err(too_large());
                    }
                    continue;
                }
                [
                    IrStmt::VDecl {
                        x,
                        ty,
                        expr: IrExpr::Lit(value),
                    },
                ] if x == ret => (ty, value),
                [
                    IrStmt::VDecl {
                        x,
                        ty: IrType::TObject,
                        expr: IrExpr::Fap { function, args },
                    },
                    IrStmt::Inc {
                        x: retained,
                        n: 1,
                        checked: true,
                        persistent: false,
                    },
                ] if args.is_empty() && x == ret && x == retained => {
                    aliases.push((symbol, function, result));
                    continue;
                }
                _ => return Err(unsupported()),
            };
            match (ty, value) {
                (IrType::Object, IrLit::Str(text)) => {
                    if text.len() > MAX_ARTIFACT_BYTES.saturating_sub(init.len()) / 4 {
                        return Err(too_large());
                    }
                    write!(init, "  {symbol} = lean_mk_string_unchecked(\"").unwrap();
                    // Three-digit octal escapes delimit every byte, including
                    // embedded NULs, quotes, newlines and trigraph sequences.
                    for byte in text.bytes() {
                        write!(init, "\\{byte:03o}").unwrap();
                    }
                    writeln!(init, "\", {}, {});", text.len(), text.chars().count()).unwrap();
                }
                (IrType::TObject | IrType::Tagged, IrLit::Num(IrNat::Small(value)))
                    if *result == IrType::TObject =>
                {
                    writeln!(init, "  {symbol} = lean_uint64_to_nat(UINT64_C({value}));").unwrap();
                }
                _ => return Err(unsupported()),
            }
            writeln!(init, "  lean_mark_persistent({symbol});").unwrap();
            literals.insert(name, (symbol, ty));
            if out.len().saturating_add(init.len()) > MAX_ARTIFACT_BYTES {
                return Err(too_large());
            }
        }
        for (alias, producer, result) in aliases {
            let Some((target, ty)) = literals.get(producer) else {
                return Err(Failure::unsupported(format!(
                    "C constant initializer unavailable for {}",
                    producer.to_display_string()
                )));
            };
            if *result == IrType::Object && **ty != IrType::Object {
                return Err(Failure::unsupported(
                    "C constant has incompatible representation",
                ));
            }
            // A persistent value is shared for the lifetime of the process.
            // Its reference count is unaffected by the export's Inc.
            writeln!(init, "  {alias} = {target};").unwrap();
        }
        let entry = format!("initialize_{package}_{}", symbol(&self.module)?);
        if self.module_system {
            let runtime = format!("runtime_{entry}");
            let compiler = format!("meta_{entry}");
            emit_initializer(&mut out, &runtime, true, &init);
            emit_initializer(&mut out, &compiler, false, &meta);
            call_initializer(&mut combined, &runtime);
            call_initializer(&mut combined, &compiler);
            emit_initializer(&mut out, &entry, false, &combined);
        } else {
            emit_initializer(&mut out, &entry, true, &init);
        }
        out.push_str("#ifdef __cplusplus\n}\n#endif\n");
        if out.len() > MAX_ARTIFACT_BYTES {
            return Err(too_large());
        }
        Ok(out.into_bytes())
    }
}

fn call_initializer(code: &mut String, entry: &str) {
    writeln!(code, "  {{\n    lean_object *result = {entry}(builtin);\n    if (lean_io_result_is_error(result)) return result;\n    lean_dec_ref(result);\n  }}").unwrap();
}

fn emit_initializer(out: &mut String, entry: &str, runtime: bool, body: &str) {
    writeln!(
        out,
        "LEAN_EXPORT lean_object *{entry}(uint8_t builtin) {{\n  static bool initialized = false;"
    )
    .unwrap();
    out.push_str("  (void)builtin;\n  if (initialized) return lean_io_result_mk_ok(lean_box(0));\n  initialized = true;\n");
    if runtime {
        out.push_str("  lean_initialize_runtime_module();\n");
    }
    out.push_str(body);
    out.push_str("  return lean_io_result_mk_ok(lean_box(0));\n}\n");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn constant_initialization_requires_a_complete_acyclic_ownership_graph() {
        use fln_olean::ir::{IrBody, IrCtorInfo};
        let node = |name: &str, child: Option<&str>, retains: u64| {
            let constructor = |name: &str, cidx, args: Vec<IrArg>| IrExpr::Ctor {
                info: IrCtorInfo {
                    name: Name::from_components(["Tree", name]),
                    cidx,
                    size: args.len() as u64,
                    usize: 0,
                    ssize: 0,
                },
                args,
            };
            let (ty, expr) = match child {
                Some(child) => (
                    IrType::TObject,
                    IrExpr::Fap {
                        function: Name::from_components([child]),
                        args: Vec::new(),
                    },
                ),
                None => (IrType::Tagged, constructor("leaf", 0, Vec::new())),
            };
            let mut stmts = vec![IrStmt::VDecl { x: 1, ty, expr }];
            if retains != 0 {
                stmts.push(IrStmt::Inc {
                    x: 1,
                    n: retains,
                    checked: true,
                    persistent: true,
                });
            }
            stmts.push(IrStmt::VDecl {
                x: 2,
                ty: IrType::Object,
                expr: constructor("pair", 1, vec![IrArg::Var(1), IrArg::Var(1)]),
            });
            IrDecl::Function {
                name: Name::from_components([name]),
                params: Vec::new(),
                result: IrType::TObject,
                body: IrBody {
                    stmts,
                    terminal: Box::new(IrTerminal::Ret(IrArg::Var(2))),
                },
                sorry_dep: None,
            }
        };
        let emit = |decls| {
            let ir = IrModule {
                decls,
                ..IrModule::default()
            };
            let mut out = String::new();
            let mut init = String::new();
            emit_constants(&ir, &mut out, &mut init, None)?;
            Ok::<_, Failure>(out + &init)
        };
        let leaf = node("child", None, 0);
        let parent = node("parent", Some("child"), 2);
        let c = emit(vec![parent.clone(), leaf.clone()]).unwrap_or_else(|e| panic!("{}", e.detail));
        assert_eq!(
            c,
            emit(vec![leaf.clone(), parent.clone()]).unwrap_or_else(|e| panic!("{}", e.detail))
        );
        assert_eq!(c.matches("static lean_ctor_object ").count(), 2);
        assert!(!c.contains("lean_alloc_ctor("));
        assert!(
            c.find("lean_ctor_set(fln_closed_0, 0, lean_box(0))")
                .unwrap()
                < c.find("lean_ctor_set(fln_closed_1, 0, fln_closed_0)")
                    .unwrap()
        );
        for invalid in [
            vec![parent.clone()],
            vec![parent, node("child", Some("parent"), 2)],
            vec![node("child", Some("child"), 2)],
            vec![node("child", None, 1)],
            vec![leaf.clone(), node("parent", Some("child"), 1)],
            vec![leaf, node("parent", Some("child"), 3)],
        ] {
            assert!(emit(invalid).is_err());
        }
    }

    #[test]
    fn constructor_emission_checks_ownership_and_layout_before_publication() {
        use fln_olean::ir::{IrBody, IrCtorInfo, IrParam};
        let retain = |n, checked| IrStmt::Inc {
            x: 1,
            n,
            checked,
            persistent: false,
        };
        let pair_at = |x, second, size, ssize, cidx| IrStmt::VDecl {
            x,
            ty: IrType::Object,
            expr: IrExpr::Ctor {
                info: IrCtorInfo {
                    name: Name::from_components(["Tree", "pair"]),
                    cidx,
                    size,
                    usize: 0,
                    ssize,
                },
                args: vec![IrArg::Var(1), IrArg::Var(second)],
            },
        };
        let pair = |second, size, ssize, cidx| pair_at(2, second, size, ssize, cidx);
        let emit = |stmts, borrow, ret| {
            let decl = IrDecl::Function {
                name: Name::from_components(["dup"]),
                params: vec![IrParam {
                    x: 1,
                    borrow,
                    ty: IrType::TObject,
                }],
                result: IrType::TObject,
                body: IrBody {
                    stmts,
                    terminal: Box::new(IrTerminal::Ret(IrArg::Var(ret))),
                },
                sorry_dep: None,
            };
            let cached = Name::from_components(["cached"]);
            let constants = BTreeMap::from([(&cached, 0)]);
            emit_constructors(&mut String::new(), &decl, &constants, None, || {
                Failure::unsupported("invalid test body")
            })
        };
        let good = vec![retain(1, true), pair(1, 2, 0, 1)];
        assert!(emit(good.clone(), false, 2).is_ok());
        assert!(emit(good.clone(), true, 2).is_err());
        assert!(emit(good, false, 1).is_err());
        let load = IrStmt::VDecl {
            x: 2,
            ty: IrType::TObject,
            expr: IrExpr::Fap {
                function: Name::from_components(["cached"]),
                args: Vec::new(),
            },
        };
        let use_cached = IrStmt::Inc {
            x: 2,
            n: 1,
            checked: true,
            persistent: true,
        };
        assert!(
            emit(
                vec![load.clone(), use_cached, pair_at(3, 2, 2, 0, 1)],
                false,
                3
            )
            .is_ok()
        );
        assert!(
            emit(
                vec![load, retain(1, true), pair_at(3, 1, 2, 0, 1)],
                false,
                3
            )
            .is_err()
        );
        for bad in [
            vec![pair(1, 2, 0, 1)],
            vec![retain(2, true), pair(1, 2, 0, 1)],
            vec![retain(1, false), pair(1, 2, 0, 1)],
            vec![retain(1, true), pair(2, 2, 0, 1)],
            vec![retain(1, true), pair(1, 1, 0, 1)],
            vec![retain(1, true), pair(1, 2, 1, 1)],
            vec![retain(1, true), pair(1, 2, 0, u64::MAX)],
        ] {
            assert!(emit(bad, false, 2).is_err());
        }
    }

    #[test]
    fn arithmetic_emission_requires_one_live_result_and_no_leaked_owners() {
        let add = |x, a, b| IrStmt::VDecl {
            x,
            ty: IrType::TObject,
            expr: IrExpr::Fap {
                function: Name::from_components(["Nat", "add"]),
                args: vec![IrArg::Var(a), IrArg::Var(b)],
            },
        };
        let dec = |x| IrStmt::Dec {
            x,
            n: 1,
            checked: true,
            persistent: false,
        };
        let emit = |statements: &[IrStmt], result| {
            emit_arithmetic(&mut String::new(), 1, statements, result, None, || {
                Failure::unsupported("invalid test body")
            })
        };
        let good = [add(2, 1, 1), add(3, 2, 2), dec(2)];
        assert!(emit(&good, 3).is_ok());
        assert!(emit(&good, 2).is_err());
        assert!(emit(&good[..2], 3).is_err());
        for bad in [
            [add(2, 1, 1), add(3, 2, 2), dec(1)],
            [add(2, 1, 1), add(3, 2, 4), dec(2)],
            [add(2, 1, 1), dec(2), add(3, 2, 1)],
        ] {
            assert!(emit(&bad, 3).is_err());
        }
        let mut released = good.to_vec();
        released.push(dec(2));
        assert!(emit(&released, 3).is_err());
        released.pop();
        released.push(add(4, 2, 3));
        released.push(dec(3));
        assert!(emit(&released, 4).is_err());
    }

    #[test]
    fn lake_hash_of_byte_array_matches_the_pinned_runtime() {
        // Lean v4.36.0, #eval (Lake.Hash.ofByteArray bytes).hex
        for (bytes, expected) in [
            (b"".as_slice(), "21c42906adea99f5"),
            (b"abc", "4ee8255398c6e574"),
            ("héllo🌾".as_bytes(), "a904988b28fc8fb6"),
            (&[0, 255, 1, 254, 2, 253, 3, 252, 4], "ce310c77d75a5084"),
        ] {
            assert_eq!(format!("{:016x}", hash(bytes)), expected);
        }
    }
}
