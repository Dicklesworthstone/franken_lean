//! Real `fln diff --source` and `fln diff --merge` CLI backed by the checked
//! module pipeline (`source_check::checked_module`) and `fln_trace` multi-level
//! semantic diff & conflict-aware 3-way semantic merge (plan §15.3b).

use crate::source_check::checked_module::{
    self, CheckedModuleDeclaration, CheckedModuleError, CheckedModuleOptions, CheckedModuleView,
    posture_label,
};
use crate::source_check::take_import_posture_option;
use crate::{
    MultiplexerOutput, OLEAN_CHECK_KERNEL_STACK_BYTES, SOURCE_RUN_DEFAULT_MAX_BYTES,
    SOURCE_RUN_KERNEL_STACK_BYTES, UsageError, default_import_jobs, take_jobs_option,
};
use fln::source_check::modules::reuse::ImportPosture;
use fln::{ConstantInfo, DefinitionSafety, Environment, QuotKind, ReducibilityHints};
use fln_core::expr::{Expr, ExprNode};
use fln_core::name::Name;
use fln_hash::canon::{CanonHasher, Canonical};
use fln_hash::domain::Domain;
use fln_server::json_string;
use fln_trace::{
    DeclSemanticSnapshot, DiffLevel, SemanticConflictKind, SemanticMergeOutcome, semantic_diff,
    semantic_merge,
};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};

const SEMANTIC_DIFF_SCHEMA: &str = "fln.semantic-diff/1";
const SEMANTIC_MERGE_SCHEMA: &str = "fln.semantic-merge/1";
const MAX_EXPR_WALK_NODES: usize = 250_000;

pub(crate) const SEMANTIC_DIFF_USAGE: &str = concat!(
    "Usage:\n",
    "  fln diff [--json] [--max-bytes BYTES] LEFT.olean RIGHT.olean\n",
    "  fln diff --source [--import-posture recheck|reuse-verified] [--jobs N] [--json] [--max-bytes BYTES] LEFT.lean RIGHT.lean\n",
    "  fln diff --merge [--import-posture recheck|reuse-verified] [--jobs N] [--json] [--max-bytes BYTES] BASE.lean LEFT.lean RIGHT.lean\n",
    "\n",
    "`--source` checks two Lean source modules (including headers and explicit imports, without\n",
    "executing `#eval`) and computes a multi-level semantic diff (interface, proof, reduction,\n",
    "executable, evidence) via Palimpsest (`fln-trace`, plan §15.3b), identifying proof-only edits\n",
    "and import changes.\n",
    "`--merge` performs a conflict-aware 3-way semantic merge over BASE, LEFT, RIGHT,\n",
    "blocking silent merges on declaration divergence, import divergence, or cross-declaration\n",
    "read-after-write hazards.\n",
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum SemanticDiffCommand {
    Help,
    SourceDiff {
        left: PathBuf,
        right: PathBuf,
        import_posture: ImportPosture,
        jobs: NonZeroUsize,
        max_bytes: usize,
        json: bool,
    },
    SourceMerge {
        base: PathBuf,
        left: PathBuf,
        right: PathBuf,
        import_posture: ImportPosture,
        jobs: NonZeroUsize,
        max_bytes: usize,
        json: bool,
    },
}

fn take_opt(
    flag: &str,
    arg: &OsString,
    rest: &mut std::vec::IntoIter<OsString>,
) -> Result<Option<OsString>, UsageError> {
    let Some(text) = arg.to_str() else {
        return Ok(None);
    };
    if text == flag {
        let v = rest
            .next()
            .ok_or_else(|| UsageError(format!("{flag} requires a value")))?;
        Ok(Some(v))
    } else if let Some(val) = text.strip_prefix(flag).and_then(|s| s.strip_prefix('=')) {
        Ok(Some(OsString::from(val)))
    } else {
        Ok(None)
    }
}

/// Returns `true` when the `fln diff` arguments request `--source` or `--merge`.
pub(crate) fn requests_semantic_mode(arguments: &[OsString]) -> bool {
    for arg in arguments {
        if arg == "--" {
            break;
        }
        if arg == "--source" || arg == "--merge" {
            return true;
        }
    }
    false
}

pub(crate) fn parse(arguments: Vec<OsString>) -> Result<SemanticDiffCommand, UsageError> {
    let (arguments, jobs_opt) = take_jobs_option(arguments)?;
    let (arguments, import_posture) = take_import_posture_option(arguments)?;
    let jobs = jobs_opt.unwrap_or_else(default_import_jobs);
    let mut iter = arguments.into_iter();
    let mut source_mode = false;
    let mut merge_mode = false;
    let mut max_bytes = SOURCE_RUN_DEFAULT_MAX_BYTES;
    let mut json = false;
    let mut paths: Vec<PathBuf> = Vec::new();
    let mut options = true;

    while let Some(arg) = iter.next() {
        if options && arg == "--" {
            options = false;
            continue;
        }
        if options && (arg == "--help" || arg == "-h") {
            return Ok(SemanticDiffCommand::Help);
        }
        if options && arg == "--json" {
            json = true;
            continue;
        }
        if options && arg == "--source" {
            source_mode = true;
            continue;
        }
        if options && arg == "--merge" {
            merge_mode = true;
            continue;
        }
        if options {
            if let Some(v) = take_opt("--max-bytes", &arg, &mut iter)? {
                let text = v
                    .to_str()
                    .ok_or_else(|| UsageError("--max-bytes must be valid UTF-8".to_owned()))?;
                max_bytes = text
                    .parse::<usize>()
                    .map_err(|_| UsageError(format!("invalid --max-bytes `{text}`")))?;
                if max_bytes == 0 {
                    return Err(UsageError("--max-bytes must be positive".to_owned()));
                }
                continue;
            }
            if arg.as_encoded_bytes().first() == Some(&b'-') {
                return Err(UsageError(format!(
                    "unknown option `{}` for `fln diff`",
                    arg.to_string_lossy()
                )));
            }
        }
        paths.push(PathBuf::from(arg));
    }

    if source_mode && merge_mode {
        return Err(UsageError(
            "fln diff: --source and --merge are mutually exclusive".to_owned(),
        ));
    }

    if merge_mode {
        if paths.len() != 3 {
            return Err(UsageError(
                "fln diff --merge requires exactly three paths: BASE LEFT RIGHT".to_owned(),
            ));
        }
        let mut it = paths.into_iter();
        let base = it.next().expect("3 paths");
        let left = it.next().expect("3 paths");
        let right = it.next().expect("3 paths");
        Ok(SemanticDiffCommand::SourceMerge {
            base,
            left,
            right,
            import_posture,
            jobs,
            max_bytes,
            json,
        })
    } else {
        if paths.len() != 2 {
            return Err(UsageError(
                "fln diff --source requires exactly two paths: LEFT RIGHT".to_owned(),
            ));
        }
        let mut it = paths.into_iter();
        let left = it.next().expect("2 paths");
        let right = it.next().expect("2 paths");
        Ok(SemanticDiffCommand::SourceDiff {
            left,
            right,
            import_posture,
            jobs,
            max_bytes,
            json,
        })
    }
}

fn error_output(
    schema: &str,
    label: &str,
    class: &str,
    detail: &str,
    code: u8,
    json: bool,
) -> MultiplexerOutput {
    if json {
        let incomplete = matches!(class, "resource" | "inconclusive" | "cancelled" | "io");
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"failed\",\"class\":{},\"incomplete\":{incomplete},\"detail\":{}}}\n",
            json_string(schema),
            json_string(class),
            json_string(detail),
        );
        MultiplexerOutput {
            stdout: out,
            stderr: String::new(),
            exit_code: code,
        }
    } else {
        MultiplexerOutput::failure(format!("fln {label}: {class}: {detail}\n"), code)
    }
}

fn checked_error_output(
    schema: &str,
    label: &str,
    err: &CheckedModuleError,
    json: bool,
) -> MultiplexerOutput {
    if json {
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"failed\",\"class\":{},\"diagnosticClass\":{},\"authoritative\":{},\"incomplete\":{},\"detail\":{}}}\n",
            json_string(schema),
            json_string(err.consumer_class),
            json_string(err.diagnostic_class),
            err.authoritative,
            err.is_incomplete(),
            json_string(&err.detail),
        );
        MultiplexerOutput {
            stdout: out,
            stderr: String::new(),
            exit_code: err.exit_code,
        }
    } else {
        MultiplexerOutput::failure(
            format!("fln {label}: {}: {}\n", err.consumer_class, err.detail),
            err.exit_code,
        )
    }
}

pub(crate) fn run(cmd: SemanticDiffCommand) -> MultiplexerOutput {
    if matches!(cmd, SemanticDiffCommand::Help) {
        return MultiplexerOutput::success(SEMANTIC_DIFF_USAGE.to_owned());
    }
    let (schema, label, json) = match &cmd {
        SemanticDiffCommand::Help => unreachable!(),
        SemanticDiffCommand::SourceDiff { json, .. } => (SEMANTIC_DIFF_SCHEMA, "diff", *json),
        SemanticDiffCommand::SourceMerge { json, .. } => {
            (SEMANTIC_MERGE_SCHEMA, "diff --merge", *json)
        }
    };
    let worker = std::thread::Builder::new()
        .name("fln-semantic-diff".to_owned())
        .stack_size(OLEAN_CHECK_KERNEL_STACK_BYTES.max(SOURCE_RUN_KERNEL_STACK_BYTES))
        .spawn(move || run_inner(cmd));
    match worker {
        Ok(handle) => match handle.join() {
            Ok(out) => out,
            Err(_) => error_output(
                schema,
                label,
                "internal-fault",
                "semantic diff worker panicked",
                4,
                json,
            ),
        },
        Err(e) => error_output(
            schema,
            label,
            "resource",
            &format!("could not start semantic diff worker: {e}"),
            3,
            json,
        ),
    }
}

struct CheckedFileSnapshots {
    view: CheckedModuleView,
    root_hex: String,
    imported_root_hex: String,
    snapshots: BTreeMap<Name, DeclSemanticSnapshot>,
    /// Digests of imported constants directly referenced by this module's own declarations.
    referenced_import_digests: BTreeMap<Name, [u8; 32]>,
}

fn check_file_to_snapshots(
    path: &Path,
    options: CheckedModuleOptions<'_>,
) -> Result<CheckedFileSnapshots, CheckedModuleError> {
    let view = checked_module::check_file(path, options)?;
    let own_admitted: BTreeSet<&Name> = view
        .declarations
        .iter()
        .map(|decl| &decl.admitted_name)
        .collect();
    let own_display_by_admitted: BTreeMap<&Name, &Name> = view
        .declarations
        .iter()
        .map(|decl| (&decl.admitted_name, &decl.display_name))
        .collect();

    let mut snapshots = BTreeMap::new();
    let mut referenced_import_digests = BTreeMap::new();
    for decl in &view.declarations {
        let key = if !snapshots.contains_key(&decl.display_name) {
            decl.display_name.clone()
        } else {
            decl.admitted_name.clone()
        };
        let (snap, imported_refs) = build_decl_snapshot(
            &key,
            decl,
            &view.environment,
            &own_admitted,
            &own_display_by_admitted,
        )
        .map_err(|()| CheckedModuleError {
            diagnostic_class: "inconclusive",
            consumer_class: "inconclusive",
            detail: format!(
                "{}: declaration `{}` exceeded expression dependency walk budget ({MAX_EXPR_WALK_NODES} nodes)",
                path.display(),
                decl.display_name.to_display_string()
            ),
            authoritative: false,
            exit_code: 3,
        })?;
        for (imp_name, imp_digest) in imported_refs {
            referenced_import_digests.insert(imp_name, imp_digest);
        }
        snapshots.insert(key, snap);
    }

    let root_hex = view.logical_root.0.to_hex();
    let imported_root_hex = view.imported_logical_root.0.to_hex();
    Ok(CheckedFileSnapshots {
        view,
        root_hex,
        imported_root_hex,
        snapshots,
        referenced_import_digests,
    })
}

fn write_hints(h: &mut CanonHasher, hints: ReducibilityHints) {
    match hints {
        ReducibilityHints::Opaque => h.u8(0),
        ReducibilityHints::Abbrev => h.u8(1),
        ReducibilityHints::Regular(height) => {
            h.u8(2);
            h.u32(height);
        }
    }
}

fn write_safety(h: &mut CanonHasher, safety: DefinitionSafety) {
    match safety {
        DefinitionSafety::Unsafe => h.u8(0),
        DefinitionSafety::Safe => h.u8(1),
        DefinitionSafety::Partial => h.u8(2),
    }
}

fn write_quot_kind(h: &mut CanonHasher, kind: QuotKind) {
    match kind {
        QuotKind::Type => h.u8(0),
        QuotKind::Ctor => h.u8(1),
        QuotKind::Lift => h.u8(2),
        QuotKind::Ind => h.u8(3),
    }
}

fn collect_const_refs(expr: &Expr, self_name: &Name, out: &mut BTreeSet<Name>) -> Result<(), ()> {
    let mut stack = vec![expr];
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    let mut visited = 0usize;
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur.allocation_identity()) {
            continue;
        }
        visited += 1;
        if visited > MAX_EXPR_WALK_NODES {
            return Err(());
        }
        match cur.node() {
            ExprNode::Const { name, .. } => {
                if name != self_name {
                    out.insert(name.clone());
                }
            }
            ExprNode::App { f, a } => {
                stack.push(a);
                stack.push(f);
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                stack.push(body);
                stack.push(binder_type);
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                stack.push(body);
                stack.push(value);
                stack.push(type_);
            }
            ExprNode::MData { expr, .. } => stack.push(expr),
            ExprNode::Proj {
                struct_name, expr, ..
            } => {
                if struct_name != self_name {
                    out.insert(struct_name.clone());
                }
                stack.push(expr);
            }
            ExprNode::BVar { .. }
            | ExprNode::FVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Lit { .. } => {}
        }
    }
    Ok(())
}

fn imported_non_proof_digest(info: &ConstantInfo) -> Option<[u8; 32]> {
    if matches!(info, ConstantInfo::Thm(_)) {
        return None;
    }
    Some(Environment::decl_content_digest(info).0)
}

type BuiltDeclSnapshot = (DeclSemanticSnapshot, Vec<(Name, [u8; 32])>);

fn build_decl_snapshot(
    snapshot_name: &Name,
    decl: &CheckedModuleDeclaration,
    environment: &Environment,
    own_admitted: &BTreeSet<&Name>,
    own_display_by_admitted: &BTreeMap<&Name, &Name>,
) -> Result<BuiltDeclSnapshot, ()> {
    let info = &decl.info;
    let base = info.constant_val();
    let self_admitted = &decl.admitted_name;

    // 1. Interface fingerprint: visibility + kind + universe params + type (+ structural signature).
    let mut iface = CanonHasher::new(Domain::DeclContent);
    iface.str("fln.semantic-diff.interface/2");
    iface.bool(decl.is_private);
    iface.str(info.kind_name());
    iface.u64(base.level_params.len() as u64);
    for lp in &base.level_params {
        lp.write_body(&mut iface);
    }
    base.type_.write_body(&mut iface);
    match info {
        ConstantInfo::Axiom(a) => iface.bool(a.is_unsafe),
        ConstantInfo::Defn(d) => write_safety(&mut iface, d.safety),
        ConstantInfo::Thm(_) => {}
        ConstantInfo::Opaque(o) => iface.bool(o.is_unsafe),
        ConstantInfo::Quot(q) => write_quot_kind(&mut iface, q.kind),
        ConstantInfo::Induct(ind) => {
            iface.u32(ind.num_params);
            iface.u32(ind.num_indices);
            iface.u32(ind.num_nested);
            iface.bool(ind.is_rec);
            iface.bool(ind.is_unsafe);
            iface.bool(ind.is_reflexive);
            iface.u64(ind.ctors.len() as u64);
            for ctor in &ind.ctors {
                ctor.write_body(&mut iface);
            }
        }
        ConstantInfo::Ctor(c) => {
            c.induct.write_body(&mut iface);
            iface.u32(c.cidx);
            iface.u32(c.num_params);
            iface.u32(c.num_fields);
            iface.bool(c.is_unsafe);
        }
        ConstantInfo::Rec(r) => {
            iface.u32(r.num_params);
            iface.u32(r.num_indices);
            iface.u32(r.num_motives);
            iface.u32(r.num_minors);
            iface.bool(r.k);
            iface.bool(r.is_unsafe);
        }
    }
    let interface_digest = iface.finish().0;

    // 2. Proof, Reduction, and Executable fingerprints separated by Lean semantics:
    //    - Theorem body edits affect Proof + Evidence only (proof-irrelevant: is_proof_only = true).
    //    - Safe Defn body edits affect Proof + Reduction + Executable (unfolding & codegen change).
    //    - Unsafe/Partial Defn & Opaque body edits affect Proof + Executable (never delta-unfold).
    let mut proof = CanonHasher::new(Domain::DeclContent);
    proof.str("fln.semantic-diff.proof/1");
    let mut reduction = CanonHasher::new(Domain::DeclContent);
    reduction.str("fln.semantic-diff.reduction/1");
    let mut executable = CanonHasher::new(Domain::DeclContent);
    executable.str("fln.semantic-diff.executable/1");

    let mut raw_reads = BTreeSet::new();
    collect_const_refs(&base.type_, self_admitted, &mut raw_reads)?;

    match info {
        ConstantInfo::Axiom(a) => {
            reduction.u8(0);
            executable.bool(a.is_unsafe);
        }
        ConstantInfo::Thm(t) => {
            t.value.write_body(&mut proof);
            collect_const_refs(&t.value, self_admitted, &mut raw_reads)?;
            // Theorems are proof-irrelevant: fixed reduction/executable fingerprints.
            reduction.u8(1);
            executable.u8(1);
        }
        ConstantInfo::Defn(d) => {
            d.value.write_body(&mut proof);
            collect_const_refs(&d.value, self_admitted, &mut raw_reads)?;
            write_hints(&mut reduction, d.hints);
            write_safety(&mut reduction, d.safety);
            if d.safety == DefinitionSafety::Safe {
                d.value.write_body(&mut reduction);
            }
            write_safety(&mut executable, d.safety);
            d.value.write_body(&mut executable);
        }
        ConstantInfo::Opaque(o) => {
            o.value.write_body(&mut proof);
            collect_const_refs(&o.value, self_admitted, &mut raw_reads)?;
            reduction.u8(2);
            executable.bool(o.is_unsafe);
            o.value.write_body(&mut executable);
        }
        ConstantInfo::Quot(q) => {
            write_quot_kind(&mut reduction, q.kind);
            write_quot_kind(&mut executable, q.kind);
        }
        ConstantInfo::Induct(ind) => {
            reduction.u32(ind.num_params);
            reduction.u32(ind.num_indices);
            executable.u64(ind.ctors.len() as u64);
        }
        ConstantInfo::Ctor(c) => {
            if &c.induct != self_admitted {
                raw_reads.insert(c.induct.clone());
            }
            reduction.u32(c.cidx);
            reduction.u32(c.num_fields);
            executable.u32(c.cidx);
            executable.u32(c.num_fields);
        }
        ConstantInfo::Rec(r) => {
            reduction.bool(r.k);
            reduction.u64(r.rules.len() as u64);
            for rule in &r.rules {
                if &rule.ctor != self_admitted {
                    raw_reads.insert(rule.ctor.clone());
                }
                rule.ctor.write_body(&mut reduction);
                reduction.u32(rule.nfields);
                rule.rhs.write_body(&mut reduction);
                rule.rhs.write_body(&mut proof);
                collect_const_refs(&rule.rhs, self_admitted, &mut raw_reads)?;
            }
            executable.bool(r.k);
        }
    }

    // Bind directly referenced imported constants so editing an imported
    // dependency invalidates downstream consumers cleanly.
    let mut evidence = CanonHasher::new(Domain::DeclContent);
    evidence.str("fln.semantic-diff.evidence/2");
    evidence.bytes(&Environment::decl_content_digest(info).0);
    let mut reads_decls = BTreeSet::new();
    let mut imported_refs = Vec::new();
    for dep in &raw_reads {
        if let Some(display) = own_display_by_admitted.get(dep) {
            reads_decls.insert((*display).clone());
        } else {
            reads_decls.insert(dep.clone());
            if !own_admitted.contains(dep)
                && let Some(dep_info) = environment.find(dep)
            {
                let dep_digest = Environment::decl_content_digest(dep_info).0;
                dep.write_body(&mut evidence);
                evidence.bytes(&dep_digest);
                imported_refs.push((dep.clone(), dep_digest));
                if let Some(non_proof) = imported_non_proof_digest(dep_info) {
                    dep.write_body(&mut reduction);
                    reduction.bytes(&non_proof);
                    dep.write_body(&mut executable);
                    executable.bytes(&non_proof);
                }
            }
        }
    }

    let mut snap = DeclSemanticSnapshot::new(snapshot_name.clone())
        .with_level(DiffLevel::Interface, interface_digest)
        .with_level(DiffLevel::Proof, proof.finish().0)
        .with_level(DiffLevel::Reduction, reduction.finish().0)
        .with_level(DiffLevel::Executable, executable.finish().0)
        .with_level(DiffLevel::Evidence, evidence.finish().0);
    snap.reads_decls = reads_decls;
    Ok((snap, imported_refs))
}

fn imports_changed_between(a: &CheckedModuleView, b: &CheckedModuleView) -> bool {
    a.declared_imports != b.declared_imports || a.imported_logical_root != b.imported_logical_root
}

fn run_inner(cmd: SemanticDiffCommand) -> MultiplexerOutput {
    match cmd {
        SemanticDiffCommand::Help => unreachable!(),
        SemanticDiffCommand::SourceDiff {
            left,
            right,
            import_posture,
            jobs,
            max_bytes,
            json,
        } => {
            let check_opts = CheckedModuleOptions {
                max_bytes,
                jobs,
                posture: import_posture,
                cancellation: None,
            };
            let before = match check_file_to_snapshots(&left, check_opts) {
                Ok(c) => c,
                Err(err) => return checked_error_output(SEMANTIC_DIFF_SCHEMA, "diff", &err, json),
            };
            let after = match check_file_to_snapshots(&right, check_opts) {
                Ok(c) => c,
                Err(err) => return checked_error_output(SEMANTIC_DIFF_SCHEMA, "diff", &err, json),
            };

            let report = semantic_diff(&before.snapshots, &after.snapshots);
            let before_imports: BTreeSet<&Name> = before.view.declared_imports.iter().collect();
            let after_imports: BTreeSet<&Name> = after.view.declared_imports.iter().collect();
            let added_imports: Vec<String> = after
                .view
                .declared_imports
                .iter()
                .filter(|imp| !before_imports.contains(imp))
                .map(Name::to_display_string)
                .collect();
            let removed_imports: Vec<String> = before
                .view
                .declared_imports
                .iter()
                .filter(|imp| !after_imports.contains(imp))
                .map(Name::to_display_string)
                .collect();
            let imported_root_changed =
                before.view.imported_logical_root != after.view.imported_logical_root;
            let imports_changed = imports_changed_between(&before.view, &after.view);
            let decls_unchanged =
                report.added.is_empty() && report.removed.is_empty() && report.modified.is_empty();
            let unchanged = decls_unchanged && !imports_changed;
            let all_changes_proof_only = report.all_changes_proof_only && !imports_changed;
            let logical_roots_comparable = before.view.can_compare_logical_root_with(&after.view);

            if json {
                let added: Vec<String> = report
                    .added
                    .iter()
                    .map(|n| json_string(&n.to_display_string()))
                    .collect();
                let removed: Vec<String> = report
                    .removed
                    .iter()
                    .map(|n| json_string(&n.to_display_string()))
                    .collect();
                let modified: Vec<String> = report
                    .modified
                    .iter()
                    .map(|m| {
                        let levels: Vec<String> = m
                            .changed_levels
                            .iter()
                            .map(|l| json_string(&l.to_string()))
                            .collect();
                        format!(
                            "{{\"name\":{},\"isProofOnly\":{},\"changedLevels\":[{}]}}",
                            json_string(&m.name.to_display_string()),
                            m.is_proof_only,
                            levels.join(","),
                        )
                    })
                    .collect();
                let added_imp_json: Vec<String> =
                    added_imports.iter().map(|s| json_string(s)).collect();
                let removed_imp_json: Vec<String> =
                    removed_imports.iter().map(|s| json_string(s)).collect();
                let out = format!(
                    "{{\"schema\":{},\"outcome\":\"diffed\",\"left\":{},\"right\":{},\"leftModule\":{},\"rightModule\":{},\"leftSeed\":{},\"rightSeed\":{},\"importPosture\":{},\"logicalRootsComparable\":{logical_roots_comparable},\"leftLogicalRoot\":{},\"rightLogicalRoot\":{},\"leftImportedLogicalRoot\":{},\"rightImportedLogicalRoot\":{},\"importsChanged\":{imports_changed},\"importedRootChanged\":{imported_root_changed},\"addedImports\":[{}],\"removedImports\":[{}],\"unchanged\":{unchanged},\"allChangesProofOnly\":{all_changes_proof_only},\"added\":[{}],\"removed\":[{}],\"modified\":[{}]}}\n",
                    json_string(SEMANTIC_DIFF_SCHEMA),
                    json_string(&left.display().to_string()),
                    json_string(&right.display().to_string()),
                    json_string(&before.view.identity.module_name.to_display_string()),
                    json_string(&after.view.identity.module_name.to_display_string()),
                    json_string(before.view.seed_label()),
                    json_string(after.view.seed_label()),
                    json_string(posture_label(import_posture)),
                    json_string(&before.root_hex),
                    json_string(&after.root_hex),
                    json_string(&before.imported_root_hex),
                    json_string(&after.imported_root_hex),
                    added_imp_json.join(","),
                    removed_imp_json.join(","),
                    added.join(","),
                    removed.join(","),
                    modified.join(","),
                );
                MultiplexerOutput::success(out)
            } else {
                let mut out = format!(
                    "fln diff --source: {} -> {}\n  left root:  {}\n  right root: {}\n  imports_changed: {imports_changed}\n  all_changes_proof_only: {all_changes_proof_only}\n",
                    left.display(),
                    right.display(),
                    before.root_hex,
                    after.root_hex,
                );
                if unchanged {
                    out.push_str("  status: semantically identical\n");
                }
                for imp in &added_imports {
                    out.push_str(&format!("  + import {imp}\n"));
                }
                for imp in &removed_imports {
                    out.push_str(&format!("  - import {imp}\n"));
                }
                if imported_root_changed {
                    out.push_str("  ~ imported environment root changed\n");
                }
                for n in &report.added {
                    out.push_str(&format!("  + {}\n", n.to_display_string()));
                }
                for n in &report.removed {
                    out.push_str(&format!("  - {}\n", n.to_display_string()));
                }
                for m in &report.modified {
                    let lvls: Vec<String> =
                        m.changed_levels.iter().map(ToString::to_string).collect();
                    let tag = if m.is_proof_only {
                        "proof-only"
                    } else {
                        "semantic"
                    };
                    out.push_str(&format!(
                        "  ~ {} [{}]: {}\n",
                        m.name.to_display_string(),
                        tag,
                        lvls.join(", "),
                    ));
                }
                MultiplexerOutput::success(out)
            }
        }
        SemanticDiffCommand::SourceMerge {
            base,
            left,
            right,
            import_posture,
            jobs,
            max_bytes,
            json,
        } => {
            let check_opts = CheckedModuleOptions {
                max_bytes,
                jobs,
                posture: import_posture,
                cancellation: None,
            };
            let b = match check_file_to_snapshots(&base, check_opts) {
                Ok(c) => c,
                Err(err) => {
                    return checked_error_output(SEMANTIC_MERGE_SCHEMA, "diff --merge", &err, json);
                }
            };
            let l = match check_file_to_snapshots(&left, check_opts) {
                Ok(c) => c,
                Err(err) => {
                    return checked_error_output(SEMANTIC_MERGE_SCHEMA, "diff --merge", &err, json);
                }
            };
            let r = match check_file_to_snapshots(&right, check_opts) {
                Ok(c) => c,
                Err(err) => {
                    return checked_error_output(SEMANTIC_MERGE_SCHEMA, "diff --merge", &err, json);
                }
            };

            let left_imports_changed = imports_changed_between(&b.view, &l.view);
            let right_imports_changed = imports_changed_between(&b.view, &r.view);
            let imports_diverge = left_imports_changed
                && right_imports_changed
                && imports_changed_between(&l.view, &r.view);

            let mut extra_hazards: Vec<SemanticConflictKind> = Vec::new();
            // If one branch changed an imported dependency while the other branch added/edited
            // a declaration that reads that imported constant, surface a read-after-write hazard.
            let check_import_hazards =
                |changed_side: &CheckedFileSnapshots,
                 other_side: &CheckedFileSnapshots,
                 out: &mut Vec<SemanticConflictKind>| {
                    let mut changed_imports = BTreeSet::new();
                    for (name, digest) in &changed_side.referenced_import_digests {
                        if b.referenced_import_digests.get(name) != Some(digest) {
                            changed_imports.insert(name.clone());
                        }
                    }
                    for (name, base_digest) in &b.referenced_import_digests {
                        if changed_side
                            .view
                            .environment
                            .find(name)
                            .map(|info| Environment::decl_content_digest(info).0)
                            != Some(*base_digest)
                        {
                            changed_imports.insert(name.clone());
                        }
                    }
                    if changed_imports.is_empty() {
                        return;
                    }
                    for (decl_name, other_snap) in &other_side.snapshots {
                        if b.snapshots.get(decl_name) == Some(other_snap) {
                            continue;
                        }
                        for imp in &changed_imports {
                            if other_snap.reads_decls.contains(imp) {
                                out.push(SemanticConflictKind::ReadAfterWriteHazard {
                                    writer: imp.clone(),
                                    reader: decl_name.clone(),
                                });
                            }
                        }
                    }
                };
            if left_imports_changed && !right_imports_changed {
                check_import_hazards(&l, &r, &mut extra_hazards);
            } else if right_imports_changed && !left_imports_changed {
                check_import_hazards(&r, &l, &mut extra_hazards);
            }

            let merge_outcome = semantic_merge(&b.snapshots, &l.snapshots, &r.snapshots);
            let mut conflicts = match merge_outcome {
                SemanticMergeOutcome::Merged { merged }
                    if !imports_diverge && extra_hazards.is_empty() =>
                {
                    if json {
                        let decls: Vec<String> = merged
                            .keys()
                            .map(|n| json_string(&n.to_display_string()))
                            .collect();
                        let out = format!(
                            "{{\"schema\":{},\"outcome\":\"merged\",\"importPosture\":{},\"base\":{},\"left\":{},\"right\":{},\"baseModule\":{},\"leftModule\":{},\"rightModule\":{},\"declarations\":[{}]}}\n",
                            json_string(SEMANTIC_MERGE_SCHEMA),
                            json_string(posture_label(import_posture)),
                            json_string(&base.display().to_string()),
                            json_string(&left.display().to_string()),
                            json_string(&right.display().to_string()),
                            json_string(&b.view.identity.module_name.to_display_string()),
                            json_string(&l.view.identity.module_name.to_display_string()),
                            json_string(&r.view.identity.module_name.to_display_string()),
                            decls.join(","),
                        );
                        return MultiplexerOutput::success(out);
                    } else {
                        let mut out = format!(
                            "fln diff --merge: merged cleanly ({} declarations; re-check required before admission)\n",
                            merged.len()
                        );
                        for name in merged.keys() {
                            out.push_str(&format!("  * {}\n", name.to_display_string()));
                        }
                        return MultiplexerOutput::success(out);
                    }
                }
                SemanticMergeOutcome::Merged { .. } => Vec::new(),
                SemanticMergeOutcome::Blocked { conflicts } => conflicts,
            };
            conflicts.extend(extra_hazards);

            if json {
                let mut items: Vec<String> = conflicts
                    .iter()
                    .map(|c| match c {
                        SemanticConflictKind::SameDeclarationDivergence { name } => {
                            format!(
                                "{{\"kind\":\"same-declaration-divergence\",\"name\":{}}}",
                                json_string(&name.to_display_string()),
                            )
                        }
                        SemanticConflictKind::ReadAfterWriteHazard { writer, reader } => {
                            format!(
                                "{{\"kind\":\"read-after-write-hazard\",\"writer\":{},\"reader\":{}}}",
                                json_string(&writer.to_display_string()),
                                json_string(&reader.to_display_string()),
                            )
                        }
                        SemanticConflictKind::ExtensionConflict {
                            extension,
                            left_decl,
                            right_decl,
                        } => format!(
                            "{{\"kind\":\"extension-conflict\",\"extension\":{},\"leftDecl\":{},\"rightDecl\":{}}}",
                            json_string(&extension.to_display_string()),
                            json_string(&left_decl.to_display_string()),
                            json_string(&right_decl.to_display_string()),
                        ),
                        SemanticConflictKind::GrammarConflict {
                            grammar,
                            left_decl,
                            right_decl,
                        } => format!(
                            "{{\"kind\":\"grammar-conflict\",\"grammar\":{},\"leftDecl\":{},\"rightDecl\":{}}}",
                            json_string(&grammar.to_display_string()),
                            json_string(&left_decl.to_display_string()),
                            json_string(&right_decl.to_display_string()),
                        ),
                    })
                    .collect();
                if imports_diverge {
                    items.push("{\"kind\":\"import-divergence\"}".to_owned());
                }
                let out = format!(
                    "{{\"schema\":{},\"outcome\":\"blocked\",\"importPosture\":{},\"base\":{},\"left\":{},\"right\":{},\"conflicts\":[{}]}}\n",
                    json_string(SEMANTIC_MERGE_SCHEMA),
                    json_string(posture_label(import_posture)),
                    json_string(&base.display().to_string()),
                    json_string(&left.display().to_string()),
                    json_string(&right.display().to_string()),
                    items.join(","),
                );
                MultiplexerOutput {
                    stdout: out,
                    stderr: String::new(),
                    exit_code: 1,
                }
            } else {
                let total_conflicts = conflicts.len() + usize::from(imports_diverge);
                let mut out = format!(
                    "fln diff --merge: blocked ({total_conflicts} semantic conflict(s))\n",
                );
                if imports_diverge {
                    out.push_str(
                        "  ! import-divergence: left and right changed imports divergently\n",
                    );
                }
                for c in &conflicts {
                    match c {
                        SemanticConflictKind::SameDeclarationDivergence { name } => {
                            out.push_str(&format!(
                                "  ! same-declaration-divergence: {}\n",
                                name.to_display_string()
                            ));
                        }
                        SemanticConflictKind::ReadAfterWriteHazard { writer, reader } => {
                            out.push_str(&format!(
                                "  ! read-after-write-hazard: {} -> {}\n",
                                writer.to_display_string(),
                                reader.to_display_string()
                            ));
                        }
                        SemanticConflictKind::ExtensionConflict {
                            extension,
                            left_decl,
                            right_decl,
                        } => {
                            out.push_str(&format!(
                                "  ! extension-conflict({}): {} vs {}\n",
                                extension.to_display_string(),
                                left_decl.to_display_string(),
                                right_decl.to_display_string()
                            ));
                        }
                        SemanticConflictKind::GrammarConflict {
                            grammar,
                            left_decl,
                            right_decl,
                        } => {
                            out.push_str(&format!(
                                "  ! grammar-conflict({}): {} vs {}\n",
                                grammar.to_display_string(),
                                left_decl.to_display_string(),
                                right_decl.to_display_string()
                            ));
                        }
                    }
                }
                MultiplexerOutput::failure(out, 1)
            }
        }
    }
}
