//! Real `fln diff --source` and `fln diff --merge` CLI backed by `fln::Engine`
//! kernel verification and `fln_trace` multi-level semantic diff & conflict-aware
//! 3-way semantic merge (plan §15.3b).

use crate::{
    MultiplexerOutput, SOURCE_RUN_DEFAULT_MAX_BYTES, SOURCE_RUN_KERNEL_STACK_BYTES, UsageError,
    read_bounded,
};
use fln::{
    ConstantInfo, DefinitionSafety, Engine, EngineExecutionLimits, Environment, KVMap, Outcome,
    QuotKind, ReducibilityHints,
};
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
use std::path::{Path, PathBuf};

const SEMANTIC_DIFF_SCHEMA: &str = "fln.semantic-diff/1";
const SEMANTIC_MERGE_SCHEMA: &str = "fln.semantic-merge/1";
const MAX_EXPR_WALK_NODES: usize = 250_000;

pub(crate) const SEMANTIC_DIFF_USAGE: &str = concat!(
    "Usage:\n",
    "  fln diff [--json] [--max-bytes BYTES] LEFT.olean RIGHT.olean\n",
    "  fln diff --source [--json] [--max-bytes BYTES] LEFT.lean RIGHT.lean\n",
    "  fln diff --merge [--json] [--max-bytes BYTES] BASE.lean LEFT.lean RIGHT.lean\n",
    "\n",
    "`--source` elaborates and kernel-checks two Lean source files and computes a\n",
    "multi-level semantic diff (interface, proof, reduction, executable, evidence)\n",
    "via Palimpsest (`fln-trace`, plan §15.3b), identifying proof-only edits.\n",
    "`--merge` performs a conflict-aware 3-way semantic merge over BASE, LEFT, RIGHT,\n",
    "blocking silent merges on declaration divergence or cross-declaration\n",
    "read-after-write hazards.\n",
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum SemanticDiffCommand {
    Help,
    SourceDiff {
        left: PathBuf,
        right: PathBuf,
        max_bytes: usize,
        json: bool,
    },
    SourceMerge {
        base: PathBuf,
        left: PathBuf,
        right: PathBuf,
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
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"failed\",\"class\":{},\"detail\":{}}}\n",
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
        .stack_size(SOURCE_RUN_KERNEL_STACK_BYTES)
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
    root_hex: String,
    snapshots: BTreeMap<Name, DeclSemanticSnapshot>,
}

fn check_file_to_snapshots(
    path: &Path,
    max_bytes: usize,
) -> Result<CheckedFileSnapshots, (&'static str, String, u8)> {
    let bytes = read_bounded(path, max_bytes, "Lean source")
        .map_err(|e| (e.class(), e.to_string(), e.exit_code()))?;
    let source = std::str::from_utf8(&bytes).map_err(|_| {
        (
            "input",
            format!("{} is not valid UTF-8", path.display()),
            1u8,
        )
    })?;
    let limits = EngineExecutionLimits::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES);
    let outcome = Engine::from_environment(Environment::new()).execute_source_commands_with_checks(
        source.as_bytes(),
        &KVMap::new(),
        limits,
    );
    let exec = match outcome {
        Ok(Outcome::Complete(exec)) => exec,
        Ok(Outcome::Inconclusive(inc)) => {
            return Err(("inconclusive", format!("{}: {inc:?}", path.display()), 3));
        }
        Ok(Outcome::InternalFault(fault)) => {
            return Err((
                "internal-fault",
                format!("{}: {fault:?}", path.display()),
                4,
            ));
        }
        Err(err) => {
            return Err(("check-rejected", format!("{}: {err}", path.display()), 1));
        }
    };

    let mut snapshots = BTreeMap::new();
    for (name, info) in exec.batch.engine.environment().constants() {
        let snap = build_decl_snapshot(name, info).map_err(|()| {
            (
                "inconclusive",
                format!(
                    "{}: declaration `{}` exceeded expression dependency walk budget ({MAX_EXPR_WALK_NODES} nodes)",
                    path.display(),
                    name.to_display_string()
                ),
                3u8,
            )
        })?;
        snapshots.insert(name.clone(), snap);
    }

    Ok(CheckedFileSnapshots {
        root_hex: exec.batch.result_logical_root.0.to_hex(),
        snapshots,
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

fn build_decl_snapshot(name: &Name, info: &ConstantInfo) -> Result<DeclSemanticSnapshot, ()> {
    let base = info.constant_val();

    // 1. Interface fingerprint: kind + universe params + type (+ structural signature).
    let mut iface = CanonHasher::new(Domain::DeclContent);
    iface.str("fln.semantic-diff.interface/1");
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

    let mut reads_decls = BTreeSet::new();
    collect_const_refs(&base.type_, name, &mut reads_decls)?;

    match info {
        ConstantInfo::Axiom(a) => {
            reduction.u8(0);
            executable.bool(a.is_unsafe);
        }
        ConstantInfo::Thm(t) => {
            t.value.write_body(&mut proof);
            collect_const_refs(&t.value, name, &mut reads_decls)?;
            // Theorems are proof-irrelevant: fixed reduction/executable fingerprints.
            reduction.u8(1);
            executable.u8(1);
        }
        ConstantInfo::Defn(d) => {
            d.value.write_body(&mut proof);
            collect_const_refs(&d.value, name, &mut reads_decls)?;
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
            collect_const_refs(&o.value, name, &mut reads_decls)?;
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
            if &c.induct != name {
                reads_decls.insert(c.induct.clone());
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
                if &rule.ctor != name {
                    reads_decls.insert(rule.ctor.clone());
                }
                rule.ctor.write_body(&mut reduction);
                reduction.u32(rule.nfields);
                rule.rhs.write_body(&mut reduction);
                rule.rhs.write_body(&mut proof);
                collect_const_refs(&rule.rhs, name, &mut reads_decls)?;
            }
            executable.bool(r.k);
        }
    }

    let evidence_digest = Environment::decl_content_digest(info).0;
    let mut snap = DeclSemanticSnapshot::new(name.clone())
        .with_level(DiffLevel::Interface, interface_digest)
        .with_level(DiffLevel::Proof, proof.finish().0)
        .with_level(DiffLevel::Reduction, reduction.finish().0)
        .with_level(DiffLevel::Executable, executable.finish().0)
        .with_level(DiffLevel::Evidence, evidence_digest);
    snap.reads_decls = reads_decls;
    Ok(snap)
}

fn run_inner(cmd: SemanticDiffCommand) -> MultiplexerOutput {
    match cmd {
        SemanticDiffCommand::Help => unreachable!(),
        SemanticDiffCommand::SourceDiff {
            left,
            right,
            max_bytes,
            json,
        } => {
            let before = match check_file_to_snapshots(&left, max_bytes) {
                Ok(c) => c,
                Err((cls, detail, code)) => {
                    return error_output(SEMANTIC_DIFF_SCHEMA, "diff", cls, &detail, code, json);
                }
            };
            let after = match check_file_to_snapshots(&right, max_bytes) {
                Ok(c) => c,
                Err((cls, detail, code)) => {
                    return error_output(SEMANTIC_DIFF_SCHEMA, "diff", cls, &detail, code, json);
                }
            };
            let report = semantic_diff(&before.snapshots, &after.snapshots);
            let unchanged =
                report.added.is_empty() && report.removed.is_empty() && report.modified.is_empty();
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
                let out = format!(
                    "{{\"schema\":{},\"outcome\":\"diffed\",\"left\":{},\"right\":{},\"leftLogicalRoot\":{},\"rightLogicalRoot\":{},\"unchanged\":{unchanged},\"allChangesProofOnly\":{},\"added\":[{}],\"removed\":[{}],\"modified\":[{}]}}\n",
                    json_string(SEMANTIC_DIFF_SCHEMA),
                    json_string(&left.display().to_string()),
                    json_string(&right.display().to_string()),
                    json_string(&before.root_hex),
                    json_string(&after.root_hex),
                    report.all_changes_proof_only,
                    added.join(","),
                    removed.join(","),
                    modified.join(","),
                );
                MultiplexerOutput::success(out)
            } else {
                let mut out = format!(
                    "fln diff --source: {} -> {}\n  left root:  {}\n  right root: {}\n  all_changes_proof_only: {}\n",
                    left.display(),
                    right.display(),
                    before.root_hex,
                    after.root_hex,
                    report.all_changes_proof_only,
                );
                if unchanged {
                    out.push_str("  status: semantically identical\n");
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
            max_bytes,
            json,
        } => {
            let b = match check_file_to_snapshots(&base, max_bytes) {
                Ok(c) => c,
                Err((cls, detail, code)) => {
                    return error_output(
                        SEMANTIC_MERGE_SCHEMA,
                        "diff --merge",
                        cls,
                        &detail,
                        code,
                        json,
                    );
                }
            };
            let l = match check_file_to_snapshots(&left, max_bytes) {
                Ok(c) => c,
                Err((cls, detail, code)) => {
                    return error_output(
                        SEMANTIC_MERGE_SCHEMA,
                        "diff --merge",
                        cls,
                        &detail,
                        code,
                        json,
                    );
                }
            };
            let r = match check_file_to_snapshots(&right, max_bytes) {
                Ok(c) => c,
                Err((cls, detail, code)) => {
                    return error_output(
                        SEMANTIC_MERGE_SCHEMA,
                        "diff --merge",
                        cls,
                        &detail,
                        code,
                        json,
                    );
                }
            };

            match semantic_merge(&b.snapshots, &l.snapshots, &r.snapshots) {
                SemanticMergeOutcome::Merged { merged } => {
                    if json {
                        let decls: Vec<String> = merged
                            .keys()
                            .map(|n| json_string(&n.to_display_string()))
                            .collect();
                        let out = format!(
                            "{{\"schema\":{},\"outcome\":\"merged\",\"base\":{},\"left\":{},\"right\":{},\"declarations\":[{}]}}\n",
                            json_string(SEMANTIC_MERGE_SCHEMA),
                            json_string(&base.display().to_string()),
                            json_string(&left.display().to_string()),
                            json_string(&right.display().to_string()),
                            decls.join(","),
                        );
                        MultiplexerOutput::success(out)
                    } else {
                        let mut out = format!(
                            "fln diff --merge: merged cleanly ({} declarations; re-check required before admission)\n",
                            merged.len()
                        );
                        for name in merged.keys() {
                            out.push_str(&format!("  * {}\n", name.to_display_string()));
                        }
                        MultiplexerOutput::success(out)
                    }
                }
                SemanticMergeOutcome::Blocked { conflicts } => {
                    if json {
                        let items: Vec<String> = conflicts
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
                        let out = format!(
                            "{{\"schema\":{},\"outcome\":\"blocked\",\"base\":{},\"left\":{},\"right\":{},\"conflicts\":[{}]}}\n",
                            json_string(SEMANTIC_MERGE_SCHEMA),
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
                        let mut out = format!(
                            "fln diff --merge: blocked ({} semantic conflict(s))\n",
                            conflicts.len()
                        );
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
    }
}
