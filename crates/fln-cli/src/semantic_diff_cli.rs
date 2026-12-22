//! Real `fln diff --source` and `fln diff --merge` CLI backed by the checked
//! module pipeline (`source_check::checked_module`) and `fln_trace` multi-level
//! semantic diff & conflict-aware 3-way semantic merge (plan §15.3b).

use crate::galaxy_brain_cli;
use crate::receipt_coverage::bind_name;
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
use fln_core::galaxy_brain::{GalaxyBrainCollector, GalaxyBrainConfig};
use fln_core::name::Name;
use fln_hash::canon::{CanonHasher, Canonical};
use fln_hash::domain::{Digest, Domain, DomainHasher};
use fln_ledger::coherence::{
    ExtensionPlane, LocalSection, SheafCoherenceVerdict, check_sheaf_coherence,
};
use fln_server::json_string;
use fln_trace::{
    CausalEditSpec, DeclSemanticSnapshot, DiffLevel, InterventionMeasurement, SemanticConflictKind,
    SemanticMergeOutcome, compute_interventional_blame, semantic_diff, semantic_merge,
};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};

const SEMANTIC_DIFF_SCHEMA: &str = "fln.semantic-diff/1";
const SEMANTIC_MERGE_SCHEMA: &str = "fln.semantic-merge/1";
const SEMANTIC_BLAME_SCHEMA: &str = "fln.semantic-blame/1";
const MAX_EXPR_WALK_NODES: usize = 250_000;

pub(crate) const SEMANTIC_DIFF_USAGE: &str = concat!(
    "Usage:\n",
    "  fln diff [--json] [--max-bytes BYTES] LEFT.olean RIGHT.olean\n",
    "  fln diff --source [--level source|syntax|interface|proof|reduction|extension|executable|evidence] [--import-posture recheck|reuse-verified] [--jobs N] [--json] [--max-bytes BYTES] LEFT.lean RIGHT.lean\n",
    "  fln diff --level source|syntax|interface|proof|reduction|extension|executable|evidence [--jobs N] [--json] LEFT.lean RIGHT.lean\n",
    "  fln diff --merge [--import-posture recheck|reuse-verified] [--jobs N] [--json] [--max-bytes BYTES] BASE.lean LEFT.lean RIGHT.lean\n",
    "  fln diff --blame [--galaxy-brain] [--jobs N] [--json] [--max-bytes BYTES] BASE.lean AFTER.lean\n",
    "\n",
    "`--source` / `--level` checks two Lean source modules (including headers and explicit imports,\n",
    "without executing `#eval`) and computes a multi-level semantic diff via Palimpsest (`fln-trace`,\n",
    "plan §15.3b), identifying proof-only edits, extension writes, and import changes.\n",
    "`--merge` performs a conflict-aware 3-way semantic merge over BASE, LEFT, RIGHT,\n",
    "blocking silent merges on declaration divergence, colliding instances/@[simp] extensions,\n",
    "import divergence, or cross-declaration read-after-write hazards.\n",
    "`--blame` runs Pearl do-calculus counterfactual interventions `do(edit_i = 0)` over multi-edit\n",
    "commits to isolate minimal failure and heartbeat-spike culprits (emitting CausalEffect cards).\n",
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum SemanticDiffCommand {
    Help,
    SourceDiff {
        left: PathBuf,
        right: PathBuf,
        level_filter: Option<DiffLevel>,
        import_posture: ImportPosture,
        jobs: NonZeroUsize,
        max_bytes: usize,
        json: bool,
        galaxy_brain: GalaxyBrainConfig,
    },
    SourceMerge {
        base: PathBuf,
        left: PathBuf,
        right: PathBuf,
        import_posture: ImportPosture,
        jobs: NonZeroUsize,
        max_bytes: usize,
        json: bool,
        galaxy_brain: GalaxyBrainConfig,
    },
    InterventionalBlame {
        base: PathBuf,
        after: PathBuf,
        import_posture: ImportPosture,
        jobs: NonZeroUsize,
        max_bytes: usize,
        json: bool,
        galaxy_brain: GalaxyBrainConfig,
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

/// Returns `true` when the `fln diff` arguments request `--source`, `--level`,
/// `--blame`, or `--merge`.
pub(crate) fn requests_semantic_mode(arguments: &[OsString]) -> bool {
    for arg in arguments {
        if arg == "--" {
            break;
        }
        let Some(text) = arg.to_str() else {
            continue;
        };
        if text == "--source"
            || text == "--merge"
            || text == "--blame"
            || text == "--level"
            || text.starts_with("--level=")
        {
            return true;
        }
    }
    false
}

fn parse_diff_level(raw: &str) -> Result<DiffLevel, UsageError> {
    match raw.to_ascii_lowercase().as_str() {
        "source" => Ok(DiffLevel::Source),
        "syntax" => Ok(DiffLevel::Syntax),
        "interface" => Ok(DiffLevel::Interface),
        "proof" => Ok(DiffLevel::Proof),
        "reduction" => Ok(DiffLevel::Reduction),
        "extension" => Ok(DiffLevel::Extension),
        "executable" => Ok(DiffLevel::Executable),
        "evidence" => Ok(DiffLevel::Evidence),
        _ => Err(UsageError(format!(
            "unknown --level `{raw}`; expected source, syntax, interface, proof, reduction, extension, executable, or evidence"
        ))),
    }
}

pub(crate) fn parse(arguments: Vec<OsString>) -> Result<SemanticDiffCommand, UsageError> {
    let (arguments, galaxy_brain) = galaxy_brain_cli::take_galaxy_brain_option(arguments)?;
    let (arguments, jobs_opt) = take_jobs_option(arguments)?;
    let (arguments, import_posture) = take_import_posture_option(arguments)?;
    let jobs = jobs_opt.unwrap_or_else(default_import_jobs);
    let mut iter = arguments.into_iter();
    let mut source_mode = false;
    let mut merge_mode = false;
    let mut blame_mode = false;
    let mut level_filter: Option<DiffLevel> = None;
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
        if options && arg == "--blame" {
            blame_mode = true;
            continue;
        }
        if options {
            if let Some(v) = take_opt("--level", &arg, &mut iter)? {
                let text = v
                    .to_str()
                    .ok_or_else(|| UsageError("--level must be valid UTF-8".to_owned()))?;
                level_filter = Some(parse_diff_level(text)?);
                source_mode = true;
                continue;
            }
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

    let mode_count = usize::from(source_mode) + usize::from(merge_mode) + usize::from(blame_mode);
    if mode_count > 1 {
        return Err(UsageError(
            "fln diff: --source/--level, --merge, and --blame are mutually exclusive".to_owned(),
        ));
    }

    if blame_mode {
        if paths.len() != 2 {
            return Err(UsageError(
                "fln diff --blame requires exactly two paths: BASE.lean AFTER.lean".to_owned(),
            ));
        }
        let mut it = paths.into_iter();
        let base = it.next().expect("2 paths");
        let after = it.next().expect("2 paths");
        Ok(SemanticDiffCommand::InterventionalBlame {
            base,
            after,
            import_posture,
            jobs,
            max_bytes,
            json,
            galaxy_brain,
        })
    } else if merge_mode {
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
            galaxy_brain,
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
            level_filter,
            import_posture,
            jobs,
            max_bytes,
            json,
            galaxy_brain,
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
        SemanticDiffCommand::InterventionalBlame { json, .. } => {
            (SEMANTIC_BLAME_SCHEMA, "diff --blame", *json)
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
            &view.source,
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

fn return_type_head(mut expr: &Expr) -> Option<Name> {
    for _ in 0..256 {
        match expr.node() {
            ExprNode::ForallE { body, .. } | ExprNode::LetE { body, .. } => expr = body,
            ExprNode::MData { expr: inner, .. } => expr = inner,
            ExprNode::App { f, .. } => expr = f,
            ExprNode::Const { name, .. } => return Some(name.clone()),
            _ => return None,
        }
    }
    None
}

fn simp_lhs_head(mut expr: &Expr) -> Option<Name> {
    for _ in 0..256 {
        match expr.node() {
            ExprNode::ForallE { body, .. } | ExprNode::LetE { body, .. } => expr = body,
            ExprNode::MData { expr: inner, .. } => expr = inner,
            _ => break,
        }
    }
    // Check `Eq _ lhs _` or `Iff lhs _` to key `@[simp]` extension collisions on LHS head.
    let mut head = expr;
    let mut args = Vec::new();
    while let ExprNode::App { f, a } = head.node() {
        args.push(a);
        head = f;
    }
    args.reverse();
    if let ExprNode::Const { name, .. } = head.node() {
        let s = name.to_display_string();
        if s == "Eq" && args.len() >= 2 {
            return return_type_head(args[1]);
        }
        if s == "Iff" && !args.is_empty() {
            return return_type_head(args[0]);
        }
    }
    return_type_head(expr)
}

fn build_decl_snapshot(
    snapshot_name: &Name,
    decl: &CheckedModuleDeclaration,
    module_source: &str,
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

    let mut source_hasher = CanonHasher::new(Domain::DeclContent);
    source_hasher.str("fln.semantic-diff.source/1");
    if let Some(origin) = &decl.origin
        && let Some(slice) = module_source.get(origin.range.clone())
    {
        source_hasher.str(slice);
    } else {
        source_hasher.bytes(&Environment::decl_content_digest(info).0);
    }

    let mut snap = DeclSemanticSnapshot::new(snapshot_name.clone())
        .with_level(DiffLevel::Source, source_hasher.finish().0)
        .with_level(DiffLevel::Interface, interface_digest)
        .with_level(DiffLevel::Proof, proof.finish().0)
        .with_level(DiffLevel::Reduction, reduction.finish().0)
        .with_level(DiffLevel::Executable, executable.finish().0)
        .with_level(DiffLevel::Evidence, evidence.finish().0);
    snap.reads_decls = reads_decls;

    // Populate extension writes so `fln diff --level extension` and `fln diff --merge`
    // catch textually-clean colliding typeclass instances and `@[simp]` rules!
    if decl.is_instance {
        let key = return_type_head(&base.type_)
            .map(|h| Name::from_components(["instance", &h.to_display_string()]))
            .unwrap_or_else(|| {
                Name::from_components(["instance", &snapshot_name.to_display_string()])
            });
        snap.writes_extensions.insert(key);
    }
    if decl.is_simp {
        let key = simp_lhs_head(&base.type_)
            .map(|h| Name::from_components(["simp", &h.to_display_string()]))
            .unwrap_or_else(|| Name::from_components(["simp", &snapshot_name.to_display_string()]));
        snap.writes_extensions.insert(key);
    }
    Ok((snap, imported_refs))
}

fn imports_changed_between(a: &CheckedModuleView, b: &CheckedModuleView) -> bool {
    a.declared_imports != b.declared_imports || a.imported_logical_root != b.imported_logical_root
}

fn digest_snapshot_entry(snap: &DeclSemanticSnapshot) -> Digest {
    let mut h = DomainHasher::new(Domain::DeclContent);
    h.update(b"fln.merge.sheaf-section/2\0");
    bind_name(&mut h, &snap.name);
    for level in [
        DiffLevel::Interface,
        DiffLevel::Proof,
        DiffLevel::Reduction,
        DiffLevel::Executable,
        DiffLevel::Evidence,
    ] {
        if let Some(d) = snap.level_digests.get(&level) {
            h.update(d);
        }
    }
    h.finalize()
}

fn build_branch_sheaf_sections(
    patch_id: &str,
    base: &CheckedFileSnapshots,
    branch: &CheckedFileSnapshots,
) -> Vec<LocalSection> {
    let producer = branch.view.identity.module_name.to_display_string();
    let mut env_section = LocalSection::new(patch_id, ExtensionPlane::Env, producer.clone());
    let mut simp_section = LocalSection::new(patch_id, ExtensionPlane::Simp, producer.clone());
    let mut inst_section = LocalSection::new(patch_id, ExtensionPlane::Inst, producer.clone());
    let mut notation_section =
        LocalSection::new(patch_id, ExtensionPlane::Notation, producer.clone());

    for (name, snap) in &branch.snapshots {
        if base.snapshots.get(name) == Some(snap) {
            continue;
        }
        let d = digest_snapshot_entry(snap);
        env_section.entries.insert(name.to_display_string(), d);
        for ext in &snap.writes_extensions {
            let ext_key = ext.to_display_string();
            let mut eh = DomainHasher::new(Domain::ExtensionDelta);
            eh.update(b"fln.merge.ext-section/2\0");
            bind_name(&mut eh, name);
            eh.update(&d.0);
            let ext_digest = eh.finalize();
            if ext_key.starts_with("simp.") {
                simp_section.entries.insert(ext_key, ext_digest);
            } else if ext_key.starts_with("instance.") {
                inst_section.entries.insert(ext_key, ext_digest);
            } else {
                notation_section.entries.insert(ext_key, ext_digest);
            }
        }
        for gram in &snap.writes_grammar {
            let gram_key = gram.to_display_string();
            let mut gh = DomainHasher::new(Domain::ExtensionDelta);
            gh.update(b"fln.merge.gram-section/2\0");
            bind_name(&mut gh, name);
            gh.update(&d.0);
            notation_section.entries.insert(gram_key, gh.finalize());
        }
    }

    vec![env_section, simp_section, inst_section, notation_section]
}

fn check_merge_sheaf_coherence(
    base: &CheckedFileSnapshots,
    left: &CheckedFileSnapshots,
    right: &CheckedFileSnapshots,
) -> SheafCoherenceVerdict {
    let mut sections = build_branch_sheaf_sections("left", base, left);
    sections.extend(build_branch_sheaf_sections("right", base, right));
    check_sheaf_coherence(&sections)
}

fn run_inner(cmd: SemanticDiffCommand) -> MultiplexerOutput {
    match cmd {
        SemanticDiffCommand::Help => unreachable!(),
        SemanticDiffCommand::SourceDiff {
            left,
            right,
            level_filter,
            import_posture,
            jobs,
            max_bytes,
            json,
            galaxy_brain,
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

            let mut report = semantic_diff(&before.snapshots, &after.snapshots);
            if let Some(level) = level_filter {
                report
                    .modified
                    .retain(|m| m.changed_levels.contains(&level));
            }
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
            let level_filter_json = level_filter
                .map(|l| json_string(&l.to_string()))
                .unwrap_or_else(|| "null".to_owned());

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
                    "{{\"schema\":{},\"outcome\":\"diffed\",\"levelFilter\":{level_filter_json},\"unchangedAtLevel\":{unchanged},\"left\":{},\"right\":{},\"leftModule\":{},\"rightModule\":{},\"leftSeed\":{},\"rightSeed\":{},\"importPosture\":{},\"logicalRootsComparable\":{logical_roots_comparable},\"leftLogicalRoot\":{},\"rightLogicalRoot\":{},\"leftImportedLogicalRoot\":{},\"rightImportedLogicalRoot\":{},\"importsChanged\":{imports_changed},\"importedRootChanged\":{imported_root_changed},\"addedImports\":[{}],\"removedImports\":[{}],\"unchanged\":{unchanged},\"allChangesProofOnly\":{all_changes_proof_only},\"added\":[{}],\"removed\":[{}],\"modified\":[{}]}}\n",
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
                let gb_report = galaxy_brain_cli::build_diff_report(
                    galaxy_brain,
                    false,
                    after.snapshots.len().max(before.snapshots.len()),
                    report.added.len() + report.removed.len() + report.modified.len(),
                    if unchanged { "unchanged" } else { "diffed" },
                );
                let out = galaxy_brain_cli::attach_json_report(&out, &gb_report);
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
                let gb_report = galaxy_brain_cli::build_diff_report(
                    galaxy_brain,
                    false,
                    after.snapshots.len().max(before.snapshots.len()),
                    report.added.len() + report.removed.len() + report.modified.len(),
                    if unchanged { "unchanged" } else { "diffed" },
                );
                let out = galaxy_brain_cli::append_human_report(&out, &gb_report);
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
            galaxy_brain,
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

            let sheaf = check_merge_sheaf_coherence(&b, &l, &r);
            let merge_outcome = semantic_merge(&b.snapshots, &l.snapshots, &r.snapshots);
            let mut conflicts = match merge_outcome {
                SemanticMergeOutcome::Merged { merged }
                    if !imports_diverge && extra_hazards.is_empty() && sheaf.h1_vanishes =>
                {
                    if json {
                        let decls: Vec<String> = merged
                            .keys()
                            .map(|n| json_string(&n.to_display_string()))
                            .collect();
                        let out = format!(
                            "{{\"schema\":{},\"outcome\":\"merged\",\"importPosture\":{},\"base\":{},\"left\":{},\"right\":{},\"baseModule\":{},\"leftModule\":{},\"rightModule\":{},\"cechH1\":{{\"h1Vanishes\":true,\"overlapsChecked\":{},\"obstructions\":0,\"witnessDigest\":{}}},\"declarations\":[{}]}}\n",
                            json_string(SEMANTIC_MERGE_SCHEMA),
                            json_string(posture_label(import_posture)),
                            json_string(&base.display().to_string()),
                            json_string(&left.display().to_string()),
                            json_string(&right.display().to_string()),
                            json_string(&b.view.identity.module_name.to_display_string()),
                            json_string(&l.view.identity.module_name.to_display_string()),
                            json_string(&r.view.identity.module_name.to_display_string()),
                            sheaf.overlaps_checked,
                            json_string(&sheaf.witness_digest.to_hex()),
                            decls.join(","),
                        );
                        let gb_report = galaxy_brain_cli::build_merge_report_with_sheaf(
                            galaxy_brain,
                            merged.len(),
                            0,
                            "merged",
                            &sheaf,
                        );
                        let out = galaxy_brain_cli::attach_json_report(&out, &gb_report);
                        return MultiplexerOutput::success(out);
                    } else {
                        let mut out = format!(
                            "fln diff --merge: merged cleanly ({} declarations; H1=0 across {} overlap(s); re-check required before admission)\n",
                            merged.len(),
                            sheaf.overlaps_checked,
                        );
                        for name in merged.keys() {
                            out.push_str(&format!("  * {}\n", name.to_display_string()));
                        }
                        let gb_report = galaxy_brain_cli::build_merge_report_with_sheaf(
                            galaxy_brain,
                            merged.len(),
                            0,
                            "merged",
                            &sheaf,
                        );
                        let out = galaxy_brain_cli::append_human_report(&out, &gb_report);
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
                let cech_items: Vec<String> = sheaf
                    .obstructions
                    .iter()
                    .map(|ob| {
                        format!(
                            "{{\"plane\":{},\"overlapKey\":{},\"patchA\":{},\"patchB\":{},\"digestA\":{},\"digestB\":{}}}",
                            json_string(ob.plane.as_str()),
                            json_string(&ob.overlap_key),
                            json_string(&ob.patch_a),
                            json_string(&ob.patch_b),
                            json_string(&ob.digest_a.to_hex()),
                            json_string(&ob.digest_b.to_hex()),
                        )
                    })
                    .collect();
                let out = format!(
                    "{{\"schema\":{},\"outcome\":\"blocked\",\"importPosture\":{},\"base\":{},\"left\":{},\"right\":{},\"cechH1\":{{\"h1Vanishes\":{},\"overlapsChecked\":{},\"obstructions\":[{}],\"witnessDigest\":{}}},\"conflicts\":[{}]}}\n",
                    json_string(SEMANTIC_MERGE_SCHEMA),
                    json_string(posture_label(import_posture)),
                    json_string(&base.display().to_string()),
                    json_string(&left.display().to_string()),
                    json_string(&right.display().to_string()),
                    sheaf.h1_vanishes,
                    sheaf.overlaps_checked,
                    cech_items.join(","),
                    json_string(&sheaf.witness_digest.to_hex()),
                    items.join(","),
                );
                let gb_report = galaxy_brain_cli::build_merge_report_with_sheaf(
                    galaxy_brain,
                    b.snapshots
                        .len()
                        .max(l.snapshots.len())
                        .max(r.snapshots.len()),
                    items.len().max(sheaf.obstructions.len()),
                    "blocked",
                    &sheaf,
                );
                let out = galaxy_brain_cli::attach_json_report(&out, &gb_report);
                MultiplexerOutput {
                    stdout: out,
                    stderr: String::new(),
                    exit_code: 1,
                }
            } else {
                let total_conflicts = conflicts.len()
                    + usize::from(imports_diverge)
                    + usize::from(!sheaf.h1_vanishes && conflicts.is_empty() && !imports_diverge);
                let mut out = format!(
                    "fln diff --merge: blocked ({total_conflicts} semantic conflict(s); cech_h1_obstructions={})\n",
                    sheaf.obstructions.len(),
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
                for ob in &sheaf.obstructions {
                    out.push_str(&format!(
                        "  ! cech-h1-obstruction({}): {} ({} vs {})\n",
                        ob.plane.as_str(),
                        ob.overlap_key,
                        ob.patch_a,
                        ob.patch_b,
                    ));
                }
                let gb_report = galaxy_brain_cli::build_merge_report_with_sheaf(
                    galaxy_brain,
                    b.snapshots
                        .len()
                        .max(l.snapshots.len())
                        .max(r.snapshots.len()),
                    total_conflicts,
                    "blocked",
                    &sheaf,
                );
                let out = galaxy_brain_cli::append_human_report(&out, &gb_report);
                MultiplexerOutput::failure(out, 1)
            }
        }
        SemanticDiffCommand::InterventionalBlame {
            base,
            after,
            import_posture,
            jobs,
            max_bytes,
            json,
            galaxy_brain,
        } => run_interventional_blame(
            &base,
            &after,
            CheckedModuleOptions {
                max_bytes,
                jobs,
                posture: import_posture,
                cancellation: None,
            },
            json,
            galaxy_brain,
        ),
    }
}

/// Partition a Lean source file into `(header, top-level declaration blocks)`
/// so Pearl `do`-calculus blame can revert individual edits `do(edit_i = 0)`
/// independently while keeping the shared module header intact.
fn split_header_and_blocks(src: &str) -> (String, Vec<String>) {
    let mut header_lines = Vec::new();
    let mut blocks: Vec<String> = Vec::new();
    let mut current: Vec<&str> = Vec::new();
    let mut in_header = true;

    let is_header_line = |trimmed: &str| {
        trimmed.is_empty()
            || trimmed.starts_with("--")
            || trimmed == "prelude"
            || trimmed == "module"
            || trimmed.starts_with("import ")
            || trimmed.starts_with("public import ")
            || trimmed.starts_with("open ")
            || trimmed.starts_with("set_option ")
    };

    let is_decl_start = |line: &str| {
        if line.starts_with(' ') || line.starts_with('\t') {
            return false;
        }
        let t = line.trim_start();
        [
            "def ",
            "theorem ",
            "lemma ",
            "abbrev ",
            "opaque ",
            "axiom ",
            "inductive ",
            "structure ",
            "class ",
            "instance ",
            "private ",
            "protected ",
            "noncomputable ",
            "@[",
        ]
        .iter()
        .any(|kw| t.starts_with(kw))
    };

    for line in src.lines() {
        let trimmed = line.trim();
        if in_header && is_header_line(trimmed) && !is_decl_start(line) {
            header_lines.push(line);
            continue;
        }
        in_header = false;
        if is_decl_start(line) && !current.is_empty() {
            let block = current.join("\n").trim().to_owned();
            if !block.is_empty() {
                blocks.push(block);
            }
            current.clear();
        }
        current.push(line);
    }
    if !current.is_empty() {
        let block = current.join("\n").trim().to_owned();
        if !block.is_empty() {
            blocks.push(block);
        }
    }
    (header_lines.join("\n"), blocks)
}

fn block_decl_name(block: &str) -> Option<String> {
    for line in block.lines() {
        let t = line.trim();
        if t.is_empty() || t.starts_with("--") || t.starts_with("@[") {
            continue;
        }
        let mut tokens = t.split_whitespace();
        while let Some(tok) = tokens.next() {
            if matches!(
                tok,
                "def"
                    | "theorem"
                    | "lemma"
                    | "abbrev"
                    | "opaque"
                    | "axiom"
                    | "inductive"
                    | "structure"
                    | "class"
                    | "instance"
            ) {
                return tokens
                    .next()
                    .map(|n| n.trim_end_matches([':', '(', '{', '[']).to_owned());
            }
        }
        break;
    }
    None
}

fn count_trace_heartbeats(records: &[fln_core::trace_port::TraceRecord]) -> u64 {
    records
        .iter()
        .map(|r| match r.kind {
            fln_core::trace_port::TraceEventKind::TacticStep => 200,
            fln_core::trace_port::TraceEventKind::KernelVerdict => 50,
            _ => 0,
        })
        .sum()
}

fn measure_blocks_snapshot(
    header: &str,
    blocks: &[String],
    options: CheckedModuleOptions<'_>,
) -> InterventionMeasurement {
    let mut prefix = String::new();
    if !header.is_empty() {
        prefix.push_str(header);
        prefix.push('\n');
    }
    let mut full_src = prefix.clone();
    for b in blocks {
        full_src.push_str(b);
        full_src.push_str("\n\n");
    }

    let sink = std::sync::Arc::new(fln_core::trace_port::BoundedRingTraceSink::with_defaults());
    let handle = fln_core::trace_port::TraceSinkHandle::new(sink.clone());
    let whole_res = checked_module::check_inline_with_trace(
        &full_src,
        Name::from_components(["FlnBlameEval"]),
        options,
        Some(handle),
    );
    let whole_hb = count_trace_heartbeats(&sink.snapshot()).max(1);

    if whole_res.is_ok() {
        return InterventionMeasurement {
            failure_count: 0,
            failed_decls: Vec::new(),
            total_heartbeats: whole_hb,
        };
    }

    // Incrementally evaluate blocks to count every downstream failing declaration
    // while computing exact non-double-counted marginal per-block heartbeats!
    let mut valid_prefix = prefix;
    let mut prev_prefix_hb: u64 = 0;
    let mut marginal_total_hb: u64 = 0;
    let mut failed_decls = Vec::new();
    for (idx, block) in blocks.iter().enumerate() {
        let mut candidate = valid_prefix.clone();
        candidate.push_str(block);
        candidate.push('\n');
        let sub_sink =
            std::sync::Arc::new(fln_core::trace_port::BoundedRingTraceSink::with_defaults());
        let sub_handle = fln_core::trace_port::TraceSinkHandle::new(sub_sink.clone());
        let ok = checked_module::check_inline_with_trace(
            &candidate,
            Name::from_components(["FlnBlameStep"]),
            options,
            Some(sub_handle),
        )
        .is_ok();
        let cur_hb = count_trace_heartbeats(&sub_sink.snapshot());
        let delta_hb = cur_hb.saturating_sub(prev_prefix_hb);
        marginal_total_hb = marginal_total_hb.saturating_add(delta_hb);
        if ok {
            valid_prefix = candidate;
            prev_prefix_hb = cur_hb;
        } else {
            let name = block_decl_name(block).unwrap_or_else(|| format!("block_{}", idx + 1));
            failed_decls.push(Name::from_components([name.as_str()]));
        }
    }

    InterventionMeasurement {
        failure_count: failed_decls.len().max(1),
        failed_decls,
        total_heartbeats: marginal_total_hb.max(1),
    }
}

fn run_interventional_blame(
    base_path: &Path,
    after_path: &Path,
    options: CheckedModuleOptions<'_>,
    json: bool,
    galaxy_brain: GalaxyBrainConfig,
) -> MultiplexerOutput {
    let base_src = match std::fs::read_to_string(base_path) {
        Ok(s) => s,
        Err(e) => {
            return error_output(
                SEMANTIC_BLAME_SCHEMA,
                "diff --blame",
                "io",
                &format!("{}: {e}", base_path.display()),
                2,
                json,
            );
        }
    };
    let after_src = match std::fs::read_to_string(after_path) {
        Ok(s) => s,
        Err(e) => {
            return error_output(
                SEMANTIC_BLAME_SCHEMA,
                "diff --blame",
                "io",
                &format!("{}: {e}", after_path.display()),
                2,
                json,
            );
        }
    };

    let (base_hdr, base_blocks) = split_header_and_blocks(&base_src);
    let (after_hdr, after_blocks) = split_header_and_blocks(&after_src);
    let hdr = if !after_hdr.is_empty() {
        after_hdr
    } else {
        base_hdr
    };

    let max_len = base_blocks.len().max(after_blocks.len());
    let mut changed_positions: Vec<(usize, CausalEditSpec)> = Vec::new();
    for pos in 0..max_len {
        let b = base_blocks.get(pos);
        let a = after_blocks.get(pos);
        if b != a {
            let edit_index = changed_positions.len() + 1;
            let name_opt = a.or(b).and_then(|blk| block_decl_name(blk));
            let label = name_opt
                .clone()
                .unwrap_or_else(|| format!("edit_{edit_index}"));
            changed_positions.push((
                pos,
                CausalEditSpec {
                    edit_index,
                    label,
                    decl_name: name_opt.map(|n| Name::from_components([n.as_str()])),
                },
            ));
        }
    }

    let baseline = measure_blocks_snapshot(&hdr, &base_blocks, options);
    let full_after = measure_blocks_snapshot(&hdr, &after_blocks, options);

    let edit_specs: Vec<CausalEditSpec> = changed_positions
        .iter()
        .map(|(_, spec)| spec.clone())
        .collect();
    let pos_by_edit_index: BTreeMap<usize, usize> = changed_positions
        .iter()
        .map(|(pos, spec)| (spec.edit_index, *pos))
        .collect();

    let report = compute_interventional_blame(&edit_specs, baseline, full_after, 1.8, |edit| {
        let Some(&pos) = pos_by_edit_index.get(&edit.edit_index) else {
            return measure_blocks_snapshot(&hdr, &after_blocks, options);
        };
        let mut cf_blocks = after_blocks.clone();
        match (base_blocks.get(pos), cf_blocks.get_mut(pos)) {
            (Some(orig), Some(slot)) => *slot = orig.clone(),
            (None, Some(_)) => {
                cf_blocks.remove(pos);
            }
            (Some(orig), None) => cf_blocks.push(orig.clone()),
            (None, None) => {}
        }
        measure_blocks_snapshot(&hdr, &cf_blocks, options)
    });

    let mut gb_collector = GalaxyBrainCollector::new(galaxy_brain);
    let _ = gb_collector.push_lazy(|| Ok(report.to_galaxy_brain_card()));
    let gb_report = gb_collector.finish();

    if json {
        let culprits_json: Vec<String> = report
            .culprit_edits
            .iter()
            .map(ToString::to_string)
            .collect();
        let fail_culprits_json: Vec<String> = report
            .failure_culprits
            .iter()
            .map(ToString::to_string)
            .collect();
        let hb_culprits_json: Vec<String> = report
            .heartbeat_culprits
            .iter()
            .map(ToString::to_string)
            .collect();
        let effects_json: Vec<String> = report
            .effects
            .iter()
            .map(|e| {
                format!(
                    "{{\"editIndex\":{},\"label\":{},\"failureIte\":{},\"heartbeatRatio\":{:.4},\"isFailureCulprit\":{},\"isHeartbeatCulprit\":{}}}",
                    e.edit_index,
                    json_string(&e.label),
                    e.failure_ite,
                    e.heartbeat_ratio,
                    e.is_failure_culprit,
                    e.is_heartbeat_culprit,
                )
            })
            .collect();
        let base_out = format!(
            "{{\"schema\":{},\"outcome\":\"blamed\",\"base\":{},\"after\":{},\"editsCount\":{},\"interventionalReplays\":{},\"baselineFailures\":{},\"afterFailures\":{},\"baselineHeartbeats\":{},\"afterHeartbeats\":{},\"culpritEdits\":[{}],\"failureCulprits\":[{}],\"heartbeatCulprits\":[{}],\"effects\":[{}]}}\n",
            json_string(SEMANTIC_BLAME_SCHEMA),
            json_string(&base_path.display().to_string()),
            json_string(&after_path.display().to_string()),
            report.effects.len(),
            report.interventional_replays,
            report.baseline.failure_count,
            report.full_after.failure_count,
            report.baseline.total_heartbeats,
            report.full_after.total_heartbeats,
            culprits_json.join(","),
            fail_culprits_json.join(","),
            hb_culprits_json.join(","),
            effects_json.join(","),
        );
        let out = galaxy_brain_cli::attach_json_report(&base_out, &gb_report);
        return MultiplexerOutput::success(out);
    }

    let mut out = format!(
        "fln diff --blame (Pearl do-calculus): {} -> {}\n  edits tested: {} (replays={})\n  failures: {} -> {}\n  culprit edits: {:?} (failure={:?}, heartbeat={:?})\n",
        base_path.display(),
        after_path.display(),
        report.effects.len(),
        report.interventional_replays,
        report.baseline.failure_count,
        report.full_after.failure_count,
        report.culprit_edits,
        report.failure_culprits,
        report.heartbeat_culprits,
    );
    for e in &report.effects {
        if e.is_failure_culprit || e.is_heartbeat_culprit {
            out.push_str(&format!(
                "  * edit #{} ({}): failure_ITE={}, heartbeat_ratio={:.2}x\n",
                e.edit_index, e.label, e.failure_ite, e.heartbeat_ratio
            ));
        }
    }
    let out = galaxy_brain_cli::append_human_report(&out, &gb_report);
    MultiplexerOutput::success(out)
}
