//! `fln export` (Lean 4 export format 3.1.0), `fln base-image` (sealed,
//! mapped `fln.baseimg/1` builder and inspector), and `fln iron`
//! (Copy-and-Patch stencil S10 CEGIS verification, zero-CC standalone ELF64
//! emission, and `--backend c` parity emission).

use std::ffi::OsString;
use std::path::{Path, PathBuf};

use fln::bridge_wiring::lean4export::{
    ExportBudget, ExportError, ExportOptions, LEAN4EXPORT_FORMAT_VERSION, is_internal,
};
use fln::bridge_wiring::{
    ModuleClosure, ModuleClosureError, ModuleRoot, build_base_image_from_olean_files,
    decode_flbc_bytes, export_declarations, inspect_base_image_file, load_module_closure,
};
use fln::source_check::modules::reuse::ImportPosture;
use fln_core::name::Name;
use fln_server::json_string;
use fln_unsafe_jit::{
    IronBudget, IronTarget, compile_flbc_stencils, default_cegis_stencil_archive,
    emit_c_parity_source, emit_static_executable, execute_wx_entry_nat,
    verify_cegis_stencil_archive,
};

use crate::replay_cli::declaration_name;
use crate::source_check::checked_module::{self, CheckedModuleOptions};
use crate::source_check::imports::olean_search_path;
use crate::{MultiplexerOutput, UsageError};

const DEFAULT_MAX_INPUT_BYTES: usize = 128 * 1024 * 1024;
/// Every artifact an export reads. Core Lean with `Std` is about 2 GB.
const DEFAULT_MAX_CLOSURE_BYTES: usize = 8 * 1024 * 1024 * 1024;

pub(crate) const EXPORT_USAGE: &str = concat!(
    "Usage:\n",
    "  fln export [--output PATH] [--max-bytes BYTES] [--export-unsafe] [--ignore-missing] [--json] <MODULE | FILE.olean>... [-- NAME...]\n",
    "  fln export [same options] <FILE.lean> [-- NAME...]\n",
    "\n",
    "Writes declarations in the Lean 4 export format 3.1.0 (NDJSON), each after\n",
    "everything it depends on, so an independent checker such as nanoda can check\n",
    "them alone. With NAME, writes only those. Without it, a module or .olean file\n",
    "exports everything it imports as well, and a .lean file, which is checked\n",
    "first, exports its own declarations and what they need.\n",
    "--json prints a summary instead of the export itself; use it with --output.\n",
);

pub(crate) const BASE_IMAGE_USAGE: &str = concat!(
    "Usage:\n",
    "  fln base-image build --out <BASEIMG> [--max-bytes BYTES] [--json] <OLEAN_PATH>...\n",
    "  fln base-image inspect [--prefix STR] [--lookup NAME] [--limit N] [--json] <BASEIMG>\n",
    "\n",
    "Builds or mmap-inspects a sealed fln.baseimg/1 (BBHash MPHF + FST + vEB ExprId slab).\n",
);

pub(crate) const IRON_USAGE: &str = concat!(
    "Usage:\n",
    "  fln iron cegis [--target x86_64-linux|aarch64-linux|aarch64-darwin] [--json]\n",
    "  fln iron emit-elf --out <EXE> [--case ID] [--target x86_64-linux|aarch64-linux|aarch64-darwin] [--json]\n",
    "  fln iron emit-c [--out <FILE.c>] [--case ID] [--json]\n",
    "  fln iron compile --out <OUT> [--backend iron|c] [--target x86_64-linux|aarch64-linux|aarch64-darwin] [--json] <FILE.flbc>\n",
    "  fln iron run [--no-jit] [--shadow-check] [--json] <FILE.flbc>\n",
    "\n",
    "Drives fln-unsafe-jit Copy-and-Patch stencils, live W^X execution, zero-cc standalone ELF64/Mach-O emission, and --backend c.\n",
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ExportInput {
    Module(Name),
    Artifact(PathBuf),
    Source(PathBuf),
}

impl std::fmt::Display for ExportInput {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Module(name) => f.write_str(&name.to_display_string()),
            Self::Artifact(path) | Self::Source(path) => write!(f, "{}", path.display()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ExportCommand {
    pub(crate) help: bool,
    pub(crate) inputs: Vec<ExportInput>,
    pub(crate) names: Option<Vec<Name>>,
    pub(crate) output: Option<PathBuf>,
    pub(crate) max_bytes: Option<usize>,
    pub(crate) options: ExportOptions,
    pub(crate) json: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum BaseImageCommand {
    Help,
    Build {
        inputs: Vec<PathBuf>,
        out: PathBuf,
        max_bytes: usize,
        json: bool,
    },
    Inspect {
        path: PathBuf,
        prefix: Option<String>,
        lookup: Option<String>,
        limit: usize,
        json: bool,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum IronBackend {
    Iron,
    C,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum IronCommand {
    Help,
    Cegis {
        target: IronTarget,
        json: bool,
    },
    EmitElf {
        out: PathBuf,
        case_id: String,
        target: IronTarget,
        json: bool,
    },
    EmitC {
        out: Option<PathBuf>,
        case_id: String,
        json: bool,
    },
    Compile {
        input: PathBuf,
        out: PathBuf,
        backend: IronBackend,
        target: IronTarget,
        json: bool,
    },
    Run {
        input: PathBuf,
        no_jit: bool,
        shadow_check: bool,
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

fn parse_usize(val: &OsString, flag: &str) -> Result<usize, UsageError> {
    let text = val
        .to_str()
        .ok_or_else(|| UsageError(format!("{flag} must be valid UTF-8")))?;
    text.parse::<usize>()
        .map_err(|_| UsageError(format!("{flag} requires an unsigned integer, got `{text}`")))
}

fn parse_target(val: &OsString) -> Result<IronTarget, UsageError> {
    let text = val
        .to_str()
        .ok_or_else(|| UsageError("--target must be valid UTF-8".to_owned()))?;
    match text {
        "x86_64-linux" | "x86_64-unknown-linux-gnu" => Ok(IronTarget::X86_64Linux),
        "aarch64-linux" | "aarch64-unknown-linux-gnu" => Ok(IronTarget::AArch64Linux),
        "aarch64-darwin" | "aarch64-apple-darwin" => Ok(IronTarget::AArch64Darwin),
        other => Err(UsageError(format!(
            "unsupported --target `{other}`; expected x86_64-linux, aarch64-linux, or aarch64-darwin"
        ))),
    }
}

pub(crate) fn parse_export(args: Vec<OsString>) -> Result<ExportCommand, UsageError> {
    let mut it = args.into_iter();
    let mut command = ExportCommand {
        help: false,
        inputs: Vec::new(),
        names: None,
        output: None,
        max_bytes: None,
        options: ExportOptions::default(),
        json: false,
    };
    while let Some(arg) = it.next() {
        if arg == "--" {
            let names = it.map(|name| declaration_name(&name, "fln export"));
            command.names = Some(names.collect::<Result<_, _>>()?);
            break;
        }
        if arg == "--help" || arg == "-h" || arg == "help" {
            command.help = true;
            return Ok(command);
        }
        if arg == "--json" {
            command.json = true;
        } else if arg == "--export-unsafe" {
            command.options.unsafe_declarations = true;
        } else if arg == "--ignore-missing" {
            command.options.ignore_missing = true;
        } else if let Some(v) = take_opt("--output", &arg, &mut it)? {
            command.output = Some(PathBuf::from(v));
        } else if let Some(v) = take_opt("-o", &arg, &mut it)? {
            command.output = Some(PathBuf::from(v));
        } else if let Some(v) = take_opt("--max-bytes", &arg, &mut it)? {
            command.max_bytes = Some(parse_usize(&v, "--max-bytes")?);
        } else if arg.to_string_lossy().starts_with('-') {
            return Err(UsageError(format!(
                "unknown export option {:?}",
                arg.to_string_lossy()
            )));
        } else {
            let path = PathBuf::from(&arg);
            command
                .inputs
                .push(match path.extension().and_then(|kind| kind.to_str()) {
                    Some("lean") => ExportInput::Source(path),
                    Some("olean") => ExportInput::Artifact(path),
                    _ => ExportInput::Module(declaration_name(&arg, "fln export")?),
                });
        }
    }
    let sources = command
        .inputs
        .iter()
        .filter(|input| matches!(input, ExportInput::Source(_)))
        .count();
    if command.inputs.is_empty() || (sources > 0 && command.inputs.len() > 1) {
        return Err(UsageError(
            "fln export requires modules and .olean files, or exactly one .lean file".to_owned(),
        ));
    }
    Ok(command)
}

fn export_failure(detail: impl std::fmt::Display, exit_code: u8) -> MultiplexerOutput {
    MultiplexerOutput {
        stdout: String::new(),
        stderr: format!("error: {detail}\n"),
        exit_code,
    }
}

/// The declarations an export reads, and the ones it writes when the command
/// names none.
fn export_scope(command: &ExportCommand) -> Result<ModuleClosure, MultiplexerOutput> {
    if let [ExportInput::Source(path)] = &command.inputs[..] {
        let path = path.clone();
        let max_bytes = command
            .max_bytes
            .unwrap_or(crate::SOURCE_RUN_DEFAULT_MAX_BYTES);
        let view = std::thread::Builder::new()
            .name("fln-export-source".to_owned())
            .stack_size(crate::SOURCE_RUN_KERNEL_STACK_BYTES)
            .spawn(move || {
                let options = CheckedModuleOptions {
                    max_bytes,
                    jobs: crate::default_import_jobs(),
                    posture: ImportPosture::ReuseVerified,
                    cancellation: None,
                };
                checked_module::check_file(&path, options)
            })
            .map_err(|error| export_failure(format!("cannot start the checker: {error}"), 4))?
            .join()
            .map_err(|_| export_failure("the source checker panicked", 4))?
            .map_err(|error| export_failure(&error.detail, error.exit_code))?;
        let table = view
            .environment
            .constants()
            .map(|(name, info)| (name.clone(), info.clone()))
            .collect();
        let own = view.declarations.into_iter();
        return Ok(ModuleClosure {
            table,
            order: own.map(|item| item.admitted_name).collect(),
        });
    }
    let roots = command
        .inputs
        .iter()
        .map(|input| match input {
            ExportInput::Module(name) => ModuleRoot::Named(name.clone()),
            ExportInput::Artifact(path) | ExportInput::Source(path) => {
                ModuleRoot::File(path.clone())
            }
        })
        .collect();
    let max_bytes = command.max_bytes.unwrap_or(DEFAULT_MAX_CLOSURE_BYTES);
    load_module_closure(roots, &olean_search_path(), max_bytes).map_err(|error| {
        let exit_code = match error {
            ModuleClosureError::Input(_) => 1,
            ModuleClosureError::TooLarge { .. } => 3,
        };
        export_failure(error, exit_code)
    })
}

/// Replace `path` in one step, so a failed export never leaves half a file.
/// A pipe or device is written directly.
fn write_export(path: &Path, text: &str) -> std::io::Result<()> {
    if std::fs::metadata(path).is_ok_and(|existing| !existing.is_file()) {
        return std::fs::write(path, text);
    }
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent)?;
    }
    let mut partial = path.as_os_str().to_os_string();
    partial.push(format!(".{}.partial", std::process::id()));
    let partial = PathBuf::from(partial);
    let written = std::fs::write(&partial, text).and_then(|()| std::fs::rename(&partial, path));
    if written.is_err() {
        let _ = std::fs::remove_file(&partial);
    }
    written
}

pub(crate) fn run_export(cmd: ExportCommand) -> MultiplexerOutput {
    if cmd.help {
        return MultiplexerOutput::success(EXPORT_USAGE.to_owned());
    }
    let ModuleClosure { table, order } = match export_scope(&cmd) {
        Ok(scope) => scope,
        Err(failure) => return failure,
    };
    let requested: Vec<&Name> = match &cmd.names {
        Some(names) => names.iter().collect(),
        None => order.iter().filter(|name| !is_internal(name)).collect(),
    };
    let (text, stats) =
        match export_declarations(&table, requested, cmd.options, ExportBudget::default()) {
            Ok(done) => done,
            Err(error @ ExportError::BudgetExhausted { .. }) => return export_failure(error, 3),
            Err(error) => return export_failure(error, 1),
        };
    if let Some(path) = &cmd.output
        && let Err(error) = write_export(path, &text)
    {
        return export_failure(format!("cannot write {}: {error}", path.display()), 1);
    }
    let output = cmd.output.as_ref().map(|path| path.display().to_string());
    if cmd.json {
        let inputs: Vec<String> = cmd
            .inputs
            .iter()
            .map(|input| json_string(&input.to_string()))
            .collect();
        return MultiplexerOutput::success(format!(
            "{{\"schema\":\"fln.export/2\",\"format\":\"{LEAN4EXPORT_FORMAT_VERSION}\",\"inputs\":[{}],\"output\":{},\"declarations\":{},\"names\":{},\"levels\":{},\"exprs\":{},\"output_bytes\":{}}}\n",
            inputs.join(","),
            output.map_or("null".to_owned(), |path| json_string(&path)),
            stats.declarations,
            stats.names,
            stats.levels,
            stats.exprs,
            stats.output_bytes,
        ));
    }
    MultiplexerOutput::success(match output {
        Some(path) => format!(
            "exported {} declarations ({} bytes) to {path}\n",
            stats.declarations, stats.output_bytes
        ),
        None => text,
    })
}

pub(crate) fn parse_base_image(args: Vec<OsString>) -> Result<BaseImageCommand, UsageError> {
    let mut it = args.into_iter();
    let Some(sub) = it.next() else {
        return Ok(BaseImageCommand::Help);
    };
    if sub == "--help" || sub == "-h" || sub == "help" {
        return Ok(BaseImageCommand::Help);
    }
    if sub == "build" {
        let mut out: Option<PathBuf> = None;
        let mut max_bytes = DEFAULT_MAX_INPUT_BYTES;
        let mut json = false;
        let mut inputs: Vec<PathBuf> = Vec::new();
        while let Some(arg) = it.next() {
            if arg == "--help" || arg == "-h" {
                return Ok(BaseImageCommand::Help);
            }
            if arg == "--json" {
                json = true;
                continue;
            }
            if let Some(v) = take_opt("--out", &arg, &mut it)? {
                out = Some(PathBuf::from(v));
                continue;
            }
            if let Some(v) = take_opt("--max-bytes", &arg, &mut it)? {
                max_bytes = parse_usize(&v, "--max-bytes")?;
                continue;
            }
            if arg.to_string_lossy().starts_with('-') {
                return Err(UsageError(format!(
                    "unknown base-image build option {:?}",
                    arg.to_string_lossy()
                )));
            }
            inputs.push(PathBuf::from(arg));
        }
        let Some(out) = out else {
            return Err(UsageError(
                "fln base-image build requires --out <BASEIMG>".to_owned(),
            ));
        };
        if inputs.is_empty() {
            return Err(UsageError(
                "fln base-image build requires at least one .olean path".to_owned(),
            ));
        }
        return Ok(BaseImageCommand::Build {
            inputs,
            out,
            max_bytes,
            json,
        });
    }
    if sub == "inspect" {
        let mut prefix: Option<String> = None;
        let mut lookup: Option<String> = None;
        let mut limit: usize = 32;
        let mut json = false;
        let mut paths: Vec<PathBuf> = Vec::new();
        while let Some(arg) = it.next() {
            if arg == "--help" || arg == "-h" {
                return Ok(BaseImageCommand::Help);
            }
            if arg == "--json" {
                json = true;
                continue;
            }
            if let Some(v) = take_opt("--prefix", &arg, &mut it)? {
                prefix = Some(v.to_string_lossy().into_owned());
                continue;
            }
            if let Some(v) = take_opt("--lookup", &arg, &mut it)? {
                lookup = Some(v.to_string_lossy().into_owned());
                continue;
            }
            if let Some(v) = take_opt("--limit", &arg, &mut it)? {
                limit = parse_usize(&v, "--limit")?;
                continue;
            }
            if arg.to_string_lossy().starts_with('-') {
                return Err(UsageError(format!(
                    "unknown base-image inspect option {:?}",
                    arg.to_string_lossy()
                )));
            }
            paths.push(PathBuf::from(arg));
        }
        if paths.len() != 1 {
            return Err(UsageError(
                "fln base-image inspect requires exactly one .baseimg path".to_owned(),
            ));
        }
        return Ok(BaseImageCommand::Inspect {
            path: paths.remove(0),
            prefix,
            lookup,
            limit,
            json,
        });
    }
    Err(UsageError(format!(
        "unknown fln base-image subcommand {:?}; expected `build` or `inspect`",
        sub.to_string_lossy()
    )))
}

pub(crate) fn run_base_image(cmd: BaseImageCommand) -> MultiplexerOutput {
    match cmd {
        BaseImageCommand::Help => MultiplexerOutput {
            stdout: BASE_IMAGE_USAGE.to_owned(),
            stderr: String::new(),
            exit_code: 0,
        },
        BaseImageCommand::Build {
            inputs,
            out,
            max_bytes,
            json,
        } => match build_base_image_from_olean_files(&inputs, &out, max_bytes) {
            Ok((stats, _seal, elapsed_ms)) => {
                let stdout = if json {
                    format!(
                        "{{\"schema\":\"fln.base-image-build/1\",\"out\":{},\"constants\":{},\"expr_nodes\":{},\"total_bytes\":{},\"bbhash_bits_per_key\":{:.3},\"bbhash_levels\":{},\"flat_mean_edge_span\":{:.3},\"packed_mean_edge_span\":{:.3},\"elapsed_ms\":{}}}\n",
                        json_string(&out.display().to_string()),
                        stats.constant_count,
                        stats.expr_node_count,
                        stats.total_bytes,
                        stats.bbhash_bits_per_key,
                        stats.bbhash_levels,
                        stats.flat_mean_edge_span,
                        stats.packed_mean_edge_span,
                        elapsed_ms,
                    )
                } else {
                    format!(
                        "built fln.baseimg/1 -> {} ({} constants, {} expr nodes, {} bytes, bbhash={:.2} bits/key, vEB span {:.1}->{:.1}, {} ms)\n",
                        out.display(),
                        stats.constant_count,
                        stats.expr_node_count,
                        stats.total_bytes,
                        stats.bbhash_bits_per_key,
                        stats.flat_mean_edge_span,
                        stats.packed_mean_edge_span,
                        elapsed_ms,
                    )
                };
                MultiplexerOutput {
                    stdout,
                    stderr: String::new(),
                    exit_code: 0,
                }
            }
            Err(e) => MultiplexerOutput {
                stdout: String::new(),
                stderr: format!("error: {e}\n"),
                exit_code: 1,
            },
        },
        BaseImageCommand::Inspect {
            path,
            prefix,
            lookup,
            limit,
            json,
        } => match inspect_base_image_file(&path, prefix.as_deref(), lookup.as_deref(), limit) {
            Ok(rep) => {
                let stdout = if json {
                    let matches_json: Vec<String> =
                        rep.prefix_matches.iter().map(|m| json_string(m)).collect();
                    let lookup_json = match rep.lookup_found {
                        Some(b) => b.to_string(),
                        None => "null".to_owned(),
                    };
                    format!(
                        "{{\"schema\":\"fln.base-image-inspect/1\",\"path\":{},\"sealed\":{},\"mapped_bytes\":{},\"constants\":{},\"open_us\":{},\"prefix_us\":{},\"prefix_matches\":[{}],\"lookup_found\":{},\"lookup_ns\":{},\"logical_root\":{}}}\n",
                        json_string(&path.display().to_string()),
                        rep.sealed,
                        rep.mapped_bytes,
                        rep.constant_count,
                        rep.open_us,
                        rep.prefix_us,
                        matches_json.join(","),
                        lookup_json,
                        rep.lookup_ns,
                        json_string(&rep.logical_root_hex),
                    )
                } else {
                    let mut s = format!(
                        "fln.baseimg/1 {} (sealed={}, mapped={} bytes, constants={}, mmap_open={} us)\n",
                        path.display(),
                        rep.sealed,
                        rep.mapped_bytes,
                        rep.constant_count,
                        rep.open_us
                    );
                    if !rep.prefix_matches.is_empty() {
                        s.push_str(&format!(
                            "prefix matches ({} in {} us): {}\n",
                            rep.prefix_matches.len(),
                            rep.prefix_us,
                            rep.prefix_matches.join(", ")
                        ));
                    }
                    if let Some(found) = rep.lookup_found {
                        s.push_str(&format!("lookup found={found} ({} ns)\n", rep.lookup_ns));
                    }
                    s
                };
                MultiplexerOutput {
                    stdout,
                    stderr: String::new(),
                    exit_code: 0,
                }
            }
            Err(e) => MultiplexerOutput {
                stdout: String::new(),
                stderr: format!("error: {e}\n"),
                exit_code: 1,
            },
        },
    }
}

pub(crate) fn parse_iron(args: Vec<OsString>) -> Result<IronCommand, UsageError> {
    let mut it = args.into_iter();
    let Some(sub) = it.next() else {
        return Ok(IronCommand::Help);
    };
    if sub == "--help" || sub == "-h" || sub == "help" {
        return Ok(IronCommand::Help);
    }
    if sub == "cegis" {
        let mut target = IronTarget::X86_64Linux;
        let mut json = false;
        while let Some(arg) = it.next() {
            if arg == "--json" {
                json = true;
                continue;
            }
            if let Some(v) = take_opt("--target", &arg, &mut it)? {
                target = parse_target(&v)?;
                continue;
            }
            return Err(UsageError(format!(
                "unknown fln iron cegis option {:?}",
                arg.to_string_lossy()
            )));
        }
        return Ok(IronCommand::Cegis { target, json });
    }
    if sub == "emit-elf" {
        let mut out: Option<PathBuf> = None;
        let mut case_id = "cegis-28-sumto-10000".to_owned();
        let mut target = IronTarget::X86_64Linux;
        let mut json = false;
        while let Some(arg) = it.next() {
            if arg == "--json" {
                json = true;
                continue;
            }
            if let Some(v) = take_opt("--out", &arg, &mut it)? {
                out = Some(PathBuf::from(v));
                continue;
            }
            if let Some(v) = take_opt("--case", &arg, &mut it)? {
                case_id = v.to_string_lossy().into_owned();
                continue;
            }
            if let Some(v) = take_opt("--target", &arg, &mut it)? {
                target = parse_target(&v)?;
                continue;
            }
            return Err(UsageError(format!(
                "unknown fln iron emit-elf option {:?}",
                arg.to_string_lossy()
            )));
        }
        let Some(out) = out else {
            return Err(UsageError(
                "fln iron emit-elf requires --out <EXE>".to_owned(),
            ));
        };
        return Ok(IronCommand::EmitElf {
            out,
            case_id,
            target,
            json,
        });
    }
    if sub == "emit-c" {
        let mut out: Option<PathBuf> = None;
        let mut case_id = "cegis-28-sumto-10000".to_owned();
        let mut json = false;
        while let Some(arg) = it.next() {
            if arg == "--json" {
                json = true;
                continue;
            }
            if let Some(v) = take_opt("--out", &arg, &mut it)? {
                out = Some(PathBuf::from(v));
                continue;
            }
            if let Some(v) = take_opt("--case", &arg, &mut it)? {
                case_id = v.to_string_lossy().into_owned();
                continue;
            }
            return Err(UsageError(format!(
                "unknown fln iron emit-c option {:?}",
                arg.to_string_lossy()
            )));
        }
        return Ok(IronCommand::EmitC { out, case_id, json });
    }
    if sub == "compile" {
        let mut out: Option<PathBuf> = None;
        let mut backend = IronBackend::Iron;
        let mut target = IronTarget::X86_64Linux;
        let mut json = false;
        let mut inputs: Vec<PathBuf> = Vec::new();
        while let Some(arg) = it.next() {
            if arg == "--json" {
                json = true;
                continue;
            }
            if let Some(v) = take_opt("--out", &arg, &mut it)? {
                out = Some(PathBuf::from(v));
                continue;
            }
            if let Some(v) = take_opt("--target", &arg, &mut it)? {
                target = parse_target(&v)?;
                continue;
            }
            if let Some(v) = take_opt("--backend", &arg, &mut it)? {
                backend = match v.to_str() {
                    Some("iron") => IronBackend::Iron,
                    Some("c") => IronBackend::C,
                    other => {
                        return Err(UsageError(format!(
                            "unsupported --backend `{}`; expected `iron` or `c`",
                            other.unwrap_or("<non-utf8>")
                        )));
                    }
                };
                continue;
            }
            if arg.to_string_lossy().starts_with('-') {
                return Err(UsageError(format!(
                    "unknown fln iron compile option {:?}",
                    arg.to_string_lossy()
                )));
            }
            inputs.push(PathBuf::from(arg));
        }
        let Some(out) = out else {
            return Err(UsageError(
                "fln iron compile requires --out <OUT>".to_owned(),
            ));
        };
        if inputs.len() != 1 {
            return Err(UsageError(
                "fln iron compile requires exactly one <FILE.flbc> input".to_owned(),
            ));
        }
        return Ok(IronCommand::Compile {
            input: inputs.remove(0),
            out,
            backend,
            target,
            json,
        });
    }
    if sub == "run" {
        let mut no_jit = false;
        let mut shadow_check = false;
        let mut json = false;
        let mut inputs: Vec<PathBuf> = Vec::new();
        for arg in it {
            if arg == "--json" {
                json = true;
                continue;
            }
            if arg == "--no-jit" {
                no_jit = true;
                continue;
            }
            if arg == "--shadow-check" {
                shadow_check = true;
                continue;
            }
            if arg.to_string_lossy().starts_with('-') {
                return Err(UsageError(format!(
                    "unknown fln iron run option {:?}",
                    arg.to_string_lossy()
                )));
            }
            inputs.push(PathBuf::from(arg));
        }
        if inputs.len() != 1 {
            return Err(UsageError(
                "fln iron run requires exactly one <FILE.flbc> input".to_owned(),
            ));
        }
        return Ok(IronCommand::Run {
            input: inputs.remove(0),
            no_jit,
            shadow_check,
            json,
        });
    }
    Err(UsageError(format!(
        "unknown fln iron subcommand {:?}; expected `cegis`, `emit-elf`, `emit-c`, `compile`, or `run`",
        sub.to_string_lossy()
    )))
}

pub(crate) fn run_iron(cmd: IronCommand) -> MultiplexerOutput {
    match cmd {
        IronCommand::Help => MultiplexerOutput {
            stdout: IRON_USAGE.to_owned(),
            stderr: String::new(),
            exit_code: 0,
        },
        IronCommand::Cegis { target, json } => {
            let archive = default_cegis_stencil_archive();
            match verify_cegis_stencil_archive(&archive, target) {
                Ok(cards) => {
                    let stdout = if json {
                        format!(
                            "{{\"schema\":\"fln.iron-cegis/1\",\"target\":\"{target:?}\",\"cases_verified\":{},\"cards_emitted\":{},\"verdict\":\"pass\"}}\n",
                            archive.len(),
                            cards.len()
                        )
                    } else {
                        format!(
                            "fln iron cegis PASS: {}/{} S10 CEGIS cases verified for {target:?} ({} RewriteCert cards)\n",
                            cards.len(),
                            archive.len(),
                            cards.len()
                        )
                    };
                    MultiplexerOutput {
                        stdout,
                        stderr: String::new(),
                        exit_code: 0,
                    }
                }
                Err(e) => MultiplexerOutput {
                    stdout: String::new(),
                    stderr: format!("error: CEGIS gate failed: {e}\n"),
                    exit_code: 1,
                },
            }
        }
        IronCommand::EmitElf {
            out,
            case_id,
            target,
            json,
        } => {
            let archive = default_cegis_stencil_archive();
            let Some(entry) = archive.into_iter().find(|e| e.id == case_id) else {
                return MultiplexerOutput {
                    stdout: String::new(),
                    stderr: format!("error: unknown CEGIS case id `{case_id}`\n"),
                    exit_code: 1,
                };
            };
            match emit_static_executable(&entry.program, target, IronBudget::default()) {
                Ok(bytes) => {
                    if let Err(e) = std::fs::write(&out, &bytes) {
                        return MultiplexerOutput {
                            stdout: String::new(),
                            stderr: format!("error: failed to write {}: {e}\n", out.display()),
                            exit_code: 1,
                        };
                    }
                    #[cfg(unix)]
                    if target == IronTarget::X86_64Linux || target == IronTarget::AArch64Linux {
                        use std::os::unix::fs::PermissionsExt;
                        let _ =
                            std::fs::set_permissions(&out, std::fs::Permissions::from_mode(0o755));
                    }
                    let stdout = if json {
                        format!(
                            "{{\"schema\":\"fln.iron-emit-elf/1\",\"case\":{},\"target\":\"{target:?}\",\"out\":{},\"bytes\":{},\"zero_cc\":true}}\n",
                            json_string(&case_id),
                            json_string(&out.display().to_string()),
                            bytes.len()
                        )
                    } else {
                        format!(
                            "emitted zero-cc native binary {} ({} bytes, target={target:?}, case={case_id})\n",
                            out.display(),
                            bytes.len()
                        )
                    };
                    MultiplexerOutput {
                        stdout,
                        stderr: String::new(),
                        exit_code: 0,
                    }
                }
                Err(e) => MultiplexerOutput {
                    stdout: String::new(),
                    stderr: format!("error: emit-elf failed: {e}\n"),
                    exit_code: 1,
                },
            }
        }
        IronCommand::EmitC { out, case_id, json } => {
            let archive = default_cegis_stencil_archive();
            let Some(entry) = archive.into_iter().find(|e| e.id == case_id) else {
                return MultiplexerOutput {
                    stdout: String::new(),
                    stderr: format!("error: unknown CEGIS case id `{case_id}`\n"),
                    exit_code: 1,
                };
            };
            match emit_c_parity_source(&entry.program) {
                Ok(src) => {
                    if let Some(p) = out {
                        if let Err(e) = std::fs::write(&p, &src) {
                            return MultiplexerOutput {
                                stdout: String::new(),
                                stderr: format!("error: failed to write {}: {e}\n", p.display()),
                                exit_code: 1,
                            };
                        }
                        let stdout = if json {
                            format!(
                                "{{\"schema\":\"fln.iron-emit-c/1\",\"case\":{},\"out\":{},\"bytes\":{}}}\n",
                                json_string(&case_id),
                                json_string(&p.display().to_string()),
                                src.len()
                            )
                        } else {
                            format!(
                                "emitted C99 lean.h source {} ({} bytes)\n",
                                p.display(),
                                src.len()
                            )
                        };
                        MultiplexerOutput {
                            stdout,
                            stderr: String::new(),
                            exit_code: 0,
                        }
                    } else {
                        MultiplexerOutput {
                            stdout: src,
                            stderr: String::new(),
                            exit_code: 0,
                        }
                    }
                }
                Err(e) => MultiplexerOutput {
                    stdout: String::new(),
                    stderr: format!("error: emit-c failed: {e}\n"),
                    exit_code: 1,
                },
            }
        }
        IronCommand::Compile {
            input,
            out,
            backend,
            target,
            json,
        } => {
            let bytes = match std::fs::read(&input) {
                Ok(b) => b,
                Err(e) => {
                    return MultiplexerOutput {
                        stdout: String::new(),
                        stderr: format!("error: failed to read {}: {e}\n", input.display()),
                        exit_code: 1,
                    };
                }
            };
            let program = match decode_flbc_bytes(&bytes) {
                Ok(p) => p,
                Err(e) => {
                    return MultiplexerOutput {
                        stdout: String::new(),
                        stderr: format!("error: {e}\n"),
                        exit_code: 1,
                    };
                }
            };
            let t0 = std::time::Instant::now();
            match backend {
                IronBackend::Iron => {
                    match emit_static_executable(&program, target, IronBudget::default()) {
                        Ok(exe_bytes) => {
                            if let Err(e) = std::fs::write(&out, &exe_bytes) {
                                return MultiplexerOutput {
                                    stdout: String::new(),
                                    stderr: format!(
                                        "error: failed to write {}: {e}\n",
                                        out.display()
                                    ),
                                    exit_code: 1,
                                };
                            }
                            #[cfg(unix)]
                            if target == IronTarget::X86_64Linux
                                || target == IronTarget::AArch64Linux
                            {
                                use std::os::unix::fs::PermissionsExt;
                                let _ = std::fs::set_permissions(
                                    &out,
                                    std::fs::Permissions::from_mode(0o755),
                                );
                            }
                            let elapsed_us = t0.elapsed().as_micros();
                            let stdout = if json {
                                format!(
                                    "{{\"schema\":\"fln.iron-compile/1\",\"backend\":\"iron\",\"target\":\"{target:?}\",\"input\":{},\"out\":{},\"input_flbc_bytes\":{},\"output_bytes\":{},\"zero_cc\":true,\"compile_us\":{}}}\n",
                                    json_string(&input.display().to_string()),
                                    json_string(&out.display().to_string()),
                                    bytes.len(),
                                    exe_bytes.len(),
                                    elapsed_us,
                                )
                            } else {
                                format!(
                                    "compiled {} ({}B FLBC) -> {} ({}B zero-cc {target:?} native exe in {} us)\n",
                                    input.display(),
                                    bytes.len(),
                                    out.display(),
                                    exe_bytes.len(),
                                    elapsed_us,
                                )
                            };
                            MultiplexerOutput {
                                stdout,
                                stderr: String::new(),
                                exit_code: 0,
                            }
                        }
                        Err(e) => MultiplexerOutput {
                            stdout: String::new(),
                            stderr: format!("error: iron compile failed: {e}\n"),
                            exit_code: 1,
                        },
                    }
                }
                IronBackend::C => match emit_c_parity_source(&program) {
                    Ok(c_src) => {
                        if let Err(e) = std::fs::write(&out, &c_src) {
                            return MultiplexerOutput {
                                stdout: String::new(),
                                stderr: format!("error: failed to write {}: {e}\n", out.display()),
                                exit_code: 1,
                            };
                        }
                        let elapsed_us = t0.elapsed().as_micros();
                        let stdout = if json {
                            format!(
                                "{{\"schema\":\"fln.iron-compile/1\",\"backend\":\"c\",\"input\":{},\"out\":{},\"input_flbc_bytes\":{},\"output_bytes\":{},\"compile_us\":{}}}\n",
                                json_string(&input.display().to_string()),
                                json_string(&out.display().to_string()),
                                bytes.len(),
                                c_src.len(),
                                elapsed_us,
                            )
                        } else {
                            format!(
                                "compiled {} ({}B FLBC) -> {} ({}B C99 lean.h source in {} us)\n",
                                input.display(),
                                bytes.len(),
                                out.display(),
                                c_src.len(),
                                elapsed_us,
                            )
                        };
                        MultiplexerOutput {
                            stdout,
                            stderr: String::new(),
                            exit_code: 0,
                        }
                    }
                    Err(e) => MultiplexerOutput {
                        stdout: String::new(),
                        stderr: format!("error: c compile failed: {e}\n"),
                        exit_code: 1,
                    },
                },
            }
        }
        IronCommand::Run {
            input,
            no_jit,
            shadow_check,
            json,
        } => {
            let bytes = match std::fs::read(&input) {
                Ok(b) => b,
                Err(e) => {
                    return MultiplexerOutput {
                        stdout: String::new(),
                        stderr: format!("error: failed to read {}: {e}\n", input.display()),
                        exit_code: 1,
                    };
                }
            };
            let program = match decode_flbc_bytes(&bytes) {
                Ok(p) => p,
                Err(e) => {
                    return MultiplexerOutput {
                        stdout: String::new(),
                        stderr: format!("error: {e}\n"),
                        exit_code: 1,
                    };
                }
            };

            let run_golem = || -> Result<(u64, u128), String> {
                let t0 = std::time::Instant::now();
                let limits = fln::VmExecutionLimits {
                    max_steps: 500_000_000,
                    ..Default::default()
                };
                match fln::execute_golem_with_options(&program, &fln::KVMap::new(), limits) {
                    fln::Outcome::Complete(fln::VmExit::Returned(ret)) => {
                        if ret.value.is_scalar() {
                            Ok((ret.value.unbox() as u64, t0.elapsed().as_micros()))
                        } else {
                            Err("Golem returned non-scalar value".to_owned())
                        }
                    }
                    other => Err(format!("Golem execution did not return scalar: {other:?}")),
                }
            };

            let mut tier = "golem-flbc";
            let mut jit_compile_us = 0u128;
            let exec_us;
            let mut fallback_reason: Option<String> = None;
            let value: u64;

            if no_jit {
                fallback_reason = Some("disabled by --no-jit".to_owned());
                match run_golem() {
                    Ok((v, us)) => {
                        value = v;
                        exec_us = us;
                    }
                    Err(e) => {
                        return MultiplexerOutput {
                            stdout: String::new(),
                            stderr: format!("error: {e}\n"),
                            exit_code: 1,
                        };
                    }
                }
            } else {
                let t_comp = std::time::Instant::now();
                match compile_flbc_stencils(
                    &program,
                    IronTarget::X86_64Linux,
                    IronBudget::default(),
                ) {
                    Ok(img) => {
                        jit_compile_us = t_comp.elapsed().as_micros();
                        let t_exec = std::time::Instant::now();
                        match execute_wx_entry_nat(&img) {
                            Ok(v) => {
                                exec_us = t_exec.elapsed().as_micros();
                                if shadow_check {
                                    match run_golem() {
                                        Ok((gv, _)) if gv == v => {
                                            tier = "iron-jit-wx-shadow-verified";
                                            value = v;
                                        }
                                        Ok((gv, _)) => {
                                            return MultiplexerOutput {
                                                stdout: String::new(),
                                                stderr: format!(
                                                    "error: Iron-JIT/Golem shadow divergence: jit={v} != golem={gv}; auto-demoted\n"
                                                ),
                                                exit_code: 1,
                                            };
                                        }
                                        Err(e) => {
                                            return MultiplexerOutput {
                                                stdout: String::new(),
                                                stderr: format!(
                                                    "error: shadow Golem failed: {e}\n"
                                                ),
                                                exit_code: 1,
                                            };
                                        }
                                    }
                                } else {
                                    tier = "iron-jit-wx";
                                    value = v;
                                }
                            }
                            Err(e) => {
                                fallback_reason = Some(format!("iron-jit deopt: {e}"));
                                match run_golem() {
                                    Ok((v, us)) => {
                                        value = v;
                                        exec_us = us;
                                    }
                                    Err(ge) => {
                                        return MultiplexerOutput {
                                            stdout: String::new(),
                                            stderr: format!("error: {ge}\n"),
                                            exit_code: 1,
                                        };
                                    }
                                }
                            }
                        }
                    }
                    Err(e) => {
                        fallback_reason = Some(format!("iron-jit compile fallback: {e}"));
                        match run_golem() {
                            Ok((v, us)) => {
                                value = v;
                                exec_us = us;
                            }
                            Err(ge) => {
                                return MultiplexerOutput {
                                    stdout: String::new(),
                                    stderr: format!("error: {ge}\n"),
                                    exit_code: 1,
                                };
                            }
                        }
                    }
                }
            }

            let fb_json = match &fallback_reason {
                Some(r) => json_string(r),
                None => "null".to_owned(),
            };
            let stdout = if json {
                format!(
                    "{{\"schema\":\"fln.iron-run/1\",\"tier\":{},\"value\":{},\"jit_compile_us\":{},\"exec_us\":{},\"shadow_checked\":{},\"fallback_reason\":{}}}\n",
                    json_string(tier),
                    value,
                    jit_compile_us,
                    exec_us,
                    shadow_check,
                    fb_json,
                )
            } else {
                format!("{value}\n")
            };
            MultiplexerOutput {
                stdout,
                stderr: String::new(),
                exit_code: 0,
            }
        }
    }
}
