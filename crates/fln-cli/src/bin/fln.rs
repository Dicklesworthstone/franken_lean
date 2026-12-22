#![forbid(unsafe_code)]

#[path = "../module_check.rs"]
mod module_check;
mod support;

fn main() -> std::process::ExitCode {
    // A refused allocation unwinds to the frontier's per-module guard instead of
    // aborting the process (fln-frontier-oom-abort-w9dx).
    fln::install_host_allocation_failure_hook();
    fln_cli::install_json_execution_panic_hook();
    let arguments = std::env::args_os().skip(1).collect::<Vec<_>>();
    let output = match arguments.as_slice() {
        [argument] if argument.to_str() == Some("serve-lsp") => support::serve_lsp(),
        [first, flag, path]
            if first.to_str() == Some("serve-lsp") && flag.to_str() == Some("--record-session") =>
        {
            fln_cli::serve_lsp_with_record(Some(std::path::PathBuf::from(path)))
        }
        [first, flag]
            if first.to_str() == Some("serve-lsp")
                && flag.to_str().is_some_and(|s| {
                    s.starts_with("--record-session=") && s.len() > "--record-session=".len()
                }) =>
        {
            let path = flag
                .to_str()
                .and_then(|s| s.strip_prefix("--record-session="))
                .expect("checked prefix");
            fln_cli::serve_lsp_with_record(Some(std::path::PathBuf::from(path)))
        }
        [first, ..] if first.to_str() == Some("serve-lsp") => fln_cli::MultiplexerOutput {
            stdout: String::new(),
            stderr: "fln: serve-lsp does not accept arguments\n".to_owned(),
            exit_code: 2,
        },
        _ => {
            if matches!(
                arguments.first().and_then(|arg| arg.to_str()),
                Some("check-source" | "run")
            ) {
                fln_cli::enable_cli_process_exit_fast_drop();
            }
            module_check::dispatch(arguments)
        }
    };
    support::write_output(output)
}
