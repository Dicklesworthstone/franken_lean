#![forbid(unsafe_code)]

#[path = "../compare_challenge.rs"]
mod compare_challenge;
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
        [first, ..] if first.to_str() == Some("serve-lsp") => fln_cli::MultiplexerOutput {
            stdout: String::new(),
            stderr: "fln: serve-lsp does not accept arguments\n".to_owned(),
            exit_code: 2,
        },
        _ => module_check::dispatch(arguments),
    };
    support::write_output(output)
}
