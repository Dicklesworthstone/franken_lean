"""Package the WASI independent checker as a single offline browser page."""

import argparse
import base64
import hashlib
from pathlib import Path


def b64(data):
    return base64.b64encode(data).decode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasm", type=Path, help="built wasm32-wasip1 fln-wasm-judge")
    parser.add_argument("html", type=Path, help="output HTML package")
    args = parser.parse_args()
    core = args.wasm.read_bytes()
    if not core.startswith(b"\x00asm\x01\x00\x00\x00"):
        parser.error("expected a WebAssembly v1 module")
    directory = Path(__file__).resolve().parent
    worker = (directory / "worker.js").read_bytes()
    script = (directory / "ui.js").read_text(encoding="utf-8")
    script = script.replace("__CORE_SHA256__", hashlib.sha256(core).hexdigest())
    script = script.replace("__WORKER_SHA256__", hashlib.sha256(worker).hexdigest())
    html = (directory / "template.html").read_text(encoding="utf-8")
    html = html.replace("__SCRIPT_HASH__", b64(hashlib.sha256(script.encode()).digest()))
    html = html.replace("__SCRIPT__", script)
    html = html.replace("__CORE_B64__", b64(core)).replace("__WORKER_B64__", b64(worker))
    package = html.encode("utf-8")
    args.html.write_bytes(package)
    print(f"{hashlib.sha256(package).hexdigest()}  {args.html}")


if __name__ == "__main__":
    main()
