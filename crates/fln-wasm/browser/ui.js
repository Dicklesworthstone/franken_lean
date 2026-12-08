const fileInput = document.getElementById("artifact");
const statusLine = document.getElementById("status");
const report = document.getElementById("report");
const stop = document.getElementById("stop");
const run = document.getElementById("run");
const download = document.getElementById("download");
let active;
let downloadUrl;
function finish(message, json = "") {
    if (active) {
        active.worker?.terminate();
        clearTimeout(active.timer);
        active = undefined;
    }
    if (downloadUrl) URL.revokeObjectURL(downloadUrl);
    downloadUrl = undefined;
    download.hidden = !json;
    download.removeAttribute("href");
    if (json) {
        downloadUrl = URL.createObjectURL(new Blob([json], { type: "application/json" }));
        download.href = downloadUrl;
    }
    statusLine.textContent = message;
    report.textContent = json;
    stop.disabled = true;
    run.disabled = !fileInput.files.length;
}
async function checkedAsset(id, expected) {
    const data = Uint8Array.from(atob(document.getElementById(id).textContent.trim()), c => c.charCodeAt(0));
    const hash = new Uint8Array(await crypto.subtle.digest("SHA-256", data));
    const hex = Array.from(hash, x => x.toString(16).padStart(2, "0")).join("");
    if (hex !== expected) throw new Error("Package integrity check failed for " + id + ".");
    return data;
}
async function start(file) {
    finish("Checking package and input…");
    if (!file) return;
    if (file.size > 64 * 1024 * 1024) {
        finish("Inconclusive. Input exceeds the 64 MiB browser budget.");
        return;
    }
    const state = {};
    active = state;
    stop.disabled = false;
    run.disabled = true;
    state.timer = setTimeout(() => {
        if (active === state) finish("Inconclusive. Verification timed out.");
    }, 120000);
    try {
        const [core, script] = await Promise.all([
            checkedAsset("core", "__CORE_SHA256__"),
            checkedAsset("worker", "__WORKER_SHA256__"),
        ]);
        if (active !== state) return;
        const url = URL.createObjectURL(new Blob([script], { type: "text/javascript" }));
        try { state.worker = new Worker(url); } finally { URL.revokeObjectURL(url); }
        state.worker.onerror = () => {
            if (active === state) finish("Inconclusive. Verifier worker stopped.");
        };
        state.worker.onmessage = ({ data }) => {
            if (active !== state) return;
            if (typeof data.report !== "string") {
                finish("Inconclusive. " + (data.error || "Verifier returned no report."));
                return;
            }
            try {
                const result = JSON.parse(data.report);
                finish("Independent checker verdict: " + result.status, data.report);
            } catch {
                finish("Inconclusive. Verifier returned an unreadable report.");
            }
        };
        const mode = file.name.toLowerCase().endsWith(".olean") ? "--olean" : "--flnpack";
        statusLine.textContent = "Verifying " + file.name + "…";
        state.worker.postMessage({ core, file, mode }, [core.buffer]);
    } catch (error) {
        if (active === state) finish("Inconclusive. " + error.message);
    }
}
fileInput.onchange = () => finish(fileInput.files.length ? "Ready to verify." : "Select an artifact.");
run.onclick = () => start(fileInput.files[0]);
stop.onclick = () => finish("Inconclusive. Verification cancelled.");
