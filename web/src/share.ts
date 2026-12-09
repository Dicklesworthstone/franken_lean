/**
 * Renders the link-preview card, media/share/home.jpg (1200×630), from the same data as the site.
 * The square field on the right is the standard-library run: one square per module, brightness
 * by declaration count. Run with `bun run share` after the numbers change.
 */
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { homedir } from "node:os";
import { join, resolve } from "node:path";
import { chromium } from "playwright-core";
import { mapData, n, pin, stdlib } from "./data";

const root = resolve(import.meta.dir, "..");
const font = (pkg: string, file: string) =>
  `data:font/woff2;base64,${readFileSync(join(root, "node_modules/@fontsource-variable", pkg, "files", `${file}.woff2`)).toString("base64")}`;

const rows = mapData.stdlib as [number, string, number, number, number][];
const cells = rows
  .map(([, , decls, verdict]) => {
    const colour = mapData.verdicts[verdict] === "accepted" ? "74 222 128" : "251 191 36";
    const alpha = (0.28 + 0.72 * Math.min(1, Math.log10(decls + 1) / 2.6)).toFixed(2);
    return `<i style="background:rgb(${colour} / ${alpha})"></i>`;
  })
  .join("");

const html = `<!doctype html><html><head><meta charset="utf-8"><style>
@font-face{font-family:Inter;src:url(${font("inter", "inter-latin-opsz-normal")}) format("woff2");font-weight:100 900}
@font-face{font-family:Mono;src:url(${font("jetbrains-mono", "jetbrains-mono-latin-wght-normal")}) format("woff2");font-weight:100 800}
*{box-sizing:border-box;margin:0}
body{width:1200px;height:630px;overflow:hidden;background:#06060d;color:#ecebf6;font-family:Inter;position:relative}
.lat{position:absolute;inset:0;background-image:linear-gradient(rgb(200 190 255/.06) 1px,transparent 1px),linear-gradient(90deg,rgb(200 190 255/.06) 1px,transparent 1px);background-size:60px 60px;mask-image:radial-gradient(ellipse 75% 80% at 30% 30%,#000 20%,transparent 80%)}
.glow{position:absolute;inset:0;background:radial-gradient(45% 60% at 80% 50%,rgb(129 140 248/.2),transparent 70%),radial-gradient(40% 55% at 10% 10%,rgb(167 139 250/.2),transparent 70%)}
.copy{position:absolute;left:72px;top:64px;width:620px}
.brand{display:flex;align-items:center;gap:16px;font-weight:800;font-size:30px;letter-spacing:-.03em}
.brand svg{width:52px;height:52px}
h1{margin-top:58px;font-size:76px;line-height:.98;letter-spacing:-.05em;font-weight:800;color:#fff}
h1 em{font-style:normal;background:linear-gradient(96deg,#e9d5ff,#c4b5fd 30%,#a78bfa 60%,#818cf8);-webkit-background-clip:text;color:transparent}
p{margin-top:30px;font-size:25px;line-height:1.45;color:#c9c7de}
p b{color:#fff;font-weight:700}
.foot{position:absolute;left:72px;bottom:54px;display:flex;gap:28px;font:500 17px Mono;letter-spacing:.08em;text-transform:uppercase;color:#a09eba}
.foot span:first-child{color:#c4b5fd}
.field{position:absolute;right:64px;top:64px;width:400px;height:502px;padding:16px;border:1.5px solid rgb(200 190 255/.18);border-radius:22px;background:rgb(14 13 27/.85);display:grid;grid-template-columns:repeat(45,1fr);gap:2px;align-content:start}
.field i{aspect-ratio:1;border-radius:1px}
.cap{position:absolute;right:64px;top:578px;width:400px;font:500 13px Mono;letter-spacing:.06em;color:#85839f;text-align:right}
</style></head><body><div class="lat"></div><div class="glow"></div>
<div class="copy"><div class="brand"><svg viewBox="0 0 40 40"><path d="M13 2.5v5M20 2.5v5M27 2.5v5M10 5h20" fill="none" stroke="#c4b5fd" stroke-width="1.6" stroke-linecap="round" opacity=".7"/><rect x="5" y="5" width="30" height="30" rx="8" fill="rgb(167 139 250/.12)" stroke="#a78bfa" stroke-width="2"/><rect x="1" y="16.5" width="4" height="7" rx="1.5" fill="#a78bfa"/><rect x="35" y="16.5" width="4" height="7" rx="1.5" fill="#a78bfa"/><path d="M15 12.5v15" stroke="#fff" stroke-width="3" stroke-linecap="round"/><path d="M15 20h12" stroke="#4ade80" stroke-width="3" stroke-linecap="round"/></svg>FrankenLean</div>
<h1>Lean 4, rebuilt from <em>the kernel up.</em></h1>
<p><b>${n(stdlib.declarations)}</b> standard-library declarations re-checked by two independent checkers written in Rust. <b>${stdlib.failed === 0 ? "None" : n(stdlib.failed)}</b> failed.</p></div>
<div class="foot"><span>frankenlean.com</span><span>Pre-release</span><span>Lean ${pin.reference}</span></div>
<div class="field">${cells}</div><div class="cap">${n(rows.length)} modules · one square each</div>
</body></html>`;

const browser = await chromium.launch({
  executablePath: process.env.CHROME ?? join(homedir(), ".cache/ms-playwright/chromium-1255/chrome-linux64/chrome"),
});
try {
  const page = await browser.newPage({ viewport: { width: 1200, height: 630 }, deviceScaleFactor: 1 });
  await page.setContent(html, { waitUntil: "load" });
  await page.evaluate(() => document.fonts.ready);
  const jpeg = await page.screenshot({ type: "jpeg", quality: 90 });
  mkdirSync(join(root, "media/share"), { recursive: true });
  writeFileSync(join(root, "media/share/home.jpg"), jpeg);
  console.log(`Wrote media/share/home.jpg (${(jpeg.length / 1024).toFixed(0)} KB)`);
} finally {
  await browser.close();
}
