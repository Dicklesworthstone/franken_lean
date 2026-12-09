/**
 * Screenshots every page at desktop and phone widths against a running `bun run serve`, and
 * reports what a person would notice first: console errors, failed requests, sideways scroll,
 * and controls too small to tap. Images go to SHOTS (default .shots/, which git ignores).
 *
 *   bun run serve &   bun run shots [url]
 */
import { mkdirSync } from "node:fs";
import { homedir } from "node:os";
import { join, resolve } from "node:path";
import { chromium } from "playwright-core";

const base = (process.argv[2] ?? "http://127.0.0.1:9378").replace(/\/$/, "");
const dir = resolve(process.env.SHOTS ?? join(import.meta.dir, "..", ".shots"));
mkdirSync(dir, { recursive: true });
const PAGES = ["/", "/start/", "/status/", "/nope/"];
const VIEWS = [
  { name: "desktop", width: 1440, height: 900, mobile: false },
  { name: "phone", width: 390, height: 844, mobile: true },
];

const browser = await chromium.launch({
  executablePath: process.env.CHROME ?? join(homedir(), ".cache/ms-playwright/chromium-1255/chrome-linux64/chrome"),
});
let problems = 0;
try {
  for (const view of VIEWS) {
    const context = await browser.newContext({
      viewport: { width: view.width, height: view.height },
      deviceScaleFactor: view.mobile ? 2 : 1,
      isMobile: view.mobile,
      hasTouch: view.mobile,
    });
    for (const path of PAGES) {
      const page = await context.newPage();
      const notes: string[] = [];
      // The 404 page is meant to answer 404, and the browser logs that as an error.
      page.on("console", (m) => m.type() === "error" && !(path === "/nope/" && m.text().includes("404")) && notes.push(`console: ${m.text()}`));
      page.on("pageerror", (e) => notes.push(`error: ${e.message}`));
      page.on("requestfailed", (r) => notes.push(`request failed: ${r.url()} ${r.failure()?.errorText}`));
      page.on("response", (r) => r.status() >= 400 && !r.url().endsWith("/nope/") && notes.push(`HTTP ${r.status()}: ${r.url()}`));
      await page.goto(base + path, { waitUntil: "networkidle" });
      // Scroll through once so every figure mounts and every entrance runs.
      await page.evaluate(async () => {
        for (let y = 0; y < document.body.scrollHeight; y += innerHeight * 0.6) {
          scrollTo(0, y);
          await new Promise((r) => setTimeout(r, 140));
        }
        scrollTo(0, 0);
        await new Promise((r) => setTimeout(r, 400));
      });
      await page.waitForTimeout(view.mobile ? 4500 : 5500);
      const report = await page.evaluate(() => {
        // A phone widens its layout viewport to fit the widest element, so measure against the
        // device width, and name the deepest elements that stick out: their ancestors only follow.
        const limit = screen.width;
        const wide = document.documentElement.scrollWidth - limit;
        const out = [...document.querySelectorAll("body *")].filter((el) => {
          if (el.closest("svg") && el.tagName.toLowerCase() !== "svg") return false;
          let clipped = false;
          for (let p = el.parentElement; p && !clipped; p = p.parentElement)
            clipped = /auto|scroll|hidden|clip/.test(getComputedStyle(p).overflowX) && p.getBoundingClientRect().right <= limit + 1;
          return !clipped && el.getBoundingClientRect().right > limit + 1;
        });
        const offenders = wide > 0
          ? out
              .filter((el) => !out.some((other) => other !== el && el.contains(other)))
              .slice(0, 6)
              .map((el) => `${el.tagName.toLowerCase()}.${[...el.classList].join(".")} (${Math.round(el.getBoundingClientRect().width)}px)`)
          : [];
        const small = innerWidth < 600
          ? [...document.querySelectorAll<HTMLElement>("a, button, summary")]
              .filter((el) => {
                const box = el.getBoundingClientRect();
                // A link inside running text may be as tall as the line (WCAG 2.5.8 exempts it);
                // one set apart still needs 24px; controls are held to 40px.
                const inText = /inline/.test(getComputedStyle(el).display) && el.closest("p, li, td, dd, figcaption");
                const floor = inText ? (el.closest("p.r-meta, figcaption") ? 24 : 0) : 40;
                return box.width > 0 && (box.height < floor || box.width < Math.min(floor, 40));
              })
              .slice(0, 8)
              .map((el) => `${el.tagName.toLowerCase()} "${(el.textContent ?? "").trim().slice(0, 30)}" ${Math.round(el.getBoundingClientRect().width)}×${Math.round(el.getBoundingClientRect().height)}`)
          : [];
        const figures = [...document.querySelectorAll<HTMLElement>("[data-fig]")]
          .filter((el) => !("ready" in el.dataset))
          .map((el) => el.dataset.fig);
        return { wide, offenders, small, figures };
      });
      if (report.wide > 0) notes.push(`scrolls sideways by ${report.wide}px: ${report.offenders.join(", ")}`);
      if (report.small.length) notes.push(`small tap targets: ${report.small.join("; ")}`);
      if (report.figures.length) notes.push(`figures that never started: ${report.figures.join(", ")}`);
      const file = join(dir, `${view.name}${path === "/" ? "-home" : path.replace(/\//g, "-").replace(/-$/, "")}.png`);
      await page.screenshot({ path: file, fullPage: true });
      console.log(`${notes.length ? "!" : "✓"} ${view.name} ${path} → ${file}${notes.map((n) => `\n    ${n}`).join("")}`);
      problems += notes.length;
      await page.close();
    }
    await context.close();
  }
} finally {
  await browser.close();
}
if (problems) process.exitCode = 1;
