/**
 * The hero's race: each landmark's two recorded wall-clock times, replayed on one shared clock so
 * the longest run takes a few seconds. Every bar's final length is in the markup already; this only
 * animates the way there, and shows each time as its run finishes.
 */
import { calm } from "./seg";

const DURATION = 6500;

const hms = (s: number) => {
  const h = Math.floor(s / 3600);
  const m = Math.floor((s % 3600) / 60);
  const sec = Math.floor(s % 60);
  return h ? `${h}h ${String(m).padStart(2, "0")}m ${String(sec).padStart(2, "0")}s` : `${m}m ${String(sec).padStart(2, "0")}s`;
};

export default function race(root: HTMLElement) {
  const rows = [...root.querySelectorAll<HTMLElement>(".race-rows li")].map((li) => ({
    li,
    stock: Number(li.dataset.stock),
    fln: Number(li.dataset.fln),
    bars: {
      stock: li.querySelector<HTMLElement>(".lane.stock i")!,
      fln: li.querySelector<HTMLElement>(".lane.fln i")!,
    },
  }));
  const clock = root.querySelector<HTMLElement>("[data-clock]")!;
  const final = clock.textContent ?? "";
  const longest = Math.max(...rows.map((r) => r.stock));
  let frame = 0;

  function paint(t: number) {
    for (const r of rows) {
      r.bars.stock.style.transform = `scaleX(${Math.min(1, t / r.stock)})`;
      r.bars.fln.style.transform = `scaleX(${Math.min(1, t / r.fln)})`;
      r.li.classList.toggle("fln-done", t >= r.fln);
      r.li.classList.toggle("stock-done", t >= r.stock);
    }
    clock.textContent = t >= longest ? final : hms(t);
  }

  function play() {
    cancelAnimationFrame(frame);
    root.classList.add("racing");
    if (calm()) {
      paint(longest);
      return;
    }
    let start = 0;
    const step = (now: number) => {
      start ||= now;
      const p = Math.min(1, (now - start) / DURATION);
      paint(p * longest);
      if (p < 1) frame = requestAnimationFrame(step);
    };
    paint(0);
    frame = requestAnimationFrame(step);
  }

  root.querySelector("[data-replay]")!.addEventListener("click", play);
  // A short pause first, so the race starts after the page has settled.
  setTimeout(play, 350);
}
