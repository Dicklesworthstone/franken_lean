/** The home page's behaviour: entrances, the chapter marker, and figures that start as they come near. */

// The bundle parsed and runs: entrances may wait for it (the page's watchdog checks this class),
// and the controls show (home.css). If it started so late that the watchdog already removed `js`,
// the controls still come back, while content that has been showing stays put rather than
// fading in again.
document.documentElement.classList.add("live");

const figures: Record<string, () => Promise<{ default: (root: HTMLElement) => void }>> = {
  race: () => import("../figures/race"),
  playground: () => import("../figures/playground"),
  judge: () => import("../figures/judge"),
  field: () => import("../figures/field"),
  council: () => import("../figures/council"),
};

async function mount(el: HTMLElement) {
  const load = figures[el.dataset.fig!];
  // Most figures are plain HTML and have nothing to start.
  if (!load) {
    el.dataset.ready = "";
    return;
  }
  try {
    (await load()).default(el);
    el.dataset.ready = "";
  } catch (error) {
    console.error(`Figure ${el.dataset.fig} did not start`, error);
    const note = document.createElement("p");
    note.className = "noscript";
    note.textContent = "This figure did not load. Reloading the page usually brings it back.";
    el.append(note);
  }
}

const near = new IntersectionObserver(
  (entries) => {
    for (const e of entries) {
      if (!e.isIntersecting) continue;
      near.unobserve(e.target);
      void mount(e.target as HTMLElement);
    }
  },
  { rootMargin: "700px 0px" },
);
for (const el of document.querySelectorAll<HTMLElement>("[data-fig]")) near.observe(el);

const shown = new IntersectionObserver(
  (entries) => {
    for (const e of entries) {
      if (!e.isIntersecting) continue;
      shown.unobserve(e.target);
      e.target.classList.add("seen");
    }
  },
  { rootMargin: "0px 0px -6% 0px", threshold: 0.02 },
);
for (const el of document.querySelectorAll(".reveal")) shown.observe(el);

// Marks the chapter being read in the header.
const spies = [...document.querySelectorAll<HTMLElement>("[data-spy]")];
const chapters = [...document.querySelectorAll<HTMLElement>("[data-chapter]")];
let current = "";
let queued = 0;
const spy = () => {
  queued = 0;
  const line = innerHeight * 0.42;
  const hit = chapters.find((c) => {
    const box = c.getBoundingClientRect();
    return box.top <= line && box.bottom > line;
  });
  const id = hit?.dataset.chapter ?? "";
  if (id === current) return;
  current = id;
  for (const a of spies) {
    if (a.dataset.spy === id) a.setAttribute("aria-current", "true");
    else a.removeAttribute("aria-current");
  }
};
addEventListener("scroll", () => (queued ||= requestAnimationFrame(spy)), { passive: true });
spy();
