/** Wires a segmented control: one pressed button at a time, and a callback with its value. */
export function wireSeg(root: HTMLElement, name: string, on: (value: string) => void) {
  const group = root.querySelector<HTMLElement>(`[data-seg="${name}"]`);
  if (!group) throw new Error(`No control named ${name}`);
  const buttons = [...group.querySelectorAll<HTMLButtonElement>("button")];
  for (const b of buttons)
    b.addEventListener("click", () => {
      for (const other of buttons) other.setAttribute("aria-pressed", String(other === b));
      on(b.dataset.v!);
    });
  return buttons.find((b) => b.getAttribute("aria-pressed") === "true")?.dataset.v ?? buttons[0]!.dataset.v!;
}

export const calm = () => matchMedia("(prefers-reduced-motion: reduce)").matches;
