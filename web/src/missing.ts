import { copy, icon, title } from "./parts";

export const missing = () => `
<section class="page-head missing"><div class="wrap"><p class="kick">404 · inconclusive</p><h1 class="d2">${title("No page *at this address*.")}</h1>
<p class="lede">${copy("The link may be old, or the address mistyped. Everything on this site lives on three pages.")}</p>
<div class="cta"><a class="btn go" href="/">Overview${icon("right")}</a><a class="btn" href="/start/">Get started</a><a class="btn ghost" href="/status/">Status</a></div></div></section>`;
