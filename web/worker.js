// The in-browser engine shares one WebAssembly.Memory across Web Workers, which a browser allows
// only in a cross-origin-isolated page. Every response carries the isolation headers; the
// resource policy keeps the share images and assets embeddable elsewhere.
const ISOLATION = {
  "Cross-Origin-Opener-Policy": "same-origin",
  "Cross-Origin-Embedder-Policy": "require-corp",
  "Cross-Origin-Resource-Policy": "cross-origin",
};

export default {
  async fetch(request, env) {
    const url = new URL(request.url);
    if (url.hostname === "www.frankenlean.com") {
      url.hostname = "frankenlean.com";
      return Response.redirect(url.href, 308);
    }
    const asset = await env.ASSETS.fetch(request);
    const response = new Response(asset.body, asset);
    for (const [name, value] of Object.entries(ISOLATION)) response.headers.set(name, value);
    return response;
  },
};
