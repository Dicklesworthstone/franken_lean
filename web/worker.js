export default {
  fetch(request, env) {
    const url = new URL(request.url);
    if (url.hostname === "www.frankenlean.com") {
      url.hostname = "frankenlean.com";
      return Response.redirect(url.href, 308);
    }
    return env.ASSETS.fetch(request);
  },
};
