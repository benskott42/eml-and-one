// The exact engine (decimal.js) runs in exact.worker. The screen loads it only
// for the fallback: no Worker, or a worker that failed. Once loaded it is kept,
// and a delivery runs synchronously as before.
export type ExactEngine = typeof import("@/lib/eml/exact");

/**
 * The exact engine the screen asks for. Today's point engine stays the default; the
 * ball engine (docs/design/ball-engine.md) is chosen with `?engine=ball` in the URL,
 * which is remembered in localStorage (`?engine=point` clears it).
 */
export function exactEngineName(): "point" | "ball" {
  if (typeof window === "undefined") return "point";
  try {
    const asked = new URLSearchParams(window.location.search).get("engine");
    if (asked === "ball" || asked === "point") window.localStorage.setItem("eml-engine", asked);
    return window.localStorage.getItem("eml-engine") === "ball" ? "ball" : "point";
  } catch {
    return "point";
  }
}
let exactEngine: ExactEngine | null = null;
let exactEngineLoad: Promise<ExactEngine> | null = null;

export function loadExactEngine(): Promise<ExactEngine> {
  exactEngineLoad ??= import("@/lib/eml/exact").then(
    (engine) => {
      exactEngine = engine;
      return engine;
    },
    (err: unknown) => {
      // A failed chunk fetch is retried on the next delivery.
      exactEngineLoad = null;
      throw err;
    },
  );
  return exactEngineLoad;
}

/** The engine once loadExactEngine has resolved, else null. */
export function loadedExactEngine(): ExactEngine | null {
  return exactEngine;
}
