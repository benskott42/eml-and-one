// The exact engine (decimal.js) runs in exact.worker. The screen loads it only
// for the fallback: no Worker, or a worker that failed. Once loaded it is kept,
// and a delivery runs synchronously as before.
export type ExactEngine = typeof import("@/lib/eml/exact");

const ENGINE_KEY = "eml-engine";
let engineStored: "point" | "ball" = "point";
let engineLoaded = false;
const engineListeners = new Set<() => void>();

/**
 * The exact engine the screen asks for, a per-viewer setting kept in localStorage.
 * Today's point engine is the default; the ball engine (docs/design/ball-engine.md)
 * is the "ball engine" switch beside the mode buttons. `?engine=ball` and
 * `?engine=point` in the URL set it too.
 */
export function exactEngineName(): "point" | "ball" {
  if (typeof window === "undefined") return "point";
  if (!engineLoaded) {
    engineLoaded = true;
    try {
      const asked = new URLSearchParams(window.location.search).get("engine");
      if (asked === "ball" || asked === "point") window.localStorage.setItem(ENGINE_KEY, asked);
      engineStored = window.localStorage.getItem(ENGINE_KEY) === "ball" ? "ball" : "point";
    } catch {
      engineStored = "point";
    }
  }
  return engineStored;
}

export function subscribeExactEngine(listener: () => void) {
  engineListeners.add(listener);
  const onStorage = (event: StorageEvent) => {
    if (event.key !== ENGINE_KEY) return;
    engineStored = event.newValue === "ball" ? "ball" : "point";
    engineLoaded = true;
    listener();
  };
  if (typeof window !== "undefined") window.addEventListener("storage", onStorage);
  return () => {
    engineListeners.delete(listener);
    if (typeof window !== "undefined") window.removeEventListener("storage", onStorage);
  };
}

export function writeExactEngine(next: "point" | "ball") {
  engineStored = next;
  engineLoaded = true;
  try {
    window.localStorage.setItem(ENGINE_KEY, next);
  } catch {
    /* private mode and blocked storage still switch for this visit */
  }
  for (const listener of engineListeners) listener();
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
