// The exact engine (decimal.js) runs in exact.worker. The screen loads it only
// for the fallback: no Worker, or a worker that failed. Once loaded it is kept,
// and a delivery runs synchronously as before.
export type ExactEngine = typeof import("@/lib/eml/exact");

const ENGINE_KEY = "eml-engine";
let engineKeyCleared = false;

/** Drop a sticky engine choice left by an older build. The query string is not read. */
function clearLegacyEngineKey() {
  if (typeof window === "undefined" || engineKeyCleared) return;
  engineKeyCleared = true;
  try {
    window.localStorage.removeItem(ENGINE_KEY);
  } catch {
    /* private mode */
  }
}

clearLegacyEngineKey();

/** The screen's exact engine. A `?engine=` query does not change it. */
export function exactEngineName(): "ball" {
  clearLegacyEngineKey();
  return "ball";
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
