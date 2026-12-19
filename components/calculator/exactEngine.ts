import { maskBoundDigits } from "@/lib/eml/exact-parts";
import { type Node, evaluateReport } from "@/lib/eml/node";
// The ball engine runs in exact.worker. The screen loads it only for the
// fallback: no Worker, or a worker that failed. Once loaded it is kept,
// and a delivery runs synchronously as before. The chunk is the ball engine
// and the shared report helpers, not the point engine.
export type ExactEngine = {
  ballExactReport: typeof import("@/lib/eml/ball-report").ballExactReport;
  exactPayload: typeof import("@/lib/eml/report").exactPayload;
};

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
  exactEngineLoad ??= Promise.all([import("@/lib/eml/ball-report"), import("@/lib/eml/report")]).then(
    ([ball, report]) => {
      const engine: ExactEngine = { ballExactReport: ball.ballExactReport, exactPayload: report.exactPayload };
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

/** The screen's answer for a circuit, exact or float, as text to compare. A tiny-part bound depends on timing, so N is dropped. */
export function screenReading(engine: ExactEngine, node: Node, mode: "exact" | "float"): string {
  if (mode === "float") {
    const { re, im } = evaluateReport(node).value;
    return `${Object.is(re, -0) ? "-0" : re} ${Object.is(im, -0) ? "-0" : im}`;
  }
  const payload = engine.exactPayload(engine.ballExactReport(node, {}, { maxNodes: 80_000 }));
  return maskBoundDigits(payload.unverified ? "unverified" : payload.text);
}
