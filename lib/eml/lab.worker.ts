/// <reference lib="webworker" />

import {
  CONSTANT_TARGETS,
  FUNCTION_SAMPLES,
  FUNCTION_TARGETS,
  LAB_OPERATORS,
  fitError,
  firstLevel,
  nextLevel,
  targetHits,
  type FitPoint,
  type LabItem,
} from "./lab";

declare const self: DedicatedWorkerGlobalScope;

type Request =
  | { type: "lab"; request: number; op: string; allowInfinity: boolean }
  | { type: "fit"; request: number; data: FitPoint[]; maxLeaves: number; allowInfinity: boolean };

const CONSTANT_LEAVES = 12;
const FUNCTION_LEAVES = 8;
const CAP = 250_000;

function lab(request: number, opId: string, allowInfinity: boolean): void {
  const op = LAB_OPERATORS.find((o) => o.id === opId);
  if (!op) throw new Error(`No operator ${opId}.`);
  const opts = { allowInfinity, perLevelCap: CAP };
  const seen = new Set<string>();
  const levels: LabItem[][] = [[], firstLevel([{ word: "1", v: [op.constant] }], seen, opts)];
  for (let n = 2; n <= CONSTANT_LEAVES; n += 1) levels.push(nextLevel(op.gate, levels, n, seen, opts).items);
  const constants = targetHits(levels, CONSTANT_TARGETS, [{ re: 0, im: 0 }]);
  self.postMessage({ type: "progress", request, line: "Constants done. Functions of x…" });
  const seenF = new Set<string>();
  const leaves = [
    { word: "1", v: FUNCTION_SAMPLES.map(() => op.constant) },
    { word: "x", v: FUNCTION_SAMPLES },
  ];
  const fl: LabItem[][] = [[], firstLevel(leaves, seenF, opts)];
  let capped = false;
  for (let n = 2; n <= FUNCTION_LEAVES; n += 1) {
    const next = nextLevel(op.gate, fl, n, seenF, opts);
    capped ||= next.capped;
    fl.push(next.items);
  }
  const functions = targetHits(fl, FUNCTION_TARGETS, FUNCTION_SAMPLES);
  self.postMessage({
    type: "lab-done",
    request,
    constants,
    functions,
    constantK: 2 * CONSTANT_LEAVES - 1,
    functionK: 2 * FUNCTION_LEAVES - 1,
    capped,
  });
}

function fit(request: number, data: FitPoint[], maxLeaves: number, allowInfinity: boolean): void {
  const op = LAB_OPERATORS[0];
  if (!op) throw new Error("No EML operator.");
  const xs = data.map((p) => ({ re: p.x, im: 0 }));
  const opts = { allowInfinity, perLevelCap: CAP };
  const seen = new Set<string>();
  const levels: LabItem[][] = [[], firstLevel([{ word: "1", v: xs.map(() => op.constant) }, { word: "x", v: xs }], seen, opts)];
  let capped = false;
  for (let n = 2; n <= maxLeaves; n += 1) {
    const next = nextLevel(op.gate, levels, n, seen, opts);
    capped ||= next.capped;
    levels.push(next.items);
    self.postMessage({ type: "progress", request, line: `K ${2 * n - 1} · ${next.items.length} new functions` });
  }
  const scored: { word: string; error: number }[] = [];
  for (const level of levels) {
    for (const item of level) {
      if (!item.word.includes("x")) continue;
      const error = fitError(item, data);
      if (Number.isFinite(error)) scored.push({ word: item.word, error });
    }
  }
  scored.sort((a, b) => a.error - b.error || a.word.length - b.word.length);
  const best = scored.slice(0, 8);
  self.postMessage({ type: "fit-done", request, best, searched: seen.size, maxK: 2 * maxLeaves - 1, capped });
}

self.onmessage = (event: MessageEvent<Request>) => {
  const data = event.data;
  try {
    if (data.type === "lab") lab(data.request, data.op, data.allowInfinity);
    else if (data.type === "fit") fit(data.request, data.data, Math.min(8, Math.max(2, Math.floor(data.maxLeaves))), data.allowInfinity);
  } catch (err) {
    self.postMessage({ type: "error", request: data.request, message: err instanceof Error ? err.message : "The search failed." });
  }
};
