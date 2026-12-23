/// <reference lib="webworker" />

import { createHunterSession, type HunterSession } from "./live-hunter";

declare const self: DedicatedWorkerGlobalScope;

type StartMessage = {
  type: "start";
  request: number;
  targetRe: number;
  targetIm: number;
  maxK?: number;
  strict?: boolean;
  seed?: number;
};

type StopMessage = {
  type: "stop";
};

type WorkerMessage = StartMessage | StopMessage;

let activeRequest = 0;
let activeSession: HunterSession | null = null;
let startedAt = 0;
let lastPostAt = 0;
let timerId: ReturnType<typeof setTimeout> | null = null;

function clearLoop(): void {
  if (timerId !== null) {
    clearTimeout(timerId);
    timerId = null;
  }
}

function tick(): void {
  timerId = null;
  const session = activeSession;
  if (!session) return;
  const req = activeRequest;
  try {
    const sliceStart = performance.now();
    // Run ~30ms of evolutionary search per slice so `stop` messages stay instantaneous.
    let snap = session.stepBatch(320);
    while (performance.now() - sliceStart < 28) {
      snap = session.stepBatch(320);
    }
    const now = performance.now();
    const elapsedMs = Math.max(1, now - startedAt);
    if (now - lastPostAt >= 90 || snap.generations <= 1) {
      lastPostAt = now;
      self.postMessage({
        type: "progress",
        request: req,
        snapshot: snap,
        elapsedMs: Math.round(elapsedMs),
        evalsPerSec: Math.round((snap.evals * 1000) / elapsedMs),
      });
    }
    timerId = setTimeout(tick, 0);
  } catch (err) {
    activeSession = null;
    clearLoop();
    const message = err instanceof Error ? err.message : "The live hunter failed.";
    self.postMessage({ type: "error", request: req, message });
  }
}

self.onmessage = (event: MessageEvent<WorkerMessage>) => {
  const data = event.data;
  if (!data) return;
  if (data.type === "stop") {
    activeRequest += 1;
    activeSession = null;
    clearLoop();
    return;
  }
  if (data.type === "start") {
    clearLoop();
    activeRequest = data.request;
    startedAt = performance.now();
    lastPostAt = 0;
    try {
      activeSession = createHunterSession({
        targetRe: data.targetRe,
        targetIm: data.targetIm,
        maxK: data.maxK,
        strict: data.strict,
        seed: data.seed,
        topCount: 6,
      });
      // Immediately post generation-0 seeded results so the UI feels instant.
      const snap = activeSession.stepBatch(1);
      const elapsedMs = Math.max(1, performance.now() - startedAt);
      lastPostAt = performance.now();
      self.postMessage({
        type: "progress",
        request: activeRequest,
        snapshot: snap,
        elapsedMs: Math.round(elapsedMs),
        evalsPerSec: Math.round((snap.evals * 1000) / elapsedMs),
      });
      timerId = setTimeout(tick, 0);
    } catch (err) {
      activeSession = null;
      const message = err instanceof Error ? err.message : "Could not start the live hunter.";
      self.postMessage({ type: "error", request: activeRequest, message });
    }
  }
};
