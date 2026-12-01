/// <reference lib="webworker" />

import { exactPayload } from "./report";
import { EmlLimitError } from "./node";
import { reportUnpacked, WORKER_NODE_BUDGET, type ExactEngineName, type PackedEnvNodes } from "./packed-eval";
import type { Wire } from "./wire";

declare const self: DedicatedWorkerGlobalScope;

type Env = Record<string, { re: number; im: number }>;
type Request = { request: number; tokens: Wire[]; root: number; env: Env; envNodes?: PackedEnvNodes; engine?: ExactEngineName };

self.onmessage = (event: MessageEvent<Request>) => {
  const data = event.data;
  try {
    // `engine` on the request is ignored. The worker always reports with the ball engine.
    const { report } = reportUnpacked(data.tokens, data.root, WORKER_NODE_BUDGET, data.env ?? {}, data.envNodes);
    // The same payload the screen's in-process fallback builds (exactPayload), parts included.
    self.postMessage({ type: "done", request: data.request, ...exactPayload(report) });
  } catch (err) {
    const message = err instanceof Error ? err.message : "Exact evaluation failed.";
    self.postMessage({ type: "error", request: data.request, message, isLimit: err instanceof EmlLimitError });
  }
};
