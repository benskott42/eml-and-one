/**
 * The exact worker's evaluation path.
 * The golden wire child calls this too, so a packed circuit is unpacked and
 * reported the same way the worker reports it.
 */
import type { C } from "./complex";
import { ballExactReport } from "./ball-report";
import type { ExactReport, Z } from "./report";
import { isolateCircuit, substituteFields, type Node } from "./node";
import { unpackCircuit, type Wire } from "./wire";

/** Explicit engine argument for tests and tools (docs/design/ball-engine.md). Shipped callers leave the default. */
export type ExactEngineName = "point" | "ball";

/** The engine tests and scripts use. Shipped callers get the ball engine. A check passes an engine argument to select the test oracle. */
export function defaultExactEngine(): ExactEngineName {
  return "ball";
}

type PointReport = (target: Node, env: Record<string, C | Z>, budget: { maxNodes?: number; deadline?: number }) => ExactReport;
let pointReport: PointReport | null = null;

/**
 * Registered by exact.ts when it loads. The shipped worker never passes "point",
 * and a static import of exact.ts here would put that engine in the worker bundle.
 */
export function registerPointReport(fn: PointReport): void {
  pointReport = fn;
}

/** The report from the chosen engine. */
export function engineReport(target: Node, env: Record<string, C | Z> = {}, budget: { maxNodes?: number; deadline?: number } = {}, engine: ExactEngineName = defaultExactEngine()): ExactReport {
  if (engine === "ball") return ballExactReport(target, env, budget);
  if (!pointReport) throw new Error("point engine is not loaded");
  return pointReport(target, env, budget);
}

/** Node budget used by lib/eml/exact.worker.ts. */
export const WORKER_NODE_BUDGET = 80_000;

export type PackedEnvNodes = Record<string, { version?: number; tokens: Wire[]; root: number }>;

export function reportNode(
  node: Node,
  maxNodes = WORKER_NODE_BUDGET,
  env: Record<string, C | Z> = {},
  envNodes?: Record<string, Node>,
  engine: ExactEngineName = defaultExactEngine(),
): ExactReport {
  const target = envNodes && Object.keys(envNodes).length > 0 ? substituteFields(node, envNodes) : node;
  return engineReport(target, env, { maxNodes }, engine);
}

export function reportUnpacked(
  tokens: Wire[],
  root: number,
  maxNodes = WORKER_NODE_BUDGET,
  env: Record<string, C | Z> = {},
  envNodes?: PackedEnvNodes,
  engine: ExactEngineName = defaultExactEngine(),
  version?: number,
): { node: Node; report: ExactReport } {
  // Isolate the hash-cons table per worker request so WeakMap/WeakSet annotations
  // (exactUnsure, unverified, series shortcuts, etc.) cannot bleed into later requests.
  return isolateCircuit(() => {
    const node = unpackCircuit(tokens, root, version);
    const unpackedEnv: Record<string, Node> | undefined = envNodes
      ? Object.fromEntries(Object.entries(envNodes).map(([name, packed]) => [name, unpackCircuit(packed.tokens, packed.root, packed.version)]))
      : undefined;
    return { node, report: reportNode(node, maxNodes, env, unpackedEnv, engine) };
  });
}
