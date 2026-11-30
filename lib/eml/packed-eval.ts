/**
 * The exact worker's evaluation path.
 * The golden wire child calls this too, so a packed circuit is unpacked and
 * reported the same way the worker reports it.
 */
import type { C } from "./complex";
import { ballExactReport } from "./ball-report";
import { exactReport, type ExactReport, type Z } from "./exact";
import { isolateCircuit, substitute, type Node } from "./node";
import { unpackCircuit, type Wire } from "./wire";

/** Which exact engine decides: today's point engine, or the ball engine (docs/design/ball-engine.md). */
export type ExactEngineName = "point" | "ball";

/** The engine tests and scripts use: ball is the default; EML_ENGINE=point selects the legacy point engine. */
export function defaultExactEngine(): ExactEngineName {
  const env = typeof process !== "undefined" ? process.env : undefined;
  return env?.EML_ENGINE === "point" ? "point" : "ball";
}

/** The report from the chosen engine. */
export function engineReport(target: Node, env: Record<string, C | Z> = {}, budget: { maxNodes?: number; deadline?: number } = {}, engine: ExactEngineName = defaultExactEngine()): ExactReport {
  return engine === "ball" ? ballExactReport(target, env, budget) : exactReport(target, env, budget);
}

/** Node budget used by lib/eml/exact.worker.ts. */
export const WORKER_NODE_BUDGET = 80_000;

export type PackedEnvNodes = Record<string, { tokens: Wire[]; root: number }>;

export function reportNode(
  node: Node,
  maxNodes = WORKER_NODE_BUDGET,
  env: Record<string, C | Z> = {},
  envNodes?: Record<string, Node>,
  engine: ExactEngineName = defaultExactEngine(),
): ExactReport {
  const target = envNodes && Object.keys(envNodes).length > 0 ? substitute(node, envNodes) : node;
  return engineReport(target, env, { maxNodes }, engine);
}

export function reportUnpacked(
  tokens: Wire[],
  root: number,
  maxNodes = WORKER_NODE_BUDGET,
  env: Record<string, C | Z> = {},
  envNodes?: PackedEnvNodes,
  engine: ExactEngineName = defaultExactEngine(),
): { node: Node; report: ExactReport } {
  // Isolate the hash-cons table per worker request so WeakMap/WeakSet annotations
  // (exactUnsure, unverified, series shortcuts, etc.) cannot bleed into later requests.
  return isolateCircuit(() => {
    const node = unpackCircuit(tokens, root);
    const unpackedEnv: Record<string, Node> | undefined = envNodes
      ? Object.fromEntries(Object.entries(envNodes).map(([name, packed]) => [name, unpackCircuit(packed.tokens, packed.root)]))
      : undefined;
    return { node, report: reportNode(node, maxNodes, env, unpackedEnv, engine) };
  });
}
