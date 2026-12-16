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

/** Explicit engine argument for tests and tools (docs/design/ball-engine.md). */
export type ExactEngineName = "ball";

/** The exact engine used by the app, worker, tests, and tools. */
export function defaultExactEngine(): ExactEngineName {
  return "ball";
}

/** The report from the ball engine. */
export function engineReport(target: Node, env: Record<string, C | Z> = {}, budget: { maxNodes?: number; deadline?: number } = {}, _engine: ExactEngineName = defaultExactEngine()): ExactReport {
  void _engine;
  return ballExactReport(target, env, budget);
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
