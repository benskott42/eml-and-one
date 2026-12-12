import { type C, C1, eml, restoreLostRealSubtrahend } from "./complex";
import { privateZero, realPlusZero, wordHasSelfSub, wordDividesByInfinity, wordReadsAxisCut, wordReadsZeroSign, axisField, cancels, markNegRealField, isNegRealField } from "./field-sign";
import { cutImagOf, dependsOnUnverified, factsOf, isComplexZero, isUnverified, markExactUnsure, markUnverified, mayBeInfinite, noteDependsUnverified, provenInteger } from "./facts";

type ArcoshExact = (node: Node, env: Record<string, C>) => C | null;
let readArcoshExact: ArcoshExact | null = null;

/**
 * Registered by exact.ts when it loads. A top-level import of that module
 * cycles back through this one, and the screen loads it lazily. Without it a
 * float arcosh on the cut asks for the exact engine (EvalReport.needsExact).
 */
export function registerArcoshExact(fn: ArcoshExact): void {
  readArcoshExact = fn;
}

/**
 * A circuit in the grammar S → 1 | var | input | eml(S, S).
 *
 * `E` hash-conses on the child ids, so identical subtrees are one node.
 * That is structural common-subexpression elimination, not an algebraic
 * rewrite. Input nodes are only numbers the user typed; library programs
 * are built from 1, variables, and eml.
 *
 * Gate counts, each labeled by the caller:
 * - tree gates: eml nodes in the fully expanded tree (BigInt DP)
 * - RPN length: 2 × tree gates + 1 (one token per leaf and per eml)
 * - DAG gates: distinct eml nodes after hash-consing
 * - depth: longest eml path in the DAG
 */
export type Node =
  | { type: "one"; id: number }
  | { type: "var"; name: string; id: number }
  | { type: "input"; value: C; label: string; id: number }
  | { type: "eml"; a: Node; b: Node; id: number };

let nextId = 1;

export const ONE: Node = Object.freeze({ type: "one", id: nextId++ });

/** A distinct `1` node so per-node facts (e.g. `recognized`) never mutate the shared `ONE` singleton. */
export function freshOne(): Node {
  return Object.freeze({ type: "one", id: nextId++ });
}

/** An un-interned input leaf so per-node facts (e.g. `recognized` on `-0`) never leak across expressions. */
export function freshInput(value: C, label: string): Node {
  return Object.freeze({ type: "input", value, label, id: nextId++ });
}

const vars = new Map<string, Node>();
const inputs = new Map<string, WeakRef<Node>>();
const cons = new Map<string, WeakRef<Node>>();
let circuitDepth = 0;
const isolateHooks: Array<() => void> = [];

/** Side tables in other modules drop their per-expression entries here. */
export function onCircuitIsolate(fn: () => void): void {
  isolateHooks.push(fn);
}
const released = new FinalizationRegistry<string>((key) => {
  const bucket = key.startsWith("in\0") ? inputs : cons;
  const current = bucket.get(key);
  if (!current || current.deref() === undefined) bucket.delete(key);
});

export function V(name: string): Node {
  const hit = vars.get(name);
  if (hit) return hit;
  const node: Node = Object.freeze({ type: "var", name, id: nextId++ });
  vars.set(name, node);
  return node;
}

function inputKey(value: C, label: string): string {
  const re = Object.is(value.re, -0) ? "-0" : String(value.re);
  const im = Object.is(value.im, -0) ? "-0" : String(value.im);
  return `${label}\0${re}\0${im}`;
}

/** A number the user typed, as a bound leaf. Not a rewritten subexpression. */
export function input(value: C, label: string): Node {
  // +∞ and −∞ are not the same leaf. Interning them made ∞ − ∞ the zero program.
  if (Number.isFinite(value.re) && Number.isFinite(value.im)) {
    const key = `in\0${inputKey(value, label)}`;
    const hit = inputs.get(key)?.deref();
    if (hit) return hit;
    const node: Node = Object.freeze({ type: "input", value, label, id: nextId++ });
    inputs.set(key, new WeakRef(node));
    released.register(node, key);
    return node;
  }
  return Object.freeze({ type: "input", value, label, id: nextId++ });
}

/**
 * Float64 rotSub leaves the exact strip outside (−71π, 71π).
 * The top end underflows: [71π, 73π) is barely subnormal and [73π, 75π)
 * is degraded. Past 75π the rotated exponential underflows to 0.
 * Lowering scales before using the rotation on an unknown range.
 */
export const ROT_IM_MIN = -71 * Math.PI;
export const ROT_IM_MAX = 73 * Math.PI;

/**
 * Start a top-level expression. Nested builds keep the table, so a circuit
 * shares its own subexpressions, and a later expression cannot reuse those
 * nodes or the ranges hanging off them.
 */
export function isolateCircuit<T>(build: () => T): T {
  const outer = circuitDepth === 0;
  if (outer) {
    cons.clear();
    for (const hook of isolateHooks) hook();
  }
  circuitDepth += 1;
  try {
    return build();
  } finally {
    circuitDepth -= 1;
  }
}

/** Hash-consed eml. The same children always return the same node inside one expression. */
export function E(a: Node, b: Node): Node {
  const key = `${a.id},${b.id}`;
  const hit = cons.get(key)?.deref();
  if (hit) {
    if (dependsOnUnverified(a) || dependsOnUnverified(b)) noteDependsUnverified(hit);
    return hit;
  }
  const node: Node = Object.freeze({ type: "eml", id: nextId++, a, b });
  if (dependsOnUnverified(a) || dependsOnUnverified(b)) noteDependsUnverified(node);
  cons.set(key, new WeakRef(node));
  released.register(node, key);
  return node;
}

/** Un-consed eml node: same children, distinct identity so per-result marks never poison shared nodes. */
export function freshE(a: Node, b: Node): Node {
  const node: Node = Object.freeze({ type: "eml", id: nextId++, a, b });
  if (dependsOnUnverified(a) || dependsOnUnverified(b)) noteDependsUnverified(node);
  return node;
}

export class EmlError extends Error {}

export class EmlLimitError extends EmlError {}

export type EvalBudget = {
  maxNodes?: number;
  deadline?: number;
};

const DEFAULT_MAX_NODES = 200_000;

export const SINGULAR_LN0 = "uses ln 0 = −∞";
export const SINGULAR_INDET = "indeterminate (∞ − ∞ or 0 · ∞)";
export const SINGULAR_RANGE = "out of float range / overflow";
export const SINGULAR_NONFINITE = "passed through a non-finite value";
/** The gates ran. Their absolute error is larger than this result, so it is not a value to trust. */
export const SINGULAR_PRECISION = "low absolute precision";
/** tan of a float near an odd multiple of π/2. The digits are not a value. */
export const SINGULAR_POLE = "near a pole";
/** sin, cos, or tan of a real whose magnitude is too large to reduce. */
export const SINGULAR_TRIG = "argument too large to reduce";

type PrecisionNote =
  | { kind: "asinh"; arg: Node }
  | { kind: "arcosh"; arg: Node }
  | { kind: "add"; left: Node; right: Node }
  | { kind: "pole"; arg: Node }
  | { kind: "trig"; arg: Node };

const precisionNotes = new WeakMap<Node, PrecisionNote>();

type HashPair = { h1: number; h2: number; key: string };
const ONE_HASH: HashPair = { h1: 0x9e3779b1, h2: 0x85ebca77, key: "9e3779b1:85ebca77" };
const structHashCache = new WeakMap<Node, HashPair | null>();
const varHashCache = new Map<string, HashPair>();

function hashVar(name: string): HashPair {
  let cached = varHashCache.get(name);
  if (cached) return cached;
  let h1 = 0x243f6a88;
  let h2 = 0x85a308d3;
  for (let i = 0; i < name.length; i += 1) {
    const ch = name.charCodeAt(i);
    h1 = Math.imul(h1 ^ ch, 0x01000193) >>> 0;
    h2 = Math.imul(h2 ^ (ch + 17), 0x85ebca6b) >>> 0;
  }
  cached = { h1, h2, key: `${h1.toString(16)}:${h2.toString(16)}` };
  varHashCache.set(name, cached);
  return cached;
}

function mixHash(a: HashPair, b: HashPair): HashPair {
  const h1 = (Math.imul(a.h1 ^ 0x9e3779b9, 0x85ebca6b) ^ Math.imul((b.h1 + 0x7f4a7c15) >>> 0, 0xc2b2ae35)) >>> 0;
  const h2 = (Math.imul((a.h2 + 0x517cc1b7) >>> 0, 0x27d4eb2d) ^ Math.imul(b.h2 ^ 0x165667b1, 0x165667b1)) >>> 0;
  return { h1, h2, key: `${h1.toString(16)}:${h2.toString(16)}` };
}

/** Deterministic structural hash of a pure circuit (leaves 1, x, y, and eml), or null if an input leaf is present. */
function structHash(root: Node): HashPair | null {
  const cached = structHashCache.get(root);
  if (cached !== undefined) return cached;
  const stack: { n: Node; seen: boolean }[] = [{ n: root, seen: false }];
  while (stack.length) {
    const frame = stack.pop();
    if (!frame) break;
    const n = frame.n;
    if (structHashCache.has(n)) continue;
    if (n.type === "one") {
      structHashCache.set(n, ONE_HASH);
      continue;
    }
    if (n.type === "var") {
      structHashCache.set(n, hashVar(n.name));
      continue;
    }
    if (n.type === "input") {
      structHashCache.set(n, null);
      continue;
    }
    if (!frame.seen) {
      stack.push({ n, seen: true });
      stack.push({ n: n.b, seen: false });
      stack.push({ n: n.a, seen: false });
      continue;
    }
    const ha = structHashCache.get(n.a) ?? null;
    const hb = structHashCache.get(n.b) ?? null;
    structHashCache.set(n, ha && hb ? mixHash(ha, hb) : null);
  }
  return structHashCache.get(root) ?? null;
}

type StoredPrecisionNote =
  | { kind: "asinh" | "arcosh" | "pole" | "trig"; argKey: string | null; argFallback?: Node }
  | { kind: "add"; leftKey: string | null; leftFallback?: Node; rightKey: string | null; rightFallback?: Node };

const PRECISION_STRUCT_LIMIT = 512;
const PRECISION_STORAGE_KEY = "eml:precisionByStruct:v1";

/**
 * Bounded structural registry so rebuilding a pure circuit from its press string
 * (via nodeFromRpn) preserves low-precision, pole, and large-angle flags across
 * isolateCircuit clears and fresh browser sessions (via localStorage). Pure
 * gate-tree structure is immutable, so these entries never leak stale state.
 */
const precisionByStruct = new Map<string, StoredPrecisionNote>();

function readBrowserStorage(): Storage | null {
  try {
    if (typeof globalThis !== "undefined" && "localStorage" in globalThis && globalThis.localStorage) {
      return globalThis.localStorage;
    }
  } catch {
    // Ignore restricted storage contexts (private browsing / sandboxed iframes).
  }
  return null;
}

/** Serialize the structural precision-note registry to JSON (keys only, safe for fresh sessions). */
export function exportPrecisionRegistry(): string {
  const entries: Array<[string, Record<string, string | null>]> = [];
  for (const [k, v] of precisionByStruct) {
    if (v.kind === "add") {
      if (v.leftKey && v.rightKey) {
        entries.push([k, { kind: "add", leftKey: v.leftKey, rightKey: v.rightKey }]);
      }
    } else if (v.argKey) {
      entries.push([k, { kind: v.kind, argKey: v.argKey }]);
    }
  }
  return JSON.stringify(entries);
}

/** Hydrate the structural precision-note registry from JSON produced by `exportPrecisionRegistry`. */
export function importPrecisionRegistry(raw: string): number {
  let loaded = 0;
  try {
    const parsed: unknown = JSON.parse(raw);
    if (!Array.isArray(parsed)) return 0;
    for (const item of parsed) {
      if (!Array.isArray(item) || item.length !== 2 || typeof item[0] !== "string" || !item[1] || typeof item[1] !== "object") {
        continue;
      }
      const key = item[0];
      const val = item[1] as Record<string, unknown>;
      if (val.kind === "add" && typeof val.leftKey === "string" && typeof val.rightKey === "string") {
        if (precisionByStruct.size >= PRECISION_STRUCT_LIMIT) break;
        precisionByStruct.set(key, { kind: "add", leftKey: val.leftKey, rightKey: val.rightKey });
        loaded += 1;
      } else if (
        (val.kind === "asinh" || val.kind === "arcosh" || val.kind === "pole" || val.kind === "trig") &&
        typeof val.argKey === "string"
      ) {
        if (precisionByStruct.size >= PRECISION_STRUCT_LIMIT) break;
        precisionByStruct.set(key, { kind: val.kind, argKey: val.argKey });
        loaded += 1;
      }
    }
  } catch {
    return 0;
  }
  return loaded;
}

/** Clear the in-memory structural precision-note registry (for tests simulating a fresh session). */
export function resetPrecisionRegistryForTests(): void {
  precisionByStruct.clear();
}

function persistPrecisionRegistry(): void {
  const storage = readBrowserStorage();
  if (!storage) return;
  try {
    storage.setItem(PRECISION_STORAGE_KEY, exportPrecisionRegistry());
  } catch {
    // Ignore storage quota errors.
  }
}

// Hydrate once on module load in browser sessions.
(() => {
  const storage = readBrowserStorage();
  if (!storage) return;
  try {
    const raw = storage.getItem(PRECISION_STORAGE_KEY);
    if (raw) importPrecisionRegistry(raw);
  } catch {
    // Ignore storage read errors.
  }
})();

/** Mark a circuit whose float value is untrustworthy for a small unknown input. Evaluation still returns the gates. */
export function notePrecision(node: Node, note: PrecisionNote): void {
  precisionNotes.set(node, note);
  const h = structHash(node);
  if (!h) return;
  const stored: StoredPrecisionNote =
    note.kind === "add"
      ? {
          kind: "add",
          leftKey: structHash(note.left)?.key ?? null,
          leftFallback: note.left,
          rightKey: structHash(note.right)?.key ?? null,
          rightFallback: note.right,
        }
      : {
          kind: note.kind,
          argKey: structHash(note.arg)?.key ?? null,
          argFallback: note.arg,
        };
  if (precisionByStruct.has(h.key)) {
    precisionByStruct.delete(h.key);
  } else if (precisionByStruct.size >= PRECISION_STRUCT_LIMIT) {
    const oldest = precisionByStruct.keys().next().value;
    if (oldest !== undefined) precisionByStruct.delete(oldest);
  }
  precisionByStruct.set(h.key, stored);
  persistPrecisionRegistry();
}

export function precisionNoteOf(node: Node): PrecisionNote | undefined {
  return precisionNotes.get(node);
}

/**
 * Drop this node's precision hint and put it back later. The structural registry
 * is left alone, so a later rebuild of the same shape still finds the hint.
 */
export function suspendPrecisionNote(node: Node): () => void {
  const had = precisionNotes.has(node);
  const prev = precisionNotes.get(node);
  if (had) precisionNotes.delete(node);
  return () => {
    if (had && prev) precisionNotes.set(node, prev);
    else precisionNotes.delete(node);
  };
}

/** Argument of sin, cos, or tan. tan is stored as a pole note. */
export function trigArg(node: Node): Node | null {
  const note = precisionNotes.get(node);
  if (!note || (note.kind !== "trig" && note.kind !== "pole")) return null;
  return note.arg;
}

export type EvalReport = {
  value: C;
  /** Set when a singularity changes the result. A finite value that merely passed through ln 0 is not singular. */
  singular: string | null;
  /** True when some eml logged 0, even if that cancelled in a finite result. */
  touchedLn0: boolean;
  /** True when a float overflowed, even if a later step looks finite again. */
  overflowed: boolean;
  /**
   * True when exp of a finite, nonzero input underflowed to 0 or a subnormal.
   * exp(−∞) from ln 0 is the real value 0, not this flag.
   */
  underflowed: boolean;
  /** The float result landed on the branch cut, or within a few ulps of it. */
  nearCut: boolean;
  /** The circuit dropped a term. The number is not a result. */
  unverified?: boolean;
  /**
   * Set with unverified: an arcosh sat on its cut and the exact engine was not
   * loaded to pick the bank. Exact can still certify the result.
   */
  needsExact?: boolean;
};

function zeroC(v: C): boolean {
  return (v.re === 0 || Object.is(v.re, -0)) && (v.im === 0 || Object.is(v.im, -0));
}

/**
 * arcosh's cut is (−∞, 1]. Within about 10^(−6) of it the float imaginary part
 * of the argument can be rounding noise: sqrt(−30)·sqrt(−30) comes back as
 * −30 − 1.3·10^(−14)i, and (−7.5 + 10^(−17)i)·1 loses its +10^(−17). A float
 * ±0 is not the original sign either. The side is then not a float fact.
 */
function onArcoshCut(arg: C): boolean {
  return arg.re < 1 && Math.abs(arg.im) <= 1e-6 * Math.max(1, Math.abs(arg.re));
}

/** The exact engine's arcosh, or null when it is not loaded, refuses, or is not finite. */
function exactArcosh(node: Node, env: Record<string, C>): C | null {
  const read = readArcoshExact;
  if (!read) return null;
  try {
    const v = read(node, env);
    return v && finiteC(v) ? v : null;
  } catch {
    return null;
  }
}

function finiteC(v: C): boolean {
  return Number.isFinite(v.re) && Number.isFinite(v.im);
}

/** On ±π, or close enough that the bank is a rounding choice. */
function nearBranchCut(value: C): boolean {
  if (!Number.isFinite(value.re) || !Number.isFinite(value.im)) return false;
  return Math.abs(Math.abs(value.im) - Math.PI) <= 32 * Number.EPSILON * Math.PI;
}

/**
 * exp(z) lost its magnitude in float64. The input has to be finite and
 * nonzero: exp(0) is 1, and exp(−∞) from ln 0 is a real 0.
 */
export function expUnderflows(input: C): boolean {
  if (!Number.isFinite(input.re) || !Number.isFinite(input.im)) return false;
  const reZero = input.re === 0 || Object.is(input.re, -0);
  const imZero = input.im === 0 || Object.is(input.im, -0);
  if (reZero && imZero) return false;
  const mag = Math.exp(input.re);
  // 2^(−1022) is the smallest normal float64. Anything smaller has underflowed.
  return mag === 0 || mag < 2 ** -1022;
}

export function evaluateReport(root: Node, env: Record<string, C> = {}, budget: EvalBudget = {}): EvalReport {
  const report = evaluateReportAt(root, env, budget);
  // A value read off a node refused below the root is not certified either.
  // An undefined result stays: (1 + 1/0) − 1/0 is still the indeterminate ∞ − ∞.
  if (report.unverified || (Number.isNaN(report.value.re) && Number.isNaN(report.value.im)) || !dependsOnUnverified(root)) return report;
  return { value: { re: Number.NaN, im: Number.NaN }, singular: null, touchedLn0: false, overflowed: false, underflowed: false, nearCut: false, unverified: true };
}

function evaluateReportAt(root: Node, env: Record<string, C>, budget: EvalBudget): EvalReport {
  if (isUnverified(root)) {
    return {
      value: { re: Number.NaN, im: Number.NaN },
      singular: null,
      touchedLn0: false,
      overflowed: false,
      underflowed: false,
      nearCut: false,
      unverified: true,
    };
  }
  const maxNodes = budget.maxNodes ?? DEFAULT_MAX_NODES;
  const deadline = budget.deadline ?? 0;
  const memo = new Map<Node, C>();
  const why = new Map<Node, string | null>();
  const logged = new Map<Node, boolean>();
  const overflowed = new Map<Node, boolean>();
  const underflowed = new Map<Node, boolean>();
  const rangeBorn = new Map<Node, boolean>();
  const visiting = new Set<Node>();
  const stack: { n: Node; seen: boolean }[] = [{ n: root, seen: false }];
  let steps = 0;
  let arcoshUnsure = false;
  let arcoshNeedsExact = false;

  while (stack.length) {
    if ((++steps & 63) === 0) {
      if (steps > maxNodes) {
        throw new EmlLimitError("This circuit is too large to evaluate.");
      }
      if (deadline && performance.now() > deadline) {
        throw new EmlLimitError("Evaluation timed out.");
      }
    }
    const frame = stack.pop();
    if (!frame) break;
    const n = frame.n;
    if (!n) throw new EmlError("Could not evaluate this circuit.");
    if (memo.has(n)) continue;

    if (n.type === "one") {
      memo.set(n, C1);
      why.set(n, null);
      logged.set(n, false);
      overflowed.set(n, false);
      underflowed.set(n, false);
      rangeBorn.set(n, false);
      continue;
    }
    if (n.type === "input") {
      memo.set(n, n.value);
      why.set(n, null);
      logged.set(n, false);
      overflowed.set(n, false);
      underflowed.set(n, false);
      rangeBorn.set(n, false);
      continue;
    }
    if (n.type === "var") {
      if (!Object.hasOwn(env, n.name)) {
        throw new EmlError(`This expression needs a value for ${n.name}.`);
      }
      const bound = env[n.name];
      if (!bound) throw new EmlError(`This expression needs a value for ${n.name}.`);
      memo.set(n, bound);
      why.set(n, null);
      logged.set(n, false);
      overflowed.set(n, false);
      underflowed.set(n, false);
      rangeBorn.set(n, false);
      continue;
    }

    if (!n.a || !n.b) throw new EmlError("Could not evaluate this circuit.");

    if (!frame.seen) {
      if (visiting.has(n)) throw new EmlError("Could not evaluate this circuit.");
      visiting.add(n);
      stack.push({ n, seen: true });
      stack.push({ n: n.b, seen: false });
      stack.push({ n: n.a, seen: false });
      continue;
    }

    visiting.delete(n);
    const a = memo.get(n.a);
    const b = memo.get(n.b);
    if (a === undefined || b === undefined) throw new EmlError("Could not evaluate this circuit.");
    const childLog = logged.get(n.a) === true || logged.get(n.b) === true || zeroC(b);
    const childOverflow = overflowed.get(n.a) === true || overflowed.get(n.b) === true;
    const childUnder = underflowed.get(n.a) === true || underflowed.get(n.b) === true;
    // sin, cos, and tan of ±∞ are undefined. The exp formula otherwise returns an infinity.
    const angle = trigArg(n);
    const angleValue = angle ? memo.get(angle) : undefined;
    const angleInfinite = !!angleValue && (!Number.isFinite(angleValue.re) || !Number.isFinite(angleValue.im));
    let value = angleInfinite ? { re: NaN, im: NaN } : eml(a, b);
    // Same restoration as the token walk in scripts/eml-rebuild.ts. Both must agree.
    if (!angleInfinite && n.b.type === "eml" && n.b.a && n.b.b.type === "one") {
      const t = memo.get(n.b.a);
      const restored = t ? restoreLostRealSubtrahend(a, t) : null;
      if (restored) value = restored;
    }
    // arcosh on or near its cut can land on either side, and the float product
    // sqrt(z−1)·sqrt(z+1) can take the wrong root, which negates the result.
    // The side follows the original imaginary part, which float may have lost,
    // so the exact engine decides. Without it a float +0 is a typed real on the
    // upper bank, where the principal value is |Re| + |Im|i; anything else waits
    // for exact.
    const arcosh = precisionNotes.get(n);
    if (arcosh?.kind === "arcosh" && finiteC(value)) {
      const arg = memo.get(arcosh.arg);
      if (arg && finiteC(arg) && onArcoshCut(arg)) {
        const exact = exactArcosh(n, env);
        if (exact) value = exact;
        else if (readArcoshExact) {
          arcoshUnsure = true;
          value = { re: NaN, im: NaN };
        } else if (arg.im === 0 && !Object.is(arg.im, -0)) {
          value = { re: Math.abs(value.re), im: Math.abs(value.im) };
        } else {
          arcoshUnsure = true;
          arcoshNeedsExact = true;
          value = { re: NaN, im: NaN };
        }
      }
    }
    const nan = Number.isNaN(value.re) || Number.isNaN(value.im);
    // Logging 0 at this gate is a real pole. An infinity born from two finite
    // inputs that are not that pole is float overflow, even if some other
    // gate in the circuit logged 0. A later ∞ − ∞ of those is out of range.
    const loggedHere = zeroC(b);
    const rangeHere =
      rangeBorn.get(n.a) === true ||
      rangeBorn.get(n.b) === true ||
      (finiteC(a) && finiteC(b) && !loggedHere && !finiteC(value));
    let singular: string | null = null;
    if (nan) {
      // ∞ + iπ is a magnitude that overflowed and then picked up a log's
      // argument. Real ∞ − ∞ of two poles stays indeterminate.
      const messy = (value: C) => !finiteC(value) && Number.isFinite(value.im) && value.im !== 0 && !Object.is(value.im, -0);
      const childRange = why.get(n.a) === SINGULAR_RANGE || why.get(n.b) === SINGULAR_RANGE;
      singular = angleInfinite || !(rangeHere || childRange || messy(a) || messy(b)) ? SINGULAR_INDET : SINGULAR_RANGE;
    }
    // An infinity born from finite inputs is overflow, even if another gate logged 0.
    // ln 0 itself is the label only when this infinity was not that overflow.
    else if (!finiteC(value)) singular = rangeHere ? SINGULAR_RANGE : childLog ? SINGULAR_LN0 : why.get(n.a) || why.get(n.b) || SINGULAR_NONFINITE;
    memo.set(n, value);
    why.set(n, singular);
    logged.set(n, childLog);
    rangeBorn.set(n, rangeHere);
    const fromLn0 = childLog && !nan && !childOverflow;
    overflowed.set(n, childOverflow || (!finiteC(value) && !fromLn0));
    underflowed.set(n, childUnder || expUnderflows(a));
  }

  const out = memo.get(root);
  if (!out) throw new EmlError("Could not evaluate this circuit.");
  if (arcoshUnsure) {
    return {
      value: { re: Number.NaN, im: Number.NaN },
      singular: null,
      touchedLn0: false,
      overflowed: false,
      underflowed: false,
      nearCut: false,
      unverified: true,
      ...(arcoshNeedsExact ? { needsExact: true } : {}),
    };
  }
  let singular = why.get(root) ?? null;
  // A scaled add can rebuild its operands, so a noted term need not be a gate
  // here. Evaluate it on its own: without that, 2x + 1 near x = −1/2 lost the
  // low-precision flag that x + 1 near x = −1 gets.
  const flag = precisionMessage(root, (n) => {
    const hit = memo.get(n);
    if (hit !== undefined) return hit;
    try {
      return evaluateReport(n, env, budget).value;
    } catch {
      return undefined;
    }
  });
  if (flag === SINGULAR_POLE) singular = flag;
  else if (!singular && flag) singular = flag;
  return {
    value: out,
    singular,
    touchedLn0: logged.get(root) === true,
    overflowed: overflowed.get(root) === true,
    underflowed: underflowed.get(root) === true,
    nearCut: nearBranchCut(out),
  };
}

/**
 * Decide whether the root carries a low-precision, pole, or large-angle flag.
 * Rebuilding a pure circuit from its press string via nodeFromRpn restores these
 * notes from the structural registry.
 */
export function precisionMessage(root: Node, valueOf: (n: Node) => C | undefined): string | null {
  const note = precisionNotes.get(root);
  if (!note) return null;
  if (note.kind === "pole" || note.kind === "trig") {
    const arg = valueOf(note.arg);
    if (!arg || !finiteC(arg) || Math.abs(arg.im) > 1) return null;
    if (note.kind === "pole") {
      const half = Math.PI / 2;
      const n = Math.round(arg.re / half);
      // tan(π/2) and tan(3π/2) are the same pole. The check uses the value, so a
      // product whose range is unknown is still flagged.
      if (n % 2 !== 0 && Math.abs(arg.re - n * half) < 1e-6) return SINGULAR_POLE;
    }
    if (Math.abs(arg.re) >= 1e6) return SINGULAR_TRIG;
    return null;
  }
  if (note.kind === "asinh") {
    const arg = valueOf(note.arg);
    if (!arg || !finiteC(arg)) return null;
    const mag = Math.hypot(arg.re, arg.im);
    // Above about 10^(−12), asinh z ≈ z in float. Below that the identity underflows and is flagged.
    return mag > 0 && mag < 1e-12 ? SINGULAR_PRECISION : null;
  }
  if (note.kind !== "add") return null;
  const left = valueOf(note.left);
  const right = valueOf(note.right);
  const value = valueOf(root);
  if (!left || !right || !value || !finiteC(value)) return null;
  if (!(Math.hypot(value.re, value.im) < 1e-8)) return null;
  const zero = (part: C) => Math.hypot(part.re, part.im) === 0;
  return zero(left) && zero(right) ? null : SINGULAR_PRECISION;
}

export function evaluate(root: Node, env: Record<string, C> = {}, budget: EvalBudget = {}): C {
  return evaluateReport(root, env, budget).value;
}

/** True when every leaf is 1 or a variable. User-typed inputs fail this. */
export function isPure(root: Node): boolean {
  const seen = new Set<Node>();
  const stack: Node[] = [root];
  while (stack.length) {
    const n = stack.pop();
    if (!n || seen.has(n)) continue;
    seen.add(n);
    if (n.type === "input") return false;
    if (n.type === "eml") {
      if (!n.a || !n.b) return false;
      stack.push(n.a, n.b);
    }
  }
  return true;
}

export type CircuitStats = {
  treeGates: bigint;
  rpnLength: bigint;
  dagGates: number;
  depth: number;
};

function walkShape(root: Node): { tree: bigint; depth: number; dag: number } {
  const treeOf = new Map<number, bigint>();
  const depthOf = new Map<number, number>();
  const visiting = new Set<number>();
  let dag = 0;
  const stack: { n: Node; seen: boolean }[] = [{ n: root, seen: false }];

  while (stack.length) {
    const frame = stack.pop();
    if (!frame) break;
    const n = frame.n;
    if (!n || n.type !== "eml" || !n.a || !n.b) {
      if (n) {
        treeOf.set(n.id, BigInt(0));
        depthOf.set(n.id, 0);
      }
      continue;
    }
    if (treeOf.has(n.id)) continue;
    if (!frame.seen) {
      if (visiting.has(n.id)) throw new EmlError("Could not evaluate this circuit.");
      visiting.add(n.id);
      stack.push({ n, seen: true });
      stack.push({ n: n.b, seen: false });
      stack.push({ n: n.a, seen: false });
      continue;
    }
    visiting.delete(n.id);
    const lt = treeOf.get(n.a.id) ?? BigInt(0);
    const rt = treeOf.get(n.b.id) ?? BigInt(0);
    const ld = depthOf.get(n.a.id) ?? 0;
    const rd = depthOf.get(n.b.id) ?? 0;
    treeOf.set(n.id, lt + rt + BigInt(1));
    depthOf.set(n.id, 1 + Math.max(ld, rd));
    dag += 1;
  }

  return {
    tree: treeOf.get(root.id) ?? BigInt(0),
    depth: depthOf.get(root.id) ?? 0,
    dag,
  };
}

/** Tree gates, RPN length, DAG gates, and depth. */
export function circuitStats(root: Node): CircuitStats {
  const shape = walkShape(root);
  return {
    treeGates: shape.tree,
    rpnLength: shape.tree * BigInt(2) + BigInt(1),
    dagGates: shape.dag,
    depth: shape.depth,
  };
}

function walkPost<T>(root: Node, visit: (n: Node, a: T | null, b: T | null) => T): T {
  const memo = new Map<Node, T>();
  const visiting = new Set<Node>();
  const stack: { n: Node; seen: boolean }[] = [{ n: root, seen: false }];
  while (stack.length) {
    const frame = stack.pop();
    if (!frame) break;
    const n = frame.n;
    if (!n) throw new EmlError("Could not evaluate this circuit.");
    if (memo.has(n)) continue;
    if (n.type !== "eml" || !n.a || !n.b) {
      memo.set(n, visit(n, null, null));
      continue;
    }
    if (!frame.seen) {
      if (visiting.has(n)) throw new EmlError("Could not evaluate this circuit.");
      visiting.add(n);
      stack.push({ n, seen: true });
      stack.push({ n: n.b, seen: false });
      stack.push({ n: n.a, seen: false });
      continue;
    }
    visiting.delete(n);
    const a = memo.get(n.a);
    const b = memo.get(n.b);
    if (a === undefined || b === undefined) throw new EmlError("Could not evaluate this circuit.");
    memo.set(n, visit(n, a, b));
  }
  const out = memo.get(root);
  if (out === undefined) throw new EmlError("Could not evaluate this circuit.");
  return out;
}

export function substitute(root: Node, bindings: Record<string, Node>): Node {
  return walkPost(root, (n, a, b) => {
    if (n.type === "var" && Object.prototype.hasOwnProperty.call(bindings, n.name)) {
      const bound = bindings[n.name];
      if (!bound) throw new EmlError(`This expression needs a value for ${n.name}.`);
      return bound;
    }
    if (n.type === "eml") {
      if (!a || !b) throw new EmlError("Could not evaluate this circuit.");
      return E(a, b);
    }
    return n;
  });
}

/** Infinite, undefined, or possibly either. A value that only overflows float64 (exp(1000), 10^400) is finite. */
function fieldMayBeInfinite(field: Node): boolean {
  if (mayBeInfinite(field)) return true;
  const value = evaluateReport(field).value;
  if (Number.isFinite(value.re) && Number.isFinite(value.im)) return false;
  return factsOf(field).infinity?.kind !== "overflow" && provenInteger(field) === undefined;
}

/**
 * A program word read with the x, y and z field circuits in place. A word has no
 * builder to guard it. A complex zero (i·0) is refused only where the result reads
 * its sign: ln of it printed −∞ + πi, and a sum or a negative factor would print one
 * sign of two. A sign-insensitive word (2^(i·0), (i·0)·1) keeps the gates' value.
 * A real +0 multiplied or divided by a negative, or negated, is refused too: the
 * gates print +0 where IEEE says −0. Exact mode also refuses one that reads an
 * infinite field: its gates have none of the notes a typed sum or product gets, so
 * x + 1 at x = 1/0 printed −∞i. It also refuses one that reads a −0 field: the gates
 * do not carry that sign the way the builders do, so 1/x at x = −0 printed ∞.
 */
export function substituteFields(root: Node, bindings: Record<string, Node>): Node {
  return isolateCircuit(() => {
    let infinite = false;
    let negativeZero = false;
    let complexZero = false;
    let plusZero = false;
    let onAxis = false;
    const out = walkPost<Node>(root, (n, a, b) => {
      if (n.type === "var" && Object.prototype.hasOwnProperty.call(bindings, n.name)) {
        const bound = substitute(n, bindings);
        if (isComplexZero(bound)) complexZero = true;
        else if (realPlusZero(bound)) plusZero = true;
        if (fieldMayBeInfinite(bound)) infinite = true;
        if (axisField(bound)) onAxis = true;
        // Every −0 a field can spell is this leaf. −10^(−400) is not one, though float reads −0.
        if (bound.type === "input" && Object.is(bound.value.re, -0) && bound.value.im === 0) negativeZero = true;
        return bound;
      }
      // A part with no variable keeps its own nodes, and the facts a builder put on them.
      return n.type === "eml" && a && b && (a !== n.a || b !== n.b) ? E(a, b) : n;
    });
    // The word that is only the variable is the field's own circuit.
    if (root.type !== "eml") return out;
    // A finite number over −∞ or a complex infinity: the word prints +0 for that zero.
    if (wordDividesByInfinity(out)) return markUnverified(out);
    // The integer 0 program also sits inside constants. The sign check splices a
    // private leaf so those constants are not mistaken for the field, then throws
    // that copy away. The word that is evaluated is `out`, with the real field.
    if (complexZero || plusZero || wordHasSelfSub(out)) {
      const complexZeros = new Set<Node>();
      const plusZeros = new Set<Node>();
      const zeros = new Map<Node, Node>();
      const analysis = walkPost<Node>(root, (n, a, b) => {
        if (n.type === "var" && Object.prototype.hasOwnProperty.call(bindings, n.name)) {
          const bound = privateZero(substitute(n, bindings), zeros);
          if (isComplexZero(bound)) complexZeros.add(bound);
          else if (realPlusZero(bound)) plusZeros.add(bound);
          return bound;
        }
        return n.type === "eml" && a && b && (a !== n.a || b !== n.b) ? E(a, b) : n;
      });
      if (wordReadsZeroSign(analysis, complexZeros, plusZeros)) return markUnverified(out);
    }
    if (onAxis) {
      // Real fields are refused too: atanh(x) at x = 3 reads ln at 1 − x = −2, and
      // Annex G's −2 − 0i is the bank the gates' +0 does not take.
      // Two readings, and either refuses. The first has the real field circuits,
      // where a constant that shares a node with a field also counts as the field.
      // That sharing also hides the field: a word template can bind a constant equal
      // to it (asin(x·1) at x = 2). The second puts a private leaf at each field.
      // A second reading with a private leaf at each field would also catch a constant that
      // shares a field's node (asin(x·1) at x = 2), but it refuses -x + 1 at x = 10 too.
      // A field the shared reading could not tell from a constant of the word is read once more with a
      // private leaf at each field, which has no constant equal to it.
      const hidden = { value: false };
      for (let pass = 0; pass < 2; pass += 1) {
        const isPrivate = pass === 1;
        if (isPrivate && !hidden.value) break;
        const axis = new Set<Node>();
        const lowerBank = new Set<Node>();
        const blind = new Set<Node>();
        const leaves = new Map<string, Node>();
        for (const name of Object.keys(bindings)) {
          const bound = substitute(V(name), bindings);
          if (!axisField(bound)) continue;
          const leaf = isPrivate ? input(evaluateReport(bound).value, `axis#${name}`) : bound;
          if (isPrivate && isNegRealField(bound)) markNegRealField(leaf);
          leaves.set(name, leaf);
          axis.add(leaf);
          if (cutImagOf(bound) === -1) lowerBank.add(leaf);
          if (cancels(bound)) blind.add(leaf);
        }
        const read = isPrivate
          ? walkPost<Node>(root, (n, a, b) => {
              if (n.type === "var" && Object.prototype.hasOwnProperty.call(bindings, n.name)) {
                return leaves.get(n.name) ?? substitute(n, bindings);
              }
              return n.type === "eml" && a && b && (a !== n.a || b !== n.b) ? E(a, b) : n;
            })
          : out;
        if (wordReadsAxisCut(read, axis, lowerBank, blind, hidden)) return markUnverified(out);
      }
    }
    return infinite || negativeZero ? markExactUnsure(out) : out;
  });
}



/** Nested eml(…) text when it is short enough to read. */
export function describe(node: Node, budget = 96): string | null {
  try {
    if (circuitStats(node).treeGates > BigInt(budget)) return null;
  } catch {
    return null;
  }
  try {
    return walkPost(node, (n, a, b) => {
      if (n.type === "one") return budget >= 1 ? "1" : null;
      if (n.type === "var") return n.name.length <= budget ? n.name : null;
      if (n.type === "input") return n.label.length <= budget ? n.label : null;
      if (a === null || b === null) return null;
      const text = `eml(${a}, ${b})`;
      return text.length > budget ? null : text;
    });
  } catch {
    return null;
  }
}

/**
 * Expanded RPN. `E` is eml. Returns null when the expansion is longer
 * than `budget` or the circuit is cyclic. The length is checked from the
 * tree-gate count first, so a shared tower does not get expanded.
 */
export function rpnTokens(node: Node, budget = 48): string[] | null {
  let tree = BigInt(0);
  try {
    tree = circuitStats(node).treeGates;
  } catch {
    return null;
  }
  if (tree * BigInt(2) + BigInt(1) > BigInt(budget)) return null;

  const tokens: string[] = [];
  const visiting = new Set<Node>();
  const stack: { n: Node; seen: boolean }[] = [{ n: node, seen: false }];
  while (stack.length) {
    const frame = stack.pop();
    if (!frame) break;
    const n = frame.n;
    if (!n) return null;
    if (!frame.seen) {
      if (n.type !== "eml" || !n.a || !n.b) {
        tokens.push(n.type === "one" ? "1" : n.type === "var" ? n.name : n.type === "input" ? n.label : "");
        if (!tokens[tokens.length - 1] || tokens.length > budget) return null;
        continue;
      }
      if (visiting.has(n)) return null;
      visiting.add(n);
      stack.push({ n, seen: true });
      stack.push({ n: n.b, seen: false });
      stack.push({ n: n.a, seen: false });
      continue;
    }
    visiting.delete(n);
    tokens.push("E");
    if (tokens.length > budget) return null;
  }
  return tokens;
}

/** Parse an RPN program of 1, x, y, and E back into a hash-consed circuit, restoring any recorded precision notes. */
export function nodeFromRpn(tokens: readonly string[]): Node {
  const stack: Node[] = [];
  const track = precisionByStruct.size > 0;
  const hashes: HashPair[] = [];
  const byKey = track ? new Map<string, Node>() : null;
  for (const token of tokens) {
    if (token === "1") {
      stack.push(ONE);
      if (track) {
        hashes.push(ONE_HASH);
        byKey?.set(ONE_HASH.key, ONE);
      }
    } else if (token === "x" || token === "y" || token === "z") {
      const v = V(token);
      stack.push(v);
      if (track) {
        const hv = hashVar(token);
        hashes.push(hv);
        byKey?.set(hv.key, v);
      }
    } else if (token === "E") {
      const b = stack.pop();
      const a = stack.pop();
      if (!a || !b) throw new EmlError("The RPN program is missing a value.");
      const node = E(a, b);
      stack.push(node);
      if (track) {
        const hb = hashes.pop();
        const ha = hashes.pop();
        if (ha && hb) {
          const h = mixHash(ha, hb);
          hashes.push(h);
          structHashCache.set(node, h);
          byKey?.set(h.key, node);
          if (!precisionNotes.has(node)) {
            const saved = precisionByStruct.get(h.key);
            if (saved) {
              if (saved.kind === "add") {
                const left = (saved.leftKey ? byKey?.get(saved.leftKey) : undefined) ?? saved.leftFallback;
                const right = (saved.rightKey ? byKey?.get(saved.rightKey) : undefined) ?? saved.rightFallback;
                if (left && right) {
                  precisionNotes.set(node, { kind: "add", left, right });
                }
              } else {
                const arg = (saved.argKey ? byKey?.get(saved.argKey) : undefined) ?? saved.argFallback;
                if (arg) {
                  precisionNotes.set(node, { kind: saved.kind, arg });
                }
              }
            }
          }
        }
      }
    } else {
      throw new EmlError(`Unknown RPN token ${token}.`);
    }
  }
  if (stack.length !== 1) throw new EmlError("The RPN program did not leave one value.");
  return stack[0];
}
