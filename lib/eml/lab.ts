import { type C, cdiv, cexp, clog, csub, eml } from "./complex";

/**
 * Float word searches for the operator lab and the data fit. A level holds the shortest word for
 * each distinct value (or value vector, for a function at sample points) made with that many
 * leaves, so each word kept is the shortest found for what it computes. Floats only: nothing here
 * is certified or proved.
 */

export type Gate = (a: C, b: C) => C;

export type LabOperator = {
  id: string;
  /** The gate, as a formula in x and y. */
  formula: string;
  /** The constant leaf, written as on the key. */
  constantLabel: string;
  constant: C;
  gate: Gate;
};

const E = Math.E;

export const LAB_OPERATORS: LabOperator[] = [
  { id: "eml", formula: "exp(x) − ln(y)", constantLabel: "1", constant: { re: 1, im: 0 }, gate: eml },
  { id: "edl", formula: "exp(x) / ln(y)", constantLabel: "e", constant: { re: E, im: 0 }, gate: (a, b) => cdiv(cexp(a), clog(b)) },
  { id: "lme", formula: "ln(x) − exp(y)", constantLabel: "1", constant: { re: 1, im: 0 }, gate: (a, b) => csub(clog(a), cexp(b)) },
  { id: "eml-e", formula: "exp(x) − ln(y)", constantLabel: "e", constant: { re: E, im: 0 }, gate: eml },
];

export type LabItem = { word: string; v: C[] };

function part(t: number): string | null {
  if (Number.isNaN(t)) return null;
  if (t === Infinity) return "inf";
  if (t === -Infinity) return "-inf";
  return Math.abs(t) < 1e-12 ? "0" : t.toPrecision(10);
}

/** The key that identifies a value vector, or null for a dead value (NaN, or ±∞ when not allowed). */
export function valueKey(v: C[], allowInfinity: boolean): string | null {
  let out = "";
  for (const z of v) {
    if (!allowInfinity && (!Number.isFinite(z.re) || !Number.isFinite(z.im))) return null;
    const re = part(z.re);
    const im = part(z.im);
    if (re === null || im === null) return null;
    out += `${re},${im};`;
  }
  return out;
}

export type EnumerateOptions = {
  allowInfinity: boolean;
  /** Stop a level at this many new values. */
  perLevelCap: number;
};

/**
 * One level: every gate of an `i`-leaf word and an `(n − i)`-leaf word whose value is new.
 * `seen` holds every key so far and is updated.
 */
export function nextLevel(gate: Gate, levels: LabItem[][], n: number, seen: Set<string>, opts: EnumerateOptions): { items: LabItem[]; capped: boolean } {
  const out: LabItem[] = [];
  for (let i = 1; i < n; i += 1) {
    const left = levels[i] ?? [];
    const right = levels[n - i] ?? [];
    for (const a of left) {
      for (const b of right) {
        const v = a.v.map((z, j) => gate(z, b.v[j] as C));
        const key = valueKey(v, opts.allowInfinity);
        if (key === null || seen.has(key)) continue;
        seen.add(key);
        out.push({ word: `${a.word}${b.word}E`, v });
        if (out.length >= opts.perLevelCap) return { items: out, capped: true };
      }
    }
  }
  return { items: out, capped: false };
}

/** The first level: the leaves themselves, deduplicated. */
export function firstLevel(leaves: LabItem[], seen: Set<string>, opts: EnumerateOptions): LabItem[] {
  const out: LabItem[] = [];
  for (const leaf of leaves) {
    const key = valueKey(leaf.v, opts.allowInfinity);
    if (key === null || seen.has(key)) continue;
    seen.add(key);
    out.push(leaf);
  }
  return out;
}

export function closeTo(a: C, b: C, tol = 1e-9): boolean {
  if (!Number.isFinite(a.re) || !Number.isFinite(a.im) || !Number.isFinite(b.re) || !Number.isFinite(b.im)) return false;
  const scale = Math.max(1, Math.hypot(b.re, b.im));
  return Math.abs(a.re - b.re) <= tol * scale && Math.abs(a.im - b.im) <= tol * scale;
}

export type LabTarget = { label: string; at: (x: C) => C };

export const CONSTANT_TARGETS: LabTarget[] = [
  { label: "0", at: () => ({ re: 0, im: 0 }) },
  { label: "1", at: () => ({ re: 1, im: 0 }) },
  { label: "−1", at: () => ({ re: -1, im: 0 }) },
  { label: "2", at: () => ({ re: 2, im: 0 }) },
  { label: "½", at: () => ({ re: 0.5, im: 0 }) },
  { label: "e", at: () => ({ re: E, im: 0 }) },
  { label: "π", at: () => ({ re: Math.PI, im: 0 }) },
  { label: "i", at: () => ({ re: 0, im: 1 }) },
  { label: "√2", at: () => ({ re: Math.SQRT2, im: 0 }) },
];

export const FUNCTION_TARGETS: LabTarget[] = [
  { label: "x", at: (x) => x },
  { label: "eˣ", at: (x) => cexp(x) },
  { label: "ln x", at: (x) => clog(x) },
  { label: "−x", at: (x) => ({ re: -x.re, im: -x.im }) },
  { label: "1/x", at: (x) => cdiv({ re: 1, im: 0 }, x) },
  { label: "x + 1", at: (x) => ({ re: x.re + 1, im: x.im }) },
  { label: "x − 1", at: (x) => ({ re: x.re - 1, im: x.im }) },
  { label: "2x", at: (x) => ({ re: 2 * x.re, im: 2 * x.im }) },
  { label: "x²", at: (x) => ({ re: x.re * x.re - x.im * x.im, im: 2 * x.re * x.im }) },
];

/** Sample points off the real axis and inside the strip, where the short words are exact. */
export const FUNCTION_SAMPLES: C[] = [
  { re: 0.37, im: 0.21 },
  { re: 1.6, im: -0.4 },
  { re: 2.3, im: 0.7 },
  { re: 0.8, im: -1.1 },
];

export type TargetHit = { label: string; word: string | null; k: number | null };

/** Shortest word found for each target among the levels so far. */
export function targetHits(levels: LabItem[][], targets: LabTarget[], samples: C[]): TargetHit[] {
  const wants = targets.map((t) => samples.map((x) => t.at(x)));
  return targets.map((t, ti) => {
    const want = wants[ti] as C[];
    for (const level of levels) {
      for (const item of level) {
        if (item.v.every((z, j) => closeTo(z, want[j] as C))) return { label: t.label, word: item.word, k: item.word.length };
      }
    }
    return { label: t.label, word: null, k: null };
  });
}

export type FitPoint = { x: number; y: number };

/** Reads "x y" or "x, y" pairs, one per line. */
export function parseFitData(text: string): FitPoint[] {
  const out: FitPoint[] = [];
  for (const line of text.split(/\r?\n/)) {
    const parts = line.trim().split(/[\s,;]+/).filter(Boolean);
    if (parts.length === 0) continue;
    if (parts.length !== 2) throw new Error(`Each line is x and y: “${line.trim()}”.`);
    const x = Number(parts[0]);
    const y = Number(parts[1]);
    if (!Number.isFinite(x) || !Number.isFinite(y)) throw new Error(`Not a number pair: “${line.trim()}”.`);
    out.push({ x, y });
  }
  return out;
}

/** The largest error over the data, relative where |y| > 1; an imaginary part counts as error. */
export function fitError(item: LabItem, data: FitPoint[]): number {
  let worst = 0;
  for (let j = 0; j < data.length; j += 1) {
    const z = item.v[j] as C;
    const y = (data[j] as FitPoint).y;
    if (!Number.isFinite(z.re) || !Number.isFinite(z.im)) return Infinity;
    const err = Math.hypot(z.re - y, z.im) / Math.max(1, Math.abs(y));
    if (err > worst) worst = err;
  }
  return worst;
}
