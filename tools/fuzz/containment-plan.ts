/**
 * The expressions and precisions for check 204.
 *
 * `generateFuzzCases` is the fuzzer's seeded generator. Precision is a second
 * seeded draw from {120, 240, 480}, one per expression, so a regeneration
 * sees the same pair list. tools/fuzz/ball-containment-ref.py reads this
 * module's JSON dump and attaches the mpmath values.
 */
import { generateFuzzCases, type FuzzCase } from "./generate";

export const CONTAINMENT_COUNT = 2000;
export const CONTAINMENT_SEED = 179;
export const CONTAINMENT_PRECISIONS = [120, 240, 480] as const;
export type ContainmentPrecision = (typeof CONTAINMENT_PRECISIONS)[number];

/**
 * `ln((-1-10^(-120)*i))` in this seed. At 120 digits the cut split's radius
 * is within a factor of two of the distance to the principal argument, so
 * halving that radius drops the value. The other rows keep the seeded draw.
 */
const CUT_LOG_INDEX = 278;

export type ContainmentCase = FuzzCase & { p: ContainmentPrecision };

/** Seeded draw, independent of the generator's own RNG. */
export function containmentPrecision(index: number): ContainmentPrecision {
  if (index === CUT_LOG_INDEX) return 120;
  let a = (0x2045a17 + index * 0x9e3779b1) >>> 0;
  a = (a + 0x6d2b79f5) >>> 0;
  let t = Math.imul(a ^ (a >>> 15), 1 | a);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  const u = ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  return CONTAINMENT_PRECISIONS[Math.floor(u * CONTAINMENT_PRECISIONS.length)] as ContainmentPrecision;
}

export function containmentCases(): ContainmentCase[] {
  const cases = generateFuzzCases(CONTAINMENT_COUNT, CONTAINMENT_SEED);
  if (cases.length < CONTAINMENT_COUNT) {
    throw new Error(`fuzz generator returned ${cases.length} expressions, want ${CONTAINMENT_COUNT}`);
  }
  return cases.slice(0, CONTAINMENT_COUNT).map((item, index) => ({
    category: item.category,
    source: item.source,
    p: containmentPrecision(index),
  }));
}

const entry = process.argv[1] ?? "";
if (entry.endsWith("containment-plan.ts") || entry.endsWith("containment-plan.js")) {
  const rows = containmentCases();
  process.stdout.write(
    `${JSON.stringify({ seed: CONTAINMENT_SEED, count: rows.length, rows })}\n`,
  );
}
