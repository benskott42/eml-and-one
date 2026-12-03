import type { Z } from "./report";
import { valueMatchesTarget } from "./exact";

/**
 * Nonzero parts must agree with the exact target to 240 digits. A zero part
 * must be exactly zero at the precision of `value`. Twelve digits is not
 * enough: −1 + 10^(−20) and i(π + 10^(−20)) both pass a 12-digit test.
 * This comparison is not a proof past the working tolerance. Evaluating at
 * 240 digits erases a component smaller than about 10^(−232).
 *
 * Lives beside the search, not in it: a value import of exact.ts from golf.ts
 * would put the point walk in the shipped golf chunk.
 */
export function acceptsConstantValue(value: Z, targetRe: number, targetIm: number): boolean {
  return valueMatchesTarget(value, targetRe, targetIm);
}
