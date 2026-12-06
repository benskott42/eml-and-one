/**
 * Debug tripwire for two balls that claim one exact value.
 *
 * Off unless `EML_KEY_CHECK=1`. Fuzz turns that on; production and the golden
 * jobs leave it unset. `EML_226_MUTANT=stub` makes the check a no-op even then.
 * The flag is read in `syncKeyCheck`, not on the arithmetic path: a process
 * that never calls `syncKeyCheck` stays off after startup.
 *
 * Compatibility is enclosure overlap. Overlap is necessary, not sufficient:
 * disjoint enclosures cannot be one value (opposite branches), and overlapping
 * enclosures are still allowed to differ.
 */
import type Decimal from "decimal.js";

export type KeyCheckOp = "merge" | "sub";

/** One component is [center, radius], both decimal texts. */
export type KeyProbeBall = { re: readonly [string, string]; im: readonly [string, string] };

let enabled = process.env.EML_KEY_CHECK === "1" && process.env.EML_226_MUTANT !== "stub";

/** Re-read the flag. Call this after changing `EML_KEY_CHECK` or `EML_226_MUTANT`. */
export function syncKeyCheck(): void {
  enabled = process.env.EML_KEY_CHECK === "1" && process.env.EML_226_MUTANT !== "stub";
}

/** True only when the debug mode is on and the check is not stubbed off. */
export function keyCheckEnabled(): boolean {
  return enabled;
}

export class KeyCheckTripwire extends Error {
  readonly op: KeyCheckOp;

  constructor(op: KeyCheckOp) {
    super(`key check: ${op} of two balls with one key whose enclosures do not overlap`);
    this.name = "KeyCheckTripwire";
    this.op = op;
  }
}

type Part = { v: Decimal; r: Decimal };

/** Closed intervals. A non-finite part is not a proven clash. */
export function partsOverlap(a: Part, b: Part): boolean {
  if (!a.v.isFinite() || !b.v.isFinite() || !a.r.isFinite() || !b.r.isFinite()) return true;
  return a.v.sub(b.v).abs().lte(a.r.add(b.r));
}

export function enclosuresOverlap(a: { re: Part; im: Part }, b: { re: Part; im: Part }): boolean {
  return partsOverlap(a.re, b.re) && partsOverlap(a.im, b.im);
}

/** Silent when the mode is off. Throws when the enclosures of one key are disjoint. */
export function guardSharedKey(op: KeyCheckOp, a: { re: Part; im: Part }, b: { re: Part; im: Part }): void {
  if (!enabled) return;
  if (enclosuresOverlap(a, b)) return;
  throw new KeyCheckTripwire(op);
}
