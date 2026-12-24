import table from "../best-known.json";
import { acceptsConstantProgram } from "../golf";
import { programNode } from "../programs";
import type { CheckModule } from "./_types";

/**
 * Every closed constant word in best-known.json, through acceptsConstantProgram.
 *
 * A constant record is a `programs` entry whose word contains no `x` or `y`.
 * The target is the float the id names, after a trailing `-strict` or `-alt`
 * is removed: e, −e, e², 1/e, ±iπ, ±2iπ, i, π, ±ln 2, √2, −∞, or a rational.
 *
 * Baseline on d5f4072, measured 2026-12-01 before the 40- and 280-digit gates
 * moved onto the ball engine: this same loop accepted 25 words. Produced by
 * checking out d5f4072 and running the loop against that commit's
 * acceptsConstantProgram. The other 18 closed words are rejected there too
 * (−∞, and names whose float is not a 240-digit target).
 */
const BASELINE_ACCEPTED = 38;
const BASELINE_IDS = [
  "-1",
  "-1/2",
  "-1/2-strict",
  "-2",
  "-3",
  "-3/2",
  "-3/2-strict",
  "-3/4",
  "-4-strict",
  "-5/2",
  "-5/2-strict",
  "-i",
  "-ipi",
  "-ipi-strict",
  "0",
  "1/2",
  "1/2-alt",
  "1/2-strict",
  "1/4",
  "1/4-strict",
  "2",
  "2/5",
  "3",
  "3/2",
  "3/2-strict",
  "3/4",
  "3/5",
  "4",
  "5-strict",
  "5/2",
  "5/2-strict",
  "e",
  "i",
  "i-strict",
  "ipi",
  "ipi-strict",
  "pi",
  "pi-strict",
] as const;

function constantTarget(id: string): { re: number; im: number } | null {
  const base = id.replace(/-strict$/, "").replace(/-alt$/, "");
  const named: Record<string, [number, number]> = {
    e: [Math.E, 0],
    "-e": [-Math.E, 0],
    "e^2": [Math.E * Math.E, 0],
    "e^3": [Math.exp(3), 0],
    "1/e": [1 / Math.E, 0],
    "1/e^2": [Math.exp(-2), 0],
    sqrt_e: [Math.sqrt(Math.E), 0],
    ipi: [0, Math.PI],
    "-ipi": [0, -Math.PI],
    "2ipi": [0, 2 * Math.PI],
    "-2ipi": [0, -2 * Math.PI],
    i: [0, 1],
    "-i": [0, -1],
    "e^i": [Math.cos(1), Math.sin(1)],
    cos1: [Math.cos(1), 0],
    sin1: [Math.sin(1), 0],
    pi: [Math.PI, 0],
    tau: [2 * Math.PI, 0],
    "1/pi": [1 / Math.PI, 0],
    "1/(2pi)": [1 / (2 * Math.PI), 0],
    "2/pi": [2 / Math.PI, 0],
    "pi/2": [Math.PI / 2, 0],
    "pi/4": [Math.PI / 4, 0],
    sqrt_pi: [Math.sqrt(Math.PI), 0],
    ln_pi: [Math.log(Math.PI), 0],
    "i^i": [Math.exp(-Math.PI / 2), 0],
    "e^(pi/2)": [Math.exp(Math.PI / 2), 0],
    "e^pi": [Math.exp(Math.PI), 0],
    "pi^2": [Math.PI * Math.PI, 0],
    phi: [(1 + Math.sqrt(5)) / 2, 0],
    "1/phi": [(Math.sqrt(5) - 1) / 2, 0],
    "phi^2": [(3 + Math.sqrt(5)) / 2, 0],
    ln2: [Math.LN2, 0],
    "-ln2": [-Math.LN2, 0],
    "1/ln2": [1 / Math.LN2, 0],
    ln3: [Math.log(3), 0],
    ln4: [Math.log(4), 0],
    ln5: [Math.log(5), 0],
    ln10: [Math.log(10), 0],
    sqrt2: [Math.SQRT2, 0],
    "1/sqrt2": [Math.SQRT1_2, 0],
    sqrt3: [Math.sqrt(3), 0],
    sqrt5: [Math.sqrt(5), 0],
    sqrt6: [Math.sqrt(6), 0],
    cbrt2: [Math.cbrt(2), 0],
    "-inf": [Number.NEGATIVE_INFINITY, 0],
    "0": [0, 0],
  };
  const hit = named[base];
  if (hit) return { re: hit[0], im: hit[1] };
  const m = /^(-?\d+)(?:\/(-?\d+))?$/.exec(base);
  if (!m?.[1]) return null;
  const n = Number(m[1]);
  const d = m[2] ? Number(m[2]) : 1;
  return { re: n / d, im: 0 };
}

const checkModule: CheckModule = {
  id: 210,
  weight: 2579,
  run(ctx) {
    if (BASELINE_IDS.length !== BASELINE_ACCEPTED) {
      ctx.fail(`FAIL golf baseline list has ${BASELINE_IDS.length} ids, recorded count ${BASELINE_ACCEPTED}`);
    }
    const accepted: string[] = [];
    const programs = table.programs as Record<string, string>;
    for (const [id, word] of Object.entries(programs)) {
      if (/[xy]/.test(word)) continue;
      const target = constantTarget(id);
      if (!target) {
        ctx.fail(`FAIL golf record ${id} has no target`);
        continue;
      }
      if (acceptsConstantProgram(programNode(id), target.re, target.im)) accepted.push(id);
    }
    accepted.sort();
    if (accepted.length !== BASELINE_ACCEPTED) {
      ctx.fail(
        `FAIL golf records accepted ${accepted.length}, baseline ${BASELINE_ACCEPTED} on d5f4072`,
        accepted.join(","),
      );
    }
    const baseline = new Set<string>(BASELINE_IDS);
    const got = new Set(accepted);
    const lost = BASELINE_IDS.filter((id) => !got.has(id));
    const gained = accepted.filter((id) => !baseline.has(id));
    if (lost.length > 0 || gained.length > 0) {
      ctx.fail(`FAIL golf records lost ${lost.join(",") || "none"} gained ${gained.join(",") || "none"}`);
    }
  },
};

export default checkModule;
