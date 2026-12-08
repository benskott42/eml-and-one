import { ballExactReport } from "../ball-report";
import { reportText } from "../report";
import { compileExpression } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * AC-5 closed rules (R, I, S, SR, and precision climb to 480) on all 13 unique
 * AC-5 rows (14 listing entries), both in process and over the packed wire.
 * Every pinned text is verified against 2,500-digit mpmath half-up rounding.
 */
type Ac5Row = {
  source: string;
  text: string;
  exactZero?: "re" | "im";
};

const AC5_ROWS: readonly Ac5Row[] = [
  { source: "asin(tanh((0.5)))", text: "0.480381079134", exactZero: "im" },
  { source: "asin(tanh((e)))", text: "1.439011315964", exactZero: "im" },
  { source: "sqrt(tan((3)))", text: "0.377553364538i", exactZero: "re" },
  { source: "atanh(tan((1)))", text: "0.761726221781 + 1.570796326795i" },
  { source: "asin((((0.3))^(0.5)))", text: "0.579639740364", exactZero: "im" },
  { source: "asin(ln((pi/2)))", text: "0.468538421745", exactZero: "im" },
  { source: "asin((((0.2))^(1)))", text: "0.20135792079", exactZero: "im" },
  { source: "((asin(((0.3)/(-1))))^(-1))", text: "−3.281995764655", exactZero: "im" },
  { source: "asin((((-1))^(-1)))", text: "−1.570796326795", exactZero: "im" },
  { source: "asinh(atanh((-i)))", text: "−0.903339110767i", exactZero: "re" },
  { source: "(((-5-10^(-300)*i))^(0.5))", text: "2.2360679775×10^−301 − 2.2360679775i" },
  { source: "(((((-5-10^(-300)*i))^(1)))^(0.5))", text: "2.2360679775×10^−301 − 2.2360679775i" },
  { source: "((((10^400))^(1))-asin((exp(-300))))", text: "1×10^400", exactZero: "im" },
];

/** Near-axis inputs with genuinely nonzero parts: closed rules must never emit an exact 0. */
const NO_FALSE_ZERO: ReadonlyArray<readonly [string, "re" | "im"]> = [
  ["tan(3 + 10^(-300)*i)", "im"],
  ["tanh(0.5 + 10^(-300)*i)", "im"],
  ["asin(0.5 + 10^(-300)*i)", "im"],
  ["acos(0.5 + 10^(-300)*i)", "im"],
  ["atanh(0.5 + 10^(-300)*i)", "im"],
  ["asin(1 + 10^(-300))", "im"],
  ["atanh(-i + 10^(-300))", "re"],
  ["asinh(0.5*i + 10^(-300))", "re"],
  ["sqrt(-5 - 10^(-300)*i)", "re"],
  ["sqrt(-5 - 10^(-500)*i)", "re"],
];

function evalBall(source: string, wire: boolean) {
  const node = compileExpression(source, {});
  if (!wire) return ballExactReport(node, {}, { maxNodes: 80_000 });
  const packed = packCircuit(node);
  return reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report;
}

const checkModule: CheckModule = {
  id: 198,
  weight: 10000,
  run(ctx) {
    for (const row of AC5_ROWS) {
      for (const wire of [false, true]) {
        const where = wire ? "wire" : "app";
        const r = evalBall(row.source, wire);
        const got = r.unverified ? null : reportText(r).replace(/\u200b/g, "");
        if (got !== row.text) {
          ctx.fail(`FAIL ball-ac5 ${where} ${row.source}: got ${got ?? `refused(${r.ballReason})`} want ${row.text}`);
          continue;
        }
        if (row.exactZero) {
          const part = r.parts?.[row.exactZero];
          if (!part || part.kind !== "exact" || (part.text !== "0" && part.text !== "−0")) {
            ctx.fail(`FAIL ball-ac5 ${where} ${row.source}: expected exact 0 on ${row.exactZero}, got ${JSON.stringify(part)}`);
          }
        }
      }
    }
    for (const [source, axis] of NO_FALSE_ZERO) {
      const r = evalBall(source, false);
      if (r.unverified) continue;
      const part = r.parts?.[axis];
      if (part?.kind === "exact" && (part.text === "0" || part.text === "−0")) {
        ctx.fail(`FAIL ball-ac5 false-zero ${source}: certified exact 0 on ${axis} (${reportText(r)})`);
      }
    }
  },
};

export default checkModule;
