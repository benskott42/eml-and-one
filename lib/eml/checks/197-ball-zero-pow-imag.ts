import { ballExactReport } from "../ball-report";
import { reportText } from "../report";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import { reportUnpacked } from "../packed-eval";
import type { CheckModule } from "./_types";

/**
 * 0^(±i), 0^(±2i), (-0)^i, and ((-0))^i have undefined phase (exp(±i·∞)) and
 * must be refused by the ball engine, both in process and on the wire.
 * Previously subBall dropped a.key on 0 − 0 and lnBalls skipped -∞ exp args,
 * wiping out the π/2 imaginary part and certifying +∞.
 */
const REFUSED: string[] = [
  "0^i",
  "0^(-i)",
  "0^(2*i)",
  "0^(-2*i)",
  "(-0)^i",
  "((-0))^i",
  // A power of a non-real infinity (check 334).
  "(ln(0)*i)^3",
  "exp(ln(0)*i)",
];

const KEPT: Array<[string, string]> = [
  ["ln(0)*i", "−∞i"],
  ["ln(0)/0", "−∞"],
  ["0^2", "0"],
  ["0^(-1)", "∞"],
  ["(-0)^(-1)", "−∞"],
];

function evalBall(source: string, wire: boolean) {
  const node = compileExpression(source, {});
  if (!wire) return ballExactReport(node, {}, { maxNodes: 80_000 });
  const packed = packCircuit(node);
  return reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report;
}

const checkModule: CheckModule = {
  id: 197,
  weight: 5000,
  run(ctx) {
    for (const source of REFUSED) {
      for (const wire of [false, true]) {
        const r = evalBall(source, wire);
        const where = wire ? "wire" : "app";
        if (!r.unverified) {
          ctx.fail(`FAIL ball zero-pow-imag ${where} ${source}: certified ${reportText(r)}, want refused`);
        }
      }
    }
    for (const [source, want] of KEPT) {
      for (const wire of [false, true]) {
        const r = evalBall(source, wire);
        const where = wire ? "wire" : "app";
        const got = r.unverified ? null : reportText(r).replace(/\u200b/g, "");
        if (got !== want) {
          ctx.fail(`FAIL ball zero-pow-imag control ${where} ${source}: got ${got ?? "refused"} want ${want}`);
        }
      }
    }
  },
};

export default checkModule;
