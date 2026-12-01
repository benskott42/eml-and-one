import { ballExactReport } from "../ball-report";
import { formatExact, type ExactReport } from "../exact";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * ball-inv.ts meetsCut rounds the interval's ends outward (toward −∞ and +∞). It used
 * the toward-zero clone for the lower end, which moved −1 − 10^(−100) up to −1, so asin
 * and atanh missed the cut and certified an exact 0 imaginary part:
 * asin(−1 − e^(−300)) printed −π/2 (truth −π/2 + 1.01×10^(−65) i), and
 * atanh(−1 − 10^(−40)) dropped its +π/2 i. Nightly fuzz found the asin row.
 */
const ROWS: ReadonlyArray<readonly [string, string]> = [
  ["asin(((-1)-(exp(-300))))", "−1.570796326795 + 1.014711803658×10^−65i"],
  ["asin(-1-10^-100)", "−1.570796326795 + 1.414213562373×10^−50i"],
  ["atanh(-1-10^-40)", "−46.398275450161 + 1.570796326795i"],
  ["atanh(-1-10^-200)", "−230.605082889685 + 1.570796326795i"],
  ["asin(1+10^-100)", "1.570796326795 − 1.414213562373×10^−50i"],
  ["atanh(1+10^-40)", "46.398275450161 − 1.570796326795i"],
  ["acos(-1-10^-100)", "3.14159265359 − 1.414213562373×10^−50i"],
  ["asin(-1+10^-100)", "−1.570796326795"],
];

function shown(report: ExactReport): string {
  return report.unverified ? "unverified" : formatExact(report.value).replace(/​/g, "");
}

const checkModule: CheckModule = {
  id: 203,
  weight: 1000,
  run(ctx) {
    for (const [source, want] of ROWS) {
      const node = compileExpression(source, {});
      const packed = packCircuit(node);
      const app = shown(ballExactReport(node, {}, { maxNodes: 80_000 }));
      const wire = shown(reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report);
      if (app !== want) ctx.fail("FAIL check 203 app-ball", source, "got", app, "want", want);
      if (wire !== want) ctx.fail("FAIL check 203 wire-ball", source, "got", wire, "want", want);
    }
  },
};

export default checkModule;
