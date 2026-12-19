import { ballExactReport } from "../ball-report";
import { isolateCircuit } from "../node";
import { compileExpression } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/** Zero signs: odd functions of i over ∞, 0/√(−1), and ln of zeros below the cut. */
const R = "refused";

const cert = (report: ExactReport): string => (report.unverified ? R : reportText(report).replace(/\u200b/g, ""));

const TYPED: [string, string][] = [
  ["asin(i)/inf", "0"],
  ["asin(2*i)/inf", "0"],
  ["asin(i/2)/inf", "0"],
  ["asinh(i/2)/inf", "0"],
  ["atan(i/2)/inf", "0"],
  ["tan(i)/inf", "0"],
  ["asin(-i)/inf", "0 − 0i"],
  ["1/(asin(i)/inf)", R],
  ["ln(0/sqrt(-1)+0)", "−∞ − 0i"],
  ["0/sqrt(-1)", "0 − 0i"],
  ["1/(0/sqrt(-1))", "∞i"],
  ["ln(exp(-i*pi))", "−3.14159265359i"],
  ["sqrt(exp(-i*pi))", "−i"],
  ["ln(-ln(-1)*0)", R],
  ["ln((-ln(-1))*0)", R],
  ["ln(exp(-i*pi)*0)", R],
  ["ln(exp(-sqrt(-1)*pi/2)*0)", R],
  // Plain inputs beside them read as before.
  ["i*inf", "∞i"],
  ["ln(0*i)", "−∞"],
  ["ln(i*0)", "−∞"],
  ["ln(0*(-1))", "−∞ + 3.14159265359i"],
  ["ln(-0)", "−∞ + 3.14159265359i"],
  ["exp(-i*pi)+1", "0"],
  ["cos(exp(-i*pi)*0)", "1"],
];

const checkModule: CheckModule = {
  id: 335,
  weight: 2000,
  run(ctx) {
    for (const [source, want] of TYPED) {
      const [typed, wire] = isolateCircuit(() => {
        const node = compileExpression(source, {});
        const packed = packCircuit(node);
        return [cert(ballExactReport(node, {}, { maxNodes: 100_000 })), cert(reportUnpacked(packed.tokens, packed.root, 100_000).report)];
      });
      if (typed !== want) ctx.fail("FAIL check 335 typed", source, typed, "want", want);
      if (wire !== want && wire !== R) ctx.fail("FAIL check 335 wire", source, wire, "want", want);
    }
  },
};

export default checkModule;
