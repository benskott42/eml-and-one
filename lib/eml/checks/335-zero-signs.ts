import { isolateCircuit } from "../node";
import { ballExactReport } from "../ball-report";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import type { CheckModule } from "./_types";

/** Zero signs that printed wrong are refused: odd functions of i over ∞, and ln of zeros below the cut. */
const R = "refused";

const cert = (report: ExactReport): string => (report.unverified ? R : reportText(report).replace(/\u200b/g, ""));

const TYPED: [string, string][] = [
  ["asin(i)/inf", R],
  ["asin(2*i)/inf", R],
  ["atan(i/2)/inf", R],
  ["tan(i)/inf", R],
  ["ln((-ln(-1))*0)", R],
  ["ln(exp(-sqrt(-1)*pi/2)*0)", R],
  // Plain inputs beside them read as before.
  ["i*inf", "∞i"],
  ["inf*i", "∞i"],
  ["ln(0*i)", "−∞"],
  ["ln(i*0)", "−∞"],
  ["ln(0/sqrt(-1)+0)", "−∞"],
  ["exp(-i*pi)*5+0", "−5"],
  ["2+((exp(-i*pi)+(-5))+0)", "−4"],
];

const checkModule: CheckModule = {
  id: 335,
  weight: 2000,
  run(ctx) {
    for (const [source, want] of TYPED) {
      const got = isolateCircuit(() => cert(ballExactReport(compileExpression(source, {}), {}, { maxNodes: 100_000 })));
      if (got !== want) ctx.fail("FAIL check 335", source, got, "want", want);
    }
  },
};

export default checkModule;
