import { ballExactReport } from "../ball-report";
import { isolateCircuit, type Node } from "../node";
import { compileExpression } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Rows that printed a wrong value (truths from mpmath / Annex G): an infinity's sign lost below a sum,
 * the bank past ±1 lost for 1 + 10^(−300) and for a cancelled imaginary part beside an overflowed real,
 * arctan of acos(exp(800)), powers of a complex infinity, and signs of zero quotients and products.
 */
const R = "refused";

const cert = (report: ExactReport): string => (report.unverified ? R : reportText(report).replace(/\u200b/g, ""));

function both(node: Node): [string, string] {
  const packed = packCircuit(node);
  return [cert(ballExactReport(node, {}, { maxNodes: 100_000 })), cert(reportUnpacked(packed.tokens, packed.root, 100_000).report)];
}

// [source, the one value or refusal it may read]
const ROWS: [string, string][] = [
  ["((-1/0+i)*1e300)-(2^53+1)", R],
  ["((-1/0+i)*1e10)-1", R],
  ["((-1/0+i)*5)-1", "−∞ + 5i"],
  ["sqrt(-i*acos(1+10^-300))", R],
  ["sqrt(-i*acos(1+10^-20))", R],
  ["acos(1+10^-300)", "−1.414213562373×10^−150i"],
  ["atan(acos(exp(800)+0.1))*2", "3.14159265359 − 0.002497837089i"],
  ["atan(acos(exp(800)))*2", "3.14159265359 − 0.002497837089i"],
  ["sqrt(-((sqrt(10^800)-i)+i))", R],
  ["acosh(sqrt(-((sqrt(10^800)-i)+i)))", R],
  ["2*atanh(-((sqrt(10^800)-i)+i))+1", R],
  ["sqrt(-((exp(800)-i)+i))", R],
  ["sqrt((exp(800)-i)+i)", "5.221469689764×10^173"],
  ["0^ln(-0.0*i)", R],
  ["0.5^log((i*2)-(i*2))", R],
  ["0.5^ln(i*0)", R],
  ["0^ln(0)", "∞"],
  ["0.5^ln(0)", "∞"],
  ["e^ln(0*i)", "0"],
  ["(2*i)/((1/0)*i)", R],
  ["(-2*i)/((1/0)*i)", R],
  ["-2/((1/0)*i)", R],
  ["2*i/(i/0)", "0"],
  ["(0)^ln((0.1+0.2)*i-0.3*i)", R],
  ["2^ln(0*i)", "0"],
  ["-1e-5/(-1/0-i)", "0 − 0i"],
  ["1e-5/(-1/0+i)", "−0"],
  ["0.001/(-1/0+i)", "−0"],
  ["1e5/(-1/0+i)", "−0"],
  ["(-exp(800))*((0.1+0.2)*i-0.3*i)", "0 − 0i"],
  ["(-2)*((0.1+0.2)*i-0.3*i)", "0 − 0i"],
  // Conventions kept: π is exact, so sin(π) is 0.
  ["log(i*sin(pi))", "−∞"],
  ["atan(ln(i*sin(pi)))", "−1.570796326795"],
];

const checkModule: CheckModule = {
  id: 333,
  weight: 3000,
  run(ctx) {
    for (const [source, want] of ROWS) {
      const [typed, wire] = isolateCircuit(() => both(compileExpression(source, {})));
      if (typed !== want) ctx.fail("FAIL check 333 typed", source, typed, "want", want);
      // A wire read may refuse what the typed circuit reads; it may not read anything else.
      if (wire !== want && wire !== R) ctx.fail("FAIL check 333 wire", source, wire, "want", want);
    }
  },
};

export default checkModule;
