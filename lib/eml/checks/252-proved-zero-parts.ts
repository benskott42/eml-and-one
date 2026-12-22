import { entry } from "../../../components/calculator/entry";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { maskBoundDigits } from "../exact-parts";
import { variableRpnFromNode } from "../export";
import { nodeFromRpn, type Node, V } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * A part that is exactly 0 prints as 0 (zero-part.ts), and a part that is only small does not.
 *
 * 4i + 0.5i read "(|Re| < 10^−475) + 4.5i" and a loaded sin(x) read
 * "0.8414… + (|Im| < 10^−476)". Both zero parts are proved from the circuit. The rows
 * below the first group have a part that is nonzero, or that no proof here covers: each
 * of those stays a bound. A value that is 0 in both parts is left as a bound too, since
 * "0" would claim the sign of a zero.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : maskBoundDigits(reportText(report).replace(/​/g, ""));
}

function routes(node: Node): { app: string; wire: string } {
  const packed = packCircuit(node);
  return {
    app: cert(ballExactReport(node, {}, { maxNodes: 80_000 })),
    wire: cert(reportUnpacked(packed.tokens, packed.root, 80_000).report),
  };
}

const typed = (source: string) => routes(compileSubmission(source, "2", "3", "4").node);

function loaded(source: string, x: string): { app: string; wire: string } {
  const word = variableRpnFromNode(compileExpression(source, { x: V("x") }), 100_000);
  if (word === null) return { app: "no-word", wire: "no-word" };
  const item = entry(nodeFromRpn(word.split("")), word, "exact", {}, { x: readScalar(x, "x") });
  return routes(item.target ?? item.node);
}

/** The word alone, with none of the builders' notes: what a link or a pasted word opens. */
function fresh(source: string): { app: string; wire: string } {
  const word = variableRpnFromNode(compileExpression(source, {}), 100_000);
  return word === null ? { app: "no-word", wire: "no-word" } : routes(nodeFromRpn(word.split("")));
}

const checkModule: CheckModule = {
  id: 252,
  weight: 12000,
  run(ctx) {
    const rows: Array<[string, { app: string; wire: string }, string]> = [
      ...(
        [
          ["4*i+0.5*i", "4.5i"],
          ["0.00005*i+4*i", "4.00005i"],
          ["(1+i)+(-1)", "i"],
          ["(1+i)/(-1-i)", "−1"],
          ["sqrt((1+i)*(1-i))", "1.414213562373"],
          ["(-2-10^(-20)*i)+(-2+10^(-20)*i)", "−4"],
          ["(10^(-236)+10^(-236)*i)^2", "2×10^−472i"],
          ["(pi+i)*(pi-i)", "10.869604401089"],
          ["(pi+i)-pi", "i"],
          ["((3*pi/2)-(pi/2))^0.5", "1.772453850906"],
          ["cos(-i*pi)", "11.591953275522"],
          ["tanh((3*pi/2)+(pi/2))", "0.99999302534"],
          ["acosh(pi/4)", "0.667457216028i"],
          ["asin((-1)+(1+i))", "0.88137358702i"],
          ["sin(1)-3*exp(-1000)", "0.841470984808"],
          ["asinh(exp(-300))-exp(-1000)", "5.148200222412×10^−131"],
          // A cancelled exact decimal is that decimal (check 270). A part no Gaussian
          // rational covers stays the bound the ball proved.
          ["((1+10^-500)-1)+i/2", "1×10^−500 + 0.5i"],
          ["(10^(-600)+i)+i", "1×10^−600 + 2i"],
          ["pi+i*10^(-600)", "3.14159265359 + (|Im| < 10^−N)"],
          ["sin(1+i*10^(-600))", "0.841470984808 + (|Im| < 10^−N)"],
          ["sqrt(4+i*10^(-600))", "2 + (|Im| < 10^−N)"],
          ["sqrt(-4+i*10^(-600))", "(|Re| < 10^−N) + 2i"],
          ["(2+i*exp(-2000))^2", "4 + (|Im| < 10^−N)"],
          // asin just past 1 has an imaginary part of about 1.4×10^(−300).
          ["asin(1+10^(-600))", "1.570796326795 + (|Im| < 10^−N)"],
          // 0 in both parts: no sign is claimed.
          ["6*i+(-6*i)", "|Re| < 10^−N, |Im| < 10^−N"],
          ["acos(pi/pi)", "|Re| < 10^−N, |Im| < 10^−N"],
        ] as const
      ).map(([source, want]): [string, { app: string; wire: string }, string] => [source, typed(source), want]),
      ["loaded sin(x) at 1", loaded("sin(x)", "1"), "0.841470984808"],
      ["loaded cos(x) at 1", loaded("cos(x)", "1"), "0.540302305868"],
      ["word ln((1+i)*(1-i))", fresh("ln((1+i)*(1-i))"), "0.69314718056"],
      ["word pow((1+i)*(1-i),0.5)", fresh("pow((1+i)*(1-i),0.5)"), "1.414213562373"],
    ];
    for (const [name, got, want] of rows) {
      if (got.app !== want || got.wire !== want) ctx.fail("FAIL check 252", name, "got", got.app, got.wire, "want", want);
    }
  },
};

export default checkModule;
