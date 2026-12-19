import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { maskBoundDigits } from "../exact-parts";
import { variableRpnFromNode } from "../export";
import { nodeFromRpn, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * A point on the unit circle has the real part 0 in its logarithm (zero-part.ts), and a part
 * that is only small does not.
 *
 * ln((−i)^0.5) read "(|Re| < 10^−476) − 0.785398163397i": the argument is exp(−iπ/4), whose
 * modulus is 1 because cos² + sin² = 1 for the one real angle. Each row runs typed, over the
 * wire, and as a fresh word. A modulus that differs from 1 by 10^(−600), or a log that is 0 in
 * both parts, keeps its bound.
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

/** The word alone, with none of the builders' notes: what a link or a pasted word opens. */
function fresh(source: string): { app: string; wire: string } {
  const word = variableRpnFromNode(compileExpression(source, {}), 100_000);
  return word === null ? { app: "no-word", wire: "no-word" } : routes(nodeFromRpn(word.split("")));
}

const checkModule: CheckModule = {
  id: 264,
  weight: 12000,
  run(ctx) {
    const rows: Array<[string, { app: string; wire: string }, string]> = [];
    const want: Array<[string, string]> = [
      ["ln((-i)^0.5)", "−0.785398163397i"],
      ["ln(i^0.5)", "0.785398163397i"],
      ["ln(i^(1/3))", "0.523598775598i"],
      ["ln(i^0.7)", "1.099557428756i"],
      ["ln((-i)^(-0.5))", "0.785398163397i"],
      ["ln(i^pi)", "−1.348383106635i"],
      ["ln((3+4*i)/5)", "0.927295218002i"],
      ["ln((3+4*i)/(3-4*i))", "1.854590436003i"],
      ["sqrt(ln((-i)^0.5))", "0.626657068658 − 0.626657068658i"],
      // A modulus off 1 by 10^(−600) leaves a real part of that size: it stays a bound.
      ["ln(i^0.5*(1+10^(-600)))", "(|Re| < 10^−N) + 0.785398163397i"],
      ["ln((3+4*i)/(5+10^(-600)))", "(|Re| < 10^−N) + 0.927295218002i"],
      ["ln(i^0.5+10^(-600))", "(|Re| < 10^−N) + 0.785398163397i"],
      // 0 in both parts: no sign is claimed.
      ["ln(i^0.5)+ln((-i)^0.5)", "|Re| < 10^−N, |Im| < 10^−N"],
    ];
    for (const [source, w] of want) {
      rows.push([source, typed(source), w]);
      rows.push([`word ${source}`, fresh(source), w]);
    }
    for (const [name, got, w] of rows) {
      if (got.app !== w || got.wire !== w) ctx.fail("FAIL check 264", name, "got", got.app, got.wire, "want", w);
    }
  },
};

export default checkModule;
