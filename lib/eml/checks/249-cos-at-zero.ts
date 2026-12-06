import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { reportUnpacked } from "../packed-eval";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Typed cos(x) at x = 0 refused. The field's integer 0 is the zero program
 * from its own circuit, so i·0 was not the literal zero and cos said it could
 * not verify. cos(0) is 1. A decimal zero in the field is the same program.
 * A computed zero and a sign-unknown zero stay refused.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}

function typed(source: string, x: string, y = "2", z = "3"): { app: string; wire: string } {
  const node = compileSubmission(source, x, y, z).node;
  const packed = packCircuit(node);
  return {
    app: cert(ballExactReport(node, {}, { maxNodes: 80_000 })),
    wire: cert(reportUnpacked(packed.tokens, packed.root, 80_000).report),
  };
}

function literal(source: string): { app: string; wire: string } {
  const node = compileExpression(source, {});
  const packed = packCircuit(node);
  return {
    app: cert(ballExactReport(node, {}, { maxNodes: 80_000 })),
    wire: cert(reportUnpacked(packed.tokens, packed.root, 80_000).report),
  };
}

const checkModule: CheckModule = {
  id: 249,
  weight: 400,
  run(ctx) {
    const rows: Array<[string, { app: string; wire: string }, string]> = [
      ["typed cos(x) at x=0", typed("cos(x)", "0"), "1"],
      ["typed cos(x) at x=0.0", typed("cos(x)", "0.0"), "1"],
      ["literal cos(0)", literal("cos(0)"), "1"],
      ["typed cos(x) at x=-0", typed("cos(x)", "-0"), "1"],
      ["typed cos(x) at x=1", typed("cos(x)", "1"), "0.540302305868"],
      ["typed cos(x) at x=0*(1+i)", typed("cos(x)", "0*(1+i)"), "refused"],
      ["literal cos(0.1+0.2-0.3)", literal("cos(0.1+0.2-0.3)"), "refused"],
      ["literal 0*(1-cos(0))", literal("0*(1-cos(0))"), "refused"],
    ];
    for (const [label, got, want] of rows) {
      if (got.app !== want) ctx.fail("FAIL check 249", label, "app", got.app, "want", want);
      if (got.wire !== want) ctx.fail("FAIL check 249", label, "wire", got.wire, "want", want);
    }
  },
};

export default checkModule;
