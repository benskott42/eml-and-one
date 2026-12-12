import { ballExactReport } from "../ball-report";
import type { Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * log(b, −3 − 0i) is ln(−3 − 0i) / ln b, the lower-bank logarithm already
 * certified by tLn. The upper bank of log(2, −3) and log(2, −3 + 0i) stays.
 * A base that may be 1, 0 or ∞ is refused, and so is a base whose ln is not
 * a certified nonzero finite (log(1 + i, −3 − 0i)).
 *
 * Registered in check-shards.json.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/​/g, "");
}

function routes(node: Node): { app: string; wire: string } {
  const packed = packCircuit(node);
  return {
    app: cert(ballExactReport(node, {}, { maxNodes: 80_000 })),
    wire: cert(reportUnpacked(packed.tokens, packed.root, 80_000).report),
  };
}

function literal(source: string): { app: string; wire: string } {
  return routes(compileExpression(source, {}));
}

const R = "refused";
type Row = [string, { app: string; wire: string }, string | readonly string[]];

const checkModule: CheckModule = {
  id: 292,
  weight: 1383,
  run(ctx) {
    const rows: Row[] = [
      ["literal log(2,-3-0*i)", literal("log(2,-3-0*i)"), "1.584962500721 − 4.532360141827i"],
      ["literal log(0.5,-3-0*i)", literal("log(0.5,-3-0*i)"), "−1.584962500721 + 4.532360141827i"],
      ["literal log(e,-3-0*i)", literal("log(e,-3-0*i)"), "1.098612288668 − 3.14159265359i"],
      ["literal log(-2,-3-0*i)", literal("log(-2,-3-0*i)"), "−0.880005204364 − 0.543859628968i"],
      ["literal log(1+i,-3-0*i)", literal("log(1+i,-3-0*i)"), ["−2.831417043358 − 2.648219407552i", R]],
      ["literal log(2,-3+0*i)", literal("log(2,-3+0*i)"), "1.584962500721 + 4.532360141827i"],
      ["literal log(2,-3)", literal("log(2,-3)"), "1.584962500721 + 4.532360141827i"],
      ["literal log(1,-3-0*i)", literal("log(1,-3-0*i)"), R],
      ["literal log(0,-3-0*i)", literal("log(0,-3-0*i)"), [R, "−0 + 0i"]],
      ["literal log(2,-3-0*i)+1", literal("log(2,-3-0*i)+1"), "2.584962500721 − 4.532360141827i"],
      ["literal log(-2-0*i,4)", literal("log(-2-0*i,4)"), "0.092840647091 + 0.420787248416i"],
      ["literal log(-2-0*i,-3-0*i)", literal("log(-2-0*i,-3-0*i)"), "1.027154148545 + 0.123072380552i"],
      ["literal log(2,-exp(800)-0*i)", literal("log(2,-exp(800)-0*i)"), R],
    ];
    for (const [label, got, want] of rows) {
      const ok = (value: string) => (typeof want === "string" ? value === want : want.includes(value));
      if (!ok(got.app)) ctx.fail("FAIL check 292", label, "app", got.app, "want", String(want));
      if (!ok(got.wire)) ctx.fail("FAIL check 292", label, "wire", got.wire, "want", String(want));
    }
  },
};

export default checkModule;
