import { ballExactReport } from "../ball-report";
import { factsOf } from "../facts";
import { isolateCircuit, type Node } from "../node";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { reportUnpacked } from "../packed-eval";
import { packCircuit, unpackCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * A quotient by i − i, over the page and over the worker wire.
 *
 * i − i is the imaginary zero: imaginary minus imaginary stays imaginary (Annex G.5.1),
 * so 1/(i − i) is a real over 0i, an infinity on the imaginary axis, not the real ∞ the
 * wire printed. The page refused (the zero's type is not followed into a quotient); the
 * wire printed ∞, and the fuzz expression ((10^−100·i)·(10^−236 + 10^−236·i))/((10^−100·i) −
 * (10^−100·i)) printed −∞ + ∞i there. The wire dropped the imaginary-rational fact that
 * marks i − i as imaginary, so the same gates were read as a real zero. The fact now
 * travels, and both routes refuse. A quotient by a real 1 − 1 is a real ∞ on both.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/​/g, "");
}

function routes(source: string): { app: string; wire: string } {
  const node = compileExpression(source, {});
  const packed = packCircuit(node);
  return {
    app: cert(ballExactReport(node, {}, { maxNodes: 80_000 })),
    wire: cert(reportUnpacked(packed.tokens, packed.root, 80_000).report),
  };
}

const checkModule: CheckModule = {
  id: 263,
  weight: 100,
  run(ctx) {
    const R = "refused";
    const rows: Array<[string, string]> = [
      ["1/(i-i)", R],
      ["-1/(i-i)", R],
      ["1/(2*i-2*i)", R],
      ["3/(i/2-i/2)", R],
      ["(1+i)/(i-i)", R],
      ["1/(i-i)+1", R],
      ["sqrt(1/(i-i))", R],
      ["(((10^(-100)*i)*(10^(-236)+10^(-236)*i))/((10^(-100)*i)-(10^(-100)*i)))", R],
      ["1/(1-1)", "∞"],
      ["ln(i-i)", "−∞"],
      ["2/(i-i+1)-2", "0"],
    ];
    for (const [source, want] of rows) {
      const got = routes(source);
      if (got.app !== want) ctx.fail("FAIL check 263", source, "app", got.app, "want", want);
      if (got.wire !== want) ctx.fail("FAIL check 263", source, "wire", got.wire, "want", want);
    }
    // The imaginary-rational fact survives the wire, zero included.
    const node = compileExpression("i-i", {});
    if (factsOf(node).imagRational === undefined) ctx.fail("FAIL check 263 compile fact", "i-i has no imaginary rational");
    const packed = packCircuit(node);
    const back = isolateCircuit((): Node => unpackCircuit(packed.tokens, packed.root));
    const q = factsOf(back).imagRational;
    if (!q || q.n !== BigInt(0)) ctx.fail("FAIL check 263 wire fact", "i-i lost its imaginary rational", String(q?.n));
  },
};

export default checkModule;
