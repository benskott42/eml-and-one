import { ballExactReport } from "../ball-report";
import { V, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * A product with an exact 0 factor was refused when the other factor's sign
 * was knowable: a proven integer past the float range (10^309), or a real
 * quotient whose enclosure was not stored ((3·π)/2). sign(0·a) is sign(a).
 * A product whose imaginary part is −0 stays refused: the screen would print +0.
 */
function text(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}

function typed(source: string): { ball: string; wire: string } {
  const node = compileExpression(source, {});
  const packed = packCircuit(node);
  return {
    ball: text(ballExactReport(node, {}, { maxNodes: 80_000 })),
    wire: text(reportUnpacked(packed.tokens, packed.root, 80_000).report),
  };
}

function bound(source: string, re: number, im: number): string {
  const node = compileExpression(source, { z: V("z") as Node });
  return text(ballExactReport(node, { z: { re, im } }, { maxNodes: 80_000 }));
}

const checkModule: CheckModule = {
  id: 235,
  weight: 800,
  run(ctx) {
    const certified: Array<[string, string]> = [
      ["0*(10^309)", "0"],
      ["(10^309)*0", "0"],
      ["0*(-(10^309))", "−0"],
      ["(-(10^309))*0", "−0"],
      ["(3*pi/2)*0", "0"],
      ["0*(3*pi/2)", "0"],
      ["(-(3*pi/2))*0", "−0"],
      ["0*(-(3*pi/2))", "−0"],
      // Same overflow, not a pure power of ten.
      ["0*(10^309+1)", "0"],
      ["0*(-(10^309+1))", "−0"],
    ];
    for (const [source, want] of certified) {
      const got = typed(source);
      if (got.ball !== want || got.wire !== want) ctx.fail("FAIL check 235", source, "want", want, "ball", got.ball, "wire", got.wire);
    }

    const refused = ["(sqrt(2)^2-2)*0", "0*exp(1000)", "(cos(2)*i)*0", "((cos(2)*i)/1)*0", "(1+i)*0", "(-1-i)*0", "(-1+i)*0"];
    for (const source of refused) {
      const got = typed(source);
      if (got.ball !== "refused" || got.wire !== "refused") ctx.fail("FAIL check 235 refused", source, got.ball, got.wire);
    }

    const kept: Array<[string, string]> = [
      ["0*cos(2)", "−0"],
      ["0*(10^300)", "0"],
      ["2^(0*(-(10^309)))", "1"],
    ];
    for (const [source, want] of kept) {
      const got = typed(source);
      if (got.ball !== want || got.wire !== want) ctx.fail("FAIL check 235 kept", source, "want", want, "ball", got.ball, "wire", got.wire);
    }

    // (z)*0 at a binding. A real ±0 is that sign. An imaginary −0 is refused.
    const rows: Array<[number, number, string]> = [
      [-2, 0, "−0"],
      [2, 0, "0"],
      [-0, 0, "−0"],
      [0, 0, "0"],
      [-1, 1, "−0"],
      [1, 1, "0"],
      [1, -1, "0"],
      [-1, -1, "refused"],
    ];
    for (const [re, im, want] of rows) {
      const got = bound("(z)*0", re, im);
      if (got !== want) ctx.fail("FAIL check 235 (z)*0", re, im, "got", got, "want", want);
    }
    const other = bound("0*(z)", -2, 0);
    if (other !== "−0") ctx.fail("FAIL check 235 0*(z)", other);
    // The sign is not read: 2 to a zero power is 1, including the refused product.
    const power = bound("2^((z)*0)", -1, -1);
    if (power !== "1") ctx.fail("FAIL check 235 power", power);
  },
};

export default checkModule;
