import { ballExactReport } from "../ball-report";
import { isolateCircuit, type Node } from "../node";
import { compileExpression } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * An infinity beside a finite operand that is zero or tiny by cancellation, or float-noisy.
 * `(1+i)^2/(2*i)-1+(1/0)` printed `∞ − 6.661338147751×10^−16i`: the parser glued the float
 * reading of the finite operand (exactly 0) onto the infinite sum as its other part. A finite part
 * beside an infinite part may only come from a finite operand whose value is recorded exactly
 * (a literal, an exact Gaussian rational, an exact imaginary rational or `i`). Any other finite
 * operand is not certified, so the row refuses (or prints the bare infinity when nothing can
 * touch the other part). No row prints a digit of the float residual.
 */

const R = "refused";

function cert(report: ExactReport): string {
  return report.unverified ? R : reportText(report).replace(/​/g, "");
}

function both(node: Node): { typed: string; wire: string } {
  const packed = packCircuit(node);
  return {
    typed: cert(ballExactReport(node, {}, { maxNodes: 100_000 })),
    wire: cert(reportUnpacked(packed.tokens, packed.root, 100_000).report),
  };
}

// Finite operands whose float reading is not their value, or whose zero is unsigned.
const NOISY = [
  "(1+i)^2/(2*i)-1",
  "(1+i)^2/(2*i)-i^0",
  "exp(i*pi)+1",
  "sin(pi)",
  "cos(pi/2)",
  "sqrt(2)^2-2",
  "(0.1+0.2)-0.3",
  "atan(1)*4-pi",
  "(1+i)^2-2*i",
  "sqrt(2)*sqrt(2)-2",
  "(0.1+0.2)*i-0.3*i",
  "sin(pi)*i",
  "exp(i*pi/2)-i",
  "(2^0.5)^2-2",
];

const checkModule: CheckModule = {
  id: 331,
  weight: 1500,
  run(ctx) {
    // A printed reading may be a refusal or the bare infinity. It may never carry a digit of the residual.
    const residualFree = (label: string, source: string) => {
      const r = isolateCircuit(() => both(compileExpression(source, {})));
      for (const [route, got] of [["typed", r.typed], ["wire", r.wire]] as const) {
        if (got.includes("∞") && /10\^−/.test(got)) ctx.fail("FAIL check 331", route, label, source, "residual beside infinity:", got);
      }
      if (r.typed !== r.wire) ctx.fail("FAIL check 331 route split", label, source, "typed", r.typed, "wire", r.wire);
    };
    for (const f of NOISY) {
      for (const a of ["1/0", "-1/0", "ln(0)", "-ln(0)", "(1/0)*i", "i/0", "ln(0)*i"]) {
        for (const src of [`(${f})+(${a})`, `(${a})+(${f})`, `(${a})-(${f})`, `(${f})-(${a})`, `(${f})*(${a})`, `(${a})*(${f})`, `${f}+${a}`]) residualFree("noisy-plus-inf", src);
      }
    }

    // The reported rows are refused; their finite operand is exactly 0 but its zero sign is not tracked.
    const exactRefused = (source: string) => {
      const r = isolateCircuit(() => both(compileExpression(source, {})));
      if (r.typed !== R) ctx.fail("FAIL check 331 typed", source, r.typed, "want", R);
      if (r.wire !== R) ctx.fail("FAIL check 331 wire", source, r.wire, "want", R);
    };
    // A rounded double is not the value: a part that nearly cancels would be lost.
    exactRefused("(1/0-i)+((1+1e-17)*i)");
    exactRefused("(1/0+i)-(1+1e-17)*i");
    exactRefused("((1+1e-20)*i)-(-1/0+i)");
    exactRefused("(1/0+i)-(1+2^-60)*i");
    exactRefused("(1/0+0.1*i)-0.10000000000000000001*i");
    exactRefused("(ln(0)-0.1*i)+((0.1+2^-54)*i)");
    exactRefused("-((i*(123456789+1e-17))+(-ln(0)-123456789*i))");
    exactRefused("(1/0+i)-1.0000000000000002*i");
    exactRefused("(1.00000000000000000001)-(((ln(0))*i)+0.99999999999999999999)");
    exactRefused("(((1/0-123456789*i)+(i*(123456789+1e-30)))*i)");
    exactRefused("((10^400-i)-(1/0)*i)/1+(-1/0-0.1*i)");
    exactRefused("((10^400-2*i)-(1/0)*i)*1+(-1/0-0.1*i)");
    exactRefused("((1e308*10-2*i)-(1/0)*i)/1+(-1/0-0.1*i)");
    exactRefused("(((10^400-2*i)-(1/0)*i)/1)+(1/0+2*i)");
    exactRefused("(1+i)^2/(2*i)-1+(1/0)");
    exactRefused("(1+i)^2/(2*i)-1+ln(0)");
    exactRefused("(1+i)^2/(2*i)-1+(-1/0)");
    exactRefused("(1+i)^2/(2*i)-1-(1/0)");

    // An exactly recorded finite operand still prints beside the infinity (no new over-refusal).
    const exactValue = (source: string, want: string) => {
      const r = isolateCircuit(() => both(compileExpression(source, {})));
      if (r.typed !== want) ctx.fail("FAIL check 331 typed", source, r.typed, "want", want);
      if (r.wire !== want) ctx.fail("FAIL check 331 wire", source, r.wire, "want", want);
    };
    exactValue("1/0+i", "∞ + i");
    exactValue("1/0-i", "∞ − i");
    exactValue("1/0+2*i", "∞ + 2i");
    exactValue("-1/0+i*2", "−∞ + 2i");
    exactValue("ln(0)+i", "−∞ + i");
    exactValue("(1/0+i)+(1/3*3-1)", "∞ + i");
    exactValue("(1/0+i)*3", "∞ + 3i");
    exactValue("(1/0+2*i)+(1e-20)", "∞ + 2i");
    exactValue("(1/0+2*i)+0.5*i", "∞ + 2.5i");

    // A finite real beside an off-axis infinity is combined componentwise: the infinite part stays
    // infinite and the imaginary part is the leaf's own (these printed −3π/4 and dropped the i).
    exactValue("1e-5-(1/0+2*i)", "−∞ − 2i");
    exactValue("(1/0+2*i)-1e-5", "∞ + 2i");
    exactValue("1e-20-(1/0-i)", "−∞ + i");
    exactValue("1e-20-(-1/0+i)", "∞ − i");
    exactValue("1e-5-(-1/0-3*i)", "∞ + 3i");
    exactValue("0.5*i-(1/0+2*i)", "−∞ − 1.5i");
    // A finite real proven by range (π, √2) has no part on the leaf's imaginary axis: it is absorbed.
    exactRefused("(1/0+2*i)-pi");
    exactRefused("pi-(1/0+2*i)");
    exactRefused("(-1/0-3*i)+sqrt(2)");
    // Not read exactly, or a part that would round: refused, never a digit of the float.
    exactRefused("(1/0+i)+((1+i)^2/(2*i)-1)");
    exactValue("(1/0+2*i)+1e-20*i", "∞ + 2i");
    exactRefused("(1e400)-(ln(0)+i)");
    exactRefused("(1/0+2*i)-exp(800)");
    exactRefused("(1/0+2*i)+(sqrt(2)^2-2)");
  },
};

export default checkModule;
