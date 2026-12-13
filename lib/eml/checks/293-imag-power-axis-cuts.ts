import Decimal from "decimal.js";
import { ballExactReport } from "../ball-report";
import type { Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * An integer power that lands on the imaginary axis keeps the I type, so
 * asinh and atan read the real zero +0 (Annex G). i^3·e^800 and i^3·10^400
 * take the existing large-y paths. For Y = |y| ≥ √2,
 * |arcosh Y − (ln 2Y − 1/(4Y²))| ≤ 1/(4Y⁴), and for w = 1/Y ≤ 1/2,
 * w ≤ artanh w ≤ w + 4w³/9. Past float range that error is below a displayed
 * digit, so the answer is ln(2Y) ± iπ/2 and π/2 ∓ i/Y.
 *
 * A real-part-negative answer for an I-typed argument fails (C9.2). A stack
 * row whose real part is untyped still refuses.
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
type Row = [string, { app: string; wire: string }, string | readonly string[], boolean];

/** A shown value whose real part is negative. A pure imaginary has real part 0. */
function negativeReal(text: string): boolean {
  const real = text.split(" ")[0] ?? "";
  return text.includes(" ") && (real.startsWith("−") || real.startsWith("-"));
}

const D = Decimal.clone({ precision: 50 });

function boundsHold(): string | null {
  const ys = [D.sqrt(2), new D(2), new D(5), new D(100), new D("1e6"), D.exp(20)];
  for (const y of ys) {
    const ar = D.acosh(y);
    const approx = D.ln(y.mul(2)).minus(new D(1).div(y.pow(2).mul(4)));
    const err = ar.minus(approx).abs();
    const lim = new D(1).div(y.pow(4).mul(4));
    if (err.gt(lim)) return `arcosh ${y.toString()} err ${err.toExponential(3)} > ${lim.toExponential(3)}`;
  }
  const ws = [new D("0.5"), new D("0.2"), new D("0.1"), new D("1e-6"), D.exp(-20)];
  for (const w of ws) {
    const at = D.atanh(w);
    const hi = w.plus(w.pow(3).mul(4).div(9));
    if (at.lt(w) || at.gt(hi)) return `artanh ${w.toString()} ${at.toString()} not in [${w.toString()}, ${hi.toString()}]`;
  }
  // The large-y paths print ln(2Y) and 1/Y. The dropped terms sit under the error bounds.
  const huge: [string, Decimal, string, string][] = [
    ["e^800", D.exp(800), "800.69314718056", "5e-12"],
    ["10^400", D.pow(10, 400), "921.727184378178", "5e-13"],
  ];
  for (const [label, y, shown, ulp] of huge) {
    const ln2y = D.ln(y.mul(2));
    const lim = new D(1).div(y.pow(4).mul(4));
    if (ln2y.minus(shown).abs().gte(ulp)) return `${label} ln(2Y) ${ln2y.toFixed(16)} vs ${shown}`;
    if (lim.gte(ulp)) return `${label} error bound ${lim.toExponential(3)} reaches a displayed digit`;
  }
  const w800 = D.exp(-800);
  const at800 = D.atanh(w800);
  const hi800 = w800.plus(w800.pow(3).mul(4).div(9));
  if (at800.lt(w800) || at800.gt(hi800)) return "artanh(e^(-800)) left its bound";
  if (w800.minus("3.667874584178e-348").abs().gte("5e-361")) return `e^(-800) ${w800.toExponential(12)}`;
  return null;
}

const checkModule: CheckModule = {
  id: 293,
  weight: 3803,
  run(ctx) {
    const bound = boundsHold();
    if (bound) ctx.fail("FAIL check 293 bound", bound);
    const rows: Row[] = [
      ["literal asinh(i^3*e^800)", literal("asinh(i^3*e^800)"), "800.69314718056 − 1.570796326795i", true],
      ["literal atan(i^3*e^800)", literal("atan(i^3*e^800)"), "1.570796326795 − 3.667874584178×10^−348i", true],
      ["literal asinh(i^3*5)", literal("asinh(i^3*5)"), "2.292431669561 − 1.570796326795i", true],
      ["literal atan(i^3*2)", literal("atan(i^3*2)"), "1.570796326795 − 0.549306144334i", true],
      ["literal asinh(i^3*e^40)", literal("asinh(i^3*e^40)"), "40.69314718056 − 1.570796326795i", true],
      ["literal asinh(-i*e^40)", literal("asinh(-i*e^40)"), "40.69314718056 − 1.570796326795i", false],
      ["literal atan(i^3*e^40)", literal("atan(i^3*e^40)"), "1.570796326795 − 4.248354255292×10^−18i", true],
      ["literal atan(-i*e^40)", literal("atan(-i*e^40)"), "1.570796326795 − 4.248354255292×10^−18i", false],
      ["literal asinh(i^5*e^800)", literal("asinh(i^5*e^800)"), "800.69314718056 + 1.570796326795i", true],
      ["literal asinh(i^7*e^800)", literal("asinh(i^7*e^800)"), "800.69314718056 − 1.570796326795i", true],
      ["literal asinh((2*i)^3)", literal("asinh((2*i)^3)"), "2.768659383314 − 1.570796326795i", true],
      ["literal atan((2*i)^3)", literal("atan((2*i)^3)"), "1.570796326795 − 0.12565721414i", true],
      ["literal asinh((i^3)*5)", literal("asinh((i^3)*5)"), "2.292431669561 − 1.570796326795i", true],
      ["literal asinh(i^3*10^400)", literal("asinh(i^3*10^400)"), "921.727184378178 − 1.570796326795i", true],
      ["literal atan(i^3*10^400)", literal("atan(i^3*10^400)"), "1.570796326795 − 1×10^−400i", true],
      ["literal asinh(i*10^400)", literal("asinh(i*10^400)"), "921.727184378178 + 1.570796326795i", true],
      ["literal atan(i*e^800)", literal("atan(i*e^800)"), "1.570796326795 + 3.667874584178×10^−348i", true],
      ["literal asinh(i^3)", literal("asinh(i^3)"), "−1.570796326795i", true],
      ["literal asinh((-0)-i*e^800)", literal("asinh((-0)-i*e^800)"), [R, "−800.69314718056 − 1.570796326795i"], false],
      ["literal asinh((exp(800)+(-i*exp(40)))-exp(800))", literal("asinh((exp(800)+(-i*exp(40)))-exp(800))"), R, false],
    ];
    for (const [label, got, want, imagTyped] of rows) {
      const ok = (value: string) => (typeof want === "string" ? value === want : want.includes(value));
      if (!ok(got.app)) ctx.fail("FAIL check 293", label, "app", got.app, "want", String(want));
      if (!ok(got.wire)) ctx.fail("FAIL check 293", label, "wire", got.wire, "want", String(want));
      if (imagTyped && got.app !== R && negativeReal(got.app)) ctx.fail("FAIL check 293 C9.2", label, got.app);
      if (imagTyped && got.wire !== R && negativeReal(got.wire)) ctx.fail("FAIL check 293 C9.2", label, got.wire);
    }
  },
};

export default checkModule;
