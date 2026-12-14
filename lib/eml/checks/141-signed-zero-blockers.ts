import { ballExactReport } from "../ball-report";
import { exactReport, formatExact } from "../exact";
import { compileExpression } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Signed zeros from the PR #131 review and the open-items doc. Truth is IEEE:
 * (−1)·0 = −0, and a sign that depends on an untracked imaginary zero is refused.
 * Each row is checked in process and through the worker wire.
 * 0/i and 0·(1/i) are the tracked imaginary −0: a refused terminal whose ball
 * screen is 0 − 0i (parts 0/−0).
 */
const REFUSED = "unverified";
const rows: Array<[string, string]> = [
  // A cap-erased tiny keeps its sign: −10^(−500) is negative.
  ["((-(10^(-500)))*0)^3", "−0"],
  ["1/(((-(10^(-500)))*0)^3)", "−∞"],
  ["0*(0-10^(-500))", "−0"],
  ["(0-10^(-500))*0", "−0"],
  ["0*(10^(-500))", "0"],
  // (−0)·(−0) is +0, and +0 over a negative real is −0.
  ["((-0)*(-0))/(-(exp(0.5)^2))", "−0"],
  ["((-0)*(-0))/((-pi)^3)", "−0"],
  ["((-0)*(-0))/(-(10^(-400)))", "−0"],
  ["((-0)*(-0))/(-(2^(-1100)))", "−0"],
  ["0/(-(exp(0.5)^2))", "−0"],
  ["(-0)/(-(exp(0.5)^2))", "0"],
  ["-(0*(exp(0.5)^2))", "−0"],
  ["((-1)*0)*(exp(0.5)^2)", "−0"],
  // A real over ±∞ is a signed zero.
  ["atan(1/ln(0))", "−0"],
  ["1/ln(0)", "−0"],
  ["(-2)/(-ln(0))", "−0"],
  // ±∞ meets atan and a finite real summand.
  ["atan(1/0)", "1.570796326795"],
  ["atan(1/(0*sin(1)))", "1.570796326795"],
  ["atan(1/(-0))", "−1.570796326795"],
  ["atan(ln(0))", "−1.570796326795"],
  ["2.5*atan(0^(1/3-1))", "3.926990816987"],
  ["exp(1/0-2)", "∞"],
  ["exp((-0)^(-2/3)+(1/3-1)*3)", "∞"],
  ["2-1/0", "−∞"],
  ["(1/0)-(1/0)", "undefined"],
  // Complex zeros: refused unless every algorithm and grouping agrees.
  // (cos(2)·i)+0 is +0 + ci with c < 0, and +0 times it is +0 whatever its real zero's sign.
  ["((cos(2)*i)+0)*0", "0"],
  ["(i*0)*(1/i)", REFUSED],
  ["arcosh(-1)", "3.14159265359i"],
  ["cos(2)*((i*0)/1)", REFUSED],
  ["cos(2)*((i*0)^1)", REFUSED],
  ["cos(2)*((i*0)+0)", REFUSED],
  ["(0*cos(2))/i", REFUSED],
  ["((cos(2)*i)/1)*0", REFUSED],
  ["0/(-i)", REFUSED],
  // Followed imaginary zeros. 1/(+0i) is −∞i. ln(−0i) is −∞ with imag −0, and
  // formatExact prints that imag zero as −∞. The ball screen keeps the −0 (check 277).
  ["1/(i*0)", "−∞i"],
  ["ln(-(i*0))", "−∞"],
  ["i*0", "0"],
  ["0*(2*i)", "0"],
  ["cos(0)", "1"],
];

function shown(report: ReturnType<typeof exactReport>): string {
  return report.unverified ? REFUSED : formatExact(report.value);
}

function ballScreen(report: ExactReport): { text: string; parts: string } {
  const parts = report.parts;
  if (report.unverified || !parts || parts.re.kind === "bound" || parts.im.kind === "bound") return { text: REFUSED, parts: "" };
  return { text: reportText(report).replace(/\u200b/g, ""), parts: `${parts.re.text}/${parts.im.text}` };
}

const checkModule: CheckModule = {
  id: "signed-zero-blockers",
  weight: 1500,
  run(ctx) {
    for (const [source, want] of rows) {
      const node = compileExpression(source, {});
      const exact = shown(exactReport(node, {}, { maxNodes: 80_000 }));
      if (exact !== want) ctx.fail("FAIL signed zero exact", source, exact, "want", want);
      const packed = packCircuit(node);
      const wire = shown(reportUnpacked(packed.tokens, packed.root, undefined, undefined, undefined, "point").report);
      if (wire !== want) ctx.fail("FAIL signed zero wire", source, wire, "want", want);
    }

    // I(−0) is a refused terminal, so the point report stays unverified. The ball
    // screen, in process and on the wire, is 0 − 0i with parts 0/−0.
    for (const source of ["0*(1/i)", "0/i"]) {
      const node = compileExpression(source, {});
      const packed = packCircuit(node);
      const point = shown(exactReport(node, {}, { maxNodes: 80_000 }));
      const pointWire = shown(reportUnpacked(packed.tokens, packed.root, undefined, undefined, undefined, "point").report);
      const app = ballScreen(ballExactReport(node, {}, { maxNodes: 80_000 }));
      const wire = ballScreen(reportUnpacked(packed.tokens, packed.root, 80_000).report);
      if (point !== REFUSED || pointWire !== REFUSED || app.text !== "0 − 0i" || app.parts !== "0/−0" || wire.text !== "0 − 0i" || wire.parts !== "0/−0") {
        ctx.fail("FAIL imag zero I(-0)", source, "point", point, pointWire, "ball", app.text, app.parts, "wire", wire.text, wire.parts);
      }
    }
  },
};

export default checkModule;
