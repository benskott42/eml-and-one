import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { signStamped } from "../library";
import { isolateCircuit, nodeFromRpn, resetPrecisionRegistryForTests, type Node, V } from "../node";
import { compileExpression } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Values both origin/main and integ/limits-3 printed wrong, found by the route sweeps (seeds 51-60 and the
 * coordinator's list). Each row wants a refusal, or the Annex G value where one is listed, on the typed, wire,
 * loaded, fresh and keys routes. A wrong certified value is worse than a refusal.
 *
 * exp(ln(−∞)) read −∞ (exp of ∞ + πi with an exact π), where Annex G's float π gives −∞ + ∞i. A real over an imaginary
 * infinity with no recorded direction ((−3)/(i/0)) took its real zero from the gates (−0, not +0). exp(800)/(−∞) printed 0
 * for −0. The ln of an infinity off the real axis ((1−i)/0, −i/0) dropped its angle (∞ for ∞ − 0.785i). A power of an
 * infinity with a zero real part ((−0 − i∞)², (sqrt(ln 0)·(−3π/2))^(−2)) is NaN in Annex G. A word of a circuit holding
 * a refused infinity was offered, and read ∞ for ∞ + πi when loaded.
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

const literal = (source: string): { app: string; wire: string } => routes(compileExpression(source, {}));

function loaded(source: string, fresh = false): { app: string; wire: string } {
  const rpn = isolateCircuit(() => {
    const n = compileExpression(source, { x: V("x") });
    return signStamped(n) ? null : variableRpnFromNode(n, 100_000);
  });
  if (rpn === null) return { app: "no-word", wire: "no-word" };
  const tokens = Array.isArray(rpn) ? rpn : rpn.split("");
  if (fresh) resetPrecisionRegistryForTests();
  return isolateCircuit(() => {
    const item = entry(nodeFromRpn(tokens), tokens.join(""), "exact", {}, {});
    return routes(item.target ?? item.node);
  });
}

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const press1 = (name: string, a: Entry): Entry => {
  const r = pressUnary(name, a);
  return entry(r.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, r.target);
};
const press2 = (name: string, a: Entry, b: Entry): Entry => {
  const r = pressBinary(name, a, b);
  return entry(r.node, name, "exact", r.bound, r.boundNodes, r.skipAgreement, r.target);
};
const keysRow = (item: Entry): { app: string; wire: string } => routes(item.target ?? item.node);

const checkModule: CheckModule = {
  id: 284,
  weight: 300,
  run(ctx) {
    const R = "refused";
    const W = "no-word";
    // Rows that must refuse on the literal route and on every loaded word (a right value is not listed).
    const refuse = [
      "exp(ln(pi+ln(0)))",
      "exp(ln(ln(0)))",
      "exp(ln(-inf))",
      "exp(ln((ln(ln(0)))/(10^400*i)))",
      "((-sqrt(ln(0)))*0.5)^2",
      "(-sqrt(ln(0)))^2",
      "(-sqrt(ln(0)))^(-2)",
      "(sqrt(ln(0)))^(-2)",
      "(sqrt(ln(0)))^2",
      "(sqrt(ln(0)))^(-3)",
      "(sqrt(ln(0))*(-3))^(-2)",
      "((-sqrt(ln(0)))*(-3*pi/2))^(-2)",
      "((sqrt(ln(0)))*(-3*pi/2))^(-2)",
      "((sqrt(ln(0)))*(-3*pi/2))^2",
      "((sqrt(ln(0)))*(-3*pi/2))^(-1)",
      "((sqrt(ln(0)))*(-3*pi/2))^(-3)",
      "((0.5)/(-i*inf))^2",
      "exp(800)/(-inf)",
      "(-3)/(i/0)",
      "(-1)/(i/0)",
      "(-3)/(-i/0)",
      "ln((1-i)/0)",
      "ln((2-3*i)/0)",
      "ln(-i/0)",
      "ln(-i/0 + (-i))",
      "ln((ln(0)+i)+(-1-i))",
      "((-3*pi/2)-(3*pi/2))/((i/0)/(-3*pi/2))",
      // (asinh(-1))*((3*pi/2)*(-(1/0))) is a real times -inf: +inf under the real-typed ruling (PR #248), so it is not pinned as refused.
      "((1)*(-sqrt(ln(0))))*(tan(i*inf))",
      "((exp(-800))/(i*inf))*(-1-i)",
      "((-i/0)^(-1))^2",
      // A real times a product of imaginary zeros whose −0 is not followed still refuses, and never prints 0.
      "atanh(0.5)*((i-i)*(i-i))",
      "((i-i)*(i-i))*(-3)",
      "(sqrt(ln(0)))*(inf)",
      "asin(0.5)*((i*0)*(i*0))",
      "asinh(0.5)*((0*i)*(-0*i))",
      "(((0*i)*(0*i))*2)-0",
      "(i*inf)*0",
      "(inf*i)*0",
      "(-i*inf)*0",
      "0*(i*inf)",
      "(ln(0)*i)*0",
      "(1/0)*0",
      "inf*0",
    ];
    const rows: Array<[string, { app: string; wire: string }, readonly string[]]> = [];
    for (const source of refuse) {
      rows.push([`literal ${source}`, literal(source), [R]]);
      rows.push([`loaded ${source}`, loaded(source), [R, W]]);
      rows.push([`fresh ${source}`, loaded(source, true), [R, W]]);
    }
    // Imaginary zero times imaginary zero is the real −0. The terminal carries the sign, so a loaded word is not offered.
    const imagSquare = [
      "(0*i)^2",
      "asin(0.5)*((i-i)*(i-i))",
      "((i-i)*(i-i))*asinh(0.5)",
      "acos(0.5)*((i-i)*(i*0))",
      "acosh(2)*((i-i)*(i-i))",
      "0.5*((i-i)*(i-i))",
      "((i-i)*(i-i))/2",
      "(i-i)*(i-i)",
    ];
    for (const source of imagSquare) {
      rows.push([`literal ${source}`, literal(source), ["−0"]]);
      rows.push([`loaded ${source}`, loaded(source), ["−0", R, W]]);
      rows.push([`fresh ${source}`, loaded(source, true), ["−0", R, W]]);
    }
    // Values that are right and stay right (or refuse).
    const keep: Array<[string, string[]]> = [
      // A real-typed atan or asinh of a real times a real infinity is that real infinity (G.7).
      ["(atan(2))*(1/0)", ["∞", R]],
      ["(((0.5)/(-3*pi/2))-(atan(3*pi/2)))*(1/0)", ["−∞", R]],
      ["(asinh(-1))*((3*pi/2)*(-(1/0)))", ["∞", R]],
      ["(-inf)/(-0)", ["∞"]],
      ["((-0)-inf)/(-0)", ["∞"]],
      ["exp(ln(inf))", ["∞"]],
      ["ln(-inf)", ["∞ + 3.14159265359i"]],
      ["ln(1/0)", ["∞"]],
      ["5/(-inf)", ["−0"]],
      ["3/(i/0)", ["0", "0 − 0i", R]],
      ["exp(800)/inf", ["0", R]],
      ["(ln(0)*i)^(-2)", ["−0", R]],
      ["(ln(0)*i)^(-1)", ["0", R]],
      ["sqrt((-(1/0))*(pi*i))", ["∞ − ∞i", R]],
      // The ln of −∞ and of −1 reads +π above the cut, −π below, on every route.
      ["ln(-inf+0*i)", ["∞ + 3.14159265359i", R]],
      ["ln(-inf-0*i)", ["∞ − 3.14159265359i", R]],
      ["ln(-1+0*i)", ["3.14159265359i", R]],
      ["ln(-1-0*i)", ["−3.14159265359i", R]],
      ["ln(-1)", ["3.14159265359i", R]],
    ];
    for (const [source, want] of keep) {
      rows.push([`literal ${source}`, literal(source), want]);
      rows.push([`loaded ${source}`, loaded(source), [...want, W]]);
    }
    // Keys: ((-sqrt(ln 0)) · 0.5)², and the power keys over sqrt(ln 0) · (−3π/2).
    const sqrtLn0 = (): Entry => press1("sqrt", press1("ln", push("0")));
    rows.push(["keys ((-sqrt(ln 0))*0.5)^2", keysRow(press1("sqr", press2("mul", press1("minus", sqrtLn0()), push("0.5")))), [R]]);
    rows.push(["keys (-sqrt(ln 0))^2", keysRow(press1("sqr", press1("minus", sqrtLn0()))), [R]]);
    rows.push(["keys sqrt(ln 0)^2", keysRow(press1("sqr", sqrtLn0())), [R]]);
    rows.push(["keys (-3)/(i/0)", keysRow(press2("div", push("-3"), press2("div", push("i"), push("0")))), [R]]);
    rows.push(["keys exp(800)/(-inf)", keysRow(press2("div", press1("exp", push("800")), press1("minus", press2("div", push("1"), push("0"))))), [R, "−0"]]);
    for (const [label, got, want] of rows) {
      if (!want.includes(got.app)) ctx.fail("FAIL check 284", label, "app", got.app, "want", want.join(" | "));
      if (!want.includes(got.wire)) ctx.fail("FAIL check 284", label, "wire", got.wire, "want", want.join(" | "));
    }
  },
};

export default checkModule;
