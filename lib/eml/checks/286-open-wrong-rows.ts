import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { signStamped } from "../library";
import { isolateCircuit, nodeFromRpn, resetPrecisionRegistryForTests, type Node, V } from "../node";
import { compileExpression } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { pressPreviewForNode } from "../presses";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Rows both origin/main and integ/limits-4 printed wrong, each now a refusal on every route it reaches (a right value is
 * kept where one is listed).
 *
 * A negative power of an infinity whose real sign no node records (−∞ − ∞) or of a non-real one (ln(−0) is −∞ + πi) is a zero
 * whose parts print +0 for −0. A complex number with a zero real part (sqrt(−4), tan(−i∞)) over a real zero has a NaN real part
 * (0/0), where the imaginary type i/0 is just ∞i. A negated root of an infinity times another infinity is NaN, as the root is.
 * On the keys a sum of infinities, a root of one and the ln of an imaginary or complex zero kept no mark, so their powers and
 * products printed an infinity or a +0 for NaN or −0; atan(i − i) and acos(1 − 0·i) are complex zeros like atan(0·i).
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

/** The word a fresh session would load from the row's copy button, read there; "no-word" where none is offered. */
function copied(item: Entry): { app: string; wire: string } {
  const preview = pressPreviewForNode(item.node);
  if (!preview || !preview.copyable) return { app: "no-word", wire: "no-word" };
  const tokens = preview.full.replace(/0/g, "E").split("");
  resetPrecisionRegistryForTests();
  return isolateCircuit(() => {
    const word = entry(nodeFromRpn(tokens), tokens.join(""), "exact", {}, {});
    return routes(word.target ?? word.node);
  });
}

const checkModule: CheckModule = {
  id: 286,
  weight: 300,
  run(ctx) {
    const R = "refused";
    const W = "no-word";
    // Rows that must refuse on the literal route and on every loaded word (a right value is not listed).
    const refuse = [
      // A negative power of an infinity with no recorded real sign, or of a non-real one.
      "(((inf)*(-pi))-(1/0))^(-1)",
      "(((inf)*(-pi))-(1/0))^(-3)",
      "((-inf)-(1/0))^(-1)",
      "((-inf)*2-inf)^(-1)",
      "(-inf-inf)^(-1)",
      "(-inf-inf)^(-5)",
      "(-inf-inf)^(-3)",
      "(ln(-0))^(-1)",
      "(ln(-0))^(-3)",
      "(ln(-0.0))^(-1)",
      "(ln(-1*0))^(-1)",
      "(ln(0*i))^(-1)",
      // A complex number with a zero real part over a real zero: 0/0 is NaN.
      "(tan(-i*inf))/(((pi*i)*(i*inf))^(-1))",
      "(tan(-i*inf))/(((pi*i)*(i*inf))^(-3))",
      "(tan(i*inf))/(((pi*i)*(i*inf))^(-1))",
      "(tan(-i*inf))/(0)",
      "(tan(-i*inf))/(-0)",
      "(sqrt(-10^400))/((-3)*(-0))",
      "(sqrt(-10^400))/((-3)*(0))",
      "(sqrt(-10^400))/(-0)",
      "(sqrt(-10^400))/(0)",
      "(sqrt(-10^400))/(0*0)",
      "(sqrt(-4))/(0)",
      "(sqrt(-4))/(-0)",
      // A negated root of an infinity times an infinity, and anything built on that product.
      "(-sqrt(ln(0)))*(-i*inf)",
      "((-sqrt(ln(0)))*(-i*inf))*((10^400*i)^2)",
      "((-sqrt(ln(0)))*(-i*inf))*(-5)",
      "((-sqrt(ln(0)))*(-i*inf))*(10^400)",
      "((-sqrt(ln(0)))*(-i*inf))*(3*i)",
      "(-sqrt(ln(0)))*(-i*inf)*(3)",
      "(-sqrt(ln(0)))*(-i*inf)*(-3)",
      "((-sqrt(ln(0)))*(-i*inf))+(2)",
      // sin i has a zero real part: over a real zero it is 0/0 there. The imaginary zero i − i has no direction to invert.
      "(sin(i))/(0)",
      "(sin(i))/(-0)",
      "(sinh(2*i))/(0)",
      "(i-i)^(-3)",
      "(i-i)^(-1)",
      // atan(i) is 0 + ∞i, a root of ∞ in shape; a number over such a root is a zero with both parts signed.
      "(atan(i))^2",
      "(atan(i))^3",
      "(sqrt(ln(-(1/0))))^(-3)",
      "(2)/(sqrt(-inf))",
      "((exp(-800))*(-10^400))/(sqrt(ln(0)))",
      // An infinity over a complex number that reads real (its imaginary part a zero of unknown sign) is NaN in its imaginary part.
      "(ln(ln(0)))/(sqrt((acos(1-0*i))-(-1)))",
      "((-3)*(-inf))/((acos(1-0*i))+(-3*pi/2))",
      // A complex infinity times itself.
      "(1-(ln(0*i)))^3",
      "(-ln(0*i))^2",
      "((-0)-(ln(0*i)))^3",
      "(ln(-inf))^(-3)",
      "(ln(-inf))^3",
      "(exp((pi)-(ln(0*i))))^(-2)",
      // Keys-only rows that the typed compile already refuses.
      "(sqrt(-inf))^2",
      "((-(1/0))^(-1))*((exp(800))/(sqrt(ln(0))))",
      "((-sqrt(ln(0)))/(exp(800)))^(-1)",
      "(ln((atan((0*i))^3))^8)",
      "(ln(atan(0*i)))^2",
      "(ln(atan(0*i)))^3",
      "(ln(atan(i-i)))^3",
      "(ln(i-i))^2",
      "(ln(sin(i-i)))^2",
      "ln(acos((1-0*i))*((0*i)^2))",
      "ln(acos((1-0*i))*(-1))",
      "ln(acos((1-0*i))*(-0))",
      "ln(acos((1-0*i))*(-1)*0)",
      "((1+0*i)*((i-i)^6))^7",
      "((1-0*i)*((i*0)^2))^7",
      "(((0*i)*(0*i))*2)-0",
    ];
    const rows: Array<[string, { app: string; wire: string }, readonly string[]]> = [];
    for (const source of refuse) {
      rows.push([`literal ${source}`, literal(source), [R]]);
      rows.push([`loaded ${source}`, loaded(source), [R, W]]);
      rows.push([`fresh ${source}`, loaded(source, true), [R, W]]);
    }
    // (0*i)^2 is the real −0 (Annex G). The sign is a refused terminal, so a loaded word is not offered.
    rows.push(["literal (0*i)^2", literal("(0*i)^2"), ["−0"]]);
    rows.push(["loaded (0*i)^2", loaded("(0*i)^2"), ["−0", R, W]]);
    rows.push(["fresh (0*i)^2", loaded("(0*i)^2", true), ["−0", R, W]]);
    // Values that are right and stay right (or refuse).
    const keep: Array<[string, string[]]> = [
      ["(-inf)^(-1)", ["−0", R]],
      ["(inf)^(-1)", ["0", R]],
      ["(-3*inf)^(-1)", ["−0", R]],
      ["(-(1/0))^(-1)", ["−0", R]],
      ["(ln(0))^(-1)", ["−0", R]],
      ["(ln(0))^(-2)", ["0", R]],
      ["(exp(800))^(-1)", ["3.667874584178×10^−348", R]],
      ["(-exp(800))^(-1)", ["−3.667874584178×10^−348", R]],
      ["(i)/(0)", ["∞i", R]],
      ["(i)/(-0)", ["−∞i", R]],
      ["(2+i)/(0)", ["∞ + ∞i", R]],
      ["(sqrt(-4))*(3)", ["6i", R]],
      ["(-sqrt(ln(0)))*(3)", ["−∞i", R]],
      ["(sqrt(ln(0)))*(3)", ["∞i", R]],
      ["tan(-i*inf)", ["−i", R]],
      // ln 1 is +0, so 0·i − atan(ln 1) is −0 + 0i.
      ["(0*i)-(atan(ln(1)))", ["−0", R]],
      ["(0*i)-(ln(1))", ["−0", R]],
      ["(-pi)*((i-i)^3)", ["0", R]],
      ["(sin(2))/(0)", ["∞", R]],
    ];
    for (const [source, want] of keep) {
      rows.push([`literal ${source}`, literal(source), want]);
      rows.push([`loaded ${source}`, loaded(source), [...want, W]]);
    }
    // Keys: the rows that only the stack keys reached, built from the presses.
    const sqrtLn0 = (): Entry => press1("sqrt", press1("ln", push("0")));
    const zeroTimesI = (): Entry => press2("mul", push("0"), push("i"));
    const oneOverZero = (): Entry => press2("div", push("1"), push("0"));
    const keyRows: Array<[string, Entry]> = [
      ["(sqrt(-inf))^2", press2("pow", press1("sqrt", push("-inf")), push("2"))],
      ["(-inf-inf)^(-1)", press2("pow", press2("sub", push("-inf"), push("inf")), push("-1"))],
      ["(exp(800)*(-inf))^(-1)", press2("pow", press2("mul", press1("exp", push("800")), push("-inf")), push("-1"))],
      ["((-(1/0))^(-1))*(exp(800)/sqrt(ln 0))", press2("mul", press2("pow", press1("minus", oneOverZero()), push("-1")), press2("div", press1("exp", push("800")), sqrtLn0()))],
      ["((-sqrt(ln 0))/exp(800))^(-1)", press2("pow", press2("div", press1("minus", sqrtLn0()), press1("exp", push("800"))), push("-1"))],
      ["(sqrt(ln 0))*(-i*inf)", press2("mul", sqrtLn0(), press1("minus", press2("mul", push("i"), push("inf"))))],
      ["tan(-i*inf)/0", press2("div", press1("tan", press1("minus", press2("mul", push("i"), push("inf")))), push("0"))],
      ["(ln(atan(0*i)^3))^8", press2("pow", press1("ln", press2("pow", press1("arctan", zeroTimesI()), push("3"))), push("8"))],
      ["(ln(atan(i-i)))^3", press2("pow", press1("ln", press1("arctan", press2("sub", push("i"), push("i")))), push("3"))],
      ["(ln(i-i))^2", press2("pow", press1("ln", press2("sub", push("i"), push("i"))), push("2"))],
      ["(sin(i))/(0)", press2("div", press1("sin", push("i")), push("0"))],
      ["(-ln(0*i))^2", press2("pow", press1("minus", press1("ln", zeroTimesI())), push("2"))],
      ["(1-ln(0*i))^3", press2("pow", press2("sub", push("1"), press1("ln", zeroTimesI())), push("3"))],
      ["(ln(-inf))^(-3)", press2("pow", press1("ln", push("-inf")), push("-3"))],
      ["(2)/(sqrt(-inf))", press2("div", push("2"), press1("sqrt", push("-inf")))],
      ["(atan(i))^2", press2("pow", press1("arctan", push("i")), push("2"))],
      [
        "ln(acos(1-0*i)*(0*i)^2)",
        press1("ln", press2("mul", press1("arccos", press2("sub", push("1"), zeroTimesI())), press1("sqr", zeroTimesI()))),
      ],
    ];
    for (const [label, item] of keyRows) rows.push([`keys ${label}`, keysRow(item), [R]]);
    // The copy button on a refused row offers no word that a fresh session reads as 0.
    const twice = press2("mul", press1("sqr", zeroTimesI()), push("2"));
    rows.push(["copy (0*i)^2*2-0", copied(press2("sub", twice, push("0"))), [R, W]]);
    for (const [label, got, want] of rows) {
      if (!want.includes(got.app)) ctx.fail("FAIL check 286", label, "app", got.app, "want", want.join(" | "));
      if (!want.includes(got.wire)) ctx.fail("FAIL check 286", label, "wire", got.wire, "want", want.join(" | "));
    }
  },
};

export default checkModule;
