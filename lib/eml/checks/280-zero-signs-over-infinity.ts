import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { isolateCircuit, nodeFromRpn, type Node, V } from "../node";
import { pressPreviewForNode } from "../presses";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { reportUnpacked } from "../packed-eval";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * The sign of a zero that a quotient or a sum leaves, per Annex G, where no range or float carries it.
 *
 * A finite real over ±∞ is ±0 by the sign of the quotient, and a numerator with no range of its own
 * (10^400, 3π/2, (π/6)^0.5) was read through the quotient word, which prints 0: (3π/2)/(−∞) and
 * 10^400/(3/(−0)) read 0 for −0, and (−π/2)/(−∞) read −0 for 0. Over a product with −∞ the factor's
 * sign is its exact sign. ln(0)/(π/2) is −∞ again, so its reciprocal is −0. A real −0 plus an
 * imaginary zero keeps its sign ((−i)·0 + (−0) is −0 − 0i, (i·0) − 0 is −0 + 0i), as does an
 * imaginary times a zero complex difference ((i·10^−100)(z − z) is −0 + 0i). A finite non-real
 * number over an infinity makes a zero whose parts' signs are not followed ((0 − i)/ln(0) is
 * −0 + 0i, (a/(1+i))/atan(i) is −0 − 0i): refused. Each row wants the Annex G value or a refusal.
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

function typed(source: string, x: string): { app: string; wire: string } {
  return routes(compileSubmission(source, x, "2", "3").node);
}

function literal(source: string): { app: string; wire: string } {
  return routes(compileExpression(source, {}));
}

const unary = (name: string, a: Entry): Entry => {
  const p = pressUnary(name, a);
  return entry(p.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, p.target);
};

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const binary = (name: string, a: Entry, b: Entry): Entry => {
  const p = pressBinary(name, a, b);
  return entry(p.node, name, "exact", p.bound, p.boundNodes, p.skipAgreement, p.target);
};

/** Rows pushed and pressed inside one circuit, as the route sweep does. */
const keyed = (build: () => Entry): { app: string; wire: string } => {
  const item = isolateCircuit(build);
  return routes(item.target ?? item.node);
};

function loaded(source: string, x: string): { app: string; wire: string } {
  const rpn = variableRpnFromNode(compileExpression(source, { x: V("x") }), 100_000);
  if (rpn === null) return { app: "no-word", wire: "no-word" };
  const tokens = Array.isArray(rpn) ? rpn : rpn.split("");
  const item = entry(nodeFromRpn(tokens), tokens.join(""), "exact", {}, { x: readScalar(x, "x") });
  return routes(item.target ?? item.node);
}



const R = "refused";
type Row = [string, { app: string; wire: string }, string | readonly string[]];
const neg = (a: Entry): Entry => unary("minus", a);
const div = (a: Entry, b: Entry): Entry => binary("div", a, b);
const mul = (a: Entry, b: Entry): Entry => binary("mul", a, b);
const threePiHalf = (): Entry => div(mul(push("3"), push("pi")), push("2"));

const checkModule: CheckModule = {
  id: 280,
  weight: 200,
  run(ctx) {
    const rows: Row[] = [];
    const want = (label: string, got: { app: string; wire: string }, w: string | readonly string[]) => rows.push([label, got, w]);
    // The numerator has no range: 10^400, 3π/2 and (π/6)^0.5. The sign is the quotient's.
    for (const [src, w] of [
      ["(10^400)/((3)/(-0))", "−0"],
      ["(3*pi/2)/(-inf)", "−0"],
      ["(3*pi/2)/(inf)", "0"],
      ["(10^400)/(-inf)", "−0"],
      ["(10^400)/(inf)", "0"],
      ["(0-10^400)/(-inf)", "0"],
      ["(0-10^400)/(inf)", "−0"],
      ["(-3*pi/6)/(-inf)", "0"],
      ["(-3*pi/6)/(inf)", "−0"],
      ["((pi/6)^0.5)/(-inf)", "−0"],
      ["((pi/6)^0.5)/((-inf)*(inf))", ["−0", R]],
      ["exp(pi/6)/((-inf)*(3*pi/2))", "−0"],
      ["exp(pi/6)/((-inf)*(-3*pi/2))", "0"],
      ["5/(-inf)", "−0"],
      ["5/(inf)", "0"],
    ] as const) want(`literal ${src}`, literal(src), w);
    want("literal (ln(0)/(pi/2))^(-1)", literal("(ln(0)/(pi/2))^(-1)"), "−0");
    want("literal (ln(0)/(-pi/2))^(-1)", literal("(ln(0)/(-pi/2))^(-1)"), "0");
    want("literal ln(0)/(pi/2)", literal("ln(0)/(pi/2)"), "−∞");
    want("literal 1/(ln(0)/(pi/2))", literal("1/(ln(0)/(pi/2))"), "−0");
    want("typed (3*pi/2)/x at x=-inf", typed("(3*pi/2)/x", "-inf"), ["−0", R]);
    want("typed (10^400)/x at x=3/(-0)", typed("(10^400)/x", "3/(-0)"), ["−0", R]);
    want("loaded (3*pi/2)/x at x=-inf", loaded("(3*pi/2)/x", "-inf"), ["−0", R, "no-word"]);
    want("loaded (10^400)/x at x=-inf", loaded("(10^400)/x", "-inf"), ["−0", R, "no-word"]);
    want("loaded x+(-i)*0 at x=-0", loaded("x+(-i)*0", "-0"), ["−0", R, "no-word"]);
    want("loaded (x-i)/ln(0) at x=0", loaded("(x-i)/ln(0)", "0"), [R, "no-word"]);
    // Keys.
    want("keys (3*pi/2)/(-inf)", keyed(() => div(threePiHalf(), neg(push("inf")))), ["−0", R]);
    want("keys 10^400/(3/(-0))", keyed(() => div(binary("pow", push("10"), push("400")), div(push("3"), push("-0")))), ["−0", R]);
    want("keys exp(pi/6)/((-inf)*(3*pi/2))", keyed(() => div(unary("exp", div(push("pi"), push("6"))), mul(neg(push("inf")), threePiHalf()))), ["−0", R]);
    // A real −0 beside an imaginary zero.
    for (const [src, w] of [
      ["((-i)*(0))+(-0)", "−0"],
      ["(i*0)-0", "−0"],
      ["-0+i*0", "−0"],
      ["(-0)+(i-i)", "−0"],
      ["((-i)*(0))+0", "0 − 0i"],
      ["(0)+(-0)", "0"],
      ["(-0)+(-0)", "−0"],
      ["((1+10^(-16))*(10^(-100)*i))*((10^(-236)+10^(-236)*i)-(10^(-236)+10^(-236)*i))", "−0"],
      ["i*((10^(-236)+10^(-236)*i)-(10^(-236)+10^(-236)*i))", "−0"],
    ] as const) want(`literal ${src}`, literal(src), w);
    want("keys (-i)*0+(-0)", keyed(() => binary("add", mul(neg(push("i")), push("0")), push("-0"))), ["−0", R]);
    want("keys (i*0)-0", keyed(() => binary("sub", mul(push("i"), push("0")), push("0"))), ["−0", R]);
    // A finite non-real number over an infinity: a zero whose parts' signs are not followed.
    for (const src of [
      "((0)-(i))/(ln(0))",
      "(acosh((pi/2))/(1+i))/atan((i))",
      "((i)+(3*pi/2))/((0)+(-inf))",
    ]) want(`literal ${src}`, literal(src), src.startsWith("(acosh((pi/2))/(1+i))/atan") ? ["−0", R] : "−0");
    want("literal (1+i)/atan(i)", literal("(1+i)/atan(i)"), ["0 − 0i", R]);
    want("keys (0-i)/ln(0)", keyed(() => div(binary("sub", push("0"), push("i")), unary("ln", push("0")))), "−0");
    want("keys (acosh(pi/2)/(1+i))/atan(i)", keyed(() => div(div(unary("arcosh", div(push("pi"), push("2"))), binary("add", push("1"), push("i"))), unary("arctan", push("i")))), ["−0", R]);
    // A complex number with both parts nonzero over a real infinity is part by part (G.5.1).
    want("literal (1+i)/(-inf)", literal("(1+i)/(-inf)"), "−0");
    want("literal (1+i)/(inf)", literal("(1+i)/(inf)"), "0");
    want("literal (2-3*i)/(-inf)", literal("(2-3*i)/(-inf)"), "−0");
    want("literal (-1+i)/(-inf)", literal("(-1+i)/(-inf)"), "0 − 0i");
    want("literal (-(pi/6)^0.5)/(inf)", literal("(-(pi/6)^0.5)/(inf)"), "−0");
    // A real over an imaginary infinity is an imaginary zero whose real part is not +0 ((3π/2)/(−√ln 0) has −0).
    for (const src of [
      "((pi/6)^(-0.5))/(-sqrt(ln(0)))",
      "((pi/6)^0.5)/(-sqrt(ln(0)))",
      "(3*pi/2)/(-sqrt(ln(0)))",
      "(0.1)/(-sqrt(ln(0)))",
      "ln((-3*pi/2)/((-ln(0))*i)+((-i)*0-0))",
      "(exp(800))/((1-i)*ln(0))",
    ]) {
      want(`literal ${src}`, literal(src), R);
      want(`keys-free typed ${src}`, typed(src, "0"), R);
    }
    for (const src of ["(3*pi/2)/(-sqrt(ln(x)))", "(0.1)/(-sqrt(ln(x)))", "(pi/6)^0.5/(-sqrt(ln(x)))", "ln((-3*pi/2)/((-ln(x))*i)+((-i)*0-0))"]) {
      want(`loaded ${src} at x=0`, loaded(src, "0"), [R, "no-word"]);
    }
    want("keys (3*pi/2)/(-sqrt(ln(0)))", keyed(() => div(threePiHalf(), neg(unary("sqrt", unary("ln", push("0")))))), R);
    want("keys 0.1/(-sqrt(ln(0)))", keyed(() => div(push("0.1"), neg(unary("sqrt", unary("ln", push("0")))))), R);
    want("literal 1/(1/(pi*i-pi*i))", literal("1/(1/(pi*i-pi*i))"), "refused");
    // Controls: a value, not a zero, and a real over a real infinity, stay.
    want("literal (1+i)/(-inf)+1", literal("(1+i)/(-inf)+1"), "1");
    want("literal exp((1+i)/(-inf))", literal("exp((1+i)/(-inf))"), "1");
    want("literal i/(-inf)", literal("i/(-inf)"), "0");
    want("literal 1/(-inf)", literal("1/(-inf)"), "−0");
    for (const [label, got, w] of rows) {
      const ok = (value: string) => (typeof w === "string" ? value === w : w.includes(value));
      if (!ok(got.app)) ctx.fail("FAIL check 280", label, "app", got.app, "want", String(w));
      if (!ok(got.wire)) ctx.fail("FAIL check 280", label, "wire", got.wire, "want", String(w));
    }
    // A refused zero is not a word to copy.
    const refusedKey = isolateCircuit(() => div(binary("sub", push("0"), push("i")), unary("ln", push("0"))));
    if (pressPreviewForNode(refusedKey.node)?.copyable) ctx.fail("FAIL check 280 copyable keys (0-i)/ln(0)");
  },
};

export default checkModule;
