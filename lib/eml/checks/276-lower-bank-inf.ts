import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { shareTarget } from "../../../components/calculator/shareUrl";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { isolateCircuit, nodeFromRpn, type Node, V } from "../node";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { reportUnpacked } from "../packed-eval";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Track 9: Annex G lower-bank infinities and i·∞ quotients.
 * clog(−∞ − 0i) = +∞ − πi, csqrt(−∞ − 0i) = +0 − ∞i, and a complex zero over a
 * real zero ((0 − (−i))/0) is C(NaN, +∞) and must be refused, never ∞i.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/​/g, "");
}

function pair(node: Node): { app: ExactReport; wire: ExactReport } {
  const packed = packCircuit(node);
  return {
    app: ballExactReport(node, {}, { maxNodes: 120_000 }),
    wire: reportUnpacked(packed.tokens, packed.root, 120_000).report,
  };
}

function literal(source: string): { app: ExactReport; wire: ExactReport } {
  return pair(compileExpression(source, {}));
}

function typed(source: string, x: string): { app: ExactReport; wire: ExactReport } {
  return pair(compileSubmission(source, x, "2", "3").node);
}

function loaded(source: string, x: string): { app: string; wire: string } {
  const rpn = variableRpnFromNode(compileExpression(source, { x: V("x") }), 100_000);
  if (rpn === null) return { app: "no-word", wire: "no-word" };
  const tokens = Array.isArray(rpn) ? rpn : rpn.split("");
  const item = entry(nodeFromRpn(tokens), tokens.join(""), "exact", {}, { x: readScalar(x, "x") });
  const got = pair(item.target ?? item.node);
  return { app: cert(got.app), wire: cert(got.wire) };
}

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const unary = (name: string, a: Entry): Entry => {
  const p = pressUnary(name, a);
  return entry(p.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, p.target);
};
const binary = (name: string, a: Entry, b: Entry): Entry => {
  const p = pressBinary(name, a, b);
  return entry(p.node, name, "exact", p.bound, p.boundNodes, p.skipAgreement, p.target);
};
const keyed = (build: () => Entry): { app: ExactReport; wire: ExactReport } => {
  const item = isolateCircuit(build);
  return pair(item.target ?? item.node);
};

const R = "refused";
const LOW = "−";
const PI = "3.14159265359";
const HALF = "1.570796326795";
const THREE_Q = "2.356194490192";
const QUARTER = "0.785398163397";

function partText(report: ExactReport): string {
  const parts = report.parts;
  if (!parts || parts.re.kind === "bound" || parts.im.kind === "bound") return "";
  return `${parts.re.text}+${parts.im.text}`;
}

const checkModule: CheckModule = {
  id: 276,
  weight: 2500,
  run(ctx) {
    const text = (label: string, got: { app: ExactReport; wire: ExactReport }, want: string) => {
      const app = cert(got.app);
      const wire = cert(got.wire);
      // A refusal is allowed on a key row built on a negative-zero ln, and on (0+i)/0 (its real part is 0/0, NaN in Annex G).
      const mayRefuse = label.startsWith("keys ln(") || label === "(0+i)/0";
      if (app !== want && !(mayRefuse && app === "refused")) ctx.fail("FAIL check 276", label, "app", app, "want", want);
      if (wire !== want && !(mayRefuse && wire === "refused")) ctx.fail("FAIL check 276", label, "wire", wire, "want", want);
    };
    const parts = (label: string, got: { app: ExactReport; wire: ExactReport }, re: string, im: string) => {
      for (const [route, report] of [["app", got.app], ["wire", got.wire]] as const) {
        if (report.unverified) ctx.fail("FAIL check 276", label, route, "refused", report.ballReason ?? "");
        const gotParts = partText(report);
        if (gotParts !== `${re}+${im}`) ctx.fail("FAIL check 276", label, route, "parts", gotParts, "want", `${re}+${im}`);
      }
    };
    const refuse = (label: string, got: { app: string; wire: string }) => {
      if (got.app !== R) ctx.fail("FAIL check 276", label, "app", got.app, "want", R);
      if (got.wire !== R) ctx.fail("FAIL check 276", label, "wire", got.wire, "want", R);
    };

    // AC-LB1. clog, lower bank of a negative infinity and of a negative zero.
    text("ln(-inf-0*i)", literal("ln(-inf-0*i)"), `∞ ${LOW} ${PI}i`);
    text("ln(-inf+0*i)", literal("ln(-inf+0*i)"), `∞ + ${PI}i`);
    text("ln(inf-0*i)", literal("ln(inf-0*i)"), `∞ ${LOW} 0i`);
    parts("ln(inf-0*i) parts", literal("ln(inf-0*i)"), "∞", `${LOW}0`);
    text("ln(0-0*i)", literal("ln(0-0*i)"), `${LOW}∞ ${LOW} 0i`);
    parts("ln(0-0*i) parts", literal("ln(0-0*i)"), `${LOW}∞`, `${LOW}0`);
    const lowNeg = `${LOW}∞ ${LOW} ${PI}i`;
    // Keys used to drop 0·i and certify the upper bank. Every route that certifies
    // must agree with typed: −∞ − πi. A route that refuses is not a certificate.
    text("ln(-0-0*i)", literal("ln(-0-0*i)"), lowNeg);
    text("typed ln(x) at -0-0*i", typed("ln(x)", "-0-0*i"), lowNeg);
    text("keys ln(-0-0*i)", keyed(() => unary("ln", binary("sub", push("-0"), binary("mul", push("0"), push("i"))))), lowNeg);
    // Each C(±0, ±0) added to and subtracted from −0, both orders. IEEE addition
    // is −0 only when both real zeros are −0, and subtraction negates the right
    // real sign. The imaginary sign flips only when that complex zero is on the right.
    const zi = () => binary("mul", push("0"), push("i"));
    const neg0 = () => push("-0");
    const groups: Array<[string, () => Entry]> = [
      ["(0)+(0*i)", () => binary("add", push("0"), zi())],
      ["(0)-(0*i)", () => binary("sub", push("0"), zi())],
      ["(-0)+(0*i)", () => binary("add", neg0(), zi())],
      ["(-0)-(0*i)", () => binary("sub", neg0(), zi())],
    ];
    const wantOf = (op: "add" | "sub", group: string, complexOnRight: boolean): string => {
      const imagNeg = group.includes("-(0*i)");
      const realNeg = group.startsWith("(-0)");
      const leftRealNeg = complexOnRight ? true : realNeg;
      const rightRealNeg = complexOnRight ? realNeg : true;
      const rightSign = op === "sub" ? !rightRealNeg : rightRealNeg;
      const reNeg = leftRealNeg && rightSign;
      const imNeg = complexOnRight && op === "sub" ? !imagNeg : imagNeg;
      if (reNeg && imNeg) return `${LOW}∞ ${LOW} ${PI}i`;
      if (reNeg) return `${LOW}∞ + ${PI}i`;
      if (imNeg) return `${LOW}∞ ${LOW} 0i`;
      return `${LOW}∞`;
    };
    for (const [group, build] of groups) {
      for (const op of ["add", "sub"] as const) {
        const srcRight = `ln((-0)${op === "add" ? "+" : "-"}(${group}))`;
        text(srcRight, literal(srcRight), wantOf(op, group, true));
        text(`keys ${srcRight}`, keyed(() => unary("ln", binary(op, neg0(), build()))), wantOf(op, group, true));
        const srcLeft = `ln((${group})${op === "add" ? "+" : "-"}(-0))`;
        text(srcLeft, literal(srcLeft), wantOf(op, group, false));
        text(`keys ${srcLeft}`, keyed(() => unary("ln", binary(op, build(), neg0()))), wantOf(op, group, false));
      }
    }
    // The same two sums spelled with an explicit +0.
    for (const src of ["ln((-0)+((+0)+(0*i)))", "ln(((+0)+(0*i))+(-0))"]) text(src, literal(src), `${LOW}∞`);
    text("keys ln((-0)+((+0)+(0*i)))", keyed(() => unary("ln", binary("add", neg0(), binary("add", push("0"), zi())))), `${LOW}∞`);
    text("keys ln(((+0)+(0*i))+(-0))", keyed(() => unary("ln", binary("add", binary("add", push("0"), zi()), neg0()))), `${LOW}∞`);
    const loadedNeg = loaded("ln(x)", "-0-0*i");
    for (const [route, got] of [["loaded", loadedNeg.app], ["loaded-wire", loadedNeg.wire]] as const) {
      if (got !== lowNeg && got !== R && got !== "no-word") ctx.fail("FAIL check 276", route, "ln(x) at -0-0*i", got, "want", lowNeg);
    }
    const read = (node: Node) => cert(ballExactReport(node, {}, { maxNodes: 120_000 }));
    const submitted = compileSubmission("ln(x)", "-0-0*i", "2", "3");
    const typedItem: Entry = {
      ...entry(submitted.node, "ln(x)", "exact"),
      bound: submitted.numbers,
      source: { expr: "ln(x)" },
      fieldTexts: { x: "-0-0*i" },
    };
    const linked = shareTarget(typedItem, { x: "-0-0*i", y: "2", z: "3" }, read);
    const shareTyped = linked && "expr" in linked && linked.expr
      ? read(compileSubmission(linked.expr, linked.xText, linked.yText, linked.zText).node)
      : "no-link";
    if (shareTyped !== lowNeg) ctx.fail("FAIL check 276", "share-typed ln(x) at -0-0*i", shareTyped, "want", lowNeg);
    const keyedItem = isolateCircuit(() => unary("ln", binary("sub", push("-0"), binary("mul", push("0"), push("i")))));
    const keyLink = shareTarget(keyedItem, { x: "0", y: "2", z: "3" }, read);
    if (keyLink) {
      const opened = "expr" in keyLink && keyLink.expr
        ? read(compileSubmission(keyLink.expr, keyLink.xText, keyLink.yText, keyLink.zText).node)
        : "prog" in keyLink && keyLink.prog
          ? read(isolateCircuit(() => nodeFromRpn((keyLink.prog ?? "").split(""))))
          : "no-link";
      if (opened !== lowNeg && opened !== "no-link") ctx.fail("FAIL check 276", "share-keys ln(-0-0*i)", opened, "want", lowNeg);
    }
    text("ln(-inf-2*i)", literal("ln(-inf-2*i)"), `∞ ${LOW} ${PI}i`);
    text("ln(-inf+2*i)", literal("ln(-inf+2*i)"), `∞ + ${PI}i`);
    text("ln(3+inf*i)", literal("ln(3+inf*i)"), `∞ + ${HALF}i`);
    text("ln(3-inf*i)", literal("ln(3-inf*i)"), `∞ ${LOW} ${HALF}i`);
    text("ln(-inf+inf*i)", literal("ln(-inf+inf*i)"), `∞ + ${THREE_Q}i`);
    text("ln(inf-inf*i)", literal("ln(inf-inf*i)"), `∞ ${LOW} ${QUARTER}i`);
    text("typed ln(x) at -inf-0*i", typed("ln(x)", "-inf-0*i"), `∞ ${LOW} ${PI}i`);
    text("keys ln(-inf-0*i)", keyed(() => unary("ln", binary("sub", push("-inf"), binary("mul", push("0"), push("i"))))), `∞ ${LOW} ${PI}i`);

    // AC-LB2. csqrt.
    text("sqrt(-inf-0*i)", literal("sqrt(-inf-0*i)"), `${LOW}∞i`);
    text("sqrt(-inf+0*i)", literal("sqrt(-inf+0*i)"), "∞i");
    text("sqrt(inf-0*i)", literal("sqrt(inf-0*i)"), `∞ ${LOW} 0i`);
    parts("sqrt(inf-0*i) parts", literal("sqrt(inf-0*i)"), "∞", `${LOW}0`);
    text("sqrt(-inf-2*i)", literal("sqrt(-inf-2*i)"), `${LOW}∞i`);
    text("sqrt(3+inf*i)", literal("sqrt(3+inf*i)"), "∞ + ∞i");
    text("sqrt(3-inf*i)", literal("sqrt(3-inf*i)"), `∞ ${LOW} ∞i`);
    text("typed sqrt(x) at -inf-0*i", typed("sqrt(x)", "-inf-0*i"), `${LOW}∞i`);

    // AC-LB3. i·∞ quotients. Real +0 with imaginary −0 prints 0 − 0i, never a real −0.
    text("1/(i*inf)", literal("1/(i*inf)"), `0 ${LOW} 0i`);
    parts("1/(i*inf) parts", literal("1/(i*inf)"), "0", `${LOW}0`);
    text("1/(i*(-inf))", literal("1/(i*(-inf))"), "0");
    parts("1/(i*(-inf)) parts", literal("1/(i*(-inf))"), "0", "0");
    text("sqrt(1/(i*inf)-4)", literal("sqrt(1/(i*inf)-4)"), `${LOW}2i`);
    text("sqrt(1/(i*(-inf))-4)", literal("sqrt(1/(i*(-inf))-4)"), "2i");
    text("typed sqrt(x-4) at 1/(i*inf)", typed("sqrt(x-4)", "1/(i*inf)"), `${LOW}2i`);
    const loadedSqrt = loaded("sqrt(x-4)", "1/(i*inf)");
    if (loadedSqrt.app !== `${LOW}2i` && loadedSqrt.app !== R && loadedSqrt.app !== "no-word") {
      ctx.fail("FAIL check 276", "loaded sqrt(x-4)", loadedSqrt.app);
    }
    if (loadedSqrt.wire !== `${LOW}2i` && loadedSqrt.wire !== R && loadedSqrt.wire !== "no-word") {
      ctx.fail("FAIL check 276", "loaded sqrt(x-4) wire", loadedSqrt.wire);
    }
    parts("(2+3*i)/(i*inf)", literal("(2+3*i)/(i*inf)"), "0", `${LOW}0`);
    parts("(2+3*i)/(i*(-inf))", literal("(2+3*i)/(i*(-inf))"), `${LOW}0`, "0");
    text("(i*inf)+(-inf)", literal("(i*inf)+(-inf)"), `${LOW}∞ + ∞i`);
    text("inf-(i*inf)", literal("inf-(i*inf)"), `∞ ${LOW} ∞i`);
    text("(i*inf)-inf", literal("(i*inf)-inf"), `${LOW}∞ + ∞i`);

    // AC-LB4. Division by an infinity. Text collapses ±0 ± 0i, so the parts are the pin.
    parts("1/(-inf+0*i)", literal("1/(-inf+0*i)"), `${LOW}0`, `${LOW}0`);
    parts("1/(-inf-0*i)", literal("1/(-inf-0*i)"), `${LOW}0`, "0");
    parts("1/(0+inf*i)", literal("1/(0+inf*i)"), "0", `${LOW}0`);
    parts("1/(-0-inf*i)", literal("1/(-0-inf*i)"), `${LOW}0`, "0");
    // ln(-0) = −∞ + πi is off the axes: a zero made from it is refused.
    text("1/ln(-0)", literal("1/ln(-0)"), R);
    text("((0.1)^i)/ln(-0)", literal("((0.1)^i)/ln(-0)"), R);
    parts("(i+pi/6)/ln(0)", literal("(i+pi/6)/ln(0)"), `${LOW}0`, `${LOW}0`);
    parts("1/(-inf) stays real", literal("1/(-inf)"), `${LOW}0`, "0");

    // A pure imaginary over 0 is still an imaginary infinity. 0 − (−i) is not pure.
    text("i/0", literal("i/0"), "∞i");
    text("(-i)/0", literal("(-i)/0"), `${LOW}∞i`);
    text("(0+i)/0", literal("(0+i)/0"), "∞i");
    text("(1+i)/0", literal("(1+i)/0"), "∞ + ∞i");
    text("ln(-0)", literal("ln(-0)"), `${LOW}∞ + ${PI}i`);
    text("ln(-inf)", literal("ln(-inf)"), `∞ + ${PI}i`);
    text("sqrt(-4)", literal("sqrt(-4)"), "2i");
    text("sqrt(-4-0*i)", literal("sqrt(-4-0*i)"), `${LOW}2i`);
    text("ln(-1)", literal("ln(-1)"), `${PI}i`);

    // AC-LB6 and the post-#253 add-on. Must refuse, never a certificate.
    const mustRefuse = [
      "(i*inf)*0",
      "0*(i*inf)",
      "inf-inf",
      "inf/inf",
      "0*inf",
      "inf*0",
      "(i*inf)-(i*inf)",
      "(i*inf)/(i*inf)",
      "inf/(i*inf)",
      "ln(0)/ln(0)",
      "ln(0)-ln(0)",
      "(inf+i)/(inf+i)",
      "1/(ln(-0)-ln(-0))",
      "1/(0*(1+i))",
      "1/(i-i)",
      "(((0)-(-i))/(0))",
      "0/0",
    ];
    for (const source of mustRefuse) {
      text(source, literal(source), R);
      text(`typed ${source}`, typed(source, "0"), R);
    }
    // 1/(0*i) = −∞i and 1/(-0*i) = ∞i by Annex G (Out 1); never real ∞.
    text("1/(0*i)", literal("1/(0*i)"), `${LOW}∞i`);
    text("typed 1/(0*i)", typed("1/(0*i)", "0"), `${LOW}∞i`);
    text("1/(-0*i)", literal("1/(-0*i)"), "∞i");
    text("typed 1/(-0*i)", typed("1/(-0*i)", "0"), "∞i");
    refuse("loaded (((x)-(-i))/(0))", loaded("(((x)-(-i))/(0))", "0"));
    refuse("loaded (i*x)*0", loaded("(i*x)*0", "inf"));
    text(
      "keys (((0)-(-i))/0",
      keyed(() => binary("div", binary("sub", push("0"), unary("minus", push("i"))), push("0"))),
      R,
    );
    text("keys (i*inf)*0", keyed(() => binary("mul", binary("mul", push("i"), push("inf")), push("0"))), R);
  },
};

export default checkModule;
