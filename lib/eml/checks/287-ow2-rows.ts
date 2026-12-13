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
 * More rows that main and the limits branch printed wrong, now refusals on every route they reach, and the signed zeros that
 * a finite real over a real infinity (exp(800)/inf) and an even power of a real zero ((1/ln 0)^2) are again.
 *
 * Im of exp, tan, sinh and tanh at x + 0i is a zero of the imaginary part's sign, so a quotient of it by a real zero is NaN.
 * A negation or integer power of an odd function of an imaginary number keeps a zero real part beside an infinity. A product
 * whose complex factor is itself a product ((0.5)(1 − 0i))·∞ meets that zero part too. The reciprocal of sin(π) has no sign.
 * atanh(1 − 0i) is ∞ − 0i on the keys, not the real ∞.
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
  id: 287,
  weight: 300,
  run(ctx) {
    const R = "refused";
    const W = "no-word";
    const refuse = [
      "(tan((-10^400)+(0*i)))/(-0)",
      "(tan((-10^400)+(0*i)))/0",
      "tan(10^400+0*i)/0",
      "((tan(-i*inf))^6)*(((-i*inf)^6)^6)",
      "(((-0)^(-1))^6)*((tan(-i*inf))^(-1))",
      "(-inf)*((tan(-i*inf))^(-1))",
      "((0.5)*(1-0*i))*(-(1/0))",
      "((0.5)*(1-0*i))*(1/0)",
      "(2*(1-0*i))*(-(1/0))",
      "((0.5)*(1-0*i))*inf",
      "(sin(-pi))^(-1)",
      "(sin(pi))^(-1)",
      "1/sin(-pi)",
      "(atanh(sin(pi)))^(-2)",
      "(ln(0*i))*((1/0)^6)",
      "exp((1)*(ln(-0)))",
      "(atanh(-i))*inf",
      "ln((2+0*i)/atan(-inf))",
      "sqrt((exp(800)+(0*i))/atan(-inf))",
      "atan((exp(800)+exp(800))/tan(i*inf))",
      "atan((exp(800)+(0*i))/tan(i*inf))",
      "asinh((-exp(800)+(0*i))/tan(-i*inf))",
      "(atanh(-i))*((pi/2)*(inf))",
      "((10^(-400))-(1/0))*((1+0*i)*(exp(800)))",
    ];
    const rows: Array<[string, { app: string; wire: string }, readonly string[]]> = [];
    for (const source of refuse) {
      rows.push([`literal ${source}`, literal(source), [R]]);
      rows.push([`loaded ${source}`, loaded(source), [R, W]]);
      rows.push([`fresh ${source}`, loaded(source, true), [R, W]]);
    }
    // Right values, kept or recovered (a loaded word may still refuse).
    const keep: Array<[string, string[]]> = [
      ["exp(800)/inf", ["0", R]],
      ["exp(800)/(-inf)", ["−0", R]],
      ["exp(800)/ln(0)", ["−0", R]],
      ["(1/ln(0))^2", ["0", R]],
      ["(1/inf)^2", ["0", R]],
      ["(1/ln(0))^3", ["−0", R]],
      ["tan(-i*inf)", ["−i", R]],
      ["(2*3)*inf", ["∞", R]],
      ["tan(10^400)/0", [R, "∞", "−∞"]],
    ];
    for (const [source, want] of keep) {
      rows.push([`literal ${source}`, literal(source), want]);
      rows.push([`loaded ${source}`, loaded(source), [...want, W]]);
    }
    // Keys.
    const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
    const keyRows: Array<[string, Entry]> = [
      ["(sin(-pi))^(-1)", press2("pow", press1("sin", push("-pi")), push("-1"))],
      ["1/sin(pi)", press2("div", push("1"), press1("sin", push("pi")))],
      ["(atanh(1-0*i))^2", press2("pow", press1("artanh", press2("sub", push("1"), press2("mul", push("0"), push("i")))), push("2"))],
      ["tan(10^400+0*i)/0", press2("div", press1("tan", press2("add", push("10^400"), press2("mul", push("0"), push("i")))), push("0"))],
    ];
    for (const [label, item] of keyRows) rows.push([`keys ${label}`, keysRow(item), [R]]);
    // A product of an infinity, or of a value built on one (atan(∞) is π/2), with an imaginary zero loses the zero's parts on a row:
    // a negation, square or difference after it must refuse as the typed expression does.
    const z = (): Entry => press2("mul", push("0"), push("i"));
    const imagZero = (): Entry => press2("sub", push("i"), push("i"));
    const atanInf = (): Entry => press1("arctan", push("inf"));
    const imagLn = (name: string, zero: () => Entry): Entry => press1(name, zero());
    const tanInf = (): Entry => press1("tan", press2("mul", push("i"), push("inf")));
    // A quotient by a row built on an infinity that is not a real infinity (atan(-inf), tan(i*inf)) has signed zero parts no row carries.
    const withZeroIm = (num: () => Entry): Entry => press2("add", num(), z());
    const atanNegInf = (): Entry => press1("arctan", push("-inf"));
    const infZero: Array<[string, () => Entry]> = [
      ["ln((2+0*i)/atan(-inf))", () => press1("ln", press2("div", withZeroIm(() => push("2")), atanNegInf()))],
      ["sqrt((2+0*i)/atan(-inf))", () => press1("sqrt", press2("div", withZeroIm(() => push("2")), atanNegInf()))],
      ["ln((exp(800)+0*i)/atan(-inf))", () => press1("ln", press2("div", withZeroIm(() => press1("exp", push("800"))), atanNegInf()))],
      ["sqrt((exp(800)+0*i)/atan(-inf))", () => press1("sqrt", press2("div", withZeroIm(() => press1("exp", push("800"))), atanNegInf()))],
      ["ln((exp(-800)+0*i)/atan(-inf))", () => press1("ln", press2("div", withZeroIm(() => press1("exp", push("-800"))), atanNegInf()))],
      ["ln((10^400+0*i)/atan(-inf))", () => press1("ln", press2("div", withZeroIm(() => push("10^400")), atanNegInf()))],
      ["ln((2+0*i)/(-atan(inf)))", () => press1("ln", press2("div", withZeroIm(() => push("2")), press1("minus", press1("arctan", push("inf")))))],
      ["ln((2+0*i)/atan(inf))", () => press1("ln", press2("div", withZeroIm(() => push("2")), press1("arctan", push("inf"))))],
      ["atan((exp(800)+0*i)/tan(i*inf))", () => press1("arctan", press2("div", withZeroIm(() => press1("exp", push("800"))), tanInf()))],
      ["atan((exp(800)+exp(800))/tan(i*inf))", () => press1("arctan", press2("div", press2("add", press1("exp", push("800")), press1("exp", push("800"))), tanInf()))],
      ["asinh((-exp(800)+0*i)/tan(-i*inf))", () => press1("arsinh", press2("div", withZeroIm(() => press1("minus", press1("exp", push("800")))), press1("tan", press1("minus", press2("mul", push("i"), push("inf"))))))],
      ["0/ln(i-i)", () => press2("div", push("0"), imagLn("ln", imagZero))],
      ["0/ln(0*i)", () => press2("div", push("0"), imagLn("ln", z))],
      ["0/ln(i*0)", () => press2("div", push("0"), imagLn("ln", () => press2("mul", push("i"), push("0"))))],
      ["0/(ln(i-i)*2)", () => press2("div", push("0"), press2("mul", imagLn("ln", imagZero), push("2")))],
      ["-(0/ln(i-i))", () => press1("minus", press2("div", push("0"), imagLn("ln", imagZero)))],
      ["1/ln(i-i)", () => press2("div", push("1"), imagLn("ln", imagZero))],
      ["exp(1*ln(-0))", () => press1("exp", press2("mul", push("1"), press1("ln", push("-0"))))],
      ["atanh(-i)*inf", () => press2("mul", press1("artanh", press1("minus", push("i"))), push("inf"))],
      ["ln(0*i)*(1/0)^6", () => press2("mul", press1("ln", z()), press2("pow", press2("div", push("1"), push("0")), push("6")))],
      ["tan(i*inf)*(i-i)", () => press2("mul", tanInf(), imagZero())],
      ["-(tan(i*inf)*(i-i))", () => press1("minus", press2("mul", tanInf(), imagZero()))],
      ["(tan(i*inf)*(i-i))*3", () => press2("mul", press2("mul", tanInf(), imagZero()), push("3"))],
      ["(tan(i*inf)*(i-i))-0", () => press2("sub", press2("mul", tanInf(), imagZero()), push("0"))],
      ["(atan(inf)*(0*i))^2", () => press2("pow", press2("mul", atanInf(), z()), push("2"))],
      ["-(atan(inf)*(0*i))", () => press1("minus", press2("mul", atanInf(), z()))],
      ["(atan(inf)*(0*i))-0", () => press2("sub", press2("mul", atanInf(), z()), push("0"))],
      ["-(atan(inf)*(i-i))", () => press1("minus", press2("mul", atanInf(), imagZero()))],
      ["(tan(i*inf)+1)/(i-i)", () => press2("div", press2("add", tanInf(), push("1")), imagZero())],
    ];
    for (const [label, build] of infZero) {
      const item = build();
      rows.push([`keys ${label}`, keysRow(item), [R]]);
      rows.push([`copy ${label}`, copied(item), [R, W]]);
    }
    // A row reads the same alone and after rows that marked other nodes: the marks belong to the nodes, not to the session.
    const probes: Array<[string, () => Entry]> = [
      ["((1/(-0))/-0)", () => press2("div", press2("div", push("1"), push("-0")), push("-0"))],
      ["(((-0)^8)^-2)", () => press2("pow", press2("pow", push("-0"), push("8")), push("-2"))],
      ["(1/ln(0))^2", () => press2("pow", press2("div", push("1"), press1("ln", push("0"))), push("2"))],
    ];
    const alone = probes.map(([, build]) => keysRow(build()));
    const poison: Array<() => Entry> = [
      ...infZero.map(([, build]) => build),
      () => press1("ln", push("0")),
      () => press1("sqrt", press1("ln", push("0"))),
      () => press2("div", push("1"), push("0")),
      () => press1("minus", press2("div", push("1"), push("0"))),
      () => press1("sin", push("pi")),
      () => press1("ln", z()),
      () => press1("sin", push("i")),
      () => press2("sub", push("-inf"), push("inf")),
    ];
    for (const build of poison) keysRow(build());
    probes.forEach(([label, build], k) => {
      const after = keysRow(build());
      const was = alone[k] as { app: string; wire: string };
      if (after.app !== was.app || after.wire !== was.wire) ctx.fail("FAIL check 287", `state leak ${label}`, "alone", was.app, "after", after.app);
    });
    const sq = press2("pow", press2("div", push("1"), press1("ln", push("0"))), push("2"));
    rows.push(["keys (1/ln 0)^2", keysRow(sq), ["0", R]]);
    for (const [label, got, want] of rows) {
      if (!want.includes(got.app)) ctx.fail("FAIL check 287", label, "app", got.app, "want", want.join(" | "));
      if (!want.includes(got.wire)) ctx.fail("FAIL check 287", label, "wire", got.wire, "want", want.join(" | "));
    }
  },
};

export default checkModule;
