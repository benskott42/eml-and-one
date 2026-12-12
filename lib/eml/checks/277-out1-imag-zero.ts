import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { ballExactReport } from "../ball-report";
import { isolateCircuit, type Node } from "../node";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { reportUnpacked } from "../packed-eval";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Out 1: a typed imaginary zero (±0i) keeps its sign through later arithmetic
 * (Annex G G.5.1, G.5.2, G.6.3, G.6.4). The screen of a pure imaginary zero is 0.
 * A shown real −0 is −0. 0^(i·0) stays refused: cpow(0, 0i) is unspecified.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/​/g, "");
}

function partsOf(report: ExactReport): string {
  const parts = report.parts;
  if (!parts || parts.re.kind === "bound" || parts.im.kind === "bound") return cert(report);
  return `${parts.re.text}+${parts.im.text}i`;
}

function both(node: Node): { app: string; wire: string; appParts: string; wireParts: string } {
  const packed = packCircuit(node);
  const app = ballExactReport(node, {}, { maxNodes: 80_000 });
  const wire = reportUnpacked(packed.tokens, packed.root, 80_000).report;
  return { app: cert(app), wire: cert(wire), appParts: partsOf(app), wireParts: partsOf(wire) };
}

const typed = (source: string) => both(compileExpression(source, {}));

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const unary = (name: string, a: Entry): Entry => {
  const p = pressUnary(name, a);
  return entry(p.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, p.target);
};
const binary = (name: string, a: Entry, b: Entry): Entry => {
  const p = pressBinary(name, a, b);
  return entry(p.node, name, "exact", p.bound, p.boundNodes, p.skipAgreement, p.target);
};
function keyed(build: () => Entry): { app: string; wire: string; appParts: string; wireParts: string } {
  const item = isolateCircuit(build);
  return both(item.target ?? item.node);
}

const checkModule: CheckModule = {
  id: 277,
  weight: 8000,
  run(ctx) {
    const screen: Array<[string, string]> = [
      ["cos(2)*(i*0)+1", "1"],
      ["1+cos(2)*(i*0)", "1"],
      ["(i*0)*cos(2)+1", "1"],
      ["1-i*0", "1"],
      ["-(i*0)+1", "1"],
      ["0-i*0", "0"],
      ["ln(cos(2)*(i*0))", "−∞"],
      ["ln(i*0)", "−∞"],
      ["ln(-(i*0))", "−∞"],
      ["1/(cos(2)*(i*0))", "∞i"],
      ["1/(i*0)", "−∞i"],
      ["1/(i*(-0))", "∞i"],
      ["(i*0)^(-1)", "−∞i"],
      ["(i*0)^2", "−0"],
      ["(0*i)^2", "−0"],
      ["(i*0)*(i*0)", "−0"],
      ["(i*0)*i", "−0"],
      ["(i*0)^3", "0"],
      ["(i*(-0))^3", "0"],
      ["(1+i)*(i*0)", "−0"],
      ["-(i*0)", "0"],
      ["exp(i*(-0))", "1"],
      ["exp(cos(2)*(i*0))", "1"],
      ["sqrt(i*(-0))", "0"],
      ["sqrt(i*0)", "0"],
      ["sqrt(-4+cos(2)*(i*0))", "−2i"],
      ["(0*cos(2))/i", "0"],
      ["i*(0*cos(2))", "0"],
      ["2^(i*0)", "1"],
      ["((((-i)/(-inf))*((i)+(pi/2))))", "−0"],
      ["(ln((10^(-400)))/((exp(800))/(-0)))", "0"],
      ["((i)*asin((-0)))", "−0"],
      ["((((-0)/(0.5))/asin((1e-320)))*((((3)-(10^300)))^(1)))", "−0"],
      ["((1+0*i)*((i-i)^6))^7", "0"],
      ["ln(acos(1-0*i)*((0*i)^2))", "−∞ − 3.14159265359i"],
    ];
    const parts: Array<[string, string]> = [
      ["cos(2)*(i*0)+1", "1+−0i"],
      ["ln(cos(2)*(i*0))", "−∞+−0i"],
      ["ln(-(i*0))", "−∞+−0i"],
      ["1-i*0", "1+−0i"],
      ["-(i*0)+1", "1+−0i"],
      ["0-i*0", "0+−0i"],
      ["(i*0)^2", "−0+0i"],
      ["(i*0)*i", "−0+0i"],
      ["(i*0)^3", "0+−0i"],
      ["(i*(-0))^3", "0+0i"],
      ["(1+i)*(i*0)", "−0+0i"],
      ["-(i*0)", "0+−0i"],
      ["exp(i*(-0))", "1+−0i"],
      ["sqrt(i*(-0))", "0+−0i"],
      ["sqrt(i*0)", "0+0i"],
      ["((((-i)/(-inf))*((i)+(pi/2))))", "−0+0i"],
      ["(ln((10^(-400)))/((exp(800))/(-0)))", "0+0i"],
      ["((i)*asin((-0)))", "−0+−0i"],
      ["((((-0)/(0.5))/asin((1e-320)))*((((3)-(10^300)))^(1)))", "−0+−0i"],
      ["((1+0*i)*((i-i)^6))^7", "0+0i"],
      ["ln(acos(1-0*i)*((0*i)^2))", "−∞+−3.14159265359i"],
    ];
    const refused = ["0^(i*0)", "(i*0)^i", "(i*0)^(1/2)", "1/(i-i)"];
    for (const [source, want] of screen) {
      const got = typed(source);
      if (got.app !== want || got.wire !== want) ctx.fail("FAIL check 277 screen", source, "got", got.app, got.wire, "want", want);
    }
    for (const [source, want] of parts) {
      const got = typed(source);
      if (got.appParts !== want || got.wireParts !== want) ctx.fail("FAIL check 277 parts", source, "got", got.appParts, got.wireParts, "want", want);
    }
    for (const source of refused) {
      const got = typed(source);
      if (got.app !== "refused" || got.wire !== "refused") ctx.fail("FAIL check 277 refuse", source, got.app, got.wire);
    }
    const lnCut = typed("ln(-4+cos(2)*(i*0))");
    if (!lnCut.app.includes("− 3.14159") || !lnCut.wire.includes("− 3.14159")) ctx.fail("FAIL check 277 lower ln", lnCut.app, lnCut.wire);
    const sqrtCut = typed("sqrt(-4+i*0)");
    if (sqrtCut.app !== "2i" || sqrtCut.wire !== "2i") ctx.fail("FAIL check 277 upper sqrt", sqrtCut.app, sqrtCut.wire);
    const keys: Array<[string, { app: string; wire: string; appParts: string; wireParts: string }, string]> = [
      ["keys 1+(i*0)", keyed(() => binary("add", push("1"), binary("mul", push("i"), push("0")))), "1"],
      ["keys (i*0)^2", keyed(() => binary("pow", binary("mul", push("i"), push("0")), push("2"))), "−0"],
      ["keys 1/(i*0)", keyed(() => binary("div", push("1"), binary("mul", push("i"), push("0")))), "−∞i"],
      ["keys i*asin(-0)", keyed(() => binary("mul", push("i"), unary("arcsin", push("-0")))), "−0"],
      [
        "keys (-0/0.5)/asin(1e-320)*(3-10^300)",
        keyed(() =>
          binary(
            "mul",
            binary("div", binary("div", push("-0"), push("0.5")), unary("arcsin", push("1e-320"))),
            binary("pow", binary("sub", push("3"), binary("pow", push("10"), push("300"))), push("1")),
          ),
        ),
        "−0",
      ],
      [
        "keys ((1+0*i)*((i-i)^6))^7",
        keyed(() =>
          binary(
            "pow",
            binary(
              "mul",
              binary("add", push("1"), binary("mul", push("0"), push("i"))),
              binary("pow", binary("sub", push("i"), push("i")), push("6")),
            ),
            push("7"),
          ),
        ),
        "0",
      ],
      [
        "keys ln(acos(1-0*i)*((0*i)^2))",
        keyed(() =>
          unary(
            "ln",
            binary(
              "mul",
              unary("arccos", binary("sub", push("1"), binary("mul", push("0"), push("i")))),
              binary("pow", binary("mul", push("0"), push("i")), push("2")),
            ),
          ),
        ),
        "−∞ − 3.14159265359i",
      ],
    ];
    for (const [name, got, want] of keys) {
      if (got.app !== want || got.wire !== want) ctx.fail("FAIL check 277 keys", name, "got", got.app, got.wire, "want", want);
    }
    const asinProd = keys.find(([name]) => name.startsWith("keys (-0/0.5)"))?.[1];
    if (asinProd && (asinProd.appParts !== "−0+−0i" || asinProd.wireParts !== "−0+−0i")) {
      ctx.fail("FAIL check 277 keys parts (-0/0.5)/asin(1e-320)*(3-10^300)", asinProd.appParts, asinProd.wireParts);
    }
    const pow7 = keys.find(([name]) => name.startsWith("keys ((1+0*i)"))?.[1];
    if (pow7 && (pow7.appParts !== "0+0i" || pow7.wireParts !== "0+0i")) {
      ctx.fail("FAIL check 277 keys parts ((1+0*i)*((i-i)^6))^7", pow7.appParts, pow7.wireParts);
    }
    const acosLn = keys.find(([name]) => name.startsWith("keys ln(acos"))?.[1];
    if (acosLn && (acosLn.appParts !== "−∞+−3.14159265359i" || acosLn.wireParts !== "−∞+−3.14159265359i")) {
      ctx.fail("FAIL check 277 keys parts ln(acos(1-0*i)*((0*i)^2))", acosLn.appParts, acosLn.wireParts);
    }
  },
};

export default checkModule;
