import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { seriesShortcutHeld as seriesHeld, signStamped } from "../library";
import { isolateCircuit, nodeFromRpn, resetPrecisionRegistryForTests, type Node, V } from "../node";
import { compileExpression } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { pressPreviewForNode } from "../presses";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Out 1 remaining half: follow typed imaginary zeros (±0i) through sums/differences,
 * ln, reciprocal, exp, sqrt, and lower-bank cuts (Annex G G.5.1, G.6.3, G.6.4).
 * Zero raised to a non-real zero (0^(±0·i), (0·i)^(0·i)) stays refused across every
 * route rather than certifying wrong 1 where Annex G cpow truth is NaN.
 */
const R = "refused";
const NW = "no-word";

function cert(report: ExactReport): string {
  return report.unverified ? R : reportText(report).replace(/\u200b/g, "");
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

const typed = (source: string) => both(isolateCircuit(() => compileExpression(source, {})));

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const unary = (name: string, a: Entry): Entry => {
  const p = pressUnary(name, a);
  return entry(p.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, p.target);
};
const binary = (name: string, a: Entry, b: Entry): Entry => {
  const p = pressBinary(name, a, b);
  return entry(p.node, name, "exact", p.bound, p.boundNodes, p.skipAgreement, p.target);
};

type Build = () => Entry;
const P = (text: string): Build => () => push(text);
const U = (name: string, a: Build): Build => () => unary(name, a());
const B = (name: string, a: Build, b: Build): Build => () => binary(name, a(), b());

function allRoutes(source: string, keys: Build): Record<string, string> {
  const out: Record<string, string> = {};
  const t = typed(source);
  out.typed = t.app;
  out.wire = t.wire;
  const word = isolateCircuit(() => {
    const n = compileExpression(source, { x: V("x"), y: V("y"), z: V("z") });
    return signStamped(n) || seriesHeld(n) ? null : variableRpnFromNode(n, 100_000);
  });
  if (word) {
    const tokens = Array.isArray(word) ? word : word.split("");
    const loaded = isolateCircuit(() => entry(nodeFromRpn(tokens), tokens.join(""), "exact"));
    const l = both(loaded.target ?? loaded.node);
    out.loaded = l.app;
    out["loaded-wire"] = l.wire;
    resetPrecisionRegistryForTests();
    const fresh = isolateCircuit(() => entry(nodeFromRpn(tokens), tokens.join(""), "exact"));
    out.fresh = both(fresh.target ?? fresh.node).app;
  } else {
    out.loaded = NW;
    out["loaded-wire"] = NW;
    out.fresh = NW;
  }
  const item = isolateCircuit(keys);
  const k = both(item.target ?? item.node);
  out.keys = k.app;
  out["keys-wire"] = k.wire;
  const preview = pressPreviewForNode(item.node);
  if (preview?.copyable) {
    const session = isolateCircuit(() => entry(nodeFromRpn(preview.full.replace(/0/g, "E").split("")), "word", "exact"));
    out["fresh-session"] = both(session.target ?? session.node).app;
  } else {
    out["fresh-session"] = NW;
  }
  return out;
}

const iZero: Build = B("mul", P("i"), P("0"));
const z0: Build = B("mul", P("0"), P("i"));
const negZ0: Build = B("mul", P("-0"), P("i"));
const cos2IZero: Build = B("mul", U("cos", P("2")), iZero);

const checkModule: CheckModule = {
  id: 277,
  weight: 4000,
  run(ctx) {
    const screen: Array<[string, string]> = [
      ["cos(2)*(i*0)+1", "1"],
      ["1+cos(2)*(i*0)", "1"],
      ["(i*0)*cos(2)+1", "1"],
      ["-(i*0)+1", "1"],
      ["1-i*0", "1"],
      ["0-i*0", "0 − 0i"],
      ["ln(cos(2)*(i*0))", "−∞ − 0i"],
      ["ln(i*0)", "−∞"],
      ["ln(-(i*0))", "−∞ − 0i"],
      ["1/(cos(2)*(i*0))", "∞i"],
      ["1/(i*0)", "−∞i"],
      ["1/(i*(-0))", "∞i"],
      ["1/(0*i)", "−∞i"],
      ["1/(-0*i)", "∞i"],
      ["(-1)/(cos(2)*(i*0))", "−∞i"],
      ["i/(cos(2)*(i*0))", "−∞"],
      ["exp(cos(2)*(i*0))", "1"],
      ["exp(i*(-0))", "1"],
      ["sqrt(cos(2)*(i*0))", "0 − 0i"],
      ["sqrt(i*(-0))", "0 − 0i"],
      ["sqrt(-4+cos(2)*(i*0))", "−2i"],
      ["sqrt(cos(2)*(i*0)-4)", "−2i"],
      ["asin(cos(2)*(i*0)-2)", "−1.570796326795 − 1.316957896925i"],
      ["2^(i*0)", "1"],
      ["2^(cos(2)*(i*0))", "1"],
      ["(i*0)^0", "1"],
      ["(cos(2)*(i*0))^0", "1"],
    ];
    const parts: Array<[string, string]> = [
      ["cos(2)*(i*0)+1", "1+−0i"],
      ["1+cos(2)*(i*0)", "1+−0i"],
      ["(i*0)*cos(2)+1", "1+−0i"],
      ["-(i*0)+1", "1+−0i"],
      ["0-i*0", "0+−0i"],
      ["ln(cos(2)*(i*0))", "−∞+−0i"],
      ["ln(-(i*0))", "−∞+−0i"],
      ["ln(i*0)", "−∞+0i"],
      ["exp(cos(2)*(i*0))", "1+−0i"],
      ["exp(i*(-0))", "1+−0i"],
      ["sqrt(cos(2)*(i*0))", "0+−0i"],
    ];
    for (const [source, want] of screen) {
      const got = typed(source);
      if (got.app !== want || got.wire !== want) ctx.fail("FAIL check 277 screen", source, "got", got.app, got.wire, "want", want);
    }
    for (const [source, want] of parts) {
      const got = typed(source);
      if (got.appParts !== want || got.wireParts !== want) ctx.fail("FAIL check 277 parts", source, "got", got.appParts, got.wireParts, "want", want);
    }
    const lnCut = typed("ln(-4+cos(2)*(i*0))");
    if (!lnCut.app.includes("− 3.14159") || !lnCut.wire.includes("− 3.14159")) ctx.fail("FAIL check 277 lower ln", lnCut.app, lnCut.wire);

    // 1/(i-i) stays refused (cancellation), and 0^(±0*i) / (0*i)^(0*i) refuse across every route.
    const mustRefuseTyped = ["1/(i-i)", "(-1+0*i)/(cos(2)*(i*0))", "0^(0+0*i)", "0^(0-0*i)", "0^(i-i)", "(-0)^(0*i)"];
    for (const source of mustRefuseTyped) {
      const got = typed(source);
      if (got.app !== R || got.wire !== R) ctx.fail("FAIL check 277 refuse", source, got.app, got.wire);
    }

    const nanPows: Array<[string, Build]> = [
      ["0^(0*i)", B("pow", P("0"), z0)],
      ["0^(i*0)", B("pow", P("0"), iZero)],
      ["0^(-0*i)", B("pow", P("0"), negZ0)],
      ["0^(-(0*i))", B("pow", P("0"), U("minus", z0))],
      ["0^(cos(2)*(i*0))", B("pow", P("0"), cos2IZero)],
      ["(0*i)^(0*i)", B("pow", z0, z0)],
      ["(i*0)^(i*0)", B("pow", iZero, iZero)],
    ];
    for (const [source, build] of nanPows) {
      const got = allRoutes(source, build);
      for (const [route, val] of Object.entries(got)) {
        if (val !== R && val !== NW) ctx.fail("FAIL check 277 nan-pow", source, route, "got", val, "want refused | no-word");
      }
    }
  },
};

export default checkModule;
