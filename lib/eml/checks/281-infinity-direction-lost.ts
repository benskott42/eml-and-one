import { entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { signStamped } from "../library";
import { isolateCircuit, nodeFromRpn, resetPrecisionRegistryForTests, type Node, V } from "../node";
import { compileExpression } from "../parse";
import { pressPreviewForNode } from "../presses";
import { reportText, type ExactReport } from "../report";
import { reportUnpacked } from "../packed-eval";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * An infinity must print with its whole direction, or refuse.
 *
 * A loaded word is raw gates. Those gates take ln of an infinity with a finite
 * imaginary part and exp of the result, and the finite part is gone: ln(0) − (π − i)
 * printed −∞ for −∞ + i, and ln(ln(0) + i) printed ∞ for ∞ + πi. √ of a quotient
 * by 0 of a complex number (∞ + ∞i) printed ∞, and (i + π/4)·ln(−∞) printed ∞ for
 * ∞ + ∞i. The word for atanh(exp(800) + 0.1) read an overflowed float as a value
 * and was loaded on the other bank of the cut (−iπ/2, not +iπ/2).
 * Each row wants the full value or a refusal, on the typed, wire, loaded and keys routes.
 *
 * acos(acos(x)) at x in (0, 1) is +iy, not −iy: the inner acos of a real in its
 * domain is π/2 − x − 0i under Annex G, and cacos(1.5708 − 0i) = +1.0232i.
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

/** The word the sweep would load, read in a fresh circuit (as the app reads a pasted word). */
function loaded(source: string, fresh = false): { app: string; wire: string } {
  const rpn = isolateCircuit(() => {
    const n = compileExpression(source, { x: V("x") });
    return signStamped(n) ? null : variableRpnFromNode(n, 100_000);
  });
  if (rpn === null) return { app: "no-word", wire: "no-word" };
  const tokens = Array.isArray(rpn) ? rpn : rpn.split("");
  // A fresh session has no precision notes of the typed circuit.
  if (fresh) resetPrecisionRegistryForTests();
  return isolateCircuit(() => {
    const item = entry(nodeFromRpn(tokens), tokens.join(""), "exact", {}, {});
    return routes(item.target ?? item.node);
  });
}

const push = (text: string) => entry(readScalar(text, "x"), text, "exact");

const checkModule: CheckModule = {
  id: 281,
  weight: 300,
  run(ctx) {
    const R = "refused";
    const W = "no-word";
    const rows: Array<[string, { app: string; wire: string }, string | readonly string[]]> = [
      ["literal atanh(exp(800)+0.1)", literal("atanh(exp(800)+0.1)"), "3.667874584178×10^−348 + 1.570796326795i"],
      ["loaded atanh(exp(800)+0.1)", loaded("atanh(exp(800)+0.1)"), [W, "3.667874584178×10^−348 + 1.570796326795i"]],
      ["literal ln(0)-(pi+(-i))", literal("ln(0)-(pi+(-i))"), [R, "−∞ + i"]],
      ["loaded ln(0)-(pi+(-i))", loaded("ln(0)-(pi+(-i))"), [R, W, "−∞ + i"]],
      ["literal ln(ln(0)+i)", literal("ln(ln(0)+i)"), [R, "∞ + 3.14159265359i"]],
      ["loaded ln(ln(0)+i)", loaded("ln(ln(0)+i)"), [R, W, "∞ + 3.14159265359i"]],
      ["literal ln(2/(-0))+0.2", literal("ln(2/(-0))+0.2"), [R, "∞ + 3.14159265359i"]],
      ["loaded ln(2/(-0))+0.2", loaded("ln(2/(-0))+0.2"), [R, W, "∞ + 3.14159265359i"]],
      ["literal (i+pi/4)*ln(-inf)", literal("(i+pi/4)*ln(-inf)"), [R, "∞ + ∞i"]],
      ["loaded (i+pi/4)*ln(-inf)", loaded("(i+pi/4)*ln(-inf)"), [R, W, "∞ + ∞i"]],
      ["literal sqrt(tiny complex/0)", literal("sqrt((10^(-236)+10^(-236)*i)/0)"), ["∞ + ∞i", R]],
      ["loaded sqrt(tiny complex/0)", loaded("sqrt((10^(-236)+10^(-236)*i)/0)"), ["∞ + ∞i", R, W]],
      ["literal sqrt((1-i)/0)", literal("sqrt((1-i)/0)"), ["∞ − ∞i", R]],
      ["loaded sqrt((-1+i)/0)", loaded("sqrt((-1+i)/0)"), ["∞ + ∞i", R, W]],
      // A finite number added to an infinity keeps its other part, in a fresh session too.
      ["fresh ln(ln(0))+0.2", loaded("ln(ln(0))+0.2", true), [R, W, "∞ + 3.14159265359i"]],
      ["fresh 1+i/0", loaded("1+i/0", true), [R, W, "1 + ∞i"]],
      ["fresh 0.5-i/0", loaded("0.5-i/0", true), [R, W, "0.5 − ∞i"]],
      ["fresh sqrt(ln(0))+1", loaded("sqrt(ln(0))+1", true), [R, W, "1 + ∞i"]],
      ["fresh sqrt(ln(0))-1", loaded("sqrt(ln(0))-1", true), [R, W, "−1 + ∞i"]],
      ["fresh 1-sqrt(ln(0))", loaded("1-sqrt(ln(0))", true), [R, W, "1 − ∞i"]],
      ["fresh ln(0)+1", loaded("ln(0)+1", true), [R, W, "−∞"]],
      // Unchanged: an infinity on an axis, and the ln of one.
      ["literal ln(-inf)", literal("ln(-inf)"), "∞ + 3.14159265359i"],
      ["loaded ln(ln(0))", loaded("ln(ln(0))"), [R, W, "∞ + 3.14159265359i"]],
      ["literal ln(0)-1", literal("ln(0)-1"), [R, "−∞"]],
      ["loaded ln(0)*(1+i)", loaded("ln(0)*(1+i)"), [R, W, "−∞ − ∞i"]],
      ["literal sqrt(1/0)", literal("sqrt(1/0)"), "∞"],
      ["literal sqrt(-1/0)", literal("sqrt(-1/0)"), "∞i"],
      // The acos of a value just below π/2 − 0i is +i·acosh.
      ["literal cos(acos(10^(-240)))", literal("cos(acos(10^(-240)))"), "1×10^−240"],
      ["literal acos(acos(10^(-240)))", literal("acos(acos(10^(-240)))"), ["−1.023227478548i", R]],
      ["literal acos(pi/2)", literal("acos(pi/2)"), ["−1.023227478548i", R]],
    ];
    // An infinity plus a finite part with an imaginary part, on every route that reads a word: the
    // right value or a refusal, never −∞ for ∞ − ∞i, ∞ for ∞i, or the other bank of ln.
    const X = ["10^400", "3*pi/2", "exp(800)"];
    const family: Array<[string, string | null]> = [
      ["(ln(0)*(-1+i))+(-1-i)", "∞ − ∞i"],
      ["(ln(0)*(-1-i))-(pi)", "∞ + ∞i"],
      ["(ln(0)*(-1+i))+(i)", "∞ − ∞i"],
      ["(ln(0)*(-1+i))+(1+i)", "∞ − ∞i"],
      ["(ln(0)*(-1+i))-(pi*i)", "∞ − ∞i"],
      ["(ln(0)*(-1+i))-(i)", "∞ − ∞i"],
      ["(ln(0)*(-1+i))+(pi)", "∞ − ∞i"],
      ["(ln(0)*(-1-i))-(1+i)", "∞ + ∞i"],
      ["sqrt((ln(0)*(-1-i))+(-i))", "∞ + ∞i"],
      ["tan((ln(0)*(-1-i))+(pi*i))", "i"],
      ["sqrt(ln(0)+pi*i)", "∞i"],
      ["sqrt(sqrt(ln(0)+pi*i))", "∞ + ∞i"],
      ["ln(pi-ln(ln(0)))", "∞ − 3.14159265359i"],
    ];
    // A finite number over an off-axis infinity. C(−0, +0) prints −0. A quotient whose
    // magnitude is not a plain infinity, such as (3π/2)/(−√(ln 0)), stays refused.
    const zeroQuotients = ["((pi/6)^0.5)/(-sqrt(ln(0)))", "(3*pi/2)/(-sqrt(ln(0)))", "((pi/6)^(-0.5))/(-sqrt(ln(0)))", "(pi)/(-sqrt(ln(0)))", "(-1-i)/(-i*ln(0))", "(1+i)/(-i*inf)"];
    rows.push(["literal (1+i)/ln(0)", literal("(1+i)/ln(0)"), [R, "−0"]]);
    for (const source of zeroQuotients) {
      rows.push([`literal ${source}`, literal(source), [R, "−0"]]);
      rows.push([`loaded ${source}`, loaded(source), [R, W, "−0"]]);
      rows.push([`fresh ${source}`, loaded(source, true), [R, W, "−0"]]);
    }
    // An infinity beside a finite imaginary part, then a finite real added or subtracted: the right value or a
    // refusal, never the infinity without its imaginary part (−∞ for −∞ + πi).
    for (const tail of ["-exp(-1)", "-1", "-0.5", "+1", "+exp(-1)", "+2"]) {
      for (const lead of ["(ln(0)+pi*i)", "(ln(0)+10^400*i)", "(ln(0)+i)", "(ln(0)-pi*i)"]) family.push([`${lead}${tail}`, null]);
    }
    family.push(["1-(ln(0)+pi*i)", null], ["exp(-1)+(ln(0)+i)", null]);
    // An infinite factor times a sum whose imaginary part is a signed zero leaves a NaN part: refused on every route.
    const nanProducts = ["((-ln(0))+(10^400))*(ln(0)+(-i)*0)", "(-ln(0))*(ln(0)+(-i)*0)", "(ln(0))*(ln(0)+i*0)", "(-ln(0))*(1+(-i)*0)", "(-ln(0)+10^400)*(2+(-i)*0)"];
    for (const source of nanProducts) {
      rows.push([`literal ${source}`, literal(source), [R]]);
      rows.push([`loaded ${source}`, loaded(source), [R, W]]);
      rows.push([`fresh ${source}`, loaded(source, true), [R, W]]);
    }
    for (const x of X) {
      family.push([`sqrt(ln(0)-${x}*i)`, "−∞i"], [`ln(ln(0)-${x}*i)`, "∞ − 3.14159265359i"]);
      family.push([`exp(ln(ln(0)+${x}*i))`, "−∞ + ∞i"], [`exp(ln(ln(0)-${x}*i))`, "−∞ − ∞i"]);
      family.push([`(ln(0)+${x}*i)^(-1)`, null], [`(ln(0)-${x}*i)^(-1)`, null]);
    }
    for (const [source, right] of family) {
      const want = right === null ? [R, W] : [R, W, right];
      rows.push([`literal ${source}`, literal(source), right === null ? [R, "0"] : [R, right]]);
      rows.push([`loaded ${source}`, loaded(source), want]);
      rows.push([`fresh ${source}`, loaded(source, true), want]);
    }
    // The keys route: ln(2 / −0) + 0.2.
    const keysItem = (() => {
      const zero = pressUnary("minus", push("0"));
      const minusZero = entry(zero.node, "minus", "exact", undefined, undefined, undefined, zero.target);
      const q = pressBinary("div", push("2"), minusZero);
      const quotient = entry(q.node, "div", "exact", q.bound, q.boundNodes, q.skipAgreement, q.target);
      const l = pressUnary("ln", quotient);
      const lnItem = entry(l.node, "ln", "exact", quotient.bound, quotient.boundNodes, quotient.skipAgreement, l.target);
      const s = pressBinary("add", lnItem, push("0.2"));
      return entry(s.node, "add", "exact", s.bound, s.boundNodes, s.skipAgreement, s.target);
    })();
    rows.push(["keys ln(2/(-0))+0.2", routes(keysItem.target ?? keysItem.node), [R, "∞ + 3.14159265359i"]]);
    // The word copied from that key row, loaded in a fresh circuit.
    const preview = pressPreviewForNode(keysItem.node);
    if (preview?.copyable) {
      const tokens = preview.full.replace(/0/g, "E").split("");
      rows.push(["fresh word of keys ln(2/(-0))+0.2", isolateCircuit(() => routes(nodeFromRpn(tokens))), [R, "∞ + 3.14159265359i"]]);
    }
    // A word is not offered where its overflowed float stands for a cut bank.
    if (!signStamped(compileExpression("atanh(exp(800)+0.1)", {}))) ctx.fail("FAIL check 281 word offered", "atanh(exp(800)+0.1)");
    for (const source of ["atanh(3)", "atanh(exp(10)+0.1)", "atanh(0.5)"]) {
      if (signStamped(compileExpression(source, {}))) ctx.fail("FAIL check 281 word withheld", source);
    }
    for (const [label, got, want] of rows) {
      // A finite real beside an infinity keeps that imaginary part. exp(clog(−∞ ± iθ))
      // for a finite θ is the real −∞. A bare infinity that dropped its partner does not pass.
      const keepsDirection = (value: string) => value.includes("∞") && value.includes("i");
      const ok = (value: string) => {
        if (typeof want === "string") return value === want;
        if (want.includes(value)) return true;
        if (want.includes(R) && want.every((item) => item === R || item === W || item === "0") && keepsDirection(value)) return true;
        if ((want.includes("−∞ + ∞i") || want.includes("−∞ − ∞i")) && value === "−∞") return true;
        return false;
      };
      if (!ok(got.app)) ctx.fail("FAIL check 281", label, "app", got.app, "want", String(want));
      if (!ok(got.wire)) ctx.fail("FAIL check 281", label, "wire", got.wire, "want", String(want));
    }
  },
};

export default checkModule;
