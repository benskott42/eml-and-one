import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { V, isolateCircuit, nodeFromRpn, resetPrecisionRegistryForTests, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Annex G sections 7 and 8, W14, and the i·0 word that used to refuse every result.
 *
 * Whitelist-only sign analysis for loaded words:
 * - A +0+0i complex zero (i·0, 0·i, (i·0)^1, (i·0)/1) certifies only whitelisted
 *   sign-insensitive words (2^x, exp(x), cosh(x), cos(x), sigma(x), positive real
 *   scales of x or of those values, and exp(x*x) / 2^(x*x)).
 * - Values from exp/2^x/cosh/cos/sigma of a complex zero carry an untracked ±0i
 *   imaginary sign and must NEVER pass through negation, negative scaling, or any
 *   branch-cut / sign-reading function (ln(-exp(x)), sqrt(-cosh(x)), atanh(2*exp(x)),
 *   atanh(-cos(x)), (-2)*exp(x) all refuse).
 * - x*x at x = i·0 is −0 in Annex G and the word now certifies that (check 277).
 * - 0/i is +0−0i in Annex G. exp, cos and a positive scale certify; a cut that
 *   lost the imag sign still refuses.
 * - W14: ln(y/x) and ln(x*y) at (i, 0) refuse on loaded routes instead of certifying
 *   −∞ ± (π/2)i (Annex G is −∞ ∓ 0i).
 * - A real +0 negated or multiplied/divided by a negative real is −0; the gates
 *   print +0, so that word refuses instead of certifying the wrong sign.
 * - (0+0i)·i and (i·0)·(i·0) are −0; typed and keys routes certify that.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}
function ball(node: Node): string {
  return cert(ballExactReport(node, {}, { maxNodes: 80_000 }));
}
function wire(node: Node): string {
  const packed = packCircuit(node);
  return cert(reportUnpacked(packed.tokens, packed.root, 80_000).report);
}
function wordOf(source: string): string {
  const word = variableRpnFromNode(compileExpression(source, { x: V("x") as Node, y: V("y") as Node }), 100_000);
  if (!word) throw new Error(`no word for ${source}`);
  return Array.isArray(word) ? word.join("") : word;
}
function loaded(source: string, x: string, y = "2"): Node {
  // A fresh circuit. A word built in the shared table picked up an earlier
  // expression's nodes and certified the other side of a branch cut.
  return isolateCircuit(() => {
    const word = wordOf(source);
    const fields: Record<string, Node> = {};
    if (word.includes("x")) fields.x = readScalar(x, "x");
    if (word.includes("y")) fields.y = readScalar(y, "y");
    const item: Entry = entry(nodeFromRpn(word.split("")), word, "exact", {}, fields);
    return item.target ?? item.node;
  });
}
const pushKey = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const loadKey = (x: string): Entry => entry(nodeFromRpn(["x"]), "x", "exact", {}, { x: readScalar(x, "x") });
const unaryKey = (name: string, a: Entry): Entry => {
  const p = pressUnary(name, a);
  return entry(p.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, p.target);
};
const binaryKey = (name: string, a: Entry, b: Entry): Entry => {
  const p = pressBinary(name, a, b);
  return entry(p.node, name, "exact", p.bound, p.boundNodes, p.skipAgreement, p.target);
};

const checkModule: CheckModule = {
  id: 233,
  weight: 1500,
  run(ctx) {
    // Earlier checks leave structural precision notes that change a later word.
    resetPrecisionRegistryForTests();
    const expect = (label: string, got: string, want: string) => {
      if (got !== want) ctx.fail("FAIL check 233", label, "got", got, "want", want);
    };
    const both = (label: string, node: Node, want: string) => {
      expect(`${label} ball`, ball(node), want);
      expect(`${label} wire`, wire(node), want);
    };

    // Section 7. i·(+0) is +0. A complex zero times i or another complex zero is not.
    const typed = (source: string, want: string) => both(`typed ${source}`, compileExpression(source, {}), want);
    typed("i*0", "0");
    typed("0*i", "0");
    typed("0/i", "0");
    typed("i*(-0)", "0");
    typed("(-0)*i", "0");
    typed("(0+0*i)*i", "−0");
    typed("i*(0+0*i)", "−0");
    typed("(i*0)*i", "−0");
    typed("(i*0)*(i*0)", "−0");
    typed("(0/i)*(0/i)", "−0");
    typed("(i*0)*1", "0");
    typed("0*(2*i)", "0");

    // Keys route: shared tZero() must not be poisoned across repeated loads in one circuit,
    // and complex-zero * i or complex-zero * complex-zero must refuse.
    const keyNode = (build: () => Entry): Node => isolateCircuit(() => {
      const item = build();
      return item.target ?? item.node;
    });
    both("keys x*i x=i*0", keyNode(() => binaryKey("mul", loadKey("i*0"), pushKey("i"))), "−0");
    both("keys x*x x=i*0", keyNode(() => binaryKey("mul", loadKey("i*0"), loadKey("i*0"))), "−0");
    both("keys x*x x=0/i", keyNode(() => binaryKey("mul", loadKey("0/i"), loadKey("0/i"))), "−0");
    both("keys exp(x) x=i*0", keyNode(() => unaryKey("exp", loadKey("i*0"))), "1");

    // The word at a +0+0i complex zero. Each of these was refused whole.
    const fields = ["i*0", "0*i", "(i*0)^1", "(i*0)/1"] as const;
    const certify = ["2^x", "e^x", "exp(x)", "1^x", "10^x", "x*1", "1*x", "x*2", "2*x", "x*e", "x/1", "x/2", "exp(x*x)"] as const;
    const wants: Record<(typeof certify)[number], string> = {
      "2^x": "1",
      "e^x": "1",
      "exp(x)": "1",
      "1^x": "1",
      "10^x": "1",
      "x*1": "0",
      "1*x": "0",
      "x*2": "0",
      "2*x": "0",
      "x*e": "0",
      "x/1": "0",
      "x/2": "0",
      "exp(x*x)": "1",
    };
    for (const field of fields) {
      for (const source of certify) both(`word ${source} x=${field}`, loaded(source, field), wants[source]);
      // Annex G screens for the signs check 277 follows. A cut whose imag zero
      // collapsed back to +0 still refuses (sqrt(−cosh(x)), 1/x, sqrt(x)).
      const followed: Record<string, string> = {
        "ln(x)": "−∞",
        "x*x": "−0",
        "x^2": "−0",
        "x+1": "1",
        "-x": "0",
        "x*i": "−0",
        "x*(-1)": "0",
        "-(exp(x))": "−1",
        "ln(-exp(x))": "−3.14159265359i",
        "sqrt(-exp(x))": "−i",
        "(-2)*exp(x)": "−2",
        "ln((-2)*exp(x))": "0.69314718056 − 3.14159265359i",
        "atanh(2*exp(x))": "0.549306144334 + 1.570796326795i",
        "ln(-2^x)": "−3.14159265359i",
        "sqrt(-2^x)": "−i",
      };
      for (const source of [
        "ln(x)",
        "1/x",
        "sqrt(x)",
        "x*x",
        "x^2",
        "x+1",
        "-x",
        "x*i",
        "x*(-1)",
        "-(exp(x))",
        "ln(-exp(x))",
        "sqrt(-exp(x))",
        "sqrt(-cosh(x))",
        "atanh(-cos(x))",
        "(-2)*exp(x)",
        "ln((-2)*exp(x))",
        "atanh(2*exp(x))",
        "ln(-2^x)",
        "sqrt(-2^x)",
      ] as const) {
        both(`word ${source} x=${field}`, loaded(source, field), followed[source] ?? "refused");
      }
    }

    // 0/i is I(−0). exp, cos and a positive scale certify. ln(−cos(x)) and
    // atanh(2·cos(x)) refuse: that cut lost the imag sign.
    const atZeroOverI: Record<string, string> = {
      "2^x": "1",
      "exp(x)": "1",
      "x*1": "0",
      "x*x": "−0",
      "cos(x)": "1",
      "ln(-cos(x))": "refused",
      "atanh(2*cos(x))": "refused",
    };
    for (const source of ["2^x", "exp(x)", "x*1", "x*x", "cos(x)", "ln(-cos(x))", "atanh(2*cos(x))"] as const) {
      both(`word ${source} x=0/i`, loaded(source, "0/i"), atZeroOverI[source] ?? "refused");
    }
    // 0*(−i) is the same I(−0).
    const atZeroTimesNegI: Record<string, string> = {
      "2^x": "1",
      "exp(x)": "1",
      "x*1": "0",
      "cos(x)": "1",
      "ln(-cos(x))": "refused",
    };
    for (const source of ["2^x", "exp(x)", "x*1", "cos(x)", "ln(-cos(x))"] as const) {
      both(`word ${source} x=0*(-i)`, loaded(source, "0*(-i)"), atZeroTimesNegI[source] ?? "refused");
    }

    // Compositions and a positive sibling that is not a literal 1 or 2.
    both("word y^x x=i*0 y=2", loaded("y^x", "i*0", "2"), "1");
    both("word x*y x=i*0 y=2", loaded("x*y", "i*0", "2"), "0");
    both("word x/y x=i*0 y=4", loaded("x/y", "i*0", "4"), "0");
    both("word pi^x x=i*0", loaded("pi^x", "i*0"), "1");
    both("word x*pi x=i*0", loaded("x*pi", "i*0"), "0");
    both("word (2^x)*3 x=i*0", loaded("(2^x)*3", "i*0"), "3");
    both("word 2^(x*x) x=i*0", loaded("2^(x*x)", "i*0"), "1");
    both("word cosh(x) x=i*0", loaded("cosh(x)", "i*0"), "1");
    both("word sigma(x) x=i*0", loaded("sigma(x)", "i*0"), "0.5");
    // cos is even, on the typed route and on the word.
    both("word cos(x) x=i*0", loaded("cos(x)", "i*0"), "1");
    expect("typed cos(x) x=i*0", ball(compileSubmission("cos(x)", "i*0", "2").node), "1");
    // −(i·0) is I(−0). 2^(I(−0)) is 1.
    both("word 2^x x=-(i*0)", loaded("2^x", "-(i*0)"), "1");
    // Unfiled neighbor of 2^x: the same zero exponent on another positive base.
    both("word 3^x x=i*0", loaded("3^x", "i*0"), "1");

    // W14: y/x at (i, 0) is +0−0i, so ln(y/x) is −∞−0i, NOT −∞−(π/2)i.
    // Loaded ln(y/x) and ln(x*y) at (±i, 0) refuse instead of certifying ±(π/2)i.
    both("word ln(y/x) x=i y=0", loaded("ln(y/x)", "i", "0"), "refused");
    both("word ln(y/x) x=-i y=0", loaded("ln(y/x)", "-i", "0"), "refused");
    both("word ln(x*y) x=i y=0", loaded("ln(x*y)", "i", "0"), "refused");
    both("word ln(x*y) x=-i y=0", loaded("ln(x*y)", "-i", "0"), "refused");
    both("word exp(y/x) x=i y=0", loaded("exp(y/x)", "i", "0"), "1");
    both("word x/y x=i y=0", loaded("x/y", "i", "0"), "∞i");
    both("word x^y x=i y=0", loaded("x^y", "i", "0"), "1");

    // Section 8. Real +0. Both typed and loaded words now print IEEE −0 (#216);
    // reciprocals of a word-made −0 and −0 fields still refuse.
    const real = (source: string, x: string, y: string, typedWant: string, wordWant: string) => {
      both(`typed ${source} x=${x} y=${y}`, compileSubmission(source, x, y).node, typedWant);
      both(`word ${source} x=${x} y=${y}`, loaded(source, x, y), wordWant);
    };
    real("x*(-1)", "0", "2", "−0", "−0");
    real("-x", "0", "2", "−0", "−0");
    real("x*y", "0", "-1", "−0", "−0");
    real("x*y", "0", "1", "0", "0");
    real("x/y", "0", "-1", "−0", "−0");
    real("x/y", "0", "1", "0", "0");
    real("y/x", "0", "-1", "−∞", "−∞");
    real("y/x", "0", "1", "∞", "∞");
    real("x/(-1)", "0", "2", "−0", "−0");
    real("x/(+1)", "0", "2", "0", "0");
    real("1/x", "0", "2", "∞", "∞");
    real("(-1)/x", "0", "2", "−∞", "−∞");
    real("x*2", "0", "2", "0", "0");
    // A −0 field is still refused, including a positive scale.
    real("x*2", "-0", "2", "−0", "refused");
    real("1/x", "-0", "2", "−∞", "refused");
    // The reciprocal of the dropped sign stays refused, and exp of it is 1.
    real("1/(x*(-1))", "0", "2", "−∞", "refused");
    real("exp(x*(-1))", "0", "2", "1", "1");
    // Unfiled neighbor of x*(−1): another negative integer factor.
    real("x*(-2)", "0", "2", "−0", "−0");
  },
};

export default checkModule;
