import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { isolateCircuit, nodeFromRpn, type Node } from "../node";
import { compileExpression } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { pressPreviewForNode } from "../presses";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Lower-bank `acosh(x − 0i)` for real `x < 1` (Annex G G.6.2.1):
 *   - `cacosh(x − 0i) = +0 − i·acos(x)` for `−1 ≤ x < 1`
 *   - `cacosh(x − 0i) = acosh(−x) − iπ` for `x < −1`
 *
 * Certifies on typed, wire, keys, and keys-wire; withholds bare words
 * (`signStamped` / `onBank`) so loaded/fresh-session never reads the upper-bank
 * gates; refuses unknown imaginary-zero signs on the cut (`sin(3π/2 + 0i)`,
 * `cos(π + 0i)`).
 */

const R = "refused";
const LOW = "−";
const PI = "3.14159265359";

function cert(report: ExactReport): string {
  return report.unverified ? R : reportText(report).replace(/\u200b/g, "");
}

function pair(node: Node): { app: string; wire: string } {
  const packed = packCircuit(node);
  return {
    app: cert(ballExactReport(node, {}, { maxNodes: 100_000 })),
    wire: cert(reportUnpacked(packed.tokens, packed.root, 100_000).report),
  };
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

type Build = () => Entry;
const P = (text: string): Build => () => push(text);
const U = (name: string, a: Build): Build => () => unary(name, a());
const B = (name: string, a: Build, b: Build): Build => () => binary(name, a(), b());

const z0: Build = B("mul", P("0"), P("i"));
const cx = (op: "add" | "sub", a: Build): Build => B(op, a, z0);

const checkModule: CheckModule = {
  id: 313,
  weight: 1000,
  run(ctx) {
    const checkExact = (label: string, source: string, keys: Build, want: string) => {
      const typed = isolateCircuit(() => pair(compileExpression(source, {})));
      if (typed.app !== want) ctx.fail("FAIL check 313 typed", label, typed.app, "want", want);
      if (typed.wire !== want) ctx.fail("FAIL check 313 wire", label, typed.wire, "want", want);
      const item = isolateCircuit(keys);
      const k = pair(item.target ?? item.node);
      if (k.app !== want) ctx.fail("FAIL check 313 keys", label, k.app, "want", want);
      if (k.wire !== want) ctx.fail("FAIL check 313 keys-wire", label, k.wire, "want", want);
      const preview = pressPreviewForNode(item.node);
      if (preview?.copyable) {
        const fresh = isolateCircuit(() => entry(nodeFromRpn(preview.full.replace(/0/g, "E").split("")), "word", "exact"));
        const f = pair(fresh.target ?? fresh.node).app;
        if (f !== want && f !== R) ctx.fail("FAIL check 313 fresh-session", label, f, "want", want, "or", R);
      }
    };

    // Lower-bank acosh on (−1, 1), −1, and (−∞, −1).
    checkExact("acosh(asin(0.5-0*i))", "acosh(asin(0.5-0*i))", U("arcosh", U("arcsin", cx("sub", P("0.5")))), `${LOW}1.019726743695i`);
    checkExact("acosh(0.5-0*i)", "acosh(0.5-0*i)", U("arcosh", cx("sub", P("0.5"))), `${LOW}1.047197551197i`);
    checkExact("acosh(-0.5-0*i)", "acosh(-0.5-0*i)", U("arcosh", cx("sub", P("-0.5"))), `${LOW}2.094395102393i`);
    checkExact("acosh(-1-0*i)", "acosh(-1-0*i)", U("arcosh", cx("sub", P("-1"))), `${LOW}${PI}i`);
    checkExact("acosh(-2-0*i)", "acosh(-2-0*i)", U("arcosh", cx("sub", P("-2"))), `1.316957896925 ${LOW} ${PI}i`);
    checkExact("acosh(cos(2+0*i))", "acosh(cos(2+0*i))", U("arcosh", U("cos", cx("add", P("2")))), `${LOW}2.000000000000i`.replace("2.000000000000", "2"));
    checkExact("acosh(2*sin(-2+0*i))", "acosh(2*sin(-2+0*i))", U("arcosh", B("mul", P("2"), U("sin", cx("add", P("-2"))))), `1.205243169539 ${LOW} ${PI}i`);
    // Off-cut x > 1 with −0i stays certified on both typed and keys.
    checkExact("acosh(2-0*i)", "acosh(2-0*i)", U("arcosh", cx("sub", P("2"))), "1.316957896925");
    // Arithmetic on lower-bank acosh preserves the lower-bank value.
    checkExact("acosh(0.5-0*i)+1", "acosh(0.5-0*i)+1", B("add", U("arcosh", cx("sub", P("0.5"))), P("1")), `1 ${LOW} 1.047197551197i`);
    checkExact("2*acosh(-2-0*i)", "2*acosh(-2-0*i)", B("mul", P("2"), U("arcosh", cx("sub", P("-2")))), `2.63391579385 ${LOW} 6.28318530718i`);

    // Bound-field lower-bank acosh.
    for (const [src, x, y, want] of [
      ["acosh(x)", "0.5-0*i", "0", `${LOW}1.047197551197i`],
      ["acosh(x)", "-0.5-0*i", "0", `${LOW}2.094395102393i`],
      ["acosh(x)", "-2-0*i", "0", `1.316957896925 ${LOW} ${PI}i`],
      ["acosh(x-y)", "-2-0*i", "1", `1.762747174039 ${LOW} ${PI}i`],
    ] as const) {
      const got = isolateCircuit(() => pair(compileSubmission(src, x, y, "3").node));
      if (got.app !== want) ctx.fail("FAIL check 313 field app", src, x, y, got.app, "want", want);
      if (got.wire !== want) ctx.fail("FAIL check 313 field wire", src, x, y, got.wire, "want", want);
    }

    // Unknown imaginary-zero sign on the cut x < 1 must still refuse.
    checkExact("acosh(sin(3*pi/2+0*i))", "acosh(sin(3*pi/2+0*i))", U("arcosh", U("sin", cx("add", B("div", B("mul", P("3"), P("pi")), P("2"))))), R);
    checkExact("acosh(cos(pi+0*i))", "acosh(cos(pi+0*i))", U("arcosh", U("cos", cx("add", P("pi")))), R);
  },
};

export default checkModule;
