import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { ballExactReport } from "../ball-report";
import { isolateCircuit, nodeFromRpn, type Node } from "../node";
import { compileExpression } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { pressPreviewForNode } from "../presses";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Branch cuts on stack keys (`keys` / `keys-wire`) and lower-bank infinities.
 *
 * 1. `callTyped` follows the Annex G imaginary-zero sign of `sin(x ± 0i)` (via
 *    certified `cos(x)` sign), `cos(x ± 0i)` (via certified `-sin(x)` sign), and
 *    `cosh(x ± 0i)` (via `sinh(x)` sign = `x` sign), and `keyArgument` passes
 *    all `ln`/`sqrt`/`log`/`pow` arguments through `lowerBankArgument` so keys
 *    never certify the upper bank when the imaginary zero sign is `-0` or unknown.
 * 2. Lower-bank infinities (`ln(-inf-0*i)`, `sqrt(-inf-0*i)`, `ln(ln(0)-0*i)`,
 *    `sqrt(ln(0)-0*i)`) and `sqrt(1/(i*inf)-4)` certify cleanly on typed, wire,
 *    keys, and keys-wire.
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
  id: 311,
  weight: 1200,
  run(ctx) {
    const checkExact = (label: string, source: string, keys: Build, want: string) => {
      const typed = isolateCircuit(() => pair(compileExpression(source, {})));
      if (typed.app !== want) ctx.fail("FAIL check 311 typed", label, typed.app, "want", want);
      if (typed.wire !== want) ctx.fail("FAIL check 311 wire", label, typed.wire, "want", want);
      const item = isolateCircuit(keys);
      const k = pair(item.target ?? item.node);
      if (k.app !== want) ctx.fail("FAIL check 311 keys", label, k.app, "want", want);
      if (k.wire !== want) ctx.fail("FAIL check 311 keys-wire", label, k.wire, "want", want);
      const preview = pressPreviewForNode(item.node);
      if (preview?.copyable) {
        const fresh = isolateCircuit(() => entry(nodeFromRpn(preview.full.replace(/0/g, "E").split("")), "word", "exact"));
        const f = pair(fresh.target ?? fresh.node).app;
        if (f !== want && f !== R) ctx.fail("FAIL check 311 fresh-session", label, f, "want", want, "or", R);
      }
    };

    const sinNeg2Plus = U("sin", cx("add", P("-2")));
    const sinNeg2Minus = U("sin", cx("sub", P("-2")));
    const cos2Plus = U("cos", cx("add", P("2")));
    const cos4Plus = U("cos", cx("add", P("4")));
    const cos4Minus = U("cos", cx("sub", P("4")));
    const coshNeg2Plus = U("cosh", cx("add", P("-2")));
    const coshNeg2Minus = U("cosh", cx("sub", P("-2")));

    // Pre-existing wrong-on-main keys/keys-wire rows and neighbors (now certified on lower/upper bank).
    checkExact("ln(2*sin(-2+0*i))", "ln(2*sin(-2+0*i))", U("ln", B("mul", P("2"), sinNeg2Plus)), `0.598064144465 ${LOW} ${PI}i`);
    checkExact("ln(sin(-2+0*i)/2)", "ln(sin(-2+0*i)/2)", U("ln", B("div", sinNeg2Plus, P("2"))), `${LOW}0.788230216655 ${LOW} ${PI}i`);
    checkExact("ln(sin(-2+0*i)-1)", "ln(sin(-2+0*i)-1)", U("ln", B("sub", sinNeg2Plus, P("1"))), `0.646735335031 ${LOW} ${PI}i`);
    checkExact("ln(sin(-2+0*i))", "ln(sin(-2+0*i))", U("ln", sinNeg2Plus), `${LOW}0.095083036095 ${LOW} ${PI}i`);
    checkExact("sqrt(sin(-2+0*i))", "sqrt(sin(-2+0*i))", U("sqrt", sinNeg2Plus), `${LOW}0.95357088191i`);
    checkExact("ln(2*sin(-2-0*i))", "ln(2*sin(-2-0*i))", U("ln", B("mul", P("2"), sinNeg2Minus)), `0.598064144465 + ${PI}i`);
    checkExact("ln(cos(2+0*i))", "ln(cos(2+0*i))", U("ln", cos2Plus), `${LOW}0.876717108532 ${LOW} ${PI}i`);
    checkExact("ln(2*cos(2+0*i))", "ln(2*cos(2+0*i))", U("ln", B("mul", P("2"), cos2Plus)), `${LOW}0.183569927972 ${LOW} ${PI}i`);
    checkExact("ln(cos(4+0*i))", "ln(cos(4+0*i))", U("ln", cos4Plus), `${LOW}0.425192998276 + ${PI}i`);
    checkExact("ln(cos(4-0*i))", "ln(cos(4-0*i))", U("ln", cos4Minus), `${LOW}0.425192998276 ${LOW} ${PI}i`);
    checkExact("ln(cosh(-2+0*i)-20)", "ln(cosh(-2+0*i)-20)", U("ln", B("sub", coshNeg2Plus, P("20"))), `2.78734212294 ${LOW} ${PI}i`);
    checkExact("ln(cosh(-2-0*i)-20)", "ln(cosh(-2-0*i)-20)", U("ln", B("sub", coshNeg2Minus, P("20"))), `2.78734212294 + ${PI}i`);
    checkExact("(2*sin(-2+0*i))^(1/2)", "(2*sin(-2+0*i))^(1/2)", B("pow", B("mul", P("2"), sinNeg2Plus), B("div", P("1"), P("2"))), `${LOW}1.348552873881i`);
    checkExact("log(2, 2*sin(-2+0*i))", "log(2, 2*sin(-2+0*i))", B("log", P("2"), B("mul", P("2"), sinNeg2Plus)), `0.862824175353 ${LOW} 4.532360141827i`);

    // Unknown imaginary-zero sign on negative real axis: keys must refuse (never certify upper bank).
    checkExact("ln(sin(3*pi/2+0*i))", "ln(sin(3*pi/2+0*i))", U("ln", U("sin", cx("add", B("div", B("mul", P("3"), P("pi")), P("2"))))), R);
    checkExact("ln(cos(pi+0*i))", "ln(cos(pi+0*i))", U("ln", U("cos", cx("add", P("pi")))), R);
    // acos(0+0*i) = π/2 − 0i (check 310), so ln(acos(0+0*i)-5) takes the exact lower bank.
    checkExact("ln(acos(0+0*i)-5)", "ln(acos(0+0*i)-5)", U("ln", B("sub", U("arccos", cx("add", P("0"))), P("5"))), "1.232328068977 − 3.14159265359i");

    // Lower-bank infinities and i*inf quotients: strictly certified on typed, wire, keys, and keys-wire.
    const negInfMinus0 = cx("sub", P("-inf"));
    const ln0Minus0 = cx("sub", U("ln", P("0")));
    const overIInf = B("div", P("1"), B("mul", P("i"), P("inf")));
    checkExact("ln(-inf-0*i)", "ln(-inf-0*i)", U("ln", negInfMinus0), `∞ ${LOW} ${PI}i`);
    checkExact("sqrt(-inf-0*i)", "sqrt(-inf-0*i)", U("sqrt", negInfMinus0), `${LOW}∞i`);
    checkExact("sqrt(1/(i*inf)-4)", "sqrt(1/(i*inf)-4)", U("sqrt", B("sub", overIInf, P("4"))), `${LOW}2i`);
    checkExact("ln(ln(0)-0*i)", "ln(ln(0)-0*i)", U("ln", ln0Minus0), `∞ ${LOW} ${PI}i`);
    checkExact("sqrt(ln(0)-0*i)", "sqrt(ln(0)-0*i)", U("sqrt", ln0Minus0), `${LOW}∞i`);
  },
};

export default checkModule;
