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
 * Annex G bank selection for `atanh(x)` when real `x` is within float64 underflow
 * of `±1` (e.g. `atanh(cosh(10^(-400)))`, caught by fuzz seed 381):
 *   - `catanh(x + 0i) = ½ ln|(1+x)/(1−x)| + iπ/2` for `|x| > 1`
 *   - `catanh(x − 0i) = ½ ln|(1+x)/(1−x)| − iπ/2` for `|x| > 1`
 *   - `catanh(x ± 0i) = ½ ln((1+x)/(1−x))` (real) for `|x| < 1`
 *
 * Covers proven-above-1 forms (`cosh`, `exp`, `1 + tiny`), proven-below-−1 forms
 * (`-cosh`), and fallback forms not recognized by `provenAboveOne` (`1/cos`,
 * `sqrt(1 + tiny)`) across typed, wire, keys, keys-wire, and fresh-session routes.
 */

const R = "refused";
const LOW = "−";
const HALF_PI = "1.570796326795";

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
const t400: Build = B("pow", P("10"), P("-400"));
const t200: Build = B("pow", P("10"), P("-200"));

const checkModule: CheckModule = {
  id: 315,
  weight: 1000,
  run(ctx) {
    const checkExact = (label: string, source: string, keys: Build, want: string) => {
      const typed = isolateCircuit(() => pair(compileExpression(source, {})));
      if (typed.app !== want) ctx.fail("FAIL check 315 typed", label, typed.app, "want", want);
      if (typed.wire !== want) ctx.fail("FAIL check 315 wire", label, typed.wire, "want", want);
      const item = isolateCircuit(keys);
      const k = pair(item.target ?? item.node);
      if (k.app !== want) ctx.fail("FAIL check 315 keys", label, k.app, "want", want);
      if (k.wire !== want) ctx.fail("FAIL check 315 keys-wire", label, k.wire, "want", want);
      const preview = pressPreviewForNode(item.node);
      if (preview?.copyable) {
        const fresh = isolateCircuit(() => entry(nodeFromRpn(preview.full.replace(/0/g, "E").split("")), "word", "exact"));
        const f = pair(fresh.target ?? fresh.node).app;
        if (f !== want && f !== R) ctx.fail("FAIL check 315 fresh-session", label, f, "want", want, "or", R);
      }
    };

    const checkBankOrRefuse = (label: string, source: string, keys: Build, want: string) => {
      const ok = (got: string) => got === want || got === R;
      const typed = isolateCircuit(() => pair(compileExpression(source, {})));
      if (!ok(typed.app)) ctx.fail("FAIL check 315 typed", label, typed.app, "want", want, "or", R);
      if (!ok(typed.wire)) ctx.fail("FAIL check 315 wire", label, typed.wire, "want", want, "or", R);
      const item = isolateCircuit(keys);
      const k = pair(item.target ?? item.node);
      if (!ok(k.app)) ctx.fail("FAIL check 315 keys", label, k.app, "want", want, "or", R);
      if (!ok(k.wire)) ctx.fail("FAIL check 315 keys-wire", label, k.wire, "want", want, "or", R);
    };

    // Exact regression from fuzz seed 381 and cosh siblings past ±1.
    checkExact("atanh(cosh(10^(-400)))", "atanh(cosh(10^(-400)))", U("artanh", U("cosh", t400)), `921.727184378178 + ${HALF_PI}i`);
    checkExact("atanh(cosh(10^(-200)))", "atanh(cosh(10^(-200)))", U("artanh", U("cosh", t200)), `461.210165779369 + ${HALF_PI}i`);
    checkExact("atanh(cosh(-10^(-400)))", "atanh(cosh(-10^(-400)))", U("artanh", U("cosh", U("minus", t400))), `921.727184378178 + ${HALF_PI}i`);
    checkExact("atanh(cosh(10^(-400))-0*i)", "atanh(cosh(10^(-400))-0*i)", U("artanh", cx("sub", U("cosh", t400))), `921.727184378178 ${LOW} ${HALF_PI}i`);
    checkExact("atanh(-cosh(10^(-400)))", "atanh(-cosh(10^(-400)))", U("artanh", U("minus", U("cosh", t400))), `${LOW}921.727184378178 + ${HALF_PI}i`);
    checkExact("atanh(-cosh(10^(-400))-0*i)", "atanh(-cosh(10^(-400))-0*i)", U("artanh", cx("sub", U("minus", U("cosh", t400)))), `${LOW}921.727184378178 ${LOW} ${HALF_PI}i`);

    // Other proven-above-1 forms.
    checkExact("atanh(1+10^(-400))", "atanh(1+10^(-400))", U("artanh", B("add", P("1"), t400)), `460.863592189089 + ${HALF_PI}i`);
    checkExact("atanh(exp(10^(-400)))", "atanh(exp(10^(-400)))", U("artanh", U("exp", t400)), `460.863592189089 + ${HALF_PI}i`);

    // Inside (−1, 1) next to ±1 remains real.
    checkExact("atanh(cos(10^(-400)))", "atanh(cos(10^(-400)))", U("artanh", U("cos", t400)), "921.727184378178");
    checkExact("atanh(-cos(10^(-400))-0*i)", "atanh(-cos(10^(-400))-0*i)", U("artanh", cx("sub", U("minus", U("cos", t400)))), `${LOW}921.727184378178`);

    // Fallback forms not recognized by provenAboveOne: must certify Annex G bank or refuse, never wrong bank.
    checkBankOrRefuse("atanh(1/cos(10^(-400)))", "atanh(1/cos(10^(-400)))", U("artanh", B("div", P("1"), U("cos", t400))), `921.727184378178 + ${HALF_PI}i`);
    checkBankOrRefuse("atanh(-1/cos(10^(-400))-0*i)", "atanh(-1/cos(10^(-400))-0*i)", U("artanh", cx("sub", U("minus", B("div", P("1"), U("cos", t400))))), `${LOW}921.727184378178 ${LOW} ${HALF_PI}i`);
    checkBankOrRefuse("atanh(sqrt(1+10^(-400)))", "atanh(sqrt(1+10^(-400)))", U("artanh", U("sqrt", B("add", P("1"), t400))), `461.210165779369 + ${HALF_PI}i`);
  },
};

export default checkModule;
