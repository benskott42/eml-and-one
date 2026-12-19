import { ballExactReport } from "../ball-report";
import {
  SINGULAR_POLE,
  SINGULAR_PRECISION,
  SINGULAR_TRIG,
  V,
  evaluateReport,
  exportPrecisionRegistry,
  importPrecisionRegistry,
  isolateCircuit,
  nodeFromRpn,
  resetPrecisionRegistryForTests,
  rpnTokens,
} from "../node";
import { compileExpression } from "../parse";
import { reportText } from "../report";
import { packCircuit, unpackCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Regressions for:
 * A. Rebuilding a pure circuit from its press string / RPN tokens (across
 *    isolateCircuit clears) preserves low-precision, pole, and large-angle flags
 *    in float mode, exact mode, and across the worker wire.
 * B. exp(3.5e-479) - 1 and its neighbours (1e-479, 9.9e-480, -3.5e-479,
 *    ln(1+3.5e-479), sqrt(1+3.5e-479)-1) certify soundly via the extended
 *    leading-term series shortcut + exact-decimal decade, while cancellations
 *    exposing the dropped x² term and the power spelling exp(3.5*10^(-479))-1
 *    stay refused.
 */
const checkModule: CheckModule = {
  id: 109,
  weight: 3588,
  run(ctx) {
    // --- A. Press-string / RPN rebuild preserves precision, pole, and large-angle flags ---
    const rebuildCases: Array<{
      label: string;
      src: string;
      vars: Record<string, ReturnType<typeof V>>;
      env: Record<string, { re: number; im: number }>;
      wantFloat: string;
      wantExact?: "unverified" | string;
    }> = [
      { label: "tan(pi/2)", src: "tan(pi/2)", vars: {}, env: {}, wantFloat: SINGULAR_POLE, wantExact: "unverified" },
      { label: "tan(3*pi/2)", src: "tan(3*pi/2)", vars: {}, env: {}, wantFloat: SINGULAR_POLE, wantExact: "unverified" },
      { label: "sin(1e7)", src: "sin(1e7)", vars: {}, env: {}, wantFloat: SINGULAR_TRIG, wantExact: "0.420547793191" },
      { label: "cos(1e7)", src: "cos(1e7)", vars: {}, env: {}, wantFloat: SINGULAR_TRIG, wantExact: "−0.907270386182 + (|Im| < 10^−467)" },
      { label: "tan(1e7)", src: "tan(1e7)", vars: {}, env: {}, wantFloat: SINGULAR_TRIG, wantExact: "−0.46353082785" },
      { label: "sin(x)@1e7", src: "sin(x)", vars: { x: V("x") }, env: { x: { re: 1e7, im: 0 } }, wantFloat: SINGULAR_TRIG, wantExact: "0.420547793191" },
      { label: "tan(x)@pi/2", src: "tan(x)", vars: { x: V("x") }, env: { x: { re: Math.PI / 2, im: 0 } }, wantFloat: SINGULAR_POLE, wantExact: "5.199850618872×10^16" },
      { label: "asinh(x)@1e-13", src: "asinh(x)", vars: { x: V("x") }, env: { x: { re: 1e-13, im: 0 } }, wantFloat: SINGULAR_PRECISION },
      { label: "x+1@-1+1e-10", src: "x + 1", vars: { x: V("x") }, env: { x: { re: -1 + 1e-10, im: 0 } }, wantFloat: SINGULAR_PRECISION },
      { label: "x+y@cancel", src: "x + y", vars: { x: V("x"), y: V("y") }, env: { x: { re: 1, im: 0 }, y: { re: -1 + 1e-10, im: 0 } }, wantFloat: SINGULAR_PRECISION },
    ];

    for (const tc of rebuildCases) {
      const orig = compileExpression(tc.src, tc.vars);
      const tokens = rpnTokens(orig, 200_000);
      if (!tokens) {
        ctx.fail(`FAIL rebuild-rpn-extract ${tc.label}`);
        continue;
      }
      // Clear hash-consing table via an unrelated isolateCircuit so nodeFromRpn builds fresh nodes.
      compileExpression("1 + 1", {});
      const rebuilt = isolateCircuit(() => nodeFromRpn(tokens));

      const fl = evaluateReport(rebuilt, tc.env, { maxNodes: 200_000 });
      if (fl.singular !== tc.wantFloat) {
        ctx.fail(`FAIL rebuild-float-flag ${tc.label} got="${fl.singular}" want="${tc.wantFloat}"`);
      }

      if (tc.wantExact) {
        const ex = ballExactReport(rebuilt, tc.env, { maxNodes: 200_000 });
        const exText = ex.unverified ? "unverified" : reportText(ex);
        if (exText !== tc.wantExact) {
          ctx.fail(`FAIL rebuild-exact ${tc.label} got="${exText}" want="${tc.wantExact}"`);
        }
        const packed = packCircuit(rebuilt);
        const wireNode = unpackCircuit(packed.tokens, packed.root);
        const wireEx = ballExactReport(wireNode, tc.env, { maxNodes: 200_000 });
        const wireText = wireEx.unverified ? "unverified" : reportText(wireEx);
        if (wireText !== tc.wantExact) {
          ctx.fail(`FAIL rebuild-wire ${tc.label} got="${wireText}" want="${tc.wantExact}"`);
        }
      }
    }

    // --- A2. Fresh-session persistence (export -> clear registry -> import -> rebuild) ---
    {
      const origPole = compileExpression("tan(pi/2)", {});
      const origTrig = compileExpression("sin(1e7)", {});
      const poleTokens = rpnTokens(origPole, 200_000)!;
      const trigTokens = rpnTokens(origTrig, 200_000)!;
      const snapshot = exportPrecisionRegistry();
      resetPrecisionRegistryForTests();
      const loaded = importPrecisionRegistry(snapshot);
      if (loaded === 0) {
        ctx.fail("FAIL fresh-session importPrecisionRegistry loaded 0 entries");
      }
      compileExpression("1 + 1", {});
      const rebuiltPole = isolateCircuit(() => nodeFromRpn(poleTokens));
      const rebuiltTrig = isolateCircuit(() => nodeFromRpn(trigTokens));
      if (evaluateReport(rebuiltPole, {}, { maxNodes: 200_000 }).singular !== SINGULAR_POLE) {
        ctx.fail("FAIL fresh-session tan(pi/2) float pole flag");
      }
      if (!ballExactReport(rebuiltPole, {}, { maxNodes: 200_000 }).unverified) {
        ctx.fail("FAIL fresh-session tan(pi/2) exact pole refusal");
      }
      if (evaluateReport(rebuiltTrig, {}, { maxNodes: 200_000 }).singular !== SINGULAR_TRIG) {
        ctx.fail("FAIL fresh-session sin(1e7) float trig flag");
      }
    }

    // --- B. exp(3.5e-479)-1 and neighbours certify accurately (direct & wire), cancellations stay refused ---
    const certified479: [string, string][] = [
      ["exp(3.5e-479)-1", "3.5×10^−479"],
      ["exp(1e-479)-1", "1×10^−479"],
      ["exp(9.9e-480)-1", "9.9×10^−480"],
      ["exp(-3.5e-479)-1", "−3.5×10^−479"],
      ["1-exp(3.5e-479)", "−3.5×10^−479"],
      ["ln(1+3.5e-479)", "3.5×10^−479"],
      ["ln(1-3.5e-479)", "−3.5×10^−479"],
      ["sqrt(1+3.5e-479)-1", "1.75×10^−479"],
    ];

    for (const [src, want] of certified479) {
      const node = compileExpression(src, {});
      const packed = packCircuit(node);
      const wireNode = unpackCircuit(packed.tokens, packed.root);
      for (const [label, target] of [
        ["direct", node],
        ["wire", wireNode],
      ] as const) {
        const rep = ballExactReport(target, {}, { maxNodes: 800_000 });
        const got = reportText(rep);
        if (rep.unverified || got !== want) {
          ctx.fail(`FAIL 479-certify ${label} ${src} got=${rep.unverified ? "unverified" : got} want=${want}`);
        }
      }
    }

    // Soundness: cancellations exposing the dropped x² term stay refused or report a proved bound.
    const refused479 = [
      "(exp(3.5e-479)-1)/3.5e-479-1",
      "exp((exp(3.5e-479)-1)*exp(2205)-3.5e-479*exp(2205))",
      "exp((ln(1+3.5e-479))*exp(2205)-3.5e-479*exp(2205))",
      "exp((exp(3.5e-479)-1)/exp(-2205)-3.5e-479/exp(-2205))",
    ];
    // Out 5 series residuals (check 308) certify these 479-decade residuals directly, and
    // exp(1e-433)-1 resolves directly at 480 digits.
    for (const [src, want] of [
      ["exp(3.5e-479)-1-3.5e-479", "6.125×10^−958"],
      ["sqrt(1+3.5e-479)-1-3.5e-479/2", "−1.53125×10^−958"],
      ["exp(1e-433)-1", "1×10^−433"],
    ] as const) {
      const rep = ballExactReport(compileExpression(src, {}), {}, { maxNodes: 800_000 });
      const text = rep.unverified ? "unverified" : reportText(rep).replace(/\u200b/g, "");
      if (text !== want) ctx.fail(`FAIL 479-certified ${src} got ${text} want ${want}`);
    }
    // ln(1+3.5e-479)-3.5e-479 (~-6.125e-958) reports a proved absolute bound, never exact 0.
    {
      const rep = ballExactReport(compileExpression("ln(1+3.5e-479)-3.5e-479", {}), {}, { maxNodes: 800_000 });
      const text = rep.unverified ? "unverified" : reportText(rep).replace(/\u200b/g, "");
      if (rep.unverified || !rep.zeroBound || text !== "|Re| < 10^−951, |Im| < 10^−951") {
        ctx.fail(`FAIL 479-bound ln(1+3.5e-479)-3.5e-479 got ${text}`);
      }
    }
    // The power spelling records its decade, so the 960-digit walk certifies this true value.
    {
      const rep = ballExactReport(compileExpression("exp(3.5*10^(-479))-1", {}), {}, { maxNodes: 800_000 });
      const text = rep.unverified ? "unverified" : reportText(rep).replace(/\u200b/g, "");
      if (text !== "3.5×10^−479") ctx.fail(`FAIL 479 power spelling exp(3.5*10^(-479))-1 gave ${text}`);
    }
    for (const src of refused479) {
      const node = compileExpression(src, {});
      const rep = ballExactReport(node, {}, { maxNodes: 800_000 });
      if (!rep.unverified) {
        ctx.fail(`FAIL 479-refuse ${src} unexpectedly certified as ${reportText(rep)}`);
      }
    }
  },
};

export default checkModule;
