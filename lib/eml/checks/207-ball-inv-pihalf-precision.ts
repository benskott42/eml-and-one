import Decimal from "decimal.js";
import { engineEnclose } from "../ball-engine";
import { encloseInv } from "../ball-inv";
import { ballExactReport } from "../ball-report";
import { formatExact, type ExactReport } from "../exact";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

const D1000 = Decimal.clone({ precision: 1000, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });

function shown(report: ExactReport): string {
  return report.unverified ? "unverified" : formatExact(report.value).replace(/\u200b/g, "");
}

function containsRef(v: Decimal | string, r: Decimal | string, target: Decimal): boolean {
  const err = new D1000(v).sub(target).abs();
  return err.lte(new D1000(r));
}

const checkModule: CheckModule = {
  id: 207,
  weight: 2000,
  run(ctx) {
    const pi1000 = D1000.acos(-1);
    const halfPi1000 = pi1000.div(2);
    const negHalfPi1000 = halfPi1000.neg();
    const zero1000 = new D1000(0);

    // 1. Direct encloseInv containment at branch points ±1 with tiny / zero radius (must compute
    // π and ±π/2 at precision P and charge center rounding error to the radius).
    for (const P of [120, 240]) {
      for (const rxStr of ["0", "1e-320", "1e-200"]) {
        const rx = new Decimal(rxStr);
        const asinPos = encloseInv("asin", new Decimal(1), new Decimal(0), rx, new Decimal(0), false, true, P);
        if (asinPos.kind !== "balls" || !asinPos.balls.some((b) => containsRef(b.re.v, b.re.r, halfPi1000) && containsRef(b.im.v, b.im.r, zero1000))) {
          ctx.fail(`FAIL check 207 encloseInv asin(+1) P=${P} rx=${rxStr}: missed pi/2`);
        }
        const asinNeg = encloseInv("asin", new Decimal(-1), new Decimal(0), rx, new Decimal(0), false, true, P);
        if (asinNeg.kind !== "balls" || !asinNeg.balls.some((b) => containsRef(b.re.v, b.re.r, negHalfPi1000) && containsRef(b.im.v, b.im.r, zero1000))) {
          ctx.fail(`FAIL check 207 encloseInv asin(-1) P=${P} rx=${rxStr}: missed -pi/2`);
        }
        const acosNeg = encloseInv("acos", new Decimal(-1), new Decimal(0), rx, new Decimal(0), false, true, P);
        if (acosNeg.kind !== "balls" || !acosNeg.balls.some((b) => containsRef(b.re.v, b.re.r, pi1000) && containsRef(b.im.v, b.im.r, zero1000))) {
          ctx.fail(`FAIL check 207 encloseInv acos(-1) P=${P} rx=${rxStr}: missed pi`);
        }
        const acoshNeg = encloseInv("acosh", new Decimal(-1), new Decimal(0), rx, new Decimal(0), false, true, P);
        if (acoshNeg.kind !== "balls" || !acoshNeg.balls.some((b) => containsRef(b.re.v, b.re.r, zero1000) && containsRef(b.im.v, b.im.r, pi1000))) {
          ctx.fail(`FAIL check 207 encloseInv acosh(-1) P=${P} rx=${rxStr}: missed i*pi`);
        }
      }
    }

    // 2. Regression expressions from fuzz seed 141 and nearby branch-point evaluations.
    const sinh1e320 = new D1000("1e-320"); // sinh(1e-320) = 1e-320 + O(1e-960)
    const eps200 = new D1000("1e-200");
    const onePlus200 = new D1000(1).add(eps200);
    const oneMinus200 = new D1000(1).sub(eps200);
    const sqrt1p200 = onePlus200.mul(onePlus200).sub(1).sqrt(); // cos(asin(1+1e-200)) = i*sqrt((1+eps)^2 - 1)
    const sqrt1m200 = new D1000(1).sub(oneMinus200.mul(oneMinus200)).sqrt(); // sin(acos(1-1e-200)) = sqrt(1 - (1-eps)^2)

    const trigCases: Array<{
      source: string;
      wantRe: Decimal;
      wantIm: Decimal;
      wantShown?: string;
      require120: boolean;
    }> = [
      { source: "cos(asin(cosh(1e-320)))", wantRe: zero1000, wantIm: sinh1e320, require120: true },
      { source: "cos(asin(1 + 1e-200))", wantRe: zero1000, wantIm: sqrt1p200, wantShown: "1.414213562373×10^−100i", require120: false },
      { source: "sin(acos(1 - 1e-200))", wantRe: sqrt1m200, wantIm: zero1000, wantShown: "1.414213562373×10^−100", require120: false },
      { source: "cos(asin(-cosh(1e-320)))", wantRe: zero1000, wantIm: sinh1e320, require120: true },
    ];

    for (const tc of trigCases) {
      const node = compileExpression(tc.source, {});
      const packed = packCircuit(node);
      const appRep = ballExactReport(node, {}, { maxNodes: 80_000 });
      const wireRep = reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report;
      const app = shown(appRep);
      const wire = shown(wireRep);
      if (appRep.unverified || wireRep.unverified || app !== wire) {
        ctx.fail(`FAIL check 207 parity ${tc.source}: app=${app} wire=${wire}`);
      }
      if (tc.wantShown !== undefined && app !== tc.wantShown) {
        ctx.fail(`FAIL check 207 shown ${tc.source}: got=${app} want=${tc.wantShown}`);
      }
      for (const P of [120, 240]) {
        const enc = engineEnclose(node, {}, P, { maxNodes: 80_000, deadline: performance.now() + 10_000 });
        if (!enc.ok) {
          if (P === 240 || tc.require120) {
            ctx.fail(`FAIL check 207 engineEnclose ${tc.source} P=${P}: ${enc.reason}`);
          }
          continue;
        }
        const ok = enc.balls.some((b) => containsRef(b.re.v, b.re.r, tc.wantRe) && containsRef(b.im.v, b.im.r, tc.wantIm));
        if (!ok) {
          ctx.fail(`FAIL check 207 engineEnclose ${tc.source} P=${P}: no ball contains 1000-digit ref`);
        }
      }
    }

    // 3. Direct engineEnclose containment of π/2, -π/2, π inside asin/acos/acosh/atanh balls near ±1.
    const invCases: Array<{
      source: string;
      wantRe: Decimal;
      wantIm: Decimal;
      require120: boolean;
    }> = [
      { source: "asin(cosh(1e-320))", wantRe: halfPi1000, wantIm: sinh1e320, require120: true },
      { source: "asin(-cosh(1e-320))", wantRe: negHalfPi1000, wantIm: sinh1e320, require120: true },
      { source: "asin(1 + 1e-200)", wantRe: halfPi1000, wantIm: onePlus200.acosh().neg(), require120: true },
      { source: "acos(1 - 1e-200)", wantRe: oneMinus200.acos(), wantIm: zero1000, require120: true },
      { source: "acos(-cosh(1e-320))", wantRe: pi1000, wantIm: sinh1e320.neg(), require120: true },
      { source: "acos(-cos(1e-320))", wantRe: pi1000, wantIm: zero1000, require120: true },
      { source: "acosh(-cosh(1e-320))", wantRe: sinh1e320, wantIm: pi1000, require120: true },
      { source: "acosh(-1 - 1e-320)", wantRe: new D1000("1e-320").add(1).acosh(), wantIm: pi1000, require120: true },
      {
        source: "atanh(1 + 1e-200)",
        wantRe: new D1000("2").add(eps200).div(eps200).ln().div(2),
        wantIm: negHalfPi1000,
        require120: false,
      },
      {
        source: "atanh(-1 - 1e-200)",
        wantRe: eps200.div(new D1000("2").add(eps200)).ln().div(2),
        wantIm: halfPi1000,
        require120: false,
      },
    ];

    for (const ic of invCases) {
      const node = compileExpression(ic.source, {});
      for (const P of [120, 240]) {
        const enc = engineEnclose(node, {}, P, { maxNodes: 80_000, deadline: performance.now() + 10_000 });
        if (!enc.ok) {
          if (P === 240 || ic.require120) {
            ctx.fail(`FAIL check 207 engineEnclose ${ic.source} P=${P}: ${enc.reason}`);
          }
          continue;
        }
        const ok = enc.balls.some((b) => containsRef(b.re.v, b.re.r, ic.wantRe) && containsRef(b.im.v, b.im.r, ic.wantIm));
        if (!ok) {
          ctx.fail(`FAIL check 207 engineEnclose ${ic.source} P=${P}: no ball contains 1000-digit ref`);
        }
      }
    }
  },
};

export default checkModule;
