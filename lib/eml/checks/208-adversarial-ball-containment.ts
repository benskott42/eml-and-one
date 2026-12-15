import Decimal from "decimal.js";
import { fastAtan2, fastCosSin, fastExp } from "../ball-elem";
import { engineEnclose } from "../ball-engine";
import { encloseInv } from "../ball-inv";
import { ballExactReport } from "../ball-report";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import { shown } from "./_shown";
import type { CheckModule } from "./_types";

const D1000 = Decimal.clone({ precision: 1000, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });
type C1000 = { re: Decimal; im: Decimal };

function containsRef(v: Decimal | string, r: Decimal | string, target: Decimal): boolean {
  return new D1000(v).sub(target).abs().lte(new D1000(r));
}

function csqrt1000(re: Decimal, im: Decimal): C1000 {
  const x = new D1000(re);
  const y = new D1000(im);
  if (y.isZero()) return !x.isNeg() ? { re: x.sqrt(), im: new D1000(0) } : { re: new D1000(0), im: x.neg().sqrt().neg() };
  const r = D1000.hypot(x, y);
  if (!x.isNeg()) {
    const u = r.add(x).div(2).sqrt();
    return { re: u, im: y.div(u.mul(2)) };
  }
  const vMag = r.sub(x).div(2).sqrt();
  const v = y.isNeg() ? vMag.neg() : vMag;
  return { re: y.div(v.mul(2)), im: v };
}

function clog1000(re: Decimal, im: Decimal): C1000 {
  const rr = new D1000(re);
  const ii = new D1000(im);
  return { re: D1000.hypot(rr, ii).ln(), im: ii.isZero() && rr.isNeg() ? D1000.acos(-1).neg() : D1000.atan2(ii, rr) };
}

function acoshC1000(xStr: string, yStr: string): C1000 {
  const x = new D1000(xStr);
  const y = new D1000(yStr);
  const s1 = csqrt1000(x.add(1), y);
  const s2 = csqrt1000(x.sub(1), y);
  return clog1000(x.add(s1.re.mul(s2.re).sub(s1.im.mul(s2.im))), y.add(s1.re.mul(s2.im).add(s1.im.mul(s2.re))));
}

function asinC1000(xStr: string, yStr: string): C1000 {
  const x = new D1000(xStr);
  const y = new D1000(yStr);
  if (y.gt(0)) {
    const n = asinC1000(x.neg().toString(), y.neg().toString());
    return { re: n.re.neg(), im: n.im.neg() };
  }
  const s1 = csqrt1000(new D1000(1).sub(x), y.neg());
  const s2 = csqrt1000(new D1000(1).add(x), y);
  const l = clog1000(y.neg().add(s1.re.mul(s2.re).sub(s1.im.mul(s2.im))), x.add(s1.re.mul(s2.im).add(s1.im.mul(s2.re))));
  return { re: l.im, im: l.re.neg() };
}

function acosC1000(xStr: string, yStr: string): C1000 {
  const a = asinC1000(xStr, yStr);
  return { re: D1000.acos(0).sub(a.re), im: a.im.neg() };
}

function atanhC1000(xStr: string, yStr: string): C1000 {
  const x = new D1000(xStr);
  const y = new D1000(yStr);
  const p = clog1000(new D1000(1).add(x), y);
  const m = clog1000(new D1000(1).sub(x), y.neg());
  return { re: p.re.sub(m.re).div(2), im: p.im.sub(m.im).div(2) };
}

const checkModule: CheckModule = {
  id: 208,
  weight: 16000,
  run(ctx) {
    const pi1000 = D1000.acos(-1);
    const halfPi1000 = pi1000.div(2);
    const zero1000 = new D1000(0);

    // 1. Regression: algebraic csqrt in ball-inv avoids cos(±π/2) rounding dust flipping
    // acosh(z) across the (-∞, 1] branch cut when Re(z) < -1 and 0 < |Im(z)| < 10^(-P-24).
    const invPointCases: Array<{
      label: string;
      fn: "acosh" | "asin" | "acos";
      x: string;
      y: string;
      want: C1000;
    }> = [
      { label: "acosh(-2+1e-200i)", fn: "acosh", x: "-2", y: "1e-200", want: acoshC1000("-2", "1e-200") },
      { label: "acosh(-2-1e-200i)", fn: "acosh", x: "-2", y: "-1e-200", want: acoshC1000("-2", "-1e-200") },
      { label: "acosh(-1e100+1e-200i)", fn: "acosh", x: "-1e100", y: "1e-200", want: acoshC1000("-1e100", "1e-200") },
      { label: "acosh(-1e100-1e-200i)", fn: "acosh", x: "-1e100", y: "-1e-200", want: acoshC1000("-1e100", "-1e-200") },
      { label: "asin(0.5+1e-200i)", fn: "asin", x: "0.5", y: "1e-200", want: asinC1000("0.5", "1e-200") },
      { label: "acos(0.5+1e-200i)", fn: "acos", x: "0.5", y: "1e-200", want: acosC1000("0.5", "1e-200") },
    ];
    for (const tc of invPointCases) {
      for (const P of [40, 80, 120, 240]) {
        const ans = encloseInv(tc.fn, new D1000(tc.x), new D1000(tc.y), new Decimal(0), new Decimal("1e-300"), true, false, P);
        if (ans.kind !== "balls" || !ans.balls.some((b) => containsRef(b.re.v, b.re.r, tc.want.re) && containsRef(b.im.v, b.im.r, tc.want.im))) {
          ctx.fail(`FAIL check 208 encloseInv ${tc.label} P=${P}: missed 1000-digit ref`);
        }
      }
    }

    // Exact Im = -0 on a cut touching -1 takes the lower bank (near -iπ), never +iπ (check 313).
    const negZeroCut = encloseInv("acosh", new D1000("-1").add("1e-200"), new Decimal(-0), new Decimal("1e-190"), new Decimal(0), false, true, 120);
    if (negZeroCut.kind !== "balls" || !negZeroCut.balls.every((b) => new Decimal(b.im.v).lt(-3) && new Decimal(b.im.v).add(b.im.r).lt(0))) {
      ctx.fail(`FAIL check 208 acosh(-1+1e-200 - 0i) near -1: expected lower-bank ball near -iπ, got ${negZeroCut.kind}`);
    }

    // 2. Regression: tiny exponents must not allocate multi-million-digit BigInts in ball-elem.
    const tElem0 = performance.now();
    const tiny1e8 = new D1000("1e-100000000");
    const fExp = fastExp(tiny1e8, D1000);
    const fCS = fastCosSin(tiny1e8, D1000);
    const fAtPos = fastAtan2(tiny1e8, new D1000(-1), D1000);
    const fAtNeg = fastAtan2(tiny1e8.neg(), new D1000(-1), D1000);
    const dtElem = performance.now() - tElem0;
    if (dtElem > 1000) ctx.fail(`FAIL check 208 ball-elem tiny exponent took ${Math.round(dtElem)} ms`);
    if (!fExp || !fExp.eq(1)) ctx.fail(`FAIL check 208 fastExp(1e-1e8): got ${fExp?.toString()}`);
    if (!fCS || !fCS.c.eq(1) || !fCS.s.eq(tiny1e8)) ctx.fail(`FAIL check 208 fastCosSin(1e-1e8)`);
    if (!fAtPos || fAtPos.sub(pi1000).abs().gt("1e-990")) ctx.fail(`FAIL check 208 fastAtan2(+1e-1e8, -1)`);
    if (!fAtNeg || fAtNeg.add(pi1000).abs().gt("1e-990")) ctx.fail(`FAIL check 208 fastAtan2(-1e-1e8, -1)`);

    // 3. Full engineEnclose containment (both words=true and words=false) + wire parity on
    // adversarial inverse-trig/hyperbolic, near-cut, cancellation, and extreme-exponent expressions.
    const onePlus200 = new D1000(1).add("1e-200");
    const oneMinus200 = new D1000(1).sub("1e-200");
    const acoshM2p = acoshC1000("-2", "1e-200");
    const acoshM2m = acoshC1000("-2", "-1e-200");
    const acoshM100p = acoshC1000("-1e100", "1e-200");
    const acoshM100m = acoshC1000("-1e100", "-1e-200");
    const acoshM1p = acoshC1000(onePlus200.neg().toString(), "1e-500");
    const acoshM1m = acoshC1000(onePlus200.neg().toString(), "-1e-500");
    const asinM2p = asinC1000("-2", "1e-200");
    const acos2m = acosC1000("2", "-1e-200");
    const atanh2p = atanhC1000("2", "1e-200");

    const advCases: Array<{
      source: string;
      wantRe: Decimal;
      wantIm: Decimal;
      requireCertified?: boolean;
      notExactRe?: boolean;
    }> = [
      { source: "acosh(-2 + 1e-200*i)", wantRe: acoshM2p.re, wantIm: acoshM2p.im, requireCertified: true },
      { source: "acosh(-2 - 1e-200*i)", wantRe: acoshM2m.re, wantIm: acoshM2m.im, requireCertified: true },
      { source: "acosh(-1e100 + 1e-200*i)", wantRe: acoshM100p.re, wantIm: acoshM100p.im, requireCertified: true },
      { source: "acosh(-1e100 - 1e-200*i)", wantRe: acoshM100m.re, wantIm: acoshM100m.im, requireCertified: true },
      { source: "acosh(-1 - 1e-200 + 1e-500*i)", wantRe: acoshM1p.re, wantIm: acoshM1p.im, requireCertified: true },
      { source: "acosh(-1 - 1e-200 - 1e-500*i)", wantRe: acoshM1m.re, wantIm: acoshM1m.im, requireCertified: true },
      { source: "asin(-2 + 1e-200*i)", wantRe: asinM2p.re, wantIm: asinM2p.im, requireCertified: true },
      { source: "acos(2 - 1e-200*i)", wantRe: acos2m.re, wantIm: acos2m.im, requireCertified: true },
      { source: "atanh(2 + 1e-200*i)", wantRe: atanh2p.re, wantIm: atanh2p.im, requireCertified: true },
      { source: "cos(asin(cosh(1e-320)))", wantRe: zero1000, wantIm: new D1000("1e-320"), requireCertified: true },
      { source: "sin(acos(1 - 1e-200))", wantRe: new D1000(1).sub(oneMinus200.mul(oneMinus200)).sqrt(), wantIm: zero1000, requireCertified: true },
      { source: "atan(tan(1 + 1e-200))", wantRe: onePlus200, wantIm: zero1000, requireCertified: true },
      { source: "atan(tan(pi/2*i + 1e-200))", wantRe: new D1000("1e-200"), wantIm: halfPi1000, requireCertified: true },
      { source: "acosh(cosh(1e-200 + i*1e-200))", wantRe: new D1000("1e-200"), wantIm: new D1000("1e-200") },
      { source: "tanh(atanh(1 + 1e-200))", wantRe: onePlus200, wantIm: zero1000 },
      { source: "sinh(asinh(i*(1 + 1e-200)))", wantRe: zero1000, wantIm: onePlus200, requireCertified: true },
      { source: "sin(1e-100) - tan(1e-100)", wantRe: new D1000("1e-100").sin().sub(new D1000("1e-100").tan()), wantIm: zero1000, requireCertified: true },
      { source: "cos(1e-120) - 1", wantRe: new D1000("1e-120").cos().sub(1), wantIm: zero1000, requireCertified: true },
      { source: "(pi + 1e300) - 1e300 - pi", wantRe: zero1000, wantIm: zero1000, requireCertified: true },
      { source: "cos(10^(-100000000))", wantRe: new D1000(1), wantIm: zero1000, requireCertified: true, notExactRe: true },
      { source: "exp(10^(-100000000))", wantRe: new D1000(1), wantIm: zero1000, requireCertified: true, notExactRe: true },
      { source: "ln(-1 + 10^(-100000000)*i)", wantRe: zero1000, wantIm: pi1000 },
    ];

    for (const tc of advCases) {
      const t0 = performance.now();
      const node = compileExpression(tc.source, {});
      const packed = packCircuit(node);
      const appRep = ballExactReport(node, {}, { maxNodes: 80_000 });
      const wireRep = reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report;
      const dt = performance.now() - t0;
      if (dt > 5000) ctx.fail(`FAIL check 208 slow ${tc.source}: ${Math.round(dt)} ms`);

      const app = shown(appRep);
      const wire = shown(wireRep);
      if (app !== wire) {
        ctx.fail(`FAIL check 208 parity ${tc.source}: app=${app} wire=${wire}`);
      }
      if (tc.requireCertified && (appRep.unverified || wireRep.unverified)) {
        ctx.fail(`FAIL check 208 certified ${tc.source}: got unverified`);
      }
      if (tc.notExactRe && appRep.parts?.re.kind === "exact") {
        ctx.fail(`FAIL check 208 notExactRe ${tc.source}: unexpectedly claimed exact Re`);
      }

      for (const P of [40, 80, 120, 240]) {
        for (const words of [true, false]) {
          const enc = engineEnclose(node, {}, P, { words, maxNodes: 80_000, deadline: performance.now() + 5000 });
          if (!enc.ok) continue;
          const allFinite = enc.balls.every((b) => b.re.v.isFinite() && b.re.r.isFinite() && b.im.v.isFinite() && b.im.r.isFinite());
          if (!allFinite) continue;
          const ok = enc.balls.some((b) => containsRef(b.re.v, b.re.r, tc.wantRe) && containsRef(b.im.v, b.im.r, tc.wantIm));
          if (!ok) {
            ctx.fail(`FAIL check 208 containment ${tc.source} P=${P} words=${words}: missed 1000-digit ref`);
          }
        }
      }
    }

    // (pi + exp(800)) − exp(800) returns that same pi: both exp(800) nodes are one
    // finite value (check 271). pi − pi is then exactly 0, not a zero the ball lost.
    // A different exponent is not that cancellation.
    const cancelPi = ballExactReport(compileExpression("(pi + exp(800)) - exp(800) - pi", {}), {}, { maxNodes: 80_000 });
    if (shown(cancelPi) !== "0") {
      ctx.fail(`FAIL check 208 (pi + exp(800)) - exp(800) - pi: expected 0, got ${shown(cancelPi)}`);
    }
    const cancelOther = ballExactReport(compileExpression("(pi + exp(800)) - exp(801) - pi", {}), {}, { maxNodes: 80_000 });
    if (cancelOther.unverified || shown(cancelOther) === "0") {
      ctx.fail(`FAIL check 208 (pi + exp(800)) - exp(801) - pi: expected a nonzero value, got ${shown(cancelOther)}`);
    }
  },
};

export default checkModule;
