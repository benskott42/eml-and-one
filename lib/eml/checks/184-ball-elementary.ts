import Decimal from "decimal.js";
import { fastAtan2, fastCosSin, fastExp, fastLn, isqrt } from "../ball-elem";
import { ballExactReport } from "../ball-report";
import { reportText } from "../report";
import { compileExpression } from "../parse";
import type { CheckModule } from "./_types";

/**
 * The ball engine's fixed-point centers (lib/eml/ball-elem.ts) against decimal.js 40
 * digits wider. Each result, rounded to P digits, must be within one unit of its last
 * place (relative for exp; absolute, scaled by max(1, |value|), for ln, cos, sin and
 * atan2): every radius in ball-engine.ts charges at least that. Arguments are fixed
 * pseudo-random draws over small, large and tiny magnitudes, and the hard spots: ln
 * near 1, atan2 with one part 10^(−200) of the other, near the cut, large angles.
 * Then the §5 cache: a repeated report, and a report on a fresh copy of the same
 * circuit, give the same text.
 */
const PRECISIONS = [40, 132, 252, 492];

function rng(seed: number): () => number {
  let s = seed;
  return () => (s = (s * 1103515245 + 12345) % 2147483648) / 2147483648;
}

/** cos and sin by Taylor series at θ/2^10 in R, then ten double-angle steps (|θ| ≤ 4). */
function taylorCosSin(theta: Decimal, R: Decimal.Constructor): { cos: Decimal; sin: Decimal } {
  const h = new R(theta).div(1024);
  const h2 = h.mul(h);
  const eps = new R(10).pow(-(R.precision + 5));
  let c = new R(1);
  let s = h;
  let ct = new R(1);
  let st = h;
  for (let n = 1; ct.abs().gt(eps) || st.abs().gt(eps); n += 1) {
    ct = ct.mul(h2).neg().div((2 * n - 1) * (2 * n));
    st = st.mul(h2).neg().div(2 * n * (2 * n + 1));
    c = c.add(ct);
    s = s.add(st);
  }
  for (let j = 0; j < 10; j += 1) [c, s] = [c.mul(c).sub(s.mul(s)), c.mul(s).mul(2)];
  return { cos: c, sin: s };
}

export const checkModule: CheckModule = {
  id: 184,
  weight: 20000,
  run(ctx) {
    const rnd = rng(182);
    const draw = (C: Decimal.Constructor, emin: number, emax: number): Decimal => {
      const e = Math.floor(emin + rnd() * (emax - emin));
      let d = "";
      for (let i = 0; i < C.precision; i += 1) d += Math.floor(rnd() * 10);
      return new C(`${rnd() < 0.5 ? "-" : ""}0.${d}e${e}`);
    };
    let nulls = 0;
    let calls = 0;
    for (const P of PRECISIONS) {
      const C = Decimal.clone({ precision: P, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });
      const R = Decimal.clone({ precision: P + 40, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });
      const ulp = new R(10).pow(1 - P);
      const within = (name: string, args: string, got: Decimal | null, want: () => Decimal, relative: boolean) => {
        calls += 1;
        if (!got) {
          nulls += 1;
          return;
        }
        let w: Decimal;
        try {
          w = want();
        } catch {
          return; // decimal.js's own π or ln 10 table ends before this precision
        }
        if (!w.isFinite()) return;
        const scale = relative ? w.abs() : Decimal.max(1, w.abs());
        if (new R(got).sub(w).abs().gt(ulp.mul(scale))) ctx.fail(`FAIL ball-elem ${name}(${args}) at ${P}: ${got.toSignificantDigits(20)} vs ${w.toSignificantDigits(20)}`);
      };
      // decimal.js takes seconds per exp or ln at 532 digits: fewer draws there.
      const draws = P > 300 ? 3 : P > 200 ? 10 : 24;
      for (let k = 0; k < draws; k += 1) {
        const x = draw(C, -40, k % 6 === 0 ? 6 : 2);
        within("exp", x.toSignificantDigits(8).toString(), fastExp(x, C), () => new R(x).exp(), true);
        for (const h of [draw(C, P > 300 ? -60 : -300, P > 300 ? 60 : 300).abs(), new C(1).add(draw(C, -150, -1)).abs()]) {
          within("ln", h.toSignificantDigits(8).toString(), fastLn(h, C), () => new R(h).ln(), false);
        }
        const th = draw(C, -40, k % 5 === 0 ? 25 : 2);
        const cs = fastCosSin(th, C);
        within("cos", th.toSignificantDigits(8).toString(), cs ? cs.c : null, () => new R(th).cos(), false);
        within("sin", th.toSignificantDigits(8).toString(), cs ? cs.s : null, () => new R(th).sin(), false);
        const y = draw(C, -20, 20);
        const xx = draw(C, -20, 20);
        const pairs: [Decimal, Decimal][] = [
          [y, xx],
          [y.times("1e-200"), xx],
          [y, xx.times("1e-200")],
          [new C("1e-150").times(y.isNeg() ? -1 : 1), new C(-3)],
        ];
        for (const [a, b] of pairs) {
          calls += 1;
          const th = fastAtan2(a, b, C);
          if (!th) {
            nulls += 1;
            continue;
          }
          // decimal.js's own atan2 takes minutes at 500 digits, so the angle is checked by
          // its tangent: with z = b + ia, (a·cos θ − b·sin θ)/|z| = sin(θ_true − θ), and
          // b·cos θ + a·sin θ > 0 puts θ on z's side (not θ_true ± π). |θ| ≤ π besides (20 digits of π, rounded up).
          const tR = new R(th);
          // decimal.js's trig widens its precision by the argument's digits and runs past its
          // π table at these widths, so cos and sin here are a plain Taylor series in R
          // (independent of the bigint code): θ/2^10, the series, ten doublings.
          const { cos, sin } = taylorCosSin(tR, R);
          const A = new R(a);
          const Bx = new R(b);
          const mod = R.hypot(A, Bx);
          const off = A.mul(cos).sub(Bx.mul(sin)).div(mod).abs();
          const side = Bx.mul(cos).add(A.mul(sin));
          if (off.gt(ulp.mul(3)) || !side.gt(0) || tR.abs().gt("3.14159265358979323847")) ctx.fail(`FAIL ball-elem atan2(${a.toSignificantDigits(6)}, ${b.toSignificantDigits(6)}) at ${P}: off ${off.toSignificantDigits(3)}`);
        }
      }
    }
    // A null sends the engine back to decimal.js (sound, but slow): the draws here are all in range.
    if (nulls > 0) ctx.fail(`FAIL ball-elem: ${nulls} of ${calls} draws fell back to decimal.js`);
    const rs = rng(7);
    for (let k = 0; k < 400; k += 1) {
      let n = BigInt(Math.floor(rs() * 1e15));
      for (let j = Math.floor(rs() * 40); j > 0; j -= 1) n = n * BigInt(Math.floor(rs() * 1e15) + 1) + BigInt(k);
      const r = isqrt(n);
      if (r * r > n || (r + BigInt(1)) * (r + BigInt(1)) <= n) ctx.fail(`FAIL ball-elem isqrt(${n})`);
    }
    // §5 cache: a hit returns the same report as the walk.
    for (const source of ["acos(0.2)", "cosh(sin(i))", "1e-400+1", "((1+10^(-130))-1)+i/2"]) {
      const node = compileExpression(source, {});
      const budget = () => ({ maxNodes: 80_000, deadline: performance.now() + 60_000 });
      const a = reportText(ballExactReport(node, {}, budget()));
      const b = reportText(ballExactReport(node, {}, budget()));
      const c = reportText(ballExactReport(compileExpression(source, {}), {}, budget()));
      if (a !== b || a !== c) ctx.fail(`FAIL ball-cache ${source}: ${a} / ${b} / ${c}`);
    }
  },
};

export default checkModule;
