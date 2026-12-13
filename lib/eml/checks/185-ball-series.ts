import Decimal from "decimal.js";
import { ballExactReport } from "../ball-report";
import { seriesCoefficient, seriesEnclose, type SeriesFn } from "../ball-series";
import { reportText } from "../report";
import { compileExpression } from "../parse";
import type { CheckModule } from "./_types";

/**
 * The series families the ball encloses with its own Taylor remainder (ball-series.ts):
 * POLY (sin), WIDE (tan, tanh, arctan), cos − 1 and the arcsin polynomial. Each certified
 * text was checked against 2,500-digit mpmath.
 */
const ROWS: Array<[string, string]> = [
  ["sin(1e-200)", "1×10^−200"],
  ["tan(10^(-40))", "1×10^−40"],
  ["tanh(3*10^(-45))-3*10^(-45)", "−9×10^−135"],
  ["arctan(10^(-45))-10^(-45)", "−3.333333333333×10^−136"],
  ["cos(10^(-50))-1", "−5×10^−101"],
  ["1-cos(1e-30)", "5×10^−61"],
  ["arcsin(1e-5)-1e-5", "1.666666666742×10^−16"],
  ["asin(1e-50*i)", "1×10^−50i"],
  // The POLY circuit keeps x − x³/6 + …; its cancellation against x is the cubic.
  ["sin(1e-100)-1e-100", "−1.666666666667×10^−301"],
];

/**
 * Independent references: plain Taylor sums at 1,500 digits, with each coefficient from its own
 * term ratio (not ball-series.ts's table) and summed until the term is past 10^(−1450). Every
 * argument here is under 10^(−2), so that many digits leave the truncation far below any ball.
 */
const H = Decimal.clone({ precision: 1500 });
function taylor(x: Decimal, first: Decimal, ratio: (k: number) => Decimal): Decimal {
  const x2 = new H(x).pow(2);
  let term = new H(first);
  let sum = new H(0);
  for (let k = 0; k < 2000 && !(term.abs().lt("1e-1450") && k > 0); k += 1) {
    sum = sum.add(term);
    term = term.mul(x2).mul(ratio(k));
  }
  return sum;
}
const sinT = (x: Decimal) => taylor(x, new H(x), (k) => new H(-1).div((2 * k + 2) * (2 * k + 3)));
const sinhT = (x: Decimal) => taylor(x, new H(x), (k) => new H(1).div((2 * k + 2) * (2 * k + 3)));
const cosT = (x: Decimal) => taylor(x, new H(1), (k) => new H(-1).div((2 * k + 1) * (2 * k + 2)));
const coshT = (x: Decimal) => taylor(x, new H(1), (k) => new H(1).div((2 * k + 1) * (2 * k + 2)));
const REF: Record<SeriesFn, (x: Decimal) => Decimal> = {
  sin: sinT,
  sinh: sinhT,
  tan: (x) => sinT(x).div(cosT(x)),
  tanh: (x) => sinhT(x).div(coshT(x)),
  arctan: (x) => taylor(x, new H(x), (k) => new H(-(2 * k + 1)).div(2 * k + 3)),
  atanh: (x) => taylor(x, new H(x), (k) => new H(2 * k + 1).div(2 * k + 3)),
  arcsin: (x) => taylor(x, new H(x), (k) => new H((2 * k + 1) * (2 * k + 1)).div((2 * k + 2) * (2 * k + 3))),
  asinh: (x) => taylor(x, new H(x), (k) => new H(-((2 * k + 1) * (2 * k + 1))).div((2 * k + 2) * (2 * k + 3))),
  cosm1: (x) => cosT(x).sub(1),
  negcosm1: (x) => new H(1).sub(cosT(x)),
  coshm1: (x) => coshT(x).sub(1),
  negcoshm1: (x) => new H(1).sub(coshT(x)),
  expm1: (x) => x.exp().sub(1),
  sqrtm1: (x) => x.plus(1).sqrt().sub(1),
  sin3: (x) => sinT(x).sub(x),
  sinh3: (x) => sinhT(x).sub(x),
  tan3: (x) => sinT(x).div(cosT(x)).sub(x),
  tanh3: (x) => sinhT(x).div(coshT(x)).sub(x),
  atan3: (x) => taylor(x, new H(x), (k) => new H(-(2 * k + 1)).div(2 * k + 3)).sub(x),
  atanh3: (x) => taylor(x, new H(x), (k) => new H(2 * k + 1).div(2 * k + 3)).sub(x),
  asin3: (x) => taylor(x, new H(x), (k) => new H((2 * k + 1) * (2 * k + 1)).div((2 * k + 2) * (2 * k + 3))).sub(x),
  asinh3: (x) => taylor(x, new H(x), (k) => new H(-((2 * k + 1) * (2 * k + 1))).div((2 * k + 2) * (2 * k + 3))).sub(x),
};

const checkModule: CheckModule = {
  id: 185,
  weight: 20000,
  run(ctx) {
    // Coefficients: tan 1/3, 2/15, 17/315; arcsin 1/6, 3/40.
    const q = (fn: SeriesFn, n: number) => {
      const c = seriesCoefficient(fn, n);
      return c ? `${c.n}/${c.d}` : "0";
    };
    const want: Array<[SeriesFn, number, string]> = [
      ["tan", 3, "2/6"],
      ["tan", 5, "16/120"],
      ["tan", 7, "272/5040"],
      ["tanh", 3, "-2/6"],
      ["arcsin", 3, "2/12"],
      ["arcsin", 5, "6/80"],
      ["cosm1", 2, "-1/2"],
      ["sinh", 3, "1/6"],
      ["atanh", 5, "1/5"],
      ["sin", 4, "0"],
      ["coshm1", 2, "1/2"],
      ["negcoshm1", 2, "-1/2"],
      ["expm1", 1, "1/1"],
      ["sqrtm1", 1, "1/2"],
      ["sqrtm1", 2, "-2/16"],
      ["sin3", 1, "0"],
      ["sin3", 3, "-1/6"],
      ["tan3", 3, "2/6"],
      ["asin3", 3, "2/12"],
      ["asinh", 3, "-2/12"],
      ["asinh", 5, "6/80"],
      ["asinh3", 3, "-2/12"],
    ];
    for (const [fn, n, text] of want) if (q(fn, n) !== text) ctx.fail(`FAIL series-coeff ${fn} c${n}: got ${q(fn, n)} want ${text}`);

    // Containment: every point of a real interval lies inside the ball, at both ends of the ladder.
    for (const P of [120, 480]) {
      for (const fn of Object.keys(REF) as SeriesFn[]) {
        for (const [x, r] of [["1e-30", "1e-515"], ["-2.5e-21", "1e-505"], ["3e-5", "1e-130"], ["0.004", "0"]] as const) {
          const b = seriesEnclose(fn, { v: new Decimal(x), r: new Decimal(r) }, { v: new Decimal(0), r: new Decimal(0) }, P);
          if (!b || !b.imZero) {
            ctx.fail(`FAIL series-ball ${fn}(${x}) at ${P}: no real ball`);
            continue;
          }
          for (const t of [-1, 0, 1]) {
            const pt = new H(x).add(new H(r).mul(t));
            const truth = REF[fn](pt);
            if (truth.sub(b.re.v).abs().gt(b.re.r)) ctx.fail(`FAIL series-ball ${fn}(${pt}) at ${P}: true value outside the ball`);
          }
        }
      }
    }
    // Past |z| = 1/2 the series is not taken.
    if (seriesEnclose("tan", { v: new Decimal("0.6"), r: new Decimal(0) }, { v: new Decimal(0), r: new Decimal(0) }, 120)) ctx.fail("FAIL series-ball tan(0.6): enclosed past |z| = 1/2");

    for (const [source, text] of ROWS) {
      const rep = ballExactReport(compileExpression(source, {}), {}, { maxNodes: 80_000, deadline: performance.now() + 60_000 });
      const got = rep.unverified ? null : reportText(rep);
      if (got !== text) ctx.fail(`FAIL ball-series ${source}: got ${got ?? "refused"} want ${text}`);
    }
  },
};

export default checkModule;
