import Decimal from "decimal.js";
import { shareTarget } from "../../../components/calculator/shareUrl";
import { screenReading, type ExactEngine } from "../../../components/calculator/exactEngine";
import { entry } from "../../../components/calculator/entry";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { seriesCoefficient, seriesEnclose, type ResidualSeriesFn } from "../ball-series";
import { compileExpression } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { pressPreviewForNode } from "../presses";
import { exactPayload, reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Remaining Out 5 tiny & self-cancelling series residuals (check 308):
 * - sqrt(1 ± x) − 1 and 1 − sqrt(1 ± x) for tiny real, imaginary and complex x past the cap
 * - sin, tanh, tan, atan and asin of tiny complex/imaginary/real x past the cap (incl. 10^(−5000)·i)
 * - self-cancelling residuals: tan(x) − x, sin(x) − x, tanh(x) − x, asin(x) − x (including
 *   equivalent spellings and f(−x) + x), exp(z) − 1 − z (expm2), sqrt(1 + z) − 1 − z/2 (sqrtm2)
 * - pure-imaginary-axis decoupled propagation/rounding bounds for full Taylor series (expm1,
 *   expm2, sqrtm1, sqrtm2), certifying both parts of sqrt(1 + 10^(−5000)·i) − 1 and exp(10^(−5000)·i) − 1
 *
 * Every fixed row was checked against 16,000-digit mpmath; every random row is checked against an
 * independent 90-digit Taylor sum; every further cancellation must refuse or return a proved bound
 * containing the truth; and every series-shortcut copy word stays withheld (check 268).
 */
const BUDGET = { maxNodes: 80_000, deadline: 0 };

function shown(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}

function both(source: string): { app: string; wire: string } {
  const node = compileExpression(source, {});
  const packed = packCircuit(node);
  const report = ballExactReport(node, {}, { ...BUDGET, deadline: performance.now() + 60_000 });
  const wire = reportUnpacked(packed.tokens, packed.root, 80_000).report;
  return { app: shown(report), wire: shown(wire) };
}

const D = Decimal.clone({ precision: 90, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });
type C = { re: Decimal; im: Decimal };
const cmul = (p: C, q: C): C => ({ re: p.re.mul(q.re).sub(p.im.mul(q.im)), im: p.re.mul(q.im).add(p.im.mul(q.re)) });
type RandFn = "expm2" | "sqrtm2" | "sqrtm1" | "asin" | "asin3";

function truth(fn: RandFn, a: number, b: number, m: number, den: number, k: number, sign: 1 | -1, shape: "real" | "imag" | "cplx"): C {
  const base = new D(m).div(den).mul(new D(10).pow(-k)).mul(sign);
  const z: C = shape === "imag" ? { re: new D(0), im: base } : shape === "real" ? { re: base, im: new D(0) } : { re: base.mul(a), im: base.mul(b) };
  const z2 = cmul(z, z);
  const z3 = cmul(z2, z);
  const z4 = cmul(z2, z2);
  const z5 = cmul(z4, z);
  const sum: C = { re: new D(0), im: new D(0) };
  const add = (p: C, n: string, d: string): void => {
    sum.re = sum.re.add(p.re.mul(n).div(d));
    sum.im = sum.im.add(p.im.mul(n).div(d));
  };
  if (fn === "expm2") {
    add(z2, "1", "2");
    add(z3, "1", "6");
    add(z4, "1", "24");
    add(z5, "1", "120");
    return sum;
  }
  if (fn === "sqrtm1" || fn === "sqrtm2") {
    if (fn === "sqrtm1") add(z, "1", "2");
    add(z2, "-1", "8");
    add(z3, "1", "16");
    add(z4, "-5", "128");
    add(z5, "7", "256");
    return sum;
  }
  if (fn === "asin") add(z, "1", "1");
  add(z3, "1", "6");
  add(z5, "3", "40");
  return sum;
}

function sci(v: Decimal): string {
  return new Decimal(v).abs().toExponential(12, Decimal.ROUND_HALF_UP).replace(/\.?0+e/, "e").replace("e+", "×10^").replace("e-", "×10^−");
}

function partText(v: Decimal): string {
  return (v.isNeg() ? "−" : "") + sci(v);
}

function valueText(t: C): string {
  const re = t.re.isZero() ? "" : partText(t.re);
  const imAbs = t.im.isZero() ? "" : sci(t.im);
  if (!imAbs) return re;
  const imTxt = `${imAbs}i`;
  if (!re) return `${t.im.isNeg() ? "−" : ""}${imTxt}`;
  return `${re} ${t.im.isNeg() ? "−" : "+"} ${imTxt}`;
}

function sound(text: string, t: C): "digits" | "bound" | "refused" | "WRONG" {
  if (text === "refused") return "refused";
  if (text === valueText(t)) return "digits";
  const bound = (v: Decimal, n: number) => v.isZero() || v.abs().lt(new D(10).pow(-n));
  const both = /^\|Re\| < 10\^[−-](\d+), \|Im\| < 10\^[−-](\d+)$/.exec(text);
  if (both) return bound(t.re, Number(both[1])) && bound(t.im, Number(both[2])) ? "bound" : "WRONG";
  const wholeRe = /^\|Re\| < 10\^[−-](\d+)$/.exec(text);
  if (wholeRe) return bound(t.re, Number(wholeRe[1])) && t.im.isZero() ? "bound" : "WRONG";
  const wholeIm = /^\|Im\| < 10\^[−-](\d+)$/.exec(text);
  if (wholeIm) return t.re.isZero() && bound(t.im, Number(wholeIm[1])) ? "bound" : "WRONG";
  const reBound = /^\(\|Re\| < 10\^[−-](\d+)\) ([+−]) (.+)i$/.exec(text);
  if (reBound) {
    const imWant = t.im.isNeg() ? "−" : "+";
    return bound(t.re, Number(reBound[1])) && reBound[2] === imWant && reBound[3] === sci(t.im) ? "bound" : "WRONG";
  }
  const imBound = /^(.+) \+ \(\|Im\| < 10\^[−-](\d+)\)$/.exec(text);
  if (imBound) {
    return imBound[1] === partText(t.re) && bound(t.im, Number(imBound[2])) ? "bound" : "WRONG";
  }
  return "WRONG";
}

function lcg(seed: number): () => number {
  let s = seed;
  return () => {
    s = (s * 1103515245 + 12345) % 2147483648;
    return s / 2147483648;
  };
}

const copyAndLink = (source: string): { copyable: boolean; linkWord: boolean } => {
  const engine: ExactEngine = { ballExactReport, exactPayload };
  const sub = compileSubmission(source, "2", "3", "4");
  const preview = pressPreviewForNode(sub.node);
  const read = (node: Parameters<typeof screenReading>[1]) => screenReading(engine, node, "exact");
  const item = { ...entry(sub.node, source, "exact"), source: { expr: source } };
  const target = shareTarget(item, { x: "2", y: "3", z: "4" }, read);
  return { copyable: !!preview && preview.copyable, linkWord: !!target && target.prog !== undefined };
};

const H = Decimal.clone({ precision: 1500 });
const REF_RESIDUAL: Record<ResidualSeriesFn, (x: Decimal) => Decimal> = {
  expm2: (x) => new H(x).exp().sub(1).sub(x),
  sqrtm2: (x) => new H(x).plus(1).sqrt().sub(1).sub(new H(x).div(2)),
};

const checkModule: CheckModule = {
  id: 308,
  weight: 35000,
  run(ctx) {
    // 1. Direct ball-series coefficient, containment and rejection checks for expm2 and sqrtm2.
    const q = (fn: ResidualSeriesFn, n: number) => {
      const c = seriesCoefficient(fn, n);
      return c ? `${c.n}/${c.d}` : "0";
    };
    const coeffs: Array<[ResidualSeriesFn, number, string]> = [
      ["expm2", 1, "0"],
      ["expm2", 2, "1/2"],
      ["expm2", 3, "1/6"],
      ["expm2", 4, "1/24"],
      ["sqrtm2", 1, "0"],
      ["sqrtm2", 2, "-2/16"],
      ["sqrtm2", 3, "24/384"],
      ["sqrtm2", 4, "-720/18432"],
    ];
    for (const [fn, n, want] of coeffs) {
      if (q(fn, n) !== want) ctx.fail(`FAIL 308 coeff ${fn} c${n}: got ${q(fn, n)} want ${want}`);
    }
    for (const P of [120, 480]) {
      for (const fn of ["expm2", "sqrtm2"] as const) {
        for (const [x, r] of [
          ["1e-30", "1e-515"],
          ["-2.5e-21", "1e-505"],
          ["3e-5", "1e-130"],
          ["0.004", "0"],
        ] as const) {
          const b = seriesEnclose(fn, { v: new Decimal(x), r: new Decimal(r) }, { v: new Decimal(0), r: new Decimal(0) }, P);
          if (!b || !b.imZero) {
            ctx.fail(`FAIL 308 seriesEnclose ${fn}(${x}) at ${P}: no real ball`);
            continue;
          }
          for (const t of [-1, 0, 1]) {
            const pt = new H(x).add(new H(r).mul(t));
            const tr = REF_RESIDUAL[fn](pt);
            if (tr.sub(b.re.v).abs().gt(b.re.r)) ctx.fail(`FAIL 308 containment ${fn}(${pt}) at ${P}: missed truth`);
          }
          const tr0 = REF_RESIDUAL[fn](new H(x));
          if (tr0.mul(2).sub(b.re.v).abs().lte(b.re.r)) ctx.fail(`FAIL 308 tightness ${fn}(${x}) at ${P}: swallowed 2x mutant`);
        }
        if (seriesEnclose(fn, { v: new Decimal("0.6"), r: new Decimal(0) }, { v: new Decimal(0), r: new Decimal(0) }, P)) {
          ctx.fail(`FAIL 308 radius ${fn}(0.6) at ${P}: enclosed past |z| = 1/2`);
        }
      }
      // Imaginary-axis decoupled propagation/rounding containment at k = 5000.
      const y = new D("1e-5000");
      const ry = new D("1e-5479");
      const sqBall = seriesEnclose("sqrtm1", { v: new D(0), r: new D(0) }, { v: y, r: ry }, P);
      const sqRe = new D("1.25e-10001");
      const sqIm = new D("5e-5001");
      if (!sqBall || sqRe.sub(sqBall.re.v).abs().gt(sqBall.re.r) || sqIm.sub(sqBall.im.v).abs().gt(sqBall.im.r) || sqBall.re.r.gte(sqRe.div(1e100))) {
        ctx.fail(`FAIL 308 imag-axis sqrtm1(1e-5000*i) at ${P}`);
      }
      const ex2Ball = seriesEnclose("expm2", { v: new D(0), r: new D(0) }, { v: y, r: ry }, P);
      const ex2Re = new H("-5e-10001");
      const ex2Im = new H("-1e-15000").div(6);
      if (!ex2Ball || ex2Re.sub(ex2Ball.re.v).abs().gt(ex2Ball.re.r) || ex2Im.sub(ex2Ball.im.v).abs().gt(ex2Ball.im.r) || ex2Ball.im.r.gte(ex2Im.abs().div(1e100))) {
        ctx.fail(`FAIL 308 imag-axis expm2(1e-5000*i) at ${P}`);
      }
    }

    // 2. Fixed mpmath-verified rows on typed and wire routes.
    const fixed: Array<[string, string]> = [
      // sqrt(1 ± x) − 1 and 1 − sqrt(1 ± x) past the cap
      ["sqrt(1 + i*10^(-479)) - 1", "1.25×10^−959 + 5×10^−480i"],
      ["sqrt(1 - i*10^(-479)) - 1", "1.25×10^−959 − 5×10^−480i"],
      ["1 - sqrt(1 + i*10^(-479))", "−1.25×10^−959 − 5×10^−480i"],
      ["-(sqrt(1 + i*10^(-479)) - 1)", "−1.25×10^−959 − 5×10^−480i"],
      ["sqrt(1 + (1+i)*10^(-479)) - 1", "5×10^−480 + 5×10^−480i"],
      ["sqrt(1 - (1+i)*10^(-479)) - 1", "−5×10^−480 − 5×10^−480i"],
      ["sqrt(1 + 10^(-1200)) - 1", "5×10^−1201"],
      ["sqrt(1 - 10^(-1200)) - 1", "−5×10^−1201"],
      ["1 - sqrt(1 - 10^(-1200))", "5×10^−1201"],
      ["sqrt(1 + 3.5*10^(-1000)*i) - 1", "1.53125×10^−2000 + 1.75×10^−1000i"],
      ["sqrt(1 + 10^(-5000)*i) - 1", "1.25×10^−10001 + 5×10^−5001i"],
      ["exp(10^(-5000)*i) - 1", "−5×10^−10001 + 1×10^−5000i"],
      // sin, tanh, tan, atan, asin of tiny complex/imag/real past the cap
      ["sin(10^(-5000)*i)", "1×10^−5000i"],
      ["tanh(i*10^(-479))", "1×10^−479i"],
      ["tanh((1+i)*10^(-479))", "1×10^−479 + 1×10^−479i"],
      ["tanh(10^(-5000)*i)", "1×10^−5000i"],
      ["asin(10^(-479))", "1×10^−479"],
      ["asin(i*10^(-479))", "1×10^−479i"],
      ["asin((1+i)*10^(-479))", "1×10^−479 + 1×10^−479i"],
      ["asin(1/10^1200)", "1×10^−1200"],
      ["asin(10^(-5000)*i)", "1×10^−5000i"],
      // Self-cancelling odd residuals (incl. equivalent spellings and f(−x) + x)
      ["tan(10^(-300)) - 10^(-300)", "3.333333333333×10^−901"],
      ["tan(10^(-479)) - 10^(-479)", "3.333333333333×10^−1438"],
      ["tan(i*10^(-479)) - i*10^(-479)", "−3.333333333333×10^−1438i"],
      ["tan((1+i)*10^(-479)) - (1+i)*10^(-479)", "−6.666666666667×10^−1438 + 6.666666666667×10^−1438i"],
      ["(sin(10^(-300)) - 10^(-300)) * 10^900", "−0.166666666667"],
      ["sin(10^(-479)) - 10^(-479)", "−1.666666666667×10^−1438"],
      ["sin(i*10^(-479)) - i*10^(-479)", "1.666666666667×10^−1438i"],
      ["sin((1+i)*10^(-479)) - (1+i)*10^(-479)", "3.333333333333×10^−1438 − 3.333333333333×10^−1438i"],
      ["sin(10^(-5000)*i) - 10^(-5000)*i", "1.666666666667×10^−15001i"],
      ["sin(1e-479) - 10^(-479)", "−1.666666666667×10^−1438"],
      ["tan(1/10^500) - 10^(-500)", "3.333333333333×10^−1501"],
      ["sin(-10^(-479)) + 10^(-479)", "1.666666666667×10^−1438"],
      ["tanh((1+i)*10^(-479)) - (1+i)*10^(-479)", "6.666666666667×10^−1438 − 6.666666666667×10^−1438i"],
      ["asin(10^(-479)) - 10^(-479)", "1.666666666667×10^−1438"],
      ["asin(i*10^(-479)) - i*10^(-479)", "−1.666666666667×10^−1438i"],
      // exp(z) − 1 − z (expm2) and scaled expm1 / expm2
      ["exp(10^(-237)) - 1 - 10^(-237)", "5×10^−475"],
      ["exp(10^(-240)) - 1 - 10^(-240)", "5×10^−481"],
      ["exp(10^(-478)) - 1 - 10^(-478)", "5×10^−957"],
      ["exp(10^(-500)) - 1 - 10^(-500)", "5×10^−1001"],
      ["exp(1/10^1200) - 1 - 1/10^1200", "5×10^−2401"],
      ["exp(-10^(-500)) - 1 + 10^(-500)", "5×10^−1001"],
      ["1 + 10^(-500) - exp(10^(-500))", "−5×10^−1001"],
      ["exp(1e-500) - 1 - 10^(-500)", "5×10^−1001"],
      ["exp(i*10^(-300)) - 1 - i*10^(-300)", "−5×10^−601 − 1.666666666667×10^−901i"],
      ["exp(i*10^(-479)) - 1 - i*10^(-479)", "−5×10^−959 − 1.666666666667×10^−1438i"],
      ["exp(10^(-5000)*i) - 1 - 10^(-5000)*i", "−5×10^−10001 − 1.666666666667×10^−15001i"],
      ["exp((1+i)*10^(-479)) - 1 - (1+i)*10^(-479)", "−3.333333333333×10^−1438 + 1×10^−958i"],
      ["1 + i*10^(-479) - exp(i*10^(-479))", "5×10^−959 + 1.666666666667×10^−1438i"],
      ["(exp(10^(-479)) - 1) * 10^479", "1"],
      ["(exp(10^(-479)) - 1 - 10^(-479)) * 10^958", "0.5"],
      // sqrt(1 + z) − 1 − z/2 (sqrtm2)
      ["sqrt(1 + 10^(-250)) - 1 - 10^(-250)/2", "−1.25×10^−501"],
      ["sqrt(1 + 10^(-478)) - 1 - 10^(-478)/2", "−1.25×10^−957"],
      ["sqrt(1 + 10^(-500)) - 1 - 10^(-500)/2", "−1.25×10^−1001"],
      ["sqrt(1 + 10^(-500)) - 1 - 0.5*10^(-500)", "−1.25×10^−1001"],
      ["sqrt(1 - 10^(-500)) - 1 + 10^(-500)/2", "−1.25×10^−1001"],
      ["sqrt(1 + 1/10^1200) - 1 - 1/(2*10^1200)", "−1.25×10^−2401"],
      ["sqrt(1 + i*10^(-300)) - 1 - i*10^(-300)/2", "1.25×10^−601 − 6.25×10^−902i"],
      ["sqrt(1 + i*10^(-479)) - 1 - i*10^(-479)/2", "1.25×10^−959 − 6.25×10^−1439i"],
      ["sqrt(1 + (1+i)*10^(-479)) - 1 - (1+i)*10^(-479)/2", "−1.25×10^−1438 − 2.5×10^−959i"],
      ["sqrt(1 + 10^(-5000)*i) - 1 - 10^(-5000)*i/2", "1.25×10^−10001 − 6.25×10^−15002i"],
    ];
    for (const [source, want] of fixed) {
      const got = both(source);
      if (got.app !== want || got.wire !== want) ctx.fail(`FAIL 308 fixed ${source}: app ${got.app} wire ${got.wire} want ${want}`);
    }

    // 3. Exact zero stays 0, never a series value.
    for (const source of ["sqrt(1 - 0) - 1", "exp(0) - 1 - 0", "sqrt(1 + 0) - 1 - 0/2", "asin(0)"]) {
      const got = both(source);
      if (got.app !== "0" || got.wire !== "0") ctx.fail(`FAIL 308 exact zero ${source}: app ${got.app} wire ${got.wire}`);
    }

    // 4. Seeded random sweep against independent 90-digit Taylor truth.
    const next = lcg(308);
    const pick = <T>(xs: readonly T[]): T => xs[Math.floor(next() * xs.length)] as T;
    const counts = { digits: 0, bound: 0, refused: 0 };
    for (let row = 0; row < 60; row += 1) {
      const fn = pick(["expm2", "sqrtm2", "sqrtm1", "asin", "asin3"] as const);
      const k = next() < 0.5 ? 479 + Math.floor(next() * 520) : 1000 + Math.floor(next() * 1500);
      const spell = pick(["pow", "quot", "lit", "den"] as const);
      const sign: 1 | -1 = next() < 0.5 ? 1 : -1;
      const shape = pick(["real", "imag", "cplx"] as const);
      const m = spell === "den" ? 1 : 1 + Math.floor(next() * 99);
      const den = spell === "den" ? pick([3, 7, 9, 13] as const) : 1;
      const a = pick([1, 2, 3] as const);
      const b = pick([1, 2, 5] as const) * pick([1, -1] as const);
      const mag = spell === "pow" ? `${m}*10^(-${k})` : spell === "quot" ? `${m}/10^${k}` : spell === "lit" ? `${m}e-${k}` : `10^(-${k})/${den}`;
      const s = sign < 0 ? "-" : "";
      const arg = shape === "real" ? `(${s}${mag})` : shape === "imag" ? `(${s}i*${mag})` : `(${s}(${a}${b < 0 ? "-" : "+"}${Math.abs(b)}*i)*(${mag}))`;
      let source: string;
      if (fn === "expm2") source = `exp${arg}-1-${arg}`;
      else if (fn === "sqrtm2") source = `sqrt(1+${arg})-1-${arg}/2`;
      else if (fn === "sqrtm1") source = `sqrt(1+${arg})-1`;
      else if (fn === "asin") source = `asin${arg}`;
      else source = `asin${arg}-${arg}`;
      const t = truth(fn, a, b, m, den, k, sign, shape);
      const got = both(source);
      for (const [where, text] of [
        ["app", got.app],
        ["wire", got.wire],
      ] as const) {
        const verdict = sound(text, t);
        if (verdict === "WRONG") ctx.fail(`FAIL 308 random wrong (${where}) ${source}: ${text} truth ${valueText(t)}`);
        else if (where === "app") counts[verdict] += 1;
        if (den === 1 && (shape !== "cplx" || k <= 480) && verdict !== "digits") {
          ctx.fail(`FAIL 308 random not certified (${where}) ${source}: ${text} want ${valueText(t)}`);
        }
      }
    }
    if (counts.digits < 40) ctx.fail(`FAIL 308 only ${counts.digits} of 60 random rows print digits`);

    // 5. Further-cancelled / exposed-term cases must refuse or return a proved bound containing truth.
    const exposed: Array<[string, C]> = [
      ["sin(10^(-300)) - 10^(-300) + 10^(-900)/6", { re: new D("1e-1500").div(120), im: new D(0) }],
      ["exp(10^(-500)) - 1 - 10^(-500) - 10^(-1000)/2", { re: new D("1e-1500").div(6), im: new D(0) }],
      ["exp(i*10^(-479)) - 1 - i*10^(-479) + 10^(-958)/2", { re: new D("1e-1916").div(24), im: new D("-1e-1437").div(6) }],
      ["sqrt(1 + 10^(-500)) - 1 - 10^(-500)/2 + 10^(-1000)/8", { re: new D("1e-1500").div(16), im: new D(0) }],
      ["sqrt(1 + i*10^(-479)) - 1 - i*10^(-479)/2 - 10^(-958)/8", { re: new D("-5e-1916").div(128), im: new D("-1e-1437").div(16) }],
      ["tan(10^(-479)) - 10^(-479) - 10^(-1437)/3", { re: new D("2e-2395").div(15), im: new D(0) }],
    ];
    for (const [source, tr] of exposed) {
      const got = both(source);
      for (const [where, text] of [
        ["app", got.app],
        ["wire", got.wire],
      ] as const) {
        const verdict = sound(text, tr);
        if (verdict === "WRONG") ctx.fail(`FAIL 308 exposed (${where}) ${source}: ${text} truth ${valueText(tr)}`);
      }
    }

    // 6. Series-shortcut copy words and share-link words remain withheld (check 268).
    const withheld = [
      "exp(10^(-500))-1-10^(-500)",
      "exp(i*10^(-300))-1-i*10^(-300)",
      "sqrt(1+10^(-500))-1-10^(-500)/2",
      "sqrt(1-10^(-1200))-1",
      "1-sqrt(1+i*10^(-479))",
      "asin(10^(-5000)*i)",
      "sin(10^(-5000)*i)",
      "tanh(10^(-5000)*i)",
    ];
    for (const source of withheld) {
      const out = copyAndLink(source);
      if (out.copyable) ctx.fail(`FAIL 308 word offered ${source}`);
      if (out.linkWord) ctx.fail(`FAIL 308 link carries a word ${source}`);
    }
  },
};

export default checkModule;
