import Decimal from "decimal.js";
import { shareTarget } from "../../../components/calculator/shareUrl";
import { screenReading, type ExactEngine } from "../../../components/calculator/exactEngine";
import { entry } from "../../../components/calculator/entry";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { isWholeBoundText } from "../exact-parts";
import { compileExpression } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { pressPreviewForNode } from "../presses";
import { exactPayload, reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * sinh, tanh, asinh, atanh and atan at an argument far below the 480-digit cap, and exp(i·x) − 1
 * at the 10^(−478) boundary (check 306). Same mechanism as check 305: a product or quotient whose
 * float underflowed carries a structural bound on |z| (lowering.ts modulusBoundExp), which only
 * picks the shape. The ball encloses the Taylor series with a proved remainder (ball-series.ts), so
 * sinh(1/10^1200), asinh(i·10^(−479)), atanh(10^(−1000)) and the residuals f(x) − x print digits.
 *
 * The truth is an independent Decimal series computed from the row's own parameters (terms to z⁵;
 * every argument is under 10^(−470), so z⁷ is past 90 digits). A row whose argument is an exact decimal
 * must print exactly that value's 13 digits on the typed and wire routes. A row with an inexact argument
 * (a quotient by 3, 7, 9, 13) may print a proved bound or refuse, never a different value. Rows that
 * expose a term the series does not keep must refuse or print a bound that contains the truth.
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
type Fn = "sinh" | "tanh" | "asinh" | "atanh" | "atan" | "expi";

/** Taylor coefficients of z, z³, z⁵ (each as a Decimal quotient) of the odd functions. */
const COEFF: Record<Exclude<Fn, "expi">, [string, string, string]> = {
  sinh: ["1", "1/6", "1/120"],
  tanh: ["1", "-1/3", "2/15"],
  asinh: ["1", "-1/6", "3/40"],
  atanh: ["1", "1/3", "1/5"],
  atan: ["1", "-1/3", "1/5"],
};

/** f(z) (resid 0) or f(z) − z (resid 1), z = (a + b·i)·m/den·10^(−k)·sign, or i·m/den·10^(−k)·sign when imag. */
function truth(fn: Fn, resid: 0 | 1, a: number, b: number, m: number, den: number, k: number, sign: 1 | -1, shape: "real" | "imag" | "cplx"): C {
  const base = new D(m).div(den).mul(new D(10).pow(-k)).mul(sign);
  const z: C = shape === "imag" ? { re: new D(0), im: base } : shape === "real" ? { re: base, im: new D(0) } : { re: base.mul(a), im: base.mul(b) };
  const z2 = cmul(z, z);
  const z3 = cmul(z2, z);
  const z5 = cmul(z3, z2);
  const sum: C = { re: new D(0), im: new D(0) };
  const add = (p: C, text: string): void => {
    const [n, d] = text.includes("/") ? (text.split("/") as [string, string]) : [text, "1"];
    sum.re = sum.re.add(p.re.mul(n).div(d));
    sum.im = sum.im.add(p.im.mul(n).div(d));
  };
  if (fn === "expi") {
    // exp(z) − 1 for the imaginary z: z + z²/2 + z³/6 + z⁴/24.
    add(z, "1");
    add(z2, "1/2");
    add(z3, "1/6");
    add(cmul(z2, z2), "1/24");
    return sum;
  }
  const [c1, c3, c5] = COEFF[fn];
  if (!resid) add(z, c1);
  add(z3, c3);
  add(z5, c5);
  return sum;
}

/** The screen's 13-significant-digit scientific text of a nonzero magnitude, as ball-report.ts prints it. */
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

/** A printed text agrees with the truth, or is a proved bound that holds it, or is a refusal. */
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
    const imWant = `${t.im.isNeg() ? "−" : "+"}`;
    return bound(t.re, Number(reBound[1])) && reBound[2] === imWant && reBound[3] === sci(t.im) ? "bound" : "WRONG";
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

const checkModule: CheckModule = {
  id: 306,
  weight: 60000,
  run(ctx) {
    // Fixed rows. The value of each is a one- or two-term series worked by hand.
    const fixed: Array<[string, string]> = [
      ["sinh(10^-1000)", "1×10^−1000"],
      ["sinh(i*10^(-479))", "1×10^−479i"],
      ["sinh((1+i)*10^(-479))", "1×10^−479 + 1×10^−479i"],
      ["sinh(1/10^1200)", "1×10^−1200"],
      ["sinh(10^-478)", "1×10^−478"],
      ["sinh(1/10^1200)-1/10^1200", "1.666666666667×10^−3601"],
      ["sinh(i*10^(-479))-i*10^(-479)", "−1.666666666667×10^−1438i"],
      ["sinh((1+i)*10^(-479))-(1+i)*10^(-479)", "−3.333333333333×10^−1438 + 3.333333333333×10^−1438i"],
      ["tanh(1/10^1200)", "1×10^−1200"],
      ["tanh(i*10^(-479))", "1×10^−479i"],
      ["tanh(1/10^1200)-1/10^1200", "−3.333333333333×10^−3601"],
      ["tanh(i*10^(-479))-i*10^(-479)", "3.333333333333×10^−1438i"],
      ["asinh(1/10^1200)", "1×10^−1200"],
      ["asinh(i*10^(-479))", "1×10^−479i"],
      ["asinh((1+i)*10^(-479))", "1×10^−479 + 1×10^−479i"],
      ["asinh(1/10^1200)-1/10^1200", "−1.666666666667×10^−3601"],
      ["asinh(10^-1000)-10^-1000", "−1.666666666667×10^−3001"],
      ["asinh(10^-300)-10^-300", "−1.666666666667×10^−901"],
      ["asinh(i*10^(-479))-i*10^(-479)", "1.666666666667×10^−1438i"],
      ["asinh((1+i)*10^(-479))-(1+i)*10^(-479)", "3.333333333333×10^−1438 − 3.333333333333×10^−1438i"],
      ["atanh(1/10^1200)", "1×10^−1200"],
      ["atanh(10^-479)", "1×10^−479"],
      ["atanh(10^-1000)", "1×10^−1000"],
      ["atanh(i*10^(-479))", "1×10^−479i"],
      ["atanh(1/10^1200)-1/10^1200", "3.333333333333×10^−3601"],
      ["atanh(10^-1000)-10^-1000", "3.333333333333×10^−3001"],
      ["atanh(i*10^(-479))-i*10^(-479)", "−3.333333333333×10^−1438i"],
      ["atan(i*10^-1000)", "1×10^−1000i"],
      ["atan(-i/10^1200)", "−1×10^−1200i"],
      ["atan(i*10^-1000)-i*10^-1000", "3.333333333333×10^−3001i"],
      // The boundary: i·69·10^(−480) is 6.9·10^(−479), and its recorded bound is a few decades loose.
      ["exp(i*69*10^-480)-1", "−2.3805×10^−957 + 6.9×10^−479i"],
      ["exp(-i*69*10^-480)-1", "−2.3805×10^−957 − 6.9×10^−479i"],
      ["exp(i*10^-478)-1", "−5×10^−957 + 1×10^−478i"],
      ["exp(i*10^-477)-1", "−5×10^−955 + 1×10^−477i"],
    ];
    for (const [source, want] of fixed) {
      const got = both(source);
      if (got.app !== want || got.wire !== want) ctx.fail(`FAIL tiny-sinh fixed ${source}: app ${got.app} wire ${got.wire} want ${want}`);
    }

    // Exact zero is 0, never a series value.
    for (const source of ["sinh(0)", "asinh(1/10^1200-1/10^1200)", "sinh(0*i)", "atanh(0)"]) {
      const got = both(source);
      if (got.app !== "0" || got.wire !== "0") ctx.fail(`FAIL tiny-sinh exact zero ${source}: app ${got.app} wire ${got.wire}`);
    }

    // Random rows against the independent series.
    const next = lcg(306);
    const pick = <T>(xs: readonly T[]): T => xs[Math.floor(next() * xs.length)] as T;
    const counts = { digits: 0, bound: 0, refused: 0 };
    for (let row = 0; row < 90; row += 1) {
      const fn = pick(["sinh", "tanh", "asinh", "atanh", "atan"] as const);
      const resid = pick([0, 1, 1] as const);
      const k = next() < 0.4 ? 476 + Math.floor(next() * 12) : next() < 0.5 ? 479 + Math.floor(next() * 700) : 1000 + Math.floor(next() * 2001);
      const spell = pick(["pow", "quot", "lit", "den"] as const);
      const sign: 1 | -1 = next() < 0.5 ? 1 : -1;
      const shape = pick(["real", "imag", "cplx", "real"] as const);
      const m = spell === "den" ? 1 : 1 + Math.floor(next() * 998);
      const den = spell === "den" ? pick([3, 7, 9, 13] as const) : 1;
      const a = pick([1, 2, 3, 5] as const);
      const b = pick([1, 2, 3, 7] as const) * pick([1, -1] as const);
      const mag = spell === "pow" ? `${m}*10^(-${k})` : spell === "quot" ? `${m}/10^${k}` : spell === "lit" ? `${m}e-${k}` : `10^(-${k})/${den}`;
      const s = sign < 0 ? "-" : "";
      const arg = shape === "real" ? `(${s}${mag})` : shape === "imag" ? `(${s}i*${mag})` : `(${s}(${a}${b < 0 ? "-" : "+"}${Math.abs(b)}*i)*(${mag}))`;
      const source = resid ? `${fn}${arg}-${arg}` : `${fn}${arg}`;
      const t = truth(fn, resid, a, b, m, den, k, sign, shape);
      const got = both(source);
      for (const [where, text] of [
        ["app", got.app],
        ["wire", got.wire],
      ] as const) {
        const verdict = sound(text, t);
        if (verdict === "WRONG") ctx.fail(`FAIL tiny-sinh wrong value (${where}) ${source}: ${text} truth ${valueText(t)}`);
        else if (where === "app") counts[verdict] += 1;
        // An exact decimal argument prints its digits.
        if (den === 1 && verdict !== "digits") ctx.fail(`FAIL tiny-sinh not certified (${where}) ${source}: ${text} want ${valueText(t)}`);
      }
    }
    if (counts.digits < 60) ctx.fail(`FAIL tiny-sinh only ${counts.digits} of 90 random rows print digits`);

    // Boundary rows: exp(i·x) − 1 for x = m·10^(−k), k from 476 to 482.
    for (let row = 0; row < 20; row += 1) {
      const k = 476 + Math.floor(next() * 7);
      const m = 1 + Math.floor(next() * 998);
      const sign: 1 | -1 = next() < 0.5 ? 1 : -1;
      const source = `exp(${sign < 0 ? "-" : ""}i*${m}*10^(-${k}))-1`;
      const t = truth("expi", 0, 1, 0, m, 1, k, sign, "imag");
      const got = both(source);
      for (const [where, text] of [
        ["app", got.app],
        ["wire", got.wire],
      ] as const) {
        const verdict = sound(text, t);
        if (verdict === "WRONG") ctx.fail(`FAIL tiny-sinh boundary wrong (${where}) ${source}: ${text} truth ${valueText(t)}`);
      }
    }

    // A term the series does not keep, exposed by a cancellation: refuse or hold a bound that contains the truth.
    const exposed: Array<[string, string]> = [
      ["sinh(1/10^1200)-1/10^1200-1/(6*10^3600)", "8.333333333333×10^−6002"],
      ["atanh(1/10^1200)-1/10^1200-1/(3*10^3600)", "2×10^−6001"],
      ["asinh(1/10^1200)-1/10^1200+1/(6*10^3600)", "3×10^−6001"],
      ["tanh(1/10^1200)-1/10^1200+1/(3*10^3600)", "2×10^−6001"],
      ["sinh(i*10^(-479))-i*10^(-479)+i/(6*10^1437)", "8.333333333333×10^−2397i"],
      ["sinh(1/10^1200)-tanh(1/10^1200)", "5×10^−3601"],
      ["atanh(1/10^1200)-asinh(1/10^1200)", "5×10^−3601"],
      ["exp(i*10^-478)-1-i*10^-478", "−5×10^−957"],
    ];
    for (const [source, tr] of exposed) {
      const got = both(source);
      const imag = source.includes("(-479)") || source.startsWith("exp(i");
      const num = new D(tr.replace(/i$/, "").replace("×10^−", "e-").replace("−", "-"));
      const truthC: C = source.includes("exp(i") ? { re: num, im: new D(-1).div(6).mul(new D(10).pow(-1434)) } : imag ? { re: new D(0), im: num } : { re: num, im: new D(0) };
      for (const [where, text] of [
        ["app", got.app],
        ["wire", got.wire],
      ] as const) {
        const verdict = text === "refused" ? "refused" : text === valueText(truthC) ? "digits" : isWholeBoundText(text) ? sound(text, truthC) : "WRONG";
        if (verdict === "WRONG") ctx.fail(`FAIL tiny-sinh exposed term (${where}) ${source}: ${text} truth ${tr}`);
      }
    }

    // The word of a result built on the series is withheld.
    for (const source of ["sinh(1/10^1200)", "asinh(i*10^(-479))", "atanh(10^-1000)", "sinh(1/10^1200)-1/10^1200", "exp(i*69*10^-480)-1"]) {
      const out = copyAndLink(source);
      if (out.copyable) ctx.fail(`FAIL tiny-sinh word offered ${source}`);
      if (out.linkWord) ctx.fail(`FAIL tiny-sinh link carries a word ${source}`);
    }
  },
};

export default checkModule;
