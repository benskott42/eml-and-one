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
 * cos(x) − 1, cosh(x) − 1, exp(x) − 1 and sin(x) at an argument far below the 480-digit cap
 * (check 305). The ball encloses the whole Taylor series of the function with a proved
 * remainder (ball-series.ts), so these print the digits the series gives instead of refusing:
 * cos(i·10^(−479)) − 1, cos((1+i)·10^(−479)) − 1, sin(1/10^1200), exp(3.5·10^(−1000)) − 1,
 * cos(10^(−k)) − 1 for k up to 3000. Argument spellings with no float range (a product with i,
 * a quotient, a negation, 1/10^k) carry a structural bound on |z| from lowering.ts (modulusBoundExp).
 *
 * The truth here is an independent Decimal series computed from the row's own parameters.
 * Rows whose argument is an exact decimal must print exactly that value's 13 digits on the
 * typed and wire routes. Rows with an inexact argument (a quotient by 3, 7, 9, 13) may print a
 * proved bound or refuse, never a different value. Rows that expose a term the series does not
 * keep must refuse or print a bound that contains the truth. The word of a series result is withheld.
 */
const BUDGET = { maxNodes: 80_000, deadline: 0 };
const engine: ExactEngine = { ballExactReport, exactPayload };

function shown(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/​/g, "");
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

/** f(z) − [f = cos, cosh, exp: 1; sin: 0] by its Taylor series, z = (a + b·i)·m/den·10^(−k), terms to z^N. */
function truth(fn: "cos" | "cosh" | "exp" | "sin", a: number, b: number, m: number, den: number, k: number, sign: 1 | -1, pureImag: boolean): C {
  const base = new D(m).div(den).mul(new D(10).pow(-k)).mul(sign);
  const z: C = pureImag ? { re: new D(0), im: base } : { re: base.mul(a), im: base.mul(b) };
  // For pureImag the factor is i·base, so a, b are not used.
  let power: C = { re: new D(1), im: new D(0) };
  let fact = new D(1);
  const sum: C = { re: new D(0), im: new D(0) };
  for (let n = 1; n <= 9; n += 1) {
    power = cmul(power, z);
    fact = fact.mul(n);
    let coeff = new D(1);
    if (fn === "cos") coeff = n % 2 === 1 ? new D(0) : new D(n % 4 === 0 ? 1 : -1);
    else if (fn === "cosh") coeff = n % 2 === 1 ? new D(0) : new D(1);
    else if (fn === "sin") coeff = n % 2 === 0 ? new D(0) : new D(n % 4 === 1 ? 1 : -1);
    if (coeff.isZero()) continue;
    const t = coeff.div(fact);
    sum.re = sum.re.add(power.re.mul(t));
    sum.im = sum.im.add(power.im.mul(t));
  }
  return sum;
}

/** The screen's 13-significant-digit scientific text of a nonzero magnitude, as ball-report.ts prints it. */
function sci(v: Decimal): string {
  const s = new Decimal(v).abs().toExponential(12, Decimal.ROUND_HALF_UP).replace(/\.?0+e/, "e").replace("e+", "×10^").replace("e-", "×10^−");
  return s;
}

function partText(v: Decimal): string {
  return (v.isNeg() ? "−" : "") + sci(v);
}

/** The value's screen text from the truth (both parts nonzero or one exactly 0). */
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
  // A bound part: "|Re| < 10^−N" / "|Im| < 10^−N" (whole value) or "(|Re| < 10^−N) ± part".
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
    const good = bound(t.re, Number(reBound[1])) && reBound[2] === imWant && reBound[3] === sci(t.im);
    return good ? "bound" : "WRONG";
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
  const sub = compileSubmission(source, "2", "3", "4");
  const preview = pressPreviewForNode(sub.node);
  const read = (node: Parameters<typeof screenReading>[1]) => screenReading(engine, node, "exact");
  const item = { ...entry(sub.node, source, "exact"), source: { expr: source } };
  const target = shareTarget(item, { x: "2", y: "3", z: "4" }, read);
  return { copyable: !!preview && preview.copyable, linkWord: !!target && target.prog !== undefined };
};

const checkModule: CheckModule = {
  id: 305,
  weight: 60000,
  run(ctx) {
    // Fixed rows. The value of each is a one- or two-term series worked by hand.
    const fixed: Array<[string, string]> = [
      ["cos(i*10^(-479))-1", "5×10^−959"],
      ["cosh(i*10^(-479))-1", "−5×10^−959"],
      ["cos((1+i)*10^(-479))-1", "−1.666666666667×10^−1917 − 1×10^−958i"],
      ["cosh((1+i)*10^(-479))-1", "−1.666666666667×10^−1917 + 1×10^−958i"],
      ["cos(10^(-479))-1", "−5×10^−959"],
      ["cos(10^(-478))-1", "−5×10^−957"],
      ["cosh(10^(-3000))-1", "5×10^−6001"],
      ["cos(10^(-3000))-1", "−5×10^−6001"],
      ["cos(1/10^1200)-1", "−5×10^−2401"],
      ["cos(-1/10^1200)-1", "−5×10^−2401"],
      ["1-cos(1/10^1200)", "5×10^−2401"],
      ["cos(10^(-1000)/3)-1", "−5.555555555556×10^−2002"],
      ["cos(1e-1000*i)-1", "5×10^−2001"],
      ["cos((1+i)*1e-1000)-1", "−1.666666666667×10^−4001 − 1×10^−2000i"],
      ["sin(1/10^1200)", "1×10^−1200"],
      ["sin(10^(-1200))", "1×10^−1200"],
      ["sin(3*10^(-1000)/7)", "4.285714285714×10^−1001"],
      ["tan(1/10^1200)", "1×10^−1200"],
      ["sin(1/10^1200)-1/10^1200", "−1.666666666667×10^−3601"],
      ["(cos(1/10^1200)-1)*10^2400", "−0.5"],
      ["exp(3.5e-1000)-1", "3.5×10^−1000"],
      ["exp(3.5*10^(-1000))-1", "3.5×10^−1000"],
      ["exp(1/10^1200)-1", "1×10^−1200"],
      ["exp(i*10^(-1000))-1", "−5×10^−2001 + 1×10^−1000i"],
      ["exp(1e-1000*i)-1", "−5×10^−2001 + 1×10^−1000i"],
      // Not tiny by its structure: 10^(−1200)·10^1000 is 10^(−200), and the series is still its value.
      ["cos(10^(-1200)*10^1000)-1", "−5×10^−401"],
    ];
    for (const [source, want] of fixed) {
      const got = both(source);
      if (got.app !== want || got.wire !== want) ctx.fail(`FAIL tiny-cos fixed ${source}: app ${got.app} wire ${got.wire} want ${want}`);
    }

    // Exact zero and the 480-digit boundary. An argument that is exactly 0 is 0, never a series value.
    for (const source of ["cos(0)-1", "cos(1/10^1200-1/10^1200)-1", "cosh(0*i)-1"]) {
      const got = both(source);
      if (got.app !== "0" || got.wire !== "0") ctx.fail(`FAIL tiny-cos exact zero ${source}: app ${got.app} wire ${got.wire}`);
    }

    // Random rows against the independent series. cos, cosh, exp and sin; real, imaginary and complex arguments;
    // power, quotient, literal and divided spellings; both signs; k from 479 to 3000.
    const next = lcg(305);
    const pick = <T>(xs: readonly T[]): T => xs[Math.floor(next() * xs.length)] as T;
    const counts = { digits: 0, bound: 0, refused: 0 };
    for (let row = 0; row < 90; row += 1) {
      const fn = pick(["cos", "cosh", "exp", "sin"] as const);
      const k = next() < 0.5 ? 479 + Math.floor(next() * 700) : 1000 + Math.floor(next() * 2001);
      const spell = pick(["pow", "quot", "lit", "den"] as const);
      const sign: 1 | -1 = next() < 0.5 ? 1 : -1;
      const shape = fn === "sin" ? pick(["real", "imag"] as const) : pick(["real", "imag", "cplx", "cplx"] as const);
      const m = spell === "den" ? 1 : 1 + Math.floor(next() * 998);
      const den = spell === "den" ? pick([3, 7, 9, 13] as const) : 1;
      const a = pick([1, 2, 3, 5] as const);
      const b = pick([1, 2, 3, 7] as const) * pick([1, -1] as const);
      const mag = spell === "pow" ? `${m}*10^(-${k})` : spell === "quot" ? `${m}/10^${k}` : spell === "lit" ? `${m}e-${k}` : `10^(-${k})/${den}`;
      const s = sign < 0 ? "-" : "";
      const arg = shape === "real" ? `(${s}${mag})` : shape === "imag" ? `(${s}i*${mag})` : `(${s}(${a}${b < 0 ? "-" : "+"}${Math.abs(b)}*i)*(${mag}))`;
      const source = fn === "sin" ? `sin(${arg})` : `${fn}(${arg})-1`;
      const t = truth(fn, a, b, m, den, k, sign, shape === "imag");
      const tt = shape === "real" ? truth(fn, 1, 0, m, den, k, sign, false) : t;
      const got = both(source);
      for (const [where, text] of [
        ["app", got.app],
        ["wire", got.wire],
      ] as const) {
        const verdict = sound(text, tt);
        if (verdict === "WRONG") ctx.fail(`FAIL tiny-cos wrong value (${where}) ${source}: ${text} truth ${valueText(tt)}`);
        else if (where === "app") counts[verdict] += 1;
        // 10^(−k) keeps an exact decimal only to k = 1000 and a literal or product keeps a short one only so far, so past k = 600 a cancelled leading part (exp of an
        // imaginary or complex argument, cos of a complex one) reads a proved bound, never a different value.
        if (den === 1 && (shape === "real" || k <= 600) && verdict !== "digits") ctx.fail(`FAIL tiny-cos not certified (${where}) ${source}: ${text} want ${valueText(tt)}`);
      }
    }
    if (counts.digits < 55) ctx.fail(`FAIL tiny-cos only ${counts.digits} of 90 random rows print digits`);

    // A term the series does not keep, exposed by a cancellation: refuse or hold a bound that contains the truth.
    const exposed: Array<[string, string]> = [
      ["cos(1/10^1200)-1+1/(2*10^2400)", "4.166666666667×10^−4802"],
      ["sin(1/10^1200)-1/10^1200+1/(6*10^3600)", "8.333333333333×10^−6002"],
      ["exp(1/10^1200)-1-1/10^1200", "5×10^−2401"],
      ["cos(i*10^(-479))-1-5*10^(-959)", "4.166666666667×10^−1917"],
      ["cosh(1/10^1200)-cos(1/10^1200)", "1×10^−2400"],
      ["cos(1/10^1200)^2-1", "−1×10^−2400"],
      ["tan(1/10^1200)-sin(1/10^1200)", "5×10^−3601"],
    ];
    for (const [source, tr] of exposed) {
      const got = both(source);
      const truthC = { re: new D(tr.replace("×10^−", "e-").replace("−", "-")), im: new D(0) };
      for (const [where, text] of [
        ["app", got.app],
        ["wire", got.wire],
      ] as const) {
        const verdict = text === "refused" ? "refused" : text === valueText(truthC) ? "digits" : (isWholeBoundText(text) ? sound(text, truthC) : "WRONG");
        if (verdict === "WRONG") ctx.fail(`FAIL tiny-cos exposed term (${where}) ${source}: ${text} truth ${tr}`);
      }
    }

    // The word of a result built on the series is withheld; a plain word stays offered.
    for (const source of ["cos(1/10^1200)-1", "sin(1/10^1200)", "cos(i*10^(-479))-1", "cos((1+i)*10^(-479))-1", "exp(3.5*10^(-1000))-1", "cosh(10^(-1000))-1"]) {
      const out = copyAndLink(source);
      if (out.copyable) ctx.fail(`FAIL tiny-cos word offered ${source}`);
      if (out.linkWord) ctx.fail(`FAIL tiny-cos link carries a word ${source}`);
    }
  },
};

export default checkModule;
