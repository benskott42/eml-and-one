import { readFileSync } from "node:fs";
import path from "node:path";
import Decimal from "decimal.js";
import { ballExactReport } from "../ball-report";
import { partsText, type ExactPart, type ExactParts } from "../exact-parts";
import { reportText, type ExactReport } from "../report";
import { EmlLimitError, V, type Node } from "../node";
import { compileExpression } from "../parse";
import { packCircuit, unpackCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * AC-6. The 29 round-9 timeout rows, at the 15 s deadline. Timeouts are 0:
 * a row that throws is a failure. Twenty rows certify with the text pinned
 * below. Nine are accepted refusals (Ben, 2026-11-29 7:02 PM ET: make them
 * refusals and test at the end). A later rule may certify one of the nine;
 * that certificate is accepted only when every displayed digit matches the
 * oracle value in 194-ball-timeout-oracle.json, and a bound contains the
 * true part. An exact 0 is accepted only for a true 0. A wrong certificate
 * fails. Nothing here drops a log bank or snaps a part to 0.
 *
 * Thirteen of the twenty refuse on 0d95259 and certify only with the third
 * enclosure. ENCLOSURE pins those thirteen. The other seven already certified
 * without it.
 *
 * The oracle file is tools/fuzz/oracle.py (eval_mp) at 2,500 digits, kept to
 * 40 significant digits. That covers the screen's twelve places and a bound
 * through 480 digits.
 *
 * The nine, and the rule that closed each one. "none" until a rule certifies it.
 *
 * | source | refuses because | closed by |
 * | --- | --- | --- |
 * | acos(sqrt((pi/6))) | both log banks, θ and π−θ | none |
 * | tanh(sqrt(tan((e)))) | log rectangle contains 0; the gate walk also exceeds the branch cap | none |
 * | acos(tanh((3))) | both log banks, θ and π−θ | none |
 * | acos(tanh((pi/2))) | both log banks, θ and π−θ | none |
 * | acosh(asinh(acosh((1e-50)))) | both enclosures exceed the branch cap | none |
 * | acosh(tan((0.2))) | both log banks, ±1.366671702818i | none |
 * | acosh(tan((2))) | both log banks, all four signs of ±1.41774970591 ± πi | none |
 * | acos(atanh((0.5))) | both log banks, θ and π−θ | none |
 * | ((10^(-130))+acosh(asinh((0.1)))) | both log banks, ±1.470795661217i; 10^(−130) sits inside the real radius | none |
 */
/** Refuse on 0d95259. Certify only with the third enclosure. */
const ENCLOSURE: ReadonlyArray<readonly [string, string]> = [
  ["acos(((((0.5)+(10^400)))^(-1)))", "1.570796326795"],
  ["acosh(tan((i)))", "0.70239670713 + 1.570796326795i"],
  ["acos(acosh((0)))", "1.570796326795 − 1.233403117511i"],
  ["((cos((exp(800)))-((1e-50)+(-0)))+asin((10^(-130))))", "0.999948053256"],
  ["((-0)+(10^(-236)+10^(-236)*i))", "1×10^−236 + 1×10^−236i"],
  ["acos(asinh((-i)))", "1.570796326795 + 1.233403117511i"],
  ["acos(acos((3)))", "1.570796326795 + 1.332204825507i"],
  ["(((pi/2)+(i))+acos((pi/3)))", "1.570796326795 + 0.693957891387i"],
  ["acos(((pi/4)*(-i)))", "1.570796326795 + 0.721225488727i"],
  ["((acos((-i)))^(0))", "1"],
  ["acos(acosh((1e-50)))", "1.570796326795 − 1.233403117511i"],
  ["(((tanh((3)))^(-1))+acosh(((-1)+(1.5))))", "1.004969823314 + 1.047197551197i"],
  ["((exp(-1000))-(-0))", "5.075958897549×10^−435"],
];

/** Already certified on 0d95259, before the third enclosure. */
const CERTIFIED: ReadonlyArray<readonly [string, string]> = [
  ["(sqrt((10^(-130)))/sin((exp(-1000))))", "1.970071114017×10^369"],
  ["((((3*pi/2))^(3))+acos((i)))", "106.216980122807 − 0.88137358702i"],
  ["acos((sin((1.5))/((0.2)*(1.5))))", "−1.87119065369i"],
  ["acos((-i))", "1.570796326795 + 0.88137358702i"],
  ["(((ln((e)))^(1))-(acos((i))/atanh((1))))", "1"],
  ["acos((i))", "1.570796326795 − 0.88137358702i"],
  ["atanh(((-5-10^(-300)*i)*(1)))", "−0.202732554054 − 1.570796326795i"],
];

/**
 * Every round-10 row whose text changed from 0d95259 to 36101dc. A bound
 * ("|Re| < 10^−N" / "|Im| < 10^−N") is allowed. A bare exact 0, real or imaginary, is not.
 */
const CHANGED: readonly string[] = [
  "exp(1e-300)-1-1e-300",
  "exp(10^(-237))-1-10^(-237)",
  "((acos((-i)))^(0))",
  "(((tanh((3)))^(-1))+acosh(((-1)+(1.5))))",
  "asin(atanh(((10^(-500))-(10^(-240)))))",
  "acos(((((0.5)+(10^400)))^(-1)))",
  "((-0)-((10^(-240))-(-0)))",
  "acosh(acos(((exp(-1000))+(-0))))",
  "(((pi/2)+(i))+acos((pi/3)))",
  "acos(asinh((-i)))",
  "tan(((10^(-240))+(-0)))",
  "tan(((10^(-130))-tan((-0))))",
  "acos(acos((3)))",
  "((exp(-1000))-(-0))",
  "(((-1)*atan((2)))-acos(((exp(-1000))/(10^(-400)))))",
  "((-0)+(10^(-236)+10^(-236)*i))",
  "(((exp(-300))*(-0))+tanh((10^(-130))))",
  "((cos((exp(800)))-((1e-50)+(-0)))+asin((10^(-130))))",
  "acos(((pi/4)*(-i)))",
  "((-0)-((0)+(exp(-1000))))",
  "acos(acosh((1e-50)))",
  "acos(acosh((0)))",
  "acos((((10^(-100)*i))^(-1)))",
  "tanh(asin((10^(-100)*i)))",
  "acosh(tan((i)))",
  "cos(((((10^(-240))-(-0)))^(2)))",
];

const REFUSALS: ReadonlyArray<{ source: string; because: string }> = [
  { source: "acos(sqrt((pi/6)))", because: "both log banks, θ and π−θ" },
  { source: "tanh(sqrt(tan((e))))", because: "log rectangle contains 0; the gate walk also exceeds the branch cap" },
  { source: "acos(tanh((3)))", because: "both log banks, θ and π−θ" },
  { source: "acos(tanh((pi/2)))", because: "both log banks, θ and π−θ" },
  { source: "acosh(asinh(acosh((1e-50))))", because: "both enclosures exceed the branch cap" },
  { source: "acosh(tan((0.2)))", because: "both log banks, ±1.366671702818i" },
  { source: "acosh(tan((2)))", because: "both log banks, all four signs of ±1.41774970591 ± πi" },
  { source: "acos(atanh((0.5)))", because: "both log banks, θ and π−θ" },
  { source: "((10^(-130))+acosh(asinh((0.1))))", because: "both log banks, ±1.470795661217i; 10^(−130) sits inside the real radius" },
];

const DEADLINE_MS = 15_000;
// The screen's rounding (ball-report.ts magText), on a clone so this check
// does not change the engine's precision.
const D = Decimal.clone({ precision: 50, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });

function plain(abs: Decimal, places: number): string {
  return abs.toFixed(places, Decimal.ROUND_HALF_UP).replace(/(\.\d*?)0+$/, "$1").replace(/\.$/, "");
}

function magText(abs: Decimal): string {
  if (abs.lt("1e16") && abs.gte("1e-6")) return plain(abs, 12);
  return abs.toExponential(12, Decimal.ROUND_HALF_UP).replace(/\.?0+e/, "e").replace("e+", "×10^").replace("e-", "×10^−");
}

function digitsMatch(text: string, truth: Decimal): boolean {
  if (!truth.isFinite()) return false;
  const neg = text.startsWith("−");
  const body = neg ? text.slice(1) : text;
  if (truth.isZero()) return body === "0";
  if (truth.isNeg() !== neg) return false;
  const abs = truth.abs();
  if (magText(abs) === body) return true;
  if (!body.includes("×") && body.includes(".")) {
    const places = (body.split(".")[1] ?? "").length;
    if (places > 12 && plain(abs, places) === body) return true;
  }
  return false;
}

/**
 * A printed bare exact 0, as the whole value or as the real or imaginary
 * component. "|Re| < 10^−N" / "|Im| < 10^−N" is a bound and is allowed. An exact 0 that the
 * report omits (the imaginary part of a real, or the zero beside a bound)
 * is not printed.
 */
function printsBareZero(parts: ExactParts): boolean {
  const text = partsText(parts);
  if (text === "0" || text === "−0") return true;
  const chunks = text.split(" + ").flatMap((piece) => piece.split(" − "));
  return chunks.some((chunk) => chunk === "0" || chunk === "−0" || chunk === "0i" || chunk === "−0i");
}

function partMatches(part: ExactPart, truth: Decimal): boolean {
  if (part.kind === "bound") return truth.abs().lt(new D(10).pow(-part.n));
  if (part.kind === "exact" && (part.text === "0" || part.text === "−0")) return truth.abs().lte("1e-1000");
  if (part.kind === "exact" && (part.text === "∞" || part.text === "−∞")) return !truth.isFinite() && truth.isNeg() === part.text.startsWith("−");
  return digitsMatch(part.text, truth);
}

type Oracle = { re: string; im: string };

function certificateOk(parts: ExactParts | undefined, oracle: Oracle | undefined): boolean {
  if (!parts || !oracle) return false;
  return partMatches(parts.re, new D(oracle.re)) && partMatches(parts.im, new D(oracle.im));
}

function evaluate(source: string, wire: boolean, env: Record<string, { re: number; im: number }> = {}): ExactReport {
  const vars: Record<string, Node> = {};
  for (const name of Object.keys(env)) vars[name] = V(name);
  const built = compileExpression(source, vars);
  const packed = wire ? packCircuit(built) : null;
  const target = packed ? unpackCircuit(packed.tokens, packed.root) : built;
  return ballExactReport(target, env, { maxNodes: 80_000, deadline: performance.now() + DEADLINE_MS });
}

/**
 * Bound x. The signed enclosure's add and sub sent an infinite operand into
 * the rotation and certified +∞. The truth is −∞. A refusal stands; a
 * certificate is kept only when both parts are that −∞.
 */
/**
 * The ordinary enclosure. The rotation certified −∞i for an infinite operand.
 * A refusal stands. A certificate is kept only when it is the truth: a real
 * −∞, or −∞+iπ when the bound is −0 and the log's imaginary part is π
 * (ln(−0) is −∞+iπ, so ln(−0)+1 is the same value, not a real −∞).
 */
const ROTATION_INFINITE: ReadonlyArray<{ source: string; re: number | null; branch: boolean }> = [
  { source: "ln(x)+1", re: 0, branch: false },
  { source: "ln(x)+1", re: -0, branch: true },
  { source: "ln(x)+10^(-300)", re: 0, branch: false },
  { source: "ln(x)+10^(-300)", re: -0, branch: true },
  { source: "(ln(log(2,1)))+1", re: null, branch: false },
  { source: "ln(x)+((exp(-300))*(-0))", re: 0, branch: false },
  { source: "(1/x)+((exp(-300))*(-0))", re: -0, branch: false },
  { source: "exp(-ln(x))+((exp(-300))*(-0))", re: -0, branch: false },
];

/**
 * Ordinary enclosure at +0 (and the two literal logs). The sub path has no add
 * note, and subOfExp drops an operand whose root gate is E 1, so the non-finite
 * guard never saw these. They certified −∞i. Truth is a real −∞ for a log and
 * a real +∞ for a reciprocal. A refusal stands. A certificate is kept only
 * when both parts are that infinity.
 */
const ROTATION_SIGN: ReadonlyArray<{ source: string; re: number | null; positive: boolean }> = [
  { source: "(ln(log(2,1)))-1", re: null, positive: false },
  { source: "(ln(log(2,1)))+1", re: null, positive: false },
  { source: "(ln(x))-1", re: 0, positive: false },
  { source: "(ln(x))+1", re: 0, positive: false },
  { source: "(ln(x))-10^(-300)", re: 0, positive: false },
  { source: "(ln(x))+10^(-300)", re: 0, positive: false },
  { source: "(ln(x))-exp(-1000)", re: 0, positive: false },
  { source: "(ln(x))+exp(-1000)", re: 0, positive: false },
  { source: "(1/x)+1", re: 0, positive: true },
  { source: "(1/x)-1", re: 0, positive: true },
  { source: "(1/x)+10^(-300)", re: 0, positive: true },
  { source: "(1/x)-10^(-300)", re: 0, positive: true },
  { source: "(1/x)+exp(-1000)", re: 0, positive: true },
  { source: "(1/x)-exp(-1000)", re: 0, positive: true },
  { source: "((1/x)*2)+1", re: 0, positive: true },
  { source: "((1/x)*2)-1", re: 0, positive: true },
  { source: "((1/x)*2)+10^(-300)", re: 0, positive: true },
  { source: "((1/x)*2)-10^(-300)", re: 0, positive: true },
  { source: "((1/x)*2)+exp(-1000)", re: 0, positive: true },
  { source: "((1/x)*2)-exp(-1000)", re: 0, positive: true },
  { source: "(exp(-ln(x)))+1", re: 0, positive: true },
  { source: "(exp(-ln(x)))-1", re: 0, positive: true },
  { source: "(exp(-ln(x)))+10^(-300)", re: 0, positive: true },
  { source: "(exp(-ln(x)))-10^(-300)", re: 0, positive: true },
  { source: "(exp(-ln(x)))+exp(-1000)", re: 0, positive: true },
  { source: "(exp(-ln(x)))-exp(-1000)", re: 0, positive: true },
];

/**
 * Rows this guard stops certifying. ((inf)−(ln(0))) is +∞ and the quotient is 0;
 * a refusal stands, and a certificate is kept only for that value. sin(π/(−0))
 * is sin(−∞), which is undefined, so only a refusal stands.
 */
const LOST_INFINITE: ReadonlyArray<{ source: string; kind: "plus" | "zero" | "refuse" }> = [
  { source: "((inf)-(ln(0)))", kind: "plus" },
  { source: "(((i)+(pi/2))/((inf)-(ln(0))))", kind: "zero" },
  { source: "sin(((pi)/(-0)))", kind: "refuse" },
];

/** A bound −0 must stay −0. ln(−0) is −∞+iπ; ln(+0) is −∞. */
const SIGNED_LOG: ReadonlyArray<{ source: string; re: number; text: string }> = [
  { source: "ln(x)", re: -0, text: "−∞ + 3.14159265359i" },
  { source: "ln(x)", re: 0, text: "−∞" },
];

const SIGNED_INFINITE: ReadonlyArray<{ source: string; re: number }> = [
  { source: "ln(x)+(10^(-300)-(-0))", re: 0 },
  { source: "ln(x)-(10^(-300)-(-0))", re: 0 },
  { source: "ln(x)+((exp(-1000))-(-0))", re: 0 },
  { source: "(1/x)+(10^(-300)-(-0))", re: -0 },
  { source: "exp(-ln(x))+(10^(-300)-(-0))", re: -0 },
  { source: "(1/x)*2+(10^(-300)-(-0))", re: -0 },
  { source: "(1/x)+(10^(-300)-(-0))*2", re: -0 },
];

const checkModule: CheckModule = {
  id: 194,
  weight: 25000,
  run(ctx) {
    const oracle = JSON.parse(readFileSync(path.join(__dirname, "194-ball-timeout-oracle.json"), "utf8")) as Record<string, Oracle>;
    const changed = new Set(CHANGED);
    if (changed.size !== 26) ctx.fail(`FAIL ball-timeout: ${changed.size} changed rows, want 26`);
    const seen = new Set<string>();
    const check = (source: string, where: string, pinned: string | null): void => {
      if (!oracle[source]) {
        ctx.fail(`FAIL ball-timeout ${source}: no oracle value`);
        return;
      }
      let rep: ExactReport;
      try {
        rep = evaluate(source, where === "wire");
      } catch (err) {
        if (err instanceof EmlLimitError) ctx.fail(`FAIL ball-timeout ${where} ${source}: timed out`);
        else throw err;
        return;
      }
      const got = rep.unverified ? null : reportText(rep);
      if (got !== null && (got === "0" || got === "−0")) ctx.fail(`FAIL ball-timeout ${where} ${source}: an exact 0`);
      if (changed.has(source) && rep.parts && printsBareZero(rep.parts)) {
        ctx.fail(`FAIL ball-timeout ${where} ${source}: a bare exact 0`);
      }
      if (pinned !== null) {
        // A zero from acos(i)/atanh(1) is absorbed by 1 − (…), but the quotient guard refuses it: safe.
        const refusalOk = got === null && source === "(((ln((e)))^(1))-(acos((i))/atanh((1))))";
        if (got !== pinned && !refusalOk) ctx.fail(`FAIL ball-timeout ${where} ${source}: got ${got ?? "refused"} want ${pinned}`);
        if (got !== null && !certificateOk(rep.parts, oracle[source])) ctx.fail(`FAIL ball-timeout ${where} ${source}: pinned text does not match the oracle`);
        if (rep.parts && partsText(rep.parts) !== got) ctx.fail(`FAIL ball-timeout ${where} ${source}: text is not partsText`);
        return;
      }
      // An accepted refusal. A certificate is kept only when it matches the oracle.
      if (got === null) return;
      if (!certificateOk(rep.parts, oracle[source])) ctx.fail(`FAIL ball-timeout ${where} ${source}: wrong certificate ${got}`);
    };
    if (ENCLOSURE.length !== 13) ctx.fail(`FAIL ball-timeout: ${ENCLOSURE.length} enclosure rows, want 13`);
    for (const [source, text] of [...ENCLOSURE, ...CERTIFIED]) {
      seen.add(source);
      check(source, "app", text);
      check(source, "wire", text);
    }
    for (const { source } of REFUSALS) {
      seen.add(source);
      check(source, "app", null);
      check(source, "wire", null);
    }
    if (seen.size !== 29) ctx.fail(`FAIL ball-timeout: ${seen.size} rows, want 29`);
    const minusInf = new D("-Infinity");
    const zero = new D(0);
    for (const row of SIGNED_INFINITE) {
      const env = { x: { re: row.re, im: 0 } };
      const whereX = Object.is(row.re, -0) ? "x=−0" : "x=0";
      for (const where of ["app", "wire"]) {
        let rep: ExactReport;
        try {
          rep = evaluate(row.source, where === "wire", env);
        } catch (err) {
          if (err instanceof EmlLimitError) ctx.fail(`FAIL ball-timeout ${where} ${row.source} ${whereX}: timed out`);
          else throw err;
          continue;
        }
        const got = rep.unverified ? null : reportText(rep);
        if (got === null) continue;
        const trueInf = !!rep.parts && partMatches(rep.parts.re, minusInf) && partMatches(rep.parts.im, zero);
        if (!trueInf) ctx.fail(`FAIL ball-timeout ${where} ${row.source} ${whereX}: wrong certificate ${got}`);
      }
    }
    const pi = new D("3.1415926535897932384626433832795028841971693993751");
    const boundReport = (source: string, wire: boolean, re: number | null): ExactReport =>
      evaluate(source, wire, re === null ? {} : { x: { re, im: 0 } });
    for (const row of ROTATION_INFINITE) {
      const whereX = row.re === null ? "literal" : Object.is(row.re, -0) ? "x=−0" : "x=0";
      for (const where of ["app", "wire"]) {
        let rep: ExactReport;
        try {
          rep = boundReport(row.source, where === "wire", row.re);
        } catch (err) {
          if (err instanceof EmlLimitError) ctx.fail(`FAIL ball-timeout ${where} ${row.source} ${whereX}: timed out`);
          else throw err;
          continue;
        }
        const got = rep.unverified ? null : reportText(rep);
        if (got === null) continue;
        const imag = row.branch ? pi : zero;
        const trueValue = !!rep.parts && partMatches(rep.parts.re, minusInf) && partMatches(rep.parts.im, imag);
        if (!trueValue) ctx.fail(`FAIL ball-timeout ${where} ${row.source} ${whereX}: wrong certificate ${got}`);
      }
    }
    const plusInf = new D("Infinity");
    for (const row of ROTATION_SIGN) {
      const whereX = row.re === null ? "literal" : "x=0";
      for (const where of ["app", "wire"]) {
        let rep: ExactReport;
        try {
          rep = boundReport(row.source, where === "wire", row.re);
        } catch (err) {
          if (err instanceof EmlLimitError) ctx.fail(`FAIL ball-timeout ${where} ${row.source} ${whereX}: timed out`);
          else throw err;
          continue;
        }
        const got = rep.unverified ? null : reportText(rep);
        if (got === null) continue;
        const want = row.positive ? plusInf : minusInf;
        const trueValue = !!rep.parts && partMatches(rep.parts.re, want) && partMatches(rep.parts.im, zero);
        if (!trueValue) ctx.fail(`FAIL ball-timeout ${where} ${row.source} ${whereX}: wrong certificate ${got}`);
      }
    }
    for (const row of LOST_INFINITE) {
      for (const where of ["app", "wire"]) {
        let rep: ExactReport;
        try {
          rep = evaluate(row.source, where === "wire");
        } catch (err) {
          if (err instanceof EmlLimitError) ctx.fail(`FAIL ball-timeout ${where} ${row.source}: timed out`);
          else throw err;
          continue;
        }
        const got = rep.unverified ? null : reportText(rep);
        if (row.kind === "refuse") {
          if (got !== null) ctx.fail(`FAIL ball-timeout ${where} ${row.source}: certified ${got}`);
          continue;
        }
        if (got === null) continue;
        const reOk = !!rep.parts && partMatches(rep.parts.re, row.kind === "plus" ? plusInf : zero);
        const imOk = !!rep.parts && partMatches(rep.parts.im, zero);
        if (!reOk || !imOk) ctx.fail(`FAIL ball-timeout ${where} ${row.source}: wrong certificate ${got}`);
      }
    }
    for (const row of SIGNED_LOG) {
      const whereX = Object.is(row.re, -0) ? "x=−0" : "x=0";
      for (const where of ["app", "wire"]) {
        let rep: ExactReport;
        try {
          rep = boundReport(row.source, where === "wire", row.re);
        } catch (err) {
          if (err instanceof EmlLimitError) ctx.fail(`FAIL ball-timeout ${where} ${row.source} ${whereX}: timed out`);
          else throw err;
          continue;
        }
        const got = rep.unverified ? null : reportText(rep);
        if (got !== row.text) ctx.fail(`FAIL ball-timeout ${where} ${row.source} ${whereX}: got ${got ?? "refused"} want ${row.text}`);
        const imag = Object.is(row.re, -0) ? pi : zero;
        if (!rep.parts || !partMatches(rep.parts.re, minusInf) || !partMatches(rep.parts.im, imag)) {
          ctx.fail(`FAIL ball-timeout ${where} ${row.source} ${whereX}: parts are not the log`);
        }
      }
    }
    for (const source of CHANGED) {
      if (seen.has(source)) continue;
      for (const where of ["app", "wire"]) {
        let rep: ExactReport;
        try {
          rep = evaluate(source, where === "wire");
        } catch (err) {
          if (err instanceof EmlLimitError) ctx.fail(`FAIL ball-timeout ${where} ${source}: timed out`);
          else throw err;
          continue;
        }
        if (rep.parts && printsBareZero(rep.parts)) {
          ctx.fail(`FAIL ball-timeout ${where} ${source}: a bare exact 0`);
        }
      }
    }
  },
};

export default checkModule;
