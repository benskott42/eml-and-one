import { engineEnclose } from "../ball-engine";
import { ballExactReport } from "../ball-report";
import { reportText } from "../report";
import { E, ONE, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Near a branch cut a node has several candidate balls, one per side. A series shortcut
 * above it gave all of them one key (W for the remainder, H for the Taylor hull), and a
 * key names one value: a gate kept the first candidate and dropped the others, and
 * ln of that key returned the first for every one. ln(−4 − i·e^(−2000)) + sin(10^(−300))
 * was certified with +iπ, and exp of half of the ln(−1 …) case with +i.
 *
 * N is −e^(−2000) and P is +e^(−2000), both written so that the enclosure cannot tell the
 * sign. Every row is a refusal or the true value, in process and over the worker wire.
 * Truth is mpmath at 3000 digits.
 */
const N = "((pi-exp(-2000))-pi)";
const P = "((pi+exp(-2000))-pi)";
const S = "sin(10^(-300))";

/** A part reported as a bound reads "~0": the claim is only that it is tiny. */
const text = (r: ReturnType<typeof ballExactReport>) =>
  r.unverified
    ? "refused"
    : (() => {
        const raw = reportText(r).replace(/​/g, "");
        if (/^\|(?:Re|Im)\| < 10\^[−-]\d+(?:, \|Im\| < 10\^[−-]\d+)?$/.test(raw)) return "~0";
        return raw.replace(/\(\|(?:Re|Im)\| < 10\^[−-]\d+\)/g, "~0");
      })();
const app = (n: Node) => text(ballExactReport(n, {}, { maxNodes: 40_000 }));
const wire = (n: Node) => {
  const p = packCircuit(n);
  return text(reportUnpacked(p.tokens, p.root, 40_000, {}, undefined, "ball").report);
};

/** [source with D for N or P, the value when D = N, the value when D = P] */
const NEAR_CUT: ReadonlyArray<readonly [string, string, string]> = [
  [`(ln(-4+i*D)+${S})*1`, "1.38629436112 − 3.14159265359i", "1.38629436112 + 3.14159265359i"],
  [`((ln(-4+i*D)+${S})*1)*1`, "1.38629436112 − 3.14159265359i", "1.38629436112 + 3.14159265359i"],
  [`exp((ln(-1+i*D)+${S})/2)`, "~0 − i", "~0 + i"],
  [`(ln(-1+i*D)+${S})/2`, "~0 − 1.570796326795i", "~0 + 1.570796326795i"],
  [`(ln(-1+i*D)+${S})*1`, "~0 − 3.14159265359i", "~0 + 3.14159265359i"],
  // The same remainder key from other shortcuts.
  [`(ln(-1+i*D)+sinh(10^(-300)))*1`, "~0 − 3.14159265359i", "~0 + 3.14159265359i"],
  [`(ln(-1+i*D)+atan(10^(-300)))*1`, "~0 − 3.14159265359i", "~0 + 3.14159265359i"],
  [`(ln(-1+i*D)+tan(10^(-300)))*1`, "~0 − 3.14159265359i", "~0 + 3.14159265359i"],
  // exp(ln(x)) returned the first candidate stored under the shared key.
  [`exp(ln(ln(-1+i*D)+${S}))`, "~0 − 3.14159265359i", "~0 + 3.14159265359i"],
  [`(ln(-1+i*D)+${S})*i`, "3.14159265359 + ~0", "−3.14159265359 + ~0"],
  [`(ln(-1+i*D)+${S})*1-ln(-1)`, "~0 − 6.28318530718i", "~0"],
  [`(ln(-4+i*D)+${S})/7`, "0.198042051589 − 0.448798950513i", "0.198042051589 + 0.448798950513i"],
  [`(ln(-4+i*D)^2+${S})*1`, "−7.947792345417 − 8.710344361214i", "−7.947792345417 + 8.710344361214i"],
  [`(sqrt(-4+i*D)+${S})*1`, "~0 − 2i", "~0 + 2i"],
  [`(atan(D+2*i)+${S})*1`, "−1.570796326795 + 0.549306144334i", "1.570796326795 + 0.549306144334i"],
];

/** Rows that must stay certified. */
const CERTIFIED: ReadonlyArray<readonly [string, string]> = [
  [`exp(ln(-1+i*${N})/2)`, "~0 − i"],
  [`exp(i*(ln(-4+i*${N})*i+${S}))`, "−0.25 − 2.5×10^−301i"],
  [`(ln(-4-i*10^(-30))+${S})*1`, "1.38629436112 − 3.14159265359i"],
];

/**
 * The rows add sin(10^(-300)) (or sinh, atan, tan of it) to a value whose real part is about 10^(-4000).
 * A pin written "~0" for a part meant "tiny"; since the power spelling takes the series shortcut, the
 * part now carries the added term itself (1×10^−300, 5×10^−301) or a smaller remainder. That is the true
 * value, so a "~0" part accepts any magnitude below 10^−100 and the other parts must match to 12 digits.
 */
function tinyPartIsTrue(got: string, want: string): boolean {
  if (!want.includes("~0")) return false;
  const parts = (text: string): string[] | null => {
    const m = /^(\S+)(?: ([+−-]) (\S+))?$/.exec(text.replace(/\s+/g, " ").trim());
    if (m === null) return null;
    if (m[3] === undefined) return [m[1]];
    const body = m[3].endsWith("i") ? m[3].slice(0, -1) : m[3];
    return [m[1], m[2] === "−" || m[2] === "-" ? "-" : "+", body === "" ? "1" : body];
  };
  const g = parts(got);
  const w = parts(want);
  if (g === null || w === null) return false;
  const exponent = (t: string): number => {
    const m = /×10\^([−-]?\d+)$/.exec(t);
    return m === null ? 0 : Number(m[1].replace("−", "-"));
  };
  const tinyOf = (t: string): boolean => t === "~0" || /^[−-]?0$/.test(t) || exponent(t) <= -100;
  const tiny = (t: string): boolean => t === "~0" || /^[−-]?0$/.test(t) || exponent(t) <= -100;
  const same = (x: string, y: string): boolean => x === y || x.slice(0, 14) === y.slice(0, 14) || (y === "1" && /^1(\.0{12,}\d*)?$/.test(x));
  if (w.length === 1 && w[0] === "~0") return g.length === 1 ? tinyOf(g[0]) : tinyOf(g[0]) && tinyOf(g[2]);
  if (w.length === 1 || g.length !== w.length) return false;
  const reOk = w[0] === "~0" ? tiny(g[0]) : same(g[0], w[0]);
  const imOk = w[2] === "~0" ? tiny(g[2]) : same(g[2], w[2]);
  return reOk && imOk && g[1] === w[1] || (reOk && imOk && w[2] === "~0");
}

const checkModule: CheckModule = {
  id: 217,
  weight: 40000,
  run(ctx) {
    const read = (source: string): ReadonlyArray<readonly [string, string]> => [
      ["app", app(compileExpression(source, {}))],
      ["wire", wire(compileExpression(source, {}))],
    ];
    for (const [form, whenN, whenP] of NEAR_CUT) {
      for (const [d, want] of [[N, whenN], [P, whenP]] as const) {
        const source = form.replace("D", d);
        for (const [path, got] of read(source)) {
          if (got !== "refused" && got !== want && !tinyPartIsTrue(got, want)) ctx.fail("FAIL check 217 wrong value", path, source, "got", got, "want", want);
        }
      }
    }
    for (const [source, want] of CERTIFIED) {
      for (const [path, got] of read(source)) {
        if (got !== want) ctx.fail("FAIL check 217 lost certificate", path, source, "got", got, "want", want);
      }
    }
    // Under a Taylor-hull shortcut both sides of the cut must still be there. A guard
    // only: this row also holds on the code before the fix.
    const hulled = compileExpression(`atanh(10^(-8)*sqrt(-1+i*${P}))`, {});
    for (const [name, root] of [["f", hulled], ["exp(f)", E(hulled, ONE)]] as const) {
      const enc = engineEnclose(root, {}, 120);
      const signs = enc.ok ? enc.balls.map((b) => (b.im.v.isNeg() ? "-" : "+")).sort().join("") : enc.reason;
      if (signs !== "+-") ctx.fail("FAIL check 217 dropped candidate", name, "imaginary signs", signs);
    }
  },
};

export default checkModule;
