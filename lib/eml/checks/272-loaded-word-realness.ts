import { entry } from "../../../components/calculator/entry";
import { readScalar } from "../../../components/keyTables";
import { divWordOf, ipiRotSubShape } from "../ball-engine";
import { ballExactReport } from "../ball-report";
import { maskBoundDigits } from "../exact-parts";
import { variableRpnFromNode } from "../export";
import { tAdd, tExp, tMinusOne } from "../library";
import { rawDiv, rotSubCircuit } from "../lowering";
import { nodeFromRpn, type Node, V } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import { quotientRealPartOne } from "../zero-part";
import type { CheckModule } from "./_types";

/**
 * Loaded tan(x) at a real x is real. The circuit's exp(2ix)+1 is rotSub, and
 * 2/(e^{iθ}+1) has real part 1 when the divisor ball excludes 0.
 * An off-axis input keeps an imaginary part. A resolved one has the sign of
 * ε·f'(x). One the ball cannot separate from 0 stays a bound, not an exact 0.
 * tan(0) and tan(−0) stay unsigned. Checks 117, 119, 141, and 265 are untouched.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : maskBoundDigits(reportText(report).replace(/\u200b/g, ""));
}

function routes(node: Node): { app: string; wire: string } {
  const packed = packCircuit(node);
  return {
    app: cert(ballExactReport(node, {}, { maxNodes: 80_000 })),
    wire: cert(reportUnpacked(packed.tokens, packed.root, 80_000).report),
  };
}

function loaded(source: string, x: string): { app: string; wire: string } {
  const word = variableRpnFromNode(compileExpression(source, { x: V("x") }), 100_000);
  if (word === null) return { app: "no-word", wire: "no-word" };
  const item = entry(nodeFromRpn(word.split("")), word, "exact", {}, { x: readScalar(x, "x") });
  return routes(item.target ?? item.node);
}

/** "real" drops the imaginary part; "bound" contains 0; a number is the imag sign. */
function imagOf(text: string): "real" | "bound" | "refused" | 1 | -1 {
  if (text === "refused" || text === "no-word") return "refused";
  if (text.includes("|Im|")) return "bound";
  if (text.includes(" + ")) return 1;
  if (text.includes(" − ")) return -1;
  if (text.endsWith("i")) return text.startsWith("−") ? -1 : 1;
  return "real";
}

function realSign(text: string): -1 | 1 | 0 {
  if (text === "refused" || text === "no-word" || text.includes("|Re|") || text.startsWith("|Im|") || text === "0" || text === "−0") return 0;
  return text.startsWith("−") ? -1 : 1;
}

const REAL_TAN: Array<[string, string]> = [
  ["1", "1.557407724655"],
  ["0.3", "0.30933624961"],
  ["-2", "2.185039863262"],
  ["100", "−0.587213915157"],
  ["10^6", "−0.373624453988"],
  ["10^(-5)", "0.0000100000000003"],
  ["1.5707963267948966", "5.199850618872×10^16"],
];

const OFF_X = ["1", "0.3", "-2", "100", "10^6", "10^(-5)", "1.5707963267948966"];
const FNS = ["tan", "sin", "cos", "tanh"] as const;
/**
 * 10^(−300) is resolved, except tanh at 10^6: sech²(10^6) underflows, so the
 * imaginary part is a bound. The two smaller offsets sit under the enclosure.
 */
const OFFSETS: Array<{ eps: string; resolved: boolean }> = [
  { eps: "10^(-300)*i", resolved: true },
  { eps: "10^(-1000)*i", resolved: false },
  { eps: "i*exp(-2000)", resolved: false },
];

const checkModule: CheckModule = {
  id: 272,
  weight: 90000,
  run(ctx) {
    const q = quotientRealPartOne();
    if (!q.plain) ctx.fail("FAIL check 272 quotient 2/(1+e^{iθ}) real part is not 1");
    if (q.scaled) ctx.fail("FAIL check 272 quotient 2/(1+e^{iθ}·e^ε) cancelled to 1");
    if (q.contained) ctx.fail("FAIL check 272 quotient cancelled although the divisor ball contains 0");

    const rot = rotSubCircuit(tExp(V("x")), tMinusOne());
    const hit = ipiRotSubShape(rot);
    if (!hit || hit.a.type !== "eml" || hit.a.b.type !== "one" || hit.b !== tMinusOne()) {
      ctx.fail("FAIL check 272 A1 did not read rotSub(exp x, −1) as that subtraction");
    }
    const div = hit ? divWordOf(rot) : null;
    if (!div) ctx.fail("FAIL check 272 rotSub is not a div word");
    else {
      const crafted = rawDiv(div.x, tAdd(div.y, compileExpression("10^(-600)", {})));
      if (ipiRotSubShape(crafted)) ctx.fail("FAIL check 272 A1 matched T/(iπ + 10^(-600))");
    }

    for (const [x, want] of REAL_TAN) {
      const got = loaded("tan(x)", x);
      if (got.app !== want || got.wire !== want) ctx.fail("FAIL check 272 loaded tan", x, "got", got.app, got.wire, "want", want);
    }
    const zero = loaded("tan(x)", "0");
    if (zero.app !== "|Im| < 10^−N" || zero.wire !== "|Im| < 10^−N") ctx.fail("FAIL check 272 tan(0) signed a zero", zero.app, zero.wire);
    const negZero = loaded("tan(x)", "-0");
    if (negZero.app !== "refused" || negZero.wire !== "refused") ctx.fail("FAIL check 272 tan(−0)", negZero.app, negZero.wire);
    const pole = loaded("tan(x)", "pi/2");
    if (pole.app !== "refused" || pole.wire !== "refused") ctx.fail("FAIL check 272 tan(pi/2)", pole.app, pole.wire);

    const slope = new Map<string, -1 | 1>();
    for (const x of OFF_X) {
      const cos = realSign(loaded("cos(x)", x).app);
      const sin = realSign(loaded("sin(x)", x).app);
      if (cos === 0 || sin === 0) {
        ctx.fail("FAIL check 272 real sin/cos has no sign", x);
        continue;
      }
      slope.set(`sin:${x}`, cos);
      slope.set(`cos:${x}`, sin === 1 ? -1 : 1);
      slope.set(`tan:${x}`, 1);
      slope.set(`tanh:${x}`, 1);
    }

    for (const fn of FNS) {
      for (const x of OFF_X) {
        const d = slope.get(`${fn}:${x}`);
        if (d === undefined) continue;
        for (const offset of OFFSETS) {
          for (const side of [1, -1] as const) {
            const field = `${x}${side < 0 ? "-" : "+"}${offset.eps}`;
            const got = loaded(`${fn}(x)`, field);
            const want = (side * d) as 1 | -1;
            for (const [route, text] of [["app", got.app], ["wire", got.wire]] as const) {
              const imag = imagOf(text);
              const underflow = fn === "tanh" && x === "10^6";
              if (imag === "real" || imag === "refused") {
                ctx.fail("FAIL check 272 off-axis dropped Im", fn, field, route, text);
              } else if (imag === "bound") {
                if (offset.resolved && !underflow) ctx.fail("FAIL check 272 off-axis Im unresolved", fn, field, route, text);
              } else if (imag !== want) {
                ctx.fail("FAIL check 272 off-axis Im sign", fn, field, route, text, "want", want);
              }
            }
          }
        }
      }
    }
  },
};

export default checkModule;
