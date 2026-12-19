import Decimal from "decimal.js";
import { engineEnclose } from "../ball-engine";
import { seriesEnclose } from "../ball-series";
import { ballExactReport } from "../ball-report";
import { isWholeBoundText } from "../exact-parts";
import { decadeOf, seriesMeaningsOf } from "../facts";
import { tCosh, tSin, tTan } from "../library";
import { input, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit, unpackCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Tiny-argument residuals (out5, check 278). The tail is a fresh exclusive series,
 * so a cancellation that used to refuse or print "|Re| < 10^−N" / "|Im| < 10^−N" is the tail's value.
 * Screen text was checked against the Taylor term the remainder proof keeps.
 */

const BUDGET = { maxNodes: 80_000, deadline: 0 };

function shown(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/​/g, "");
}

function both(source: string): { app: string; wire: string; report: ExactReport } {
  const node = compileExpression(source, {});
  const packed = packCircuit(node);
  const report = ballExactReport(node, {}, { ...BUDGET, deadline: performance.now() + 60_000 });
  const wire = reportUnpacked(packed.tokens, packed.root, 80_000).report;
  return { app: shown(report), wire: shown(wire), report };
}

function walk(node: Node, seen: Set<Node>, out: Node[]): void {
  if (seen.has(node)) return;
  seen.add(node);
  out.push(node);
  if (node.type === "eml") {
    walk(node.a, seen, out);
    walk(node.b, seen, out);
  }
}

const checkModule: CheckModule = {
  id: 278,
  weight: 25000,
  run(ctx) {
    const rows: Array<[string, string]> = [
      ["cosh(10^(-478))-1", "5×10^−957"],
      ["cosh(10^(-1000))-1", "5×10^−2001"],
      ["cosh(10^(-240))-1", "5×10^−481"],
      ["cosh((1+i)*10^(-300))-1", "−1.666666666667×10^−1201 + 1×10^−600i"],
      ["cos(i*10^(-300))-1", "5×10^−601"],
      ["cos((1+i)*10^(-300))-1", "−1.666666666667×10^−1201 − 1×10^−600i"],
      ["exp((1+i)*10^(-300))-1", "1×10^−300 + 1×10^−300i"],
      ["exp(i*10^(-300))-1", "−5×10^−601 + 1×10^−300i"],
      ["(exp(10^(-479))-1)*10^479", "1"],
      ["tan(10^(-300))-10^(-300)", "3.333333333333×10^−901"],
      ["(sin(10^(-300))-10^(-300))*10^900", "−0.166666666667"],
      ["(tan(10^(-300))-10^(-300))*10^900", "0.333333333333"],
      ["sin(i*10^(-300))-i*10^(-300)", "1.666666666667×10^−901i"],
      ["tanh(i*10^(-300))-i*10^(-300)", "3.333333333333×10^−901i"],
      ["tanh((1+i)*10^(-300))-(1+i)*10^(-300)", "6.666666666667×10^−901 − 6.666666666667×10^−901i"],
      ["sqrt(1+i*10^(-300))-1", "1.25×10^−601 + 5×10^−301i"],
      ["sqrt(1+10^(-1000))-1", "5×10^−1001"],
      ["atan(10^(-300))-10^(-300)", "−3.333333333333×10^−901"],
      ["sinh(10^(-300))-10^(-300)", "1.666666666667×10^−901"],
      ["atanh(10^(-300))-10^(-300)", "3.333333333333×10^−901"],
      ["asin(10^(-300))-10^(-300)", "1.666666666667×10^−901"],
      ["1-cosh(10^(-300))", "−5×10^−601"],
    ];
    for (const [source, want] of rows) {
      const got = both(source);
      if (got.app !== want || got.wire !== want) ctx.fail(`FAIL tiny-series ${source}: app ${got.app} wire ${got.wire} want ${want}`);
    }

    const pureImag = both("sin(i*10^(-300))-i*10^(-300)");
    const re = pureImag.report.parts?.re;
    if (!re || re.kind !== "exact" || re.text !== "0") ctx.fail(`FAIL tiny-series exact real zero: ${re ? `${re.kind} ${re.kind === "bound" ? re.n : re.text}` : "no parts"}`);

    // Exponent edges. A refusal is allowed. A certified value must be the tail, never 0, never another digit.
    // 10^(−(4.5·10^15+1)) squares below the exponent floor, so that one must not certify digits.
    const edges = ["1000000", "1000000000000", "2250000000000000", "2250000000000001", "4500000000000001"];
    for (const k of edges) {
      const source = `cosh(10^(-${k}))-1`;
      const got = both(source);
      for (const text of [got.app, got.wire]) {
        if (text === "0" || text === "−0") ctx.fail(`FAIL tiny-series edge exact 0: ${source} ${text}`);
        if (text !== "refused" && !isWholeBoundText(text)) {
          const want = `5×10^−${(BigInt(k) * BigInt(2) + BigInt(1)).toString()}`;
          if (text !== want) ctx.fail(`FAIL tiny-series edge ${source}: ${text} want ${want} or refused`);
        }
      }
      if (k === "4500000000000001" && (got.app !== "refused" || got.wire !== "refused") && !isWholeBoundText(got.app)) {
        ctx.fail(`FAIL tiny-series underflow certified: ${got.app}`);
      }
    }

    const wide = both("tan(0.6)-0.6");
    if (wide.app !== "0.084136808342" || wide.wire !== wide.app) ctx.fail(`FAIL tiny-series tan(0.6)-0.6: ${wide.app} wire ${wide.wire}`);

    // sin and tan of 10^(−400) are each the lead x, not the exact decimal of x.
    // sin − tan is −(1/2)·10^(−1200). Stamping x's decimal on f(x) made the
    // difference the exact 0. A bound that still contains that tail is not that 0.
    const sinMinusTan = both("sin(10^(-400))-tan(10^(-400))");
    for (const [where, text] of [
      ["app", sinMinusTan.app],
      ["wire", sinMinusTan.wire],
    ] as const) {
      if (text === "0" || text === "−0") ctx.fail(`FAIL tiny-series sin-tan exact 0 (${where})`);
    }
    // sin(x)/x = 1 − (1/6)·10^(−800). Twelve places may print 1. An exact point
    // at 1 does not contain the tail.
    const sinOverXNode = compileExpression("sin(10^(-400))/10^(-400)", {});
    const sinOverXPacked = packCircuit(sinOverXNode);
    const sinOverXTruth = new Decimal(1).sub(new Decimal(10).pow(-800).div(6));
    for (const [where, target] of [
      ["app", sinOverXNode],
      ["wire", unpackCircuit(sinOverXPacked.tokens, sinOverXPacked.root)],
    ] as const) {
      const report = ballExactReport(target, {}, { ...BUDGET, deadline: performance.now() + 60_000 });
      const part = report.parts?.re;
      if (!report.unverified && part?.kind === "exact" && part.text === "1") ctx.fail(`FAIL tiny-series sin/x exact 1 (${where})`);
      const enc = engineEnclose(target, {}, 480, { words: true, maxNodes: 80_000 });
      if (!enc.ok) {
        ctx.fail(`FAIL tiny-series sin/x enclose (${where}) ${enc.reason}`);
        continue;
      }
      const ball = enc.balls[0];
      if (!ball || ball.re.r.isZero()) {
        ctx.fail(`FAIL tiny-series sin/x exact 1 (${where})`);
        continue;
      }
      const lo = ball.re.v.sub(ball.re.r);
      const hi = ball.re.v.add(ball.re.r);
      if (lo.gt(sinOverXTruth) || hi.lt(sinOverXTruth)) ctx.fail(`FAIL tiny-series sin/x missed the tail (${where})`);
    }

    const root = compileExpression("cosh(10^(-300))-1", {});
    const nodes: Node[] = [];
    walk(root, new Set(), nodes);
    const arg = nodes.find((n) => decadeOf(n) === -300);
    if (!arg || seriesMeaningsOf(arg).length !== 0) ctx.fail("FAIL tiny-series: the argument was mutated");
    const meaning = seriesMeaningsOf(root);
    if (meaning.length !== 1 || meaning[0]?.fn !== "coshm1" || meaning[0]?.exclusive !== true) ctx.fail(`FAIL tiny-series meaning: ${meaning.map((m) => `${m.fn}${m.exclusive ? "!" : ""}`).join(",") || "none"}`);
    const packed = packCircuit(root);
    const token = packed.tokens.find((t) => t.k === "E" && t.ser === "coshm1");
    if (!token || token.k !== "E" || token.ex !== 1) ctx.fail("FAIL tiny-series wire exclusive");
    const back = seriesMeaningsOf(unpackCircuit(packed.tokens, packed.root));
    if (back.length !== 1 || back[0]?.exclusive !== true) ctx.fail("FAIL tiny-series wire unpack exclusive");

    const leaf = input({ re: 1e-8, im: 0 }, "tail-leaf");
    for (const [name, fn] of [
      ["sin", tSin],
      ["cosh", tCosh],
      ["tan", tTan],
    ] as const) {
      fn(leaf);
      if (seriesMeaningsOf(leaf).length !== 0) ctx.fail(`FAIL tiny-series leaf mutation (${name})`);
    }

    const ball = seriesEnclose("coshm1", { v: new Decimal("1e-300"), r: new Decimal(0) }, { v: new Decimal(0), r: new Decimal(0) }, 120);
    const truth = new Decimal("5e-601");
    if (!ball || !ball.imZero || truth.sub(ball.re.v).abs().gt(ball.re.r)) ctx.fail("FAIL tiny-series enclosure missed 5e-601");
    if (ball && truth.mul(2).sub(ball.re.v).abs().lte(ball.re.r)) ctx.fail("FAIL tiny-series enclosure swallowed a factor-of-two mutant");
  },
};

export default checkModule;
