import Decimal from "decimal.js";
import { seriesEnclose } from "../ball-series";
import { ballExactReport } from "../ball-report";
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
 * so a cancellation that used to refuse or print "0 to N digits" is the tail's value.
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
        if (text !== "refused" && !text.startsWith("0 to ")) {
          const want = `5×10^−${(BigInt(k) * BigInt(2) + BigInt(1)).toString()}`;
          if (text !== want) ctx.fail(`FAIL tiny-series edge ${source}: ${text} want ${want} or refused`);
        }
      }
      if (k === "4500000000000001" && (got.app !== "refused" || got.wire !== "refused") && !got.app.startsWith("0 to ")) {
        ctx.fail(`FAIL tiny-series underflow certified: ${got.app}`);
      }
    }

    const wide = both("tan(0.6)-0.6");
    if (wide.app !== "0.084136808342" || wide.wire !== wide.app) ctx.fail(`FAIL tiny-series tan(0.6)-0.6: ${wide.app} wire ${wide.wire}`);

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
