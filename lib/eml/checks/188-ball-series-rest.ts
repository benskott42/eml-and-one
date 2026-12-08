import { ballExactReport } from "../ball-report";
import { exactPayload, reportText } from "../report";
import { seriesMeaningsOf } from "../facts";
import { tArcsin, tArtanh, tSinh } from "../library";
import { V, input, type Node } from "../node";
import { compileExpression } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Round 10's six series-shortcut rows, plus tiny sinh/atanh regressions where float
 * underflows to 0 (with and without tinyTailExp, nested, and on a shared argument).
 * The large-argument ones are Theorem A (the side is re-checked on the ball; an axis
 * keeps the circuit's real part). The tiny ones take the tail exponent from the ball's
 * decimal magnitude, including a quotient whose float magnitude underflowed. The sinh
 * row's imaginary part is a bound from sin; the real digits are the value.
 */
const ROWS: Array<[string, string]> = [
  ["asinh(1e200)", "461.210165779369"],
  ["atanh((exp(-1000)))", "5.075958897549×10^−435"],
  ["(sinh((exp(-1000)))-sin((10^(-130))))", "−1×10^−130"],
  ["(sin(sin((1e-320)))*asin((((10^300))^(1))))", "1.570796326795×10^−320 + 6.914686750788×10^−318i"],
  ["((((((2))^(i)))^(i))-((asin((10^300)))^(2)))", "478126.961214094376 − 2172.312909814943i"],
  ["atanh(((exp(-1000))/(exp(800))))", "1.861798063065×10^−782"],
  // Regression for self-looping SeriesMeaning (m.arg === n) and float-underflow tiny sinh/atanh.
  ["sinh(exp(-1000))", "5.075958897549×10^−435"],
  ["sinh(exp(-1000)+exp(-1001))", "6.943299820189×10^−435"],
  ["atanh(exp(-1000)+exp(-1001))", "6.943299820189×10^−435"],
  ["sinh(sinh(exp(-1000)))", "5.075958897549×10^−435"],
  ["atanh(sinh(exp(-1000)+exp(-1001)))", "6.943299820189×10^−435"],
  ["sinh(10^(-400))", "1×10^−400"],
  ["atanh(10^(-400))", "1×10^−400"],
];

function walk(n: Node, seen: Set<Node>, out: Node[]): void {
  if (seen.has(n)) return;
  seen.add(n);
  out.push(n);
  if (n.type === "eml") {
    walk(n.a, seen, out);
    walk(n.b, seen, out);
  }
}

const checkModule: CheckModule = {
  id: 188,
  weight: 40000,
  run(ctx) {
    for (const [source, want] of ROWS) {
      const rep = ballExactReport(compileExpression(source, {}), {}, { maxNodes: 80_000, deadline: performance.now() + 60_000 });
      const got = rep.unverified ? null : reportText(rep);
      if (got !== want) ctx.fail(`FAIL series-rest ${source}: got ${got ?? `refused ${rep.ballReason}`} want ${want}`);
      if (rep.unverified) continue;
      const packed = packCircuit(compileExpression(source, {}));
      const wired = exactPayload(reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report);
      if (JSON.stringify(wired) !== JSON.stringify(exactPayload(rep))) ctx.fail(`FAIL series-rest wire ${source}`);
    }
    // A large real variable is the asymptotic, and the side is part of the mark.
    const z = V("z");
    const root = tArcsin(z);
    const nodes: Node[] = [];
    walk(root, new Set(), nodes);
    const asym = nodes.flatMap((n) => seriesMeaningsOf(n).filter((m) => m.fn === "asinAsym"));
    // A free variable has no magnitude, so the generic lowering is the inverse, not the asymptotic.
    if (asym.length !== 0) ctx.fail(`FAIL series-rest: asin(z) took the asymptotic (${asym.length})`);
    const big = compileExpression("asin(10^200)", {});
    const bigNodes: Node[] = [];
    walk(big, new Set(), bigNodes);
    const sides = bigNodes.flatMap((n) => seriesMeaningsOf(n).filter((m) => m.fn === "asinAsym").map((m) => m.side));
    if (sides.length !== 1 || sides[0] !== "L") ctx.fail(`FAIL series-rest side: asin(10^200) marks ${sides.join(",") || "none"}`);
    // Cancellation around a float-underflowed sinh/atanh (where tinyTailExp is null) must not fold to exact 0.
    for (const cancel of [
      "(sinh(exp(-1000)+exp(-1001))+1)-((exp(-1000)+exp(-1001))+1)",
      "(atanh(exp(-1000)+exp(-1001))+1)-((exp(-1000)+exp(-1001))+1)",
    ]) {
      const rep = ballExactReport(compileExpression(cancel, {}), {}, { maxNodes: 80_000, deadline: performance.now() + 60_000 });
      const got = rep.unverified ? null : reportText(rep);
      if (got === "0") ctx.fail(`FAIL series-rest cancel ${cancel}: certified exact 0`);
      const packed = packCircuit(compileExpression(cancel, {}));
      const wired = exactPayload(reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report);
      if (JSON.stringify(wired) !== JSON.stringify(exactPayload(rep))) ctx.fail(`FAIL series-rest cancel wire ${cancel}`);
    }
    // Tiny sinh/atanh on an interned input leaf must not mutate the leaf and must survive the wire.
    const leaf = input({ re: 1e-10, im: 0 }, "tiny-leaf");
    for (const [name, fn] of [
      ["sinh", tSinh],
      ["atanh", tArtanh],
    ] as const) {
      const n = fn(leaf);
      if (seriesMeaningsOf(leaf).length !== 0) ctx.fail(`FAIL series-rest leaf mutation (${name})`);
      const rep = ballExactReport(n, {}, { maxNodes: 80_000, deadline: performance.now() + 60_000 });
      const got = rep.unverified ? null : reportText(rep);
      if (got !== "1×10^−10") ctx.fail(`FAIL series-rest leaf ${name}: got ${got ?? "refused"} want 1×10^−10`);
      const packed = packCircuit(n);
      const wired = exactPayload(reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report);
      if (JSON.stringify(wired) !== JSON.stringify(exactPayload(rep))) ctx.fail(`FAIL series-rest leaf wire ${name}`);
    }
  },
};

export default checkModule;
