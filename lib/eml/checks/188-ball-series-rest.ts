import { ballExactReport } from "../ball-report";
import { exactPayload, reportText } from "../exact";
import { seriesMeaningsOf } from "../facts";
import { tArcsin } from "../library";
import { V, type Node } from "../node";
import { compileExpression } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Round 10's six series-shortcut rows. The large-argument ones are Theorem A
 * (the side is re-checked on the ball; an axis keeps the circuit's real part).
 * The tiny ones take the tail exponent from the ball's decimal magnitude,
 * including a quotient whose float magnitude underflowed. The sinh row's
 * imaginary part is a bound from sin; the real digits are the value.
 */
const ROWS: Array<[string, string]> = [
  ["asinh(1e200)", "461.210165779369"],
  ["atanh((exp(-1000)))", "5.075958897549×10^−435"],
  ["(sinh((exp(-1000)))-sin((10^(-130))))", "−1×10^−130 + (0 to 1299 digits)i"],
  ["(sin(sin((1e-320)))*asin((((10^300))^(1))))", "1.570796326795×10^−320 − 6.914686750788×10^−318i"],
  ["((((((2))^(i)))^(i))-((asin((10^300)))^(2)))", "478126.961214094376 + 2172.312909814943i"],
  ["atanh(((exp(-1000))/(exp(800))))", "1.861798063065×10^−782"],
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
    if (sides.length !== 1 || sides[0] !== "U") ctx.fail(`FAIL series-rest side: asin(10^200) marks ${sides.join(",") || "none"}`);
  },
};

export default checkModule;
