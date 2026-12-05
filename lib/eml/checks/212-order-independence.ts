import { ballExactReport } from "../ball-report";
import { reportText } from "../report";
import { applyBinaryNode } from "../library";
import type { Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * A result must not depend on what else was compiled before it was evaluated.
 *
 * 1. Sum and difference notes expired at the next compile, and the ball engine and the
 *    wire read them through that expiry. A node evaluated after any other compile lost
 *    them: (1/0)−(π/3+3π/2), which a fresh evaluation refuses, was certified −∞i.
 * 2. a + 0 and 0 + a return a itself, and then marked a with its series-shortcut error
 *    bound: asin(10^(−240))^3 read "0 to 718 digits" instead of 1×10^−720, typed with
 *    "+0", or as an earlier stack row after adding a 0 to it.
 */
const text = (r: ReturnType<typeof ballExactReport>) => (r.unverified ? "refused" : reportText(r).replace(/​/g, ""));
const app = (n: Node) => text(ballExactReport(n, {}, { maxNodes: 40_000 }));
const wire = (n: Node) => {
  const p = packCircuit(n);
  return text(reportUnpacked(p.tokens, p.root, 40_000, {}, undefined, "ball").report);
};
/** Compile, then compile something unrelated before reading. */
const stale = (source: string): Node => {
  const node = compileExpression(source, {});
  compileExpression("1", {});
  return node;
};

const INFINITE: ReadonlyArray<readonly [string, 1 | -1]> = [["ln(0)", -1], ["inf", 1], ["(-inf)", -1], ["(1/0)", 1]];
const FINITE = ["1", "pi", "(-pi)", "(pi/3+3*pi/2)", "(pi/6-pi/3)", "(-1-e)", "(10^30+pi)", "exp(1)^3"];
const FORMS: ReadonlyArray<readonly [(i: string, a: string, b: string) => string, 1 | -1]> = [
  [(i, a) => `${i}+${a}`, 1],
  [(i, a) => `${i}-${a}`, 1],
  [(i, a) => `${a}-${i}`, -1],
  [(i, a, b) => `(${i}+${a})-${b}`, 1],
  [(i, a, b) => `${b}-(${i}+${a})`, -1],
];

const checkModule: CheckModule = {
  id: 212,
  weight: 4000,
  run(ctx) {
    // Infinite sums: every reading is a refusal or the right infinity, before and after
    // another compile, on the page's path and the worker's.
    for (const [inf, sign] of INFINITE) {
      for (const [form, flip] of FORMS) {
        for (let k = 0; k < FINITE.length; k += 1) {
          const source = form(inf, FINITE[k]!, FINITE[(k * 7 + 3) % FINITE.length]!);
          const want = sign * flip > 0 ? "∞" : "−∞";
          const fresh = app(compileExpression(source, {}));
          const late = app(stale(source));
          const lateWire = wire(stale(source));
          if (late !== fresh || lateWire !== wire(compileExpression(source, {}))) {
            ctx.fail("FAIL check 212 stale reading differs", source, "fresh", fresh, "late", late, "late wire", lateWire);
          }
          for (const got of [fresh, late, lateWire]) {
            if (got !== "refused" && got !== want) ctx.fail("FAIL check 212 wrong infinity", source, "got", got, "want", want);
          }
        }
      }
    }

    // The worker path reads the same twice.
    const flip = compileExpression("(ln(0)+(pi/6))-((pi/3)+(3*pi/2))", {});
    const first = wire(flip);
    const second = wire(flip);
    if (first !== second) ctx.fail("FAIL check 212 worker path changed on repeat", first, second);

    // Adding zero keeps the answer, and leaves the operand as it was.
    for (const source of ["asin(10^(-240))^3", "sinh(10^(-240))^3", "atanh(10^(-240))^3", "asin(10^(-100))^3"]) {
      const plain = app(compileExpression(source, {}));
      for (const typed of [`${source}+0`, `0+${source}`, `${source}-0`]) {
        const got = app(compileExpression(typed, {}));
        const gotWire = wire(compileExpression(typed, {}));
        if (got !== plain || gotWire !== plain) ctx.fail("FAIL check 212 adding zero", typed, "app", got, "wire", gotWire, "want", plain);
      }
      for (const zeroFirst of [true, false]) {
        const a = compileExpression(source, {});
        const zero = compileExpression("0", {});
        const sum = zeroFirst ? applyBinaryNode("add", zero, a) : applyBinaryNode("add", a, zero);
        if (app(sum) !== plain || app(a) !== plain) ctx.fail("FAIL check 212 stack row changed by + 0", source, "sum", app(sum), "row", app(a), "want", plain);
      }
    }
  },
};

export default checkModule;
