import { entry } from "../../../components/calculator/entry";
import { readScalar } from "../../../components/keyTables";
import { ballExactReport } from "../ball-report";
import { c, close, type C } from "../complex";
import { exactToFloat, exactEvaluate } from "../exact";
import { APP_SUB_WORD, APP_WORDS, variableRpnFromNode } from "../export";
import { V, evaluateReport, nodeFromRpn, type Node } from "../node";
import { compileExpression } from "../parse";
import { reportText } from "../report";
import type { CheckModule } from "./_types";

/**
 * Scaled variable subtraction is K 249 and addition is K 263:
 * k · raw(x/k, y/k) and k · raw(x/k, −(y/k)), with k = √(y²) − ln B
 * and B = 111E11EEE. |y/k| < 1, so the raw word needs no rotation.
 * Check 115 compares the compiler with the exported words. This check pins the
 * words themselves, samples the cut and the outside of the old rotSub strip,
 * and pins the sign of a zero result for constants, variable bindings, and a
 * loaded word.
 */
const SUB_WORD =
  "1111111111111EEE1EE11EE1EEEE1EE1111111yEE1EEyE1EE1EE1EEE1EE1E111E11EEEEEE1EE111111111111EEE1EE11EE1EEEE1EE1111111yEE1EEyE1EE1EE1EEE1EE1E111E11EEEEEE1EE1xE1EE111111111111EEE1EE11EE1EEEE1EE1111111yEE1EEyE1EE1EE1EEE1EE1E111E11EEEEEE1EE1yE1EE1E1EEE1EE1E";
const ADD_WORD =
  "1111111111111EEE1EE11EE1EEEE1EE1111111yEE1EEyE1EE1EE1EEE1EE1E111E11EEEEEE1EE111111111111EEE1EE11EE1EEEE1EE1111111yEE1EEyE1EE1EE1EEE1EE1E111E11EEEEEE1EE1xE1EE11111E1EEEE111111111111EEE1EE11EE1EEEE1EE1111111yEE1EEyE1EE1EE1EEE1EE1E111E11EEEEEE1EE1yE1EE1E1EE1EEE1EE1E";

const subNode = () => compileExpression("x-y", { x: V("x"), y: V("y") });
const addNode = () => compileExpression("x+y", { x: V("x"), y: V("y") });

function zeroText(v: C): string {
  const part = (n: number) => (Object.is(n, -0) ? "-0" : Object.is(n, 0) ? "+0" : String(n));
  return `${part(v.re)}+${part(v.im)}i`;
}

function loaded(word: string, x: string, y: string): Node {
  const fields = { x: readScalar(x, "x"), y: readScalar(y, "y") };
  const item = entry(nodeFromRpn(word.split("")), word, "exact", {}, fields);
  return item.target ?? item.node;
}

function ballText(node: Node, env: Record<string, C> = {}): string {
  const ball = ballExactReport(node, env, { maxNodes: 80_000 });
  return ball.unverified ? "refused" : reportText(ball).replace(/\u200b/g, "");
}

const checkModule: CheckModule = {
  id: 275,
  weight: 2000,
  run(ctx) {
    const sub = variableRpnFromNode(subNode(), 100_000);
    const add = variableRpnFromNode(addNode(), 100_000);
    if (sub !== SUB_WORD || sub !== APP_SUB_WORD || sub.length !== 249) {
      ctx.fail("FAIL scaled sub word", sub?.length, sub === APP_SUB_WORD);
    }
    if (add !== ADD_WORD || add !== APP_WORDS.add?.word || add.length !== 263) {
      ctx.fail("FAIL scaled add word", add?.length, add === APP_WORDS.add?.word);
    }

    const samples: Array<{ op: "sub" | "add"; x: C; y: C; want: C }> = [
      { op: "sub", x: c(1), y: c(0, 80 * Math.PI), want: c(1, -80 * Math.PI) },
      { op: "sub", x: c(3, 4), y: c(-5, 12), want: c(8, -8) },
      { op: "add", x: c(3, 4), y: c(-5, 12), want: c(-2, 16) },
      { op: "sub", x: c(-2), y: c(-1), want: c(-1) },
      { op: "add", x: c(-2), y: c(-1), want: c(-3) },
      { op: "sub", x: c(0, 1), y: c(0, -1), want: c(0, 2) },
      { op: "add", x: c(0, 1), y: c(0, -1), want: c(0) },
      { op: "sub", x: c(100), y: c(40, -7), want: c(60, 7) },
      { op: "add", x: c(100), y: c(40, -7), want: c(140, -7) },
    ];
    for (const row of samples) {
      const node = row.op === "sub" ? subNode() : addNode();
      const env = { x: row.x, y: row.y };
      const got = evaluateReport(node, env);
      const exact = exactToFloat(exactEvaluate(node, env, { maxNodes: 80_000 }));
      if (got.overflowed || !close(got.value, row.want, 1e-8) || !close(exact, row.want, 1e-8)) {
        ctx.fail("FAIL scaled sample", row.op, row.x, row.y, got.value, exact, row.want);
      }
    }

    const p0 = c(0);
    const m0 = c(-0);
    const one = c(1);
    // Float is the gate walk. Exact is the high-precision walk: a real −0 has imag +0 there.
    // Ball is the recognized-operation certificate, the same signs as the previous circuit.
    const variableZeros: Array<[string, Node, C, C, string, string, string]> = [
      ["(+0)-(+0)", subNode(), p0, p0, "+0++0i", "+0++0i", "0"],
      ["(-0)-(-0)", subNode(), m0, m0, "-0+-0i", "-0++0i", "0"],
      ["(-0)-(+0)", subNode(), m0, p0, "-0+-0i", "-0++0i", "−0"],
      ["(+0)-(-0)", subNode(), p0, m0, "+0++0i", "+0++0i", "0"],
      ["1-1", subNode(), one, one, "+0++0i", "+0++0i", "0"],
      ["(-0)+(-0)", addNode(), m0, m0, "-0+-0i", "-0++0i", "−0"],
      ["(+0)+(-0)", addNode(), p0, m0, "+0++0i", "+0++0i", "0"],
      ["(-0)+(+0)", addNode(), m0, p0, "-0+-0i", "-0++0i", "0"],
      ["(+0)+(+0)", addNode(), p0, p0, "+0++0i", "+0++0i", "0"],
    ];
    for (const [label, node, x, y, floatWant, exactWant, ballWant] of variableZeros) {
      const got = evaluateReport(node, { x, y });
      const exact = exactToFloat(exactEvaluate(node, { x, y }, { maxNodes: 80_000 }));
      const ball = ballText(node, { x, y });
      if (zeroText(got.value) !== floatWant || zeroText(exact) !== exactWant || ball !== ballWant) {
        ctx.fail("FAIL variable zero sign", label, zeroText(got.value), zeroText(exact), ball, "want", floatWant, exactWant, ballWant);
      }
    }

    const constants: Array<[string, string]> = [
      ["0-0", "+0++0i"],
      ["(-0)-(-0)", "+0++0i"],
      ["(-0)-(0)", "-0++0i"],
      ["0-(-0)", "+0++0i"],
      ["1-1", "+0++0i"],
      ["(-0)+(-0)", "-0++0i"],
      ["0+(-0)", "+0++0i"],
      ["(-0)+0", "+0++0i"],
      ["0+0", "+0++0i"],
    ];
    for (const [source, want] of constants) {
      const node = compileExpression(source, {});
      const got = evaluateReport(node);
      const exact = exactToFloat(exactEvaluate(node, {}, { maxNodes: 80_000 }));
      if (zeroText(got.value) !== want || zeroText(exact) !== want) {
        ctx.fail("FAIL constant zero sign", source, zeroText(got.value), zeroText(exact), "want", want);
      }
    }

    if (!sub || !add) return;
    // A loaded −0 is the same refusal the previous word produced. +0 and 1 − 1 certify 0.
    const loadedRows: Array<[string, string, string, string, string, string]> = [
      ["x-y", "0", "0", "+0++0i", "0", "(+0)-(+0)"],
      ["x-y", "-0", "-0", "-0+-0i", "refused", "(-0)-(-0)"],
      ["x-y", "-0", "0", "-0+-0i", "refused", "(-0)-(+0)"],
      ["x-y", "0", "-0", "+0++0i", "refused", "(+0)-(-0)"],
      ["x-y", "1", "1", "+0++0i", "0", "1-1"],
      ["x+y", "-0", "-0", "-0+-0i", "refused", "(-0)+(-0)"],
      ["x+y", "0", "-0", "+0++0i", "refused", "(+0)+(-0)"],
      ["x+y", "-0", "0", "-0+-0i", "refused", "(-0)+(+0)"],
    ];
    for (const [source, x, y, floatWant, ballWant, label] of loadedRows) {
      const node = loaded(source === "x-y" ? sub : add, x, y);
      const got = evaluateReport(node);
      const ball = ballText(node);
      if (zeroText(got.value) !== floatWant || ball !== ballWant) {
        ctx.fail("FAIL loaded zero sign", label, zeroText(got.value), ball, "want", floatWant, ballWant);
      }
    }
  },
};

export default checkModule;
