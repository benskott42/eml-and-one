import { ballExactReport } from "../ball-report";
import { reportText } from "../report";
import { applyBinaryNode, applyUnaryNode } from "../library";
import type { Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * A key press leaves the values already on the stack reading the same.
 *
 * The tiny sinh and artanh shortcut returned its operand and wrote the series error bound
 * on it: 10^(−100)·i read 1×10^−100i, and after sinh and Undo "(0 to 298 digits) +
 * 1×10^−100i"; 10^(−7) went from 1×10^−7 to "couldn't verify". The same marks made
 * x − 1/10^100 on the real 10^(−100) refused instead of 0.
 */
const text = (r: ReturnType<typeof ballExactReport>) => (r.unverified ? "refused" : reportText(r).replace(/​/g, ""));
const app = (n: Node) => text(ballExactReport(n, {}, { maxNodes: 80_000 }));
const wire = (n: Node) => {
  const p = packCircuit(n);
  return text(reportUnpacked(p.tokens, p.root, 80_000, {}, undefined, "ball").report);
};

/** A stack value, and another spelling of it. */
const OPERANDS: ReadonlyArray<readonly [string, string]> = [
  ["10^(-100)*i", "i/10^100"],
  ["10^(-100)", "1/10^100"],
  ["10^(-7)", "1/10^7"],
  ["5*10^(-7)", "5/10^7"],
  ["10^(-7)*i", "i/10^7"],
  ["10^(-300)*i", "i/10^300"],
  ["(1+i)*10^(-100)", "(1+i)/10^100"],
];

/**
 * Typed forms. Each bound is true: the values are 0, about 1.7×10^−22 (sinh x − x),
 * and about −1.7×10^−301 (sinh x − atanh x at 10^(−100)). The result of sinh has its own node, and two
 * of them in one expression still subtract to a bound.
 */
const TYPED: ReadonlyArray<readonly [string, string]> = [
  ["sinh(10^(-100)*i)", "1×10^−100i"],
  ["sinh(1e-7)-1e-7", "0 to 19 digits"],
  ["sinh(9*10^(-7))-sinh(9*10^(-7))", "0 to 16 digits"],
  ["sinh(10^(-100))-sinh(10^(-100))", "0 to 298 digits"],
  ["sinh(10^(-100))-atanh(10^(-100))", "0 to 298 digits"],
];

const checkModule: CheckModule = {
  id: 213,
  weight: 4000,
  run(ctx) {
    for (const [source, twin] of OPERANDS) {
      for (const key of ["sinh", "artanh"]) {
        const x = compileExpression(source, {});
        const other = compileExpression(twin, {});
        const readings = () => [app(x), wire(x), app(applyBinaryNode("sub", x, other)), wire(applyBinaryNode("sub", x, other))].join(" | ");
        const before = readings();
        applyUnaryNode(key, x);
        const after = readings();
        if (after !== before) ctx.fail(`FAIL check 213 ${key} changed the operand ${source}`, "before", before, "after", after);
      }
    }
    // The worker must keep the three nodes apart. Merged there, their difference was x − x and
    // its square root a certified 0; the true roots are about 10^(−150).
    const z = "(1+i)*10^(-100)";
    const t = compileExpression(z, {});
    const pressed = [applyUnaryNode("sinh", t), applyUnaryNode("artanh", t), applyBinaryNode("mul", compileExpression("1", {}), t)];
    const roots: Array<[string, Node]> = [
      ["keys sinh − artanh", applyUnaryNode("sqrt", applyBinaryNode("sub", pressed[0]!, pressed[1]!))],
      ["keys sinh − 1·t", applyUnaryNode("sqrt", applyBinaryNode("sub", pressed[0]!, pressed[2]!))],
      ["typed sinh − atanh", compileExpression(`sqrt(sinh(${z})-atanh(${z}))`, {})],
      ["typed sinh − 1·t", compileExpression(`sqrt(sinh(${z})-1*(${z}))`, {})],
    ];
    for (const [name, node] of roots) {
      const here = app(node);
      const there = wire(node);
      if (here === "0" || there === "0") ctx.fail(`FAIL check 213 certified 0 for ${name}`, "app", here, "wire", there);
    }

    for (const [source, want] of TYPED) {
      const here = app(compileExpression(source, {}));
      const there = wire(compileExpression(source, {}));
      if (here !== want || there !== want) ctx.fail(`FAIL check 213 typed ${source}`, "app", here, "wire", there, "want", want);
    }
  },
};

export default checkModule;
