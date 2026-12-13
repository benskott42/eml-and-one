import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import {
  V,
  exportPrecisionRegistry,
  importPrecisionRegistry,
  isolateCircuit,
  nodeFromRpn,
  resetPrecisionRegistryForTests,
  type Node,
} from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Key-built and pole-reciprocal sign regressions (W10, W12, and the keys half of W13).
 *
 * The inv key built the raw quotient. That word prints an unsigned 0 over a
 * real infinity, so 1/(−∞) certified +0 while typing 1/x certified −0, and the
 * next reciprocal flipped. 1/ln(0) is the same reciprocal and was not a
 * separate sweep row.
 *
 * Each key press also rebuilds π. π − π is then two circuits. Once an earlier
 * row has raised the working precision, the ball only bounds that difference,
 * and (1/(π−π)·(−1))·2 certifies +∞. Real π differences cancel to exact 0,
 * while imaginary πi − πi is +0i (Annex G.5.2) whose real reciprocal is ∓∞i.
 * Finite reciprocals of real poles take the same directed-infinity sign path as
 * typed division, so (1/(1/(π−π)))·(−1) and 1/((1/(π−π))·(−1)) certify −0.
 */
function shown(item: Pick<Entry, "node" | "target">): string {
  const node = item.target ?? item.node;
  const packed = packCircuit(node);
  const report = reportUnpacked(packed.tokens, packed.root, 80_000).report;
  const wire = report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
  const ball = ballExactReport(node, {}, { maxNodes: 80_000 });
  const screen = ball.unverified ? "refused" : reportText(ball).replace(/\u200b/g, "");
  if (wire !== screen) return `split wire=${wire} screen=${screen}`;
  return screen;
}

function wordOf(source: string): string | null {
  const w = variableRpnFromNode(compileExpression(source, { x: V("x"), y: V("y"), z: V("z") }), 100_000);
  if (!w) return null;
  return Array.isArray(w) ? w.join("") : w;
}

function loadedText(source: string, fields: Record<string, string> = {}): { loaded: string; fresh: string } {
  const word = wordOf(source);
  if (!word) return { loaded: "no-word", fresh: "no-word" };
  const bound: Record<string, Node> = {};
  for (const name of ["x", "y", "z"] as const) {
    if (word.includes(name) && fields[name] !== undefined) bound[name] = readScalar(fields[name]!, name);
  }
  const item = entry(nodeFromRpn(word.split("")), word, "exact", {}, bound);
  const loaded = shown(item);
  const snapshot = exportPrecisionRegistry();
  resetPrecisionRegistryForTests();
  try {
    const freshItem = isolateCircuit(() => {
      const b2: Record<string, Node> = {};
      for (const name of ["x", "y", "z"] as const) {
        if (word.includes(name) && fields[name] !== undefined) b2[name] = readScalar(fields[name]!, name);
      }
      return entry(nodeFromRpn(word.split("")), word, "exact", {}, b2);
    });
    return { loaded, fresh: shown(freshItem) };
  } finally {
    resetPrecisionRegistryForTests();
    importPrecisionRegistry(snapshot);
  }
}

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const load = (name: "x" | "y", text: string): Entry =>
  entry(nodeFromRpn([name]), name, "exact", {}, { [name]: readScalar(text, name) });
const unary = (name: string, arg: Entry): Entry => {
  const pressed = pressUnary(name, arg);
  return entry(pressed.node, name, "exact", arg.bound, arg.boundNodes, arg.skipAgreement, pressed.target);
};
const binary = (name: string, x: Entry, y: Entry): Entry => {
  const pressed = pressBinary(name, x, y);
  return entry(pressed.node, name, "exact", pressed.bound, pressed.boundNodes, pressed.skipAgreement, pressed.target);
};
const typed = (source: string, x = "2", y = "2"): string =>
  shown({ node: compileSubmission(source, x, y).node });

const checkModule: CheckModule = {
  id: 243,
  weight: 400,
  run(ctx) {
    const expect = (label: string, got: string, want: string) => {
      if (got !== want) ctx.fail("FAIL check 243", label, "got", got, "want", want);
    };
    const expectLoaded = (source: string, want: string | readonly string[], fields: Record<string, string> = {}) => {
      const allowed = Array.isArray(want) ? want : [want];
      const { loaded, fresh } = loadedText(source, fields);
      if (!allowed.includes(loaded)) ctx.fail("FAIL check 243 loaded", source, "got", loaded, "want", allowed.join("|"));
      if (!allowed.includes(fresh)) ctx.fail("FAIL check 243 fresh", source, "got", fresh, "want", allowed.join("|"));
    };

    const negInf = load("x", "-inf");
    const inv = unary("inv", negInf);
    expect("keys 1/x x=-inf", shown(inv), "−0");
    expect("keys push -inf inv", shown(unary("inv", push("-inf"))), "−0");
    expect("typed 1/x x=-inf", typed("1/x", "-inf", "2"), "−0");
    expect("keys (1/x)*(-1) x=-inf", shown(binary("mul", inv, push("-1"))), "0");
    expect("keys 1/(1/x) x=-inf", shown(unary("inv", inv)), "−∞");
    expect("keys (1/x)^(-1) x=-inf", shown(binary("pow", inv, push("-1"))), "−∞");
    expect("keys y/(1/x) x=-inf y=2", shown(binary("div", load("y", "2"), inv)), "−∞");
    expectLoaded("1/x", "refused", { x: "-inf" });
    expectLoaded("1/(1/x)", "refused", { x: "-inf" });

    for (const [x, y] of [
      ["1e-300", "-inf"],
      ["inf", "-1"],
      ["5e-324", "-inf"],
    ] as const) {
      const prod = binary("mul", load("x", x), load("y", y));
      const reciprocal = unary("inv", prod);
      expect(`keys 1/(x*y) x=${x} y=${y}`, shown(reciprocal), "−0");
      expect(`keys 1/(1/(x*y)) x=${x} y=${y}`, shown(unary("inv", reciprocal)), "−∞");
      expect(`keys (1/(x*y))^(-1) x=${x} y=${y}`, shown(binary("pow", reciprocal, push("-1"))), "−∞");
    }
    expect("keys 1/(1/(y*x)) x=5e-324 y=-inf", shown(unary("inv", unary("inv", binary("mul", load("y", "-inf"), load("x", "5e-324"))))), "−∞");
    expectLoaded("1/(x*y)", "refused", { x: "5e-324", y: "-inf" });

    // Same directed −∞ as −inf, not filed on its own. 1/+∞ stays +0.
    expect("keys 1/ln(0)", shown(unary("inv", push("ln(0)"))), "−0");
    expect("keys (1/ln(0))*(-1)", shown(binary("mul", unary("inv", push("ln(0)")), push("-1"))), "0");
    expect("keys 1/inf", shown(unary("inv", push("inf"))), "0");
    expect("keys (1/inf)*(-1)", shown(binary("mul", unary("inv", push("inf")), push("-1"))), "−0");
    expect("keys 1/(-1/0)", shown(unary("inv", binary("div", push("-1"), push("0")))), "−0");
    expect("typed 1/(-1/0)", typed("1/(-1/0)"), "−0");

    const diff = binary("sub", push("pi"), push("pi"));
    const invDiff = unary("inv", diff);
    const pole = binary("mul", invDiff, push("-1"));
    expect("keys pi-pi", shown(diff), "0");
    expect("keys (1/(pi-pi)*(-1))*2", shown(binary("mul", pole, push("2"))), "−∞");
    expect("keys (1/(pi-pi)*(-1))*(-1)", shown(binary("mul", pole, push("-1"))), "∞");
    expect("typed (1/(pi-pi)*(-1))*2", typed("(1/(pi-pi)*(-1))*2"), "−∞");
    expect("typed (1/(pi-pi)*(-1))*(-1)", typed("(1/(pi-pi)*(-1))*(-1)"), "∞");
    expectLoaded("(1/(pi-pi)*(-1))*2", "−∞");
    expectLoaded("(1/(pi-pi)*(-1))*(-1)", "∞");

    // Reciprocal of a real pole returns signed 0, so *(-1) and ^(-1) keep −0.
    expect("keys (1/(1/(pi-pi)))*(-1)", shown(binary("mul", unary("inv", invDiff), push("-1"))), "−0");
    expect("typed (1/(1/(pi-pi)))*(-1)", typed("(1/(1/(pi-pi)))*(-1)"), "−0");
    expect("keys -(1/(1/(pi-pi)))", shown(unary("minus", unary("inv", invDiff))), "−0");
    expect("typed -(1/(1/(pi-pi)))", typed("-(1/(1/(pi-pi)))"), "−0");
    expect("keys 1/((1/(pi-pi))*(-1))", shown(unary("inv", pole)), "−0");
    expect("typed 1/((1/(pi-pi))*(-1))", typed("1/((1/(pi-pi))*(-1))"), "−0");
    expect("keys ((1/(pi-pi))*(-1))^(-1)", shown(binary("pow", pole, push("-1"))), "−0");
    expect("typed ((1/(pi-pi))*(-1))^(-1)", typed("((1/(pi-pi))*(-1))^(-1)"), "−0");
    expect("keys ((1/(pi-pi))*(-1))^3", shown(binary("pow", pole, push("3"))), "−∞");

    // πi − πi is +0i, and 1/(+0i) is −∞i. Folding it to a real +0 certified +∞.
    const imagDiff = binary("sub", binary("mul", push("pi"), push("i")), binary("mul", push("pi"), push("i")));
    const imagPole = unary("inv", imagDiff);
    expect("keys 1/(pi*i-pi*i)", shown(imagPole), "−∞i");
    expect("typed 1/(pi*i-pi*i)", typed("1/(pi*i-pi*i)"), "−∞i");
    expect("keys (1/(pi*i-pi*i))*(-1)", shown(binary("mul", imagPole, push("-1"))), "∞i");
    expect("typed (1/(pi*i-pi*i))*(-1)", typed("(1/(pi*i-pi*i))*(-1)"), "∞i");
    expect("keys (1/(1/(pi*i-pi*i)))*(-1)", shown(binary("mul", unary("inv", imagPole), push("-1"))), "0");
    expect("typed (1/(1/(pi*i-pi*i)))*(-1)", typed("(1/(1/(pi*i-pi*i)))*(-1)"), "0");
    expectLoaded("1/(pi*i-pi*i)", "−∞i");
    expectLoaded("(1/(pi*i-pi*i))*(-1)", "∞i");
    expectLoaded("(1/(1/(pi*i-pi*i)))*(-1)", "0");
    const imagInf = binary("mul", push("inf"), push("i"));
    expect("keys 1/(inf*i)", shown(unary("inv", imagInf)), "0 − 0i");
    expect("typed 1/(inf*i)", typed("1/(inf*i)"), "0 − 0i");
    // Multiplying that key's I(−0) by −1 is not a lattice step the press wrote (INV-K), so the key refuses.
    // Typed folding is I(+0), which prints 0.
    expect("keys (1/(inf*i))*(-1)", shown(binary("mul", unary("inv", imagInf), push("-1"))), "refused");
    expect("typed (1/(inf*i))*(-1)", typed("(1/(inf*i))*(-1)"), "0");

    // Reciprocals of these imag zeros must refuse (truth ∓∞i, not real ∞).
    // Negating first makes a typed I(±0) terminal, so the word is withheld.
    const uZeroInv = unary("inv", imagInf);
    expect("keys 1/(-(1/(inf*i)))", shown(unary("inv", unary("minus", uZeroInv))), "refused");
    expect("keys 1/((1/(inf*i))*(-1))", shown(unary("inv", binary("mul", uZeroInv, push("-1")))), "refused");
    expect("keys 1/((1/(inf*i))*(-2))", shown(unary("inv", binary("mul", uZeroInv, push("-2")))), "refused");
    for (const src of ["1/(-(1/(inf*i)))", "1/(-(i/inf))"]) {
      expect(`typed ${src}`, typed(src), "refused");
      expectLoaded(src, "no-word");
    }
    for (const src of ["1/((1/(inf*i))*(-1))", "1/((1/(inf*i))*(-2))", "1/((i/inf)*(-2))", "1/((1/(inf*i))/(-2))"]) {
      expect(`typed ${src}`, typed(src), "refused");
      expectLoaded(src, "refused");
    }
    expect("typed (1/(inf*i))/(-2)", typed("(1/(inf*i))/(-2)"), "0");
    expectLoaded("(1/(inf*i))/(-2)", ["0", "no-word"]);
    for (const src of ["(1/(inf*i))*x", "(i/inf)*x"]) {
      expect(`typed ${src} x=-1`, typed(src, "-1", "0"), "0");
      expectLoaded(src, "refused", { x: "-1" });
    }
    for (const src of ["(1/(inf*i))^(i*0)", "(i/inf)^(0*i)"]) {
      expect(`typed ${src}`, typed(src), "refused");
      expectLoaded(src, ["refused", "no-word"]);
    }
  },
};

export default checkModule;
