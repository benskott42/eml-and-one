import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { reportText } from "../report";
import { variableRpnFromNode } from "../export";
import { V, nodeFromRpn, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * A value must not depend on how it was entered. Typed with the x field, built with stack
 * keys on a loaded program x, or loaded as a program word, each route gives the typed
 * answer or refuses.
 *
 * 1. Keys built on the symbolic x, and x was substituted afterwards: the rebuilt gates had
 *    no sum notes (x = 1/0, x + π was −∞i), and x − x had already folded to 0 (x = ∞).
 * 2. The mark on a zero such as i·0, whose signed parts are not tracked, stayed in the
 *    parser: cos(2)·x certified −0 with that zero in the x field, or from the keys.
 */

/** The screen's exact path: pack, post to the worker function, read the report. */
function shown(item: Pick<Entry, "node" | "target" | "boundNodes">): string {
  const packed = packCircuit(item.target ?? item.node);
  const bound = item.target ? undefined : item.boundNodes;
  const envNodes = bound ? Object.fromEntries(Object.entries(bound).map(([name, node]) => [name, packCircuit(node)])) : undefined;
  const report = reportUnpacked(packed.tokens, packed.root, 80_000, {}, envNodes).report;
  return report.unverified ? "refused" : reportText(report).replace(/​/g, "");
}

const typed = (source: string, x: string) => shown({ node: compileSubmission(source, x, "2").node });
/** A scalar pushed on the stack. */
const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
/** A program word loaded with the x field. */
const load = (word: string, x: string): Entry =>
  entry(nodeFromRpn(word.split("")), word, "exact", {}, word.includes("x") ? { x: readScalar(x, "x") } : undefined);
const key = (name: string, a: Entry, b: Entry): Entry => {
  const p = pressBinary(name, a, b);
  return entry(p.node, name, "exact", p.bound, p.boundNodes, p.skipAgreement, p.target);
};
const unary = (name: string, a: Entry): Entry => {
  const p = pressUnary(name, a);
  return entry(p.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, p.target);
};
const wordOf = (source: string): string => {
  const word = variableRpnFromNode(compileExpression(source, { x: V("x") as Node }), 100_000);
  if (!word) throw new Error(`no word for ${source}`);
  return Array.isArray(word) ? word.join("") : word;
};

const checkModule: CheckModule = {
  id: 218,
  weight: 2000,
  run(ctx) {
    const expect = (label: string, got: string, want: string) => {
      if (got !== want) ctx.fail("FAIL check 218", label, "got", got, "want", want);
    };

    // Sums on a loaded x read as typed.
    for (const [x, want] of [["1/0", "∞"], ["inf", "∞"], ["ln(0)", "−∞"], ["-inf", "−∞"]] as const) {
      for (const [name, source] of [["add", "x+pi"], ["sub", "x-pi"]] as const) {
        expect(`typed ${source} x=${x}`, typed(source, x), want);
        expect(`keys ${source} x=${x}`, shown(key(name, load("x", x), push("pi"))), want);
      }
      expect(`keys x-x x=${x}`, shown(key("sub", load("x", x), load("x", x))), "refused");
    }
    expect("keys x-x x=2", shown(key("sub", load("x", "2"), load("x", "2"))), "0");
    // A later key and a rebuild (mode switch) keep the field circuits.
    const sum = key("add", load("x", "1/0"), push("pi"));
    expect("keys (x+pi)+1 x=1/0", shown(key("add", sum, push("1"))), "∞");
    const again = entry(sum.node, sum.caption, "exact", sum.bound, sum.boundNodes, sum.skipAgreement, sum.target);
    expect("rebuilt x+pi x=1/0", shown(again), "∞");

    // A zero with untracked signed parts refuses on every route that reads its sign.
    for (const x of ["i*0", "0*i", "-(i*0)", "(i*0)^1", "0/i"]) {
      // The product itself is an unsigned 0 (check 222); anything reading its sign refuses.
      expect(`literal cos(2)*${x}`, typed(`cos(2)*(${x})`, "1"), "0");
      expect(`typed cos(2)*x x=${x}`, typed("cos(2)*x", x), "0");
      expect(`typed ln(cos(2)*x) x=${x}`, typed("ln(cos(2)*x)", x), "refused");
      expect(`keys push cos(2)*${x}`, shown(key("mul", push("cos(2)"), push(x))), "0");
      expect(`keys load cos(2)*x x=${x}`, shown(key("mul", push("cos(2)"), load("x", x))), "0");
      expect(`keys ln(cos(2)*x) x=${x}`, shown(unary("ln", key("mul", push("cos(2)"), load("x", x)))), "refused");
      for (const source of ["ln(x*i)", "ln(cos(2)*x)", "x/i"]) expect(`word ${source} x=${x}`, shown(load(wordOf(source), x)), "refused");
    }
    expect("keys i 0 * cos(2) *", shown(key("mul", key("mul", push("i"), push("0")), push("cos(2)"))), "refused");
    expect("keys 0 cos(2) * i /", shown(key("div", key("mul", push("0"), push("cos(2)")), push("i"))), "0");
    // The mark does not stop the value itself, or reach other zeros.
    expect("x=i*0 alone", typed("x", "i*0"), "0");
    expect("loaded x=i*0 alone", shown(load("x", "i*0")), "0");
    expect("cos(2)*x x=0", typed("cos(2)*x", "0"), "−0");
    expect("keys cos(2)*(-0)", shown(key("mul", push("cos(2)"), push("-0"))), "0");
  },
};

export default checkModule;
