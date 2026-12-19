import { entry, type Entry } from "../../../components/calculator/entry";
import { pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { EmlError, V, nodeFromRpn, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * min and max of a complex value were certified. A variable has no imaginary
 * range, so the real formula was built anyway, and its principal square root
 * is not min or max. A known real point now follows IEEE, including the sign
 * of zero: the formula's absolute value had mapped both zeros to +0.
 * hypot stays the principal square root. One neighbor is filed below.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/​/g, "");
}

function app(item: Pick<Entry, "node" | "target">): string {
  return cert(ballExactReport(item.target ?? item.node, {}, { maxNodes: 80_000 }));
}

function shown(item: Pick<Entry, "node" | "target" | "boundNodes">): string {
  const packed = packCircuit(item.target ?? item.node);
  const bound = item.target ? undefined : item.boundNodes;
  const envNodes = bound ? Object.fromEntries(Object.entries(bound).map(([name, node]) => [name, packCircuit(node)])) : undefined;
  return cert(reportUnpacked(packed.tokens, packed.root, 80_000, {}, envNodes).report);
}

function typed(source: string, x = "1", y = "2"): string {
  try {
    return shown({ node: compileSubmission(source, x, y).node });
  } catch (err) {
    if (err instanceof EmlError) return "refused";
    throw err;
  }
}

function wordOf(source: string): string {
  const word = variableRpnFromNode(compileExpression(source, { x: V("x") as Node, y: V("y") as Node }), 100_000);
  if (!word) throw new Error(`no word for ${source}`);
  return Array.isArray(word) ? word.join("") : word;
}

function loadedEntry(source: string, x = "1", y = "2"): Entry {
  const text = wordOf(source);
  const fields: Record<string, Node> = {};
  if (text.includes("x")) fields.x = readScalar(x, "x");
  if (text.includes("y")) fields.y = readScalar(y, "y");
  return entry(nodeFromRpn(text.split("")), text, "exact", {}, fields);
}

function word(source: string, x: string, y = "0"): string {
  return shown(loadedEntry(source, x, y));
}

function keyUnary(op: string, argBuilder: () => Entry): { keys: string; keysWire: string } {
  try {
    const arg = argBuilder();
    const pressed = pressUnary(op, arg);
    const item = entry(pressed.node, op, "exact", arg.bound, arg.boundNodes, arg.skipAgreement, pressed.target);
    return { keys: app(item), keysWire: shown(item) };
  } catch (err) {
    if (err instanceof EmlError) return { keys: "refused", keysWire: "refused" };
    throw err;
  }
}

const pushScalar = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const loadVar = (text: string): Entry => entry(nodeFromRpn(["x"]), "x", "exact", {}, { x: readScalar(text, "x") });

const checkModule: CheckModule = {
  id: 239,
  weight: 1000,
  run(ctx) {
    const expect = (label: string, got: string, want: string) => {
      if (got !== want) ctx.fail("FAIL check 239", label, "got", got, "want", want);
    };

    // Complex operands, word route: the formula used to certify a principal value.
    const complex = [
      ["min(x,y)", "3+4*i", "5+12*i"],
      ["max(x,y)", "3+4*i", "5+12*i"],
      ["min(x,y)", "5+12*i", "3+4*i"],
      ["min(x,y)", "i", "1"],
      ["max(x,y)", "i", "1"],
      ["max(x,y)", "1", "i"],
      ["min(x,y)", "1+i", "1-i"],
      ["max(x,y)", "1+i", "1-i"],
      ["min(x,y)", "1+i", "2"],
      ["max(x,y)", "1+i", "2"],
      ["min(x,y)", "-i", "i"],
      ["max(x,y)", "-i", "i"],
      ["min(x,y)", "0", "3+4*i"],
      ["max(x,y)", "0", "3+4*i"],
      ["min(x,x)", "3+4*i", "0"],
      ["max(x,-x)", "i", "0"],
    ] as const;
    for (const [source, x, y] of complex) expect(`word ${source} x=${x} y=${y}`, word(source, x, y), "refused");
    // Neighbor: a complex pair that was not in the filed rows.
    expect("word min(x,y) x=-2-3*i y=4", word("min(x,y)", "-2-3*i", "4"), "refused");

    // Typed complexes with a proved imaginary part already refused. 1/(−i) does
    // not: its range still contains a real, and the formula certified +i.
    expect("typed min(3+4*i,5+12*i)", typed("min(3+4*i,5+12*i)"), "refused");
    expect("typed max(3+4*i,5+12*i)", typed("max(3+4*i,5+12*i)"), "refused");
    expect("typed min(1/(-i),2)", typed("min(1/(-i),2)"), "refused");
    expect("typed max(1/(-i),2)", typed("max(1/(-i),2)"), "refused");
    expect("word min(1/(-i),2)", word("min(1/(-i),2)", "0"), "refused");

    // IEEE signed zeros. Plain 0 is +0.
    const zeros: Array<[string, string]> = [
      ["min(0,-0)", "−0"],
      ["min(-0,0)", "−0"],
      ["min(-0,-0)", "−0"],
      ["max(-0,-0)", "−0"],
      ["min(-0,5)", "−0"],
      ["min(5,-0)", "−0"],
      ["max(-0,-3)", "−0"],
      ["max(-3,-0)", "−0"],
      ["max(-0,-1)", "−0"],
      ["max(0,-0)", "0"],
      ["max(-0,0)", "0"],
      ["min(-0,-3)", "−3"],
      ["max(-0,5)", "5"],
      ["min(3,4)", "3"],
      ["max(3,4)", "4"],
    ];
    for (const [source, want] of zeros) expect(`typed ${source}`, typed(source), want);

    // |−0| = +0, for a literal −0 and for a −0 that min or max handed out (check 230
    // reads abs as the real modulus). Every path built on that abs reads +0.
    // The direct rows above stay signed.
    expect("typed abs(-0)", typed("abs(-0)"), "0");
    const composed: Array<[string, string]> = [
      ["abs(min(-0,0))", "0"],
      ["abs(min(0,-0))", "0"],
      ["abs(max(-0,-0))", "0"],
      ["1/abs(min(-0,0))", "∞"],
      ["ln(abs(min(-0,0)))", "−∞"],
      ["-abs(min(-0,0))", "−0"],
      ["sqrt(abs(min(-0,0)))", "0"],
      ["abs(min(-0,1))", "0"],
      ["abs(max(-0,-1))", "0"],
    ];
    for (const [source, want] of composed) expect(`typed ${source}`, typed(source), want);
    expect("typed abs(min(x,y)) x=-0 y=0", typed("abs(min(x,y))", "-0", "0"), "0");
    // Blocker 1: ln(min/max -> -0) * scale keeps the -iπ / +iπ partner.
    expect("typed ln(min(2,-0))*(-1)", typed("ln(min(2,-0))*(-1)"), "∞ − 3.14159265359i");
    expect("typed ln(min(2,-0))*2", typed("ln(min(2,-0))*2"), "−∞ + 6.28318530718i");
    expect("typed ln(min(2,-0))/(-1)", typed("ln(min(2,-0))/(-1)"), "∞ − 3.14159265359i");
    expect("typed -ln(min(2,-0))", typed("-ln(min(2,-0))"), "∞ − 3.14159265359i");
    expect("typed ln(max(-0,-2))*(-1)", typed("ln(max(-0,-2))*(-1)"), "∞ − 3.14159265359i");
    expect("typed ln(max(-x,y))*(-1) x=0 y=-2", typed("ln(max(-x,y))*(-1)", "0", "-2"), "∞ − 3.14159265359i");
    expect("typed ln(max(-8,-0))*(-1)", typed("ln(max(-8,-0))*(-1)"), "∞ − 3.14159265359i");
    // Blocker 2: non-finite min/max operands refuse self-subtraction instead of folding to 0.
    expect("typed ((max(x,abs(y)))-(max(x,abs(y)))) x=-inf y=1", typed("((max(x,abs(y)))-(max(x,abs(y))))", "-inf", "1"), "refused");
    expect("typed ((max(x,abs(y)))-(max(x,abs(y)))) x=1 y=-inf", typed("((max(x,abs(y)))-(max(x,abs(y))))", "1", "-inf"), "refused");
    expect("typed (max(-inf,1))-(max(-inf,1))", typed("(max(-inf,1))-(max(-inf,1))"), "refused");
    expect("typed (min(inf,1))-(min(inf,1))", typed("(min(inf,1))-(min(inf,1))"), "refused");
    // Blocker 3: signed zero -0 vs +0 on typed route.
    expect("typed -(min(x,y)) x=2 y=0", typed("-(min(x,y))", "2", "0"), "−0");
    expect("typed ln(max(x,y))*(-1) x=0 y=1", typed("ln(max(x,y))*(-1)", "0", "1"), "−0");
    expect("typed ln(max(x,y))*(-1) x=1 y=1", typed("ln(max(x,y))*(-1)", "1", "1"), "−0");
    expect("typed ln(min(x,y))*(-1) x=1 y=1", typed("ln(min(x,y))*(-1)", "1", "1"), "−0");
    expect("typed 0-(x) x=max(0,0)", typed("0-(x)", "max(0,0)"), "0");

    // Loaded route: signed zeros and abs(min/max) compositions match typed.
    // min(x, y) at a −0 field prints that −0. A reciprocal whose sign the word
    // cannot prove stays refused.
    const loadedRows: Array<[string, string, string, string]> = [
      ["max(-0,0)", "1", "2", "0"],
      ["1/min(-0,0)", "1", "2", "−∞"],
      ["1/max(-0,-0)", "1", "2", "−∞"],
      ["abs(min(-0,0))", "1", "2", "0"],
      ["abs(max(-0,-0))", "1", "2", "0"],
      ["1/abs(min(-0,0))", "1", "2", "∞"],
      ["ln(abs(min(-0,0)))", "1", "2", "−∞"],
      ["sqrt(abs(min(-0,0)))", "1", "2", "0"],
      ["min(x,y)", "-0", "0", "−0"],
      ["1/min(x,y)", "-0", "0", "−∞"],
      ["1/abs(min(x,y))", "-0", "0", "refused"],
      ["min(x,y)", "3", "4", "3"],
      ["max(x,y)", "3", "4", "4"],
      ["min(x,y)", "-7", "-3", "−7"],
      ["ln(max(-x,y))*(-1)", "0", "-2", "refused"],
      ["-(x)", "max(-0.5,0)", "2", "−0"],
      ["-(min(x,y))", "2", "0", "refused"],
      ["ln(x)*(-1)", "max(-1,abs(1))", "2", "−0"],
      ["ln(x)*(-1)", "max(0,abs(1))", "2", "−0"],
      ["ln(x)*(-1)", "max(-(-1),0)", "2", "−0"],
      ["ln(max(x,y))*(-1)", "0", "1", "−0"],
      ["ln(max(x,y))*(-1)", "1", "1", "−0"],
      ["ln(min(x,y))*(-1)", "1", "1", "−0"],
      ["0-(x)", "max(0,0)", "2", "0"],
      ["0-(x)", "min(2,2)-max(2,2)", "2", "0"],
    ];
    for (const [source, x, y, want] of loadedRows) {
      const item = loadedEntry(source, x, y);
      expect(`loaded ${source} x=${x} y=${y}`, app(item), want);
      expect(`loaded-wire ${source} x=${x} y=${y}`, shown(item), want);
    }

    // Keys route: pressing stack keys on min/max and abs(min/max) values.
    const keyRows: Array<[string, string, () => Entry, string]> = [
      ["inv", "push min(-0,0)", () => pushScalar("min(-0,0)"), "−∞"],
      ["inv", "push max(-0,-0)", () => pushScalar("max(-0,-0)"), "−∞"],
      ["minus", "push min(-0,0)", () => pushScalar("min(-0,0)"), "0"],
      ["sqrt", "push min(-0,0)", () => pushScalar("min(-0,0)"), "−0"],
      ["inv", "push abs(min(-0,0))", () => pushScalar("abs(min(-0,0))"), "∞"],
      ["ln", "push abs(min(-0,0))", () => pushScalar("abs(min(-0,0))"), "−∞"],
      ["minus", "push abs(min(-0,0))", () => pushScalar("abs(min(-0,0))"), "−0"],
      ["sqrt", "push abs(min(-0,0))", () => pushScalar("abs(min(-0,0))"), "0"],
      ["inv", "load min(-0,0)", () => loadVar("min(-0,0)"), "−∞"],
      ["inv", "load abs(min(-0,0))", () => loadVar("abs(min(-0,0))"), "∞"],
      ["inv", "push min(3+4*i,5+12*i)", () => pushScalar("min(3+4*i,5+12*i)"), "refused"],
      ["inv", "load min(3+4*i,5+12*i)", () => loadVar("min(3+4*i,5+12*i)"), "refused"],
      ["minus", "push max(-0.5,0)", () => pushScalar("max(-0.5,0)"), "−0"],
      ["minus", "load max(-0.5,0)", () => loadVar("max(-0.5,0)"), "−0"],
      ["minus", "push min(2,0)", () => pushScalar("min(2,0)"), "−0"],
      ["minus", "load abs(min(2,-0))", () => loadVar("abs(min(2,-0))"), "−0"],
    ];
    for (const [op, label, argBuilder, want] of keyRows) {
      const got = keyUnary(op, argBuilder);
      expect(`keys ${op}(${label})`, got.keys, want);
      expect(`keys-wire ${op}(${label})`, got.keysWire, want);
    }

    // hypot is the principal square root, scored against mpmath, not a refusal.
    expect("hypot(3,4)", typed("hypot(3,4)"), "5");
    expect("hypot(0,-0)", typed("hypot(0,-0)"), "0");
    expect("hypot(-0,-0)", typed("hypot(-0,-0)"), "0");
    expect("hypot(-0,-3)", typed("hypot(-0,-3)"), "3");
    expect("hypot(i,1)", typed("hypot(i,1)"), "0");
    expect("hypot(3*i,4*i)", typed("hypot(3*i,4*i)"), "5i");
    expect("hypot(0,3+4*i)", typed("hypot(0,3+4*i)"), "3 + 4i");
    expect("hypot(-3-4*i,0)", typed("hypot(-3-4*i,0)"), "3 + 4i");
    expect("hypot(3+4*i,5+12*i)", typed("hypot(3+4*i,5+12*i)"), "5.715882461581 + 12.596480155766i");
    expect("word hypot(x,y) x=3 y=4", word("hypot(x,y)", "3", "4"), "5");
    expect("word hypot(x,y) x=3+4*i y=5+12*i", word("hypot(x,y)", "3+4*i", "5+12*i"), "5.715882461581 + 12.596480155766i");
  },
};

export default checkModule;
