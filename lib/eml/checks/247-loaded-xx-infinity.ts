import { entry, type Entry } from "../../../components/calculator/entry";
import { screenReading, type ExactEngine } from "../../../components/calculator/exactEngine";
import { pressBinary } from "../../../components/calculator/operands";
import { shareTarget } from "../../../components/calculator/shareUrl";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { V, nodeFromRpn, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { exactPayload, reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * W7: x − x at ±∞, ±∞i, ±1/0, ln(0) is indeterminate. Typing refuses. The loaded
 * word used to fold the subtraction while x was still a variable, so the word was
 * the constant 0 and the loaded, loaded-wire, and share-loaded routes certified 0.
 * Keeping the subtraction in the word refuses infinite fields while preserving 0
 * for finite fields, and field-sign.ts treats self-subtraction `sub(a, a)` as a
 * zero source so wrapped neighbors (negation, negative scaling, odd/negative
 * powers, 0−(x−x), etc.) never certify a wrong zero or infinity sign.
 */

const engine: ExactEngine = { ballExactReport, exactPayload };

function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}
function app(node: Node): string {
  return cert(ballExactReport(node, {}, { maxNodes: 80_000 }));
}
function wireOf(node: Node): string {
  const packed = packCircuit(node);
  return cert(reportUnpacked(packed.tokens, packed.root, 80_000).report);
}
function screen(node: Node): string {
  const raw = screenReading(engine, node, "exact").replace(/\u200b/g, "");
  return raw === "unverified" ? "refused" : raw;
}
function wordOf(source: string): string {
  const word = variableRpnFromNode(
    compileExpression(source, { x: V("x") as Node, y: V("y") as Node }),
    100_000,
  );
  if (!word) throw new Error(`no word for ${source}`);
  return Array.isArray(word) ? word.join("") : word;
}
function loadedEntry(source: string, x: string): Entry {
  const word = wordOf(source);
  const fields: Record<string, Node> = {};
  if (word.includes("x")) fields.x = readScalar(x, "x");
  if (word.includes("y")) fields.y = readScalar("2", "y");
  const item = entry(nodeFromRpn(word.split("")), word, "exact", {}, fields);
  item.source = { prog: word };
  item.fieldTexts = word.includes("x") ? { x } : {};
  return item;
}
function shareLoaded(item: Entry, x: string): string {
  const target = shareTarget(item, { x, y: "2", z: "3" }, screen);
  if (!target?.prog) return "no-link";
  const opened = entry(nodeFromRpn(target.prog.split("")), target.prog, "exact", {}, {
    x: readScalar(target.xText, "x"),
  });
  return screen(opened.target ?? opened.node);
}
function keySubXX(x: string): Node {
  const load = (): Entry => entry(nodeFromRpn(["x"]), "x", "exact", {}, { x: readScalar(x, "x") });
  const p = pressBinary("sub", load(), load());
  return p.target ?? p.node;
}

const checkModule: CheckModule = {
  id: 247,
  weight: 600,
  run(ctx) {
    const expect = (label: string, got: string, want: string) => {
      if (got !== want) ctx.fail("FAIL check 247", label, "got", got, "want", want);
    };

    // The constant 0 word does not mention x. The subtraction has to stay in the word.
    const word = wordOf("x-x");
    if (!word.includes("x")) ctx.fail("FAIL check 247 word dropped x", word);
    // 0 − x keeps the subtraction word (#216) so 0 − (+0) = +0 rather than −0.
    const negWord = wordOf("0-x");
    if (!negWord.includes("x")) ctx.fail("FAIL check 247 0-x word dropped x", negWord);

    // W7: x − x refuses at every infinite/singular field on typed, loaded, loaded-wire, share-loaded, and keys.
    for (const infField of ["inf", "-inf", "i*inf", "-i*inf", "1/0", "-1/0", "ln(0)"]) {
      const item = loadedEntry("x-x", infField);
      const node = item.target ?? item.node;
      expect(`typed x-x x=${infField}`, app(compileSubmission("x-x", infField, "2").node), "refused");
      expect(`loaded x-x x=${infField}`, app(node), "refused");
      expect(`loaded-wire x-x x=${infField}`, wireOf(node), "refused");
      expect(`share-loaded x-x x=${infField}`, shareLoaded(item, infField), "refused");
      expect(`keys x-x x=${infField}`, app(keySubXX(infField)), "refused");
      expect(`keys-wire x-x x=${infField}`, wireOf(keySubXX(infField)), "refused");
    }

    // Finite x − x still certifies 0 across typed, loaded, loaded-wire, and keys.
    for (const finField of ["2", "0", "1+i"]) {
      const item = loadedEntry("x-x", finField);
      const node = item.target ?? item.node;
      expect(`typed x-x x=${finField}`, app(compileSubmission("x-x", finField, "2").node), "0");
      expect(`loaded x-x x=${finField}`, app(node), "0");
      expect(`loaded-wire x-x x=${finField}`, wireOf(node), "0");
      expect(`keys x-x x=${finField}`, app(keySubXX(finField)), "0");
    }

    // Wrapped neighbors at finite x must never certify the wrong zero or infinity sign.
    // With #216's signed-zero pass, real −0 ("dropped") and 0−(+0)=+0 certify accurately,
    // while complex-zero, power, and infinite neighbors stay refused.
    for (const [src, xVal, want] of [
      ["-(x-x)", "2", "−0"],
      ["-(x-x)", "0", "−0"],
      ["-(x-x)", "1+i", "refused"],
      ["(x-x)*(-1)", "2", "−0"],
      ["(x-x)*(-1)", "0", "−0"],
      ["(-2)*(x-x)", "2", "−0"],
      ["(-2)*(x-x)", "1+i", "refused"],
      ["0-(x-x)", "2", "0"],
      ["0-(x-x)", "inf", "refused"],
      ["-(0-(x-x))", "2", "−0"],
      ["-(0-(x-x))", "1+i", "refused"],
      ["(-(x-x))^3", "2", "refused"],
      ["(-(x-x))^(-1)", "2", "refused"],
      ["-(((x+1)-(x+1)))", "-2", "−0"],
    ] as const) {
      const item = loadedEntry(src, xVal);
      const node = item.target ?? item.node;
      expect(`loaded ${src} x=${xVal}`, app(node), want);
      expect(`loaded-wire ${src} x=${xVal}`, wireOf(node), want);
    }

    // Sign-safe wrapped neighbors still certify at finite real x and refuse at ∞.
    for (const [src, finWant] of [
      ["(x-x)+0", "0"],
      ["cos(x-x)", "1"],
      ["exp(x-x)", "1"],
    ] as const) {
      const fin = loadedEntry(src, "2");
      expect(`loaded ${src} x=2`, app(fin.target ?? fin.node), finWant);
      const inf = loadedEntry(src, "inf");
      expect(`loaded ${src} x=inf`, app(inf.target ?? inf.node), "refused");
    }

    // Neighbor: the same cancellation inside a sum, not the bare variable.
    const sum = loadedEntry("(x+1)-(x+1)", "inf");
    expect("loaded (x+1)-(x+1) x=inf", app(sum.target ?? sum.node), "refused");
    expect("typed (x+1)-(x+1) x=inf", app(compileSubmission("(x+1)-(x+1)", "inf", "2").node), "refused");
  },
};

export default checkModule;
