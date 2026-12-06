import { entry, type Entry } from "../../../components/calculator/entry";
import { screenReading, type ExactEngine } from "../../../components/calculator/exactEngine";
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
 * x − x at x = ∞ is indeterminate. Typing refuses. The loaded word used to fold
 * the subtraction while x was still a variable, so the word was the constant 0
 * and the loaded, loaded-wire, and share-loaded routes certified 0.
 * A loaded word that still mentions x refuses an infinite field. A finite field
 * still certifies 0.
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

const checkModule: CheckModule = {
  id: 247,
  weight: 600,
  run(ctx) {
    const expect = (label: string, got: string, want: string) => {
      if (got !== want) ctx.fail("FAIL check 247", label, "got", got, "want", want);
    };

    const inf = loadedEntry("x-x", "inf");
    const infNode = inf.target ?? inf.node;
    expect("typed x-x x=inf", app(compileSubmission("x-x", "inf", "2").node), "refused");
    expect("loaded x-x x=inf", app(infNode), "refused");
    expect("loaded-wire x-x x=inf", wireOf(infNode), "refused");
    expect("share-loaded x-x x=inf", shareLoaded(inf, "inf"), "refused");

    // The constant 0 word does not mention x. The subtraction has to stay in the word.
    const word = inf.source && "prog" in inf.source ? inf.source.prog : "";
    if (!word.includes("x")) ctx.fail("FAIL check 247 word dropped x", word);

    // Finite x − x is still 0. The fold is sound once the field is a finite value.
    const finite = loadedEntry("x-x", "2");
    expect("loaded x-x x=2", app(finite.target ?? finite.node), "0");
    expect("typed x-x x=2", app(compileSubmission("x-x", "2", "2").node), "0");

    // Neighbor: the same cancellation inside a sum, not the bare variable.
    const sum = loadedEntry("(x+1)-(x+1)", "inf");
    expect("loaded (x+1)-(x+1) x=inf", app(sum.target ?? sum.node), "refused");
    expect("typed (x+1)-(x+1) x=inf", app(compileSubmission("(x+1)-(x+1)", "inf", "2").node), "refused");
  },
};

export default checkModule;
