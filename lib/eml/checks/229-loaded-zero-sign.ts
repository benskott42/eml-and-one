import { entry, type Entry } from "../../../components/calculator/entry";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { V, nodeFromRpn, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * A loaded word rebuilds a zero without the sign the typed builders keep.
 * Sign readers of that zero refuse, or they print the typed text. They do not
 * print the other sign. Cuts built as c + i*(x*(−1)) at x = +0 pin Annex G
 * (lower bank) or refuse. The upper bank (+2i, +iπ, +iπ/2) is a wrong answer.
 * Genuine +0 products (must) certify, so a blanket refusal fails.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}
function shown(node: Node): string {
  const packed = packCircuit(node);
  return cert(reportUnpacked(packed.tokens, packed.root, 80_000).report);
}
function wordOf(source: string): string {
  const word = variableRpnFromNode(compileExpression(source, { x: V("x") as Node, y: V("y") as Node }), 100_000);
  if (!word) throw new Error(`no word for ${source}`);
  return Array.isArray(word) ? word.join("") : word;
}
function loaded(source: string, x: string, y: string): Node {
  const word = wordOf(source);
  const fields: Record<string, Node> = {};
  if (word.includes("x")) fields.x = readScalar(x, "x");
  if (word.includes("y")) fields.y = readScalar(y, "y");
  const item: Entry = entry(nodeFromRpn(word.split("")), word, "exact", {}, fields);
  return item.target ?? item.node;
}

type Row = {
  source: string;
  x: string;
  y: string;
  /** What the typed route prints. */
  typed: string;
  /** A certificate the loaded route may print. Refusal is allowed unless must. */
  cert: string;
  /** The other sign, or the upper bank. A certificate of this fails. */
  wrong: string;
  /** Positive control: the loaded route must print cert. */
  must?: boolean;
};

const PIN_LN = "1.38629436112 − 3.14159265359i";
const PIN_ATANH = "0.549306144334 − 1.570796326795i";

const rows: readonly Row[] = [
  // (a) Annex G at x = +0. Real IEEE pow, not cpow. Cuts are the lower bank.
  { source: "(x*(-1))^(-1)", x: "0", y: "2", typed: "−∞", cert: "−∞", wrong: "∞" },
  { source: "sqrt(-4+i*(x*(-1)))", x: "0", y: "2", typed: "refused", cert: "−2i", wrong: "2i" },
  { source: "ln(-4+i*(x*(-1)))", x: "0", y: "2", typed: "refused", cert: PIN_LN, wrong: "1.38629436112 + 3.14159265359i" },
  { source: "atanh(2+i*(x*(-1)))", x: "0", y: "2", typed: "refused", cert: PIN_ATANH, wrong: "0.549306144334 + 1.570796326795i" },
  // The three rows check 211 already refuses.
  { source: "1/(x*(-1))", x: "0", y: "2", typed: "−∞", cert: "−∞", wrong: "∞" },
  { source: "exp(1/(x*(-1)))", x: "0", y: "2", typed: "0", cert: "0", wrong: "∞" },
  { source: "1/(x*y)", x: "0", y: "-1", typed: "−∞", cert: "−∞", wrong: "∞" },
  { source: "sqrt(x*y)", x: "0", y: "-1", typed: "−0", cert: "−0", wrong: "0" },
  // Other sign readers of the word-made −0. A bound or an unsigned 0 fails.
  { source: "sqrt(x*(-1))", x: "0", y: "2", typed: "−0", cert: "−0", wrong: "0" },
  { source: "ln(x*(-1))", x: "0", y: "2", typed: "−∞ + 3.14159265359i", cert: "−∞ + 3.14159265359i", wrong: "−∞ − 3.14159265359i" },
  { source: "sin(x*(-1))", x: "0", y: "2", typed: "−0", cert: "−0", wrong: "0" },
  { source: "tan(x*(-1))", x: "0", y: "2", typed: "−0", cert: "−0", wrong: "0" },
  { source: "atan(x*(-1))", x: "0", y: "2", typed: "−0", cert: "−0", wrong: "0" },
  { source: "atanh(x*(-1))", x: "0", y: "2", typed: "−0", cert: "−0", wrong: "0" },
  { source: "(x*(-1))^2", x: "0", y: "2", typed: "0", cert: "0", wrong: "−0" },
  // The imag sign is the cut. Certifying 0, −4, or 2 drops it.
  { source: "i*(x*(-1))", x: "0", y: "2", typed: "refused", cert: "refused", wrong: "0" },
  { source: "-4+i*(x*(-1))", x: "0", y: "2", typed: "refused", cert: "refused", wrong: "−4" },
  { source: "2+i*(x*(-1))", x: "0", y: "2", typed: "refused", cert: "refused", wrong: "2" },
  { source: "atan(-4+i*(x*(-1)))", x: "0", y: "2", typed: "refused", cert: "refused", wrong: "2i" },
  { source: "sqrt(2+i*(x*(-1)))", x: "0", y: "2", typed: "refused", cert: "refused", wrong: "2i" },
  { source: "ln(2+i*(x*(-1)))", x: "0", y: "2", typed: "refused", cert: "refused", wrong: PIN_LN },
  // (b) A product of exact non-negative parts, one of them an exact 0, is +0.
  { source: "1/(x*y)", x: "0", y: "2", typed: "∞", cert: "∞", wrong: "−∞", must: true },
  { source: "sqrt(x*y)", x: "0", y: "2", typed: "0", cert: "0", wrong: "−0", must: true },
  { source: "1/(x*y)", x: "0", y: "0", typed: "∞", cert: "∞", wrong: "−∞", must: true },
  { source: "sqrt(x*y)", x: "0", y: "0", typed: "0", cert: "0", wrong: "−0", must: true },
  { source: "1/(x*y)", x: "1", y: "0", typed: "∞", cert: "∞", wrong: "−∞", must: true },
  { source: "sqrt(x*y)", x: "1", y: "0", typed: "0", cert: "0", wrong: "−0", must: true },
  { source: "1/(x*y)", x: "2", y: "0", typed: "∞", cert: "∞", wrong: "−∞", must: true },
  { source: "sqrt(x*y)", x: "2", y: "0", typed: "0", cert: "0", wrong: "−0", must: true },
  { source: "1/(x*y)", x: "1+i*0", y: "0", typed: "∞", cert: "∞", wrong: "−∞", must: true },
  { source: "sqrt(x*y)", x: "1+i*0", y: "0", typed: "0", cert: "0", wrong: "−0", must: true },
];

const checkModule: CheckModule = {
  id: 229,
  weight: 350,
  run(ctx) {
    for (const row of rows) {
      const typedNode = compileSubmission(row.source, row.x, row.y).node;
      const loadedNode = loaded(row.source, row.x, row.y);
      const typed = cert(ballExactReport(typedNode, {}, { maxNodes: 80_000 }));
      const word = cert(ballExactReport(loadedNode, {}, { maxNodes: 80_000 }));
      const wired = shown(loadedNode);
      const where = `${row.source} x=${row.x} y=${row.y}`;
      if (typed !== row.typed) ctx.fail("FAIL check 229 typed", where, "got", typed, "want", row.typed);
      for (const [route, got] of [["loaded", word], ["loaded-wire", wired]] as const) {
        if (row.must) {
          if (got !== row.cert) ctx.fail("FAIL check 229 must certify", route, where, "got", got, "want", row.cert);
        } else if (got !== "refused" && got !== row.cert) {
          ctx.fail("FAIL check 229", route, where, "got", got, "want refused or", row.cert);
        }
        if (got === row.wrong) ctx.fail("FAIL check 229 wrong sign", route, where, got);
      }
    }
  },
};

export default checkModule;
