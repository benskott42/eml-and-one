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
 * Annex G real arithmetic at +0 (expected-values §8): a loaded word printed a plain 0
 * where typing prints −0. The word enclosure carried both signs and the screen read
 * that as +0. The sign is the XOR of two known real signs, so loaded prints the typed
 * parts: real −0 is re=−0, im=+0, and y/x at y=±1 is a real infinity.
 * (−2)·x at 0 is the same product with the constant on the left, not one of the filed rows.
 * §7: i·(+0) is +0+(+0)i. i·(−0) may refuse; it must not certify the promoted −0+(+0)i.
 */
function cert(report: ExactReport): string {
  if (report.unverified) return "refused";
  const bit = (d: { isFinite: () => boolean; isNeg: () => boolean; isZero: () => boolean }) =>
    !d.isFinite() ? (d.isNeg() ? "-inf" : "+inf") : d.isZero() ? (d.isNeg() ? "-0" : "+0") : "other";
  return `${reportText(report).replace(/\u200b/g, "")} re=${bit(report.value.re)} im=${bit(report.value.im)}`;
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

const checkModule: CheckModule = {
  id: 231,
  weight: 800,
  run(ctx) {
    // §8. x = +0. y/x at y = ±1 is the real infinity; y = 0, x = −1 is 0/(−1) = −0.
    const rows = [
      ["x*(-1)", "0", "2", "−0 re=-0 im=+0"],
      ["-x", "0", "2", "−0 re=-0 im=+0"],
      ["x*y", "0", "-1", "−0 re=-0 im=+0"],
      ["x*y", "0", "1", "0 re=+0 im=+0"],
      ["x/y", "0", "-1", "−0 re=-0 im=+0"],
      ["x/y", "0", "1", "0 re=+0 im=+0"],
      ["y/x", "0", "-1", "−∞ re=-inf im=+0"],
      ["y/x", "0", "1", "∞ re=+inf im=+0"],
      ["y/x", "-1", "0", "−0 re=-0 im=+0"],
      ["(-2)*x", "0", "2", "−0 re=-0 im=+0"],
    ] as const;
    for (const [source, x, y, want] of rows) {
      const typedNode = compileSubmission(source, x, y).node;
      const loadedNode = loaded(source, x, y);
      const typed = cert(ballExactReport(typedNode, {}, { maxNodes: 80_000 }));
      const word = cert(ballExactReport(loadedNode, {}, { maxNodes: 80_000 }));
      const wired = shown(loadedNode);
      if (typed !== want) ctx.fail("FAIL check 231 typed", source, "got", typed, "want", want);
      if (word !== want) ctx.fail("FAIL check 231 loaded", source, "got", word, "want", want);
      if (wired !== want) ctx.fail("FAIL check 231 loaded-wire", source, "got", wired, "want", want);
    }

    // §7. i times a real +0 is +0 + (+0)i. A −0 factor may refuse, and must not
    // come back as the promoted complex value −0 + (+0)i.
    const imag = (source: string, x: string) => {
      const node = loaded(source, x, "2");
      return { typed: cert(ballExactReport(compileSubmission(source, x, "2").node, {}, { maxNodes: 80_000 })), loaded: cert(ballExactReport(node, {}, { maxNodes: 80_000 })), wire: shown(node) };
    };
    for (const source of ["i*x", "x*i"] as const) {
      const got = imag(source, "0");
      const want = "0 re=+0 im=+0";
      if (got.loaded !== want) ctx.fail("FAIL check 231 loaded i*0", source, got.loaded);
      if (got.wire !== want) ctx.fail("FAIL check 231 loaded-wire i*0", source, got.wire);
      if (got.typed !== want && got.typed !== "refused") ctx.fail("FAIL check 231 typed i*0", source, got.typed);
    }
    for (const source of ["i*0", "0*i"] as const) {
      const got = cert(ballExactReport(compileExpression(source, {}), {}, { maxNodes: 80_000 }));
      if (got !== "0 re=+0 im=+0") ctx.fail("FAIL check 231 literal i*0", source, got);
    }
    const neg = imag("i*x", "-0");
    const promotion = "−0 re=-0 im=+0";
    for (const [route, got] of [["typed", neg.typed], ["loaded", neg.loaded], ["loaded-wire", neg.wire]] as const) {
      if (got === promotion) ctx.fail("FAIL check 231 i*(-0) promoted", route, got);
      if (got !== "refused" && got !== "−0 re=+0 im=-0") ctx.fail("FAIL check 231 i*(-0)", route, got);
    }
  },
};

export default checkModule;
