/**
 * Drop permission facts and hints on a circuit, then put them back.
 *
 * Permissions: exact integer, recognized word, library meaning (and the inverse
 * meaning the ball walk reads the same way). Hints: decade, precision note.
 * Obligations (sum notes, unverified marks, the complex-zero mark, series
 * shortcuts) stay. Nothing here runs unless a caller asks.
 */
import { suspendNodePermissionFacts } from "./facts";
import { ONE, precisionNoteOf, suspendPrecisionNote, type Node } from "./node";

export type StripCounts = {
  nodes: number;
  integers: number;
  recognized: number;
  meanings: number;
  invMeanings: number;
  decades: number;
  precision: number;
};

export function suspendPermissionAndHints(root: Node): { counts: StripCounts; restore: () => void } {
  const restores: Array<() => void> = [];
  const seen = new Set<Node>();
  const stack: Node[] = [root];
  const counts: StripCounts = {
    nodes: 0,
    integers: 0,
    recognized: 0,
    meanings: 0,
    invMeanings: 0,
    decades: 0,
    precision: 0,
  };
  while (stack.length) {
    const node = stack.pop();
    if (!node || seen.has(node) || node === ONE) continue;
    seen.add(node);
    counts.nodes += 1;
    const facts = suspendNodePermissionFacts(node);
    counts.integers += facts.integer ? 1 : 0;
    counts.recognized += facts.recognized ? 1 : 0;
    counts.meanings += facts.meanings;
    counts.invMeanings += facts.invMeanings;
    counts.decades += facts.decade ? 1 : 0;
    restores.push(facts.restore);
    if (precisionNoteOf(node) !== undefined) counts.precision += 1;
    restores.push(suspendPrecisionNote(node));
    if (node.type === "eml") stack.push(node.a, node.b);
  }
  return {
    counts,
    restore() {
      for (const restore of restores) restore();
    },
  };
}
