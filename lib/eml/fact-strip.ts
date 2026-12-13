/**
 * Drop permission facts and hints on a circuit, then put them back.
 *
 * Permissions: exact integer, recognized word, library meaning (and the inverse
 * meaning the ball walk reads the same way). Hints: decade, precision note.
 * Obligations stay unless a caller asks for one kind (`suspendObligation`).
 * Nothing here runs unless a caller asks.
 */
import { besideSumOf, factsOf, invMeaningsOf, meaningsOf, seriesMeaningsOf, suspendNodeObligation, suspendNodePermissionFacts, type ObligationKind as FactObligationKind } from "./facts";
import { suspendDivOperands, suspendPoleSign, suspendRealSign } from "./library";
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

/** One obligation the load-bearing report removes by itself. */
export type ObligationKind = FactObligationKind | "real-sign" | "pole-sign" | "div-operands";

export type NamedKind = { id: ObligationKind; fact: string };

/** Every kind this harness strips on its own, in report order. */
export const OBLIGATION_KINDS: readonly NamedKind[] = [
  { id: "beside-sum", fact: "beside sum" },
  { id: "built-real-sum", fact: "built real sum" },
  { id: "built-real-sub", fact: "built real sub" },
  { id: "built-cos-arg", fact: "built cos arg" },
  { id: "built-cosh-arg", fact: "built cosh arg" },
  { id: "built-exp-arg", fact: "built exp arg" },
  { id: "built-ln-arg", fact: "built ln arg" },
  { id: "built-sqrt-arg", fact: "built sqrt arg" },
  { id: "built-one-plus", fact: "built one plus" },
  { id: "built-one-minus", fact: "built one minus" },
  { id: "built-negation-of", fact: "built negation" },
  { id: "built-neg-of", fact: "built neg" },
  { id: "unverified", fact: "unverified mark" },
  { id: "exact-unsure", fact: "exact-unsure mark" },
  { id: "depends-unverified", fact: "depends-unverified mark" },
  { id: "complex-zero", fact: "complex-zero mark" },
  { id: "proven-real", fact: "proven real" },
  { id: "series-shortcut", fact: "series shortcut" },
  { id: "series-error", fact: "series error" },
  { id: "lost-tiny", fact: "lost tiny" },
  { id: "two-scaled", fact: "two scaled" },
  { id: "scaled-shell", fact: "scaled shell" },
  { id: "lifted-combine", fact: "lifted combine" },
  { id: "infinity", fact: "infinity" },
  { id: "imag-rational", fact: "imaginary rational" },
  { id: "real-sign", fact: "real sign" },
  { id: "pole-sign", fact: "pole sign" },
  { id: "div-operands", fact: "quotient operands" },
];

type Covered = Exclude<ObligationKind, (typeof OBLIGATION_KINDS)[number]["id"]>;
const _everyKind: Covered extends never ? true : Covered = true;
void _everyKind;

export type ClassifiedField = { field: string; reason: string };

/** Fields this mode does not strip, and that are not a part of a measured kind. */
export const TOP_LEVEL_UNCLASSIFIED: readonly ClassifiedField[] = [
  {
    field: "series-meaning",
    reason: "Not stripped. Read at lib/eml/ball-engine.ts:1441, lib/eml/ball-engine.ts:1794, and lib/eml/ball-report.ts:69.",
  },
  { field: "decimal", reason: "Not stripped. Exact-value fact at lib/eml/facts.ts:108." },
  { field: "rational", reason: "Not stripped. Exact-value fact at lib/eml/facts.ts:110." },
  { field: "gaussian", reason: "Not stripped. Exact-value fact at lib/eml/facts.ts:112." },
  { field: "angle", reason: "Not stripped. Exact-value fact at lib/eml/facts.ts:101." },
  { field: "imaginaryUnit", reason: "Not stripped. Exact-value fact at lib/eml/facts.ts:103." },
  { field: "lowering-range", reason: "Not stripped. Ranges and the float beside them at lib/eml/lowering.ts:56-58." },
];

/** Notes inside a measured kind, or notes that are not an independent strip. */
export const NESTED_NOTES: readonly ClassifiedField[] = [
  { field: "infinity.maybe", reason: "Nested in the infinity fact. The harness strips infinity as one kind." },
  { field: "infinity.kind", reason: "Nested in the infinity fact. The harness strips infinity as one kind." },
  { field: "infinity.sign", reason: "Nested in the infinity fact. The harness strips infinity as one kind." },
  { field: "infinity.quarter", reason: "Nested in the infinity fact. The harness strips infinity as one kind." },
  { field: "infinity.magnitude", reason: "Nested in the infinity fact. The harness strips infinity as one kind." },
  { field: "imagRational.n", reason: "Nested in the imaginary rational. The harness strips imag-rational as one kind." },
  { field: "imagRational.d", reason: "Nested in the imaginary rational. The harness strips imag-rational as one kind." },
  { field: "beside-sum.huge", reason: "Nested in the beside sum. The harness strips beside-sum as one kind." },
  { field: "beside-sum.other", reason: "Nested in the beside sum. The harness strips beside-sum as one kind." },
  { field: "beside-sum.op", reason: "Nested in the beside sum. The harness strips beside-sum as one kind." },
  { field: "realSum.left", reason: "Nested in the built real sum. The harness strips built-real-sum as one kind." },
  { field: "realSum.right", reason: "Nested in the built real sum. The harness strips built-real-sum as one kind." },
  { field: "realSum.gen", reason: "Nested in the built real sum. The harness strips built-real-sum as one kind." },
  { field: "realSub.left", reason: "Nested in the built real sub. The harness strips built-real-sub as one kind." },
  { field: "realSub.right", reason: "Nested in the built real sub. The harness strips built-real-sub as one kind." },
  { field: "realSub.gen", reason: "Nested in the built real sub. The harness strips built-real-sub as one kind." },
  { field: "one.integer", reason: "ONE's integer is the one-node, not a recorded fact. The harness does not strip ONE." },
  {
    field: "precisionByStruct",
    reason: "Structural registry of precision notes. Clearing it does not take the note off a node, and a later rebuild still finds it. Not an independent strip.",
  },
];

export const UNCLASSIFIED_FIELDS: readonly ClassifiedField[] = [...TOP_LEVEL_UNCLASSIFIED, ...NESTED_NOTES];

/** Permission and hint fields. The AC-3 strip removes them. This report does not measure them again. */
export const NOT_OBLIGATION_FIELDS: readonly ClassifiedField[] = [
  { field: "integer", reason: "Exact-integer permission, including its marked bit and value. The AC-3 strip removes the whole fact." },
  { field: "recognized", reason: "Recognized-word permission. The AC-3 strip removes it." },
  { field: "meaning", reason: "Library meaning. The AC-3 strip removes it." },
  { field: "invMeaning", reason: "Inverse library meaning. The AC-3 strip removes it." },
  { field: "decade", reason: "Precision hint. The AC-3 strip removes it." },
  { field: "precisionNote", reason: "Precision note on the node. The AC-3 strip removes it." },
];

function pushLinked(node: Node, stack: Node[]): void {
  if (node.type === "eml") stack.push(node.a, node.b);
  const beside = besideSumOf(node);
  if (beside) stack.push(beside.huge, beside.other);
  for (const meaning of seriesMeaningsOf(node)) if (meaning.arg !== node) stack.push(meaning.arg);
  for (const meaning of meaningsOf(node)) {
    if (meaning.arg !== node) stack.push(meaning.arg);
    if (meaning.y && meaning.y !== node) stack.push(meaning.y);
  }
  for (const meaning of invMeaningsOf(node)) if (meaning.arg !== node) stack.push(meaning.arg);
  const built = factsOf(node).builtFrom;
  if (built) {
    for (const key of ["cosArg", "coshArg", "expArg", "lnArg", "sqrtArg", "onePlus", "oneMinus", "negationOf", "negOf"] as const) {
      const linked = built[key];
      if (linked && linked !== node) stack.push(linked);
    }
    if (built.realSum) stack.push(built.realSum.left, built.realSum.right);
    if (built.realSub) stack.push(built.realSub.left, built.realSub.right);
  }
  const magnitude = factsOf(node).infinity?.magnitude;
  if (magnitude && magnitude !== node) stack.push(magnitude);
}

function stripOne(node: Node, kind: ObligationKind): { restore: () => void; stripped: boolean } {
  if (kind === "real-sign") return suspendRealSign(node);
  if (kind === "pole-sign") return suspendPoleSign(node);
  if (kind === "div-operands") return suspendDivOperands(node);
  return suspendNodeObligation(node, kind);
}

/** Remove one obligation kind from the circuit the ball walk can reach, then put it back. */
export function suspendObligation(root: Node, kind: ObligationKind): { stripped: number; restore: () => void } {
  const seen = new Set<Node>();
  const stack: Node[] = [root];
  const nodes: Node[] = [];
  while (stack.length) {
    const node = stack.pop();
    if (!node || seen.has(node) || node === ONE) continue;
    seen.add(node);
    nodes.push(node);
    pushLinked(node, stack);
  }
  const restores: Array<() => void> = [];
  let stripped = 0;
  for (const node of nodes) {
    const one = stripOne(node, kind);
    if (!one.stripped) continue;
    stripped += 1;
    restores.push(one.restore);
  }
  return {
    stripped,
    restore() {
      for (const restore of restores) restore();
    },
  };
}
