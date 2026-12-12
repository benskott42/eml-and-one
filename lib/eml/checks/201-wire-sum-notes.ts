import { ballExactReport } from "../ball-report";
import { exactReport } from "../exact";
import { builtSubOf, builtSumOf } from "../facts";
import { precisionNoteOf, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import type { ExactReport } from "../report";
import { packCircuit, unpackCircuit } from "../wire";
import { isolateCircuit } from "../node";
import { shown as screenText } from "./_shown";
import type { CheckModule } from "./_types";

/**
 * The worker wire carries the sum and difference notes (an add note, builtSumOf,
 * builtSubOf) together with their operands. The ball engine refuses an infinite operand
 * of such a sum (ball-engine.ts put(): the rotation gives the wrong sign), so a wire
 * without the notes certified what the page refused. The nightly fuzz (seed 1) first
 * caught this on tan(inf/i), which now simplifies directly to −i on both engines;
 * inf+inf still carries sum notes over the wire. A finite part beside one
 * infinity is that value (ln(0)+i is −∞ + i, inf+i is ∞ + i, inf/i+1 is 1 − ∞i)
 * and those closed forms no longer have a sum note.
 */

/** Every row must read the same in-process and over the wire; null means refused. */
const ROWS: ReadonlyArray<readonly [string, string | null]> = [
  ["tan(inf/i)", "−i"],
  ["tan(-inf*i)", "−i"],
  ["tan(inf*i)", "i"],
  ["tan(-inf/i)", "i"],
  ["tan(inf/(-i))", "i"],
  ["tan(-inf/(-i))", "−i"],
  ["ln(0)+1", "−∞"],
  ["1+ln(0)", "−∞"],
  ["ln(0)+i", "−∞ + i"],
  ["inf+1", "∞"],
  ["-inf+1", "−∞"],
  ["1-inf", "−∞"],
  ["inf-1", "∞"],
  ["inf+i", "∞ + i"],
  ["inf+inf", null],
  ["inf-inf", null],
  ["2-ln(0)", "∞"],
  ["ln(0)-2", "−∞"],
  ["i-inf", null],
  ["inf/i+1", "1 − ∞i"],
  ["atan(inf+1)", "1.570796326795"],
  ["exp(1-inf)", "0"],
  // Nightly fuzz seed 42: the first version of the note packing skipped gates on the way
  // to the root, and the wire certified 1 (it fell back to token 0).
  ["(acosh((-1+10^(-120)*i))/(-1-10^(-120)*i))", "−1×10^−60 − 3.14159265359i"],
];

function shown(report: ExactReport): string | null {
  return report.unverified ? null : screenText(report);
}

function noteCount(root: Node): number {
  const seen = new Set<Node>();
  const stack: Node[] = [root];
  let count = 0;
  while (stack.length) {
    const n = stack.pop() as Node;
    if (seen.has(n) || n.type !== "eml" || !n.a || !n.b) continue;
    seen.add(n);
    if (precisionNoteOf(n)?.kind === "add") count += 1;
    if (builtSumOf(n)) count += 1;
    if (builtSubOf(n)) count += 1;
    stack.push(n.a, n.b);
  }
  return count;
}

const checkModule: CheckModule = {
  id: 201,
  weight: 1000,
  run(ctx) {
    for (const [source, want] of ROWS) {
      const node = compileExpression(source, {});
      const packed = packCircuit(node);
      const app = shown(ballExactReport(node, {}, { maxNodes: 80_000 }));
      const wire = shown(reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report);
      if (app !== want) ctx.fail("FAIL check 201 app-ball", source, "got", app ?? "refused", "want", want ?? "refused");
      if (wire !== want) ctx.fail("FAIL check 201 wire-ball", source, "got", wire ?? "refused", "want", want ?? "refused");
    }
    // Both ball and point engines certify tan(±∞i) = ±i (including inf/i and -inf*i).
    for (const [source, want] of [
      ["tan(inf/i)", "−i"],
      ["tan(-inf*i)", "−i"],
      ["tan(inf*i)", "i"],
      ["tan(-inf/i)", "i"],
    ] as const) {
      const node = compileExpression(source, {});
      const pt = shown(exactReport(node, {}, { maxNodes: 80_000 }));
      if (pt !== want) ctx.fail("FAIL check 201 app-point", source, "got", pt ?? "refused", "want", want);
    }
    // The notes themselves survive the round trip.
    const node = compileExpression("inf+inf", {});
    const before = noteCount(node);
    const packed = packCircuit(node);
    const after = isolateCircuit(() => noteCount(unpackCircuit(packed.tokens, packed.root)));
    if (before === 0 || after !== before) ctx.fail("FAIL check 201 notes over the wire", "before", before, "after", after);
  },
};

export default checkModule;
