/**
 * Structural marks per expression, compile only (no evaluation). The ball
 * enclosure evaluates the circuit it is given; where the builder replaced a
 * function by a truncated series (`seriesShortcut`) or marked a node
 * unverified, that circuit is not the function, and the ball has no remainder
 * term for it. compare.py uses these marks for the "ball, shortcut refused"
 * variant: a structural refusal, as ball-engine.md §2 keeps `unver` and `beside:`.
 *
 * Usage: npx tsx tools/ball-measure/flags.ts --json flags.json
 */
import { writeFileSync } from "node:fs";
import path from "node:path";
import { dependsOnUnverified, isExactUnsure, isSeriesShortcut, seriesShortcutText } from "../../lib/eml/facts";
import type { Node } from "../../lib/eml/node";
import { compileExpression } from "../../lib/eml/parse";
import { fuzzCases, goldenCases, openCases } from "./corpus";

const ROOT = path.resolve(__dirname, "../..");
const jsonAt = process.argv.indexOf("--json");
const out: Record<string, { shortcut: string[]; unver: boolean; unsure: boolean; nodes: number } | { error: string }> = {};
const cases = [...goldenCases(ROOT), ...openCases(), ...fuzzCases(750, [1, 2, 3, 4])];
for (const c of cases) {
  if (out[c.source]) continue;
  try {
    const root = compileExpression(c.source, {});
    const seen = new Set<Node>();
    const stack: Node[] = [root];
    const shortcut = new Set<string>();
    let unver = false;
    let unsure = false;
    while (stack.length) {
      const n = stack.pop()!;
      if (seen.has(n)) continue;
      seen.add(n);
      if (isSeriesShortcut(n)) shortcut.add(seriesShortcutText(n) ?? "?");
      if (dependsOnUnverified(n)) unver = true;
      if (isExactUnsure(n)) unsure = true;
      if (n.type === "eml") stack.push(n.a, n.b);
    }
    out[c.source] = { shortcut: [...shortcut], unver, unsure, nodes: seen.size };
  } catch (err) {
    out[c.source] = { error: String(err instanceof Error ? err.message : err).slice(0, 80) };
  }
}
const n = Object.values(out);
console.log(`flags: ${n.length} expressions, shortcut ${n.filter((x) => "shortcut" in x && x.shortcut.length).length}, unver ${n.filter((x) => "unver" in x && x.unver).length}`);
if (jsonAt > 0) writeFileSync(process.argv[jsonAt + 1]!, JSON.stringify(out), "utf8");
