import { readFileSync } from "node:fs";
import path from "node:path";
import { ballExactReport } from "../ball-report";
import { reportText, type ExactReport } from "../report";
import { compileExpression } from "../parse";
import { packCircuit, unpackCircuit } from "../wire";
import { openCases } from "../../../tools/ball-measure/corpus";
import type { CheckModule } from "./_types";

/**
 * The open-items cases (tools/ball-measure/corpus.ts: signed zeros, near-pole tan,
 * the x−1 square, exp(x)−1−x, ln(sin(x)−x)) under the ball engine, in process and
 * over the packed wire. Each row is pinned in 180-ball-open-items.json to the text
 * the ball printed when it was checked against 2,500-digit mpmath
 * (tools/ball-measure/scoreboard.py), or to a refusal.
 *
 * - A pinned text must come back exactly, on both paths.
 * - A pinned refusal may stay refused. A new certificate fails until it is checked
 *   against the oracle and pinned: exact mode never certifies a value nobody checked.
 * - A part shown as "|Re| < 10^−N" / "|Im| < 10^−N" never prints as a bare 0.
 */
type Pin = { text: string } | { refused: true };

function shown(r: ExactReport): string | null {
  return r.unverified ? null : reportText(r);
}

const checkModule: CheckModule = {
  id: 180,
  weight: 120000,
  run(ctx) {
    const pins = JSON.parse(readFileSync(path.join(__dirname, "180-ball-open-items.json"), "utf8")) as Record<string, Pin>;
    for (const { source } of openCases()) {
      const pin = pins[source];
      if (!pin) {
        ctx.fail(`FAIL ball-open ${source}: no pin in 180-ball-open-items.json`);
        continue;
      }
      const node = compileExpression(source, {});
      const packed = packCircuit(node);
      const paths: Array<[string, ExactReport]> = [
        ["app", ballExactReport(node, {}, { maxNodes: 80_000, deadline: performance.now() + 60_000 })],
        ["wire", ballExactReport(unpackCircuit(packed.tokens, packed.root), {}, { maxNodes: 80_000, deadline: performance.now() + 60_000 })],
      ];
      for (const [where, rep] of paths) {
        const got = shown(rep);
        if (rep.zeroBound && (got === "0" || got === "−0")) ctx.fail(`FAIL ball-open ${where} ${source}: a bound printed as a bare 0`);
        if ("text" in pin) {
          if (got !== pin.text) ctx.fail(`FAIL ball-open ${where} ${source}: got ${got ?? "refused"} want ${pin.text}`);
        } else if (got !== null) {
          ctx.fail(`FAIL ball-open ${where} ${source}: new certificate ${got}; check it against mpmath and pin it`);
        }
      }
    }
  },
};

export default checkModule;
