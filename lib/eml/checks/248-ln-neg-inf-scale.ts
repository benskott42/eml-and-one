import { ballExactReport } from "../ball-report";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit, unpackCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Annex G: ln(−∞ + 0i) = +∞ + iπ, so a real scale keeps the partner.
 * ln(−∞)·(−1) = −∞ − iπ, −ln(−∞) = −∞ − iπ, ln(−∞)/2 = +∞ + iπ/2.
 * The mul and div gates used to keep only the infinite part.
 * ln(−∞)·2 is the unfiled neighbor (a positive scale).
 * A real infinity and an i-turn stay where they were.
 */
const CERTIFIED: Array<[string, string]> = [
  ["ln(-inf)*(-1)", "−∞ − 3.14159265359i"],
  ["(-1)*ln(-inf)", "−∞ − 3.14159265359i"],
  ["-ln(-inf)", "−∞ − 3.14159265359i"],
  ["ln(-inf)/(-1)", "−∞ − 3.14159265359i"],
  ["ln(-inf)/2", "∞ + 1.570796326795i"],
  ["ln(-inf)*2", "∞ + 6.28318530718i"],
  ["ln(-inf)", "∞ + 3.14159265359i"],
  ["ln(inf)*(-1)", "−∞"],
];

const REFUSED = ["ln(-inf)*i"];

function shown(r: ExactReport): string {
  return r.unverified ? "refused" : reportText(r);
}

const checkModule: CheckModule = {
  id: 248,
  weight: 8000,
  run(ctx) {
    const budget = { maxNodes: 80_000, deadline: performance.now() + 60_000 };
    const paths = (source: string): Array<[string, ExactReport]> => {
      const node = compileExpression(source, {});
      const packed = packCircuit(node);
      return [
        ["app", ballExactReport(node, {}, budget)],
        ["wire", ballExactReport(unpackCircuit(packed.tokens, packed.root), {}, budget)],
      ];
    };
    for (const [source, want] of CERTIFIED) {
      for (const [where, rep] of paths(source)) {
        const got = shown(rep);
        if (got !== want) ctx.fail(`FAIL ln-neg-inf-scale ${where} ${source}: got ${got} want ${want}`);
      }
    }
    for (const source of REFUSED) {
      for (const [where, rep] of paths(source)) {
        if (!rep.unverified) ctx.fail(`FAIL ln-neg-inf-scale ${where} ${source}: certified ${reportText(rep)}`);
      }
    }
  },
};

export default checkModule;
