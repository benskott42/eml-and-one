import { entry } from "../../../components/calculator/entry";
import { screenReading, type ExactEngine } from "../../../components/calculator/exactEngine";
import { shareTarget } from "../../../components/calculator/shareUrl";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { exactPayload } from "../report";
import { pressPreviewForNode } from "../presses";
import type { CheckModule } from "./_types";

/**
 * A series shortcut keeps its dropped tail in facts, not in the gates. Copied as a word, a
 * cancellation that exposes the tail reads as an exact 0: tan(10^(−300)) − 10^(−300) folds to the
 * 11-gate word that is 0 (the true value is 3.3·10^(−901)), and (sin(10^(−300)) − 10^(−300))·10^900
 * read 0 loaded, though it is about −1/6. Such a word is not offered: not copyable in the
 * inspector, and no link carries it. Words with no shortcut in them stay offered.
 */
const engine: ExactEngine = { ballExactReport, exactPayload };
const read = (node: Parameters<typeof screenReading>[1]) => screenReading(engine, node, "exact");

const withheld: string[] = [];
for (const fn of ["sin", "tan", "atan", "asin", "sinh", "tanh", "atanh", "asinh"]) {
  for (const a of ["1e-100", "1e-300", "10^(-300)", "1e-500"]) {
    withheld.push(`${fn}(${a})-${a}`, `(${fn}(${a})-${a})*10^900`);
  }
}
withheld.push("exp(1e-500)-1-1e-500", "(ln(1+1e-300)-1e-300)*10^600", "cos(1e-300)-1");

const kept = ["sin(0.5)", "exp(2)", "sin(x)-x", "ln(3)+x", "1/3"];

const checkModule: CheckModule = {
  run(ctx) {
    for (const source of withheld) {
      const sub = compileSubmission(source, "2", "3", "4");
      const preview = pressPreviewForNode(sub.node);
      if (preview && preview.copyable) ctx.fail("FAIL check 268 word offered", source);
      const item = { ...entry(sub.node, source, "exact"), source: { expr: source } };
      const target = shareTarget(item, { x: "2", y: "3", z: "4" }, read);
      if (target && target.prog !== undefined) ctx.fail("FAIL check 268 link carries a word", source, target.prog);
    }
    for (const source of kept) {
      const sub = compileSubmission(source, "2", "3", "4");
      const preview = pressPreviewForNode(sub.node);
      if (!preview || !preview.copyable) ctx.fail("FAIL check 268 word withheld without a shortcut", source);
    }
  },
};

export default checkModule;
