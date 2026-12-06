import type { CheckModule } from "./_types";
import { namedStripRows, plantStripRows, runStrip, STRIP_SET_NAME } from "../../../tools/fuzz/strip-facts";
import { assertStripRule } from "../../../tools/fuzz/strip-rule";

/**
 * Permission and hint stripping. The named fuzz set is re-read with those facts
 * removed by tools/fuzz/strip-facts.ts. A different certified value fails. A
 * weaker certificate or a refusal does not. A bound that excludes the certified
 * value does. This block checks the rule and the planted mutants. The committed
 * run of the named set is the harness log.
 */
const checkModule: CheckModule = {
  id: 227,
  weight: 500,
  run(ctx) {
    try {
      assertStripRule();
    } catch (err) {
      ctx.fail("FAIL check 227 rule", err instanceof Error ? err.message : String(err));
      return;
    }
    const named = namedStripRows();
    if (!named.some((row) => row.set === "near-cut-vectors") || !named.some((row) => row.set.startsWith("generateFuzzCases"))) {
      ctx.fail("FAIL check 227 named set is missing a generator or the near-cut corpus");
    }
    console.log(`check 227 named set ${STRIP_SET_NAME}: ${named.length} rows`);
    const rows = plantStripRows();
    const plain = runStrip({ rows, setName: "plant" });
    if (plain.exitCode !== 0) ctx.fail("FAIL check 227 plain strip", plain.exitCode, plain.lines.join("\n"));
    const value = runStrip({ rows, mutant: "value", setName: "plant" });
    if (value.exitCode !== 1) ctx.fail("FAIL check 227 value mutant exit", value.exitCode, value.lines.join("\n"));
    const weaker = runStrip({ rows, mutant: "weaker", setName: "plant" });
    if (weaker.exitCode !== 0) ctx.fail("FAIL check 227 weaker mutant exit", weaker.exitCode, weaker.lines.join("\n"));
    const bound = runStrip({ rows, mutant: "bound-excludes", setName: "plant" });
    if (bound.exitCode !== 1) ctx.fail("FAIL check 227 bound-excludes mutant exit", bound.exitCode, bound.lines.join("\n"));
    const stale = runStrip({ rows, mutant: "stale", setName: "plant" });
    if (stale.exitCode !== 1) ctx.fail("FAIL check 227 stale mutant exit", stale.exitCode, stale.lines.join("\n"));
    else console.log("check 227 strip rule: unlisted difference fails, a stale filed id fails, a containing bound or a refusal does not");
  },
};

export default checkModule;
