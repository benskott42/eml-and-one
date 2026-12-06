import { readFileSync } from "node:fs";
import path from "node:path";
import { ballExactReport } from "../ball-report";
import type { ExactPart } from "../exact-parts";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { readingsAgree, type Reading } from "../../../tools/fuzz/same-reading";
import { repoRoot } from "./_helpers";
import type { CheckModule } from "./_types";

/**
 * The nightly compared two true readings of one circuit as text. A clock that
 * jumps 1.5 s ends the 480-digit climb at the 240-digit bound; the next reading
 * finishes it. The comparator must treat that pair as one certificate, and must
 * still reject a value that is not inside the bound.
 *
 * run-all.sh must name the ball it measures. compare.py reads the as-is
 * candidate balls; the engine scoreboard is run-engine.sh.
 */
const shown = (r: ExactReport) => reportText(r).replace(/​/g, "");

function readingOf(rep: ExactReport): Reading {
  return {
    status: rep.unverified ? "unverified" : rep.singular !== null ? "singular" : "certified",
    exact: shown(rep),
    parts: rep.parts,
  };
}

const digits = (text: string): ExactPart => ({ kind: "digits", text });
const bound = (n: number): ExactPart => ({ kind: "bound", n });
const exact = (text: string): ExactPart => ({ kind: "exact", text });

function certified(re: ExactPart, im: ExactPart, text: string): Reading {
  return { status: "certified", exact: text, parts: { re, im } };
}

const checkModule: CheckModule = {
  weight: 8000,
  run(ctx) {
    const script = readFileSync(path.join(repoRoot, "tools/ball-measure/run-all.sh"), "utf8");
    const calls = script.split("\n").filter((line) => line.includes("measure.ts"));
    if (calls.length !== 3) ctx.fail(`FAIL run-all.sh: want 3 measure.ts lines, got ${calls.length}`);
    for (const line of calls) {
      if (!line.includes("--ball as-is")) ctx.fail(`FAIL run-all.sh: measure.ts line does not pass --ball as-is: ${line.trim()}`);
    }
    if (script.includes("--ball engine")) ctx.fail("FAIL run-all.sh: --ball engine has no candidate balls for compare.py");

    const node = compileExpression("(-11-10^(-300)*i)", {});
    const real = performance.now.bind(performance);
    let t = 0;
    let slow: ExactReport;
    performance.now = () => (t += 1500);
    try {
      slow = ballExactReport(node, {}, { maxNodes: 80_000, deadline: 1e12 });
    } finally {
      performance.now = real;
    }
    const fast = ballExactReport(node, {}, { maxNodes: 80_000, deadline: performance.now() + 60_000 });
    const slowReading = readingOf(slow);
    const fastReading = readingOf(fast);
    if (slowReading.exact === fastReading.exact) ctx.fail(`FAIL same-reading clock: both printed ${slowReading.exact}`);
    if (!readingsAgree(slowReading, fastReading)) {
      ctx.fail(`FAIL same-reading clock: ${slowReading.exact} and ${fastReading.exact} are one certificate`);
    }

    const zero = exact("0");
    const loose = certified(digits("−7"), bound(237), "−7 + (0 to 237 digits)i");
    const tight = certified(digits("−7"), digits("−1×10^−300"), "−7 − 1×10^−300i");
    const wider = certified(digits("−7"), bound(470), "−7 + (0 to 470 digits)i");
    if (!readingsAgree(loose, tight) || !readingsAgree(loose, wider)) ctx.fail("FAIL same-reading: a tighter bound is the same certificate");
    // Neighbor of the timing pair: a part outside the bound is a different value.
    const outside = certified(digits("−7"), digits("1"), "−7 + i");
    if (readingsAgree(loose, outside)) ctx.fail("FAIL same-reading: 1 is outside a 237-digit bound");
    if (readingsAgree(certified(digits("−7"), zero, "−7"), certified(digits("−8"), zero, "−8"))) {
      ctx.fail("FAIL same-reading: −7 and −8 agreed");
    }
    if (readingsAgree(loose, certified(digits("−7"), zero, "−7"))) ctx.fail("FAIL same-reading: an exact 0 agreed with a bound");
  },
};

export default checkModule;
