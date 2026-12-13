import { OP_WORDS } from "../ball-engine";
import { ballExactReport } from "../ball-report";
import { APP_SUB_WORD, APP_WORDS } from "../export";
import { exactPayload, exactReport, reportText } from "../exact";
import { boundNote, partsText, readParts } from "../exact-parts";
import { beyondFloatBound } from "../float-bound";
import { compileExpression } from "../parse";
import { engineReport, reportUnpacked } from "../packed-eval";
import { packCircuit, unpackCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Rows docs/design/ball-engine.md §6 names, under the ball engine. Each certified
 * text here was checked against 2,500-digit mpmath (tools/ball-measure/scoreboard.py).
 * null means the ball must refuse: the circuit is not the expression (a series
 * shortcut), or the value is indeterminate.
 */
const ROWS: Array<[string, string | null]> = [
  ["1+1", "2"],
  ["1-1", "0"],
  ["-1", "−1"],
  ["i", "i"],
  ["pi", "3.14159265359"],
  ["ln(-1)", "3.14159265359i"],
  ["ln(0)", "−∞"],
  ["1/0", "∞"],
  ["inf*i", "∞i"],
  // R2: an exact real partner, never −∞i (the as-is ball printed −∞i).
  ["ln(0)-1", "−∞"],
  ["1e-500", "1×10^−500"],
  ["exp(-1200)", "7.024601888177×10^−522"],
  ["sin(pi/6)", "0.5"],
  ["2*3", "6"],
  // F3, per part: a bound beside digits keeps its place. Word matching may prove the
  // zero part exact; either certificate is the value, and the check pins what this engine prints.
  // Annex G, not mpmath: a real above 1 is Im +0, so acos is on the upper bank.
  ["acos(2)", "−1.316957896925i"],
  ["tan(pi/3)", "1.732050807569"],
  ["sinh(-i)", "−0.841470984808i"],
  ["(-1)^0.5", "i"],
  ["cos((-1)^0.5)", "1.543080634815"],
  // Recognized operation words (OP_WORDS) keep these off the gates' ln 0 / exp(±∞) routing.
  ["acosh(-i)", "0.88137358702 − 1.570796326795i"],
  ["atanh(tanh(-i))", "−i"],
  ["sqrt(-2)", "1.414213562373i"],
  ["(1+i)*(2-i)", "3 + i"],
  ["1/(1+i)", "0.5 − 0.5i"],
  ["pi/6", "0.523598775598"],
  // The real part 10^(−130) is kept, not dropped as today's v1.1 did.
  ["((1+10^(-130))-1)+i/2", "1×10^−130 + 0.5i"],
  // Today printed 1×10^−120 (noise) here.
  ["10^200*(exp(1e-200)-1-1e-200)", "5×10^−201"],
  // AC-7. The ball prints the leading term. 2,500-digit mpmath is 5×10^99 + 1/6,
  // and this is never the 100-digit integer.
  ["10^300*(exp(10^(-100))-1-10^(-100))", "5×10^99"],
  // IEEE clog(−0). The same text main prints; an accepted artifact.
  ["ln(0*(-1))", "−∞ + 3.14159265359i"],
  // Rule I + Rule S and the inverse template resolve the ±10^(−100)i branches to exact Re = 0 and Im = 1×10^(−100).
  ["asinh(atan((10^(-100)*i)))", "1×10^−100i"],
  // Builder facts are not exact points: the as-is ball printed exact 0 here.
  ["1+((0.5*10^300)+3*10^400)", null],
  // sinh x − x is about 1.7×10^(−22). The shortcut's result is its own node with a remainder ball, so the difference is a bound.
  ["sinh(1e-7)-1e-7", "0 to 19 digits"],
  // sinh(x)−x is the cubic x³/6. Its log is that cube's log, not a bound that might be 0.
  ["ln(sinh(1e-100)-1e-100)", "−692.567287367442"],
  ["inf-inf", null],
];

const checkModule: CheckModule = {
  id: 181,
  weight: 60000,
  run(ctx) {
    for (const [source, want] of ROWS) {
      const rep = ballExactReport(compileExpression(source, {}), {}, { maxNodes: 80_000, deadline: performance.now() + 60_000 });
      const got = rep.unverified ? null : reportText(rep);
      if (got !== want) ctx.fail(`FAIL ball-row ${source}: got ${got ?? "refused"} want ${want ?? "refused"}`);
      if (rep.engine !== "ball") ctx.fail(`FAIL ball-row ${source}: report not marked as the ball engine`);
      if (rep.unverified) continue;
      // F3: the report carries each part, the text is built from them, and a bound is never a bare 0.
      if (!rep.parts) ctx.fail(`FAIL ball-parts ${source}: a decided report without parts`);
      else {
        if (partsText(rep.parts) !== got) ctx.fail(`FAIL ball-parts ${source}: text ${got} is not partsText ${partsText(rep.parts)}`);
        const bounds = [rep.parts.re, rep.parts.im].filter((p) => p.kind === "bound").length;
        if (bounds !== Object.keys(rep.zeroBound ?? {}).length) ctx.fail(`FAIL ball-parts ${source}: parts and zeroBound disagree`);
        if (bounds > 0 && (got === "0" || got === "−0" || boundNote(rep.parts) === null)) ctx.fail(`FAIL ball-parts ${source}: a bound shown as 0 or without its note`);
      }
      // The worker's payload (packed wire, fresh hash-cons table) is the in-process one.
      const packed = packCircuit(compileExpression(source, {}));
      const wired = exactPayload(reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report);
      const here = exactPayload(rep);
      if (JSON.stringify(wired) !== JSON.stringify(here)) ctx.fail(`FAIL ball-wire ${source}: worker payload ${JSON.stringify(wired)} differs from in-process ${JSON.stringify(here)}`);
      if (here.parts && JSON.stringify(readParts(JSON.parse(JSON.stringify(here.parts)))) !== JSON.stringify(here.parts)) ctx.fail(`FAIL ball-wire ${source}: parts do not survive the message check`);
    }
    // The recognized words are the compiler's, token for token (the Lean bridge pins those).
    for (const [op, word] of Object.entries(OP_WORDS)) {
      const want = op === "sub" ? APP_SUB_WORD : APP_WORDS[op]?.word;
      if (word !== want) ctx.fail(`FAIL ball-words ${op}: OP_WORDS differs from lib/eml/export.ts`);
    }
    // The message check refuses a malformed part rather than reading it.
    if (readParts({ re: { kind: "bound", n: 0 }, im: { kind: "digits", text: "1" } }) !== null) ctx.fail("FAIL ball-wire: a bound of 0 digits passed the message check");
    if (readParts({ re: { kind: "digits", text: "1" } }) !== null) ctx.fail("FAIL ball-wire: a missing part passed the message check");
    // Float against a bound part: inside the bound it cannot differ; outside, and above the screen's dust, it does.
    if (beyondFloatBound({ re: 1.7320508075688772, im: 1e-17 }, { re: 1.7320508075688772, im: 0 }, { im: 16 })) ctx.fail("FAIL ball-float: float inside the bound flagged");
    if (!beyondFloatBound({ re: 1.7320508075688772, im: 1e-3 }, { re: 1.7320508075688772, im: 0 }, { im: 200 })) ctx.fail("FAIL ball-float: float outside the bound not flagged");
    // The engine argument picks the engine. The default is the ball engine, and EML_ENGINE does not change it.
    const node = compileExpression("sqrt(2)", {});
    if (engineReport(node, {}, {}, "ball").engine !== "ball") ctx.fail("FAIL ball-flag: engine 'ball' did not run the ball engine");
    if (engineReport(node, {}, {}, "point").engine !== undefined) ctx.fail("FAIL ball-flag: engine 'point' ran the ball engine");
    if (engineReport(node).engine !== "ball") ctx.fail("FAIL ball-flag: the default is not the ball engine");
    const previousEngine = process.env.EML_ENGINE;
    process.env.EML_ENGINE = "point";
    try {
      if (engineReport(node).engine !== "ball") ctx.fail("FAIL ball-flag: EML_ENGINE=point changed the default");
    } finally {
      if (previousEngine === undefined) delete process.env.EML_ENGINE;
      else process.env.EML_ENGINE = previousEngine;
    }
    if (reportText(exactReport(node)) !== reportText(engineReport(node, {}, {}, "ball"))) ctx.fail("FAIL ball-flag: sqrt(2) differs between engines");
    // Default engine: the lifted row is check 186's pin, and ln(0*(−1)) is main's text (e9b4186).
    const todayRows: Array<[string, string]> = [
      [
        "10^300*(exp(10^(-100))-1-10^(-100))",
        "5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000.166666666667",
      ],
      ["ln(0*(-1))", "−∞ + 3.14159265359i"],
    ];
    for (const [source, want] of todayRows) {
      for (const wire of [false, true]) {
        const built = compileExpression(source, {});
        const packed = wire ? packCircuit(built) : null;
        const target = packed ? unpackCircuit(packed.tokens, packed.root) : built;
        const got = reportText(exactReport(target, {}, { maxNodes: 400_000 }));
        if (got !== want) ctx.fail(`FAIL ball-default ${wire ? "wire" : "app"} ${source}: got ${got} want ${want}`);
      }
    }
  },
};

export default checkModule;
