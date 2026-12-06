/**
 * Re-read a named fuzz set with permission facts and hints removed.
 *
 * The set is generateFuzzCases(40, seed 1), generateSumNoteCases(40, seed 1),
 * and every row of fixtures/near-cut-vectors.json. The reader is the shipped
 * ball report. There is no second oracle.
 *
 * A row fails when both readings certify and the values differ. A weaker
 * certificate, a tighter reading of the same digits, or a refusal does not.
 *
 *   npx tsx tools/fuzz/strip-facts.ts --json tools/fuzz/fixtures/strip-facts-run.json
 *
 * EML_STRIP_MUTANT=value forges a different certified value on the first
 * certified row and the process exits 1. EML_STRIP_MUTANT=weaker forges a
 * refusal there and the process still exits 0.
 */
import { readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import Decimal from "decimal.js";
import { suspendPermissionAndHints } from "../../lib/eml/fact-strip";
import { isolateCircuit, type Node } from "../../lib/eml/node";
import { engineReport } from "../../lib/eml/packed-eval";
import { compileExpression } from "../../lib/eml/parse";
import { reportText, type ExactReport } from "../../lib/eml/report";
import { generateFuzzCases, generateSumNoteCases } from "./generate";
import { FIXTURE_DEADLINE_MS, MAX_NODES, namedLimitRefusal } from "./near-cut-limit";
import { certified, stripVerdict, type StripVerdict } from "./strip-rule";

export const STRIP_SET_NAME = "generateFuzzCases(40,1)+generateSumNoteCases(40,1)+near-cut-vectors";
const MEASURED_ON = "0d38072ec7fddbf383255e757631328171f1e37d";

export type StripRow = { fixtureId: string; set: string; source: string };
export type StripMutant = "value" | "weaker";

export type StripResult = {
  exitCode: number;
  rows: number;
  different: { fixtureId: string; source: string; before: string; after: string }[];
  lines: string[];
};

const REFUSED: ExactReport = {
  value: { re: new Decimal(0), im: new Decimal(0) },
  singular: null,
  touchedLn0: false,
  unverified: true,
  text: "—",
};

function corpusRows(): StripRow[] {
  const path = join(dirname(fileURLToPath(import.meta.url)), "fixtures", "near-cut-vectors.json");
  const rows = JSON.parse(readFileSync(path, "utf8")) as { id: string; src: string }[];
  return rows.map((row) => ({ fixtureId: row.id, set: "near-cut-vectors", source: row.src }));
}

/** The set the default command runs. */
export function namedStripRows(): StripRow[] {
  const fuzz = generateFuzzCases(40, 1).map((item, i) => ({
    fixtureId: `fuzz-${i}`,
    set: "generateFuzzCases(40,1)",
    source: item.source,
  }));
  const notes = generateSumNoteCases(40, 1).map((item, i) => ({
    fixtureId: `note-${i}`,
    set: "generateSumNoteCases(40,1)",
    source: item.source,
  }));
  return [...fuzz, ...notes, ...corpusRows()];
}

/** One certified row the self-test and the mutants plant on. */
export function plantStripRows(): StripRow[] {
  return [{ fixtureId: "strip-plant-1-plus-1", set: "plant", source: "1+1" }];
}

function readReport(node: Node): ExactReport {
  try {
    return engineReport(node, {}, { maxNodes: MAX_NODES, deadline: performance.now() + FIXTURE_DEADLINE_MS });
  } catch (err) {
    if (namedLimitRefusal(err)) return REFUSED;
    throw err;
  }
}

function textOf(report: ExactReport): string {
  return certified(report) ? reportText(report) : "refused";
}

function forgeDifferent(before: ExactReport): ExactReport {
  const re = before.parts?.re;
  const base = re && re.kind !== "bound" ? re.text : "0";
  const text = base === "0" || base === "−0" ? "1" : base.startsWith("−") ? base.slice(1) : `−${base}`;
  const im = before.parts?.im ?? { kind: "exact" as const, text: "0" };
  return { ...before, unverified: false, singular: null, text, parts: { re: { kind: "exact", text }, im } };
}

function forgeRefusal(before: ExactReport): ExactReport {
  return { ...before, unverified: true, singular: null, parts: undefined, text: "—" };
}

export function runStrip(options: { rows: readonly StripRow[]; mutant?: StripMutant; jsonPath?: string; setName?: string }): StripResult {
  const lines: string[] = [];
  const log = (line: string) => lines.push(line);
  const counts: Record<StripVerdict | "error", number> = {
    same: 0,
    weaker: 0,
    refined: 0,
    refused: 0,
    uncertified: 0,
    different: 0,
    error: 0,
  };
  const different: StripResult["different"] = [];
  const recorded: { fixtureId: string; set: string; source: string; verdict: string; before: string; after: string }[] = [];
  let planted = false;
  for (const row of options.rows) {
    const outcome = (() => {
      try {
        return isolateCircuit(() => {
          const node = compileExpression(row.source, {});
          const before = readReport(node);
          const suspended = suspendPermissionAndHints(node);
          let after: ExactReport;
          try {
            after = readReport(node);
          } finally {
            suspended.restore();
          }
          if (options.mutant && !planted && certified(before)) {
            planted = true;
            after = options.mutant === "value" ? forgeDifferent(before) : forgeRefusal(before);
            log(
              options.mutant === "value"
                ? `STRIP MUTANT value planted a different certified value on ${row.fixtureId}`
                : `STRIP MUTANT weaker planted a refusal on ${row.fixtureId}`,
            );
          }
          return { verdict: stripVerdict(before, after), beforeText: textOf(before), afterText: textOf(after) };
        });
      } catch (err) {
        const reason = err instanceof Error ? err.message : String(err);
        log(`FAIL strip error ${row.fixtureId} ${reason}`);
        return { verdict: "error" as const, beforeText: "error", afterText: "error" };
      }
    })();
    const { verdict, beforeText, afterText } = outcome;
    counts[verdict] += 1;
    recorded.push({ fixtureId: row.fixtureId, set: row.set, source: row.source, verdict, before: beforeText, after: afterText });
    if (verdict === "different") {
      different.push({ fixtureId: row.fixtureId, source: row.source, before: beforeText, after: afterText });
      log(`FAIL strip different certified value ${row.fixtureId} before ${beforeText} after ${afterText}`);
    }
  }
  if (options.mutant && !planted) {
    counts.error += 1;
    log(`FAIL strip mutant found no certified row`);
  }
  log(
    `strip set ${options.setName ?? "custom"} rows ${options.rows.length} ` +
      `same ${counts.same} weaker ${counts.weaker} refined ${counts.refined} refused ${counts.refused} ` +
      `uncertified ${counts.uncertified} different ${counts.different} error ${counts.error}`,
  );
  const exitCode = counts.error > 0 ? 2 : counts.different > 0 ? 1 : 0;
  if (options.jsonPath) {
    writeFileSync(
      options.jsonPath,
      `${JSON.stringify(
        {
          set: options.setName ?? "custom",
          measuredOn: MEASURED_ON,
          rule: "A different certified value fails. A weaker certificate or a refusal does not.",
          stripped: ["integer", "recognized", "meaning", "invMeaning", "decade", "precisionNote"],
          rows: options.rows.length,
          counts,
          failures: different,
          readings: recorded,
        },
        null,
        2,
      )}\n`,
    );
  }
  return { exitCode, rows: options.rows.length, different, lines };
}

function parseLimit(argv: readonly string[]): number | undefined {
  for (let i = 0; i < argv.length; i += 1) {
    if (argv[i] === "--limit" && argv[i + 1]) return Number(argv[i + 1]);
  }
  return undefined;
}

function parseJson(argv: readonly string[]): string {
  for (let i = 0; i < argv.length; i += 1) {
    if (argv[i] === "--json" && argv[i + 1]) return argv[i + 1] ?? "";
  }
  return "";
}

const invoked = process.argv[1] !== undefined && import.meta.url === pathToFileURL(process.argv[1]).href;
if (invoked) {
  const mutantEnv = process.env.EML_STRIP_MUTANT;
  const mutant = mutantEnv === "value" || mutantEnv === "weaker" ? mutantEnv : undefined;
  if (mutantEnv && !mutant) {
    console.error(`FAIL strip unknown mutant ${mutantEnv}`);
    process.exit(2);
  }
  const limit = parseLimit(process.argv.slice(2));
  const all = namedStripRows();
  const rows = limit === undefined || !Number.isFinite(limit) ? all : all.slice(0, limit);
  const setName = limit === undefined ? STRIP_SET_NAME : `${STRIP_SET_NAME} limit ${limit}`;
  const jsonPath = parseJson(process.argv.slice(2));
  const result = runStrip({ rows, mutant, setName, ...(jsonPath ? { jsonPath } : {}) });
  for (const line of result.lines) console.log(line);
  process.exit(result.exitCode);
}
