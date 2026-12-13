/**
 * Re-read a named fuzz set with permission facts and hints removed.
 *
 * The set is generateFuzzCases(40, seed 1), generateSumNoteCases(40, seed 1),
 * and every row of fixtures/near-cut-vectors.json. The reader is the shipped
 * ball report. There is no second oracle.
 *
 * A row fails when both readings certify and the values differ. A bound is
 * weaker only when it contains the certified value. A weaker certificate, a
 * tighter reading of the same digits, or a refusal does not.
 *
 *   npx tsx tools/fuzz/strip-facts.ts --json tools/fuzz/fixtures/strip-facts-run.json
 *
 * EML_STRIP_MUTANT=value forges a different certified value on the first
 * certified row and the process exits 1. EML_STRIP_MUTANT=weaker forges a
 * refusal there and the process still exits 0. EML_STRIP_MUTANT=bound-excludes
 * forges a bound that does not contain the certified value and exits 1.
 * EML_STRIP_MUTANT=stale lists a row that did not change a certified value
 * and exits 1. A listed different value does not. A KeyCheckTripwire on this
 * set is filed in fixtures/key-check-filed.json under strip, not here.
 *
 * `--obligations` strips one obligation kind at a time and writes the
 * load-bearing report. It does not change this default command.
 */
import { readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import Decimal from "decimal.js";
import { dropEnclosureCache } from "../../lib/eml/ball-report";
import { NESTED_NOTES, NOT_OBLIGATION_FIELDS, OBLIGATION_KINDS, suspendObligation, suspendPermissionAndHints, TOP_LEVEL_UNCLASSIFIED } from "../../lib/eml/fact-strip";
import { KeyCheckTripwire } from "../../lib/eml/key-check";
import { isolateCircuit, type Node } from "../../lib/eml/node";
import { engineReport } from "../../lib/eml/packed-eval";
import { compileExpression } from "../../lib/eml/parse";
import { reportText, type ExactReport } from "../../lib/eml/report";
import { generateFuzzCases, generateSumNoteCases } from "./generate";
import { TRIPWIRE_DEADLINE_MS, TRIPWIRE_WIDE_MS, MAX_NODES, namedLimitRefusal } from "./near-cut-limit";
import { FILED_ON, filedGap } from "./filed-exact";
import { certified, stripVerdict, type StripVerdict } from "./strip-rule";

export const STRIP_SET_NAME = "generateFuzzCases(40,1)+generateSumNoteCases(40,1)+near-cut-vectors";
const MEASURED_ON = "0d38072ec7fddbf383255e757631328171f1e37d";

export type StripRow = { fixtureId: string; set: string; source: string };
export type StripMutant = "value" | "weaker" | "bound-excludes" | "stale";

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
    return engineReport(node, {}, { maxNodes: MAX_NODES, deadline: performance.now() + TRIPWIRE_DEADLINE_MS, wideMs: TRIPWIRE_WIDE_MS });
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

function forgeBoundExcludes(before: ExactReport): ExactReport {
  const im = before.parts?.im ?? { kind: "exact" as const, text: "0" };
  return { ...before, unverified: false, singular: null, text: "0 to 12 digits", parts: { re: { kind: "bound", n: 12 }, im } };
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
  const keyHits: { fixtureId: string; source: string; observed: string }[] = [];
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
          if (options.mutant && options.mutant !== "stale" && !planted && certified(before)) {
            planted = true;
            after =
              options.mutant === "value" ? forgeDifferent(before) : options.mutant === "weaker" ? forgeRefusal(before) : forgeBoundExcludes(before);
            log(
              options.mutant === "value"
                ? `STRIP MUTANT value planted a different certified value on ${row.fixtureId}`
                : options.mutant === "weaker"
                  ? `STRIP MUTANT weaker planted a refusal on ${row.fixtureId}`
                  : `STRIP MUTANT bound-excludes planted a bound that excludes the certified value on ${row.fixtureId}`,
            );
          }
          return { verdict: stripVerdict(before, after), beforeText: textOf(before), afterText: textOf(after) };
        });
      } catch (err) {
        if (err instanceof KeyCheckTripwire) {
          keyHits.push({ fixtureId: row.fixtureId, source: row.source, observed: err.message });
          log(`KEY CHECK ${row.fixtureId} ${row.source}: ${err.message}`);
          return { verdict: "key" as const, beforeText: "key check", afterText: err.message };
        }
        const reason = err instanceof Error ? err.message : String(err);
        log(`FAIL strip error ${row.fixtureId} ${reason}`);
        return { verdict: "error" as const, beforeText: "error", afterText: "error" };
      }
    })();
    const { verdict, beforeText, afterText } = outcome;
    if (verdict === "key") {
      recorded.push({ fixtureId: row.fixtureId, set: row.set, source: row.source, verdict: "key-check", before: beforeText, after: afterText });
    } else {
      counts[verdict] += 1;
      recorded.push({ fixtureId: row.fixtureId, set: row.set, source: row.source, verdict, before: beforeText, after: afterText });
      if (verdict === "different") different.push({ fixtureId: row.fixtureId, source: row.source, before: beforeText, after: afterText });
    }
  }
  if (options.mutant && options.mutant !== "stale" && !planted) {
    counts.error += 1;
    log(`FAIL strip mutant found no certified row`);
  }
  const filed = readStripFiled();
  let listed = filed.rows;
  if (filed.measuredOn !== MEASURED_ON) {
    counts.error += 1;
    log(`FAIL strip filed list names a different main ${filed.measuredOn}`);
  }
  if (options.mutant === "stale") {
    const quiet = options.rows.find((row) => !different.some((item) => item.fixtureId === row.fixtureId));
    const id = quiet?.fixtureId ?? "strip-stale-plant";
    listed = [...listed, { fixtureId: id, source: quiet?.source ?? "", observed: "planted stale" }];
    log(`STRIP MUTANT stale listed ${id} which did not change a certified value`);
  }
  const rowIds = new Set(options.rows.map((row) => row.fixtureId));
  const listedHere = options.setName === STRIP_SET_NAME ? listed : listed.filter((row) => rowIds.has(row.fixtureId));
  const gap = filedGap(
    different.map((row) => row.fixtureId),
    listedHere.map((row) => row.fixtureId),
  );
  const unlisted = new Set(gap.unlisted);
  for (const row of different) {
    if (unlisted.has(row.fixtureId)) log(`FAIL strip different certified value ${row.fixtureId} before ${row.before} after ${row.after}`);
    else log(`FILED strip ${row.fixtureId} before ${row.before} after ${row.after}`);
  }
  for (const id of gap.stale) log(`FAIL strip stale ${id}`);
  const keyFiled = readKeyStripFiled();
  if (keyFiled.measuredOn !== FILED_ON) {
    counts.error += 1;
    log(`FAIL key check filed list names a different main ${keyFiled.measuredOn}`);
  }
  const keyListedHere = options.setName === STRIP_SET_NAME ? keyFiled.strip : keyFiled.strip.filter((row) => rowIds.has(row.fixtureId));
  let keyListed = keyListedHere.map((row) => row.fixtureId);
  const keyMutant = process.env.EML_KEY_FILED_MUTANT;
  if (keyMutant === "unlisted") {
    keyHits.push({ fixtureId: "key-unlisted-plant", source: "1", observed: "planted unlisted KeyCheckTripwire" });
    log("KEY MUTANT unlisted planted key-unlisted-plant");
  } else if (keyMutant === "stale") {
    keyListed = [...keyListed, "key-stale-plant"];
    log("KEY MUTANT stale listed key-stale-plant which did not trip");
  } else if (keyMutant) {
    counts.error += 1;
    log(`FAIL key check unknown mutant ${keyMutant}`);
  }
  const keyGap = filedGap(
    keyHits.map((hit) => hit.fixtureId),
    keyListed,
  );
  for (const id of keyGap.unlisted) log(`FAIL key check unlisted ${id}`);
  for (const id of keyGap.stale) log(`FAIL key check stale ${id}`);
  log(
    `strip set ${options.setName ?? "custom"} rows ${options.rows.length} ` +
      `same ${counts.same} weaker ${counts.weaker} refined ${counts.refined} refused ${counts.refused} ` +
      `uncertified ${counts.uncertified} different ${counts.different} error ${counts.error}`,
  );
  const exitCode =
    counts.error > 0 ? 2 : gap.unlisted.length > 0 || gap.stale.length > 0 || keyGap.unlisted.length > 0 || keyGap.stale.length > 0 ? 1 : 0;
  if (options.jsonPath) {
    writeFileSync(
      options.jsonPath,
      `${JSON.stringify(
        {
          set: options.setName ?? "custom",
          measuredOn: MEASURED_ON,
          rule: "A different certified value fails. A bound that does not contain the certified value is different. A weaker certificate or a refusal does not.",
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

export const OBLIGATION_COMMAND =
  "npx tsx tools/fuzz/strip-facts.ts --obligations --json tools/fuzz/fixtures/fact-tripwires-load-bearing.json --report tools/fuzz/fact-tripwires-load-bearing.md";

export const LOAD_BEARING_NOTE = "This report fixes nothing. It is not a stage-5 classification.";

type KindCounts = Record<StripVerdict | "error", number> & { strippedRows: number };

type ObligationFixture = { fixtureId: string; source: string; fact: string; before: string; after: string };

type ObligationClass = "load-bearing" | "not-load-bearing" | "not-exercised";

type ObligationKindReport = {
  id: string;
  fact: string;
  class: ObligationClass;
  counts: KindCounts;
  fixtures: ObligationFixture[];
};

type ClassifiedNote = { field: string; reason: string };

export type ObligationReport = {
  set: string;
  measuredOn: string;
  rows: number;
  note: string;
  command: string;
  rule: string;
  kinds: ObligationKindReport[];
  unclassified: ClassifiedNote[];
  nestedNotes: ClassifiedNote[];
  notObligations: ClassifiedNote[];
};

function kindClass(counts: KindCounts): ObligationClass {
  if (counts.different > 0) return "load-bearing";
  if (counts.strippedRows === 0) return "not-exercised";
  return "not-load-bearing";
}

type RowKind = { verdict: StripVerdict | "error"; before: string; after: string; stripped: number };

function emptyCounts(): KindCounts {
  return { same: 0, weaker: 0, refined: 0, refused: 0, uncertified: 0, different: 0, error: 0, strippedRows: 0 };
}

function readObligationRow(row: StripRow): RowKind[] {
  try {
    return isolateCircuit(() => {
      const node = compileExpression(row.source, {});
      const before = readReport(node);
      const beforeText = textOf(before);
      const out: RowKind[] = [];
      for (const kind of OBLIGATION_KINDS) {
        let stripped = 0;
        try {
          const suspended = suspendObligation(node, kind.id);
          stripped = suspended.stripped;
          try {
            if (stripped === 0) {
              out.push({ verdict: certified(before) ? "same" : "uncertified", before: beforeText, after: beforeText, stripped: 0 });
            } else {
              dropEnclosureCache(node);
              const after = readReport(node);
              out.push({ verdict: stripVerdict(before, after), before: beforeText, after: textOf(after), stripped });
            }
          } finally {
            suspended.restore();
          }
        } catch (err) {
          const reason = err instanceof Error ? err.message : String(err);
          out.push({ verdict: "error", before: beforeText, after: reason, stripped });
        }
      }
      return out;
    });
  } catch (err) {
    const reason = err instanceof Error ? err.message : String(err);
    return OBLIGATION_KINDS.map(() => ({ verdict: "error" as const, before: "error", after: reason, stripped: 0 }));
  }
}

function obligationSummary(report: ObligationReport): string {
  const loadBearing = report.kinds.filter((kind) => kind.class === "load-bearing").length;
  const notExercised = report.kinds.filter((kind) => kind.class === "not-exercised").length;
  const resting = report.kinds.length - loadBearing - notExercised;
  return `${report.kinds.length} kinds: ${loadBearing} load-bearing, ${resting} not load-bearing, ${notExercised} not exercised, ${report.unclassified.length} top-level unclassified, ${report.nestedNotes.length} nested notes.`;
}

function kindTable(kinds: readonly ObligationKindReport[]): string[] {
  const lines = ["| Kind | Fact | same | weaker | refined | refused | uncertified | stripped rows |", "| --- | --- | --- | --- | --- | --- | --- | --- |"];
  for (const kind of kinds) {
    const c = kind.counts;
    lines.push(`| ${kind.id} | ${kind.fact} | ${c.same} | ${c.weaker} | ${c.refined} | ${c.refused} | ${c.uncertified} | ${c.strippedRows} |`);
  }
  return lines;
}

function obligationMarkdown(report: ObligationReport): string {
  const loadBearing = report.kinds.filter((kind) => kind.class === "load-bearing");
  const resting = report.kinds.filter((kind) => kind.class === "not-load-bearing");
  const notExercised = report.kinds.filter((kind) => kind.class === "not-exercised");
  const lines: string[] = [
    report.command,
    "",
    "# Load-bearing obligations",
    "",
    `Measured on main \`${report.measuredOn}\`. Set \`${report.set}\` (${report.rows} rows).`,
    "One obligation kind is removed at a time. The other facts stay.",
    "",
    report.note,
    "",
    report.rule,
    "",
    obligationSummary(report),
    "",
    "## Load-bearing",
    "",
  ];
  if (loadBearing.length === 0) lines.push("None.", "");
  for (const kind of loadBearing) {
    const fixture = kind.fixtures[0];
    lines.push(`### ${kind.id}`, "", `Fact: ${kind.fact}.`, "", `Rows whose certified value changed: ${kind.counts.different}.`, "");
    if (fixture) {
      lines.push(
        `Fixture \`${fixture.fixtureId}\`:`,
        "",
        `- expression: ${fixture.source}`,
        `- fact: ${fixture.fact}`,
        `- before: ${fixture.before}`,
        `- after: ${fixture.after}`,
        "",
      );
    }
    if (kind.fixtures.length > 1) {
      lines.push(`Other fixture ids: ${kind.fixtures.slice(1).map((item) => item.fixtureId).join(", ")}.`, "");
    }
  }
  lines.push(
    "## Not load-bearing",
    "",
    "Stripping these changed no certified value. Counts are same, weaker, refined, refused, uncertified, and rows that carried the fact.",
    "",
    ...kindTable(resting),
    "",
    "## Not exercised",
    "",
    "The named set never carried these facts. Stripping them is not a measurement.",
    "",
    ...kindTable(notExercised),
    "",
    "## Unclassified",
    "",
    "These fields are not stripped, and they are not a part of a measured kind.",
    "",
  );
  for (const field of report.unclassified) lines.push(`- \`${field.field}\`: ${field.reason}`);
  lines.push("", "## Nested notes", "", "These notes sit inside a measured kind, or they are not an independent strip. The harness does not measure them on their own.", "");
  for (const field of report.nestedNotes) lines.push(`- \`${field.field}\`: ${field.reason}`);
  lines.push("", "## Not this report", "", "Permission and hint fields. The AC-3 strip removes them. They are not obligation kinds.", "");
  for (const field of report.notObligations) lines.push(`- \`${field.field}\`: ${field.reason}`);
  lines.push("");
  return lines.join("\n");
}

/** Strip one obligation kind at a time over the named set and write the report. */
export function runObligations(options: { rows: readonly StripRow[]; setName?: string; jsonPath?: string; reportPath?: string }): {
  exitCode: number;
  report: ObligationReport;
  lines: string[];
} {
  const slots = OBLIGATION_KINDS.map((kind) => ({
    id: kind.id,
    fact: kind.fact,
    counts: emptyCounts(),
    fixtures: [] as ObligationFixture[],
  }));
  options.rows.forEach((row, index) => {
    process.stderr.write(`obligations ${index + 1}/${options.rows.length} ${row.fixtureId}\n`);
    const kinds = readObligationRow(row);
    kinds.forEach((item, i) => {
      const slot = slots[i];
      if (!slot) return;
      slot.counts[item.verdict] += 1;
      if (item.stripped > 0) slot.counts.strippedRows += 1;
      if (item.verdict === "different") {
        slot.fixtures.push({ fixtureId: row.fixtureId, source: row.source, fact: slot.fact, before: item.before, after: item.after });
      }
    });
  });
  const kinds: ObligationKindReport[] = slots.map((slot) => ({
    ...slot,
    class: kindClass(slot.counts),
  }));
  const report: ObligationReport = {
    set: options.setName ?? "custom",
    measuredOn: MEASURED_ON,
    rows: options.rows.length,
    note: LOAD_BEARING_NOTE,
    command: OBLIGATION_COMMAND,
    rule: "A kind is load-bearing when stripping it changes a certified value. A weaker certificate or a refusal is not. A kind the set never carries is not exercised.",
    kinds,
    unclassified: TOP_LEVEL_UNCLASSIFIED.map((field) => ({ ...field })),
    nestedNotes: NESTED_NOTES.map((field) => ({ ...field })),
    notObligations: NOT_OBLIGATION_FIELDS.map((field) => ({ ...field })),
  };
  const errors = kinds.reduce((sum, kind) => sum + kind.counts.error, 0);
  const lines = [obligationSummary(report), LOAD_BEARING_NOTE];
  for (const kind of kinds) {
    const fixture = kind.fixtures[0];
    lines.push(
      `${kind.class} ${kind.id} stripped-rows ${kind.counts.strippedRows} different ${kind.counts.different} weaker ${kind.counts.weaker} refused ${kind.counts.refused}${fixture ? ` fixture ${fixture.fixtureId}` : ""}`,
    );
  }
  if (options.jsonPath) writeFileSync(options.jsonPath, `${JSON.stringify(report, null, 2)}\n`);
  if (options.reportPath) writeFileSync(options.reportPath, obligationMarkdown(report));
  return { exitCode: errors > 0 ? 2 : 0, report, lines };
}

function parseFlag(argv: readonly string[], flag: string): string {
  for (let i = 0; i < argv.length; i += 1) {
    if (argv[i] === flag && argv[i + 1]) return argv[i + 1] ?? "";
  }
  return "";
}

type StripFiledRow = { fixtureId: string; source?: string; observed?: string };

function readStripFiled(): { measuredOn: string; rows: StripFiledRow[] } {
  const path = join(dirname(fileURLToPath(import.meta.url)), "fixtures", "strip-filed.json");
  return JSON.parse(readFileSync(path, "utf8")) as { measuredOn: string; rows: StripFiledRow[] };
}

function readKeyStripFiled(): { measuredOn: string; strip: StripFiledRow[] } {
  const path = join(dirname(fileURLToPath(import.meta.url)), "fixtures", "key-check-filed.json");
  return JSON.parse(readFileSync(path, "utf8")) as { measuredOn: string; strip: StripFiledRow[] };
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
  const argv = process.argv.slice(2);
  const mutantEnv = process.env.EML_STRIP_MUTANT;
  const mutant = mutantEnv === "value" || mutantEnv === "weaker" || mutantEnv === "bound-excludes" || mutantEnv === "stale" ? mutantEnv : undefined;
  if (mutantEnv && !mutant) {
    console.error(`FAIL strip unknown mutant ${mutantEnv}`);
    process.exit(2);
  }
  const limit = parseLimit(argv);
  const all = namedStripRows();
  const rows = limit === undefined || !Number.isFinite(limit) ? all : all.slice(0, limit);
  const setName = limit === undefined ? STRIP_SET_NAME : `${STRIP_SET_NAME} limit ${limit}`;
  if (argv.includes("--obligations")) {
    if (mutantEnv) {
      console.error("FAIL strip obligations mode does not take a mutant");
      process.exit(2);
    }
    const jsonPath = parseFlag(argv, "--json");
    const reportPath = parseFlag(argv, "--report");
    const result = runObligations({
      rows,
      setName,
      ...(jsonPath ? { jsonPath } : {}),
      ...(reportPath ? { reportPath } : {}),
    });
    for (const line of result.lines) console.log(line);
    process.exit(result.exitCode);
  }
  const jsonPath = parseJson(argv);
  const result = runStrip({ rows, mutant, setName, ...(jsonPath ? { jsonPath } : {}) });
  for (const line of result.lines) console.log(line);
  process.exit(result.exitCode);
}
