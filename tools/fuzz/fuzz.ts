/**
 * EML engine fuzzer: evaluates deterministic random expression sets both
 * in-process and through the worker wire (packCircuit -> unpackCircuit),
 * checking wire parity and recording certified/refused/singular counts.
 *
 * A second, delayed pass compiles LATE_BATCH expressions before reading any of
 * them: a result must not depend on what was compiled after it. The immediate
 * pass cannot see that, and it once certified (1/0)−(π/3+3π/2) as −∞i.
 * The random trees rarely build such a sum, so both passes then run again over
 * generated infinite, tiny and huge sums (generate.ts, generateSumNoteCases).
 * Those are not in the JSON rows the mpmath oracle reads.
 *
 * The page and the worker, read at the same moment, must print the same text.
 * A later reading may only tighten a "|Re| < 10^−N" / "|Im| < 10^−N" bound: the 480-digit climb
 * runs out of its 2 s cap, then the delayed pass finishes it. That pair is one
 * certificate. The parts used for it are not written to the JSON.
 *
 * Usage:
 *   npx tsx tools/fuzz/fuzz.ts [--count 500] [--seed 1] [--max-nodes 80000] [--json out.json]
 */
import { readFileSync, writeFileSync } from "node:fs";
import { dirname } from "node:path";
import { fileURLToPath } from "node:url";
import type { ExactParts } from "../../lib/eml/exact-parts";
import { KeyCheckTripwire, syncKeyCheck } from "../../lib/eml/key-check";
import { isolateCircuit } from "../../lib/eml/node";
import { engineReport } from "../../lib/eml/packed-eval";
import type { Node } from "../../lib/eml/node";
import { compileExpression } from "../../lib/eml/parse";
import { reportText } from "../../lib/eml/report";
import { packCircuit, unpackCircuit } from "../../lib/eml/wire";
import { FILED_ON, filedGap } from "./filed-exact";
import { generateFuzzCases, generateSumNoteCases } from "./generate";
import { readingsAgree, type Reading } from "./same-reading";

type FuzzRow = {
  category: string;
  source: string;
  status: "certified" | "unverified" | "singular" | "error";
  exact?: string;
  re?: string;
  im?: string;
  singular?: string | null;
  wireStatus?: string;
  wireExact?: string;
  wireMismatch?: boolean;
  /** One route refused and the other certified. Not a failure by itself: a certified value goes to the oracle. */
  refusalDiff?: "direct" | "wire";
  /** The wire's own value text parts, kept when the wire certified and the direct reading refused. */
  wireRe?: string;
  wireIm?: string;
  lateStatus?: string;
  lateExact?: string;
  lateWireStatus?: string;
  lateWireExact?: string;
  lateMismatch?: boolean;
  /** In-memory only. Stripped before the oracle JSON is written. */
  parts?: ExactParts;
  wireParts?: ExactParts;
};

/** How many expressions the delayed pass compiles before it reads the first. */
const LATE_BATCH = 20;

/** Extra sum and difference expressions per seed, whatever --count is: fewer can miss a lost note. */
const NOTE_CASES = 200;

function parseFlags(argv: string[]) {
  let count = 500;
  let seed = 1;
  let maxNodes = 80_000;
  let timeoutMs = 10_000;
  let jsonOut = "";
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "--count" && argv[i + 1]) count = Number(argv[++i]);
    else if (arg === "--seed" && argv[i + 1]) seed = Number(argv[++i]);
    else if (arg === "--max-nodes" && argv[i + 1]) maxNodes = Number(argv[++i]);
    else if (arg === "--timeout-ms" && argv[i + 1]) timeoutMs = Number(argv[++i]);
    else if (arg === "--json" && argv[i + 1]) jsonOut = argv[++i] ?? "";
  }
  return { count, seed, maxNodes, timeoutMs, jsonOut };
}

function summarizeReport(report: ReturnType<typeof engineReport>): Reading & { singular?: string } {
  if (report.unverified) return { status: "unverified", exact: "—" };
  const exact = reportText(report).replace(/\u200b/g, "");
  const parts = report.parts;
  if (report.singular !== null) return { status: "singular", exact, singular: report.singular, ...(parts ? { parts } : {}) };
  return { status: "certified", exact, ...(parts ? { parts } : {}) };
}

/** The page's reading of a node, then the worker's: packed now, unpacked in a fresh circuit. */
function readBoth(node: Node, maxNodes: number, timeoutMs: number) {
  const directRep = engineReport(node, {}, { maxNodes, deadline: performance.now() + timeoutMs });
  const direct = summarizeReport(directRep);
  const packed = packCircuit(node);
  const wireRep = isolateCircuit(() => {
    const unpacked = unpackCircuit(packed.tokens, packed.root);
    return engineReport(unpacked, {}, { maxNodes, deadline: performance.now() + timeoutMs });
  });
  return { directRep, wireRep, direct, wire: summarizeReport(wireRep) };
}

const { count, seed, maxNodes, timeoutMs, jsonOut } = parseFlags(process.argv.slice(2));

// The key-check tripwire is on for fuzz and off for production. An explicit
// EML_KEY_CHECK=0 leaves it off.
if (process.env.EML_KEY_CHECK === undefined) process.env.EML_KEY_CHECK = "1";
syncKeyCheck();
const keyHits: { fixtureId: string; source: string; observed: string }[] = [];

function noteKeyHit(fixtureId: string, source: string, observed: string): void {
  if (keyHits.some((hit) => hit.fixtureId === fixtureId)) return;
  keyHits.push({ fixtureId, source, observed });
  console.error(`KEY CHECK ${fixtureId} ${source}: ${observed}`);
}

/** Compile each expression and read it at once. */
function readImmediate(cases: readonly { category: string; source: string }[], prefix: string): FuzzRow[] {
  return cases.map((item, i): FuzzRow => {
    const fixtureId = `${prefix}-${i}`;
    try {
      const { directRep, wireRep, direct, wire } = readBoth(compileExpression(item.source, {}), maxNodes, timeoutMs);
      // A refusal on one route and a value on the other is not a disagreement of value: the
      // value is checked on its own (the oracle reads the wire's value too). Two answers that
      // differ, or any other status split, are.
      const refusalSplit = (direct.status === "unverified") !== (wire.status === "unverified");
      const answered = (status: string): boolean => status === "certified" || status === "singular";
      const refusalOnly = refusalSplit && (answered(direct.status) || answered(wire.status));
      const mismatch = !refusalOnly && (direct.status !== wire.status || direct.exact !== wire.exact);
      const wireFinite = wire.status === "certified" && wireRep.value.re.isFinite() && wireRep.value.im.isFinite();
      return {
        category: item.category,
        source: item.source,
        status: direct.status as FuzzRow["status"],
        exact: direct.exact,
        ...(direct.parts ? { parts: direct.parts } : {}),
        ...(direct.status === "certified" && directRep.wide
          ? { re: directRep.wide.re, im: directRep.wide.im }
          : direct.status === "certified" && directRep.value.re.isFinite() && directRep.value.im.isFinite()
            ? { re: directRep.value.re.toSignificantDigits(30).toString(), im: directRep.value.im.toSignificantDigits(30).toString() }
            : {}),
        ...(directRep.singular ? { singular: directRep.singular } : {}),
        ...(refusalOnly
          ? {
              refusalDiff: (direct.status === "unverified" ? "direct" : "wire") as "direct" | "wire",
              wireStatus: wire.status,
              wireExact: wire.exact,
              ...(wireRep.wide
                ? { wireRe: wireRep.wide.re, wireIm: wireRep.wide.im }
                : wireFinite
                  ? { wireRe: wireRep.value.re.toSignificantDigits(30).toString(), wireIm: wireRep.value.im.toSignificantDigits(30).toString() }
                  : {}),
              ...(wire.parts ? { wireParts: wire.parts } : {}),
            }
          : {}),
        ...(mismatch ? { wireStatus: wire.status, wireExact: wire.exact, wireMismatch: true, ...(wire.parts ? { wireParts: wire.parts } : {}) } : {}),
      };
    } catch (err) {
      if (err instanceof KeyCheckTripwire) noteKeyHit(fixtureId, item.source, err.message);
      return { category: item.category, source: item.source, status: "error" };
    }
  });
}

/**
 * Compile a batch, then read each, and mark the rows whose reading changed.
 * `after` is compiled once the batch is, so that its last expression is delayed too.
 */
function readDelayed(rows: FuzzRow[], prefix: string, after?: string): void {
  for (let at = 0; at < rows.length; at += LATE_BATCH) {
    const batch = rows.slice(at, at + LATE_BATCH).map((row) => {
      try {
        return compileExpression(row.source, {});
      } catch {
        return null;
      }
    });
    if (after !== undefined) compileExpression(after, {});
    batch.forEach((node, k) => {
      const row = rows[at + k];
      // An expression that failed in the immediate pass is already counted there.
      if (!row || row.status === "error") return;
      let late: ReturnType<typeof readBoth> | null = null;
      try {
        if (node) late = readBoth(node, maxNodes, timeoutMs);
      } catch (err) {
        if (err instanceof KeyCheckTripwire) noteKeyHit(`${prefix}-${at + k}`, row.source, err.message);
        late = null;
      }
      const wireReading: Reading = {
        status: row.wireMismatch || row.refusalDiff ? (row.wireStatus ?? row.status) : row.status,
        exact: row.wireMismatch || row.refusalDiff ? row.wireExact : row.exact,
        parts: row.wireMismatch || row.refusalDiff ? row.wireParts : row.parts,
      };
      const same =
        late !== null &&
        readingsAgree({ status: row.status, exact: row.exact, parts: row.parts }, late.direct) &&
        readingsAgree(wireReading, late.wire);
      if (same) return;
      row.lateMismatch = true;
      row.lateStatus = late?.direct.status ?? "error";
      row.lateExact = late?.direct.exact;
      row.lateWireStatus = late?.wire.status ?? "error";
      row.lateWireExact = late?.wire.exact;
    });
  }
}

const t0 = performance.now();

const rows = readImmediate(generateFuzzCases(count, seed), "fuzz");
readDelayed(rows, "fuzz");

// Run last, so that the engine state behind the rows above is what it is without these.
const noteStart = performance.now();
const noteRows = readImmediate(generateSumNoteCases(NOTE_CASES, seed), "note");
readDelayed(noteRows, "note", "1");
const noteMs = Math.round(performance.now() - noteStart);

const tally = (status: FuzzRow["status"]) => rows.filter((r) => r.status === status).length;
const certified = tally("certified");
const unverified = tally("unverified");
const singular = tally("singular");
const errors = tally("error");
const wireMismatches = rows.filter((r) => r.wireMismatch).length;
const refusalDiffs = rows.filter((r) => r.refusalDiff).length;
const lateMismatches = rows.filter((r) => r.lateMismatch).length;
const noteErrors = noteRows.filter((r) => r.status === "error").length;
const noteWireMismatches = noteRows.filter((r) => r.wireMismatch).length;
const noteLateMismatches = noteRows.filter((r) => r.lateMismatch).length;

const elapsedMs = Math.round(performance.now() - t0);
console.log(
  `fuzz seed=${seed} count=${rows.length} (${elapsedMs}ms): certified=${certified} unverified=${unverified} singular=${singular} errors=${errors} wireMismatches=${wireMismatches} refusalDiffs=${refusalDiffs} lateMismatches=${lateMismatches}`,
);
console.log(
  `sum notes count=${noteRows.length} (${noteMs}ms): errors=${noteErrors} wireMismatches=${noteWireMismatches} lateMismatches=${noteLateMismatches}`,
);

const everyRow = [...rows, ...noteRows];

for (const row of everyRow.filter((r) => r.wireMismatch)) {
  console.error(`WIRE MISMATCH ${row.source}: direct=${row.status}(${row.exact}) wire=${row.wireStatus}(${row.wireExact})`);
}

for (const row of everyRow.filter((r) => r.refusalDiff)) {
  console.error(`REFUSAL DIFF (not a failure; the oracle checks the certified value, if any) ${row.source}: direct=${row.status}(${row.exact}) wire=${row.wireStatus}(${row.wireExact})`);
}

for (const row of everyRow.filter((r) => r.lateMismatch)) {
  console.error(
    `LATE MISMATCH ${row.source}: immediate=${row.status}(${row.exact}) delayed=${row.lateStatus}(${row.lateExact}) delayedWire=${row.lateWireStatus}(${row.lateWireExact})`,
  );
}

function forOracle(row: FuzzRow): FuzzRow {
  // The page refused and the worker certified: the oracle checks the worker's value.
  const copy: FuzzRow =
    row.refusalDiff === "direct" && row.wireRe !== undefined && row.wireIm !== undefined
      ? { ...row, status: "certified", exact: row.wireExact, re: row.wireRe, im: row.wireIm }
      : { ...row };
  delete copy.parts;
  delete copy.wireParts;
  delete copy.wireRe;
  delete copy.wireIm;
  return copy;
}

if (jsonOut) {
  const noteFailures = noteRows.filter((r) => r.wireMismatch || r.lateMismatch).map(forOracle);
  writeFileSync(
    jsonOut,
    `${JSON.stringify({ seed, count: rows.length, elapsedMs, certified, unverified, singular, errors, wireMismatches, refusalDiffs, lateMismatches, noteCount: noteRows.length, noteErrors, noteWireMismatches, noteLateMismatches, noteFailures, rows: rows.map(forOracle) }, null, 2)}\n`,
    "utf8",
  );
}

const keyFiled = JSON.parse(
  readFileSync(joinKeyFiled(), "utf8"),
) as { measuredOn: string; fuzz: { fixtureId: string }[] };
let listed = keyFiled.fuzz.map((row) => row.fixtureId);
if (keyFiled.measuredOn !== FILED_ON) {
  console.error(`FAIL key check filed list names a different main ${keyFiled.measuredOn}`);
  process.exit(2);
}
const keyMutant = process.env.EML_KEY_FILED_MUTANT;
if (keyMutant === "unlisted") {
  noteKeyHit("key-unlisted-plant", "1", "planted unlisted KeyCheckTripwire");
  console.error("KEY MUTANT unlisted planted key-unlisted-plant");
} else if (keyMutant === "stale") {
  listed = [...listed, "key-stale-plant"];
  console.error("KEY MUTANT stale listed key-stale-plant which did not trip");
} else if (keyMutant) {
  console.error(`FAIL key check unknown mutant ${keyMutant}`);
  process.exit(2);
}
const gap = filedGap(
  keyHits.map((hit) => hit.fixtureId),
  listed,
);
for (const id of gap.unlisted) console.error(`FAIL key check unlisted ${id}`);
for (const id of gap.stale) console.error(`FAIL key check stale ${id}`);
process.exit(gap.unlisted.length > 0 || gap.stale.length > 0 || everyRow.some((r) => r.wireMismatch || r.lateMismatch) ? 1 : 0);

function joinKeyFiled(): string {
  return `${dirname(fileURLToPath(import.meta.url))}/fixtures/key-check-filed.json`;
}
