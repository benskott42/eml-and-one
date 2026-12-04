/**
 * EML engine fuzzer: evaluates deterministic random expression sets both
 * in-process and through the worker wire (packCircuit -> unpackCircuit),
 * checking wire parity and recording certified/refused/singular counts.
 *
 * A second, delayed pass compiles LATE_BATCH expressions before reading any of
 * them: a result must not depend on what was compiled after it. The immediate
 * pass cannot see that, and it once certified (1/0)−(π/3+3π/2) as −∞i.
 *
 * Usage:
 *   npx tsx tools/fuzz/fuzz.ts [--count 500] [--seed 1] [--max-nodes 80000] [--json out.json]
 */
import { writeFileSync } from "node:fs";
import { reportText } from "../../lib/eml/exact";
import { isolateCircuit } from "../../lib/eml/node";
import { engineReport } from "../../lib/eml/packed-eval";
import type { Node } from "../../lib/eml/node";
import { compileExpression } from "../../lib/eml/parse";
import { packCircuit, unpackCircuit } from "../../lib/eml/wire";
import { generateFuzzCases } from "./generate";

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
  lateStatus?: string;
  lateExact?: string;
  lateWireStatus?: string;
  lateWireExact?: string;
  lateMismatch?: boolean;
};

/** How many expressions the delayed pass compiles before it reads the first. */
const LATE_BATCH = 20;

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

function summarizeReport(report: ReturnType<typeof engineReport>) {
  if (report.unverified) return { status: "unverified" as const, exact: "—" };
  const exact = reportText(report).replace(/\u200b/g, "");
  if (report.singular !== null) return { status: "singular" as const, exact, singular: report.singular };
  return { status: "certified" as const, exact };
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
  return { directRep, direct, wire: summarizeReport(wireRep) };
}

const { count, seed, maxNodes, timeoutMs, jsonOut } = parseFlags(process.argv.slice(2));
const cases = generateFuzzCases(count, seed);
const rows: FuzzRow[] = [];

let certified = 0;
let unverified = 0;
let singular = 0;
let errors = 0;
let wireMismatches = 0;

const t0 = performance.now();

for (const item of cases) {
  try {
    const { directRep, direct, wire } = readBoth(compileExpression(item.source, {}), maxNodes, timeoutMs);

    const mismatch = direct.status !== wire.status || direct.exact !== wire.exact;
    if (mismatch) wireMismatches += 1;

    if (direct.status === "certified") certified += 1;
    else if (direct.status === "unverified") unverified += 1;
    else singular += 1;

    rows.push({
      category: item.category,
      source: item.source,
      status: direct.status,
      exact: direct.exact,
      ...(direct.status === "certified" && directRep.value.re.isFinite() && directRep.value.im.isFinite()
        ? { re: directRep.value.re.toSignificantDigits(30).toString(), im: directRep.value.im.toSignificantDigits(30).toString() }
        : {}),
      ...(directRep.singular ? { singular: directRep.singular } : {}),
      ...(mismatch ? { wireStatus: wire.status, wireExact: wire.exact, wireMismatch: true } : {}),
    });
  } catch {
    errors += 1;
    rows.push({ category: item.category, source: item.source, status: "error" });
  }
}

let lateMismatches = 0;
for (let at = 0; at < cases.length; at += LATE_BATCH) {
  const batch = cases.slice(at, at + LATE_BATCH).map((item) => {
    try {
      return compileExpression(item.source, {});
    } catch {
      return null;
    }
  });
  batch.forEach((node, k) => {
    const row = rows[at + k];
    // An expression that failed in the immediate pass is already counted there.
    if (!row || row.status === "error") return;
    let late: ReturnType<typeof readBoth> | null = null;
    try {
      if (node) late = readBoth(node, maxNodes, timeoutMs);
    } catch {
      late = null;
    }
    const wireStatus = row.wireMismatch ? row.wireStatus : row.status;
    const wireExact = row.wireMismatch ? row.wireExact : row.exact;
    const same =
      late !== null &&
      late.direct.status === row.status &&
      late.direct.exact === row.exact &&
      late.wire.status === wireStatus &&
      late.wire.exact === wireExact;
    if (same) return;
    lateMismatches += 1;
    row.lateMismatch = true;
    row.lateStatus = late?.direct.status ?? "error";
    row.lateExact = late?.direct.exact;
    row.lateWireStatus = late?.wire.status ?? "error";
    row.lateWireExact = late?.wire.exact;
  });
}

const elapsedMs = Math.round(performance.now() - t0);
console.log(
  `fuzz seed=${seed} count=${cases.length} (${elapsedMs}ms): certified=${certified} unverified=${unverified} singular=${singular} errors=${errors} wireMismatches=${wireMismatches} lateMismatches=${lateMismatches}`,
);

if (wireMismatches > 0) {
  for (const row of rows.filter((r) => r.wireMismatch)) {
    console.error(`WIRE MISMATCH ${row.source}: direct=${row.status}(${row.exact}) wire=${row.wireStatus}(${row.wireExact})`);
  }
}

for (const row of rows.filter((r) => r.lateMismatch)) {
  console.error(
    `LATE MISMATCH ${row.source}: immediate=${row.status}(${row.exact}) delayed=${row.lateStatus}(${row.lateExact}) delayedWire=${row.lateWireStatus}(${row.lateWireExact})`,
  );
}

if (jsonOut) {
  writeFileSync(
    jsonOut,
    `${JSON.stringify({ seed, count: cases.length, elapsedMs, certified, unverified, singular, errors, wireMismatches, lateMismatches, rows }, null, 2)}\n`,
    "utf8",
  );
}

process.exit(wireMismatches > 0 || lateMismatches > 0 ? 1 : 0);
