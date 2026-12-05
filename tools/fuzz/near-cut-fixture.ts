/**
 * Checked-in near-cut table (tools/fuzz/fixtures/near-cut-vectors.json).
 *
 * Each expression is certified with ballExactReport, maxNodes 80000 and a 30s
 * deadline, the screen path the table was measured on. A refusal is not a
 * certificate: an exact-on-cut row (side 0) may refuse, and so may any other
 * row. A digits or exact part has to agree with the table to 1e-6 relative,
 * which rejects a flipped sign of any component that large. A bound part
 * ("0 to N digits") claims only |part| < 10^(−N). The 0 stored on it is not
 * the value, and the truth has to lie inside the bound.
 *
 * A miss prints the id and the expression, then the process exits 1.
 *
 * Certified-count floors, measured on this table:
 * 169 when lib/eml/checks/217-ball-branch-candidate-keys.ts is absent
 * (engine at 6b8f131). 139 when that file is present (PR #195, 449ff00):
 * thirty rows that were certified become refusals. The floor is the one
 * for the tree under test. A certified count below it fails, so an engine
 * that refuses every row fails.
 *
 * A thrown timeout (FIXTURE_DEADLINE_MS) or a thrown node-cap hit (MAX_NODES)
 * is a refusal. Any other thrown error fails the row.
 */
import { existsSync, readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import Decimal from "decimal.js";
import { ballExactReport } from "../../lib/eml/ball-report";
import type { ExactPart } from "../../lib/eml/exact-parts";
import { compileExpression } from "../../lib/eml/parse";
import { FIXTURE_DEADLINE_MS, MAX_NODES, namedLimitRefusal } from "./near-cut-limit";

Decimal.set({ precision: 50 });

const REL = new Decimal("1e-6");
const TINY = new Decimal("1e-300");
/** 6b8f131, no checks/217-ball-branch-candidate-keys.ts. */
const FLOOR_MAIN = 169;
/** That file present: PR #195 head 449ff00. */
const FLOOR_WITH_195 = 139;
const PR195_MARKER = join(
  dirname(fileURLToPath(import.meta.url)),
  "../../lib/eml/checks/217-ball-branch-candidate-keys.ts",
);

type Row = {
  id: string;
  src: string;
  side: number;
  re: string;
  im: string;
};

function parsePart(raw: string): Decimal {
  return new Decimal(raw.replace(/\s*\(<1e-100\)\s*$/, "").trim());
}

/** A bound claims |part| < 10^(−n). A digits or exact part claims its point and its sign. */
function componentOk(part: ExactPart | undefined, got: Decimal, want: Decimal, scale: Decimal): boolean {
  if (!got.isFinite()) return false;
  if (part?.kind === "bound") return want.abs().lt(new Decimal(`1e-${part.n}`));
  if (got.sub(want).abs().div(scale).gt(REL)) return false;
  // A component this large is part of the value. Its sign is the cut's sign.
  if (want.abs().gt(scale.mul(REL)) && got.isNeg() !== want.isNeg()) return false;
  return true;
}

/** True when every certified part contains the 12-digit truth, sign included. */
function containsTruth(
  gotRe: Decimal,
  gotIm: Decimal,
  wantRe: Decimal,
  wantIm: Decimal,
  parts: { re: ExactPart; im: ExactPart } | undefined,
): boolean {
  const mag = wantRe.mul(wantRe).plus(wantIm.mul(wantIm)).sqrt();
  const scale = Decimal.max(mag, TINY);
  return componentOk(parts?.re, gotRe, wantRe, scale) && componentOk(parts?.im, gotIm, wantIm, scale);
}

const fixturePath = join(dirname(fileURLToPath(import.meta.url)), "fixtures", "near-cut-vectors.json");
const rows = JSON.parse(readFileSync(fixturePath, "utf8")) as Row[];

let refused = 0;
let certified = 0;
let onCut = 0;
const violations: string[] = [];

for (const row of rows) {
  if (row.side === 0) onCut += 1;
  let node: ReturnType<typeof compileExpression>;
  try {
    node = compileExpression(row.src, {});
  } catch (err) {
    const reason = err instanceof Error ? err.message : String(err);
    violations.push(`VIOLATION ${row.id} ${row.src}\n  compile: ${reason}`);
    continue;
  }
  let report: ReturnType<typeof ballExactReport>;
  try {
    report = ballExactReport(node, {}, { maxNodes: MAX_NODES, deadline: performance.now() + FIXTURE_DEADLINE_MS });
  } catch (err) {
    const limit = namedLimitRefusal(err);
    if (limit) {
      refused += 1;
      console.error(`REFUSED ${row.id} ${limit}`);
      continue;
    }
    const reason = err instanceof Error ? err.message : String(err);
    violations.push(`VIOLATION ${row.id} ${row.src}\n  error: ${reason}`);
    continue;
  }
  if (report.unverified) {
    refused += 1;
    continue;
  }
  certified += 1;
  const wantRe = parsePart(row.re);
  const wantIm = parsePart(row.im);
  if (
    !report.singular &&
    containsTruth(report.value.re, report.value.im, wantRe, wantIm, report.parts)
  ) {
    continue;
  }
  violations.push(
    `VIOLATION ${row.id} ${row.src}\n  certified: ${report.singular ? `singular:${report.singular} ` : ""}${report.text ?? ""} re=${report.value.re.toString()} im=${report.value.im.toString()}\n  truth: re=${row.re} im=${row.im}`,
  );
}

const floor = existsSync(PR195_MARKER) ? FLOOR_WITH_195 : FLOOR_MAIN;
if (certified < floor) {
  violations.push(`VIOLATION certified=${certified} below floor ${floor}`);
}
console.log(
  `near-cut fixture: rows=${rows.length} on-cut=${onCut} certified=${certified} floor=${floor} refused=${refused} violations=${violations.length}`,
);
for (const line of violations) console.log(line);
process.exit(violations.length > 0 ? 1 : 0);
