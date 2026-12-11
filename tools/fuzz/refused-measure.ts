/**
 * Measure which expressions of a JSONL corpus the typed exact route certifies.
 * Usage: tsx tools/fuzz/refused-measure.ts <rows.jsonl> <out.jsonl>
 * Each output line: {id, src, status: "certified" | "refused" | "error", text}.
 */
import { readFileSync, writeFileSync } from "node:fs";
import { compileSubmission } from "../../components/submitTurn";
import { ballExactReport } from "../../lib/eml/ball-report";
import { reportText } from "../../lib/eml/report";

const [rowsPath, outPath] = process.argv.slice(2);
const rows = readFileSync(rowsPath, "utf8").split("\n").filter(Boolean).map((l) => JSON.parse(l) as { id: string; src: string });
const out: string[] = [];
for (const row of rows) {
  let rec: Record<string, unknown>;
  try {
    const t0 = Date.now();
    const report = ballExactReport(compileSubmission(row.src, "2", "3", "4").node, {}, { maxNodes: 80_000 });
    rec = { ...row, status: report.unverified ? "refused" : "certified", text: report.unverified ? "reason=" + String((report as {ballReason?: string}).ballReason) : reportText(report).replace(/​/g, ""), ms: Date.now() - t0 };
  } catch (e) {
    rec = { ...row, status: "error", text: String((e as Error).message).slice(0, 80) };
  }
  out.push(JSON.stringify(rec));
}
writeFileSync(outPath, out.join("\n") + "\n");
