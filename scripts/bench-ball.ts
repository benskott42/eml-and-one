/**
 * Point-engine-free benchmark for the ball engine over the golden corpus.
 * Prints row count, compile + evaluation median, p95, max, total, and worst 10 rows.
 */
import { performance } from "node:perf_hooks";
import { ballExactReport } from "../lib/eml/ball-report";
import { getAllCorpus } from "../lib/eml/golden/corpus";
import { compileExpression } from "../lib/eml/parse";

const IN_PROCESS_BUDGET = 200_000;

function percentile(sorted: number[], p: number): number {
  if (sorted.length === 0) return 0;
  const idx = Math.min(sorted.length - 1, Math.floor((sorted.length - 1) * p));
  return sorted[idx] ?? 0;
}

function main(): void {
  const corpus = getAllCorpus();
  const rows: { source: string; compileMs: number; evalMs: number; totalMs: number }[] = [];

  for (const source of corpus) {
    const t0 = performance.now();
    const node = compileExpression(source, {});
    const t1 = performance.now();
    ballExactReport(node, {}, { maxNodes: IN_PROCESS_BUDGET });
    const t2 = performance.now();
    rows.push({
      source,
      compileMs: t1 - t0,
      evalMs: t2 - t1,
      totalMs: t2 - t0,
    });
  }

  const totals = rows.map((r) => r.totalMs).sort((a, b) => a - b);
  const evals = rows.map((r) => r.evalMs).sort((a, b) => a - b);
  const sumTotal = totals.reduce((a, b) => a + b, 0);
  const sumEval = evals.reduce((a, b) => a + b, 0);

  console.log(`ball-engine benchmark (${rows.length} golden rows)`);
  console.log(
    `total:  sum=${sumTotal.toFixed(1)}ms  median=${percentile(totals, 0.5).toFixed(2)}ms  p95=${percentile(totals, 0.95).toFixed(2)}ms  max=${(totals[totals.length - 1] ?? 0).toFixed(2)}ms`,
  );
  console.log(
    `eval:   sum=${sumEval.toFixed(1)}ms  median=${percentile(evals, 0.5).toFixed(2)}ms  p95=${percentile(evals, 0.95).toFixed(2)}ms  max=${(evals[evals.length - 1] ?? 0).toFixed(2)}ms`,
  );
  console.log("\nworst 10 rows:");
  const worst = [...rows].sort((a, b) => b.totalMs - a.totalMs).slice(0, 10);
  for (const row of worst) {
    console.log(
      `  ${row.totalMs.toFixed(1).padStart(7)}ms (eval ${row.evalMs.toFixed(1).padStart(6)}ms)  ${row.source}`,
    );
  }
}

main();
