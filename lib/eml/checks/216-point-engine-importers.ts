import { readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import ts from "typescript";
import { repoRoot } from "./_helpers";
import type { CheckModule } from "./_types";

/**
 * The point engine (lib/eml/exact.ts) is not shipped and is being removed. These
 * two lists name every file still tied to it. They only shrink: a new file fails,
 * and so does an entry that no longer applies.
 */

/** Files that import lib/eml/exact.ts in any form, types included. */
const IMPORTS_EXACT: readonly string[] = [
  "lib/eml/check-certify.ts",
  "lib/eml/check-properties.ts",
  "lib/eml/checks/01-core-and-format.ts",
  "lib/eml/checks/02-golf-and-programs.ts",
  "lib/eml/checks/03-exact-cancellation.ts",
  "lib/eml/checks/04-singularities-and-history.ts",
  "lib/eml/checks/05-fuzz-and-isolation.ts",
  "lib/eml/checks/07-float-bounds-and-series.ts",
  "lib/eml/checks/08-underflow-and-tiny-cancel.ts",
  "lib/eml/checks/09-infinities-and-review.ts",
  "lib/eml/checks/10-release-and-repeatability.ts",
  "lib/eml/checks/100-ball-enclosure.ts",
  "lib/eml/checks/101-limitations-retest.ts",
  "lib/eml/checks/103-exact-rationals.ts",
  "lib/eml/checks/104-binary-representation.ts",
  "lib/eml/checks/107-bug-hunt-regressions.ts",
  "lib/eml/checks/108-silent-certify-and-branch-cut.ts",
  "lib/eml/checks/109-rebuild-flags-and-479-cap.ts",
  "lib/eml/checks/11-audit-regressions.ts",
  "lib/eml/checks/110-huge-sums-and-part-accuracy.ts",
  "lib/eml/checks/111-constant-words.ts",
  "lib/eml/checks/112-lean-record-coverage.ts",
  "lib/eml/checks/113-budget-never-certifies.ts",
  "lib/eml/checks/114-lean-cert-coverage.ts",
  "lib/eml/checks/116-huge-int-products.ts",
  "lib/eml/checks/117-signed-zero-products.ts",
  "lib/eml/checks/118-x-minus-one-square.ts",
  "lib/eml/checks/119-signed-zero-probes.ts",
  "lib/eml/checks/130-arcosh-negative-real.ts",
  "lib/eml/checks/132-pure-word-snap-infinity.ts",
  "lib/eml/checks/134-wire-acos-zero.ts",
  "lib/eml/checks/141-signed-zero-blockers.ts",
  "lib/eml/checks/150-x-minus-one-exact.ts",
  "lib/eml/checks/160-tan-near-pole.ts",
  "lib/eml/checks/164-tan-real-near-pole.ts",
  "lib/eml/checks/181-ball-engine-rows.ts",
  "lib/eml/checks/182-lead-shortcut-fold.ts",
  "lib/eml/checks/183-arcsin-tiny-series-bound.ts",
  "lib/eml/checks/186-lifted-exp-raise.ts",
  "lib/eml/checks/190-lost-square-log-digits.ts",
  "lib/eml/checks/191-second-order-deeper-term.ts",
  "lib/eml/checks/192-tiny-set-bound.ts",
  "lib/eml/checks/193-needless-refusals.ts",
  "lib/eml/checks/195-asin-cosh-imag-drop.ts",
  "lib/eml/checks/196-trailing-digit-cert.ts",
  "lib/eml/checks/199-timeouts-and-signed-zero.ts",
  "lib/eml/checks/201-wire-sum-notes.ts",
  "lib/eml/checks/99-followups-and-recognitions.ts",
  "lib/eml/checks/_helpers.ts",
  "lib/eml/golf-value.ts",
  "scripts/eml-golf-slow.ts",
  "scripts/eml-rebuild.ts",
  "scripts/fresh-exact.ts",
  "scripts/wire-diagnostic-detailed.ts",
  "scripts/wire-diagnostic.ts",
  "tools/ball-measure/measure.ts",
  "tools/fuzz/fuzz.ts",
];

/** Files that select the point engine: a "point" literal beside an import of packed-eval. */
const PASSES_POINT: readonly string[] = [
  "lib/eml/checks/117-signed-zero-products.ts",
  "lib/eml/checks/119-signed-zero-probes.ts",
  "lib/eml/checks/130-arcosh-negative-real.ts",
  "lib/eml/checks/132-pure-word-snap-infinity.ts",
  "lib/eml/checks/134-wire-acos-zero.ts",
  "lib/eml/checks/141-signed-zero-blockers.ts",
  "lib/eml/checks/160-tan-near-pole.ts",
  "lib/eml/checks/164-tan-real-near-pole.ts",
  "lib/eml/checks/181-ball-engine-rows.ts",
  "lib/eml/checks/190-lost-square-log-digits.ts",
  "lib/eml/checks/191-second-order-deeper-term.ts",
  "lib/eml/checks/193-needless-refusals.ts",
  "lib/eml/checks/195-asin-cosh-imag-drop.ts",
  "lib/eml/checks/196-trailing-digit-cert.ts",
  "lib/eml/checks/199-timeouts-and-signed-zero.ts",
];

const SKIP_DIRS = new Set(["node_modules", "out", "build", "coverage"]);

function sourceFiles(dir: string, out: string[] = []): string[] {
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    if (entry.isDirectory()) {
      if (!entry.name.startsWith(".") && !SKIP_DIRS.has(entry.name)) sourceFiles(path.join(dir, entry.name), out);
    } else if (/\.[cm]?[jt]sx?$/.test(entry.name)) {
      out.push(path.join(dir, entry.name));
    }
  }
  return out;
}

/** The repository path a specifier names, without extension; null for a package. */
function target(file: string, specifier: string): string | null {
  let full: string;
  if (specifier.startsWith("@/")) full = path.join(repoRoot, specifier.slice(2));
  else if (specifier.startsWith(".")) full = path.resolve(path.dirname(file), specifier);
  else return null;
  return path.relative(repoRoot, full).replace(/\\/g, "/").replace(/\.[cm]?[jt]sx?$/, "");
}

function scan(file: string, text: string): { importsExact: boolean; passesPoint: boolean } {
  const info = ts.preProcessFile(text, true, true);
  const targets = info.importedFiles.map((ref) => target(file, ref.fileName));
  let literal = false;
  if (targets.includes("lib/eml/packed-eval")) {
    const visit = (node: ts.Node): void => {
      if (ts.isStringLiteralLike(node) && node.text === "point") literal = true;
      else ts.forEachChild(node, visit);
    };
    visit(ts.createSourceFile(file, text, ts.ScriptTarget.Latest, false));
  }
  return { importsExact: targets.includes("lib/eml/exact"), passesPoint: literal };
}

const checkModule: CheckModule = {
  id: 216,
  weight: 1500,
  run(ctx) {
    const importsExact: string[] = [];
    const passesPoint: string[] = [];
    for (const file of sourceFiles(repoRoot)) {
      const name = path.relative(repoRoot, file).replace(/\\/g, "/");
      const found = scan(file, readFileSync(file, "utf8"));
      if (found.importsExact) importsExact.push(name);
      if (found.passesPoint) passesPoint.push(name);
    }
    for (const [what, found, allowed] of [
      ["imports lib/eml/exact.ts", importsExact, IMPORTS_EXACT],
      ['passes the "point" engine', passesPoint, PASSES_POINT],
    ] as const) {
      for (const name of found) {
        if (!allowed.includes(name)) ctx.fail(`FAIL check 216 ${name} ${what}; use the ball engine and lib/eml/report.ts`);
      }
      for (const name of allowed) {
        if (!found.includes(name)) ctx.fail(`FAIL check 216 stale entry: ${name} no longer ${what}; remove it from the list`);
      }
    }
  },
};

export default checkModule;
