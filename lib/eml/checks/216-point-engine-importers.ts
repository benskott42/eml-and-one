import { existsSync, readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import ts from "typescript";
import { repoRoot } from "./_helpers";
import type { CheckModule } from "./_types";

/**
 * Guard ensuring the retired legacy point engine (`lib/eml/exact.ts`) does not
 * return and no file imports it or passes `"point"` alongside `packed-eval.ts`.
 */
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

function scan(file: string, text: string): { importsExact: boolean; importsExactBall: boolean; passesPoint: boolean } {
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
  return {
    importsExact: targets.includes("lib/eml/exact"),
    importsExactBall: targets.includes("lib/eml/exact-ball"),
    passesPoint: literal,
  };
}

const checkModule: CheckModule = {
  id: 216,
  weight: 1500,
  run(ctx) {
    if (existsSync(path.join(repoRoot, "lib/eml/exact.ts"))) {
      ctx.fail("FAIL check 216 lib/eml/exact.ts still exists; the legacy point engine is retired");
    }
    if (existsSync(path.join(repoRoot, "lib/eml/exact-ball.ts"))) {
      ctx.fail("FAIL check 216 lib/eml/exact-ball.ts still exists; the legacy exact-ball helper is retired");
    }
    for (const file of sourceFiles(repoRoot)) {
      const name = path.relative(repoRoot, file).replace(/\\/g, "/");
      const found = scan(file, readFileSync(file, "utf8"));
      if (found.importsExact) ctx.fail(`FAIL check 216 ${name} imports lib/eml/exact.ts; use the ball engine and lib/eml/report.ts`);
      if (found.importsExactBall) ctx.fail(`FAIL check 216 ${name} imports lib/eml/exact-ball.ts; use lib/eml/ball-engine.ts`);
      if (found.passesPoint) ctx.fail(`FAIL check 216 ${name} passes the "point" engine; use the ball engine`);
    }
  },
};

export default checkModule;
