import path from "node:path";
import { build } from "esbuild";
import { repoRoot } from "./_helpers";
import type { CheckModule } from "./_types";

/**
 * The screen loads the exact engine (exact.ts and decimal.js) lazily: in
 * exact.worker, or through exactEngine.ts for the no-Worker fallback. A static
 * import of exact.ts from the float path put it in the main bundle again
 * (library.ts grew from 151 kB to 317 kB). Neither entry may reach it.
 */
const entries = ["lib/eml/library.ts", "lib/eml/node.ts", "components/calculator/entry.ts"];

const checkModule: CheckModule = {
  id: 133,
  weight: 1500,
  async run(ctx) {
    for (const entry of entries) {
      const result = await build({
        entryPoints: [path.join(repoRoot, entry)],
        bundle: true,
        write: false,
        metafile: true,
        platform: "browser",
        format: "esm",
        logLevel: "silent",
        absWorkingDir: repoRoot,
        tsconfig: path.join(repoRoot, "tsconfig.json"),
        external: ["react", "react-dom", "next"],
      });
      const inputs = Object.keys(result.metafile.inputs).map((name) => name.replace(/\\/g, "/"));
      const leaked = inputs.filter((name) => name.endsWith("lib/eml/exact.ts") || name.endsWith("lib/eml/exact-format.ts") || name.includes("decimal.js"));
      if (leaked.length) ctx.fail(`FAIL lazy exact: ${entry} bundles ${leaked.join(", ")}`);
    }
  },
};

export default checkModule;
