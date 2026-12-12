/**
 * Shared 9-route + fresh-session sweep harness for comparing `--base` vs `--head`
 * worktrees. Spawns isolated worker subprocesses with each tree's `--tsconfig`
 * so `@/` path resolution and the precision registry stay strictly separate.
 *
 * Usage:
 *   node .../tsx/dist/cli.mjs --tsconfig <tree>/tsconfig.json tools/fuzz/routes.ts \
 *     --rows <file> --base <tree> --head <tree> [--oracle <script>] [--routes <csv>] [--max-nodes 80000]
 */
import { execFileSync, spawn } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

export const ALL_ROUTES = [
  "typed",
  "wire",
  "loaded",
  "loaded-wire",
  "keys",
  "keys-wire",
  "share-typed",
  "share-keys",
  "share-loaded",
  "fresh-session",
] as const;

export type RouteName = (typeof ALL_ROUTES)[number];

type Fields = { x: string; y: string; z: string };

type KeyAst =
  | { kind: "push"; text: string }
  | { kind: "load"; name: "x" | "y" | "z" }
  | { kind: "unary"; name: string; arg: KeyAst }
  | { kind: "binary"; name: string; left: KeyAst; right: KeyAst };

type NormalizedRow = {
  id: string;
  src: string;
  x: string;
  y: string;
  z: string;
  key?: KeyAst;
  truth?: unknown;
};

type WorkerResultRow = {
  id: string;
  r: Record<string, string>;
};

type EntryModule = typeof import("@/components/calculator/entry");
type ExactEngineModule = typeof import("@/components/calculator/exactEngine");
type OperandsModule = typeof import("@/components/calculator/operands");
type ShareUrlModule = typeof import("@/components/calculator/shareUrl");
type KeyTablesModule = typeof import("@/components/keyTables");
type SubmitTurnModule = typeof import("@/components/submitTurn");
type BallReportModule = typeof import("@/lib/eml/ball-report");
type ExportModule = typeof import("@/lib/eml/export");
type NodeModule = typeof import("@/lib/eml/node");
type PackedEvalModule = typeof import("@/lib/eml/packed-eval");
type ParseModule = typeof import("@/lib/eml/parse");
type PressesModule = typeof import("@/lib/eml/presses");
type ReportModule = typeof import("@/lib/eml/report");
type WireModule = typeof import("@/lib/eml/wire");

type Entry = import("@/components/calculator/entry").Entry;
type EmlNode = import("@/lib/eml/node").Node;
type ExactReport = import("@/lib/eml/report").ExactReport;

function printHelp(): void {
  console.log(`Usage:
  tsx --tsconfig <tree>/tsconfig.json tools/fuzz/routes.ts \\
    --rows <file> --base <tree> [--head <tree>] [options]

Options:
  --rows <file>         Input JSON or JSONL rows ([src, x, y] or { src/source/s, x?, y?, z?, key?, truth? })
  --base <tree>         Base worktree directory (or git ref)
  --head <tree>         Head worktree directory (or git ref; defaults to cwd)
  --routes <csv>        Comma-separated subset of routes (default: all 10)
                        Routes: ${ALL_ROUTES.join(", ")}
  --max-nodes <n>       Exact engine node budget (default: 80000)
  --oracle <script>     Oracle script to score base vs head (default: tools/fuzz/annex-g-oracle.py if present)
  --no-oracle           Skip running the oracle
  --out <file>          Write combined paired JSONL records to <file>
  --fail-on-new-wrong   Exit 1 if oracle reports new-wrong > 0
  --help, -h            Show this help and exit 0`);
}

function isKeyAstRecord(raw: unknown): raw is Record<string, unknown> {
  return typeof raw === "object" && raw !== null;
}

function normalizeKeyAst(raw: unknown): KeyAst | undefined {
  if (!isKeyAstRecord(raw)) return undefined;
  if (raw.kind === "push" && typeof raw.text === "string") {
    return { kind: "push", text: raw.text };
  }
  if (raw.kind === "load" && (raw.name === "x" || raw.name === "y" || raw.name === "z")) {
    return { kind: "load", name: raw.name };
  }
  if (raw.kind === "unary" && typeof raw.name === "string") {
    const arg = normalizeKeyAst(raw.arg);
    if (arg) return { kind: "unary", name: raw.name, arg };
  }
  if (raw.kind === "binary" && typeof raw.name === "string") {
    const left = normalizeKeyAst(raw.left);
    const right = normalizeKeyAst(raw.right);
    if (left && right) return { kind: "binary", name: raw.name, left, right };
  }
  // Support compact probe2.mts key shape: { p } / { v } / { u, a } / { b, l, r }
  if (typeof raw.p === "string") return { kind: "push", text: raw.p };
  if (raw.v === "x" || raw.v === "y" || raw.v === "z") return { kind: "load", name: raw.v };
  if (typeof raw.u === "string") {
    const arg = normalizeKeyAst(raw.a);
    if (arg) return { kind: "unary", name: raw.u, arg };
  }
  if (typeof raw.b === "string") {
    const left = normalizeKeyAst(raw.l);
    const right = normalizeKeyAst(raw.r);
    if (left && right) return { kind: "binary", name: raw.b, left, right };
  }
  return undefined;
}

const KEY_UNARY_MAP: Record<string, string> = {
  ln: "ln",
  log: "ln",
  exp: "exp",
  sqrt: "sqrt",
  sqr: "sqr",
  sq: "sqr",
  inv: "inv",
  sin: "sin",
  cos: "cos",
  tan: "tan",
  sinh: "sinh",
  cosh: "cosh",
  tanh: "tanh",
  arcsin: "arcsin",
  asin: "arcsin",
  arccos: "arccos",
  acos: "arccos",
  arctan: "arctan",
  atan: "arctan",
  arsinh: "arsinh",
  asinh: "arsinh",
  arcosh: "arcosh",
  acosh: "arcosh",
  artanh: "artanh",
  atanh: "artanh",
  sigma: "sigma",
  sigmoid: "sigma",
};

const KEY_BINARY_FUNCS = new Set(["pow", "avg", "hypot", "log"]);

function tokenizeKeyExpr(source: string): string[] {
  const s = source
    .replace(/\u200b/g, "")
    .replace(/π/g, " pi ")
    .replace(/×/g, "*")
    .replace(/÷/g, "/")
    .replace(/−/g, "-")
    .replace(/√/g, "sqrt")
    .replace(/\*\*/g, "^");
  const toks: string[] = [];
  let i = 0;
  while (i < s.length) {
    const ch = s[i];
    if (/\s/.test(ch)) {
      i += 1;
      continue;
    }
    if (/[0-9.]/.test(ch)) {
      const start = i;
      i += 1;
      while (i < s.length && /[0-9.]/.test(s[i])) i += 1;
      if ((s[i] === "e" || s[i] === "E") && !/[A-Za-z]/.test(s[i + 1] ?? "")) {
        i += 1;
        if (s[i] === "+" || s[i] === "-") i += 1;
        while (i < s.length && /[0-9]/.test(s[i])) i += 1;
      }
      toks.push(s.slice(start, i));
      continue;
    }
    if (/[A-Za-z]/.test(ch)) {
      const start = i;
      i += 1;
      while (i < s.length && /[A-Za-z0-9]/.test(s[i])) i += 1;
      toks.push(s.slice(start, i));
      continue;
    }
    if ("+-*/^(),".includes(ch)) {
      toks.push(ch);
      i += 1;
      continue;
    }
    throw new Error(`Unsupported character "${ch}" in key expression`);
  }
  return toks;
}

function parseKeyExpr(source: string): KeyAst {
  const toks = tokenizeKeyExpr(source);
  let p = 0;
  const peek = (): string | undefined => toks[p];

  const isImplicitAtom = (tok: string | undefined): boolean => {
    if (!tok) return false;
    return /^[0-9.]/.test(tok) || /^[A-Za-z]/.test(tok) || tok === "(";
  };

  const expr = (): KeyAst => {
    let left = term();
    while (peek() === "+" || peek() === "-") {
      const op = toks[p++];
      left = { kind: "binary", name: op === "+" ? "add" : "sub", left, right: term() };
    }
    return left;
  };

  const term = (): KeyAst => {
    let left = unary();
    while (p < toks.length) {
      const t = peek();
      if (t === "*" || t === "/") {
        p += 1;
        left = { kind: "binary", name: t === "*" ? "mul" : "div", left, right: unary() };
      } else if (isImplicitAtom(t)) {
        left = { kind: "binary", name: "mul", left, right: unary() };
      } else {
        break;
      }
    }
    return left;
  };

  const unary = (): KeyAst => {
    if (peek() === "-") {
      p += 1;
      const arg = unary();
      if (arg.kind === "push" && /^[0-9.]/.test(arg.text)) {
        return { kind: "push", text: `-${arg.text}` };
      }
      if (arg.kind === "push" && (arg.text === "inf" || arg.text === "infinity")) {
        return { kind: "push", text: "-inf" };
      }
      return { kind: "unary", name: "minus", arg };
    }
    if (peek() === "+") {
      p += 1;
      return unary();
    }
    return pow();
  };

  const pow = (): KeyAst => {
    const base = atom();
    if (peek() === "^") {
      p += 1;
      return { kind: "binary", name: "pow", left: base, right: unary() };
    }
    return base;
  };

  const atom = (): KeyAst => {
    const t = toks[p++];
    if (t === undefined) throw new Error("Unexpected end of expression");
    if (t === "(") {
      const inner = expr();
      if (toks[p++] !== ")") throw new Error("Missing closing ')'");
      return inner;
    }
    if (/^[0-9.]/.test(t)) return { kind: "push", text: t };
    const low = t.toLowerCase();
    if (peek() === "(") {
      p += 1;
      const args: KeyAst[] = [expr()];
      while (peek() === ",") {
        p += 1;
        args.push(expr());
      }
      if (toks[p++] !== ")") throw new Error(`Missing closing ')' for ${t}`);
      if (args.length === 1) {
        const mapped = KEY_UNARY_MAP[low];
        if (!mapped) throw new Error(`Unsupported unary key "${t}"`);
        return { kind: "unary", name: mapped, arg: args[0]! };
      }
      if (args.length === 2 && KEY_BINARY_FUNCS.has(low)) {
        return { kind: "binary", name: low, left: args[0]!, right: args[1]! };
      }
      throw new Error(`Unsupported function call "${t}" with ${args.length} args`);
    }
    if (low === "x" || low === "y" || low === "z") return { kind: "load", name: low };
    if (low === "pi" || low === "e" || low === "i" || low === "inf" || low === "infinity") {
      return { kind: "push", text: low === "infinity" ? "inf" : low };
    }
    throw new Error(`Unknown token "${t}"`);
  };

  const ast = expr();
  if (p !== toks.length) throw new Error(`Trailing tokens: ${toks.slice(p).join(" ")}`);
  return ast;
}

function parseRowsFile(rowsPath: string): NormalizedRow[] {
  const raw = readFileSync(rowsPath, "utf8");
  const trimmed = raw.trimStart();
  let items: unknown[];
  if (trimmed.startsWith("[")) {
    const parsed: unknown = JSON.parse(raw);
    if (!Array.isArray(parsed)) throw new Error(`Expected JSON array in ${rowsPath}`);
    items = parsed;
  } else if (trimmed.startsWith("{")) {
    try {
      const parsed: unknown = JSON.parse(raw);
      if (isKeyAstRecord(parsed) && Array.isArray(parsed.rows)) {
        items = parsed.rows;
      } else {
        items = [parsed];
      }
    } catch {
      items = raw
        .split(/\r?\n/)
        .map((l) => l.trim())
        .filter(Boolean)
        .map((l) => JSON.parse(l) as unknown);
    }
  } else {
    items = raw
      .split(/\r?\n/)
      .map((l) => l.trim())
      .filter(Boolean)
      .map((l) => JSON.parse(l) as unknown);
  }

  return items.map((item, idx): NormalizedRow => {
    if (Array.isArray(item)) {
      const src = String(item[0] ?? "");
      const x = item[1] !== undefined && item[1] !== null ? String(item[1]) : "0";
      const y = item[2] !== undefined && item[2] !== null ? String(item[2]) : "0";
      const z = item[3] !== undefined && item[3] !== null ? String(item[3]) : "3";
      const truth = item.length > 4 ? item[4] : undefined;
      return { id: String(idx), src, x, y, z, ...(truth !== undefined ? { truth } : {}) };
    }
    if (isKeyAstRecord(item)) {
      const f = isKeyAstRecord(item.f) ? item.f : undefined;
      const srcRaw = item.src ?? item.source ?? item.s;
      if (typeof srcRaw !== "string") {
        throw new Error(`Row ${idx} missing src/source/s string`);
      }
      const x = String(item.x ?? f?.x ?? "0");
      const y = String(item.y ?? f?.y ?? "0");
      const z = String(item.z ?? f?.z ?? "3");
      const id = item.id !== undefined ? String(item.id) : String(idx);
      const key = normalizeKeyAst(item.key);
      return {
        id,
        src: srcRaw,
        x,
        y,
        z,
        ...(key ? { key } : {}),
        ...(item.truth !== undefined ? { truth: item.truth } : {}),
      };
    }
    throw new Error(`Row ${idx} has unsupported shape`);
  });
}

async function runWorker(args: {
  tree: string;
  rowsPath: string;
  outPath: string;
  routes: RouteName[];
  maxNodes: number;
}): Promise<void> {
  const imp = <T,>(rel: string): Promise<T> => import(pathToFileURL(path.join(args.tree, rel)).href) as Promise<T>;
  const [
    entryMod,
    exactEngineMod,
    operandsMod,
    shareUrlMod,
    keyTablesMod,
    submitTurnMod,
    ballReportMod,
    exportMod,
    nodeMod,
    packedEvalMod,
    parseMod,
    pressesMod,
    reportMod,
    wireMod,
    libraryMod,
  ] = await Promise.all([
    imp<EntryModule>("components/calculator/entry.ts"),
    imp<ExactEngineModule>("components/calculator/exactEngine.ts"),
    imp<OperandsModule>("components/calculator/operands.ts"),
    imp<ShareUrlModule>("components/calculator/shareUrl.ts"),
    imp<KeyTablesModule>("components/keyTables.ts"),
    imp<SubmitTurnModule>("components/submitTurn.ts"),
    imp<BallReportModule>("lib/eml/ball-report.ts"),
    imp<ExportModule>("lib/eml/export.ts"),
    imp<NodeModule>("lib/eml/node.ts"),
    imp<PackedEvalModule>("lib/eml/packed-eval.ts"),
    imp<ParseModule>("lib/eml/parse.ts"),
    imp<PressesModule>("lib/eml/presses.ts"),
    imp<ReportModule>("lib/eml/report.ts"),
    imp<WireModule>("lib/eml/wire.ts"),
    imp<{ signStamped?: (n: EmlNode) => boolean; seriesShortcutHeld?: (n: EmlNode) => boolean }>("lib/eml/library.ts"),
  ]);

  const { entry } = entryMod;
  const { screenReading } = exactEngineMod;
  const { pressBinary, pressUnary } = operandsMod;
  const { shareTarget } = shareUrlMod;
  const { readScalar } = keyTablesMod;
  const { compileSubmission } = submitTurnMod;
  const { ballExactReport } = ballReportMod;
  const { variableRpnFromNode } = exportMod;
  const { V, isolateCircuit, nodeFromRpn, resetPrecisionRegistryForTests } = nodeMod;
  const { reportUnpacked } = packedEvalMod;
  const { compileExpression } = parseMod;
  const { pressPreviewForNode } = pressesMod;
  const { exactPayload, reportText } = reportMod;
  const { packCircuit } = wireMod;
  // Older trees have no signStamped: every word is offered there.
  const signStamped = libraryMod.signStamped ?? ((): boolean => false);
  // Likewise a series shortcut: its dropped tail is in facts, not in the word (library seriesShortcutHeld).
  const seriesHeld = libraryMod.seriesShortcutHeld ?? ((): boolean => false);

  const engine = { ballExactReport, exactPayload };
  const routeSet = new Set<RouteName>(args.routes);
  const want = (r: RouteName): boolean => routeSet.has(r);

  const cert = (r: ExactReport): string => (r.unverified ? "refused" : reportText(r).replace(/\u200b/g, ""));
  const app = (n: EmlNode): string => cert(ballExactReport(n, {}, { maxNodes: args.maxNodes }));
  const wireOf = (n: EmlNode): string => {
    const packed = structuredClone(packCircuit(n));
    return cert(reportUnpacked(packed.tokens, packed.root, args.maxNodes).report);
  };
  const screen = (n: EmlNode): string => {
    const raw = screenReading(engine, n, "exact").replace(/\u200b/g, "");
    return raw === "unverified" ? "refused" : raw;
  };
  const copyWord = (n: EmlNode): string | null => {
    const preview = pressPreviewForNode(n);
    if (!preview || !preview.copyable) return null;
    return preview.full.replace(/0/g, "E");
  };
  const bindings = (word: string, f: Fields): Record<string, EmlNode> => {
    const out: Record<string, EmlNode> = {};
    for (const name of ["x", "y", "z"] as const) {
      if (word.includes(name)) out[name] = readScalar(f[name], name);
    }
    return out;
  };

  const wordCache = new Map<string, string | null>();
  const wordOf = (source: string): string | null => {
    if (wordCache.has(source)) return wordCache.get(source) ?? null;
    let w: string | null = null;
    try {
      // The app does not offer a word for a circuit whose zero sign is only a parser stamp.
      w = isolateCircuit(() => {
        const n = compileExpression(source, { x: V("x"), y: V("y"), z: V("z") });
        return signStamped(n) || seriesHeld(n) ? null : variableRpnFromNode(n, 100_000);
      });
    } catch {
      w = null;
    }
    if (wordCache.size > 400) wordCache.clear();
    wordCache.set(source, w);
    return w;
  };

  const loadedEntryForWord = (word: string, f: Fields): Entry => {
    const ft: Partial<Fields> = {};
    for (const name of ["x", "y", "z"] as const) {
      if (word.includes(name)) ft[name] = f[name];
    }
    return {
      ...entry(nodeFromRpn(word.split("")), word, "exact", {}, bindings(word, f)),
      source: { prog: word },
      fieldTexts: ft,
    };
  };

  const linkValue = (item: Entry, f: Fields): string => {
    const target = shareTarget(item, { x: f.x, y: f.y, z: f.z }, screen);
    if (!target) return "no-link";
    if (target.expr !== undefined) {
      return isolateCircuit(() => app(compileSubmission(target.expr!, target.xText, target.yText, target.zText).node));
    }
    const prog = target.prog ?? "";
    if (/[xyz]/.test(prog)) {
      const fl: Fields = { x: target.xText, y: target.yText, z: target.zText };
      return isolateCircuit(() => {
        const opened = entry(nodeFromRpn(prog.split("")), prog, "exact", {}, bindings(prog, fl));
        return app(opened.target ?? opened.node);
      });
    }
    return isolateCircuit(() => app(nodeFromRpn(prog.split(""))));
  };

  const buildKey = (st: KeyAst, f: Fields): Entry => {
    if (st.kind === "push") return entry(readScalar(st.text, "x"), st.text, "exact");
    if (st.kind === "load") {
      const item = entry(nodeFromRpn([st.name]), st.name, "exact", {}, { [st.name]: readScalar(f[st.name], st.name) });
      item.fieldTexts = { [st.name]: f[st.name] };
      return item;
    }
    if (st.kind === "unary") {
      const arg = buildKey(st.arg, f);
      const pressed = pressUnary(st.name, arg);
      const item = entry(pressed.node, st.name, "exact", arg.bound, arg.boundNodes, arg.skipAgreement, pressed.target);
      item.fieldTexts = arg.fieldTexts;
      return item;
    }
    const left = buildKey(st.left, f);
    const right = buildKey(st.right, f);
    const pressed = pressBinary(st.name, left, right);
    const item = entry(
      pressed.node,
      st.name,
      "exact",
      pressed.bound,
      pressed.boundNodes,
      pressed.skipAgreement,
      pressed.target,
    );
    item.fieldTexts = { ...left.fieldTexts, ...right.fieldTexts };
    return item;
  };

  const safe = (fn: () => string): string => {
    try {
      return fn();
    } catch (err: unknown) {
      const msg = err instanceof Error ? err.message : String(err);
      return `ERR:${msg.slice(0, 60)}`;
    }
  };

  const lines = readFileSync(args.rowsPath, "utf8").split(/\r?\n/).filter(Boolean);
  const outLines: string[] = [];

  for (const line of lines) {
    const row = JSON.parse(line) as NormalizedRow;
    const f: Fields = { x: row.x, y: row.y, z: row.z };
    const r: Record<string, string> = {};

    let typedItem: Entry | null = null;
    let typedNode: EmlNode | null = null;
    let typedErr: string | null = null;
    if (want("typed") || want("wire") || want("share-typed") || want("loaded") || want("fresh-session")) {
      try {
        isolateCircuit(() => {
          const sub = compileSubmission(row.src, f.x, f.y, f.z);
          typedNode = sub.node;
          const ft: Partial<Fields> = {};
          for (const name of ["x", "y", "z"] as const) {
            if (name in sub.numbers) ft[name] = f[name];
          }
          typedItem = {
            ...entry(sub.node, row.src, "exact"),
            bound: sub.numbers,
            source: { expr: row.src },
            fieldTexts: ft,
          };
        });
      } catch (err: unknown) {
        const msg = err instanceof Error ? err.message : String(err);
        typedErr = `ERR:${msg.slice(0, 60)}`;
      }
    }

    if (want("typed")) {
      r.typed = typedNode ? safe(() => app(typedNode!)) : (typedErr ?? "ERR:typed");
    }
    if (want("wire")) {
      r.wire = typedNode ? safe(() => wireOf(typedNode!)) : (typedErr ?? "ERR:typed");
    }
    if (want("share-typed")) {
      r["share-typed"] = typedItem ? safe(() => linkValue(typedItem!, f)) : (typedErr ?? "ERR:typed");
    }

    let word: string | null = null;
    if (want("loaded") || want("loaded-wire") || want("share-loaded") || want("fresh-session")) {
      word = wordOf(row.src);
      if (!word && typedNode) {
        try {
          word = copyWord(typedNode);
        } catch {
          word = null;
        }
      }
    }

    if (want("loaded") || want("loaded-wire") || want("share-loaded")) {
      if (!word) {
        if (want("loaded")) r.loaded = "no-word";
        if (want("loaded-wire")) r["loaded-wire"] = "no-word";
        if (want("share-loaded")) r["share-loaded"] = "no-word";
      } else {
        let loadedItem: Entry | null = null;
        let loadedNode: EmlNode | null = null;
        let loadedErr: string | null = null;
        try {
          isolateCircuit(() => {
            loadedItem = loadedEntryForWord(word!, f);
            loadedNode = loadedItem.target ?? loadedItem.node;
          });
        } catch (err: unknown) {
          const msg = err instanceof Error ? err.message : String(err);
          loadedErr = `ERR:${msg.slice(0, 60)}`;
        }
        if (want("loaded")) r.loaded = loadedNode ? safe(() => app(loadedNode!)) : (loadedErr ?? "ERR:loaded");
        if (want("loaded-wire")) {
          r["loaded-wire"] = loadedNode ? safe(() => wireOf(loadedNode!)) : (loadedErr ?? "ERR:loaded");
        }
        if (want("share-loaded")) {
          r["share-loaded"] = loadedItem ? safe(() => linkValue(loadedItem!, f)) : (loadedErr ?? "ERR:loaded");
        }
      }
    }

    let keyedItem: Entry | null = null;
    if (want("keys") || want("keys-wire") || want("share-keys") || (want("fresh-session") && !word)) {
      let keyedNode: EmlNode | null = null;
      let keyErr: string | null = null;
      try {
        const keyAst = row.key ?? parseKeyExpr(row.src);
        isolateCircuit(() => {
          keyedItem = buildKey(keyAst, f);
          keyedNode = keyedItem.target ?? keyedItem.node;
        });
      } catch (err: unknown) {
        const msg = err instanceof Error ? err.message : String(err);
        keyErr = `ERR:${msg.slice(0, 60)}`;
      }
      if (want("keys")) r.keys = keyedNode ? safe(() => app(keyedNode!)) : (keyErr ?? "ERR:key");
      if (want("keys-wire")) r["keys-wire"] = keyedNode ? safe(() => wireOf(keyedNode!)) : (keyErr ?? "ERR:key");
      if (want("share-keys")) r["share-keys"] = keyedItem ? safe(() => linkValue(keyedItem!, f)) : (keyErr ?? "ERR:key");
    }

    if (want("fresh-session")) {
      let freshWord = word;
      if (!freshWord && keyedItem) {
        try {
          freshWord = copyWord((keyedItem as Entry).node);
        } catch {
          freshWord = null;
        }
      }
      if (!freshWord) {
        r["fresh-session"] = "no-word";
      } else {
        r["fresh-session"] = safe(() => {
          if (typeof resetPrecisionRegistryForTests === "function") {
            resetPrecisionRegistryForTests();
          }
          return isolateCircuit(() => {
            const b = bindings(freshWord!, f);
            const item = entry(
              nodeFromRpn(freshWord!.split("")),
              freshWord!,
              "exact",
              {},
              Object.keys(b).length > 0 ? b : undefined,
            );
            return app(item.target ?? item.node);
          });
        });
      }
    }

    const outRow: WorkerResultRow = { id: row.id, r };
    outLines.push(JSON.stringify(outRow));
  }

  writeFileSync(args.outPath, `${outLines.join("\n")}\n`, "utf8");
}

function findTsxCli(searchRoots: string[]): string {
  for (const arg of process.execArgv) {
    const m = /[/\\]tsx[/\\]dist[/\\](?:preflight\.cjs|loader\.mjs)/.exec(arg);
    if (m) {
      const cleaned = arg.startsWith("file:///") ? fileURLToPath(arg) : arg;
      const candidate = path.join(path.dirname(cleaned), "cli.mjs");
      if (existsSync(candidate)) return candidate;
    }
  }
  for (const root of searchRoots) {
    let cur = path.resolve(root);
    for (let i = 0; i < 8; i += 1) {
      const candidate = path.join(cur, "node_modules", "tsx", "dist", "cli.mjs");
      if (existsSync(candidate)) return candidate;
      const parent = path.dirname(cur);
      if (parent === cur) break;
      cur = parent;
    }
  }
  throw new Error("Could not locate node_modules/tsx/dist/cli.mjs");
}

function resolveTreeOrRef(spec: string, tag: string): { path: string; cleanup?: () => void } {
  const resolved = path.resolve(spec);
  if (existsSync(resolved) && statSync(resolved).isDirectory()) {
    return { path: resolved };
  }
  const cwd = process.cwd();
  const commonDir = execFileSync("git", ["rev-parse", "--git-common-dir"], { cwd, encoding: "utf8" }).trim();
  const repoRoot = path.resolve(cwd, path.dirname(commonDir));
  const worktreesDir = path.join(repoRoot, ".claude", "worktrees");
  mkdirSync(worktreesDir, { recursive: true });
  const tmpTree = path.join(worktreesDir, `.routes-tmp-${process.pid}-${tag}`);
  execFileSync("git", ["worktree", "add", "--detach", tmpTree, spec], { cwd: repoRoot, stdio: "pipe" });
  return {
    path: tmpTree,
    cleanup: () => {
      try {
        execFileSync("git", ["worktree", "remove", "--force", tmpTree], { cwd: repoRoot, stdio: "pipe" });
      } catch {
        rmSync(tmpTree, { recursive: true, force: true });
      }
    },
  };
}

function spawnAsync(cmd: string, cmdArgs: string[]): Promise<{ code: number; stderr: string }> {
  return new Promise((resolve) => {
    const child = spawn(cmd, cmdArgs, { stdio: ["ignore", "inherit", "pipe"] });
    let stderr = "";
    child.stderr.on("data", (chunk: Buffer) => {
      stderr += chunk.toString("utf8");
    });
    child.on("close", (code) => {
      resolve({ code: code ?? 1, stderr });
    });
  });
}

function runOracle(oracleScript: string, combinedPath: string, failOnNewWrong: boolean): number {
  const ext = path.extname(oracleScript).toLowerCase();
  const args = [oracleScript, combinedPath, ...(failOnNewWrong ? ["--fail-on-new-wrong"] : [])];
  if (ext === ".py") {
    for (const py of ["python", "python3"]) {
      try {
        const res = spawnSyncHelper(py, args);
        return res;
      } catch (err: unknown) {
        const code = (err as { code?: string }).code;
        if (code === "ENOENT") continue;
        throw err;
      }
    }
    throw new Error("Could not find python or python3 to run oracle");
  }
  if (ext === ".ts" || ext === ".mts") {
    const tsxCli = findTsxCli([process.cwd(), path.dirname(oracleScript)]);
    return spawnSyncHelper(process.execPath, [tsxCli, ...args]);
  }
  return spawnSyncHelper(process.execPath, args);
}

function spawnSyncHelper(cmd: string, args: string[]): number {
  const child = execFileSync(cmd, args, { stdio: "inherit" });
  void child;
  return 0;
}

function runOracleSafely(oracleScript: string, combinedPath: string, failOnNewWrong: boolean): number {
  try {
    return runOracle(oracleScript, combinedPath, failOnNewWrong);
  } catch (err: unknown) {
    const status = (err as { status?: number }).status;
    if (typeof status === "number") return status;
    throw err;
  }
}

async function runCoordinator(argv: string[]): Promise<number> {
  let rowsFile = "";
  let baseSpec = "";
  let headSpec = "";
  let oracleFlag: string | null = null;
  let noOracle = false;
  let routesCsv = "";
  let maxNodes = 80_000;
  let outPath = "";
  let failOnNewWrong = false;

  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i]!;
    if (arg === "--help" || arg === "-h") {
      printHelp();
      return 0;
    }
    if (arg === "--rows" && argv[i + 1]) rowsFile = argv[++i]!;
    else if (arg === "--base" && argv[i + 1]) baseSpec = argv[++i]!;
    else if (arg === "--head" && argv[i + 1]) headSpec = argv[++i]!;
    else if (arg === "--oracle" && argv[i + 1]) oracleFlag = argv[++i]!;
    else if (arg === "--no-oracle") noOracle = true;
    else if (arg === "--routes" && argv[i + 1]) routesCsv = argv[++i]!;
    else if (arg === "--max-nodes" && argv[i + 1]) maxNodes = Number(argv[++i]!);
    else if (arg === "--out" && argv[i + 1]) outPath = argv[++i]!;
    else if (arg === "--fail-on-new-wrong") failOnNewWrong = true;
    else {
      console.error(`Unknown or incomplete option: ${arg}`);
      return 2;
    }
  }

  if (!rowsFile || !baseSpec) {
    console.error("Missing required --rows or --base argument. Run with --help for usage.");
    return 2;
  }
  if (!headSpec) headSpec = process.cwd();
  if (!Number.isFinite(maxNodes) || maxNodes <= 0) {
    console.error(`Invalid --max-nodes value: ${maxNodes}`);
    return 2;
  }

  const routes: RouteName[] = routesCsv
    ? routesCsv
        .split(",")
        .map((s) => s.trim())
        .filter(Boolean)
        .map((s) => {
          if (!(ALL_ROUTES as readonly string[]).includes(s)) {
            throw new Error(`Unknown route "${s}". Valid routes: ${ALL_ROUTES.join(", ")}`);
          }
          return s as RouteName;
        })
    : [...ALL_ROUTES];

  const selfPath = fileURLToPath(import.meta.url);
  const defaultOracle = path.join(path.dirname(selfPath), "annex-g-oracle.py");
  const oracleScript =
    noOracle || oracleFlag === "none"
      ? null
      : oracleFlag
        ? path.resolve(oracleFlag)
        : existsSync(defaultOracle)
          ? defaultOracle
          : null;

  const normalizedRows = parseRowsFile(path.resolve(rowsFile));
  const scratchDir = mkdtempSync(path.join(tmpdir(), "eml-routes-"));
  const cleanups: Array<() => void> = [() => rmSync(scratchDir, { recursive: true, force: true })];

  try {
    const baseTree = resolveTreeOrRef(baseSpec, "base");
    if (baseTree.cleanup) cleanups.push(baseTree.cleanup);
    const headTree = resolveTreeOrRef(headSpec, "head");
    if (headTree.cleanup) cleanups.push(headTree.cleanup);

    const normRowsPath = path.join(scratchDir, "rows.jsonl");
    const baseOutPath = path.join(scratchDir, "base.jsonl");
    const headOutPath = path.join(scratchDir, "head.jsonl");
    const combinedPath = outPath ? path.resolve(outPath) : path.join(scratchDir, "combined.jsonl");
    writeFileSync(normRowsPath, `${normalizedRows.map((r) => JSON.stringify(r)).join("\n")}\n`, "utf8");

    const tsxCli = findTsxCli([headTree.path, baseTree.path, process.cwd()]);
    const routeArg = routes.join(",");

    const [baseRes, headRes] = await Promise.all([
      spawnAsync(process.execPath, [
        tsxCli,
        "--tsconfig",
        path.join(baseTree.path, "tsconfig.json"),
        selfPath,
        "--worker",
        "--tree",
        baseTree.path,
        "--rows",
        normRowsPath,
        "--out",
        baseOutPath,
        "--routes",
        routeArg,
        "--max-nodes",
        String(maxNodes),
      ]),
      spawnAsync(process.execPath, [
        tsxCli,
        "--tsconfig",
        path.join(headTree.path, "tsconfig.json"),
        selfPath,
        "--worker",
        "--tree",
        headTree.path,
        "--rows",
        normRowsPath,
        "--out",
        headOutPath,
        "--routes",
        routeArg,
        "--max-nodes",
        String(maxNodes),
      ]),
    ]);

    if (baseRes.code !== 0) {
      console.error(`Base worker failed (exit ${baseRes.code}):\n${baseRes.stderr}`);
      return 1;
    }
    if (headRes.code !== 0) {
      console.error(`Head worker failed (exit ${headRes.code}):\n${headRes.stderr}`);
      return 1;
    }

    const baseMap = new Map<string, Record<string, string>>();
    for (const line of readFileSync(baseOutPath, "utf8").split(/\r?\n/).filter(Boolean)) {
      const parsed = JSON.parse(line) as WorkerResultRow;
      baseMap.set(parsed.id, parsed.r);
    }
    const headMap = new Map<string, Record<string, string>>();
    for (const line of readFileSync(headOutPath, "utf8").split(/\r?\n/).filter(Boolean)) {
      const parsed = JSON.parse(line) as WorkerResultRow;
      headMap.set(parsed.id, parsed.r);
    }

    let changedPairs = 0;
    const combinedLines: string[] = [];
    for (const row of normalizedRows) {
      const baseReadings = baseMap.get(row.id) ?? {};
      const headReadings = headMap.get(row.id) ?? {};
      for (const rt of routes) {
        if (baseReadings[rt] !== headReadings[rt]) changedPairs += 1;
      }
      combinedLines.push(
        JSON.stringify({
          id: row.id,
          src: row.src,
          x: row.x,
          y: row.y,
          z: row.z,
          ...(row.truth !== undefined ? { truth: row.truth } : {}),
          base: baseReadings,
          head: headReadings,
        }),
      );
    }
    writeFileSync(combinedPath, `${combinedLines.join("\n")}\n`, "utf8");

    console.log(
      `routes sweep: rows=${normalizedRows.length} routes=${routes.length} changed-readings=${changedPairs} base=${baseSpec} head=${headSpec}`,
    );

    if (oracleScript) {
      return runOracleSafely(oracleScript, combinedPath, failOnNewWrong);
    }
    return 0;
  } finally {
    for (const fn of cleanups.reverse()) fn();
  }
}

async function main(): Promise<void> {
  const argv = process.argv.slice(2);
  if (argv[0] === "--worker") {
    let tree = "";
    let rowsPath = "";
    let outPath = "";
    let routesCsv = "";
    let maxNodes = 80_000;
    for (let i = 1; i < argv.length; i += 1) {
      const arg = argv[i]!;
      if (arg === "--tree" && argv[i + 1]) tree = argv[++i]!;
      else if (arg === "--rows" && argv[i + 1]) rowsPath = argv[++i]!;
      else if (arg === "--out" && argv[i + 1]) outPath = argv[++i]!;
      else if (arg === "--routes" && argv[i + 1]) routesCsv = argv[++i]!;
      else if (arg === "--max-nodes" && argv[i + 1]) maxNodes = Number(argv[++i]!);
    }
    const routes = routesCsv
      ? (routesCsv.split(",").filter(Boolean) as RouteName[])
      : [...ALL_ROUTES];
    await runWorker({ tree, rowsPath, outPath, routes, maxNodes });
    return;
  }

  const exitCode = await runCoordinator(argv);
  if (exitCode !== 0) process.exit(exitCode);
}

main().catch((err: unknown) => {
  console.error(err);
  process.exit(1);
});
