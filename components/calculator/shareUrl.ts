import { INITIAL_X, INITIAL_Y, INITIAL_Z } from "@/components/keyTables";
import { PRECISIONS, type PrecisionOption } from "./BallCertPanel";
import { compileSubmission } from "@/components/submitTurn";
import { type Node, isolateCircuit, nodeFromRpn, substitute } from "@/lib/eml/node";
import { pressPreviewForNode } from "@/lib/eml/presses";
import type { Entry, FieldTexts, Mode } from "./entry";
import { linkProgramParam, readLinkProgram } from "./sharePack";

export type ShareState = {
  expr?: string | null;
  prog?: string | null;
  xText: string;
  yText: string;
  zText: string;
  mode: Mode;
  engine: "point" | "ball";
  inspectorOpen: boolean;
  ballOpen: boolean;
  ballPrecision: PrecisionOption;
  ladderOpen: boolean;
};

export type ParsedShareParams = {
  hasAny: boolean;
  expr: string | null;
  prog: string | null;
  xText: string | null;
  yText: string | null;
  zText: string | null;
  mode: Mode | null;
  engine: "point" | "ball" | null;
  inspectorOpen: boolean | null;
  ballOpen: boolean | null;
  ballPrecision: PrecisionOption | null;
  ladderOpen: boolean | null;
};

const SHARE_KEYS = [
  "expr",
  "prog",
  "x",
  "y",
  "z",
  "mode",
  "engine",
  "inspector",
  "ball",
  "prec",
  "ladder",
] as const;

function parseBoolParam(raw: string | null): boolean | null {
  if (raw === null) return null;
  const norm = raw.trim().toLowerCase();
  if (norm === "1" || norm === "true") return true;
  if (norm === "0" || norm === "false") return false;
  return null;
}

function parsePrecisionParam(raw: string | null): PrecisionOption | null {
  if (raw === null) return null;
  const n = Number(raw.trim());
  if (!Number.isInteger(n)) return null;
  return (PRECISIONS as readonly number[]).includes(n) ? (n as PrecisionOption) : null;
}

export function parseShareParams(search: string): ParsedShareParams {
  const empty: ParsedShareParams = {
    hasAny: false,
    expr: null,
    prog: null,
    xText: null,
    yText: null,
    zText: null,
    mode: null,
    engine: null,
    inspectorOpen: null,
    ballOpen: null,
    ballPrecision: null,
    ladderOpen: null,
  };

  if (!search) return empty;

  try {
    const params = new URLSearchParams(search);
    const exprRaw = params.get("expr")?.trim() ?? "";
    const progRaw = params.get("prog")?.trim() ?? "";
    const xRaw = params.get("x")?.trim() ?? "";
    const yRaw = params.get("y")?.trim() ?? "";
    const zRaw = params.get("z")?.trim() ?? "";

    const modeRaw = params.get("mode")?.trim().toLowerCase() ?? "";
    const mode: Mode | null =
      modeRaw === "exact" ? "exact" : modeRaw === "float" || modeRaw === "hardware" ? "float" : null;

    const engineRaw = params.get("engine")?.trim().toLowerCase() ?? "";
    const engine: "point" | "ball" | null =
      engineRaw === "ball" ? "ball" : engineRaw === "point" ? "point" : null;

    let inspectorOpen = parseBoolParam(params.get("inspector"));
    let ballOpen = parseBoolParam(params.get("ball"));
    const ballPrecision = parsePrecisionParam(params.get("prec"));
    const ladderOpen = parseBoolParam(params.get("ladder"));

    if ((ladderOpen === true || ballPrecision !== null) && ballOpen === null) {
      ballOpen = true;
    }
    if ((ballOpen === true || ladderOpen === true || ballPrecision !== null) && inspectorOpen === null) {
      inspectorOpen = true;
    }

    const expr = exprRaw.length > 0 ? exprRaw : null;
    // A `~1` payload expands back to the program. Any other text is the program itself.
    const progRead = progRaw.length > 0 ? readLinkProgram(progRaw) : null;
    const prog = progRead && progRead.length > 0 ? progRead : null;
    const xText = xRaw.length > 0 ? xRaw : null;
    const yText = yRaw.length > 0 ? yRaw : null;
    const zText = zRaw.length > 0 ? zRaw : null;

    const hasAny =
      expr !== null ||
      prog !== null ||
      xText !== null ||
      yText !== null ||
      zText !== null ||
      mode !== null ||
      engine !== null ||
      inspectorOpen !== null ||
      ballOpen !== null ||
      ballPrecision !== null ||
      ladderOpen !== null;

    return {
      hasAny,
      expr,
      prog,
      xText,
      yText,
      zText,
      mode,
      engine,
      inspectorOpen,
      ballOpen,
      ballPrecision,
      ladderOpen,
    };
  } catch {
    return empty;
  }
}

export type ShareTarget = { expr?: string; prog?: string; xText: string; yText: string; zText: string };

/** Same gates over the same leaves. Node identity does not survive a second compile. */
function sameCircuit(a: Node, b: Node): boolean {
  const seen = new Set<string>();
  const stack: [Node, Node][] = [[a, b]];
  while (stack.length) {
    const [p, q] = stack.pop() as [Node, Node];
    const key = `${p.id},${q.id}`;
    if (p === q || seen.has(key)) continue;
    seen.add(key);
    if (p.type === "eml" && q.type === "eml") stack.push([p.a, q.a], [p.b, q.b]);
    else if (p.type === "var" && q.type === "var") {
      if (p.name !== q.name) return false;
    } else if (p.type === "input" && q.type === "input") {
      if (p.label !== q.label || !Object.is(p.value.re, q.value.re) || !Object.is(p.value.im, q.value.im)) return false;
    } else if (p.type !== "one" || q.type !== "one") return false;
  }
  return true;
}

/** What the screen says about a circuit, as text. Two circuits with the same text read alike. */
export type Reading = (node: Node) => string;

/**
 * What a link must carry to show `top` again, or null when no link can.
 * It is read from the value itself, never from the expression or program box,
 * which may since have moved on. `current` is what the x, y and z fields hold now.
 *
 * A key result is rebuilt from its caption or its presses, which carry the gates and
 * not what the builders noted about them. So the rebuilt circuit is read, and it is
 * linked only when it reads as the screen does.
 */
export function shareTarget(top: Entry | undefined, current: Required<FieldTexts>, read: Reading): ShareTarget | null {
  const texts = { ...current, ...top?.fieldTexts };
  const fields = { xText: texts.x, yText: texts.y, zText: texts.z };
  if (!top) return fields;
  const source = top.source;
  if (source) {
    if ("expr" in source) return { ...fields, expr: source.expr };
    // The plain word can be far past the old 2,000-token cap. It is linked when the
    // packed query value still fits; the value carried is the word, not the packing.
    if (linkProgramParam(source.prog) === null) return null;
    // A word opened fresh has lost what the builders noted, so a pole whose sign only a
    // note knew reads another value: ((−1/0)·cos 2)^3 opened to 1. The link is copied
    // only when the fresh word reads as the screen does.
    if (!/[xyz]/.test(source.prog)) {
      try {
        const evaluated = top.target ?? top.node;
        const fresh = isolateCircuit(() => nodeFromRpn(source.prog.split("")));
        if (read(fresh) !== read(evaluated)) return null;
      } catch {
        return null;
      }
    }
    return { ...fields, prog: source.prog };
  }
  try {
    // A key pressed on a loaded word of x, y or z leaves the letters in the circuit.
    // `target` is the circuit the screen read; substituting afterwards is another one.
    const evaluated = top.target ?? top.node;
    const letters = top.boundNodes ? substitute(top.node, top.boundNodes) : top.node;
    const circuits = evaluated === letters ? [evaluated] : [evaluated, letters];
    const shown = read(evaluated);
    const reads = (node: Node) => read(node) === shown;
    try {
      // The caption is used only if it compiles back to the very same gates.
      const compiled = compileSubmission(top.caption, texts.x, texts.y, texts.z).node;
      if (circuits.some((node) => sameCircuit(node, compiled)) && reads(compiled)) return { ...fields, expr: top.caption };
    } catch {
      /* the caption is clipped, or is not in the expression language */
    }
    // A constant program has already substituted the fields. i*0 and −1−(i*0)
    // fold to a real zero or a real −1, and the program then certifies that
    // real's sign. Annex G still has an imaginary part. The link refuses.
    const usedTexts = top.fieldTexts ? Object.values(top.fieldTexts) : [texts.x, texts.y, texts.z];
    const droppedImag =
      (shown === "0" || shown === "−0" || shown === "∞" || shown === "−∞") &&
      usedTexts.some((text) => !!text && /(^|[^A-Za-z_])i(?![A-Za-z_])/.test(text));
    for (const node of circuits) {
      const presses = pressPreviewForNode(node);
      if (!presses || !presses.copyable || presses.usesVariables) continue;
      if (droppedImag) continue;
      const prog = presses.full.replace(/0/g, "E");
      if (linkProgramParam(prog) === null) continue;
      // A fresh build, as the page that opens the link makes it.
      if (reads(isolateCircuit(() => nodeFromRpn(prog.split(""))))) return { ...fields, prog };
    }
  } catch {
    return null;
  }
  return null;
}

export function buildShareUrl(baseHref: string, state: ShareState): string {
  try {
    const url = new URL(baseHref);
    for (const key of SHARE_KEYS) {
      url.searchParams.delete(key);
    }

    const prog = state.prog?.trim() ?? "";
    const expr = state.expr?.trim() ?? "";
    if (prog) {
      const packed = linkProgramParam(prog);
      if (packed) url.searchParams.set("prog", packed);
    } else if (expr) {
      url.searchParams.set("expr", expr);
    }

    if (state.xText.trim() && state.xText !== INITIAL_X) {
      url.searchParams.set("x", state.xText);
    }
    if (state.yText.trim() && state.yText !== INITIAL_Y) {
      url.searchParams.set("y", state.yText);
    }
    if (state.zText.trim() && state.zText !== INITIAL_Z) {
      url.searchParams.set("z", state.zText);
    }
    if (state.mode !== "exact") {
      url.searchParams.set("mode", state.mode);
    }
    if (state.engine !== "ball") {
      url.searchParams.set("engine", state.engine);
    }
    if (state.inspectorOpen) {
      url.searchParams.set("inspector", "1");
      if (state.ballOpen) {
        url.searchParams.set("ball", "1");
        if (state.ballPrecision !== 120) {
          url.searchParams.set("prec", String(state.ballPrecision));
        }
        if (state.ladderOpen) {
          url.searchParams.set("ladder", "1");
        }
      }
    }

    return url.toString();
  } catch {
    return "";
  }
}
