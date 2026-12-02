import { INITIAL_X, INITIAL_Y, INITIAL_Z } from "@/components/keyTables";
import { PRECISIONS, type PrecisionOption } from "./BallCertPanel";
import type { Mode } from "./entry";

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
    const prog = progRaw.length > 0 ? progRaw : null;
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

export function buildShareUrl(baseHref: string, state: ShareState): string {
  try {
    const url = new URL(baseHref);
    for (const key of SHARE_KEYS) {
      url.searchParams.delete(key);
    }

    const prog = state.prog?.trim() ?? "";
    const expr = state.expr?.trim() ?? "";
    if (prog) {
      url.searchParams.set("prog", prog);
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
