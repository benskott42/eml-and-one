import { useEffect, useMemo, useRef, useState } from "react";
import { formatC } from "@/lib/eml/format";
import {
  GATE_QUICK_OPCODES,
  MAX_INSPECT_TREE_K,
  extractCompactVarRpn,
  parseGateTree,
  tamariMovesForRpn,
  wrapRpnWithOpcode,
  type GateTreeModel,
  type GateTreeNode,
} from "@/lib/eml/gate-inspector";
import { V, evaluate, evaluateReport, nodeFromRpn, rpnTokens, type Node } from "@/lib/eml/node";
import { compileExpression } from "@/lib/eml/parse";
import { Fold } from "./widgets";

type ViewBox = {
  xMin: number;
  xMax: number;
  yMin: number;
  yMax: number;
};

type PresetId =
  | "eml_x_1"
  | "ln"
  | "sigma"
  | "mobius"
  | "sqrt"
  | "asin"
  | "atanh"
  | "inv_x2_1"
  | "sin"
  | "eml_1_x";

type SourceId = "active" | PresetId;

type DomainPreset = {
  id: PresetId;
  label: string;
  note: string;
  rpn?: string;
  expr?: string;
  view: ViewBox;
};

type TapeGate = {
  out: number;
  a: number;
  b: number;
};

type CompiledTape = {
  size: number;
  xReg: number;
  outReg: number;
  initRe: Float64Array;
  initIm: Float64Array;
  gates: readonly TapeGate[];
};

type HoverProbe = {
  zRe: number;
  zIm: number;
  fRe: number;
  fIm: number;
  mag: number;
  arg: number;
  singular: string | null;
};

const CANVAS_W = 320;
const CANVAS_H = 220;
const GRID_W = 192;
const GRID_H = 132;
const DEFAULT_VIEW: ViewBox = { xMin: -3.5, xMax: 3.5, yMin: -2.4, yMax: 2.4 };

const DOMAIN_PRESETS: readonly DomainPreset[] = [
  {
    id: "eml_x_1",
    label: "eml(x, 1)",
    note: "exp(x) — entire, horizontal 2πi phase bands",
    rpn: "x1E",
    view: { xMin: -4, xMax: 4, yMin: -4.2, yMax: 4.2 },
  },
  {
    id: "ln",
    label: "ln(x)",
    note: "Principal log — branch cut on (−∞, 0], zero at 1",
    rpn: "11xE1EE",
    expr: "ln(x)",
    view: { xMin: -3.5, xMax: 3.5, yMin: -2.4, yMax: 2.4 },
  },
  {
    id: "sigma",
    label: "σ(x) (K 33)",
    note: "Strict K=33 logistic sigmoid 1/(1 + e^−x) — poles at ±iπ, ±3iπ",
    rpn: "11x1EE111111EEE1EE11E1EEE1E1EEE1E",
    view: { xMin: -5.5, xMax: 5.5, yMin: -4.2, yMax: 4.2 },
  },
  {
    id: "mobius",
    label: "x/(1−x)",
    note: "Δ=14 projective Möbius map — pole at 1, zero at 0 (no ln 0)",
    rpn: "11xE11E1E1EEE1E",
    view: { xMin: -3, xMax: 3.5, yMin: -2.2, yMax: 2.2 },
  },
  {
    id: "sqrt",
    label: "sqrt(x)",
    note: "Principal √x — 180° phase jump across (−∞, 0]",
    expr: "sqrt(x)",
    view: { xMin: -3.5, xMax: 3.5, yMin: -2.4, yMax: 2.4 },
  },
  {
    id: "asin",
    label: "asin(x)",
    note: "Dual branch cuts on (−∞, −1] and [1, +∞)",
    expr: "asin(x)",
    view: { xMin: -3.2, xMax: 3.2, yMin: -2.2, yMax: 2.2 },
  },
  {
    id: "atanh",
    label: "atanh(x)",
    note: "Branch cuts on (−∞, −1] & [1, +∞), log poles at ±1",
    expr: "atanh(x)",
    view: { xMin: -3.2, xMax: 3.2, yMin: -2.2, yMax: 2.2 },
  },
  {
    id: "inv_x2_1",
    label: "1/(x^2+1)",
    note: "Meromorphic with simple poles at +i and −i",
    expr: "1/(x^2+1)",
    view: { xMin: -3, xMax: 3, yMin: -2.1, yMax: 2.1 },
  },
  {
    id: "sin",
    label: "sin(x)",
    note: "Periodic zeros at kπ, exponential growth off the real axis",
    expr: "sin(x)",
    view: { xMin: -6.4, xMax: 6.4, yMin: -4.4, yMax: 4.4 },
  },
  {
    id: "eml_1_x",
    label: "eml(1, x)",
    note: "e − ln(x) — raw lower-cut log (arg = −π on x < 0)",
    rpn: "1xE",
    view: { xMin: -3.5, xMax: 4.5, yMin: -2.75, yMax: 2.75 },
  },
];

const presetNodeCache = new Map<PresetId, Node>();

function getPresetNode(preset: DomainPreset): Node {
  const cached = presetNodeCache.get(preset.id);
  if (cached) return cached;
  const built = preset.rpn
    ? nodeFromRpn(preset.rpn.split(""))
    : compileExpression(preset.expr!, { x: V("x") });
  presetNodeCache.set(preset.id, built);
  return built;
}

/** True when `root` uses `x` and no other unbound variable (`y`, `z`). */
function usesOnlyVarX(root: Node): boolean {
  let hasX = false;
  const seen = new Set<Node>();
  const stack: Node[] = [root];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n || seen.has(n)) continue;
    seen.add(n);
    if (n.type === "var") {
      if (n.name === "x") hasX = true;
      else return false;
    } else if (n.type === "eml") {
      stack.push(n.a, n.b);
    }
  }
  return hasX;
}

/**
 * Compile a 1-variable `x` EML DAG into a flat topologically sorted tape,
 * constant-folding every subtree that does not depend on `x` once up front.
 */
function compileCircuitTape(root: Node): CompiledTape | null {
  const info = new Map<Node, { reg: number; hasX: boolean }>();
  const initReList: number[] = [];
  const initImList: number[] = [];
  const gates: TapeGate[] = [];
  let xReg = -1;

  const stack: { n: Node; seen: boolean }[] = [{ n: root, seen: false }];
  while (stack.length > 0) {
    const frame = stack.pop();
    if (!frame) break;
    const n = frame.n;
    if (info.has(n)) continue;

    if (n.type === "var") {
      if (n.name !== "x") return null;
      if (xReg === -1) {
        xReg = initReList.length;
        initReList.push(0);
        initImList.push(0);
      }
      info.set(n, { reg: xReg, hasX: true });
      continue;
    }

    if (n.type === "one") {
      const reg = initReList.length;
      initReList.push(1);
      initImList.push(0);
      info.set(n, { reg, hasX: false });
      continue;
    }

    if (n.type === "input") {
      const reg = initReList.length;
      initReList.push(n.value.re);
      initImList.push(n.value.im);
      info.set(n, { reg, hasX: false });
      continue;
    }

    if (!frame.seen) {
      stack.push({ n, seen: true });
      stack.push({ n: n.b, seen: false });
      stack.push({ n: n.a, seen: false });
      continue;
    }

    const left = info.get(n.a);
    const right = info.get(n.b);
    if (!left || !right) return null;

    if (!left.hasX && !right.hasX) {
      let val = { re: Number.NaN, im: Number.NaN };
      try {
        val = evaluate(n);
      } catch {
        val = { re: Number.NaN, im: Number.NaN };
      }
      const reg = initReList.length;
      initReList.push(val.re);
      initImList.push(val.im);
      info.set(n, { reg, hasX: false });
      continue;
    }

    const reg = initReList.length;
    initReList.push(0);
    initImList.push(0);
    gates.push({ out: reg, a: left.reg, b: right.reg });
    info.set(n, { reg, hasX: true });
  }

  const rootInfo = info.get(root);
  if (!rootInfo) return null;
  return {
    size: initReList.length,
    xReg,
    outReg: rootInfo.reg,
    initRe: Float64Array.from(initReList),
    initIm: Float64Array.from(initImList),
    gates,
  };
}

function unitUlp(scale: number): number {
  const ax = Math.abs(scale);
  if (!(ax > 0) || !Number.isFinite(ax)) return 0;
  return 2 ** (Math.floor(Math.log2(ax)) - 52);
}

function cancelDust(diff: number, left: number, right: number): number {
  if (diff === 0 || !Number.isFinite(diff)) return diff;
  const scale = Math.max(Math.abs(left), Math.abs(right));
  if (scale > 0 && Math.abs(diff) <= 2 * unitUlp(scale)) return 0;
  return diff;
}

function dustBesideInf(part: number): number {
  if (!Number.isFinite(part) || part === 0) return part;
  if (Math.abs(part) <= 4 * unitUlp(1)) return 0;
  return part;
}

/**
 * Evaluate the compiled tape at `x = (zx, zy)` using exact lower-cut `eml`
 * semantics in pre-allocated typed arrays (zero heap allocations per pixel).
 */
function evalTapeAt(
  tape: CompiledTape,
  regRe: Float64Array,
  regIm: Float64Array,
  zx: number,
  zy: number,
  stopGateCount?: number,
  overrideOutReg?: number,
): { re: number; im: number } {
  if (tape.xReg >= 0) {
    regRe[tape.xReg] = zx;
    regIm[tape.xReg] = zy;
  }
  const gates = tape.gates;
  const n = stopGateCount === undefined ? gates.length : Math.min(gates.length, stopGateCount);

  for (let i = 0; i < n; i += 1) {
    const g = gates[i]!;
    const aRe = regRe[g.a]!;
    const aIm = regIm[g.a]!;
    const bRe = regRe[g.b]!;
    const bIm = regIm[g.b]!;

    // exp(a) with quarter-turn reduction for clean axis zeros
    let expRe: number;
    let expIm: number;
    if (aRe === -Infinity && Number.isFinite(aIm)) {
      expRe = 0;
      expIm = 0;
    } else if (!Number.isFinite(aIm) || Number.isNaN(aRe)) {
      expRe = Number.NaN;
      expIm = Number.NaN;
    } else {
      const m = aRe === Infinity ? Infinity : Math.exp(aRe);
      if (m === 0) {
        expRe = 0;
        expIm = 0;
      } else {
        const quarter = Math.PI / 2;
        const steps = Math.round(aIm / quarter);
        const delta = aIm - steps * quarter;
        const s = delta === 0 ? 0 : Math.sin(delta);
        const c = delta === 0 ? 1 : Math.cos(delta);
        const axis = ((steps % 4) + 4) % 4;
        const tr = axis === 0 ? c : axis === 1 ? -s : axis === 2 ? -c : s;
        const ti = axis === 0 ? s : axis === 1 ? c : axis === 2 ? -s : -c;
        if (m === Infinity) {
          expRe = tr === 0 ? 0 : tr > 0 ? Infinity : -Infinity;
          expIm = ti === 0 ? 0 : ti > 0 ? Infinity : -Infinity;
        } else {
          expRe = m * tr;
          expIm = m * ti;
        }
      }
    }

    // clog(b) on lower cut: negative real axis has arg = -pi
    let logRe: number;
    let logIm: number;
    if (bRe === 0 && bIm === 0) {
      logRe = -Infinity;
      logIm = Object.is(bRe, -0) ? -Math.PI : Object.is(bIm, -0) ? -0 : 0;
    } else {
      const ax = Math.abs(bRe);
      const ay = Math.abs(bIm);
      const large = Number.MAX_VALUE / 4;
      logRe =
        ax > large || ay > large
          ? Math.log(Math.hypot(ax / 2, ay / 2)) + Math.LN2
          : Math.log(Math.hypot(ax, ay));
      logIm = bRe < 0 && bIm === 0 ? -Math.PI : Math.atan2(bIm, bRe);
    }

    let outRe = cancelDust(expRe - logRe, expRe, logRe);
    let outIm = cancelDust(expIm - logIm, expIm, logIm);
    if (Number.isNaN(outRe) || Number.isNaN(outIm)) {
      outRe = Number.NaN;
      outIm = Number.NaN;
    } else {
      if (!Number.isFinite(outRe)) outIm = dustBesideInf(outIm);
      if (!Number.isFinite(outIm)) outRe = dustBesideInf(outRe);
    }
    regRe[g.out] = outRe;
    regIm[g.out] = outIm;
  }

  const outReg = overrideOutReg ?? tape.outReg;
  return { re: regRe[outReg]!, im: regIm[outReg]! };
}

/** Lower-cut argument in [-pi, pi). */
function lowerCutArg(re: number, im: number): number {
  if (re < 0 && im === 0) return -Math.PI;
  const a = Math.atan2(im, re);
  return a === Math.PI ? -Math.PI : a;
}

/** Write domain-colored RGB directly into `pixels[offset..offset+3]`. */
function writeDomainPixel(
  pixels: Uint8ClampedArray,
  offset: number,
  u: number,
  v: number,
  showContours: boolean,
): void {
  if (Number.isNaN(u) || Number.isNaN(v)) {
    // Indeterminate / NaN: muted TI slate-olive
    pixels[offset] = 92;
    pixels[offset + 1] = 104;
    pixels[offset + 2] = 88;
    pixels[offset + 3] = 255;
    return;
  }
  if (!Number.isFinite(u) || !Number.isFinite(v)) {
    // Pole / infinity: bright ivory
    pixels[offset] = 246;
    pixels[offset + 1] = 248;
    pixels[offset + 2] = 240;
    pixels[offset + 3] = 255;
    return;
  }

  const mag = Math.hypot(u, v);
  if (mag === 0) {
    // Exact zero: deep TI ink
    pixels[offset] = 16;
    pixels[offset + 1] = 22;
    pixels[offset + 2] = 14;
    pixels[offset + 3] = 255;
    return;
  }

  const arg = lowerCutArg(u, v);
  // Hue in [0, 6): 0 = +Re (red), 1.5 = +i (yellow-green), 3 = -Re (cyan), 4.5 = -i (violet)
  const h6 = (((arg / (2 * Math.PI)) + 1) % 1) * 6;
  const log2Mag = Math.log(mag) / Math.LN2;
  let l = 0.5 + 0.44 * Math.tanh(0.32 * log2Mag);
  const s = 0.82;

  if (showContours) {
    const fracMag = log2Mag - Math.floor(log2Mag);
    const band = 0.85 + 0.15 * fracMag;
    l *= band;
    if (fracMag < 0.055) l *= 0.72;
    const phaseCell = (((arg / (Math.PI / 4)) % 1) + 1) % 1;
    if (phaseCell < 0.04 || phaseCell > 0.96) l *= 0.91;
  }

  if (l < 0) l = 0;
  if (l > 1) l = 1;

  // HSL -> RGB
  const c = (1 - Math.abs(2 * l - 1)) * s;
  const x = c * (1 - Math.abs((h6 % 2) - 1));
  const m = l - c / 2;
  let r1 = 0;
  let g1 = 0;
  let b1 = 0;
  if (h6 < 1) {
    r1 = c;
    g1 = x;
  } else if (h6 < 2) {
    r1 = x;
    g1 = c;
  } else if (h6 < 3) {
    g1 = c;
    b1 = x;
  } else if (h6 < 4) {
    g1 = x;
    b1 = c;
  } else if (h6 < 5) {
    r1 = x;
    b1 = c;
  } else {
    r1 = c;
    b1 = x;
  }

  pixels[offset] = Math.round((r1 + m) * 255);
  pixels[offset + 1] = Math.round((g1 + m) * 255);
  pixels[offset + 2] = Math.round((b1 + m) * 255);
  pixels[offset + 3] = 255;
}

function formatArgRad(arg: number): string {
  if (!Number.isFinite(arg)) return "—";
  const sign = arg < 0 ? "−" : "";
  const abs = Math.abs(arg);
  if (Math.abs(abs - Math.PI) < 5e-4) return arg < 0 ? "−π" : "π";
  if (Math.abs(abs - Math.PI / 2) < 5e-4) return `${sign}π/2`;
  if (abs < 5e-4) return "0";
  return `${sign}${abs.toFixed(3)} rad`;
}

function formatAxisTick(v: number): string {
  if (Math.abs(v) < 1e-9) return "0";
  const abs = Math.abs(v);
  const text = abs >= 100 || abs < 0.01 ? abs.toExponential(1) : Number(abs.toFixed(2)).toString();
  return v < 0 ? `−${text}` : text;
}

export type DomainColoringProps = {
  node: Node | null;
  sourceExpr?: string | null;
  onLoadProgram?: (program: string) => void;
  onLoadExpression?: (expr: string) => void;
};

function DomainColoringBody({
  node,
  sourceExpr,
  onLoadProgram,
  onLoadExpression,
}: DomainColoringProps) {
  const [sourceId, setSourceId] = useState<SourceId>("ln");
  const [view, setView] = useState<ViewBox>(DOMAIN_PRESETS[1]!.view);
  const [showContours, setShowContours] = useState(true);
  const [showCuts, setShowCuts] = useState(true);
  const [hover, setHover] = useState<HoverProbe | null>(null);
  const [customRpnStack, setCustomRpnStack] = useState<string[]>([]);
  const [selectedNodeId, setSelectedNodeId] = useState<number | null>(null);
  const [tapeGateStep, setTapeGateStep] = useState<number | null>(null);
  const [playingGates, setPlayingGates] = useState(false);

  const canvasRef = useRef<HTMLCanvasElement | null>(null);
  const offscreenRef = useRef<HTMLCanvasElement | null>(null);
  const gridBufRef = useRef<{ re: Float64Array; im: Float64Array } | null>(null);
  const dragRef = useRef<{ startX: number; startY: number; startView: ViewBox; moved: boolean } | null>(null);

  const activeCircuit = useMemo<{ node: Node; label: string } | null>(() => {
    if (node && usesOnlyVarX(node)) {
      const tokens = rpnTokens(node, 40);
      return {
        node,
        label: tokens ? tokens.join("") : "Active f(x)",
      };
    }
    if (sourceExpr && /\bx\b/i.test(sourceExpr) && !/\b[yz]\b/i.test(sourceExpr)) {
      try {
        const compiled = compileExpression(sourceExpr, { x: V("x") });
        if (usesOnlyVarX(compiled)) {
          return { node: compiled, label: sourceExpr };
        }
      } catch {
        return null;
      }
    }
    return null;
  }, [node, sourceExpr]);

  const currentPreset = useMemo<DomainPreset>(() => {
    if (sourceId === "active") return DOMAIN_PRESETS[1]!;
    return DOMAIN_PRESETS.find((p) => p.id === sourceId) ?? DOMAIN_PRESETS[1]!;
  }, [sourceId]);

  const usingActive = sourceId === "active" && activeCircuit !== null;
  const customRpn = customRpnStack.length > 0 ? customRpnStack[customRpnStack.length - 1]! : null;

  const rootNode = useMemo<Node>(() => {
    if (customRpn) return nodeFromRpn(customRpn.split(""));
    if (usingActive && activeCircuit) return activeCircuit.node;
    return getPresetNode(currentPreset);
  }, [customRpn, usingActive, activeCircuit, currentPreset]);

  const gateTree = useMemo<GateTreeModel | null>(() => {
    const rpn = customRpn ?? extractCompactVarRpn(rootNode, MAX_INSPECT_TREE_K);
    if (!rpn) return null;
    return parseGateTree(rpn, MAX_INSPECT_TREE_K);
  }, [customRpn, rootNode]);

  const tamariMoves = useMemo(() => {
    if (!gateTree) return [];
    return tamariMovesForRpn(gateTree.rpn).slice(0, 8);
  }, [gateTree]);

  const selectedTreeNode: GateTreeNode | null = useMemo(() => {
    if (!gateTree) return null;
    if (selectedNodeId !== null && selectedNodeId >= 0 && selectedNodeId < gateTree.nodes.length) {
      return gateTree.nodes[selectedNodeId]!;
    }
    return gateTree.nodes[gateTree.rootId]!;
  }, [gateTree, selectedNodeId]);

  const isSubGateSelected = Boolean(
    gateTree && selectedTreeNode && selectedTreeNode.id !== gateTree.rootId,
  );

  const targetNode = useMemo<Node>(() => {
    if (selectedTreeNode) return selectedTreeNode.subNode;
    return rootNode;
  }, [selectedTreeNode, rootNode]);

  const tape = useMemo(() => compileCircuitTape(targetNode), [targetNode]);

  const activeTapeStep = useMemo<number | null>(() => {
    if (gateTree || !tape || tape.gates.length === 0 || tapeGateStep === null) return null;
    return Math.max(0, Math.min(tape.gates.length - 1, tapeGateStep));
  }, [gateTree, tape, tapeGateStep]);

  const xStepIndex = useMemo(() => {
    if (!gateTree || !selectedTreeNode) return -1;
    return gateTree.xStepIds.indexOf(selectedTreeNode.id);
  }, [gateTree, selectedTreeNode]);

  useEffect(() => {
    if (!playingGates) return;
    if (gateTree && gateTree.xStepIds.length > 1) {
      const steps = gateTree.xStepIds;
      const timer = setInterval(() => {
        setSelectedNodeId((prev) => {
          const curId = prev ?? gateTree.rootId;
          const idx = steps.indexOf(curId);
          const nextIdx = idx < 0 || idx >= steps.length - 1 ? 0 : idx + 1;
          return steps[nextIdx]!;
        });
      }, 650);
      return () => clearInterval(timer);
    }
    if (!gateTree && tape && tape.gates.length > 1) {
      const total = tape.gates.length;
      const timer = setInterval(() => {
        setTapeGateStep((prev) => {
          const cur = prev === null ? total - 1 : prev;
          return cur >= total - 1 ? 0 : cur + 1;
        });
      }, 650);
      return () => clearInterval(timer);
    }
    return undefined;
  }, [playingGates, gateTree, tape]);

  const zoomBy = (factor: number, centerRe?: number, centerIm?: number) => {
    setView((v) => {
      const cRe = centerRe ?? (v.xMin + v.xMax) / 2;
      const cIm = centerIm ?? (v.yMin + v.yMax) / 2;
      const halfW = ((v.xMax - v.xMin) / 2) * factor;
      const halfH = ((v.yMax - v.yMin) / 2) * factor;
      if (halfW < 1e-4 || halfW > 500) return v;
      return {
        xMin: cRe - halfW,
        xMax: cRe + halfW,
        yMin: cIm - halfH,
        yMax: cIm + halfH,
      };
    });
  };

  const resetView = () => {
    setView(usingActive || customRpn ? DEFAULT_VIEW : currentPreset.view);
  };

  const selectPreset = (preset: DomainPreset) => {
    setSourceId(preset.id);
    setView(preset.view);
    setHover(null);
    setCustomRpnStack([]);
    setSelectedNodeId(null);
    setTapeGateStep(null);
    setPlayingGates(false);
  };

  const selectActive = () => {
    setSourceId("active");
    if (activeCircuit) {
      setView(DEFAULT_VIEW);
    }
    setHover(null);
    setCustomRpnStack([]);
    setSelectedNodeId(null);
    setTapeGateStep(null);
    setPlayingGates(false);
  };

  const pushTransformedRpn = (nextRpn: string) => {
    setCustomRpnStack((prev) => [...prev, nextRpn]);
    setSelectedNodeId(null);
    setTapeGateStep(null);
    setPlayingGates(false);
    setHover(null);
  };

  const undoTransform = () => {
    setCustomRpnStack((prev) => prev.slice(0, -1));
    setSelectedNodeId(null);
    setTapeGateStep(null);
    setPlayingGates(false);
    setHover(null);
  };

  const probeAtClient = (clientX: number, clientY: number) => {
    const canvas = canvasRef.current;
    if (!canvas) return;
    const rect = canvas.getBoundingClientRect();
    const fx = (clientX - rect.left) / Math.max(1, rect.width);
    const fy = (clientY - rect.top) / Math.max(1, rect.height);
    if (fx < 0 || fx > 1 || fy < 0 || fy > 1) {
      setHover(null);
      return;
    }
    const zRe = view.xMin + fx * (view.xMax - view.xMin);
    const zIm = view.yMax - fy * (view.yMax - view.yMin);
    try {
      if (activeTapeStep !== null && tape) {
        const regRe = new Float64Array(tape.initRe);
        const regIm = new Float64Array(tape.initIm);
        const g = tape.gates[activeTapeStep]!;
        const val = evalTapeAt(tape, regRe, regIm, zRe, zIm, activeTapeStep + 1, g.out);
        const finite = Number.isFinite(val.re) && Number.isFinite(val.im);
        setHover({
          zRe,
          zIm,
          fRe: val.re,
          fIm: val.im,
          mag: finite ? Math.hypot(val.re, val.im) : Number.NaN,
          arg: finite ? lowerCutArg(val.re, val.im) : Number.NaN,
          singular: null,
        });
        return;
      }
      const rep = evaluateReport(targetNode, { x: { re: zRe, im: zIm } });
      const { re: fRe, im: fIm } = rep.value;
      const finite = Number.isFinite(fRe) && Number.isFinite(fIm);
      setHover({
        zRe,
        zIm,
        fRe,
        fIm,
        mag: finite ? Math.hypot(fRe, fIm) : Number.NaN,
        arg: finite ? lowerCutArg(fRe, fIm) : Number.NaN,
        singular: rep.singular,
      });
    } catch {
      setHover({
        zRe,
        zIm,
        fRe: Number.NaN,
        fIm: Number.NaN,
        mag: Number.NaN,
        arg: Number.NaN,
        singular: "evaluation error",
      });
    }
  };

  useEffect(() => {
    const canvas = canvasRef.current;
    if (!canvas || !tape) return;
    const ua =
      (typeof window !== "undefined" ? window.navigator?.userAgent : "") ||
      (typeof navigator !== "undefined" ? navigator.userAgent : "");
    if (/jsdom/i.test(ua)) return;

    let ctx: CanvasRenderingContext2D | null = null;
    try {
      ctx = canvas.getContext("2d");
    } catch {
      return;
    }
    if (!ctx) return;

    const dpr = typeof window !== "undefined" ? Math.min(2, window.devicePixelRatio || 1) : 1;
    if (canvas.width !== CANVAS_W * dpr || canvas.height !== CANVAS_H * dpr) {
      canvas.width = CANVAS_W * dpr;
      canvas.height = CANVAS_H * dpr;
    }

    let off = offscreenRef.current;
    if (!off) {
      off = document.createElement("canvas");
      off.width = GRID_W;
      off.height = GRID_H;
      offscreenRef.current = off;
    }
    const offCtx = off.getContext("2d");
    if (!offCtx) return;

    let grid = gridBufRef.current;
    if (!grid) {
      grid = {
        re: new Float64Array(GRID_W * GRID_H),
        im: new Float64Array(GRID_W * GRID_H),
      };
      gridBufRef.current = grid;
    }

    const img = offCtx.createImageData(GRID_W, GRID_H);
    const pixels = img.data;
    const regRe = new Float64Array(tape.initRe);
    const regIm = new Float64Array(tape.initIm);

    const dx = (view.xMax - view.xMin) / GRID_W;
    const dy = (view.yMax - view.yMin) / GRID_H;
    const stopCount = activeTapeStep !== null ? activeTapeStep + 1 : undefined;
    const outReg = activeTapeStep !== null ? tape.gates[activeTapeStep]!.out : undefined;

    for (let gy = 0; gy < GRID_H; gy += 1) {
      const zy = view.yMax - (gy + 0.5) * dy;
      const rowOff = gy * GRID_W;
      for (let gx = 0; gx < GRID_W; gx += 1) {
        const zx = view.xMin + (gx + 0.5) * dx;
        const val = evalTapeAt(tape, regRe, regIm, zx, zy, stopCount, outReg);
        const idx = rowOff + gx;
        grid.re[idx] = val.re;
        grid.im[idx] = val.im;
        writeDomainPixel(pixels, idx * 4, val.re, val.im, showContours);
      }
    }

    offCtx.putImageData(img, 0, 0);

    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.imageSmoothingEnabled = true;
    ctx.drawImage(off, 0, 0, CANVAS_W, CANVAS_H);

    // Subtle automatic branch-cut discontinuity overlay (second-difference jump test)
    if (showCuts) {
      const sx = CANVAS_W / GRID_W;
      const sy = CANVAS_H / GRID_H;
      const reBuf = grid.re;
      const imBuf = grid.im;

      ctx.save();
      ctx.lineWidth = 1.6;
      ctx.strokeStyle = "rgba(255, 255, 255, 0.82)";
      ctx.shadowColor = "rgba(28, 36, 25, 0.9)";
      ctx.shadowBlur = 2;
      ctx.beginPath();

      // Horizontal cuts (vertical jump between gy and gy+1)
      for (let gy = 1; gy < GRID_H - 2; gy += 1) {
        for (let gx = 0; gx < GRID_W; gx += 1) {
          const iPrev = (gy - 1) * GRID_W + gx;
          const i0 = gy * GRID_W + gx;
          const i1 = (gy + 1) * GRID_W + gx;
          const iNext = (gy + 2) * GRID_W + gx;
          const r0 = reBuf[i0]!;
          const m0 = imBuf[i0]!;
          const r1 = reBuf[i1]!;
          const m1 = imBuf[i1]!;
          const rP = reBuf[iPrev]!;
          const mP = imBuf[iPrev]!;
          const rN = reBuf[iNext]!;
          const mN = imBuf[iNext]!;
          if (
            !Number.isFinite(r0) ||
            !Number.isFinite(m0) ||
            !Number.isFinite(r1) ||
            !Number.isFinite(m1) ||
            !Number.isFinite(rP) ||
            !Number.isFinite(mP) ||
            !Number.isFinite(rN) ||
            !Number.isFinite(mN)
          ) {
            continue;
          }
          if (Math.max(Math.hypot(r0, m0), Math.hypot(r1, m1)) > 1e4) continue;
          const jump = Math.hypot(r1 - r0, m1 - m0);
          if (jump <= 0.28) continue;
          const sPrev = Math.hypot(r0 - rP, m0 - mP);
          const sNext = Math.hypot(rN - r1, mN - m1);
          if (jump > 3.8 * Math.max(sPrev, sNext)) {
            const py = (gy + 1) * sy;
            ctx.moveTo(gx * sx, py);
            ctx.lineTo((gx + 1) * sx, py);
          }
        }
      }

      // Vertical / steep cuts (horizontal jump between gx and gx+1)
      for (let gy = 0; gy < GRID_H; gy += 1) {
        const row = gy * GRID_W;
        for (let gx = 1; gx < GRID_W - 2; gx += 1) {
          const iPrev = row + gx - 1;
          const i0 = row + gx;
          const i1 = row + gx + 1;
          const iNext = row + gx + 2;
          const r0 = reBuf[i0]!;
          const m0 = imBuf[i0]!;
          const r1 = reBuf[i1]!;
          const m1 = imBuf[i1]!;
          const rP = reBuf[iPrev]!;
          const mP = imBuf[iPrev]!;
          const rN = reBuf[iNext]!;
          const mN = imBuf[iNext]!;
          if (
            !Number.isFinite(r0) ||
            !Number.isFinite(m0) ||
            !Number.isFinite(r1) ||
            !Number.isFinite(m1) ||
            !Number.isFinite(rP) ||
            !Number.isFinite(mP) ||
            !Number.isFinite(rN) ||
            !Number.isFinite(mN)
          ) {
            continue;
          }
          if (Math.max(Math.hypot(r0, m0), Math.hypot(r1, m1)) > 1e4) continue;
          const jump = Math.hypot(r1 - r0, m1 - m0);
          if (jump <= 0.28) continue;
          const sPrev = Math.hypot(r0 - rP, m0 - mP);
          const sNext = Math.hypot(rN - r1, mN - m1);
          if (jump > 3.8 * Math.max(sPrev, sNext)) {
            const px = (gx + 1) * sx;
            ctx.moveTo(px, gy * sy);
            ctx.lineTo(px, (gy + 1) * sy);
          }
        }
      }

      ctx.stroke();
      ctx.restore();
    }

    // Crisp Re / Im axes with light halo for legibility on dark zeros and bright poles
    const axX = ((0 - view.xMin) / (view.xMax - view.xMin)) * CANVAS_W;
    const axY = ((view.yMax - 0) / (view.yMax - view.yMin)) * CANVAS_H;

    const drawAxes = (color: string, width: number) => {
      ctx!.strokeStyle = color;
      ctx!.lineWidth = width;
      ctx!.beginPath();
      if (axY >= 0 && axY <= CANVAS_H) {
        ctx!.moveTo(0, axY);
        ctx!.lineTo(CANVAS_W, axY);
      }
      if (axX >= 0 && axX <= CANVAS_W) {
        ctx!.moveTo(axX, 0);
        ctx!.lineTo(axX, CANVAS_H);
      }
      ctx!.stroke();
    };
    drawAxes("rgba(247, 244, 238, 0.55)", 2.2);
    drawAxes("rgba(28, 36, 25, 0.82)", 1);

    // Axis labels
    ctx.font = '12px "VT323", ui-monospace, monospace';
    ctx.fillStyle = "rgba(28, 36, 25, 0.92)";
    ctx.strokeStyle = "rgba(247, 244, 238, 0.85)";
    ctx.lineWidth = 2.5;
    if (axY >= 14 && axY <= CANVAS_H - 6) {
      ctx.strokeText("Re", CANVAS_W - 18, axY - 4);
      ctx.fillText("Re", CANVAS_W - 18, axY - 4);
    }
    if (axX >= 4 && axX <= CANVAS_W - 22) {
      ctx.strokeText("Im", axX + 4, 13);
      ctx.fillText("Im", axX + 4, 13);
    }
  }, [tape, activeTapeStep, view, showContours, showCuts]);

  const handleLoadIntoCalculator = () => {
    if (selectedTreeNode && onLoadProgram && (customRpn || isSubGateSelected)) {
      onLoadProgram(selectedTreeNode.subRpn);
      return;
    }
    if (usingActive) return;
    if (currentPreset.rpn && onLoadProgram) {
      onLoadProgram(currentPreset.rpn);
      return;
    }
    if (currentPreset.expr && onLoadExpression) {
      onLoadExpression(currentPreset.expr);
      return;
    }
    if (onLoadProgram) {
      const tokens = rpnTokens(targetNode, 20_000);
      if (tokens) onLoadProgram(tokens.join(""));
    }
  };

  const baseTitleLabel = customRpn
    ? `Transformed (${customRpn.length} tokens)`
    : usingActive && activeCircuit
      ? activeCircuit.label
      : currentPreset.label;
  const titleLabel =
    isSubGateSelected && selectedTreeNode
      ? `${selectedTreeNode.formula} [gate slice ${selectedTreeNode.start}..${selectedTreeNode.end - 1}]`
      : activeTapeStep !== null && tape
        ? `${baseTitleLabel} · gate ${activeTapeStep + 1}/${tape.gates.length}`
        : baseTitleLabel;
  const activeHint =
    sourceId === "active" && !activeCircuit && !customRpn
      ? "No 1-variable f(x) circuit on the stack — showing ln(x)."
      : customRpn
        ? `Live transformed circuit (K = ${customRpn.length}${gateTree?.hex ? `, skeleton ${gateTree.hex}` : ""}) · ${tape?.gates.length ?? 0} dynamic EML gates`
        : usingActive
          ? `Live active circuit (${activeCircuit?.label}) · ${tape?.gates.length ?? 0} dynamic EML gates`
          : currentPreset.note;

  return (
    <div className="ti-inspector">
      <div className="ti-manual-actions" role="group" aria-label="Domain coloring circuit source">
        <button
          type="button"
          className={sourceId === "active" ? "ti-chip ti-chip-small ti-chip-active" : "ti-chip ti-chip-small"}
          onClick={selectActive}
          title={
            activeCircuit
              ? `Plot active calculator circuit: ${activeCircuit.label}`
              : "Load an x-circuit (or expression in x) in the calculator to plot it live"
          }
        >
          Active circuit (f(x)){activeCircuit ? " ●" : ""}
        </button>
        {DOMAIN_PRESETS.map((preset) => (
          <button
            key={preset.id}
            type="button"
            className={
              sourceId === preset.id ? "ti-chip ti-chip-small ti-chip-active" : "ti-chip ti-chip-small"
            }
            onClick={() => selectPreset(preset)}
            title={preset.note}
          >
            {preset.label}
          </button>
        ))}
      </div>

      <div className="ti-manual-actions">
        <button
          type="button"
          className={showContours ? "ti-chip ti-chip-small ti-chip-active" : "ti-chip ti-chip-small"}
          aria-pressed={showContours}
          onClick={() => setShowContours((v) => !v)}
        >
          Contours
        </button>
        <button
          type="button"
          className={showCuts ? "ti-chip ti-chip-small ti-chip-active" : "ti-chip ti-chip-small"}
          aria-pressed={showCuts}
          onClick={() => setShowCuts((v) => !v)}
        >
          Cut overlay
        </button>
        <button type="button" className="ti-chip ti-chip-small" onClick={() => zoomBy(0.65)}>
          Zoom +
        </button>
        <button type="button" className="ti-chip ti-chip-small" onClick={() => zoomBy(1.5)}>
          Zoom −
        </button>
        <button type="button" className="ti-chip ti-chip-small" onClick={resetView}>
          Reset
        </button>
        {(!usingActive || customRpn || isSubGateSelected) && (onLoadProgram || onLoadExpression) ? (
          <button
            type="button"
            className="ti-chip ti-chip-small"
            onClick={handleLoadIntoCalculator}
          >
            {customRpn || isSubGateSelected ? "Load plotted gate into calculator" : "Load preset into calculator"}
          </button>
        ) : null}
      </div>

      <p className="ti-inspector-note">{activeHint}</p>

      <figure className="ti-svg-box">
        <figcaption>
          f(z) = {titleLabel} · Re [{formatAxisTick(view.xMin)}, {formatAxisTick(view.xMax)}] × Im [
          {formatAxisTick(view.yMin)}, {formatAxisTick(view.yMax)}]
        </figcaption>
        <canvas
          ref={canvasRef}
          width={CANVAS_W}
          height={CANVAS_H}
          className="ti-domain-canvas"
          role="img"
          aria-label={`Complex domain coloring of ${titleLabel}`}
          onWheel={(e) => {
            e.preventDefault();
            const rect = e.currentTarget.getBoundingClientRect();
            const fx = (e.clientX - rect.left) / Math.max(1, rect.width);
            const fy = (e.clientY - rect.top) / Math.max(1, rect.height);
            const cRe = view.xMin + fx * (view.xMax - view.xMin);
            const cIm = view.yMax - fy * (view.yMax - view.yMin);
            zoomBy(e.deltaY < 0 ? 0.8 : 1.25, cRe, cIm);
          }}
          onPointerDown={(e) => {
            dragRef.current = {
              startX: e.clientX,
              startY: e.clientY,
              startView: view,
              moved: false,
            };
            probeAtClient(e.clientX, e.clientY);
          }}
          onPointerMove={(e) => {
            const drag = dragRef.current;
            if (drag) {
              const dxPx = e.clientX - drag.startX;
              const dyPx = e.clientY - drag.startY;
              if (Math.hypot(dxPx, dyPx) > 4) drag.moved = true;
              if (drag.moved) {
                const rect = e.currentTarget.getBoundingClientRect();
                const scaleX = (drag.startView.xMax - drag.startView.xMin) / Math.max(1, rect.width);
                const scaleY = (drag.startView.yMax - drag.startView.yMin) / Math.max(1, rect.height);
                setView({
                  xMin: drag.startView.xMin - dxPx * scaleX,
                  xMax: drag.startView.xMax - dxPx * scaleX,
                  yMin: drag.startView.yMin + dyPx * scaleY,
                  yMax: drag.startView.yMax + dyPx * scaleY,
                });
                return;
              }
            }
            probeAtClient(e.clientX, e.clientY);
          }}
          onPointerUp={() => {
            dragRef.current = null;
          }}
          onPointerLeave={() => {
            dragRef.current = null;
            setHover(null);
          }}
        />
        <div className="ti-domain-legend" aria-hidden="true">
          <span className="ti-domain-wheel" />
          <span>hue = arg f(z) ∈ [−π, π) · dark = zero · bright = pole · white line = cut</span>
        </div>
      </figure>

      <div className="ti-inspector-stack ti-domain-readout" aria-live="polite">
        {hover ? (
          <>
            z = {formatC({ re: Number(hover.zRe.toFixed(4)), im: Number(hover.zIm.toFixed(4)) })} → f(z) ={" "}
            {formatC({ re: hover.fRe, im: hover.fIm })}
            {" · "}arg {formatArgRad(hover.arg)}
            {hover.singular ? ` · ${hover.singular}` : ""}
          </>
        ) : (
          "Hover or tap plot to inspect z = a + bi → f(z) = u + vi and arg ∈ [−π, π). Drag to pan, wheel to zoom."
        )}
      </div>

      {gateTree && selectedTreeNode ? (
        <div className="ti-gate-inspector">
          <p className="ti-inspector-note">
            <strong>Gate-by-Gate EML Tree &amp; Bit-Slice Inspector</strong> — click any gate in the tree or
            token strip below to highlight its exact bit-slice and plot how <code>f(z)</code> warps at that
            exact gate.
          </p>

          <div className="ti-manual-actions">
            <button
              type="button"
              className="ti-chip ti-chip-small"
              disabled={gateTree.xStepIds.length <= 1}
              onClick={() => {
                setPlayingGates(false);
                const idx = xStepIndex <= 0 ? gateTree.xStepIds.length - 1 : xStepIndex - 1;
                setSelectedNodeId(gateTree.xStepIds[idx]!);
              }}
            >
              ◀ Prev gate
            </button>
            <button
              type="button"
              className="ti-chip ti-chip-small"
              disabled={gateTree.xStepIds.length <= 1}
              onClick={() => {
                setPlayingGates(false);
                const idx =
                  xStepIndex < 0 || xStepIndex >= gateTree.xStepIds.length - 1 ? 0 : xStepIndex + 1;
                setSelectedNodeId(gateTree.xStepIds[idx]!);
              }}
            >
              Next gate ▶
            </button>
            <button
              type="button"
              className={playingGates ? "ti-chip ti-chip-small ti-chip-active" : "ti-chip ti-chip-small"}
              disabled={gateTree.xStepIds.length <= 1}
              onClick={() => setPlayingGates((p) => !p)}
            >
              {playingGates ? "Pause gates" : "Play gates"}
            </button>
            <button
              type="button"
              className={!isSubGateSelected ? "ti-chip ti-chip-small ti-chip-active" : "ti-chip ti-chip-small"}
              onClick={() => {
                setPlayingGates(false);
                setSelectedNodeId(null);
              }}
            >
              Root (full f)
            </button>
            {customRpnStack.length > 0 ? (
              <button type="button" className="ti-chip ti-chip-small" onClick={undoTransform}>
                Undo transform ({customRpnStack.length})
              </button>
            ) : null}
          </div>

          {gateTree.xStepIds.length > 1 ? (
            <label className="ti-inspector-slider">
              <span>
                x-Gate step {xStepIndex >= 0 ? xStepIndex + 1 : gateTree.xStepIds.length} /{" "}
                {gateTree.xStepIds.length} ·{" "}
                {selectedTreeNode.gateNumber !== null
                  ? `EML gate #${selectedTreeNode.gateNumber}`
                  : `leaf '${selectedTreeNode.token}'`}
                {" · "}slice [{selectedTreeNode.start}..{selectedTreeNode.end - 1}] (K_sub ={" "}
                {selectedTreeNode.subRpn.length}
                {selectedTreeNode.subHex ? `, ${selectedTreeNode.subHex}` : ""})
              </span>
              <input
                type="range"
                min={0}
                max={gateTree.xStepIds.length - 1}
                value={xStepIndex >= 0 ? xStepIndex : gateTree.xStepIds.length - 1}
                onChange={(e) => {
                  setPlayingGates(false);
                  const stepIdx = Number(e.target.value);
                  setSelectedNodeId(gateTree.xStepIds[stepIdx] ?? null);
                }}
              />
            </label>
          ) : null}

          <div className="ti-inspector-stack ti-gate-meta" aria-live="polite">
            <div>
              <strong>Plotted subtree:</strong> <code>{selectedTreeNode.formula}</code>{" "}
              {!selectedTreeNode.hasX ? "(constant — independent of z)" : ""}
            </div>
            <div>
              RPN slice: <code>{selectedTreeNode.subRpn}</code> · skeleton bits{" "}
              <code>{selectedTreeNode.subMaskBits}</code>
              {selectedTreeNode.subHex ? (
                <>
                  {" "}
                  (<code>{selectedTreeNode.subHex}</code>)
                </>
              ) : null}
            </div>
          </div>

          <div className="ti-gate-strip" role="group" aria-label="EML RPN and binary bit-slice strip">
            {gateTree.nodes.map((gn) => {
              const inSlice = gn.id >= selectedTreeNode.start && gn.id < selectedTreeNode.end;
              const isSel = gn.id === selectedTreeNode.id;
              const cls = [
                "ti-gate-tok",
                gn.kind === "x" ? "is-var" : gn.kind === "eml" ? "is-eml" : "is-one",
                inSlice ? "is-slice" : "",
                isSel ? "is-selected" : "",
              ]
                .filter(Boolean)
                .join(" ");
              return (
                <button
                  key={gn.id}
                  type="button"
                  className={cls}
                  aria-pressed={isSel}
                  title={`Token #${gn.id} (${gn.token} / bit ${gn.bit}) · ${gn.formula}`}
                  onClick={() => {
                    setPlayingGates(false);
                    setSelectedNodeId(gn.id);
                  }}
                >
                  <span className="ti-gate-tok-rpn">{gn.token}</span>
                  <span className="ti-gate-tok-bit">{gn.bit}</span>
                </button>
              );
            })}
          </div>

          <figure className="ti-svg-box ti-gate-tree-box">
            <figcaption>
              EML circuit tree (K = {gateTree.k}, {gateTree.gateCount} gates
              {gateTree.hex ? `, skeleton ${gateTree.hex}` : ""}) — click any node
            </figcaption>
            <svg
              viewBox={`0 0 ${gateTree.width} ${gateTree.height}`}
              className="ti-svg ti-gate-tree-svg"
              role="img"
              aria-label={`Interactive EML binary tree with ${gateTree.k} nodes`}
            >
              {gateTree.edges.map((edge) => {
                const parent = gateTree.nodes[edge.parentId]!;
                const child = gateTree.nodes[edge.childId]!;
                const inSlice =
                  parent.id >= selectedTreeNode.start &&
                  parent.id < selectedTreeNode.end &&
                  child.id >= selectedTreeNode.start &&
                  child.id < selectedTreeNode.end;
                return (
                  <line
                    key={`${edge.parentId}-${edge.childId}`}
                    x1={parent.x}
                    y1={parent.y}
                    x2={child.x}
                    y2={child.y}
                    className={inSlice ? "ti-gate-edge is-slice" : "ti-gate-edge"}
                  />
                );
              })}
              {gateTree.nodes.map((gn) => {
                const inSlice = gn.id >= selectedTreeNode.start && gn.id < selectedTreeNode.end;
                const isSel = gn.id === selectedTreeNode.id;
                const r = gateTree.k > 35 ? 6.2 : gateTree.k > 19 ? 7.6 : 9.5;
                const cls = [
                  "ti-gate-node",
                  gn.kind === "x" ? "is-var" : gn.kind === "eml" ? "is-eml" : "is-one",
                  inSlice ? "is-slice" : "",
                  isSel ? "is-selected" : "",
                ]
                  .filter(Boolean)
                  .join(" ");
                return (
                  <g
                    key={gn.id}
                    className={cls}
                    role="button"
                    tabIndex={0}
                    aria-label={`Inspect node ${gn.id}: ${gn.formula}`}
                    onClick={() => {
                      setPlayingGates(false);
                      setSelectedNodeId(gn.id);
                    }}
                    onKeyDown={(e) => {
                      if (e.key === "Enter" || e.key === " ") {
                        e.preventDefault();
                        setPlayingGates(false);
                        setSelectedNodeId(gn.id);
                      }
                    }}
                  >
                    <circle cx={gn.x} cy={gn.y} r={r} />
                    <text x={gn.x} y={gn.y + 3.5} textAnchor="middle">
                      {gn.token}
                    </text>
                  </g>
                );
              })}
            </svg>
          </figure>

          <p className="ti-inspector-note">
            <strong>Wrap with a bit-opcode</strong> (live complex composition):
          </p>
          <div className="ti-manual-actions">
            {GATE_QUICK_OPCODES.map((op) => {
              const disabled = gateTree.k + op.deltaBits > MAX_INSPECT_TREE_K;
              return (
                <button
                  key={op.id}
                  type="button"
                  className="ti-chip ti-chip-small"
                  disabled={disabled}
                  title={
                    disabled
                      ? `Needs K ${gateTree.k + op.deltaBits} (inspector cap K ${MAX_INSPECT_TREE_K})`
                      : `Wrap current circuit in ${op.label} (+${op.deltaBits} bits)`
                  }
                  onClick={() => {
                    const wrapped = wrapRpnWithOpcode(gateTree.rpn, op.id);
                    if (wrapped) pushTransformedRpn(wrapped);
                  }}
                >
                  {op.label} (+{op.deltaBits})
                </button>
              );
            })}
          </div>

          {tamariMoves.length > 0 ? (
            <>
              <p className="ti-inspector-note">
                <strong>Tamari tree rotations</strong> (same K = {gateTree.k} — watch branch cuts jump):
              </p>
              <div className="ti-manual-actions">
                {tamariMoves.map((mv) => (
                  <button
                    key={`${mv.parentId}-${mv.childId}-${mv.direction}`}
                    type="button"
                    className="ti-chip ti-chip-small"
                    title={`Tamari ${mv.direction} rotation at edge #${mv.childId}→#${mv.parentId} · ${mv.rpn}`}
                    onClick={() => pushTransformedRpn(mv.rpn)}
                  >
                    {mv.direction === "right" ? "↻" : "↺"} #{mv.childId}→#{mv.parentId}
                    {mv.hex ? ` · ${mv.hex}` : ""}
                  </button>
                ))}
              </div>
            </>
          ) : null}
        </div>
      ) : tape && tape.gates.length > 1 ? (
        <div className="ti-gate-inspector">
          <p className="ti-inspector-note">
            <strong>Gate-by-Gate Tape Stepper</strong> — step through all {tape.gates.length} dynamic{" "}
            <code>x</code>-dependent EML gates of <code>{baseTitleLabel}</code>:
          </p>
          <div className="ti-manual-actions">
            <button
              type="button"
              className="ti-chip ti-chip-small"
              onClick={() => {
                setPlayingGates(false);
                const cur = activeTapeStep ?? tape.gates.length - 1;
                setTapeGateStep(cur <= 0 ? tape.gates.length - 1 : cur - 1);
              }}
            >
              ◀ Prev gate
            </button>
            <button
              type="button"
              className="ti-chip ti-chip-small"
              onClick={() => {
                setPlayingGates(false);
                const cur = activeTapeStep ?? tape.gates.length - 1;
                setTapeGateStep(cur >= tape.gates.length - 1 ? 0 : cur + 1);
              }}
            >
              Next gate ▶
            </button>
            <button
              type="button"
              className={playingGates ? "ti-chip ti-chip-small ti-chip-active" : "ti-chip ti-chip-small"}
              onClick={() => setPlayingGates((p) => !p)}
            >
              {playingGates ? "Pause gates" : "Play gates"}
            </button>
            <button
              type="button"
              className={activeTapeStep === null ? "ti-chip ti-chip-small ti-chip-active" : "ti-chip ti-chip-small"}
              onClick={() => {
                setPlayingGates(false);
                setTapeGateStep(null);
              }}
            >
              Root (gate {tape.gates.length})
            </button>
          </div>
          <label className="ti-inspector-slider">
            <span>
              Tape gate {(activeTapeStep ?? tape.gates.length - 1) + 1} / {tape.gates.length}
            </span>
            <input
              type="range"
              min={0}
              max={tape.gates.length - 1}
              value={activeTapeStep ?? tape.gates.length - 1}
              onChange={(e) => {
                setPlayingGates(false);
                const idx = Number(e.target.value);
                setTapeGateStep(idx === tape.gates.length - 1 ? null : idx);
              }}
            />
          </label>
        </div>
      ) : null}
    </div>
  );
}

export function DomainColoring(props: DomainColoringProps) {
  return (
    <Fold summary="Complex domain coloring & branch cuts">
      <DomainColoringBody {...props} />
    </Fold>
  );
}
