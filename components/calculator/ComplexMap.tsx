import { useEffect, useMemo, useRef, useState } from "react";
import { binaryToRpn, maxBinaryProgram, minBinaryProgram, nextBinaryProgram } from "@/lib/eml/binary";
import { tamariNeighbors } from "@/lib/eml/binary-ops";
import { generateMinimalityCertificate, type MinimalityCertificate } from "@/lib/eml/certificate";
import { formatC } from "@/lib/eml/format";
import { evaluateReport, nodeFromRpn } from "@/lib/eml/node";
import { Fold } from "./widgets";

type MaxKOption = 11 | 13 | 15 | 17 | 19;
type ColorLens = "k" | "skew" | "opcode";
type OpcodeFamily = "exp" | "expMinus1" | "ln" | "eMinus" | "other";

type MapPoint = {
  k: number;
  bits: string;
  hex: string;
  rpn: string;
  re: number;
  im: number;
  label: string;
  /** Normalized position in [0, 1] from lowest binary (right-comb) to highest binary (left-tower) within its K. */
  skew: number;
  opcode: OpcodeFamily;
};

type TamariEdge = {
  x1: number;
  y1: number;
  x2: number;
  y2: number;
};

type ViewBox = {
  xMin: number;
  xMax: number;
  yMin: number;
  yMax: number;
};

const DEFAULT_VIEW: ViewBox = { xMin: -6, xMax: 8, yMin: -5, yMax: 5 };
const CANVAS_W = 420;
const CANVAS_H = 260;
const PAD = 18;

function classifyOpcode(bits: string): OpcodeFamily {
  if (bits.length > 6 && bits.startsWith("11") && bits.endsWith("0100")) return "ln";
  if (bits.length > 4 && bits.endsWith("1100")) return "expMinus1";
  if (bits.length > 4 && bits.startsWith("1") && bits.endsWith("100")) return "eMinus";
  if (bits.length > 2 && bits.endsWith("10")) return "exp";
  return "other";
}

type PlaneCacheEntry = {
  points: MapPoint[];
  total: number;
  finiteCount: number;
  edges: TamariEdge[];
};

const planeCache = new Map<MaxKOption, PlaneCacheEntry>();

function collectPlanePoints(maxK: MaxKOption): PlaneCacheEntry {
  const cached = planeCache.get(maxK);
  if (cached) return cached;

  const maxGates = (maxK - 1) >> 1;
  const points: MapPoint[] = [];
  const byBits = new Map<string, MapPoint>();
  const seen = new Set<string>();
  let total = 0;
  let finiteCount = 0;

  for (let n = 0; n <= maxGates; n += 1) {
    const k = 2 * n + 1;
    const lo = minBinaryProgram(n);
    const hi = maxBinaryProgram(n);
    const span = Number(hi - lo) || 1;
    let cur = lo;
    while (cur <= hi) {
      total += 1;
      const bits = cur.toString(2);
      const rpn = binaryToRpn(bits);
      const report = evaluateReport(nodeFromRpn(rpn.split("")));
      const { re, im } = report.value;
      if (Number.isFinite(re) && Number.isFinite(im) && !report.overflowed && !report.underflowed) {
        finiteCount += 1;
        // Keep everything within a wide radius so zoom-out reveals outer constellations.
        if (Math.abs(re) <= 200 && Math.abs(im) <= 200) {
          const key = `${re.toFixed(4)},${im.toFixed(4)}`;
          const pt: MapPoint = {
            k,
            bits,
            hex: `0x${cur.toString(16)}`,
            rpn,
            re,
            im,
            label: formatC({ re, im }),
            skew: n === 0 ? 0.5 : Math.min(1, Math.max(0, Number(cur - lo) / span)),
            opcode: classifyOpcode(bits),
          };
          if (maxK <= 13) byBits.set(bits, pt);
          if (!seen.has(key)) {
            seen.add(key);
            points.push(pt);
          }
        }
      }
      cur = cur === hi ? hi + BigInt(1) : nextBinaryProgram(cur + BigInt(1));
    }
  }

  const edges: TamariEdge[] = [];
  if (maxK <= 13) {
    for (const [bits, pt] of byBits) {
      if (bits.length < 5) continue;
      for (const mv of tamariNeighbors(bits)) {
        if (mv.direction !== "right") continue;
        const other = byBits.get(mv.bits);
        if (other) {
          edges.push({ x1: pt.re, y1: pt.im, x2: other.re, y2: other.im });
        }
      }
    }
  }

  const entry: PlaneCacheEntry = { points, total, finiteCount, edges };
  planeCache.set(maxK, entry);
  return entry;
}

function colorForPoint(pt: MapPoint, lens: ColorLens): string {
  if (lens === "k") {
    if (pt.k <= 7) return "#0f170d";
    if (pt.k <= 11) return "#1b3b18";
    if (pt.k <= 13) return "#1d4e89";
    if (pt.k <= 15) return "#5c2d91";
    if (pt.k <= 17) return "#8a3b12";
    return "#6d1b2d";
  }
  if (lens === "skew") {
    // Interpolate deep navy (right-comb, low binary) -> dark olive -> crimson (left-tower, high binary)
    const r = Math.round(20 + pt.skew * 145);
    const g = Math.round(52 + (1 - Math.abs(pt.skew - 0.5) * 2) * 38);
    const b = Math.round(135 - pt.skew * 105);
    return `rgb(${r}, ${g}, ${b})`;
  }
  switch (pt.opcode) {
    case "exp":
      return "#1d4e89";
    case "expMinus1":
      return "#8a1c1c";
    case "ln":
      return "#175e2b";
    case "eMinus":
      return "#6b3fa0";
    default:
      return "#283324";
  }
}

function toCanvasX(re: number, view: ViewBox): number {
  return PAD + ((re - view.xMin) / (view.xMax - view.xMin)) * (CANVAS_W - 2 * PAD);
}

function toCanvasY(im: number, view: ViewBox): number {
  return CANVAS_H - PAD - ((im - view.yMin) / (view.yMax - view.yMin)) * (CANVAS_H - 2 * PAD);
}

function fromCanvasX(px: number, view: ViewBox): number {
  return view.xMin + ((px - PAD) / (CANVAS_W - 2 * PAD)) * (view.xMax - view.xMin);
}

function fromCanvasY(py: number, view: ViewBox): number {
  return view.yMin + ((CANVAS_H - PAD - py) / (CANVAS_H - 2 * PAD)) * (view.yMax - view.yMin);
}

const K_PRESETS: ReadonlyArray<{ k: MaxKOption; label: string }> = [
  { k: 11, label: "K ≤ 11 (65)" },
  { k: 13, label: "K ≤ 13 (197)" },
  { k: 15, label: "K ≤ 15 (626)" },
  { k: 17, label: "K ≤ 17 (2,056)" },
  { k: 19, label: "K ≤ 19 (6,918)" },
];

type TargetPoint = { re: number; im: number; label: string };

const TARGET_PRESETS: ReadonlyArray<TargetPoint> = [
  { re: Math.PI, im: 0, label: "π" },
  { re: (1 + Math.sqrt(5)) / 2, im: 0, label: "φ" },
  { re: Math.SQRT2, im: 0, label: "√2" },
  { re: 0, im: 1, label: "i" },
  { re: 0.5772156649015329, im: 0, label: "γ" },
  { re: Math.exp(Math.PI), im: 0, label: "e^π" },
];

function parseComplexTarget(raw: string): TargetPoint | null {
  const s = raw.trim().replace(/\s+/g, "").replace(/−/g, "-").toLowerCase();
  if (!s) return null;
  const named: Record<string, TargetPoint> = {
    pi: TARGET_PRESETS[0]!,
    "π": TARGET_PRESETS[0]!,
    phi: TARGET_PRESETS[1]!,
    "φ": TARGET_PRESETS[1]!,
    sqrt2: TARGET_PRESETS[2]!,
    "√2": TARGET_PRESETS[2]!,
    i: TARGET_PRESETS[3]!,
    "-i": { re: 0, im: -1, label: "−i" },
    gamma: TARGET_PRESETS[4]!,
    "γ": TARGET_PRESETS[4]!,
    e: { re: Math.E, im: 0, label: "e" },
    "e^pi": TARGET_PRESETS[5]!,
    "e^π": TARGET_PRESETS[5]!,
  };
  if (named[s]) return named[s]!;
  // Pure real number
  if (/^[+-]?(\d+(\.\d*)?|\.\d+)(e[+-]?\d+)?$/.test(s)) {
    const re = Number(s);
    return Number.isFinite(re) ? { re, im: 0, label: raw.trim() } : null;
  }
  // Pure imaginary like 3i, -2.5i, +i
  const pureIm = /^([+-]?(?:\d+(?:\.\d*)?|\.\d+)?)(i)$/.exec(s);
  if (pureIm) {
    const coef = pureIm[1];
    const im = coef === "" || coef === "+" ? 1 : coef === "-" ? -1 : Number(coef);
    return Number.isFinite(im) ? { re: 0, im, label: raw.trim() } : null;
  }
  // Full a+bi or a-bi
  const full = /^([+-]?(?:\d+(?:\.\d*)?|\.\d+))([+-](?:\d+(?:\.\d*)?|\.\d+)?)i$/.exec(s);
  if (full) {
    const re = Number(full[1]);
    const c = full[2];
    const im = c === "+" ? 1 : c === "-" ? -1 : Number(c);
    return Number.isFinite(re) && Number.isFinite(im) ? { re, im, label: raw.trim() } : null;
  }
  return null;
}

function ComplexMapBody({ onLoadProgram }: { onLoadProgram?: (program: string) => void }) {
  const [maxK, setMaxK] = useState<MaxKOption>(11);
  const [lens, setLens] = useState<ColorLens>("k");
  const [showTamari, setShowTamari] = useState(false);
  const [view, setView] = useState<ViewBox>(DEFAULT_VIEW);
  const [selected, setSelected] = useState<{ pt: MapPoint; dist: number } | null>(null);
  const [hovered, setHovered] = useState<MapPoint | null>(null);
  const [targetInput, setTargetInput] = useState("");
  const [target, setTarget] = useState<TargetPoint | null>(null);
  const [cert, setCert] = useState<MinimalityCertificate | null>(null);

  const canvasRef = useRef<HTMLCanvasElement | null>(null);
  const dragRef = useRef<{ startX: number; startY: number; startView: ViewBox; moved: boolean } | null>(null);

  const data = useMemo(() => collectPlanePoints(maxK), [maxK]);

  const nearestToTarget = useMemo(() => {
    if (!target) return [];
    const scored = data.points.map((pt) => ({
      pt,
      dist: Math.hypot(pt.re - target.re, pt.im - target.im),
    }));
    scored.sort((a, b) => a.dist - b.dist || a.pt.k - b.pt.k);
    return scored.slice(0, 3);
  }, [data.points, target]);

  const jumpToTarget = (pt: TargetPoint) => {
    setTarget(pt);
    setTargetInput(pt.label);
    // Compute comfortable zoom box around target + closest hits
    const scored = data.points
      .map((p) => Math.hypot(p.re - pt.re, p.im - pt.im))
      .sort((a, b) => a - b);
    const radius = Math.max(0.6, Math.min(8, (scored[2] ?? 2) * 1.8));
    setView({
      xMin: pt.re - radius * 1.4,
      xMax: pt.re + radius * 1.4,
      yMin: pt.im - radius,
      yMax: pt.im + radius,
    });
  };

  const inViewCount = useMemo(() => {
    let c = 0;
    for (const pt of data.points) {
      if (pt.re >= view.xMin && pt.re <= view.xMax && pt.im >= view.yMin && pt.im <= view.yMax) {
        c += 1;
      }
    }
    return c;
  }, [data.points, view]);

  useEffect(() => {
    const canvas = canvasRef.current;
    if (!canvas) return;
    if (typeof navigator !== "undefined" && /jsdom/i.test(navigator.userAgent)) return;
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
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);

    // LCD green backdrop
    ctx.fillStyle = "#9bb88c";
    ctx.fillRect(0, 0, CANVAS_W, CANVAS_H);

    // Axes
    const axY = toCanvasY(0, view);
    const axX = toCanvasX(0, view);
    ctx.strokeStyle = "rgba(28, 36, 25, 0.35)";
    ctx.lineWidth = 1;
    ctx.beginPath();
    if (axY >= PAD && axY <= CANVAS_H - PAD) {
      ctx.moveTo(PAD, axY);
      ctx.lineTo(CANVAS_W - PAD, axY);
    }
    if (axX >= PAD && axX <= CANVAS_W - PAD) {
      ctx.moveTo(axX, PAD);
      ctx.lineTo(axX, CANVAS_H - PAD);
    }
    ctx.stroke();

    // Axis labels
    ctx.fillStyle = "rgba(28, 36, 25, 0.65)";
    ctx.font = '11px "VT323", ui-monospace, monospace';
    if (axY >= PAD + 8 && axY <= CANVAS_H - PAD) ctx.fillText("Re", CANVAS_W - PAD - 14, axY - 4);
    if (axX >= PAD && axX <= CANVAS_W - PAD - 14) ctx.fillText("Im", axX + 4, PAD + 10);

    // Tamari associahedron edges (for K <= 13)
    if (showTamari && data.edges.length > 0) {
      ctx.strokeStyle = "rgba(28, 36, 25, 0.22)";
      ctx.lineWidth = 0.9;
      ctx.beginPath();
      for (const e of data.edges) {
        const x1 = toCanvasX(e.x1, view);
        const y1 = toCanvasY(e.y1, view);
        const x2 = toCanvasX(e.x2, view);
        const y2 = toCanvasY(e.y2, view);
        if (
          (x1 < -40 && x2 < -40) ||
          (x1 > CANVAS_W + 40 && x2 > CANVAS_W + 40) ||
          (y1 < -40 && y2 < -40) ||
          (y1 > CANVAS_H + 40 && y2 > CANVAS_H + 40)
        ) {
          continue;
        }
        ctx.moveTo(x1, y1);
        ctx.lineTo(x2, y2);
      }
      ctx.stroke();
    }

    // Points
    for (const pt of data.points) {
      if (pt.re < view.xMin || pt.re > view.xMax || pt.im < view.yMin || pt.im > view.yMax) continue;
      const cx = toCanvasX(pt.re, view);
      const cy = toCanvasY(pt.im, view);
      const r = pt.k <= 7 ? 4.2 : pt.k <= 11 ? 3.0 : pt.k <= 15 ? 2.1 : 1.5;
      ctx.fillStyle = colorForPoint(pt, lens);
      ctx.beginPath();
      ctx.arc(cx, cy, r, 0, Math.PI * 2);
      ctx.fill();
    }

    // Highlight hovered / selected
    const drawHighlight = (pt: MapPoint, ringColor: string, radius: number) => {
      const cx = toCanvasX(pt.re, view);
      const cy = toCanvasY(pt.im, view);
      ctx!.strokeStyle = ringColor;
      ctx!.lineWidth = 2;
      ctx!.beginPath();
      ctx!.arc(cx, cy, radius, 0, Math.PI * 2);
      ctx!.stroke();
    };
    if (hovered) drawHighlight(hovered, "#1c2419", 6);
    if (selected) drawHighlight(selected.pt, "#f7f4ee", 6.5);

    // Draw target crosshair & rings around top-3 nearest Catalan programs
    if (target) {
      const tx = toCanvasX(target.re, view);
      const ty = toCanvasY(target.im, view);
      ctx.strokeStyle = "#8a1c1c";
      ctx.lineWidth = 1.6;
      ctx.beginPath();
      ctx.moveTo(tx - 8, ty);
      ctx.lineTo(tx + 8, ty);
      ctx.moveTo(tx, ty - 8);
      ctx.lineTo(tx, ty + 8);
      ctx.stroke();

      nearestToTarget.forEach((m, idx) => {
        const mx = toCanvasX(m.pt.re, view);
        const my = toCanvasY(m.pt.im, view);
        ctx!.strokeStyle = idx === 0 ? "#8a1c1c" : "#1d4e89";
        ctx!.lineWidth = idx === 0 ? 2 : 1.4;
        ctx!.beginPath();
        ctx!.arc(mx, my, 6 + idx * 1.2, 0, Math.PI * 2);
        ctx!.stroke();
      });
    }
  }, [data, lens, showTamari, view, hovered, selected, target, nearestToTarget]);

  const zoomBy = (factor: number, centerRe?: number, centerIm?: number) => {
    setView((v) => {
      const cRe = centerRe ?? (v.xMin + v.xMax) / 2;
      const cIm = centerIm ?? (v.yMin + v.yMax) / 2;
      const halfW = ((v.xMax - v.xMin) / 2) * factor;
      const halfH = ((v.yMax - v.yMin) / 2) * factor;
      if (halfW < 1e-4 || halfW > 200) return v;
      return {
        xMin: cRe - halfW,
        xMax: cRe + halfW,
        yMin: cIm - halfH,
        yMax: cIm + halfH,
      };
    });
  };

  const findNearest = (clientX: number, clientY: number): { pt: MapPoint; dist: number; pxDist: number } | null => {
    const canvas = canvasRef.current;
    if (!canvas) return null;
    const rect = canvas.getBoundingClientRect();
    const px = ((clientX - rect.left) / Math.max(1, rect.width)) * CANVAS_W;
    const py = ((clientY - rect.top) / Math.max(1, rect.height)) * CANVAS_H;
    const targetRe = fromCanvasX(px, view);
    const targetIm = fromCanvasY(py, view);

    let best: MapPoint | null = null;
    let bestD2 = Infinity;
    for (const pt of data.points) {
      const dr = pt.re - targetRe;
      const di = pt.im - targetIm;
      const d2 = dr * dr + di * di;
      if (d2 < bestD2) {
        bestD2 = d2;
        best = pt;
      }
    }
    if (!best) return null;
    const bx = toCanvasX(best.re, view);
    const by = toCanvasY(best.im, view);
    return { pt: best, dist: Math.sqrt(bestD2), pxDist: Math.hypot(bx - px, by - py) };
  };

  return (
    <div className="ti-inspector">
      <div className="ti-manual-actions">
        {K_PRESETS.map((preset) => (
          <button
            key={preset.k}
            type="button"
            className={maxK === preset.k ? "ti-chip ti-chip-active" : "ti-chip"}
            onClick={() => setMaxK(preset.k)}
          >
            {preset.label}
          </button>
        ))}
      </div>

      <div className="ti-manual-actions">
        <button
          type="button"
          className={lens === "k" ? "ti-chip ti-chip-small ti-chip-active" : "ti-chip ti-chip-small"}
          onClick={() => setLens("k")}
        >
          Color: K
        </button>
        <button
          type="button"
          className={lens === "skew" ? "ti-chip ti-chip-small ti-chip-active" : "ti-chip ti-chip-small"}
          onClick={() => setLens("skew")}
        >
          Color: binary skew
        </button>
        <button
          type="button"
          className={lens === "opcode" ? "ti-chip ti-chip-small ti-chip-active" : "ti-chip ti-chip-small"}
          onClick={() => setLens("opcode")}
        >
          Color: opcode
        </button>
        <button
          type="button"
          className={showTamari && maxK <= 13 ? "ti-chip ti-chip-small ti-chip-active" : "ti-chip ti-chip-small"}
          disabled={maxK > 13}
          title={maxK > 13 ? "Tamari edges overlay is shown for K ≤ 13" : "Overlay single-rotation Tamari edges"}
          onClick={() => setShowTamari((v) => !v)}
        >
          Tamari edges
        </button>
        <button type="button" className="ti-chip ti-chip-small" onClick={() => zoomBy(0.65)}>
          Zoom +
        </button>
        <button type="button" className="ti-chip ti-chip-small" onClick={() => zoomBy(1.5)}>
          Zoom −
        </button>
        <button type="button" className="ti-chip ti-chip-small" onClick={() => setView(DEFAULT_VIEW)}>
          Reset
        </button>
      </div>

      <div className="ti-manual-actions">
        <input
          type="text"
          className="ti-field ti-bin-input"
          aria-label="Jump to complex target a+bi"
          value={targetInput}
          onChange={(e) => setTargetInput(e.target.value)}
          onKeyDown={(e) => {
            if (e.key === "Enter") {
              const parsed = parseComplexTarget(targetInput);
              if (parsed) jumpToTarget(parsed);
            }
          }}
          placeholder="Jump to target (e.g. π, 1+2i, φ)"
        />
        <button
          type="button"
          className="ti-chip ti-chip-small"
          onClick={() => {
            const parsed = parseComplexTarget(targetInput);
            if (parsed) jumpToTarget(parsed);
          }}
        >
          Jump
        </button>
        {TARGET_PRESETS.map((preset) => (
          <button
            key={preset.label}
            type="button"
            className={target?.label === preset.label ? "ti-chip ti-chip-small ti-chip-active" : "ti-chip ti-chip-small"}
            onClick={() => jumpToTarget(preset)}
          >
            {preset.label}
          </button>
        ))}
        {target ? (
          <button
            type="button"
            className="ti-chip ti-chip-small"
            onClick={() => {
              setTarget(null);
              setTargetInput("");
              setView(DEFAULT_VIEW);
            }}
          >
            Clear
          </button>
        ) : null}
      </div>

      {target && nearestToTarget.length > 0 ? (
        <div className="ti-manual-actions" aria-live="polite">
          {nearestToTarget.map((m, idx) => (
            <button
              key={m.pt.rpn}
              type="button"
              className="ti-chip ti-chip-small"
              title={`Closest #${idx + 1} to ${target.label}: ${m.pt.label} · K ${m.pt.k} · ${m.pt.hex}`}
              onClick={() => {
                setSelected(m);
                onLoadProgram?.(m.pt.rpn);
              }}
            >
              #{idx + 1} {m.pt.hex} (K {m.pt.k}) · Δ{m.dist < 0.001 ? m.dist.toExponential(1) : m.dist.toFixed(3)}
            </button>
          ))}
        </div>
      ) : null}

      <p className="ti-inspector-note">
        Showing {inViewCount} of {data.points.length} distinct finite values ({data.total} Catalan trees) in [{view.xMin.toFixed(1)}, {view.xMax.toFixed(1)}] × [{view.yMin.toFixed(1)}i, {view.yMax.toFixed(1)}i]. Drag to pan, wheel to zoom, click anywhere to snap to the nearest binary program.
      </p>

      <figure className="ti-svg-box">
        <figcaption>
          Catalan constellation in ℂ · Re horizontal, Im vertical
          {lens === "opcode" ? " · blue exp · red exp−1 · green ln · purple e−X" : ""}
          {lens === "skew" ? " · navy right-comb → crimson left-tower" : ""}
        </figcaption>
        <canvas
          ref={canvasRef}
          width={CANVAS_W}
          height={CANVAS_H}
          className="ti-constellation-canvas"
          role="img"
          aria-label={`Interactive complex plane constellation of ${data.points.length} EML circuits`}
          onWheel={(e) => {
            e.preventDefault();
            const rect = e.currentTarget.getBoundingClientRect();
            const px = ((e.clientX - rect.left) / Math.max(1, rect.width)) * CANVAS_W;
            const py = ((e.clientY - rect.top) / Math.max(1, rect.height)) * CANVAS_H;
            zoomBy(e.deltaY < 0 ? 0.8 : 1.25, fromCanvasX(px, view), fromCanvasY(py, view));
          }}
          onPointerDown={(e) => {
            dragRef.current = {
              startX: e.clientX,
              startY: e.clientY,
              startView: view,
              moved: false,
            };
          }}
          onPointerMove={(e) => {
            const drag = dragRef.current;
            if (drag) {
              const dx = e.clientX - drag.startX;
              const dy = e.clientY - drag.startY;
              if (Math.hypot(dx, dy) > 4) drag.moved = true;
              if (drag.moved) {
                const rect = e.currentTarget.getBoundingClientRect();
                const scaleX = (drag.startView.xMax - drag.startView.xMin) / Math.max(1, rect.width);
                const scaleY = (drag.startView.yMax - drag.startView.yMin) / Math.max(1, rect.height);
                setView({
                  xMin: drag.startView.xMin - dx * scaleX,
                  xMax: drag.startView.xMax - dx * scaleX,
                  yMin: drag.startView.yMin + dy * scaleY,
                  yMax: drag.startView.yMax + dy * scaleY,
                });
                return;
              }
            }
            const hit = findNearest(e.clientX, e.clientY);
            setHovered(hit && hit.pxDist <= 14 ? hit.pt : null);
          }}
          onPointerUp={(e) => {
            const drag = dragRef.current;
            dragRef.current = null;
            if (drag?.moved) return;
            const hit = findNearest(e.clientX, e.clientY);
            if (hit) {
              setSelected({ pt: hit.pt, dist: hit.dist });
              onLoadProgram?.(hit.pt.rpn);
            }
          }}
          onPointerLeave={() => {
            dragRef.current = null;
            setHovered(null);
          }}
        />
      </figure>

      {hovered ? (
        <p className="ti-inspector-note">
          Hover: {hovered.label} · K {hovered.k} · {hovered.hex} ({hovered.opcode})
        </p>
      ) : null}

      {selected ? (
        <p className="ti-inspector-stack" aria-live="polite">
          Loaded {selected.pt.label} · K {selected.pt.k} · {selected.pt.hex} ({selected.pt.rpn})
          {selected.dist > 1e-4 ? ` · Δ${selected.dist.toFixed(3)}` : ""}
        </p>
      ) : null}

      <div className="ti-proof">
        <p className="ti-inspector-note">
          <strong>Live minimality certifier</strong> (directed-rounding ball arithmetic over every Catalan tree):
        </p>
        <div className="ti-manual-actions">
          <button
            type="button"
            className="ti-chip"
            onClick={() => setCert(generateMinimalityCertificate("0", 0, 0, 5, 80))}
          >
            Prove 0 ∉ K ≤ 5
          </button>
          <button
            type="button"
            className="ti-chip"
            onClick={() => setCert(generateMinimalityCertificate("0", 0, 0, 7, 80))}
          >
            Verify 0 unique at K ≤ 7
          </button>
          <button
            type="button"
            className="ti-chip"
            onClick={() => setCert(generateMinimalityCertificate("−1", -1, 0, 9, 80))}
          >
            Prove −1 ∉ K ≤ 9
          </button>
        </div>
        {cert ? (
          <p className="ti-inspector-stack" aria-live="polite">
            Target {cert.targetLabel} (K ≤ {cert.maxK}): {cert.totalPrograms}/{cert.expectedPrograms} trees · {cert.counts["ball-separated"]} ball-separated · {cert.counts["exact-infinite"]} inf · {cert.counts.indeterminate} indet · {cert.exactHits.length} hits · {cert.openPrograms.length} open
            {cert.provedAbsent ? " → PROVED ABSENT" : cert.openPrograms.length === 0 && cert.exactHits.length > 0 ? ` → UNIQUE HIT ${cert.exactHits.map((h) => h.hex).join(", ")}` : ""}
          </p>
        ) : null}
      </div>
    </div>
  );
}

export function ComplexMap({ onLoadProgram }: { onLoadProgram?: (program: string) => void }) {
  return (
    <Fold summary="Complex-plane map & minimality certifier">
      <ComplexMapBody onLoadProgram={onLoadProgram} />
    </Fold>
  );
}
