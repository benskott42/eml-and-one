import { useEffect, useMemo, useRef, useState } from "react";
import Decimal from "decimal.js";
import {
  engineEnclose,
  type BallCompOut,
  type BallEncloseResult,
  type BallOut,
  type BallValue,
} from "@/lib/eml/ball-engine";
import { structuralRefusal } from "@/lib/eml/ball-report";
import { type C } from "@/lib/eml/complex";
import { EmlLimitError, substituteFields, type Node } from "@/lib/eml/node";

export const PRECISIONS = [40, 80, 120, 240, 480] as const;
export type PrecisionOption = (typeof PRECISIONS)[number];

const BOUND_WORK_PREC = 600;
const D_FLOOR = Decimal.clone({ precision: BOUND_WORK_PREC, rounding: Decimal.ROUND_FLOOR, minE: -9e15, maxE: 9e15 });
const D_CEIL = Decimal.clone({ precision: BOUND_WORK_PREC, rounding: Decimal.ROUND_CEIL, minE: -9e15, maxE: 9e15 });
const D_MID = Decimal.clone({ precision: BOUND_WORK_PREC, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });

type RationalQ = { n: bigint; d: bigint };
type CompWithQ = BallCompOut & { q?: RationalQ };

type CompStatus = "exact" | "pi-multiple" | "0-bound" | "bounded" | "non-finite";

type AnalyzedComp = {
  status: CompStatus;
  statusLabel: string;
  centerShort: string;
  centerFull: string;
  radiusShort: string;
  radiusFull: string;
  digitsLabel: string;
  lo: Decimal | null;
  hi: Decimal | null;
  finite: boolean;
  piQ: RationalQ | null;
  containsZero: boolean;
  boundN: number | null;
  certifiedDigits: number | null;
};

type EvalSnapshot = {
  key: string;
  precision: PrecisionOption;
  words: boolean;
  result: BallEncloseResult;
  evalMs: number;
};

function hasUnboundVars(
  node: Node,
  bound?: Record<string, C>,
  boundNodes?: Record<string, Node>,
): boolean {
  const seen = new Set<Node>();
  const stack: Node[] = [node];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur || seen.has(cur)) continue;
    seen.add(cur);
    if (cur.type === "var") {
      if (boundNodes?.[cur.name]) continue;
      if (bound?.[cur.name]) continue;
      return true;
    }
    if (cur.type === "eml") {
      stack.push(cur.a, cur.b);
    }
  }
  return false;
}

function readPiMultiple(comp: BallCompOut): RationalQ | null {
  const q = (comp as CompWithQ).q;
  if (!q || typeof q.n !== "bigint" || typeof q.d !== "bigint" || q.d <= BigInt(0)) {
    return null;
  }
  return q;
}

function formatPiQ(q: RationalQ): string {
  if (q.n === BigInt(0)) return "0";
  const neg = q.n < BigInt(0);
  const absN = neg ? -q.n : q.n;
  const sign = neg ? "−" : "";
  if (q.d === BigInt(1)) {
    return absN === BigInt(1) ? `${sign}π` : `${sign}${absN.toString()}π`;
  }
  return absN === BigInt(1) ? `${sign}π/${q.d.toString()}` : `${sign}(${absN.toString()}/${q.d.toString()})π`;
}

function formatSci(expStr: string): string {
  return expStr.replace(/\.?0+e/, "e").replace("e+", "×10^").replace("e-", "×10^−");
}

function formatCenter(v: Decimal): string {
  if (v.isNaN()) return "NaN";
  if (!v.isFinite()) return v.isNeg() ? "−∞" : "+∞";
  if (v.isZero()) return v.isNeg() ? "−0" : "0";
  const sign = v.isNeg() ? "−" : "";
  const abs = v.abs();
  if (abs.isInt() && abs.e < 20) {
    return sign + new D_MID(abs).toFixed(0);
  }
  if (abs.lt("1e12") && abs.gte("1e-5")) {
    return sign + abs.toSignificantDigits(16, Decimal.ROUND_HALF_UP).toString();
  }
  return sign + formatSci(abs.toExponential(11, Decimal.ROUND_HALF_UP));
}

function formatRadius(r: Decimal): string {
  if (r.isNaN()) return "NaN";
  if (!r.isFinite()) return "∞";
  if (r.isZero()) return "0";
  return formatSci(r.toExponential(2, Decimal.ROUND_CEIL));
}

function formatDecimalExact(v: Decimal): string {
  if (v.isNaN()) return "NaN";
  if (!v.isFinite()) return v.isNeg() ? "-Infinity" : "Infinity";
  if (v.isZero()) return v.isNeg() ? "-0" : "0";
  return v.toString();
}

function analyzeComponent(comp: BallCompOut, precision: number): AnalyzedComp {
  const centerFull = formatDecimalExact(comp.v);
  const radiusFull = formatDecimalExact(comp.r);
  const piQ = readPiMultiple(comp);

  if (comp.v.isNaN() || !comp.v.isFinite() || !comp.r.isFinite()) {
    const exactInf = comp.exact && !comp.v.isFinite() && !comp.v.isNaN();
    return {
      status: exactInf ? "exact" : "non-finite",
      statusLabel: exactInf ? "exact" : "non-finite",
      centerShort: comp.v.isNaN() ? "NaN" : comp.v.isNeg() ? "−∞" : "+∞",
      centerFull,
      radiusShort: exactInf ? "0" : formatRadius(comp.r),
      radiusFull,
      digitsLabel: exactInf ? "exact" : "undecided",
      lo: null,
      hi: null,
      finite: false,
      piQ,
      containsZero: false,
      boundN: null,
      certifiedDigits: null,
    };
  }

  if (comp.exact) {
    return {
      status: "exact",
      statusLabel: "exact",
      centerShort: formatCenter(comp.v),
      centerFull,
      radiusShort: "0",
      radiusFull: "0",
      digitsLabel: "exact",
      lo: comp.v,
      hi: comp.v,
      finite: true,
      piQ,
      containsZero: comp.v.isZero(),
      boundN: null,
      certifiedDigits: null,
    };
  }

  const lo = new D_FLOOR(comp.v).sub(new D_FLOOR(comp.r));
  const hi = new D_CEIL(comp.v).add(new D_CEIL(comp.r));
  const containsZero = lo.lte(0) && hi.gte(0);
  const centerShort = formatCenter(comp.v);
  const radiusShort = formatRadius(comp.r);

  if (!containsZero) {
    const mid = new D_MID(lo).add(hi).div(2);
    const half = new D_MID(hi).sub(lo).div(2);
    const rawDigits = half.isZero() ? precision : Math.max(0, Math.floor(mid.abs().div(half).log(10).toNumber()));
    const certifiedDigits = Math.min(precision, rawDigits);
    return {
      status: piQ ? "pi-multiple" : "bounded",
      statusLabel: piQ ? `π-multiple (${formatPiQ(piQ)})` : "bounded",
      centerShort,
      centerFull,
      radiusShort,
      radiusFull,
      digitsLabel: `~${certifiedDigits} digits`,
      lo,
      hi,
      finite: true,
      piQ,
      containsZero: false,
      boundN: null,
      certifiedDigits,
    };
  }

  const top = Decimal.max(lo.abs(), hi.abs());
  const boundN = top.isZero() ? precision : -top.e - 1;
  return {
    status: piQ ? "pi-multiple" : boundN >= 1 ? "0-bound" : "bounded",
    statusLabel: piQ
      ? `π-multiple (${formatPiQ(piQ)})`
      : boundN >= 1
        ? "0-bound"
        : "bounded (contains 0)",
    centerShort,
    centerFull,
    radiusShort,
    radiusFull,
    digitsLabel: boundN >= 1 ? `|·| < 10^−${boundN}` : "0 in interval",
    lo,
    hi,
    finite: true,
    piQ,
    containsZero: true,
    boundN,
    certifiedDigits: boundN >= 1 ? boundN : 0,
  };
}

function runBallEnclosure(
  node: Node,
  bound: Record<string, C> | undefined,
  boundNodes: Record<string, Node> | undefined,
  precision: PrecisionOption,
  words: boolean,
): EvalSnapshot {
  const key = `${node.id}:${precision}:${words ? "w" : "g"}`;
  const target = boundNodes && Object.keys(boundNodes).length > 0 ? substituteFields(node, boundNodes) : node;
  const refusal = structuralRefusal(target);
  const t0 = performance.now();
  if (refusal) {
    return {
      key,
      precision,
      words,
      result: { ok: false, reason: `structural:${refusal}` },
      evalMs: performance.now() - t0,
    };
  }
  const env: Record<string, BallValue> = bound ?? {};
  try {
    const result = engineEnclose(target, env, precision, {
      maxNodes: 80_000,
      deadline: t0 + 5_000,
      words,
    });
    return { key, precision, words, result, evalMs: performance.now() - t0 };
  } catch (err) {
    const reason =
      err instanceof EmlLimitError
        ? err.message
        : err instanceof Error && err.message
          ? err.message
          : "enclosure failed";
    return { key, precision, words, result: { ok: false, reason }, evalMs: performance.now() - t0 };
  }
}

function radiusToPx(r: Decimal): number {
  if (r.isZero()) return 0;
  const negExp = -r.abs().log(10).toNumber();
  if (!Number.isFinite(negExp)) return 0;
  if (negExp <= 0) return 62;
  const stops: Array<[number, number]> = [
    [0, 62],
    [40, 52],
    [80, 42],
    [120, 33],
    [240, 20],
    [480, 8],
    [640, 4],
  ];
  for (let i = 1; i < stops.length; i += 1) {
    const [e0, p0] = stops[i - 1]!;
    const [e1, p1] = stops[i]!;
    if (negExp <= e1) {
      const t = (negExp - e0) / (e1 - e0);
      return p0 + t * (p1 - p0);
    }
  }
  return 4;
}

function buildCertificateText(
  snapshot: EvalSnapshot,
  analyzed: Array<{ re: AnalyzedComp; im: AnalyzedComp }>,
): string {
  const modeLabel = snapshot.words ? "OP_WORDS (words=true)" : "Plain gates (words=false)";
  const timeLabel = `${snapshot.evalMs.toFixed(1)} ms`;
  if (!snapshot.result.ok) {
    return [
      "EML Ball Enclosure Certificate",
      `Mode: ${modeLabel} | Precision: ${snapshot.precision} digits | Eval: ${timeLabel}`,
      `Status: Refused (${snapshot.result.reason})`,
    ].join("\n");
  }
  const header = [
    "EML Ball Enclosure Certificate",
    `Mode: ${modeLabel} | Precision: ${snapshot.precision} digits | Candidates: ${snapshot.result.balls.length} | ln0: ${snapshot.result.ln0} | Eval: ${timeLabel}`,
  ];
  const lines = analyzed.map((cand, idx) => {
    const fmtPart = (label: "Re" | "Im", p: AnalyzedComp) => {
      if (!p.finite) return `  ${label} [${p.statusLabel}]: ${p.centerFull}`;
      if (p.status === "exact") return `  ${label} [exact]: ${p.centerFull} ± 0`;
      const loStr = p.lo ? formatDecimalExact(p.lo) : "?";
      const hiStr = p.hi ? formatDecimalExact(p.hi) : "?";
      return `  ${label} [${p.statusLabel}, ${p.digitsLabel}]: ${p.centerFull} ± ${p.radiusFull} (interval [${loStr}, ${hiStr}])`;
    };
    return [`Candidate ${idx + 1}:`, fmtPart("Re", cand.re), fmtPart("Im", cand.im)].join("\n");
  });
  return [...header, ...lines].join("\n");
}

function BallEnclosureSvg({
  balls,
  analyzed,
  precision,
}: {
  balls: BallOut[];
  analyzed: Array<{ re: AnalyzedComp; im: AnalyzedComp }>;
  precision: number;
}) {
  const SVG_W = 420;
  const SVG_H = 172;
  const PAD_X = 28;
  const PAD_Y = 20;

  const finiteItems = useMemo(
    () =>
      balls
        .map((b, idx) => ({ ball: b, analysis: analyzed[idx]!, index: idx + 1 }))
        .filter((item) => item.analysis.re.finite && item.analysis.im.finite),
    [balls, analyzed],
  );
  const nonFiniteCount = balls.length - finiteItems.length;

  if (finiteItems.length === 0) {
    return (
      <figure className="ti-svg-box">
        <figcaption>Local (Re, Im) enclosure · {nonFiniteCount} non-finite candidate(s)</figcaption>
        <svg viewBox={`0 0 ${SVG_W} ${SVG_H}`} className="ti-svg" role="img" aria-label="Non-finite ball enclosure">
          <line x1={PAD_X} y1={SVG_H / 2} x2={SVG_W - PAD_X} y2={SVG_H / 2} className="ti-svg-edge" />
          <line x1={SVG_W / 2} y1={PAD_Y} x2={SVG_W / 2} y2={SVG_H - PAD_Y} className="ti-svg-edge" />
          <text x={SVG_W / 2} y={SVG_H / 2 - 8} textAnchor="middle" className="ti-svg-axis">
            No finite candidate boxes ({analyzed.map((a) => `${a.re.centerShort} + ${a.im.centerShort}i`).join(" | ")})
          </text>
        </svg>
      </figure>
    );
  }

  let minRe = finiteItems[0]!.ball.re.v;
  let maxRe = finiteItems[0]!.ball.re.v;
  let minIm = finiteItems[0]!.ball.im.v;
  let maxIm = finiteItems[0]!.ball.im.v;
  let maxR = Decimal.max(finiteItems[0]!.ball.re.r, finiteItems[0]!.ball.im.r);

  for (const item of finiteItems) {
    if (item.ball.re.v.lt(minRe)) minRe = item.ball.re.v;
    if (item.ball.re.v.gt(maxRe)) maxRe = item.ball.re.v;
    if (item.ball.im.v.lt(minIm)) minIm = item.ball.im.v;
    if (item.ball.im.v.gt(maxIm)) maxIm = item.ball.im.v;
    maxR = Decimal.max(maxR, item.ball.re.r, item.ball.im.r);
  }

  const midRe = new D_MID(minRe).add(maxRe).div(2);
  const midIm = new D_MID(minIm).add(maxIm).div(2);
  const spreadRe = new D_MID(maxRe).sub(minRe);
  const spreadIm = new D_MID(maxIm).sub(minIm);
  const maxSpread = Decimal.max(spreadRe, spreadIm);

  const useZoomTarget = maxSpread.isZero() && maxR.lt("1e-4");

  if (useZoomTarget) {
    const item = finiteItems[0]!;
    const cx0 = SVG_W / 2;
    const cy0 = SVG_H / 2;
    const reR = item.ball.re.r;
    const imR = item.ball.im.r;
    const halfW = radiusToPx(reR);
    const halfH = radiusToPx(imR);

    const reNearZero = item.analysis.re.containsZero || midRe.abs().lt("1e-3");
    const imNearZero = item.analysis.im.containsZero || midIm.abs().lt("1e-3");

    let zeroX: number | null = null;
    if (item.analysis.re.containsZero) {
      if (reR.isZero()) zeroX = cx0;
      else zeroX = cx0 - midRe.div(reR).toNumber() * halfW;
    } else if (midRe.isZero()) {
      zeroX = cx0;
    }

    let zeroY: number | null = null;
    if (item.analysis.im.containsZero) {
      if (imR.isZero()) zeroY = cy0;
      else zeroY = cy0 + midIm.div(imR).toNumber() * halfH;
    } else if (midIm.isZero()) {
      zeroY = cy0;
    }

    const onOrNearCut =
      (midRe.lte(0) || (item.analysis.re.lo !== null && item.analysis.re.lo.lte(0))) && imNearZero;

    const rings = [
      { label: "40", r: radiusToPx(new Decimal("1e-40")) },
      { label: "120", r: radiusToPx(new Decimal("1e-120")) },
      { label: "240", r: radiusToPx(new Decimal("1e-240")) },
      { label: "480", r: radiusToPx(new Decimal("1e-480")) },
    ];

    const flags: string[] = [];
    if (reNearZero && imNearZero) flags.push(item.analysis.re.containsZero && item.analysis.im.containsZero ? "0 ∈ box" : "near 0");
    if (onOrNearCut) flags.push(midIm.isZero() ? "on (−∞, 0] cut" : "near (−∞, 0] cut");

    return (
      <figure className="ti-svg-box">
        <figcaption>
          Local (Re, Im) neighborhood · log-radius target rings ({precision}d)
          {flags.length > 0 ? ` · ${flags.join(" · ")}` : ""}
        </figcaption>
        <svg
          viewBox={`0 0 ${SVG_W} ${SVG_H}`}
          className="ti-svg"
          role="img"
          aria-label={`Ball enclosure box at ${precision} digits`}
        >
          {/* Local crosshair */}
          <line x1={PAD_X} y1={cy0} x2={SVG_W - PAD_X} y2={cy0} className="ti-svg-edge" />
          <line x1={cx0} y1={PAD_Y} x2={cx0} y2={SVG_H - PAD_Y} className="ti-svg-edge" />

          {/* Origin axes if 0 lies inside/on the local box */}
          {zeroX !== null ? (
            <>
              <line x1={zeroX} y1={PAD_Y} x2={zeroX} y2={SVG_H - PAD_Y} className="ti-svg-axis-zero" />
              <text x={zeroX + 3} y={PAD_Y + 9} className="ti-svg-axis">Re=0</text>
            </>
          ) : null}
          {zeroY !== null ? (
            <>
              <line x1={PAD_X} y1={zeroY} x2={SVG_W - PAD_X} y2={zeroY} className="ti-svg-axis-zero" />
              <text x={SVG_W - PAD_X - 28} y={zeroY - 4} className="ti-svg-axis">Im=0</text>
            </>
          ) : null}

          {/* Negative real axis branch-cut marker when near/on (-∞, 0] */}
          {onOrNearCut ? (
            <>
              <line
                x1={PAD_X}
                y1={zeroY ?? cy0}
                x2={zeroX !== null ? Math.min(SVG_W - PAD_X, zeroX) : SVG_W - PAD_X}
                y2={zeroY ?? cy0}
                className="ti-svg-cut"
              />
              <text x={PAD_X + 2} y={(zeroY ?? cy0) - 5} className="ti-svg-cut-label">
                cut (−∞, 0]
              </text>
            </>
          ) : null}

          {/* Concentric precision reference rings */}
          {rings.map((ring) => (
            <g key={ring.label}>
              <circle cx={cx0} cy={cy0} r={ring.r} className="ti-svg-ring" />
              <text x={cx0 + ring.r * 0.72 + 2} y={cy0 - ring.r * 0.72 + 3} className="ti-svg-ring-label">
                {ring.label}d
              </text>
            </g>
          ))}

          {/* Enclosure box */}
          {halfW > 0 && halfH > 0 ? (
            <rect
              x={cx0 - halfW}
              y={cy0 - halfH}
              width={halfW * 2}
              height={halfH * 2}
              className="ti-svg-box-fill"
            />
          ) : halfW > 0 ? (
            <g>
              <line x1={cx0 - halfW} y1={cy0} x2={cx0 + halfW} y2={cy0} className="ti-svg-box-line" />
              <line x1={cx0 - halfW} y1={cy0 - 5} x2={cx0 - halfW} y2={cy0 + 5} className="ti-svg-box-line" />
              <line x1={cx0 + halfW} y1={cy0 - 5} x2={cx0 + halfW} y2={cy0 + 5} className="ti-svg-box-line" />
            </g>
          ) : halfH > 0 ? (
            <g>
              <line x1={cx0} y1={cy0 - halfH} x2={cx0} y2={cy0 + halfH} className="ti-svg-box-line" />
              <line x1={cx0 - 5} y1={cy0 - halfH} x2={cx0 + 5} y2={cy0 - halfH} className="ti-svg-box-line" />
              <line x1={cx0 - 5} y1={cy0 + halfH} x2={cx0 + 5} y2={cy0 + halfH} className="ti-svg-box-line" />
            </g>
          ) : (
            <polygon
              points={`${cx0},${cy0 - 5} ${cx0 + 5},${cy0} ${cx0},${cy0 + 5} ${cx0 - 5},${cy0}`}
              className="ti-svg-dot"
            />
          )}

          {/* Center marker & labels */}
          <circle cx={cx0} cy={cy0} r={2.2} className="ti-svg-dot" />
          <text x={PAD_X} y={PAD_Y - 5} className="ti-svg-axis">
            center ({item.analysis.re.centerShort}, {item.analysis.im.centerShort}i)
          </text>
          <text x={SVG_W - PAD_X} y={SVG_H - 5} textAnchor="end" className="ti-svg-axis">
            ±({item.analysis.re.radiusShort}, {item.analysis.im.radiusShort}i)
          </text>
        </svg>
      </figure>
    );
  }

  // Mode B: Linear local plane for separated multi-branch candidates or macro radii
  const plotW = SVG_W - PAD_X - 72; // Leave room on right for precision radius meter
  const plotH = SVG_H - 2 * PAD_Y;
  const cxPlot = PAD_X + plotW / 2;
  const cyPlot = PAD_Y + plotH / 2;

  let loReAll = finiteItems[0]!.analysis.re.lo ?? finiteItems[0]!.ball.re.v;
  let hiReAll = finiteItems[0]!.analysis.re.hi ?? finiteItems[0]!.ball.re.v;
  let loImAll = finiteItems[0]!.analysis.im.lo ?? finiteItems[0]!.ball.im.v;
  let hiImAll = finiteItems[0]!.analysis.im.hi ?? finiteItems[0]!.ball.im.v;
  for (const item of finiteItems) {
    const rlo = item.analysis.re.lo ?? item.ball.re.v;
    const rhi = item.analysis.re.hi ?? item.ball.re.v;
    const ilo = item.analysis.im.lo ?? item.ball.im.v;
    const ihi = item.analysis.im.hi ?? item.ball.im.v;
    if (rlo.lt(loReAll)) loReAll = rlo;
    if (rhi.gt(hiReAll)) hiReAll = rhi;
    if (ilo.lt(loImAll)) loImAll = ilo;
    if (ihi.gt(hiImAll)) hiImAll = ihi;
  }

  const viewMidRe = new D_MID(loReAll).add(hiReAll).div(2);
  const viewMidIm = new D_MID(loImAll).add(hiImAll).div(2);
  const spanRe = new D_MID(hiReAll).sub(loReAll);
  const spanIm = new D_MID(hiImAll).sub(loImAll);
  let halfSpan = Decimal.max(spanRe.div(2), spanIm.div(2), new Decimal("1e-12")).mul(1.3);

  // Pull origin into view if close so axis and negative-real cut markers show directly.
  const distToOrigin = Decimal.max(viewMidRe.abs(), viewMidIm.abs());
  if (distToOrigin.lte(halfSpan.mul(2.4))) {
    halfSpan = Decimal.max(halfSpan, distToOrigin.mul(1.2));
  }

  const pxPerUnit = Math.min(plotW, plotH) / 2;
  const toX = (x: Decimal) => cxPlot + x.sub(viewMidRe).div(halfSpan).toNumber() * pxPerUnit;
  const toY = (y: Decimal) => cyPlot - y.sub(viewMidIm).div(halfSpan).toNumber() * pxPerUnit;

  const axisReX = toX(new Decimal(0));
  const axisImY = toY(new Decimal(0));
  const showReZero = axisReX >= PAD_X && axisReX <= PAD_X + plotW;
  const showImZero = axisImY >= PAD_Y && axisImY <= PAD_Y + plotH;
  const showCut = showImZero && viewMidRe.sub(halfSpan).lte(0);

  // Radius meter on right side (from 10^0 down to 10^-480)
  const meterX = SVG_W - 44;
  const meterTop = PAD_Y + 6;
  const meterBot = SVG_H - PAD_Y - 6;
  const meterExp = maxR.isZero() ? 500 : Math.min(500, Math.max(0, -maxR.abs().log(10).toNumber()));
  const meterY = meterTop + (meterExp / 500) * (meterBot - meterTop);

  return (
    <figure className="ti-svg-box">
      <figcaption>
        Local (Re, Im) neighborhood · {finiteItems.length} candidate box{finiteItems.length > 1 ? "es" : ""}
        {nonFiniteCount > 0 ? ` (+${nonFiniteCount} non-finite)` : ""}
      </figcaption>
      <svg
        viewBox={`0 0 ${SVG_W} ${SVG_H}`}
        className="ti-svg"
        role="img"
        aria-label={`Linear neighborhood plot of ${finiteItems.length} ball candidate boxes`}
      >
        {/* Plot axes */}
        {showImZero ? (
          <line x1={PAD_X} y1={axisImY} x2={PAD_X + plotW} y2={axisImY} className="ti-svg-axis-zero" />
        ) : (
          <line x1={PAD_X} y1={cyPlot} x2={PAD_X + plotW} y2={cyPlot} className="ti-svg-edge" />
        )}
        {showReZero ? (
          <line x1={axisReX} y1={PAD_Y} x2={axisReX} y2={PAD_Y + plotH} className="ti-svg-axis-zero" />
        ) : (
          <line x1={cxPlot} y1={PAD_Y} x2={cxPlot} y2={PAD_Y + plotH} className="ti-svg-edge" />
        )}

        {/* Negative real axis cut ray */}
        {showCut ? (
          <>
            <line
              x1={PAD_X}
              y1={axisImY}
              x2={Math.min(PAD_X + plotW, axisReX)}
              y2={axisImY}
              className="ti-svg-cut"
            />
            <text x={PAD_X + 2} y={axisImY - 5} className="ti-svg-cut-label">
              cut (−∞, 0]
            </text>
          </>
        ) : null}

        {/* Candidate boxes */}
        {finiteItems.map((item) => {
          const cx = toX(item.ball.re.v);
          const cy = toY(item.ball.im.v);
          const xLo = toX(item.analysis.re.lo ?? item.ball.re.v);
          const xHi = toX(item.analysis.re.hi ?? item.ball.re.v);
          const yHi = toY(item.analysis.im.lo ?? item.ball.im.v);
          const yLo = toY(item.analysis.im.hi ?? item.ball.im.v);
          const rawW = Math.abs(xHi - xLo);
          const rawH = Math.abs(yHi - yLo);
          const drawW = item.ball.re.r.isZero() ? 0 : Math.max(4, rawW);
          const drawH = item.ball.im.r.isZero() ? 0 : Math.max(4, rawH);

          return (
            <g key={item.index}>
              {drawW > 0 && drawH > 0 ? (
                <rect
                  x={cx - drawW / 2}
                  y={cy - drawH / 2}
                  width={drawW}
                  height={drawH}
                  className="ti-svg-box-fill"
                />
              ) : drawW > 0 ? (
                <line x1={cx - drawW / 2} y1={cy} x2={cx + drawW / 2} y2={cy} className="ti-svg-box-line" />
              ) : drawH > 0 ? (
                <line x1={cx} y1={cy - drawH / 2} x2={cx} y2={cy + drawH / 2} className="ti-svg-box-line" />
              ) : null}
              <circle cx={cx} cy={cy} r={2.5} className="ti-svg-dot" />
              {finiteItems.length > 1 ? (
                <text x={cx + 5} y={cy - 4} className="ti-svg-axis">
                  #{item.index}
                </text>
              ) : null}
            </g>
          );
        })}

        {/* Radius scale meter */}
        <line x1={meterX} y1={meterTop} x2={meterX} y2={meterBot} className="ti-svg-edge" />
        <text x={meterX - 4} y={meterTop + 4} textAnchor="end" className="ti-svg-ring-label">
          10⁰
        </text>
        <text x={meterX - 4} y={meterBot + 2} textAnchor="end" className="ti-svg-ring-label">
          10⁻⁴⁸⁰
        </text>
        <line x1={meterX - 5} y1={meterY} x2={meterX + 5} y2={meterY} className="ti-svg-box-line" />
        <text x={meterX + 7} y={meterY + 3} className="ti-svg-axis">
          r
        </text>
      </svg>
    </figure>
  );
}

type LadderRungSummary = {
  statusLabel: string;
  badgeClass: string;
  certifiedText: string;
  radiusText: string;
  widthText: string;
  tooltip: string;
  ln0: boolean;
  candidateCount: number;
};

function summarizeAxisCert(comps: AnalyzedComp[]): string {
  if (comps.length === 1) return comps[0]!.digitsLabel;
  if (comps.every((c) => c.status === "exact")) return "exact";
  if (comps.some((c) => !c.finite)) return "undecided";
  if (comps.every((c) => c.containsZero)) {
    const minN = Math.min(...comps.map((c) => c.boundN ?? 0));
    return minN >= 1 ? `|·| < 10^−${minN}` : "0 in interval";
  }
  if (comps.every((c) => !c.containsZero && c.certifiedDigits !== null)) {
    const minDigits = Math.min(...comps.map((c) => c.certifiedDigits ?? 0));
    return `~${minDigits} digits`;
  }
  return "0 in interval";
}

function summarizeLadderRung(snap: EvalSnapshot): LadderRungSummary {
  if (!snap.result.ok) {
    return {
      statusLabel: "refused",
      badgeClass: "ti-ball-badge ti-ball-badge-warn",
      certifiedText: snap.result.reason,
      radiusText: "—",
      widthText: "—",
      tooltip: `Refused (${snap.result.reason}) at ${snap.precision}d`,
      ln0: false,
      candidateCount: 0,
    };
  }
  const items = snap.result.balls.map((b) => ({
    ball: b,
    re: analyzeComponent(b.re, snap.precision),
    im: analyzeComponent(b.im, snap.precision),
  }));
  if (items.length === 0) {
    return {
      statusLabel: "refused",
      badgeClass: "ti-ball-badge ti-ball-badge-warn",
      certifiedText: "no candidates",
      radiusText: "—",
      widthText: "—",
      tooltip: `No candidates at ${snap.precision}d`,
      ln0: snap.result.ln0,
      candidateCount: 0,
    };
  }
  const allComps = items.flatMap((it) => [it.re, it.im]);
  const allExact = allComps.every((c) => c.status === "exact");
  const anyNonFinite = allComps.some((c) => c.status === "non-finite");
  const anyPi = allComps.some((c) => c.status === "pi-multiple");
  const anyZeroBound = allComps.some((c) => c.status === "0-bound");

  let statusLabel = "bounded";
  let badgeClass = "ti-ball-badge";
  if (allExact) {
    statusLabel = "exact";
    badgeClass = "ti-ball-badge ti-ball-badge-exact";
  } else if (anyNonFinite) {
    statusLabel = "non-finite";
    badgeClass = "ti-ball-badge ti-ball-badge-warn";
  } else if (anyPi) {
    statusLabel = "π-multiple";
    badgeClass = "ti-ball-badge ti-ball-badge-pi";
  } else if (anyZeroBound) {
    statusLabel = "0-bound";
    badgeClass = "ti-ball-badge ti-ball-badge-bound";
  }

  const reCert = summarizeAxisCert(items.map((it) => it.re));
  const imCert = summarizeAxisCert(items.map((it) => it.im));
  const certifiedText = reCert === imCert ? reCert : `Re ${reCert} · Im ${imCert}`;

  const allFiniteRadius = items.every(
    (it) => it.ball.re.r.isFinite() && it.ball.im.r.isFinite() && !it.ball.re.r.isNaN() && !it.ball.im.r.isNaN(),
  );
  let radiusText = "∞";
  let widthText = "∞";
  let detailRadius = "non-finite radius";
  if (allFiniteRadius) {
    let maxReR = items[0]!.ball.re.r;
    let maxImR = items[0]!.ball.im.r;
    for (const it of items) {
      if (it.ball.re.r.gt(maxReR)) maxReR = it.ball.re.r;
      if (it.ball.im.r.gt(maxImR)) maxImR = it.ball.im.r;
    }
    const maxR = Decimal.max(maxReR, maxImR);
    radiusText = maxR.isZero() ? "0" : `±${formatRadius(maxR)}`;
    widthText = maxR.isZero() ? "0" : formatRadius(maxR.mul(2));
    detailRadius = `Re ±${formatDecimalExact(maxReR)} · Im ±${formatDecimalExact(maxImR)}`;
  }

  return {
    statusLabel,
    badgeClass,
    certifiedText,
    radiusText,
    widthText,
    tooltip: `${detailRadius} · ${items.length} candidate${items.length === 1 ? "" : "s"}${snap.result.ln0 ? " · ln 0 touched" : ""}`,
    ln0: snap.result.ln0,
    candidateCount: items.length,
  };
}

function PrecisionLadderSection({
  node,
  bound,
  boundNodes,
  words,
  activePrecision,
  onSelectPrecision,
  latestSnapshotRef,
  open,
  onToggleOpen,
}: {
  node: Node;
  bound?: Record<string, C>;
  boundNodes?: Record<string, Node>;
  words: boolean;
  activePrecision: PrecisionOption;
  onSelectPrecision: (p: PrecisionOption) => void;
  latestSnapshotRef: React.RefObject<EvalSnapshot | null>;
  open: boolean;
  onToggleOpen: (open: boolean) => void;
}) {
  const ladderKey = `${node.id}:${words ? "w" : "g"}`;
  const [ladderState, setLadderState] = useState<{
    key: string;
    rungs: Partial<Record<PrecisionOption, EvalSnapshot>>;
    running: boolean;
  }>({ key: "", rungs: {}, running: false });

  useEffect(() => {
    if (!open) return;
    let active = true;
    let timer: number | undefined;
    const currentRungs: Partial<Record<PrecisionOption, EvalSnapshot>> = {};
    const curSnap = latestSnapshotRef.current;
    if (curSnap && curSnap.words === words && curSnap.key.startsWith(`${node.id}:`)) {
      currentRungs[curSnap.precision] = curSnap;
    }
    let idx = 0;

    const step = () => {
      if (!active) return;
      while (idx < PRECISIONS.length && currentRungs[PRECISIONS[idx]!]) {
        idx += 1;
      }
      if (idx >= PRECISIONS.length) {
        setLadderState({ key: ladderKey, rungs: { ...currentRungs }, running: false });
        return;
      }
      const p = PRECISIONS[idx]!;
      idx += 1;
      const nextSnap = runBallEnclosure(node, bound, boundNodes, p, words);
      if (!active) return;
      currentRungs[p] = nextSnap;
      const more = idx < PRECISIONS.length;
      setLadderState({ key: ladderKey, rungs: { ...currentRungs }, running: more });
      if (more) {
        timer = window.setTimeout(step, 0);
      }
    };

    queueMicrotask(() => {
      if (!active) return;
      setLadderState({ key: ladderKey, rungs: { ...currentRungs }, running: true });
      step();
    });

    return () => {
      active = false;
      if (timer !== undefined) window.clearTimeout(timer);
    };
  }, [open, ladderKey, node, bound, boundNodes, words, latestSnapshotRef]);

  const activeRungs = ladderState.key === ladderKey ? ladderState.rungs : {};
  const isRunning = open && (ladderState.key !== ladderKey || ladderState.running);

  return (
    <details
      className="ti-fold ti-ball-ladder"
      open={open}
      onToggle={(event) => onToggleOpen(event.currentTarget.open)}
    >
      <summary>Precision ladder comparison (40d–480d)</summary>
      {open ? (
        <div className="ti-ball-ladder-body">
          <p className="ti-inspector-note">
            Convergence across working precisions ({words ? "OP_WORDS" : "Plain gates"})
            {isRunning ? " · evaluating…" : ""}
          </p>
          <div className="ti-table-wrap">
            <table className="ti-table" aria-label="Precision ladder comparison">
              <thead>
                <tr>
                  <th scope="col">Rung</th>
                  <th scope="col">Status</th>
                  <th scope="col">Certified</th>
                  <th scope="col">Max radius</th>
                  <th scope="col">Width (2r)</th>
                  <th scope="col">Eval</th>
                </tr>
              </thead>
              <tbody>
                {PRECISIONS.map((p) => {
                  const snap = activeRungs[p];
                  const summary = snap ? summarizeLadderRung(snap) : null;
                  const isActive = p === activePrecision;
                  return (
                    <tr
                      key={p}
                      className={isActive ? "ti-ball-ladder-row-active" : undefined}
                      title={summary?.tooltip}
                    >
                      <th scope="row">
                        <button
                          type="button"
                          className={isActive ? "ti-chip ti-chip-small ti-chip-active" : "ti-chip ti-chip-small"}
                          aria-pressed={isActive}
                          onClick={() => onSelectPrecision(p)}
                        >
                          {p}d
                        </button>
                      </th>
                      <td>
                        {summary ? (
                          <span className={summary.badgeClass}>
                            {summary.statusLabel}
                            {summary.candidateCount > 1 ? ` (${summary.candidateCount}c)` : ""}
                          </span>
                        ) : (
                          <span className="ti-ball-badge">pending…</span>
                        )}
                      </td>
                      <td>{summary ? summary.certifiedText : "—"}</td>
                      <td>{summary ? summary.radiusText : "—"}</td>
                      <td>{summary ? summary.widthText : "—"}</td>
                      <td>{snap ? `${snap.evalMs.toFixed(1)} ms` : "—"}</td>
                    </tr>
                  );
                })}
              </tbody>
            </table>
          </div>
        </div>
      ) : null}
    </details>
  );
}

function BallCertBody({
  node,
  bound,
  boundNodes,
  precision: controlledPrecision,
  onPrecisionChange,
  ladderOpen: controlledLadderOpen,
  onToggleLadderOpen,
}: {
  node: Node;
  bound?: Record<string, C>;
  boundNodes?: Record<string, Node>;
  precision?: PrecisionOption;
  onPrecisionChange?: (p: PrecisionOption) => void;
  ladderOpen?: boolean;
  onToggleLadderOpen?: (open: boolean) => void;
}) {
  const [localPrecision, setLocalPrecision] = useState<PrecisionOption>(120);
  const [localLadderOpen, setLocalLadderOpen] = useState<boolean>(false);
  const precision = controlledPrecision ?? localPrecision;
  const setPrecision = (next: PrecisionOption) => {
    setLocalPrecision(next);
    onPrecisionChange?.(next);
  };
  const ladderOpen = controlledLadderOpen ?? localLadderOpen;
  const setLadderOpen = (next: boolean) => {
    setLocalLadderOpen(next);
    onToggleLadderOpen?.(next);
  };

  const [words, setWords] = useState<boolean>(true);
  const [snapshot, setSnapshot] = useState<EvalSnapshot | null>(null);
  const snapshotRef = useRef<EvalSnapshot | null>(null);
  const [copied, setCopied] = useState(false);

  const currentKey = `${node.id}:${precision}:${words ? "w" : "g"}`;

  useEffect(() => {
    let active = true;
    queueMicrotask(() => {
      if (!active) return;
      const next = runBallEnclosure(node, bound, boundNodes, precision, words);
      if (!active) return;
      snapshotRef.current = next;
      setSnapshot(next);
      setCopied(false);
    });
    return () => {
      active = false;
    };
  }, [node, bound, boundNodes, precision, words]);

  const analyzed = useMemo(() => {
    if (!snapshot || !snapshot.result.ok) return [];
    return snapshot.result.balls.map((b) => ({
      re: analyzeComponent(b.re, snapshot.precision),
      im: analyzeComponent(b.im, snapshot.precision),
    }));
  }, [snapshot]);

  const stale = snapshot?.key !== currentKey;

  return (
    <div className="ti-ball-body">
      <div className="ti-ball-controls">
        <div className="ti-manual-actions" role="group" aria-label="Working precision (digits)">
          {PRECISIONS.map((p) => (
            <button
              key={p}
              type="button"
              className={precision === p ? "ti-chip ti-chip-small ti-chip-active" : "ti-chip ti-chip-small"}
              aria-pressed={precision === p}
              onClick={() => setPrecision(p)}
            >
              {p}d
            </button>
          ))}
        </div>
        <div className="ti-manual-actions" role="group" aria-label="Enclosure strategy">
          <button
            type="button"
            className={words ? "ti-chip ti-chip-small ti-chip-active" : "ti-chip ti-chip-small"}
            aria-pressed={words}
            onClick={() => setWords(true)}
            title="Apply Lean-proved OP_WORDS templates directly where matched"
          >
            OP_WORDS
          </button>
          <button
            type="button"
            className={!words ? "ti-chip ti-chip-small ti-chip-active" : "ti-chip ti-chip-small"}
            aria-pressed={!words}
            onClick={() => setWords(false)}
            title="Walk every raw EML gate without OP_WORDS shortcuts"
          >
            Plain gates
          </button>
        </div>
      </div>

      {!snapshot ? (
        <p className="ti-inspector-note">Running ball enclosure…</p>
      ) : !snapshot.result.ok ? (
        <div className="ti-ball-error" role="status">
          <p className="ti-inspector-note">
            <strong>Refused</strong> ({snapshot.result.reason}) · {snapshot.precision}d ·{" "}
            {snapshot.words ? "OP_WORDS" : "Plain gates"} · {snapshot.evalMs.toFixed(1)} ms
          </p>
        </div>
      ) : (
        <>
          <div className="ti-ball-meta" aria-live="polite">
            <span>
              <strong>{snapshot.result.balls.length}</strong> candidate
              {snapshot.result.balls.length === 1 ? "" : "s"}
            </span>
            <span className={snapshot.result.ln0 ? "ti-ball-badge ti-ball-badge-warn" : "ti-ball-badge"}>
              {snapshot.result.ln0 ? "ln 0 touched" : "no ln 0"}
            </span>
            <span>{snapshot.evalMs.toFixed(1)} ms</span>
            {stale ? <span>updating…</span> : null}
            <button
              type="button"
              className="ti-chip ti-chip-small"
              onClick={() => {
                const clip = navigator.clipboard;
                if (!clip) return;
                const text = buildCertificateText(snapshot, analyzed);
                void clip.writeText(text).then(() => setCopied(true)).catch(() => undefined);
              }}
            >
              {copied ? "Copied certificate" : "Copy ball certificate"}
            </button>
          </div>

          <div className="ti-ball-grid">
            {analyzed.map((cand, idx) => (
              <div key={idx} className="ti-ball-cand">
                {analyzed.length > 1 ? (
                  <p className="ti-ball-cand-title">Candidate #{idx + 1}</p>
                ) : null}
                {(
                  [
                    ["Re", cand.re],
                    ["Im", cand.im],
                  ] as const
                ).map(([axis, comp]) => (
                  <div key={axis} className="ti-ball-part">
                    <div className="ti-ball-part-head">
                      <strong>{axis}</strong>
                      <span
                        className={
                          comp.status === "exact"
                            ? "ti-ball-badge ti-ball-badge-exact"
                            : comp.status === "pi-multiple"
                              ? "ti-ball-badge ti-ball-badge-pi"
                              : comp.status === "0-bound"
                                ? "ti-ball-badge ti-ball-badge-bound"
                                : comp.status === "non-finite"
                                  ? "ti-ball-badge ti-ball-badge-warn"
                                  : "ti-ball-badge"
                        }
                      >
                        {comp.statusLabel}
                      </span>
                      <span className="ti-ball-digits">{comp.digitsLabel}</span>
                    </div>
                    <p
                      className="ti-ball-val"
                      title={
                        comp.finite
                          ? `center: ${comp.centerFull}\nradius: ${comp.radiusFull}`
                          : comp.centerFull
                      }
                    >
                      {comp.centerShort} ± {comp.radiusShort}
                    </p>
                  </div>
                ))}
              </div>
            ))}
          </div>

          <BallEnclosureSvg
            balls={snapshot.result.balls}
            analyzed={analyzed}
            precision={snapshot.precision}
          />
        </>
      )}

      <PrecisionLadderSection
        node={node}
        bound={bound}
        boundNodes={boundNodes}
        words={words}
        activePrecision={precision}
        onSelectPrecision={setPrecision}
        latestSnapshotRef={snapshotRef}
        open={ladderOpen}
        onToggleOpen={setLadderOpen}
      />
    </div>
  );
}

export function BallCertPanel({
  node,
  bound,
  boundNodes,
  open: controlledOpen,
  onToggleOpen,
  precision,
  onPrecisionChange,
  ladderOpen,
  onToggleLadderOpen,
}: {
  node: Node | null;
  bound?: Record<string, C>;
  boundNodes?: Record<string, Node>;
  open?: boolean;
  onToggleOpen?: (open: boolean) => void;
  precision?: PrecisionOption;
  onPrecisionChange?: (p: PrecisionOption) => void;
  ladderOpen?: boolean;
  onToggleLadderOpen?: (open: boolean) => void;
}) {
  const [localExpanded, setLocalExpanded] = useState(false);
  const expanded = controlledOpen ?? localExpanded;
  const unbound = useMemo(
    () => (!node ? true : hasUnboundVars(node, bound, boundNodes)),
    [node, bound, boundNodes],
  );
  if (!node || unbound) return null;

  return (
    <details
      className="ti-fold ti-ball-cert"
      open={controlledOpen}
      onToggle={(event) => {
        const isOpen = event.currentTarget.open;
        setLocalExpanded(isOpen);
        onToggleOpen?.(isOpen);
      }}
    >
      <summary>Ball enclosure &amp; precision explorer</summary>
      {expanded ? (
        <BallCertBody
          node={node}
          bound={bound}
          boundNodes={boundNodes}
          precision={precision}
          onPrecisionChange={onPrecisionChange}
          ladderOpen={ladderOpen}
          onToggleLadderOpen={onToggleLadderOpen}
        />
      ) : null}
    </details>
  );
}
