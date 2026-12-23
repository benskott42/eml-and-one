import { useEffect, useMemo, useRef, useState } from "react";
import { dyckProfile } from "@/lib/eml/binary";
import {
  applyBitOpcode,
  disassembleBinary,
  tamariNeighbors,
  type BitOpcodeId,
  type TamariMove,
} from "@/lib/eml/binary-ops";
import {
  layoutBinaryTree,
  leanTheoremForRpn,
  nodeToEmlExpr,
  nodeToLatex,
  nodeToLean4Snippet,
  traceRpnSteps,
} from "@/lib/eml/export";
import { formatC } from "@/lib/eml/format";
import { certifyRpnForLean, certifyRpnForLeanExt } from "@/lib/eml/leanCert";
import { evaluateReport, nodeFromRpn, circuitStats, type Node } from "@/lib/eml/node";
import { pressPreviewForNode } from "@/lib/eml/presses";
import { nodeFromCompact } from "@/lib/eml/programs";
import { describeStructure } from "@/lib/eml/structure";
import { deriveProof } from "@/lib/eml/proof";
import { type C } from "@/lib/eml/complex";
import { boundNote, partLine, partsText, type ExactParts } from "@/lib/eml/exact-parts";
import { BallCertPanel, type PrecisionOption } from "./BallCertPanel";
import { Fold } from "./widgets";

const MAX_TRACE_K = 201;
const MAX_TREE_K = 63;

const QUICK_OPCODES: ReadonlyArray<{ id: BitOpcodeId; label: string; bits: string }> = [
  { id: "exp", label: "exp", bits: "..10" },
  { id: "expMinus1", label: "exp−1", bits: "..0xc" },
  { id: "ln", label: "ln", bits: "11..0x4" },
  { id: "eMinus", label: "e−X", bits: "1..100" },
  { id: "dec", label: "X−1", bits: "11..0x4c" },
  { id: "eMinusLn", label: "e−ln", bits: "1..0" },
];

// Pentatonic frequencies (Hz) mapped to Dyck stack height.
const PENTATONIC_HZ = [261.63, 293.66, 329.63, 392.0, 440.0, 523.25, 587.33, 659.25, 783.99, 880.0];

function playDyckTone(ctx: AudioContext, depth: number, isEml: boolean): void {
  try {
    const idx = Math.max(0, Math.min(PENTATONIC_HZ.length - 1, depth - 1));
    const freq = PENTATONIC_HZ[idx] ?? 329.63;
    const now = ctx.currentTime;
    const osc = ctx.createOscillator();
    const gain = ctx.createGain();
    osc.type = isEml ? "triangle" : "sine";
    osc.frequency.setValueAtTime(freq, now);
    gain.gain.setValueAtTime(0.001, now);
    gain.gain.exponentialRampToValueAtTime(0.08, now + 0.015);
    gain.gain.exponentialRampToValueAtTime(0.0008, now + 0.14);
    osc.connect(gain);
    gain.connect(ctx.destination);
    osc.start(now);
    osc.stop(now + 0.15);
  } catch {
    // Ignore audio errors when autoplay/audio hardware is unavailable.
  }
}

function copyText(text: string, onDone: () => void) {
  const clip = navigator.clipboard;
  if (!clip) return;
  void clip.writeText(text).then(onDone).catch(() => undefined);
}

/** The text "Copy value" puts on the clipboard: the screen's value, then what each bound proves. */
export function exactPartsCopyText(parts: ExactParts): string {
  const note = boundNote(parts);
  return note ? `${partsText(parts)} (${note})` : partsText(parts);
}

function ExactPartsLine({ parts }: { parts: ExactParts }) {
  const [copied, setCopied] = useState(false);
  return (
    <p className="ti-inspector-note ti-exact-parts">
      <strong>Exact parts</strong> Re {partLine("Re", parts.re)} · Im {partLine("Im", parts.im)}{" "}
      <button type="button" className="ti-chip" aria-label="Copy exact value" onClick={() => copyText(exactPartsCopyText(parts), () => setCopied(true))}>
        {copied ? "Copied value" : "Copy value"}
      </button>
    </p>
  );
}

function CircuitInspectorBody({
  node,
  exactParts,
  bound,
  boundNodes,
  target,
  onLoadProgram,
  ballOpen,
  onToggleBallOpen,
  ballPrecision,
  onBallPrecisionChange,
  ladderOpen,
  onToggleLadderOpen,
}: {
  node: Node | null;
  exactParts?: ExactParts;
  bound?: Record<string, C>;
  boundNodes?: Record<string, Node>;
  /** The circuit that was evaluated, when `node` reads a variable (operands.ts). */
  target?: Node;
  onLoadProgram?: (program: string) => void;
  ballOpen?: boolean;
  onToggleBallOpen?: (open: boolean) => void;
  ballPrecision?: PrecisionOption;
  onBallPrecisionChange?: (p: PrecisionOption) => void;
  ladderOpen?: boolean;
  onToggleLadderOpen?: (open: boolean) => void;
}) {
  const view = useMemo(() => (node ? pressPreviewForNode(node) : null), [node]);
  const pureBits = view && !view.usesVariables && view.copyable ? view.full : null;
  const traceable = pureBits && pureBits.length <= MAX_TRACE_K ? pureBits : null;

  const trace = useMemo(() => {
    if (!traceable) return null;
    try {
      return traceRpnSteps(traceable);
    } catch {
      return null;
    }
  }, [traceable]);

  const profile = useMemo(() => {
    if (!traceable) return null;
    try {
      return dyckProfile(traceable);
    } catch {
      return null;
    }
  }, [traceable]);

  const tree = useMemo(() => {
    if (!traceable || traceable.length > MAX_TREE_K) return null;
    try {
      return layoutBinaryTree(traceable);
    } catch {
      return null;
    }
  }, [traceable]);

  const disassembly = useMemo(() => {
    if (!traceable) return null;
    try {
      return disassembleBinary(traceable);
    } catch {
      return null;
    }
  }, [traceable]);

  const tamari = useMemo(() => {
    if (!traceable || traceable.length > MAX_TREE_K) return null;
    try {
      const baseVal = evaluateReport(nodeFromRpn(traceable.replace(/0/g, "E").split(""))).value;
      const moves = tamariNeighbors(traceable);
      const byEdge = new Map<string, TamariMove>();
      const enriched = moves.map((m) => {
        byEdge.set(`${m.parentId}:${m.childId}`, m);
        const rep = evaluateReport(nodeFromRpn(m.rpn.split("")));
        const val = rep.value;
        let jump: string | null = null;
        if (
          Number.isFinite(baseVal.re) &&
          Number.isFinite(baseVal.im) &&
          Number.isFinite(val.re) &&
          Number.isFinite(val.im) &&
          !rep.overflowed
        ) {
          const d = Math.hypot(val.re - baseVal.re, val.im - baseVal.im);
          jump = d >= 1000 || (d > 0 && d < 0.001) ? d.toExponential(1) : d.toFixed(2);
        }
        return {
          move: m,
          label: rep.overflowed ? "overflow" : formatC(val),
          jump,
        };
      });
      return { byEdge, list: enriched };
    } catch {
      return null;
    }
  }, [traceable]);

  const exports = useMemo(() => {
    if (!node) return null;
    return {
      eml: nodeToEmlExpr(node),
      latex: nodeToLatex(node),
      lean: nodeToLean4Snippet(node),
      leanTheorem: pureBits ? leanTheoremForRpn(pureBits) : null,
      leanCert: pureBits ? certifyRpnForLean(pureBits) : null,
      leanCertExt: pureBits ? certifyRpnForLeanExt(pureBits) : null,
    };
  }, [node, pureBits]);

  const proof = useMemo(() => (node ? deriveProof(node, 24) : null), [node]);
  // A readable formula for any size of circuit: the tree below stops at K 63.
  const structure = useMemo(() => {
    if (!node) return null;
    try {
      return describeStructure(node, { build: nodeFromCompact, maxLength: 1200 });
    } catch {
      return null;
    }
  }, [node]);

  const dagCompression = useMemo(() => {
    if (!node || node.type !== "eml") return null;
    try {
      const stats = circuitStats(node);
      if (stats.dagGates <= 0 || stats.treeGates <= BigInt(stats.dagGates)) return null;
      let dagBits = 1;
      for (let k = 1; k <= stats.dagGates; k += 1) {
        dagBits += 2 * Math.ceil(Math.log2(k + 1));
      }
      const treeBits = stats.rpnLength;
      const treeStr =
        treeBits <= BigInt(999_999_999)
          ? Number(treeBits).toLocaleString("en-US")
          : `~10^${treeBits.toString().length - 1}`;
      const ratioBi = treeBits / BigInt(dagBits);
      const ratioStr =
        ratioBi >= BigInt(1000)
          ? `${ratioBi <= BigInt(999_999_999) ? Number(ratioBi).toLocaleString("en-US") : `10^${ratioBi.toString().length - 1}`}×`
          : `${(Number(treeBits) / dagBits).toFixed(1)}×`;
      return {
        dagGates: stats.dagGates,
        dagBits,
        treeStr,
        ratioStr,
      };
    } catch {
      return null;
    }
  }, [node]);

  const maxStep = trace ? trace.length - 1 : 0;
  const [step, setStep] = useState(maxStep);
  const [playing, setPlaying] = useState(false);
  const [soundOn, setSoundOn] = useState(false);
  const [copiedKey, setCopiedKey] = useState<string | null>(null);
  const audioRef = useRef<AudioContext | null>(null);

  useEffect(() => {
    if (!playing || step >= maxStep) return;
    const id = window.setTimeout(() => {
      const next = Math.min(maxStep, step + 1);
      setStep(next);
      if (soundOn && trace && trace[next] && typeof window !== "undefined") {
        const AudioCtor =
          window.AudioContext ??
          (window as unknown as { webkitAudioContext?: typeof AudioContext }).webkitAudioContext;
        if (AudioCtor) {
          if (!audioRef.current) audioRef.current = new AudioCtor();
          const st = trace[next]!;
          playDyckTone(audioRef.current, st.depth, st.token === "E");
        }
      }
      if (next >= maxStep) setPlaying(false);
    }, 420);
    return () => window.clearTimeout(id);
  }, [playing, step, maxStep, soundOn, trace]);

  // Binary tree SVG geometry
  const treeW = 420;
  const treePadX = 18;
  const treePadY = 18;
  const treeH = tree ? Math.min(240, Math.max(96, (tree.maxDepth + 1) * 30 + 20)) : 0;
  const treeCoords = useMemo(() => {
    if (!tree || tree.nodes.length === 0) return null;
    const spanX = Math.max(1, tree.leafCount - 1);
    const spanY = Math.max(1, tree.maxDepth);
    const map = new Map<number, { cx: number; cy: number }>();
    for (const n of tree.nodes) {
      const cx = tree.leafCount <= 1 ? treeW / 2 : treePadX + (n.x / spanX) * (treeW - 2 * treePadX);
      const cy = tree.maxDepth === 0 ? treeH / 2 : treePadY + (n.depth / spanY) * (treeH - 2 * treePadY);
      map.set(n.id, { cx, cy });
    }
    return map;
  }, [tree, treeH]);

  if (!node) {
    return <p>Build any circuit (try pressing 1, 1, EML or a constant key) to inspect its tree, Dyck path, and step-by-step stack replay.</p>;
  }

  const current = trace ? trace[Math.min(step, maxStep)] : null;
  const maxStack = profile ? Math.max(1, ...profile) : 1;

  // Dyck-path SVG geometry
  const dyckW = 420;
  const dyckH = 88;
  const dyckPadX = 14;
  const dyckPadY = 12;
  const dyckPoints =
    profile && profile.length > 1
      ? profile.map((h, i) => {
          const x = dyckPadX + (i / (profile.length - 1)) * (dyckW - 2 * dyckPadX);
          const y = dyckH - dyckPadY - (h / maxStack) * (dyckH - 2 * dyckPadY);
          return { x, y, h };
        })
      : null;

  return (
    <div className="ti-inspector">
      {exactParts ? <ExactPartsLine key={partsText(exactParts)} parts={exactParts} /> : null}
      {exports && (exports.eml || exports.latex || exports.lean) ? (
        <div className="ti-manual-actions">
          {exports.eml ? (
            <button
              type="button"
              className="ti-chip"
              onClick={() => copyText(exports.eml!, () => setCopiedKey("eml"))}
            >
              {copiedKey === "eml" ? "Copied EML" : "Copy EML"}
            </button>
          ) : null}
          {exports.latex ? (
            <button
              type="button"
              className="ti-chip"
              onClick={() => copyText(exports.latex!, () => setCopiedKey("latex"))}
            >
              {copiedKey === "latex" ? "Copied LaTeX" : "Copy LaTeX"}
            </button>
          ) : null}
          {exports.lean ? (
            <button
              type="button"
              className="ti-chip"
              onClick={() => copyText(exports.lean!, () => setCopiedKey("lean"))}
            >
              {copiedKey === "lean" ? "Copied Lean 4" : "Copy Lean 4"}
            </button>
          ) : null}
          {exports.leanTheorem ? (
            <a
              className="ti-chip"
              href={`https://github.com/benskott42/eml-and-one/blob/main/formal/lean/Eml/${exports.leanTheorem.file}`}
              target="_blank"
              rel="noreferrer"
              title={`Machine-checked in Lean 4 + Mathlib (${exports.leanTheorem.model === "C" ? "plain ℂ, no ln 0" : "EmlExt, uses ln 0 = −∞"}): ${exports.leanTheorem.theorem} (${exports.leanTheorem.value})`}
            >
              Lean 4 ({exports.leanTheorem.model === "C" ? "ℂ" : "EmlExt · ln 0 = −∞"}):{" "}
              {exports.leanTheorem.theorem}
            </a>
          ) : exports.leanCert ? (
            <a
              className="ti-chip"
              href="https://github.com/benskott42/eml-and-one/blob/main/formal/lean/Eml/Cert.lean"
              target="_blank"
              rel="noreferrer"
              title={`Kernel-checked certificate in Eml.Cert (both ℂ and EmlExt, no ln 0): ${exports.leanCert.display}`}
            >
              Lean 4 (ℂ · cert)
              {/* Box-certified values can be long symbolic terms; those stay in the tooltip. */}
              {exports.leanCert.display.length <= 40 ? `: ${exports.leanCert.display}` : ""}
            </a>
          ) : exports.leanCertExt ? (
            <a
              className="ti-chip"
              href="https://github.com/benskott42/eml-and-one/blob/main/formal/lean/Eml/CertExt.lean"
              target="_blank"
              rel="noreferrer"
              title={`Kernel-checked certificate in Eml.CertExt (EmlExt, uses ln 0 = −∞): ${exports.leanCertExt.display}`}
            >
              Lean 4 (EmlExt · cert)
              {exports.leanCertExt.display.length <= 40 ? `: ${exports.leanCertExt.display}` : ""}
            </a>
          ) : null}
        </div>
      ) : (
        <p className="ti-inspector-note">Formula export is available for circuits up to 120 expanded nodes.</p>
      )}

      {structure ? (
        <p className="ti-inspector-note ti-structure">
          <strong>Structure</strong> {structure}
        </p>
      ) : null}

      {dagCompression ? (
        <p className="ti-inspector-note">
          <strong>DAG vs. tree bits</strong> {dagCompression.dagGates} shared gates (~{dagCompression.dagBits} DAG bits) vs. {dagCompression.treeStr} raw Dyck tree bits ({dagCompression.ratioStr} compression)
        </p>
      ) : null}

      {disassembly ? (
        <div className="ti-proof">
          <p className="ti-inspector-note">
            <strong>Bit-opcode disassembler</strong> → {disassembly.expression}
            {disassembly.layers.length > 0
              ? ` (${disassembly.layers.length} bit ${disassembly.layers.length === 1 ? "wrapper" : "wrappers"})`
              : " (irreducible core)"}
          </p>
          <div className="ti-bin-bits" aria-label="Disassembled binary bit segments">
            {disassembly.segments.map((seg, idx) => (
              <span
                key={idx}
                className={`ti-bin-seg ti-bin-seg-${seg.role}${seg.layerIndex !== null ? ` ti-bin-layer-${seg.layerIndex % 4}` : ""}`}
                title={`${seg.role === "core" ? "Core" : `Opcode ${seg.label} (${seg.role})`}: ${seg.bits}`}
              >
                {seg.bits}
              </span>
            ))}
          </div>
          {onLoadProgram && traceable && traceable.length <= MAX_TRACE_K - 10 ? (
            <div className="ti-manual-actions">
              {QUICK_OPCODES.map((op) => (
                <button
                  key={op.id}
                  type="button"
                  className="ti-chip ti-chip-small"
                  title={`Wrap current bits with ${op.label} (${op.bits})`}
                  onClick={() => {
                    const nextBits = applyBitOpcode(traceable, op.id);
                    onLoadProgram(nextBits.replace(/0/g, "E"));
                  }}
                >
                  +{op.label} ({op.bits})
                </button>
              ))}
            </div>
          ) : null}
        </div>
      ) : null}

      {proof && proof.steps.length > 0 ? (
        <div className="ti-proof">
          <p className="ti-inspector-note">
            <strong>Deductive proof</strong> → {proof.resultText}
            {proof.usesLn0 ? " · uses ln 0 = −∞" : ""}
            {proof.usesLowerCut ? " · lower cut" : ""}
          </p>
          <ol className="ti-fold-list ti-proof-list">
            {proof.steps.map((s) => (
              <li key={s.index}>
                <code>{s.statement}</code> <span className="ti-proof-rule">({s.rule})</span>
              </li>
            ))}
          </ol>
        </div>
      ) : null}

      <BallCertPanel
        node={target ?? node}
        bound={bound}
        boundNodes={target ? undefined : boundNodes}
        open={ballOpen}
        onToggleOpen={onToggleBallOpen}
        precision={ballPrecision}
        onPrecisionChange={onBallPrecisionChange}
        ladderOpen={ladderOpen}
        onToggleLadderOpen={onToggleLadderOpen}
      />

      {trace && current ? (
        <>
          <div className="ti-player">
            <div className="ti-manual-actions">
              <button type="button" className="ti-chip" onClick={() => { setPlaying(false); setStep(0); }} disabled={step === 0}>
                Start
              </button>
              <button type="button" className="ti-chip" onClick={() => { setPlaying(false); setStep((s) => Math.max(0, s - 1)); }} disabled={step === 0}>
                Prev
              </button>
              <button
                type="button"
                className="ti-chip"
                onClick={() => {
                  if (playing) {
                    setPlaying(false);
                  } else {
                    if (step >= maxStep) setStep(0);
                    setPlaying(true);
                  }
                }}
              >
                {playing ? "Pause" : "Play"}
              </button>
              <button type="button" className="ti-chip" onClick={() => { setPlaying(false); setStep((s) => Math.min(maxStep, s + 1)); }} disabled={step >= maxStep}>
                Next
              </button>
              <button type="button" className="ti-chip" onClick={() => { setPlaying(false); setStep(maxStep); }} disabled={step >= maxStep}>
                End
              </button>
              <button
                type="button"
                className={soundOn ? "ti-chip ti-chip-active" : "ti-chip"}
                onClick={() => setSoundOn((v) => !v)}
                title="Play pentatonic tones mapped to Dyck stack height while stepping"
              >
                {soundOn ? "Sound: on" : "Sound: off"}
              </button>
            </div>
            <label className="ti-inspector-slider">
              <span>
                Step {current.step}/{maxStep}
                {current.token ? ` · press ${current.token === "E" ? "EML (0)" : "1 (1)"}` : " · empty stack"}
              </span>
              <input
                type="range"
                min={0}
                max={maxStep}
                value={current.step}
                onChange={(event) => {
                  setPlaying(false);
                  setStep(Number(event.target.value));
                }}
              />
            </label>
            <p className="ti-inspector-stack" aria-live="polite">
              Stack ({current.depth}): {current.stack.length > 0 ? current.stack.join("  |  ") : "empty"}
            </p>
          </div>

          {tree && treeCoords ? (
            <figure className="ti-svg-box">
              <figcaption>
                EML binary tree (K = {maxStep}, depth {tree.maxDepth}
                {tamari && tamari.list.length > 0 && onLoadProgram
                  ? " · click highlighted edges for Tamari rotation"
                  : ""}
                )
              </figcaption>
              <svg viewBox={`0 0 ${treeW} ${treeH}`} className="ti-svg" role="img" aria-label={`EML binary tree with ${maxStep} nodes`}>
                {tree.edges.map((edge, idx) => {
                  const a = treeCoords.get(edge.from);
                  const b = treeCoords.get(edge.to);
                  if (!a || !b) return null;
                  const parentNode = tree.nodes.find((n) => n.id === edge.from);
                  const active = parentNode ? parentNode.step <= current.step : false;
                  const move = tamari?.byEdge.get(`${edge.from}:${edge.to}`) ?? null;
                  if (move && onLoadProgram) {
                    return (
                      <g
                        key={idx}
                        className="ti-svg-edge-tamari"
                        onClick={() => onLoadProgram(move.rpn)}
                      >
                        <line x1={a.cx} y1={a.cy} x2={b.cx} y2={b.cy} className="ti-svg-edge-hit" />
                        <line
                          x1={a.cx}
                          y1={a.cy}
                          x2={b.cx}
                          y2={b.cy}
                          className={active ? "ti-svg-edge is-active is-rotatable" : "ti-svg-edge is-rotatable"}
                        />
                        <title>{`Tamari rotate ${move.direction} → ${move.hex ?? move.rpn} (same K=${maxStep})`}</title>
                      </g>
                    );
                  }
                  return (
                    <line
                      key={idx}
                      x1={a.cx}
                      y1={a.cy}
                      x2={b.cx}
                      y2={b.cy}
                      className={active ? "ti-svg-edge is-active" : "ti-svg-edge"}
                    />
                  );
                })}
                {tree.nodes.map((n) => {
                  const pt = treeCoords.get(n.id);
                  if (!pt) return null;
                  const isCurrent = n.step === current.step;
                  const isDone = n.step <= current.step;
                  const r = tree.leafCount > 20 ? 5.5 : 8;
                  return (
                    <g key={n.id} className={isCurrent ? "ti-svg-node is-current" : isDone ? "ti-svg-node is-done" : "ti-svg-node"}>
                      <circle cx={pt.cx} cy={pt.cy} r={r} />
                      {r >= 7 ? (
                        <text x={pt.cx} y={pt.cy + 3} textAnchor="middle">
                          {n.label}
                        </text>
                      ) : null}
                    </g>
                  );
                })}
              </svg>
            </figure>
          ) : null}

          {tamari && tamari.list.length > 0 && onLoadProgram ? (
            <div className="ti-proof">
              <p className="ti-inspector-note">
                <strong>Tamari neighbors</strong> (same K = {maxStep}, {tamari.list.length} single-edge {tamari.list.length === 1 ? "rotation" : "rotations"}):
              </p>
              <div className="ti-manual-actions">
                {tamari.list.slice(0, 8).map((item, idx) => (
                  <button
                    key={`${item.move.parentId}-${item.move.childId}-${idx}`}
                    type="button"
                    className="ti-chip ti-chip-small"
                    title={`${item.move.direction} rotation → ${item.move.hex ?? item.move.rpn} = ${item.label}${item.jump ? ` (|Δz| = ${item.jump})` : ""}`}
                    onClick={() => onLoadProgram(item.move.rpn)}
                  >
                    {item.move.direction === "right" ? "↻" : "↺"} {item.move.hex ?? item.move.rpn}
                    {item.jump ? ` · Δ${item.jump}` : ` · ${item.label}`}
                  </button>
                ))}
              </div>
            </div>
          ) : null}

          {dyckPoints ? (
            <figure className="ti-svg-box">
              <figcaption>Dyck path · stack height over {maxStep} {maxStep === 1 ? "press" : "presses"} (max {maxStack})</figcaption>
              <svg viewBox={`0 0 ${dyckW} ${dyckH}`} className="ti-svg" role="img" aria-label={`Dyck path stack height profile up to ${maxStack}`}>
                <polyline
                  points={dyckPoints.map((p) => `${p.x.toFixed(1)},${p.y.toFixed(1)}`).join(" ")}
                  className="ti-svg-dyck"
                />
                {dyckPoints[current.step] ? (
                  <>
                    <line
                      x1={dyckPoints[current.step]!.x}
                      y1={dyckPadY}
                      x2={dyckPoints[current.step]!.x}
                      y2={dyckH - dyckPadY}
                      className="ti-svg-cursor"
                    />
                    <circle
                      cx={dyckPoints[current.step]!.x}
                      cy={dyckPoints[current.step]!.y}
                      r={4}
                      className="ti-svg-dot"
                    />
                  </>
                ) : null}
              </svg>
            </figure>
          ) : null}
        </>
      ) : (
        <p className="ti-inspector-note">
          {view?.usesVariables
            ? "Step player and tree view apply to pure 1-and-EML constant circuits (no x or y)."
            : `This circuit has ${view ? view.presses.toString() : "many"} presses; interactive tree and step replay run up to K = ${MAX_TRACE_K}.`}
        </p>
      )}
    </div>
  );
}

export function CircuitInspector({
  node,
  exactParts,
  bound,
  boundNodes,
  target,
  onLoadProgram,
  open,
  onToggleOpen,
  ballOpen,
  onToggleBallOpen,
  ballPrecision,
  onBallPrecisionChange,
  ladderOpen,
  onToggleLadderOpen,
}: {
  node: Node | null;
  exactParts?: ExactParts;
  bound?: Record<string, C>;
  boundNodes?: Record<string, Node>;
  /** The circuit that was evaluated, when `node` reads a variable (operands.ts). */
  target?: Node;
  onLoadProgram?: (program: string) => void;
  open?: boolean;
  onToggleOpen?: (open: boolean) => void;
  ballOpen?: boolean;
  onToggleBallOpen?: (open: boolean) => void;
  ballPrecision?: PrecisionOption;
  onBallPrecisionChange?: (p: PrecisionOption) => void;
  ladderOpen?: boolean;
  onToggleLadderOpen?: (open: boolean) => void;
}) {
  return (
    <Fold summary="Tree, Dyck path & step player" open={open} onToggleOpen={onToggleOpen}>
      <CircuitInspectorBody
        key={node?.id ?? 0}
        node={node}
        exactParts={exactParts}
        bound={bound}
        boundNodes={boundNodes}
        target={target}
        onLoadProgram={onLoadProgram}
        ballOpen={ballOpen}
        onToggleBallOpen={onToggleBallOpen}
        ballPrecision={ballPrecision}
        onBallPrecisionChange={onBallPrecisionChange}
        ladderOpen={ladderOpen}
        onToggleLadderOpen={onToggleLadderOpen}
      />
    </Fold>
  );
}
