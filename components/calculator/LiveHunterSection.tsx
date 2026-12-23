import { useEffect, useMemo, useRef, useState } from "react";
import { formatC } from "@/lib/eml/format";
import { parseHunterTarget } from "@/lib/eml/hunter-target";
import {
  createHunterSession,
  type HunterHistoryPoint,
  type HunterHit,
  type HunterSession,
  type HunterSnapshot,
} from "@/lib/eml/live-hunter";

const HUNTER_PRESETS: readonly { label: string; value: string }[] = [
  { label: "42", value: "42" },
  { label: "137", value: "137" },
  { label: "φ", value: "phi" },
  { label: "e^π", value: "e^pi" },
  { label: "√7", value: "sqrt(7)" },
  { label: "π/3", value: "pi/3" },
  { label: "1+2i", value: "1+2i" },
  { label: "22/7", value: "22/7" },
];

function formatRelErr(err: number): string {
  if (!Number.isFinite(err)) return "—";
  if (err === 0) return "0 (exact)";
  if (err < 1e-12) return `${err.toExponential(1)} (exact)`;
  if (err < 1e-3) return err.toExponential(2);
  return err.toPrecision(3);
}

function ConvergenceSparkline({ history }: { history: readonly HunterHistoryPoint[] }) {
  if (history.length < 2) return null;
  const width = 260;
  const height = 54;
  const padX = 6;
  const padY = 6;
  const maxEval = Math.max(1, history[history.length - 1]!.evals);
  const logVals = history.map((pt) => {
    const clamped = Math.max(1e-16, Math.min(10, pt.bestRelError));
    return Math.log10(clamped);
  });
  const minLog = Math.min(-14, ...logVals);
  const maxLog = Math.max(0, ...logVals);
  const spanLog = Math.max(1, maxLog - minLog);

  const coords = history.map((pt, idx) => {
    const x = padX + ((width - 2 * padX) * pt.evals) / maxEval;
    const y = padY + ((height - 2 * padY) * (maxLog - logVals[idx]!)) / spanLog;
    return `${x.toFixed(1)},${y.toFixed(1)}`;
  });

  const last = history[history.length - 1]!;
  return (
    <div className="ti-hunter-spark">
      <svg
        viewBox={`0 0 ${width} ${height}`}
        className="ti-hunter-spark-svg"
        role="img"
        aria-label={`Convergence sparkline across ${last.evals} evaluations`}
      >
        <line x1={padX} y1={height - padY} x2={width - padX} y2={height - padY} className="ti-hunter-axis" />
        <polyline points={coords.join(" ")} className="ti-hunter-line" />
      </svg>
      <div className="ti-hunter-spark-cap">
        log₁₀(rel err): {logVals[0]!.toFixed(1)} → {logVals[logVals.length - 1]!.toFixed(1)} · K {last.bestK}
      </div>
    </div>
  );
}

function nowMs(): number {
  return typeof performance !== "undefined" ? performance.now() : Date.now();
}

export function LiveHunterSection({ onLoadProgram }: { onLoadProgram?: (program: string) => void }) {
  const [targetInput, setTargetInput] = useState("42");
  const [maxK, setMaxK] = useState(65);
  const [strict, setStrict] = useState(false);
  const [running, setRunning] = useState(false);
  const [snapshot, setSnapshot] = useState<HunterSnapshot | null>(null);
  const [evalsPerSec, setEvalsPerSec] = useState(0);
  const [elapsedMs, setElapsedMs] = useState(0);
  const [errorMsg, setErrorMsg] = useState<string | null>(null);

  const workerRef = useRef<Worker | null>(null);
  const fallbackTimerRef = useRef<ReturnType<typeof setTimeout> | null>(null);
  const fallbackSessionRef = useRef<HunterSession | null>(null);
  const requestRef = useRef(0);

  const parsedTarget = useMemo(() => parseHunterTarget(targetInput), [targetInput]);

  function stopHunt() {
    requestRef.current += 1;
    if (fallbackTimerRef.current !== null) {
      clearTimeout(fallbackTimerRef.current);
      fallbackTimerRef.current = null;
    }
    fallbackSessionRef.current = null;
    if (workerRef.current) {
      workerRef.current.postMessage({ type: "stop" });
      workerRef.current.terminate();
      workerRef.current = null;
    }
    setRunning(false);
  }

  useEffect(() => {
    return () => {
      if (fallbackTimerRef.current !== null) clearTimeout(fallbackTimerRef.current);
      workerRef.current?.terminate();
      workerRef.current = null;
    };
  }, []);

  function startFallbackLoop(req: number, targetRe: number, targetIm: number, kLimit: number, strictMode: boolean) {
    const started = nowMs();
    const session = createHunterSession({
      targetRe,
      targetIm,
      maxK: kLimit,
      strict: strictMode,
      topCount: 6,
    });
    fallbackSessionRef.current = session;
    const initial = session.stepBatch(1);
    const initElapsed = Math.max(1, nowMs() - started);
    setSnapshot(initial);
    setElapsedMs(Math.round(initElapsed));
    setEvalsPerSec(Math.round((initial.evals * 1000) / initElapsed));

    const step = () => {
      if (requestRef.current !== req || fallbackSessionRef.current !== session) return;
      const snap = session.stepBatch(240);
      const elapsed = Math.max(1, nowMs() - started);
      setSnapshot(snap);
      setElapsedMs(Math.round(elapsed));
      setEvalsPerSec(Math.round((snap.evals * 1000) / elapsed));
      fallbackTimerRef.current = setTimeout(step, 30);
    };
    fallbackTimerRef.current = setTimeout(step, 16);
  }

  function startHunt(overrideInput?: string) {
    const raw = overrideInput ?? targetInput;
    const target = parseHunterTarget(raw);
    if (!target) {
      setErrorMsg("Enter a number or expression (e.g. 42, 137, phi, e^pi, sqrt(7), 1+2i, 22/7).");
      return;
    }
    stopHunt();
    setErrorMsg(null);
    setSnapshot(null);
    setEvalsPerSec(0);
    setElapsedMs(0);
    setRunning(true);

    const req = requestRef.current;

    if (typeof Worker === "undefined") {
      startFallbackLoop(req, target.re, target.im, maxK, strict);
      return;
    }

    let worker: Worker;
    try {
      worker = new Worker(new URL("../../lib/eml/hunter.worker.ts", import.meta.url));
    } catch {
      startFallbackLoop(req, target.re, target.im, maxK, strict);
      return;
    }
    workerRef.current = worker;

    worker.onmessage = (
      event: MessageEvent<{
        type: string;
        request?: number;
        snapshot?: HunterSnapshot;
        elapsedMs?: number;
        evalsPerSec?: number;
        message?: string;
      }>,
    ) => {
      const data = event.data;
      if (!data || data.request !== req) return;
      if (data.type === "progress" && data.snapshot) {
        setSnapshot(data.snapshot);
        setElapsedMs(data.elapsedMs ?? 0);
        setEvalsPerSec(data.evalsPerSec ?? 0);
      } else if (data.type === "error") {
        setErrorMsg(data.message ?? "The live hunter stopped unexpectedly.");
        stopHunt();
      }
    };

    worker.onerror = () => {
      if (requestRef.current !== req) return;
      setErrorMsg("Live hunter worker failed; falling back to main-thread chunks.");
      worker.terminate();
      if (workerRef.current === worker) workerRef.current = null;
      startFallbackLoop(req, target.re, target.im, maxK, strict);
    };

    worker.postMessage({
      type: "start",
      request: req,
      targetRe: target.re,
      targetIm: target.im,
      maxK,
      strict,
    });
  }

  function handlePreset(val: string) {
    setTargetInput(val);
    if (running) {
      startHunt(val);
    }
  }

  const best: HunterHit | null = snapshot?.best ?? null;

  return (
    <div className="ti-bin-section ti-hunter">
      <p className="ti-inspector-note">
        <strong>Live EML Record Hunter</strong> — evolutionary Tamari + bit-opcode + subtree search running
        live in a background Web Worker. Type any constant or expression, watch K and error shrink, and load
        the winner straight into the calculator.
      </p>

      <div className="ti-manual-actions">
        <input
          type="text"
          className="ti-field ti-bin-input"
          aria-label="Target constant or expression for live EML hunter"
          value={targetInput}
          onChange={(e) => setTargetInput(e.target.value)}
          onKeyDown={(e) => {
            if (e.key === "Enter") startHunt();
          }}
          placeholder="42, 137, phi, e^pi, 1+2i"
        />
        <button
          type="button"
          className={running ? "ti-chip ti-chip-active" : "ti-chip"}
          onClick={() => (running ? stopHunt() : startHunt())}
        >
          {running ? "Stop hunt" : "Hunt"}
        </button>
        {snapshot && !running ? (
          <button
            type="button"
            className="ti-chip"
            onClick={() => {
              setSnapshot(null);
              setEvalsPerSec(0);
              setElapsedMs(0);
              setErrorMsg(null);
            }}
          >
            Reset
          </button>
        ) : null}
      </div>

      <div className="ti-manual-actions">
        {HUNTER_PRESETS.map((preset) => (
          <button
            key={preset.label}
            type="button"
            className={
              targetInput.trim().toLowerCase() === preset.value.toLowerCase()
                ? "ti-chip ti-chip-small ti-chip-active"
                : "ti-chip ti-chip-small"
            }
            onClick={() => handlePreset(preset.value)}
          >
            {preset.label}
          </button>
        ))}
      </div>

      <div className="ti-hunter-controls">
        <label className="ti-inspector-slider ti-hunter-slider">
          <span>Max K = {maxK}</span>
          <input
            type="range"
            min={25}
            max={95}
            step={2}
            value={maxK}
            onChange={(e) => setMaxK(Number(e.target.value))}
          />
        </label>
        <label className="ti-hunter-check">
          <input
            type="checkbox"
            checked={strict}
            onChange={(e) => setStrict(e.target.checked)}
          />
          <span>Strict (no ln 0)</span>
        </label>
      </div>

      <div className="ti-inspector-note" aria-live="polite">
        {errorMsg ? (
          <span>{errorMsg}</span>
        ) : parsedTarget ? (
          <span>
            Target: <code>{formatC({ re: parsedTarget.re, im: parsedTarget.im })}</code>
            {snapshot ? (
              <>
                {" · "}
                {running ? "Hunting" : "Stopped"} · {snapshot.evals.toLocaleString()} evals (
                {evalsPerSec.toLocaleString()}/s) · gen {snapshot.generations} · {(elapsedMs / 1000).toFixed(1)}s
              </>
            ) : null}
          </span>
        ) : (
          <span>Cannot parse target expression.</span>
        )}
      </div>

      {best ? (
        <div className="ti-inspector-stack ti-hunter-best" aria-live="polite">
          <div className="ti-hunter-best-head">
            <strong>
              Best: K = {best.k}
              {best.hex ? ` · ${best.hex}` : ""}
            </strong>
            <span className="ti-hunter-badges">
              {best.exactMatch ? <span className="ti-hunter-badge is-exact">exact float</span> : null}
              <span className="ti-hunter-badge">{best.usesLn0 ? "uses ln 0" : "strict ℂ"}</span>
              <span className="ti-hunter-badge">{best.origin}</span>
            </span>
          </div>
          <div>
            Value: <code>{formatC({ re: best.re, im: best.im })}</code> · rel err{" "}
            <code>{formatRelErr(best.relError)}</code>
          </div>
          {onLoadProgram ? (
            <div className="ti-manual-actions">
              <button
                type="button"
                className="ti-chip ti-chip-small"
                onClick={() => onLoadProgram(best.rpn)}
              >
                Load into Calculator
              </button>
            </div>
          ) : null}
          <ConvergenceSparkline history={snapshot?.history ?? []} />
        </div>
      ) : null}

      {snapshot && snapshot.topHits.length > 0 ? (
        <div className="ti-hunter-board">
          <div className="ti-hunter-board-title">Top {snapshot.topHits.length} circuits</div>
          <ul className="ti-hunter-list">
            {snapshot.topHits.map((hit, idx) => (
              <li key={hit.bits} className="ti-hunter-row">
                <span className="ti-hunter-rank">#{idx + 1}</span>
                <span className="ti-hunter-meta">
                  <strong>K {hit.k}</strong>
                  {hit.hex ? ` · ${hit.hex}` : ""} · <code>{formatC({ re: hit.re, im: hit.im })}</code> · err{" "}
                  <code>{formatRelErr(hit.relError)}</code>
                  {hit.usesLn0 ? " · ln 0" : ""}
                </span>
                {onLoadProgram ? (
                  <button
                    type="button"
                    className="ti-chip ti-chip-small"
                    onClick={() => onLoadProgram(hit.rpn)}
                  >
                    Load
                  </button>
                ) : null}
              </li>
            ))}
          </ul>
        </div>
      ) : null}
    </div>
  );
}
