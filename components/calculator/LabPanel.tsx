import { useEffect, useRef, useState } from "react";
import { LAB_OPERATORS, parseFitData, type FitPoint, type TargetHit } from "@/lib/eml/lab";
import { referenceExpression } from "@/lib/eml/parse";
import { Fold } from "./widgets";

type Props = { onLoadProgram: (word: string) => void };

type WorkerReply =
  | { type: "progress"; request: number; line: string }
  | { type: "error"; request: number; message: string }
  | { type: "lab-done"; request: number; constants: TargetHit[]; functions: TargetHit[]; constantK: number; functionK: number; capped: boolean }
  | { type: "fit-done"; request: number; best: { word: string; error: number }[]; searched: number; maxK: number; capped: boolean };

/** One search worker at a time; starting another or leaving ends it. */
function useSearchWorker(onReply: (reply: WorkerReply) => void) {
  const workerRef = useRef<Worker | null>(null);
  const requestRef = useRef(0);
  const replyRef = useRef(onReply);
  useEffect(() => {
    replyRef.current = onReply;
  });
  useEffect(() => () => workerRef.current?.terminate(), []);
  function stop() {
    requestRef.current += 1;
    workerRef.current?.terminate();
    workerRef.current = null;
  }
  function start(payload: Record<string, unknown>): string | null {
    stop();
    if (typeof Worker === "undefined") return "Web Workers are not available in this browser.";
    let worker: Worker;
    try {
      worker = new Worker(new URL("../../lib/eml/lab.worker.ts", import.meta.url));
    } catch {
      return "The search worker could not be started.";
    }
    const request = requestRef.current;
    workerRef.current = worker;
    worker.onmessage = (event: MessageEvent<WorkerReply>) => {
      if (event.data.request !== request) return;
      if (event.data.type !== "progress") {
        worker.terminate();
        if (workerRef.current === worker) workerRef.current = null;
      }
      replyRef.current(event.data);
    };
    worker.onerror = () => {
      if (requestRef.current !== request) return;
      worker.terminate();
      if (workerRef.current === worker) workerRef.current = null;
      replyRef.current({ type: "error", request, message: "The search worker failed." });
    };
    worker.postMessage({ ...payload, request });
    return null;
  }
  return { start, stop };
}

function HitRow({ hit, loadable, onLoadProgram }: { hit: TargetHit; loadable: boolean; onLoadProgram: (word: string) => void }) {
  return (
    <tr>
      <th scope="row">{hit.label}</th>
      <td>
        {hit.word && loadable ? (
          <button type="button" className="ti-chip ti-chip-small" onClick={() => onLoadProgram(hit.word as string)} title={`Load ${hit.word}`}>
            K {hit.k}
          </button>
        ) : hit.word ? (
          `K ${hit.k}`
        ) : (
          "—"
        )}
      </td>
      <td className="ti-records-other ti-structure">{hit.word && hit.word.length <= 40 ? hit.word : ""}</td>
    </tr>
  );
}

function OperatorLab({ onLoadProgram }: Props) {
  const [opId, setOpId] = useState("eml");
  const [allowInfinity, setAllowInfinity] = useState(true);
  const [line, setLine] = useState("Pick a gate and a constant, then search.");
  const [result, setResult] = useState<{ op: string; constants: TargetHit[]; functions: TargetHit[]; constantK: number; functionK: number } | null>(null);
  const worker = useSearchWorker((reply) => {
    if (reply.type === "progress") setLine(reply.line);
    else if (reply.type === "error") setLine(reply.message);
    else if (reply.type === "lab-done") {
      setResult({ op: opId, constants: reply.constants, functions: reply.functions, constantK: reply.constantK, functionK: reply.functionK });
      setLine(reply.capped ? "Done (the last level was cut short)." : "Done.");
    }
  });
  const op = LAB_OPERATORS.find((o) => o.id === opId) ?? LAB_OPERATORS[0]!;
  return (
    <>
      <p>
        One gate and one constant make everything on this calculator. Other pairs work too, or almost.
        This searches every word of a gate and its constant, keeping the shortest word for each value,
        and reports the shortest it finds for some targets. Floats only, at sample points: a hint, not a proof.
      </p>
      <div className="ti-manual-actions" role="radiogroup" aria-label="Gate">
        {LAB_OPERATORS.map((o) => (
          <button
            key={o.id}
            type="button"
            role="radio"
            aria-checked={opId === o.id}
            className={opId === o.id ? "ti-chip ti-chip-active" : "ti-chip"}
            onClick={() => setOpId(o.id)}
          >
            {o.formula}, with {o.constantLabel}
          </button>
        ))}
      </div>
      <label className="ti-check">
        <input type="checkbox" checked={allowInfinity} onChange={(event) => setAllowInfinity(event.target.checked)} /> allow ln 0 = −∞ inside a word
      </label>
      <div className="ti-manual-actions">
        <button
          type="button"
          className="ti-text-btn ti-text-btn-strong"
          onClick={() => {
            const error = worker.start({ type: "lab", op: opId, allowInfinity });
            setResult(null);
            setLine(error ?? `Searching ${op.formula} with ${op.constantLabel}…`);
          }}
        >
          Search
        </button>
      </div>
      <p className="ti-inspector-note" aria-live="polite">
        {line}
      </p>
      {result ? (
        <div className="ti-table-wrap">
          <table className="ti-table">
            <thead>
              <tr>
                <th scope="col">Target</th>
                <th scope="col">Shortest K</th>
                <th scope="col">Word</th>
              </tr>
            </thead>
            <tbody>
              {result.constants.map((hit) => (
                <HitRow key={`c${hit.label}`} hit={hit} loadable={result.op === "eml"} onLoadProgram={onLoadProgram} />
              ))}
              {result.functions.map((hit) => (
                <HitRow key={`f${hit.label}`} hit={hit} loadable={result.op === "eml"} onLoadProgram={onLoadProgram} />
              ))}
            </tbody>
          </table>
          <p className="ti-inspector-note">
            Constants searched to K {result.constantK}, functions of x to K {result.functionK}, matched at four complex
            points inside the strip −π &lt; Im &lt; π. A dash means none that short.
            {result.op === "eml" ? " Press a K to load the word." : " Only the eml words run on this calculator."}
          </p>
        </div>
      ) : null}
    </>
  );
}

const DEFAULT_DATA = "0.5 0.6487212707\n1 1.7182818285\n1.5 3.4816890703\n2 6.3890560989";

function DataFit({ onLoadProgram }: Props) {
  const [text, setText] = useState(DEFAULT_DATA);
  const [expr, setExpr] = useState("exp(x) - 1");
  const [line, setLine] = useState("Enter x and y pairs, one per line, or fill them from an expression.");
  const [best, setBest] = useState<{ word: string; error: number }[]>([]);
  const worker = useSearchWorker((reply) => {
    if (reply.type === "progress") setLine(reply.line);
    else if (reply.type === "error") setLine(reply.message);
    else if (reply.type === "fit-done") {
      setBest(reply.best);
      const exact = reply.best.filter((b) => b.error < 1e-9).length;
      setLine(
        `${reply.searched.toLocaleString("en-US")} distinct functions to K ${reply.maxK}${reply.capped ? " (cut short)" : ""}. ` +
          (exact > 0 ? `${exact} fit every point.` : "None fits every point; the closest are below."),
      );
    }
  });
  function fill() {
    const xs = (() => {
      try {
        const data = parseFitData(text);
        return data.length > 0 ? data.map((p) => p.x) : [0.5, 1, 1.5, 2];
      } catch {
        return [0.5, 1, 1.5, 2];
      }
    })();
    const rows: string[] = [];
    for (const x of xs) {
      const v = referenceExpression(expr, { x: { re: x, im: 0 } });
      if (!v || !Number.isFinite(v.re) || Math.abs(v.im) > 1e-12) {
        setLine(`${expr} is not a finite real number at x = ${x}.`);
        return;
      }
      rows.push(`${x} ${Number(v.re.toPrecision(11))}`);
    }
    setText(rows.join("\n"));
    setLine(`Filled from ${expr}.`);
  }
  function search() {
    let data: FitPoint[];
    try {
      data = parseFitData(text);
    } catch (err) {
      setLine(err instanceof Error ? err.message : "Could not read the data.");
      return;
    }
    if (data.length < 2) {
      setLine("Give at least two points.");
      return;
    }
    setBest([]);
    const error = worker.start({ type: "fit", data, maxLeaves: 8, allowInfinity: true });
    setLine(error ?? "Searching…");
  }
  return (
    <>
      <p>
        Finds the shortest words in 1 and x whose values pass through your points, searching every word up to K 15.
        Floats, at your points only: check a hit with the inspector.
      </p>
      <label className="ti-label">
        Points, x and y per line
        <textarea className="ti-field ti-textarea" rows={5} value={text} onChange={(event) => setText(event.target.value)} spellCheck={false} />
      </label>
      <div className="ti-manual-actions">
        <label className="ti-label ti-inline-label">
          f(x) =
          <input className="ti-field" value={expr} onChange={(event) => setExpr(event.target.value)} spellCheck={false} autoComplete="off" />
        </label>
        <button type="button" className="ti-text-btn" onClick={fill}>
          Fill y from f
        </button>
        <button type="button" className="ti-text-btn ti-text-btn-strong" onClick={search}>
          Search
        </button>
      </div>
      <p className="ti-inspector-note" aria-live="polite">
        {line}
      </p>
      {best.length > 0 ? (
        <div className="ti-chips">
          {best.map((b) => (
            <button key={b.word} type="button" className="ti-chip" onClick={() => onLoadProgram(b.word)} title={`Load ${b.word}`}>
              K {b.word.length} · {b.word.length <= 24 ? b.word : `${b.word.slice(0, 22)}…`} · {b.error < 1e-9 ? "fits" : `off by ${b.error.toPrecision(2)}`}
            </button>
          ))}
        </div>
      ) : null}
    </>
  );
}

export function LabPanel({ onLoadProgram }: Props) {
  return (
    <>
      <Fold summary="Operator lab: other gates and constants">
        <OperatorLab onLoadProgram={onLoadProgram} />
      </Fold>
      <Fold summary="Fit a word to data">
        <DataFit onLoadProgram={onLoadProgram} />
      </Fold>
    </>
  );
}
