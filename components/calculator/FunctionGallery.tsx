import { useMemo, useState } from "react";
import { functionFingerprint } from "@/lib/eml/golf";
import { evaluate, nodeFromRpn } from "@/lib/eml/node";
import { nodeFromCompact } from "@/lib/eml/programs";
import { describeStructure } from "@/lib/eml/structure";
import { Fold } from "./widgets";

type Props = { onLoadProgram: (word: string) => void };

type Entry = { word: string; formula: string; re: (number | null)[]; im: (number | null)[]; hasIm: boolean };

const XS = Array.from({ length: 97 }, (_, i) => -3 + (6 * i) / 96);

/** Every word over the leaves 1 and x with at most `leaves` leaves, shortest first. */
function wordsUpTo(leaves: number): string[] {
  const byLeaves: string[][] = [[], ["1", "x"]];
  for (let n = 2; n <= leaves; n += 1) {
    const out: string[] = [];
    for (let left = 1; left < n; left += 1) {
      for (const a of byLeaves[left] ?? []) for (const b of byLeaves[n - left] ?? []) out.push(`${a}${b}E`);
    }
    byLeaves.push(out);
  }
  return byLeaves.flat();
}

function buildGallery(leaves: number): Entry[] {
  const seen = new Set<string>();
  const entries: Entry[] = [];
  for (const word of wordsUpTo(leaves)) {
    if (!word.includes("x")) continue;
    const node = nodeFromRpn(word.split(""));
    let key: string;
    try {
      key = functionFingerprint(node, (point) => ({ x: point }));
    } catch {
      continue;
    }
    if (seen.has(key)) continue;
    seen.add(key);
    const re: (number | null)[] = [];
    const im: (number | null)[] = [];
    let hasIm = false;
    for (const x of XS) {
      let v: { re: number; im: number };
      try {
        v = evaluate(node, { x: { re: x, im: 0 } });
      } catch {
        v = { re: Number.NaN, im: Number.NaN };
      }
      re.push(Number.isFinite(v.re) ? v.re : null);
      im.push(Number.isFinite(v.im) ? v.im : null);
      if (Number.isFinite(v.im) && Math.abs(v.im) > 1e-12) hasIm = true;
    }
    let formula = word;
    try {
      formula = describeStructure(node, { build: nodeFromCompact, maxLength: 80 }) ?? word;
    } catch {
      formula = word;
    }
    entries.push({ word, formula, re, im, hasIm });
  }
  return entries;
}

function Plot({ entry }: { entry: Entry }) {
  const w = 132;
  const h = 60;
  const values = [...entry.re, ...(entry.hasIm ? entry.im : [])].filter((v): v is number => v !== null);
  const lo = Math.max(-6, Math.min(-1, ...values));
  const hi = Math.min(6, Math.max(1, ...values));
  const sx = (i: number) => (i / (XS.length - 1)) * w;
  const sy = (v: number) => h - ((Math.min(hi, Math.max(lo, v)) - lo) / (hi - lo)) * h;
  const path = (series: (number | null)[]) => {
    let d = "";
    let pen = false;
    series.forEach((v, i) => {
      if (v === null || v < lo - 1e-9 || v > hi + 1e-9) {
        pen = false;
        return;
      }
      d += `${pen ? "L" : "M"}${sx(i).toFixed(1)},${sy(v).toFixed(1)}`;
      pen = true;
    });
    return d;
  };
  // Rounded so the server and the client print the same attribute text.
  const zeroY = Number(sy(0).toFixed(2));
  const zeroX = Number(sx((XS.length - 1) / 2).toFixed(2));
  return (
    <svg className="ti-gallery-plot" viewBox={`0 0 ${w} ${h}`} role="img" aria-label={`plot of ${entry.formula} for x from −3 to 3`}>
      <line x1={0} x2={w} y1={zeroY} y2={zeroY} className="ti-gallery-axis" />
      <line x1={zeroX} x2={zeroX} y1={0} y2={h} className="ti-gallery-axis" />
      <path d={path(entry.re)} className="ti-gallery-re" />
      {entry.hasIm ? <path d={path(entry.im)} className="ti-gallery-im" /> : null}
    </svg>
  );
}

function Gallery({ onLoadProgram }: Props) {
  const [leaves, setLeaves] = useState(4);
  const entries = useMemo(() => buildGallery(leaves), [leaves]);
  return (
    <>
      <p>
        Every distinct function of x that the two keys and x make with at most {2 * leaves - 1} presses, real
        x from −3 to 3: the real part solid, the imaginary part dashed. Press one to load its word.
      </p>
      <div className="ti-manual-actions" role="radiogroup" aria-label="Word length">
        {[3, 4, 5].map((n) => (
          <button key={n} type="button" role="radio" aria-checked={leaves === n} className={leaves === n ? "ti-chip ti-chip-active" : "ti-chip"} onClick={() => setLeaves(n)}>
            K ≤ {2 * n - 1}
          </button>
        ))}
      </div>
      <p className="ti-inspector-note">{entries.length} distinct functions.</p>
      <div className="ti-gallery">
        {entries.map((entry) => (
          <button key={entry.word} type="button" className="ti-gallery-item" onClick={() => onLoadProgram(entry.word)} title={`Load ${entry.word}`}>
            <Plot entry={entry} />
            <span className="ti-gallery-formula">{entry.formula}</span>
            <span className="ti-gallery-word">
              K {entry.word.length} · {entry.word}
            </span>
          </button>
        ))}
      </div>
    </>
  );
}

export function FunctionGallery({ onLoadProgram }: Props) {
  return (
    <Fold summary="Gallery: every small function of x">
      <Gallery onLoadProgram={onLoadProgram} />
    </Fold>
  );
}
