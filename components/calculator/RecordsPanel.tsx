import { useMemo } from "react";
import { variableRpnFromNode } from "@/lib/eml/export";
import { evaluateReport, V } from "@/lib/eml/node";
import { compileExpression } from "@/lib/eml/parse";
import { SHORT_PROGRAMS, programNode } from "@/lib/eml/programs";
import {
  CONSTANT_RECORDS,
  OPERATOR_RECORDS,
  leanFileUrl,
  paperSearchText,
  sameOnPrincipalBranch,
} from "@/lib/eml/records";
import { Fold } from "./widgets";

type Props = { onLoadProgram: (word: string) => void };

function WordButton({ word, onLoadProgram, title }: { word: string; onLoadProgram: (word: string) => void; title?: string }) {
  return (
    <button type="button" className="ti-chip ti-chip-small" onClick={() => onLoadProgram(word)} title={title ?? `Load ${word}`}>
      K {word.length}
    </button>
  );
}

function ConstantRows({ onLoadProgram }: Props) {
  const rows = useMemo(
    () =>
      CONSTANT_RECORDS.map((record) => {
        const words = record.ours.map((id) => ({ id, word: SHORT_PROGRAMS[id] ?? "" })).filter((w) => w.word);
        const best = words[0];
        const usesLn0 = (id: string) => {
          try {
            return evaluateReport(programNode(id)).touchedLn0;
          } catch {
            return false;
          }
        };
        const shortest = best ? { ...best, ln0: usesLn0(best.id), principal: sameOnPrincipalBranch(best.word) } : null;
        const strict = record.oursNoLn0Word ?? words.find((w) => !usesLn0(w.id))?.word ?? null;
        return { record, shortest, strict };
      }),
    [],
  );
  return (
    <>
      {rows.map(({ record, shortest, strict }) => (
        <tr key={record.label}>
          <th scope="row">{record.label}</th>
          <td>
            {shortest ? <WordButton word={shortest.word} onLoadProgram={onLoadProgram} /> : "—"}
            {shortest?.ln0 ? <span className="ti-records-tag"> ln 0</span> : null}
            {shortest && !shortest.principal ? <span className="ti-records-tag" title="Conjugate on the principal branch the paper uses"> cut*</span> : null}
          </td>
          <td>{strict && strict !== shortest?.word ? <WordButton word={strict} onLoadProgram={onLoadProgram} /> : shortest && !shortest.ln0 ? "same" : "—"}</td>
          <td>{paperSearchText(record.paper)}</td>
          <td>{record.paper.compiler}</td>
          <td className="ti-records-other">{record.elsewhere ?? ""}</td>
        </tr>
      ))}
    </>
  );
}

function OperatorRows({ onLoadProgram }: Props) {
  const rows = useMemo(
    () =>
      OPERATOR_RECORDS.map((record) => {
        let k: number | null = null;
        try {
          k = variableRpnFromNode(compileExpression(record.source, { x: V("x"), y: V("y") }), 1_000_000)?.length ?? null;
        } catch {
          k = null;
        }
        return { record, k };
      }),
    [],
  );
  return (
    <>
      {rows.map(({ record, k }) => (
        <tr key={record.label}>
          <th scope="row">{record.label}</th>
          <td>
            <a href={leanFileUrl(record.proof)} target="_blank" rel="noreferrer" title={`Lean: ${record.proof}`}>
              K {k ?? "?"}
            </a>
          </td>
          <td>{record.short ? <WordButton word={record.short.word} onLoadProgram={onLoadProgram} title={`Exact when ${record.short.when}`} /> : "—"}</td>
          <td className="ti-records-other">{record.short ? record.short.when : ""}</td>
          <td>{paperSearchText(record.paper)}</td>
          <td>{record.paper.compiler}</td>
        </tr>
      ))}
    </>
  );
}

export function RecordsPanel({ onLoadProgram }: Props) {
  return (
    <Fold summary="Shortest known words, against the paper">
      <p>
        K is the number of presses (the RPN length). These are the shortest words known here, each
        proved in Lean. 0, −1, 2, +iπ on this cut, −2, ln 2, −e, 1/e, e + 1, and e² are proved
        minimal; every other length here is shortest known. The paper columns are Table 4 of{" "}
        <a href="https://arxiv.org/abs/2603.21852" target="_blank" rel="noreferrer">
          Odrzywołek, arXiv 2603.21852
        </a>
        : its exhaustive search (in parentheses, without ±∞; &gt; n where the search timed out with
        nothing up to n) and its compiler. Press a K to load that word.
      </p>
      <div className="ti-table-wrap">
        <table className="ti-table">
          <thead>
            <tr>
              <th scope="col">Constant</th>
              <th scope="col">Here</th>
              <th scope="col">No ln 0</th>
              <th scope="col">Paper search</th>
              <th scope="col">Paper compiler</th>
              <th scope="col">Elsewhere</th>
            </tr>
          </thead>
          <tbody>
            <ConstantRows onLoadProgram={onLoadProgram} />
          </tbody>
        </table>
      </div>
      <p className="ti-inspector-note">
        ln 0: the word goes through ln 0 = −∞, as the paper&apos;s search may. cut*: this calculator
        puts the log&apos;s cut at −π, so ln(−1) = −iπ inside eml; on the principal branch the paper
        uses, the same word gives the conjugate (−i for the i word). Every other word here has the
        same value on both branches. Elsewhere: construction costs printed by eml-eval and
        exp-minus-log, not searches.
      </p>
      <div className="ti-table-wrap">
        <table className="ti-table">
          <thead>
            <tr>
              <th scope="col">Operation</th>
              <th scope="col">Keys (all inputs)</th>
              <th scope="col">Shorter</th>
              <th scope="col">Shorter is exact when</th>
              <th scope="col">Paper search</th>
              <th scope="col">Paper compiler</th>
            </tr>
          </thead>
          <tbody>
            <OperatorRows onLoadProgram={onLoadProgram} />
          </tbody>
        </table>
      </div>
      <p className="ti-inspector-note">
        The keys build circuits that Lean proves for all complex inputs (press K for the theorem).
        The paper&apos;s shortest words, which this calculator also stores, are exact only where the
        last column says: the short subtraction loses 2πi once Im y leaves [−π, π).
      </p>
    </Fold>
  );
}
