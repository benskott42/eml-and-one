import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary } from "../../../components/calculator/operands";
import { screenReading, type ExactEngine } from "../../../components/calculator/exactEngine";
import { shareTarget } from "../../../components/calculator/shareUrl";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import {
  V,
  exportPrecisionRegistry,
  importPrecisionRegistry,
  isolateCircuit,
  nodeFromRpn,
  resetPrecisionRegistryForTests,
  type Node,
} from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { exactPayload, reportText } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Integer powers of a real pole and of a directed infinity dropped the sign.
 * (−1/0)^3 printed +∞, exp of that printed ∞, and (−∞)^(−1) printed +0.
 * (∞i)^(−2) is the same negative-power rule on another quarter: 1/(−∞) = −0.
 *
 * A pole whose sign only a builder's note knew, such as (−1/0)·cos(2), reads −∞ as a bare
 * word. A power circuit built from it, opened fresh, read 1, and its negation read −1.
 * That power now refuses, and a link is copied only when the fresh word reads as the screen
 * does. Each such row must be the true value or a refusal: typed, loaded, and opened by link.
 */
const engine: ExactEngine = { ballExactReport, exactPayload };
const read = (node: Node) => screenReading(engine, node, "exact").replace(/​/g, "");

/** The program word of a typed expression. */
function wordOf(source: string): string {
  const w = variableRpnFromNode(compileExpression(source, { x: V("x"), y: V("y"), z: V("z") }), 100_000);
  if (!w) throw new Error("no word for " + source);
  return Array.isArray(w) ? w.join("") : w;
}

/**
 * The word read in a fresh session: no structural notes from the typed build (a pasted
 * program on another browser). Restores the registry afterwards, as check 109 does.
 */
function freshSession(word: string): string {
  const snapshot = exportPrecisionRegistry();
  resetPrecisionRegistryForTests();
  try {
    return read(isolateCircuit(() => nodeFromRpn(word.split(""))));
  } finally {
    resetPrecisionRegistryForTests();
    importPrecisionRegistry(snapshot);
  }
}

/** The screen's reading of the word loaded, and of the link's word opened fresh (null: no link). */
function loadedReadings(source: string): { loaded: string; link: string | null } {
  const word = wordOf(source);
  const item: Entry = { ...entry(nodeFromRpn(word.split("")), word, "exact", {}, {}), source: { prog: word }, fieldTexts: {} };
  const loaded = read(item.target ?? item.node);
  const target = shareTarget(item, { x: "2", y: "2", z: "3" }, read);
  if (!target || target.prog === undefined) return { loaded, link: null };
  return { loaded, link: read(isolateCircuit(() => nodeFromRpn((target.prog ?? "").split("")))) };
}
function shown(node: Node): string {
  const packed = packCircuit(node);
  const report = reportUnpacked(packed.tokens, packed.root, 80_000, {}).report;
  return (report.unverified ? "refused" : reportText(report)).replace(/\u200b/g, "");
}

const typed = (source: string, x = "2", y = "2") => shown(compileSubmission(source, x, y).node);
const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const pow = (a: string, b: string) => {
  const pressed = pressBinary("pow", push(a), push(b));
  return shown(pressed.target ?? pressed.node);
};

const checkModule: CheckModule = {
  id: 242,
  weight: 1500,
  run(ctx) {
    const expect = (label: string, got: string, want: string) => {
      if (got !== want) ctx.fail("FAIL check 242", label, "got", got, "want", want);
    };

    expect("(-1/0)^3", typed("(-1/0)^3"), "−∞");
    expect("exp((-1/0)^3)", typed("exp((-1/0)^3)"), "0");
    expect("x^y x=-inf y=-1", typed("x^y", "-inf", "-1"), "−0");
    expect("1/(x^y)", typed("1/(x^y)", "-inf", "-1"), "−∞");
    expect("ln(x^y)", typed("ln(x^y)", "-inf", "-1"), "−∞ + 3.14159265359i");
    expect("(1/(pi-pi)*(-1))^3", typed("(1/(pi-pi)*(-1))^3"), "−∞");
    // Unfiled neighbor: another quarter, same negative integer power.
    expect("(inf*i)^-2", typed("(inf*i)^-2"), "refused");

    expect("(-1/0)^2", typed("(-1/0)^2"), "∞");
    expect("(inf*i)^-1", typed("(inf*i)^-1"), "refused");
    expect("(-inf)^(-2)", typed("(-inf)^(-2)"), "0");
    expect("(-inf)^3", typed("(-inf)^3"), "−∞");

    expect("keys (-1/0)^3", pow("-1/0", "3"), "−∞");
    expect("keys (-inf)^(-1)", pow("-inf", "-1"), "−0");

    // The sign is only in the note: the value, or a refusal, never another value.
    // (A refusal is "unverified" on the screen and "refused" on the wire.)
    const refuses = (got: string) => got === "refused" || got === "unverified";
    const rows: [string, string][] = [
      ["((-1/0)*cos(2))^3", "∞"],
      ["((-1/0)*cos(2))^1", "∞"],
      ["((-1/0)*cos(2))^2", "∞"],
      ["((-1/0)*cos(2))^9", "∞"],
      ["((-1/0)*cos(2))^(10^30)", "∞"],
      ["((-1/0)*cos(2))^sqrt(4)", "∞"],
      ["-(((-1/0)*cos(2))^3)", "−∞"],
      ["(((-1/0)*cos(2))^3)^3", "∞"],
      ["((-1/0)*sin(4))^3", "∞"],
      ["((-1/0)*atan(-1))^3", "∞"],
      ["((-1/0)*cos(1))^3", "−∞"],
      ["(-1/0)*cos(1)^3", "−∞"],
      ["((1/0)*cos(1))^3", "∞"],
      ["((-1/0)*cos(2))^(-3)", "0"],
      // A pole built by a division or a sum has the same lost note.
      ["((cos(2)/0)*2)^2", "∞"],
      ["((cos(2)/0)*2)^3", "−∞"],
      ["((atan(-1)/0)*2)^2", "∞"],
      ["exp(((cos(2)/0)*2)^2)", "∞"],
      ["((sqrt(2)*(-(1/0)))+1)^3", "−∞"],
      ["(cos(2)/0)^3", "−∞"],
      ["(tanh(-1)/0)^3", "−∞"],
      ["((10^400)*(1/0))^3", "∞"],
      // Two unsigned-constant poles used to cancel their errors.
      ["((tanh(-1)/0)^3*((-1/0)*2)^3)", "∞"],
      ["((10^400)*(-1/0))^3*(1/((-sqrt(2))*0))^3", "∞"],
      // A pole times a non-integer factor kept a noted sign that a sum and a reciprocal
      // then certified with the other sign, and sqrt of a note-only pole read 1 fresh.
      ["1/(1/((sqrt(2)*(-(1/0)))+cos(2)))", "−∞"],
      ["1/((sqrt(2)*(-(1/0)))+cos(2))", "−0"],
      ["1/((sqrt(2)*(-(1/0)))+atan(-1))", "−0"],
      ["1/((sqrt(2)*(-(1/0)))+(pi-3))", "−0"],
      ["1/(((sqrt(2)*(-(1/0)))+(pi-3))^3)", "−0"],
      ["sqrt((cos(2)/0)*(-3))", "∞"],
    ];
    for (const [source, want] of rows) {
      const typedText = typed(source);
      if (typedText !== want && !refuses(typedText)) ctx.fail("FAIL check 242 typed", source, "got", typedText, "want", want);
      // No program word for the row (the build refuses): a refusal, so nothing to read loaded.
      let readings: { loaded: string; link: string | null };
      try {
        readings = loadedReadings(source);
      } catch (e) {
        if (e instanceof Error && e.message.startsWith("no word for")) continue;
        throw e;
      }
      const { loaded, link } = readings;
      if (loaded !== want && !refuses(loaded)) ctx.fail("FAIL check 242 loaded", source, "got", loaded, "want", want);
      if (link !== null && link !== want && !refuses(link)) ctx.fail("FAIL check 242 link", source, "got", link, "want", want);
      // The word opened fresh, as a pasted program. Without the notes a bare pole word can
      // read the other infinity (main does too), but a power of a pole is never finite:
      // the circuit built from a note-only pole read 1, −1 and e.
      const fresh = freshSession(wordOf(source));
      const infinite = ["∞", "−∞", "0", "−0"].includes(fresh) || refuses(fresh);
      if (!infinite) ctx.fail("FAIL check 242 fresh", source, "got", fresh, "want", want);
    }
  },
};

export default checkModule;
