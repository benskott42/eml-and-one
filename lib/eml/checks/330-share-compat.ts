import { readFileSync } from "node:fs";
import { entry } from "../../../components/calculator/entry";
import { INITIAL_X, INITIAL_Y, INITIAL_Z, readScalar } from "../../../components/keyTables";
import { parseShareParams } from "../../../components/calculator/shareUrl";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { isolateCircuit, nodeFromRpn } from "../node";
import { parseProgramInput } from "../programIndex";
import { reportText } from "../report";
import type { CheckModule } from "./_types";

/**
 * Check 330: share links and copied words from earlier releases.
 *
 * probes/share-compat.json holds links and words that the code of v1.1.1 (words only),
 * v1.2.0, v1.3.0 and v1.4.0 made themselves (git archive of the tag, that tag's buildShareUrl,
 * shareTarget and variableRpnFromNode), with the value that same tag read for each.
 * Each one is opened with the loader this build uses (parseShareParams, compileSubmission,
 * parseProgramInput, nodeFromRpn with the fields bound) and must do one of:
 *   - read the same text as the old tag (the precision wording may name another digit count),
 *   - be refused with a message (an Error, or the certificate's "refused"),
 *   - where the old tag refused, read the value this build reads for the typed source, or
 *   - be one of the CORRECTED readings below, which were wrong on purpose-fixed branch cuts.
 * A different number is a failure. Every link must also parse to the same parameters.
 */
type Fixture = {
  t: string;
  k: "word" | "link" | "params";
  s: string;
  x: string;
  y: string;
  z: string;
  v: string;
  w?: string;
  u?: string;
  p?: Record<string, unknown>;
};

const MAX_NODES = 80_000;

/**
 * Old readings that were wrong and were corrected on purpose (CHANGELOG: "Real asin and acos past
 * ±1 are on the Annex G bank", and catanh(x + 0i) for real x > 1). Opening such a link now
 * reads the Annex G value for the typed real; nothing else may differ.
 */
const CORRECTED: { t: string; s: string; old: string; now: string }[] = [
  { t: "v1.2.0", s: "asin(2)", old: "1.570796326795 − 1.316957896925i", now: "1.570796326795 + 1.316957896925i" },
  { t: "v1.2.0", s: "acos(2)", old: "1.316957896925i", now: "−1.316957896925i" },
  { t: "v1.2.0", s: "atanh(2)", old: "0.549306144334 − 1.570796326795i", now: "0.549306144334 + 1.570796326795i" },
];

/** Same digits. Bound wording may name another N or the newer |Re|/|Im| label, and a bound on a zero part may now be a plain real. */
function sameReading(old: string, now: string): boolean {
  const canon = (text: string): string => {
    let s = text;
    s = s.replace(/ \+ \(0 to \d+ digits\)i$/, " + IMBOUND");
    s = s.replace(/ \+ \(\|Im\| < 10\^[−-]\d+\)$/, " + IMBOUND");
    s = s.replace(/^\(0 to \d+ digits\)/, "REBOUND");
    s = s.replace(/^\(\|Re\| < 10\^[−-]\d+\)/, "REBOUND");
    if (/^0 to \d+ digits$/.test(text) || /^\|(?:Re|Im)\| < 10\^[−-]\d+(?:, \|Im\| < 10\^[−-]\d+)?$/.test(text)) return "WHOLEBOUND";
    return s;
  };
  const a = canon(old);
  const b = canon(now);
  return a === b || a.replace(/ \+ IMBOUND$/, "") === b;
}

const read = (node: Parameters<typeof ballExactReport>[0]): string => {
  const r = ballExactReport(node, {}, { maxNodes: MAX_NODES });
  return r.unverified ? "refused" : reportText(r).replace(/​/g, "");
};

function readProgram(prog: string, f: { x: string; y: string; z: string }): string {
  return isolateCircuit(() => {
    const parsed = parseProgramInput(prog);
    if (parsed.kind !== "word") throw new Error("not a word");
    const bound: Record<string, ReturnType<typeof readScalar>> = {};
    for (const name of ["x", "y", "z"] as const) if (parsed.word.includes(name)) bound[name] = readScalar(f[name], name);
    const item = entry(nodeFromRpn(parsed.word.split("")), parsed.word, "exact", {}, bound);
    return read(item.target ?? item.node);
  });
}

/** What opening the link or word reads now: a text, or "ERR:" and the message of a clean refusal. */
function openNow(r: Fixture): { parsed: Record<string, unknown> | null; text: string } {
  let params: ReturnType<typeof parseShareParams> | null = null;
  let prog = r.w ?? null;
  let expr: string | null = null;
  let f = { x: r.x, y: r.y, z: r.z };
  if (r.u !== undefined) {
    params = parseShareParams(new URL(r.u).search);
    prog = params.prog;
    expr = params.expr;
    f = { x: params.xText ?? INITIAL_X, y: params.yText ?? INITIAL_Y, z: params.zText ?? INITIAL_Z };
  }
  const slim = params
    ? Object.fromEntries(Object.entries(params).filter(([k, v]) => v !== null && k !== "hasAny"))
    : null;
  try {
    if (prog) return { parsed: slim, text: readProgram(prog, f) };
    if (expr) return { parsed: slim, text: isolateCircuit(() => read(compileSubmission(expr, f.x, f.y, f.z).node)) };
    return { parsed: slim, text: "ERR:nothing to open" };
  } catch (err) {
    return { parsed: slim, text: `ERR:${err instanceof Error ? err.message : String(err)}` };
  }
}

const checkModule: CheckModule = {
  id: 330,
  weight: 4000,
  run(ctx) {
    const fixtures = JSON.parse(readFileSync(new URL("./probes/share-compat.json", import.meta.url), "utf8")) as Fixture[];
    const counts: Record<string, { same: number; refused: number; lifted: number; corrected: number }> = {};
    const typedNow = new Map<string, string>();
    const typed = (r: Fixture): string => {
      const key = `${r.s}\u0000${r.x}\u0000${r.y}\u0000${r.z}`;
      let v = typedNow.get(key);
      if (v === undefined) {
        try {
          v = isolateCircuit(() => read(compileSubmission(r.s, r.x, r.y, r.z).node));
        } catch (err) {
          v = `ERR:${err instanceof Error ? err.message : String(err)}`;
        }
        typedNow.set(key, v);
      }
      return v;
    };
    if (fixtures.length < 300) ctx.fail("FAIL check 330 fixtures", fixtures.length);
    for (const r of fixtures) {
      const bucket = (counts[`${r.t}:${r.k}`] ??= { same: 0, refused: 0, lifted: 0, corrected: 0 });
      const label = `${r.t} ${r.k} ${r.s} [x=${r.x} y=${r.y} z=${r.z}]`;
      const open = openNow(r);
      if (r.p !== undefined && JSON.stringify(open.parsed) !== JSON.stringify(r.p)) {
        ctx.fail("FAIL check 330 link parameters", label, r.u, "want", r.p, "got", open.parsed);
        continue;
      }
      const now = open.text;
      const old = r.v;
      if (r.k === "params") {
        // Display switches only: the value a link opens never depends on them.
        if (sameReading(old, now) || now === "refused" || now.startsWith("ERR:")) bucket.same += 1;
        else ctx.fail("FAIL check 330 switches changed the value", label, r.u, "old", old, "now", now);
        continue;
      }
      const what = r.u ?? r.w;
      if (sameReading(old, now)) bucket.same += 1;
      else if (CORRECTED.some((c) => c.t === r.t && c.s === r.s && c.old === old && c.now === now)) bucket.corrected += 1;
      else if (now === "refused" || now.startsWith("ERR:")) bucket.refused += 1;
      else if (old === "refused" || old.startsWith("ERR:")) {
        if (now === typed(r)) bucket.lifted += 1;
        else ctx.fail("FAIL check 330 old refusal now reads another value", label, what, "old", old, "now", now, "typed", typed(r));
      } else ctx.fail("FAIL check 330 old link or word reads a different value", label, what, "old", old, "now", now);
    }
    // A broken loader would refuse everything and pass: pin the shape of the result.
    const total = (key: "same" | "refused" | "lifted" | "corrected") => Object.values(counts).reduce((n, c) => n + c[key], 0);
    if (total("corrected") !== 3) ctx.fail("FAIL check 330 corrected readings", total("corrected"), "want 3");
    if (total("same") + total("lifted") < 380) ctx.fail("FAIL check 330 too few readings carried over", total("same") + total("lifted"), "want at least 380");
    if (total("refused") > 20) ctx.fail("FAIL check 330 too many clean refusals", total("refused"), "want at most 20");
    console.log("check 330 share compat:", JSON.stringify(counts));

    // Damaged packed links fail cleanly: no throw out of the parser, no program from a bad payload.
    for (const bad of ["?prog=~", "?prog=~1", "?prog=~2AAAA", "?prog=~1!!!!", "?prog=~1AA", "?prog=~1" + "A".repeat(70_000)]) {
      try {
        const parsed = parseShareParams(bad);
        if (parsed.prog !== null) ctx.fail("FAIL check 330 damaged packed link opened", bad.slice(0, 40), parsed.prog.slice(0, 40));
      } catch (err) {
        ctx.fail("FAIL check 330 parser threw", bad.slice(0, 40), err);
      }
    }
  },
};

export default checkModule;
