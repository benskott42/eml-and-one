import { entry, type Entry } from "../../../components/calculator/entry";
import { screenReading, type ExactEngine } from "../../../components/calculator/exactEngine";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { shareTarget } from "../../../components/calculator/shareUrl";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { isolateCircuit, V, nodeFromRpn, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { exactPayload, reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import filedList from "./218-filed-negative-zero.json";
import type { CheckModule } from "./_types";

/**
 * A value must not depend on how it was entered. Typed with the x field, built with stack
 * keys on a loaded program x, or loaded as a program word, each route gives the typed
 * answer or refuses.
 *
 * 1. Keys built on the symbolic x, and x was substituted afterwards: the rebuilt gates had
 *    no sum notes (x = 1/0, x + π was −∞i), and x − x had already folded to 0 (x = ∞).
 * 2. The mark on a zero such as i·0, whose signed parts are not tracked, stayed in the
 *    parser: cos(2)·x certified −0 with that zero in the x field, or from the keys.
 *
 * The route matrix runs each expression through typed input, the x/y/z fields, a loaded
 * program, keys, the wire, a late read, and the share link. Two different certified values
 * fail. A refusal next to a certificate does not, and the pins above keep their exact texts.
 * Check 220's infinite-field words are in the matrix. The #208 word-at-−0 cases are in it too.
 * 218-filed-negative-zero.json lists certified-value disagreements measured on the named main.
 * A loaded word at a −0 field prints the typed value when that sign is proved, so
 * those rows are not filed. A −0 built inside the word used to certify the other
 * sign; the loaded route still refuses those, and the list no longer carries them.
 * The list waives nothing else, and each filed row names the text each route certified.
 * A route that certifies while every other route refuses or has no link is printed and
 * counted. That is not a failure: certify versus refuse is not a disagreement.
 * `EML_218_MUTANT=1` changes the wire reading of one agreeing row so this check fails.
 * `EML_218_MUTANT=z-sign` drops a leading minus on z for the typed route.
 * `EML_218_MUTANT=swap` plants a second certificate on 1/(x*(−1)), which is no longer filed.
 */

/** The screen's exact path: pack, post to the worker function, read the report. */
function shown(item: Pick<Entry, "node" | "target" | "boundNodes">): string {
  const packed = packCircuit(item.target ?? item.node);
  const bound = item.target ? undefined : item.boundNodes;
  const envNodes = bound ? Object.fromEntries(Object.entries(bound).map(([name, node]) => [name, packCircuit(node)])) : undefined;
  const report = reportUnpacked(packed.tokens, packed.root, 80_000, {}, envNodes).report;
  return report.unverified ? "refused" : reportText(report).replace(/​/g, "");
}

const typed = (source: string, x: string) => shown({ node: compileSubmission(source, x, "2").node });
/** A scalar pushed on the stack. */
const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
/** A program word loaded with the x field. */
const load = (word: string, x: string): Entry =>
  entry(nodeFromRpn(word.split("")), word, "exact", {}, word.includes("x") ? { x: readScalar(x, "x") } : undefined);
const key = (name: string, a: Entry, b: Entry): Entry => {
  const p = pressBinary(name, a, b);
  return entry(p.node, name, "exact", p.bound, p.boundNodes, p.skipAgreement, p.target);
};
const unary = (name: string, a: Entry): Entry => {
  const p = pressUnary(name, a);
  return entry(p.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, p.target);
};
const wordOf = (source: string): string => {
  const word = variableRpnFromNode(compileExpression(source, { x: V("x") as Node }), 100_000);
  if (!word) throw new Error(`no word for ${source}`);
  return Array.isArray(word) ? word.join("") : word;
};

/** Main this filed list was measured on. Later stages re-measure; they do not edit the readings. */
const FILED_ON = "2260cfb545f7f16cfa3ad19f1ae26838c6d374dd";

/** One certified-value disagreement, route by route. An empty JSON array is `never[]`; this type keeps zero rows assignable. */
type FiledRoutes = {
  readonly typed: string;
  readonly wire: string;
  readonly loaded: string;
  readonly "loaded-wire": string;
  readonly keys: string;
  readonly "keys-wire": string;
  readonly late: string;
  readonly "late-wire": string;
  readonly "share-typed": string;
  readonly "share-keys": string;
  readonly "share-loaded": string;
};
type FiledDisagreement = { fixtureId: string; routes: FiledRoutes };

type Fields = { x: string; y: string; z: string };
const PLAIN: Fields = { x: "2", y: "2", z: "3" };

type KeyStep =
  | { kind: "push"; text: string }
  | { kind: "load"; name: "x" | "y" | "z" }
  | { kind: "unary"; name: string; arg: KeyStep }
  | { kind: "binary"; name: string; left: KeyStep; right: KeyStep };

type MatrixRow = {
  fixtureId: string;
  source: string;
  f: Fields;
  key: KeyStep;
  /** #208 word-at-−0 family. Only these fixture ids may appear on the filed list. */
  waivable: boolean;
};

const loadKey = (name: "x" | "y" | "z"): KeyStep => ({ kind: "load", name });
const pushKey = (text: string): KeyStep => ({ kind: "push", text });
const bin = (name: string, left: KeyStep, right: KeyStep): KeyStep => ({ kind: "binary", name, left, right });
const una = (name: string, arg: KeyStep): KeyStep => ({ kind: "unary", name, arg });

/** Check 220's words, at each infinite field it pins, plus the same forms read from y and z. */
const INF_X = ["1/0", "inf", "-inf", "ln(0)", "i*inf", "inf+1", "sqrt(-inf)", "inf-inf"] as const;
const INF_WORDS: ReadonlyArray<readonly [string, KeyStep]> = [
  ["x+pi", bin("add", loadKey("x"), pushKey("pi"))],
  ["x-pi", bin("sub", loadKey("x"), pushKey("pi"))],
  ["x+1", bin("add", loadKey("x"), pushKey("1"))],
  ["x+i", bin("add", loadKey("x"), pushKey("i"))],
  ["x*2", bin("mul", loadKey("x"), pushKey("2"))],
  ["x*i", bin("mul", loadKey("x"), pushKey("i"))],
];

const MATRIX: MatrixRow[] = [
  ...INF_X.flatMap((x) =>
    INF_WORDS.map(([source, key]) => ({
      fixtureId: `218-inf-${source}-x-${x}`,
      source,
      f: { ...PLAIN, x },
      key,
      waivable: false,
    })),
  ),
  {
    fixtureId: "218-inf-x-plus-y",
    source: "x+y",
    f: { ...PLAIN, x: "1", y: "1/0" },
    key: bin("add", loadKey("x"), loadKey("y")),
    waivable: false,
  },
  {
    fixtureId: "218-inf-y-plus-pi",
    source: "y+pi",
    f: { ...PLAIN, y: "1/0" },
    key: bin("add", loadKey("y"), pushKey("pi")),
    waivable: false,
  },
  {
    fixtureId: "218-inf-z-plus-1",
    source: "z+1",
    f: { ...PLAIN, z: "1/0" },
    key: bin("add", loadKey("z"), pushKey("1")),
    waivable: false,
  },
  {
    fixtureId: "218-agree-x-plus-1",
    source: "x+1",
    f: { ...PLAIN, x: "2" },
    key: bin("add", loadKey("x"), pushKey("1")),
    waivable: false,
  },
  {
    fixtureId: "218-agree-y-plus-1",
    source: "y+1",
    f: { ...PLAIN, y: "2" },
    key: bin("add", loadKey("y"), pushKey("1")),
    waivable: false,
  },
  {
    fixtureId: "218-agree-z-plus-1",
    source: "z+1",
    f: { ...PLAIN, z: "4" },
    key: bin("add", loadKey("z"), pushKey("1")),
    waivable: false,
  },
  // A positive z hides a dropped minus. z+1 at z = −4 is −3; stripping the sign certifies 5.
  {
    fixtureId: "218-agree-z-neg",
    source: "z+1",
    f: { ...PLAIN, z: "-4" },
    key: bin("add", loadKey("z"), pushKey("1")),
    waivable: false,
  },
  {
    fixtureId: "218-agree-1-over-x",
    source: "1/x",
    f: { ...PLAIN, x: "2" },
    key: una("inv", loadKey("x")),
    waivable: false,
  },
  // #208: a loaded word at a −0 field. x/x refuses on every route, so it is not filed.
  ...(
    [
      ["218-neg0-1-over-x", "1/x", { ...PLAIN, x: "-0" }, una("inv", loadKey("x"))],
      ["218-neg0-1-over-x-dot-0", "1/x", { ...PLAIN, x: "-0.0" }, una("inv", loadKey("x"))],
      ["218-neg0-1-over-x-sin0", "1/x", { ...PLAIN, x: "-sin(0)" }, una("inv", loadKey("x"))],
      ["218-neg0-y-over-x", "y/x", { ...PLAIN, x: "-0", y: "3" }, bin("div", loadKey("y"), loadKey("x"))],
      ["218-neg0-exp-1-over-x", "exp(1/x)", { ...PLAIN, x: "-0" }, una("exp", una("inv", loadKey("x")))],
      ["218-neg0-x-pow-y", "x^y", { ...PLAIN, x: "-0", y: "-1" }, bin("pow", loadKey("x"), loadKey("y"))],
      ["218-neg0-x-over-y", "x/y", { ...PLAIN, x: "-i", y: "-0" }, bin("div", loadKey("x"), loadKey("y"))],
      ["218-neg0-x-times-2", "x*2", { ...PLAIN, x: "-0" }, bin("mul", loadKey("x"), pushKey("2"))],
      ["218-neg0-x-over-x", "x/x", { ...PLAIN, x: "-0" }, bin("div", loadKey("x"), loadKey("x"))],
      // A −0 built inside the word, not stored in the field. The loaded route refuses it.
      ["218-neg0-1-over-x-times-neg1", "1/(x*(-1))", { ...PLAIN, x: "0" }, una("inv", bin("mul", loadKey("x"), pushKey("-1")))],
      ["218-neg0-exp-1-over-x-times-neg1", "exp(1/(x*(-1)))", { ...PLAIN, x: "0" }, una("exp", una("inv", bin("mul", loadKey("x"), pushKey("-1"))))],
      ["218-neg0-1-over-xy", "1/(x*y)", { ...PLAIN, x: "0", y: "-1" }, una("inv", bin("mul", loadKey("x"), loadKey("y")))],
    ] as const
  ).map(([fixtureId, source, f, key]) => ({ fixtureId, source, f, key, waivable: true })),
];

const engine: ExactEngine = { ballExactReport, exactPayload };

function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}
function app(node: Node): string {
  return cert(ballExactReport(node, {}, { maxNodes: 80_000 }));
}
function wireOf(node: Node): string {
  const packed = packCircuit(node);
  return cert(reportUnpacked(packed.tokens, packed.root, 80_000).report);
}
function screen(node: Node): string {
  const raw = screenReading(engine, node, "exact").replace(/\u200b/g, "");
  return raw === "unverified" ? "refused" : raw;
}
function typedNode(source: string, f: Fields): Node {
  return compileSubmission(source, f.x, f.y, f.z).node;
}

const wordCache = new Map<string, string>();
function wordOfFields(source: string): string {
  const hit = wordCache.get(source);
  if (hit) return hit;
  const word = variableRpnFromNode(
    compileExpression(source, { x: V("x") as Node, y: V("y") as Node, z: V("z") as Node }),
    100_000,
  );
  if (!word) throw new Error(`no word for ${source}`);
  const text = Array.isArray(word) ? word.join("") : word;
  wordCache.set(source, text);
  return text;
}
function bindings(word: string, f: Fields): Record<string, Node> {
  const out: Record<string, Node> = {};
  for (const name of ["x", "y", "z"] as const) {
    if (word.includes(name)) out[name] = readScalar(f[name], name);
  }
  return out;
}
function loadedEntry(source: string, f: Fields): Entry {
  const word = wordOfFields(source);
  const fieldTexts: NonNullable<Entry["fieldTexts"]> = {};
  for (const name of ["x", "y", "z"] as const) {
    if (word.includes(name)) fieldTexts[name] = f[name];
  }
  return {
    ...entry(nodeFromRpn(word.split("")), word, "exact", {}, bindings(word, f)),
    source: { prog: word },
    fieldTexts,
  };
}
function typedEntry(source: string, f: Fields): Entry {
  const submitted = compileSubmission(source, f.x, f.y, f.z);
  const fieldTexts: NonNullable<Entry["fieldTexts"]> = {};
  for (const name of ["x", "y", "z"] as const) {
    if (name in submitted.numbers) fieldTexts[name] = f[name];
  }
  return { ...entry(submitted.node, source, "exact"), bound: submitted.numbers, source: { expr: source }, fieldTexts };
}

/**
 * What check 221's link opens to. An expression link is recompiled with the link's
 * field texts. A program link is loaded against those fields, as the page does
 * after hydration (`loadProgramText`); 221's own prog arm reads the word with no
 * fields, which refuses every variable word and never returns the opened value.
 * A link that is not copied (shareTarget returns null) is not a certificate.
 */
function linkValue(item: Entry, f: Fields): string | null {
  const read = (node: Node) => screen(node);
  const target = shareTarget(item, { x: f.x, y: f.y, z: f.z }, read);
  if (!target) return null;
  if (target.expr !== undefined) return read(compileSubmission(target.expr, target.xText, target.yText, target.zText).node);
  const prog = target.prog ?? "";
  if (/[xyz]/.test(prog)) {
    const fields: Fields = { x: target.xText, y: target.yText, z: target.zText };
    const opened = entry(nodeFromRpn(prog.split("")), prog, "exact", {}, bindings(prog, fields));
    return read(opened.target ?? opened.node);
  }
  return read(isolateCircuit(() => nodeFromRpn(prog.split(""))));
}

function buildKey(step: KeyStep, f: Fields): Entry {
  if (step.kind === "push") return entry(readScalar(step.text, "x"), step.text, "exact");
  if (step.kind === "load") {
    const name = step.name;
    const item = entry(nodeFromRpn([name]), name, "exact", {}, { [name]: readScalar(f[name], name) });
    item.fieldTexts = { [name]: f[name] };
    return item;
  }
  if (step.kind === "unary") {
    const arg = buildKey(step.arg, f);
    const pressed = pressUnary(step.name, arg);
    const item = entry(pressed.node, step.name, "exact", arg.bound, arg.boundNodes, arg.skipAgreement, pressed.target);
    item.fieldTexts = arg.fieldTexts;
    return item;
  }
  const left = buildKey(step.left, f);
  const right = buildKey(step.right, f);
  const pressed = pressBinary(step.name, left, right);
  const item = entry(pressed.node, step.name, "exact", pressed.bound, pressed.boundNodes, pressed.skipAgreement, pressed.target);
  item.fieldTexts = { ...left.fieldTexts, ...right.fieldTexts };
  return item;
}

function lateRead(source: string, f: Fields, via: "app" | "wire"): string {
  const node = typedNode(source, f);
  compileExpression("1", {});
  return via === "app" ? app(node) : wireOf(node);
}

const CERTIFIED_SKIP = new Set(["refused", "no-link"]);
function certifiedOf(readings: Record<string, string>): string[] {
  return [...new Set(Object.values(readings).filter((value) => !CERTIFIED_SKIP.has(value)))].sort();
}

const ROUTE_NAMES = [
  "typed",
  "wire",
  "loaded",
  "loaded-wire",
  "keys",
  "keys-wire",
  "late",
  "late-wire",
  "share-typed",
  "share-keys",
  "share-loaded",
] as const;

const checkModule: CheckModule = {
  id: 218,
  weight: 2200,
  run(ctx) {
    const expect = (label: string, got: string, want: string) => {
      if (got !== want) ctx.fail("FAIL check 218", label, "got", got, "want", want);
    };
    // A real times an imaginary zero is an imaginary zero with the real part +0: the product answers 0 at the
    // root (check 265) and anything built on it stays refused. Either reading is sound here.
    const refusedOrZero = (label: string, got: string) => {
      if (got !== "refused" && got !== "0" && got !== "0 − 0i") ctx.fail("FAIL check 218", label, "got", got, "want refused or 0");
    };

    // Sums on a loaded x read as typed.
    for (const [x, want] of [["1/0", "∞"], ["inf", "∞"], ["ln(0)", "−∞"], ["-inf", "−∞"]] as const) {
      for (const [name, source] of [["add", "x+pi"], ["sub", "x-pi"]] as const) {
        expect(`typed ${source} x=${x}`, typed(source, x), want);
        expect(`keys ${source} x=${x}`, shown(key(name, load("x", x), push("pi"))), want);
      }
      expect(`keys x-x x=${x}`, shown(key("sub", load("x", x), load("x", x))), "refused");
    }
    expect("keys x-x x=2", shown(key("sub", load("x", "2"), load("x", "2"))), "0");
    // A later key and a rebuild (mode switch) keep the field circuits.
    const sum = key("add", load("x", "1/0"), push("pi"));
    expect("keys (x+pi)+1 x=1/0", shown(key("add", sum, push("1"))), "∞");
    const again = entry(sum.node, sum.caption, "exact", sum.bound, sum.boundNodes, sum.skipAgreement, sum.target);
    expect("rebuilt x+pi x=1/0", shown(again), "∞");

    // A zero with untracked signed parts refuses on every route that reads its sign.
    // cos(2) is negative, so cos(2)·I(−0) is I(+0). ln of that is −∞ with an unprinted
    // imag +0 (Annex G), the same screen as ln(+0). ln(C(−0,−0)) is the −∞ − πi screen.
    for (const x of ["i*0", "0*i", "-(i*0)", "(i*0)^1", "0/i"]) {
      refusedOrZero(`literal cos(2)*${x}`, typed(`cos(2)*(${x})`, "1"));
      expect(`typed ln(cos(2)*x) x=${x}`, typed("ln(cos(2)*x)", x), x === "-(i*0)" ? "−∞" : "refused");
      refusedOrZero(`typed cos(2)*x x=${x}`, typed("cos(2)*x", x));
      refusedOrZero(`keys push cos(2)*${x}`, shown(key("mul", push("cos(2)"), push(x))));
      refusedOrZero(`keys load cos(2)*x x=${x}`, shown(key("mul", push("cos(2)"), load("x", x))));
      expect(`keys ln(cos(2)*x) x=${x}`, shown(unary("ln", key("mul", push("cos(2)"), load("x", x)))), "refused");
      for (const source of ["ln(x*i)", "ln(cos(2)*x)", "x/i"]) expect(`word ${source} x=${x}`, shown(load(wordOf(source), x)), "refused");
    }
    refusedOrZero("keys i 0 * cos(2) *", shown(key("mul", key("mul", push("i"), push("0")), push("cos(2)"))));
    refusedOrZero("keys 0 cos(2) * i /", shown(key("div", key("mul", push("0"), push("cos(2)")), push("i"))));
    // The mark does not stop the value itself, or reach other zeros.
    expect("x=i*0 alone", typed("x", "i*0"), "0");
    expect("loaded x=i*0 alone", shown(load("x", "i*0")), "0");
    expect("cos(2)*x x=0", typed("cos(2)*x", "0"), "−0");
    expect("keys cos(2)*(-0)", shown(key("mul", push("cos(2)"), push("-0"))), "0");

    if (filedList.measuredOn !== FILED_ON) ctx.fail("FAIL check 218 filed list names a different main", filedList.measuredOn);
    const filedRows: readonly FiledDisagreement[] = filedList.rows;
    const filedById = new Map(filedRows.map((row) => [row.fixtureId, row.routes]));
    if (filedById.size !== filedList.rows.length) ctx.fail("FAIL check 218 duplicate filed fixture id");
    const seen = new Set<string>();
    const counts: Record<(typeof ROUTE_NAMES)[number] | "field-x" | "field-y" | "field-z", number> = {
      typed: 0,
      wire: 0,
      loaded: 0,
      "loaded-wire": 0,
      keys: 0,
      "keys-wire": 0,
      late: 0,
      "late-wire": 0,
      "share-typed": 0,
      "share-keys": 0,
      "share-loaded": 0,
      "field-x": 0,
      "field-y": 0,
      "field-z": 0,
    };
    const mutant = process.env.EML_218_MUTANT;
    let loneCertifiers = 0;
    for (const row of MATRIX) {
      if (seen.has(row.fixtureId)) ctx.fail("FAIL check 218 duplicate matrix fixture", row.fixtureId);
      seen.add(row.fixtureId);
      const loaded = loadedEntry(row.source, row.f);
      const loadedNode = loaded.target ?? loaded.node;
      const keyed = buildKey(row.key, row.f);
      const keyedNode = keyed.target ?? keyed.node;
      const readings: Record<string, string> = {
        typed: app(typedNode(row.source, row.f)),
        wire: wireOf(typedNode(row.source, row.f)),
        loaded: app(loadedNode),
        "loaded-wire": wireOf(loadedNode),
        keys: app(keyedNode),
        "keys-wire": wireOf(keyedNode),
        late: lateRead(row.source, row.f, "app"),
        "late-wire": lateRead(row.source, row.f, "wire"),
        "share-typed": linkValue(typedEntry(row.source, row.f), row.f) ?? "no-link",
        "share-keys": linkValue(keyed, row.f) ?? "no-link",
        "share-loaded": linkValue(loaded, row.f) ?? "no-link",
      };
      if (mutant === "1" && row.fixtureId === "218-agree-x-plus-1") readings.wire = "4";
      if (mutant === "z-sign" && row.f.z.startsWith("-")) {
        readings.typed = app(typedNode(row.source, { ...row.f, z: row.f.z.replace(/^-/, "") }));
      }
      if (mutant === "swap" && row.fixtureId === "218-neg0-1-over-x-times-neg1") {
        readings.loaded = readings.typed === "−∞" ? "∞" : "−∞";
      }
      for (const name of ROUTE_NAMES) {
        if (readings[name] === undefined) ctx.fail("FAIL check 218 route did not run", row.fixtureId, name);
        else counts[name] += 1;
      }
      if (/\bx\b/i.test(row.source)) counts["field-x"] += 1;
      if (/\by\b/i.test(row.source)) counts["field-y"] += 1;
      if (/\bz\b/i.test(row.source)) counts["field-z"] += 1;
      const got = certifiedOf(readings);
      // Certify-versus-refuse is not a disagreement. A no-link sibling is not a certificate,
      // so it does not hide a route that certifies while every other route does not.
      const certifying = ROUTE_NAMES.filter((name) => !CERTIFIED_SKIP.has(readings[name]));
      const othersRefuse = ROUTE_NAMES.every((name) => name === certifying[0] || CERTIFIED_SKIP.has(readings[name]));
      if (certifying.length === 1 && othersRefuse) {
        loneCertifiers += 1;
        console.log("check 218 lone certifier", row.fixtureId, "certified", readings[certifying[0]], "on", certifying[0], readings);
      }
      const listed = filedById.get(row.fixtureId);
      if (got.length > 1) {
        if (!row.waivable || !listed) ctx.fail("FAIL check 218 routes disagree", row.fixtureId, "certified", got, readings);
        else if (ROUTE_NAMES.some((name) => readings[name] !== listed[name])) {
          ctx.fail("FAIL check 218 filed disagreement changed", row.fixtureId, "got", readings, "filed", listed);
        }
      } else if (listed) ctx.fail("FAIL check 218 filed row does not disagree", row.fixtureId, got, readings);
    }
    for (const id of filedById.keys()) {
      if (!seen.has(id)) ctx.fail("FAIL check 218 filed row was not run", id);
    }
    for (const [name, n] of Object.entries(counts)) {
      if (n === 0) ctx.fail("FAIL check 218 route was not executed", name);
    }
    const readingsRun = ROUTE_NAMES.reduce((sum, name) => sum + counts[name], 0);
    console.log(
      `check 218 matrix: ${MATRIX.length} cases × ${ROUTE_NAMES.length} routes = ${readingsRun} readings ` +
        `(field x ${counts["field-x"]}, y ${counts["field-y"]}, z ${counts["field-z"]})`,
    );
    console.log(`check 218 lone certifiers: ${loneCertifiers}`);
  },
};

export default checkModule;
