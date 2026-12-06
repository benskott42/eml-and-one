import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { shareTarget } from "../../../components/calculator/shareUrl";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { input, isolateCircuit, nodeFromRpn, substituteFields, V, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import { shown } from "./_shown";
import type { CheckModule } from "./_types";

/**
 * Annex G for an explicit imaginary zero on the real cuts of atanh and acos.
 * The sign of that zero picks the side. A bare real stays on mpmath's bank.
 * Magnitudes are the engine's twelve-digit screen text (the expected-values
 * file rounds the same numbers shorter). atanh(4+0i) is not its own row there.
 */

const ball = (n: Node) => shown(ballExactReport(n, {}, { maxNodes: 40_000 }));
const wire = (n: Node) => {
  const p = packCircuit(n);
  return shown(reportUnpacked(p.tokens, p.root, 40_000, {}, undefined, "ball").report);
};

const leaf = (re: number, im: number, label: string) => input({ re, im }, label);

function typed(fn: "atanh" | "acos", re: number, im: number): Node {
  const sign = Object.is(im, -0) ? "−0" : "+0";
  return compileExpression(`${fn}(x)`, { x: leaf(re, im, `${fn}(${re}${sign}i)`) });
}

function word(fn: "atanh" | "acos", re: number, im: number): Node {
  const sign = Object.is(im, -0) ? "−0" : "+0";
  const arg = leaf(re, im, `word ${fn}(${re}${sign}i)`);
  return substituteFields(compileExpression(`${fn}(x)`, { x: V("x") }), { x: arg });
}

const PLUS = " + ";
const MINUS = " − ";
const HALF_LN3 = "0.549306144334";
const HALF_TURN = "1.570796326795i";
const ARCOSH2 = "1.316957896925i";
const PI = "3.14159265359";

// atanh(x±0i) = ½ ln((x+1)/(x−1)) ± iπ/2. acos(x±0i) = 0 ∓ i arcosh(x) for x>1,
// and π ∓ i arcosh(|x|) for x<−1.
const CUT: [string, Node, string][] = [
  ["atanh(2+0i)", typed("atanh", 2, 0), `${HALF_LN3}${PLUS}${HALF_TURN}`],
  ["atanh(2−0i)", typed("atanh", 2, -0), `${HALF_LN3}${MINUS}${HALF_TURN}`],
  ["atanh(−2+0i)", typed("atanh", -2, 0), `−${HALF_LN3}${PLUS}${HALF_TURN}`],
  ["atanh(−2−0i)", typed("atanh", -2, -0), `−${HALF_LN3}${MINUS}${HALF_TURN}`],
  ["acos(2+0i)", typed("acos", 2, 0), `−${ARCOSH2}`],
  ["acos(2−0i)", typed("acos", 2, -0), ARCOSH2],
  ["acos(−2+0i)", typed("acos", -2, 0), `${PI}${MINUS}${ARCOSH2}`],
  ["acos(−2−0i)", typed("acos", -2, -0), `${PI}${PLUS}${ARCOSH2}`],
  // Unfiled neighbor: ½ ln((4+1)/(4−1)) = ½ ln(5/3), upper bank.
  ["atanh(4+0i)", typed("atanh", 4, 0), `0.255412811883${PLUS}${HALF_TURN}`],
];

const WORD: [string, Node, string][] = [
  ["word atanh(2+0i)", word("atanh", 2, 0), `${HALF_LN3}${PLUS}${HALF_TURN}`],
  ["word atanh(2−0i)", word("atanh", 2, -0), `${HALF_LN3}${MINUS}${HALF_TURN}`],
  ["word acos(2+0i)", word("acos", 2, 0), `−${ARCOSH2}`],
  ["word acos(2−0i)", word("acos", 2, -0), ARCOSH2],
  ["word atanh(4+0i)", word("atanh", 4, 0), `0.255412811883${PLUS}${HALF_TURN}`],
];

// A bare real stays on mpmath's bank. 2+0*i is not pinned: C7 wants the upper
// bank, and 0*i collapses to a real before the cut, so the engine cannot reach it.
const BARE: [string, string][] = [
  ["atanh(2)", `${HALF_LN3}${MINUS}${HALF_TURN}`],
  ["atanh(-2)", `−${HALF_LN3}${PLUS}${HALF_TURN}`],
  ["acos(2)", ARCOSH2],
  ["acos(-2)", `${PI}${MINUS}${ARCOSH2}`],
];

// A huge integer is a bare real stored as an input with Im +0. atanh of it, and
// atanh of it minus a collapsed i*0, stay on mpmath's bank on every entry route.
const HUGE = "10^400/10^380";
const HUGE_BANK = "1×10^−20 − 1.570796326795i";

type Fields = { x: string; y: string; z: string };
type KeyStep =
  | { kind: "push"; text: string }
  | { kind: "load"; name: "x" | "y" | "z" }
  | { kind: "unary"; name: string; arg: KeyStep }
  | { kind: "binary"; name: string; left: KeyStep; right: KeyStep };

const ROUTES = [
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

function bindings(word: string, f: Fields): Record<string, Node> {
  const out: Record<string, Node> = {};
  for (const name of ["x", "y", "z"] as const) {
    if (word.includes(name)) out[name] = readScalar(f[name], name);
  }
  return out;
}

function wordOf(source: string): string {
  const word = variableRpnFromNode(compileExpression(source, { x: V("x"), y: V("y"), z: V("z") }), 100_000);
  if (!word) throw new Error(`no word for ${source}`);
  return Array.isArray(word) ? word.join("") : word;
}

function loadedEntry(source: string, f: Fields): Entry {
  const word = wordOf(source);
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

function linkValue(item: Entry, f: Fields): string | null {
  const read = (node: Node) => ball(node);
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
    const item = entry(nodeFromRpn([step.name]), step.name, "exact", {}, { [step.name]: readScalar(f[step.name], step.name) });
    item.fieldTexts = { [step.name]: f[step.name] };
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

function wireOf(node: Node, boundNodes?: Record<string, Node>): string {
  const packed = packCircuit(node);
  const envNodes = boundNodes
    ? Object.fromEntries(Object.entries(boundNodes).map(([name, bound]) => [name, packCircuit(bound)]))
    : undefined;
  return shown(reportUnpacked(packed.tokens, packed.root, 80_000, {}, envNodes, "ball").report);
}

const loadX: KeyStep = { kind: "load", name: "x" };
const iTimes0: KeyStep = { kind: "binary", name: "mul", left: { kind: "push", text: "i" }, right: { kind: "push", text: "0" } };
const HUGE_FIELDS: Fields = { x: HUGE, y: "2", z: "3" };
const ROUTE_ROWS: { label: string; source: string; key: KeyStep }[] = [
  { label: "atanh(x)", source: "atanh(x)", key: { kind: "unary", name: "artanh", arg: loadX } },
  {
    label: "atanh(x−i*0)",
    source: "atanh(x-i*0)",
    key: { kind: "unary", name: "artanh", arg: { kind: "binary", name: "sub", left: loadX, right: iTimes0 } },
  },
];

const checkModule: CheckModule = {
  id: 238,
  weight: 4000,
  run(ctx) {
    const check = (label: string, node: Node, want: string) => {
      const got = ball(node);
      if (got !== want) ctx.fail(`FAIL check 238 ${label}: got ${got}, want ${want}`);
      const sent = wire(node);
      if (sent !== want) ctx.fail(`FAIL check 238 ${label} (worker): got ${sent}, want ${want}`);
    };
    for (const [label, node, want] of CUT) check(label, node, want);
    for (const [label, node, want] of WORD) check(label, node, want);
    for (const [source, want] of BARE) check(source, compileExpression(source, {}), want);
    // The integer leaf of 10^400/10^380 is a bare real, including after −i*0 collapses into it.
    check(`atanh(${HUGE})`, compileExpression(`atanh(${HUGE})`, {}), HUGE_BANK);
    check(`atanh(${HUGE}-i*0)`, compileExpression(`atanh(${HUGE}-i*0)`, {}), HUGE_BANK);
    check(`acos(${HUGE}-i*0)`, compileExpression(`acos(${HUGE}-i*0)`, {}), "46.744849040441i");
    for (const row of ROUTE_ROWS) {
      const loaded = loadedEntry(row.source, HUGE_FIELDS);
      const loadedNode = loaded.target ?? loaded.node;
      const keyed = buildKey(row.key, HUGE_FIELDS);
      const keyedNode = keyed.target ?? keyed.node;
      const typedNode = compileSubmission(row.source, HUGE_FIELDS.x, HUGE_FIELDS.y, HUGE_FIELDS.z).node;
      compileExpression("1", {});
      const readings: Record<(typeof ROUTES)[number], string> = {
        typed: ball(typedNode),
        wire: wireOf(typedNode),
        loaded: ball(loadedNode),
        "loaded-wire": wireOf(loadedNode),
        keys: ball(keyedNode),
        "keys-wire": wireOf(keyedNode, keyed.target ? undefined : keyed.boundNodes),
        late: ball(typedNode),
        "late-wire": wireOf(typedNode),
        "share-typed": linkValue(typedEntry(row.source, HUGE_FIELDS), HUGE_FIELDS) ?? "no-link",
        "share-keys": linkValue(keyed, HUGE_FIELDS) ?? "no-link",
        "share-loaded": linkValue(loaded, HUGE_FIELDS) ?? "no-link",
      };
      // Keys refuse i*0 (its sign is not tracked). A missing share link is not a value.
      // Every route that does certify must be the same bank, and the routes that
      // split (typed against loaded) must certify it.
      const skip = new Set(["unverified", "no-link", "refused"]);
      const certified = [...new Set(ROUTES.map((name) => readings[name]).filter((value) => !skip.has(value)))];
      if (certified.length !== 1 || certified[0] !== HUGE_BANK) {
        ctx.fail(`FAIL check 238 ${row.label} routes disagree`, readings);
      }
      for (const name of ["typed", "wire", "loaded", "loaded-wire", "late", "late-wire", "share-typed", "share-loaded"] as const) {
        if (readings[name] !== HUGE_BANK) ctx.fail(`FAIL check 238 ${row.label} ${name}: got ${readings[name]}, want ${HUGE_BANK}`);
      }
      if (row.source === "atanh(x)") {
        for (const name of ["keys", "keys-wire"] as const) {
          if (readings[name] !== HUGE_BANK) ctx.fail(`FAIL check 238 ${row.label} ${name}: got ${readings[name]}, want ${HUGE_BANK}`);
        }
      }
    }
  },
};

export default checkModule;
