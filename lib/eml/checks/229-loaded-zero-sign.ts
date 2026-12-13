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
import type { CheckModule } from "./_types";

/**
 * A loaded word rebuilds a zero without the sign the typed builders keep.
 * Sign readers of that zero refuse, or they print the typed text. They do not
 * print the other sign. Cuts built as c + i*(x*(−1)) at x = +0 pin Annex G
 * (lower bank) or refuse. The upper bank (+2i, +iπ, +iπ/2) is a wrong answer.
 * Genuine +0 products (must) certify, so a blanket refusal fails.
 * 1/(x*y) at x = i, y = 0 is not that product. ∞ is the wrong collapse; −∞i or a refusal is allowed.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}
function shown(node: Node): string {
  const packed = packCircuit(node);
  return cert(reportUnpacked(packed.tokens, packed.root, 80_000).report);
}
function wordOf(source: string): string {
  const word = variableRpnFromNode(compileExpression(source, { x: V("x") as Node, y: V("y") as Node }), 100_000);
  if (!word) throw new Error(`no word for ${source}`);
  return Array.isArray(word) ? word.join("") : word;
}
function loaded(source: string, x: string, y: string): Node {
  const word = wordOf(source);
  const fields: Record<string, Node> = {};
  if (word.includes("x")) fields.x = readScalar(x, "x");
  if (word.includes("y")) fields.y = readScalar(y, "y");
  const item: Entry = entry(nodeFromRpn(word.split("")), word, "exact", {}, fields);
  return item.target ?? item.node;
}

type Fields = { x: string; y: string; z: string };
const engine: ExactEngine = { ballExactReport, exactPayload };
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
function wordOfFields(source: string): string {
  const word = variableRpnFromNode(
    compileExpression(source, { x: V("x") as Node, y: V("y") as Node, z: V("z") as Node }),
    100_000,
  );
  if (!word) throw new Error(`no word for ${source}`);
  return Array.isArray(word) ? word.join("") : word;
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
  return { ...entry(nodeFromRpn(word.split("")), word, "exact", {}, bindings(word, f)), source: { prog: word }, fieldTexts };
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
type KeyStep =
  | { kind: "push"; text: string }
  | { kind: "load"; name: "x" | "y" | "z" }
  | { kind: "unary"; name: string; arg: KeyStep }
  | { kind: "binary"; name: string; left: KeyStep; right: KeyStep };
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
/** The eleven entry routes of 1/(x*y). A missing link is "no-link", not a certificate. */
function everyRoute(source: string, f: Fields): Record<string, string> {
  const loadedItem = loadedEntry(source, f);
  const loadedNode = loadedItem.target ?? loadedItem.node;
  const typedNode = compileSubmission(source, f.x, f.y, f.z).node;
  const keyed = buildKey(
    { kind: "unary", name: "inv", arg: { kind: "binary", name: "mul", left: { kind: "load", name: "x" }, right: { kind: "load", name: "y" } } },
    f,
  );
  const keyedNode = keyed.target ?? keyed.node;
  compileExpression("1", {});
  return {
    typed: app(typedNode),
    wire: wireOf(typedNode),
    loaded: app(loadedNode),
    "loaded-wire": wireOf(loadedNode),
    keys: app(keyedNode),
    "keys-wire": wireOf(keyedNode),
    late: app(typedNode),
    "late-wire": wireOf(typedNode),
    "share-typed": linkValue(typedEntry(source, f), f) ?? "no-link",
    "share-keys": linkValue(keyed, f) ?? "no-link",
    "share-loaded": linkValue(loadedItem, f) ?? "no-link",
  };
}

type Row = {
  source: string;
  x: string;
  y: string;
  /** What the typed route prints. */
  typed: string;
  /** A certificate the loaded route may print. Refusal is allowed unless must. */
  cert: string;
  /** The other sign, or the upper bank. A certificate of this fails. */
  wrong: string;
  /** Positive control: the loaded route must print cert. */
  must?: boolean;
};

const PIN_LN = "1.38629436112 − 3.14159265359i";
const PIN_ATANH = "0.549306144334 − 1.570796326795i";

const rows: readonly Row[] = [
  // (a) Annex G at x = +0. Real IEEE pow, not cpow. Cuts are the lower bank.
  { source: "(x*(-1))^(-1)", x: "0", y: "2", typed: "−∞", cert: "−∞", wrong: "∞" },
  { source: "sqrt(-4+i*(x*(-1)))", x: "0", y: "2", typed: "refused", cert: "−2i", wrong: "2i" },
  { source: "ln(-4+i*(x*(-1)))", x: "0", y: "2", typed: "refused", cert: PIN_LN, wrong: "1.38629436112 + 3.14159265359i" },
  { source: "atanh(2+i*(x*(-1)))", x: "0", y: "2", typed: "refused", cert: PIN_ATANH, wrong: "0.549306144334 + 1.570796326795i" },
  // The three rows check 211 already refuses.
  { source: "1/(x*(-1))", x: "0", y: "2", typed: "−∞", cert: "−∞", wrong: "∞" },
  { source: "exp(1/(x*(-1)))", x: "0", y: "2", typed: "0", cert: "0", wrong: "∞" },
  { source: "1/(x*y)", x: "0", y: "-1", typed: "−∞", cert: "−∞", wrong: "∞" },
  { source: "sqrt(x*y)", x: "0", y: "-1", typed: "−0", cert: "−0", wrong: "0" },
  // Other sign readers of the word-made −0. A bound or an unsigned 0 fails.
  { source: "sqrt(x*(-1))", x: "0", y: "2", typed: "−0", cert: "−0", wrong: "0" },
  { source: "ln(x*(-1))", x: "0", y: "2", typed: "−∞ + 3.14159265359i", cert: "−∞ + 3.14159265359i", wrong: "−∞ − 3.14159265359i" },
  { source: "sin(x*(-1))", x: "0", y: "2", typed: "−0", cert: "−0", wrong: "0" },
  { source: "tan(x*(-1))", x: "0", y: "2", typed: "−0", cert: "−0", wrong: "0" },
  { source: "atan(x*(-1))", x: "0", y: "2", typed: "−0", cert: "−0", wrong: "0" },
  { source: "atanh(x*(-1))", x: "0", y: "2", typed: "−0", cert: "−0", wrong: "0" },
  { source: "(x*(-1))^2", x: "0", y: "2", typed: "0", cert: "0", wrong: "−0" },
  // The imag sign is the cut. Certifying 0, −4, or 2 drops it.
  // Typed, it is the imaginary −0i: a real times an imaginary is imaginary (check 265), so the root reads 0 with Im −0.
  { source: "i*(x*(-1))", x: "0", y: "2", typed: "0 − 0i", cert: "refused", wrong: "0" },
  { source: "-4+i*(x*(-1))", x: "0", y: "2", typed: "refused", cert: "refused", wrong: "−4" },
  { source: "2+i*(x*(-1))", x: "0", y: "2", typed: "refused", cert: "refused", wrong: "2" },
  { source: "atan(-4+i*(x*(-1)))", x: "0", y: "2", typed: "refused", cert: "refused", wrong: "2i" },
  { source: "sqrt(2+i*(x*(-1)))", x: "0", y: "2", typed: "refused", cert: "refused", wrong: "2i" },
  { source: "ln(2+i*(x*(-1)))", x: "0", y: "2", typed: "refused", cert: "refused", wrong: PIN_LN },
  // (b) A product of two proven non-negative reals, one of them an exact 0, is +0.
  // i is not one of those reals. 1/(i·0) is −∞i; the collapse used to print ∞.
  { source: "1/(x*y)", x: "i", y: "0", typed: "refused", cert: "−∞i", wrong: "∞" },
  { source: "1/(x*y)", x: "0", y: "2", typed: "∞", cert: "∞", wrong: "−∞", must: true },
  { source: "sqrt(x*y)", x: "0", y: "2", typed: "0", cert: "0", wrong: "−0", must: true },
  { source: "1/(x*y)", x: "0", y: "0", typed: "∞", cert: "∞", wrong: "−∞", must: true },
  { source: "sqrt(x*y)", x: "0", y: "0", typed: "0", cert: "0", wrong: "−0", must: true },
  { source: "1/(x*y)", x: "1", y: "0", typed: "∞", cert: "∞", wrong: "−∞", must: true },
  { source: "sqrt(x*y)", x: "1", y: "0", typed: "0", cert: "0", wrong: "−0", must: true },
  { source: "1/(x*y)", x: "2", y: "0", typed: "∞", cert: "∞", wrong: "−∞", must: true },
  { source: "sqrt(x*y)", x: "2", y: "0", typed: "0", cert: "0", wrong: "−0", must: true },
  { source: "1/(x*y)", x: "1+i*0", y: "0", typed: "∞", cert: "∞", wrong: "−∞", must: true },
  { source: "sqrt(x*y)", x: "1+i*0", y: "0", typed: "0", cert: "0", wrong: "−0", must: true },
];

const checkModule: CheckModule = {
  id: 229,
  weight: 350,
  run(ctx) {
    for (const row of rows) {
      const typedNode = compileSubmission(row.source, row.x, row.y).node;
      const loadedNode = loaded(row.source, row.x, row.y);
      const typed = cert(ballExactReport(typedNode, {}, { maxNodes: 80_000 }));
      const word = cert(ballExactReport(loadedNode, {}, { maxNodes: 80_000 }));
      const wired = shown(loadedNode);
      const where = `${row.source} x=${row.x} y=${row.y}`;
      if (typed !== row.typed) ctx.fail("FAIL check 229 typed", where, "got", typed, "want", row.typed);
      for (const [route, got] of [["loaded", word], ["loaded-wire", wired]] as const) {
        if (row.must) {
          if (got !== row.cert) ctx.fail("FAIL check 229 must certify", route, where, "got", got, "want", row.cert);
        } else if (got !== "refused" && got !== row.cert) {
          ctx.fail("FAIL check 229", route, where, "got", got, "want refused or", row.cert);
        }
        if (got === row.wrong) ctx.fail("FAIL check 229 wrong sign", route, where, got);
      }
    }
    // 1/(x*y) at x=i, y=0 on every entry route. ∞ is the non-negative-real collapse.
    // Refusal is what main does. −∞i is Annex G. A link that is not copied is no-link.
    const imagZero = everyRoute("1/(x*y)", { x: "i", y: "0", z: "3" });
    for (const [route, got] of Object.entries(imagZero)) {
      if (got !== "refused" && got !== "no-link" && got !== "−∞i") {
        ctx.fail("FAIL check 229 1/(i*0)", route, "got", got, "want refused, no-link, or −∞i");
      }
      if (got === "∞") ctx.fail("FAIL check 229 1/(i*0) collapse", route, got);
    }
  },
};

export default checkModule;
