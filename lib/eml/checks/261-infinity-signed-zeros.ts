import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { isolateCircuit, nodeFromRpn, type Node, V } from "../node";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { reportUnpacked } from "../packed-eval";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/** Signed zeros beside infinities: Annex G for ln and sqrt of −∞ − 0i, a quotient by i·∞, and 1/ln of a zero reached through exp(−∞) or −sqrt(0). */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/​/g, "");
}

function routes(node: Node): { app: string; wire: string } {
  const packed = packCircuit(node);
  return {
    app: cert(ballExactReport(node, {}, { maxNodes: 80_000 })),
    wire: cert(reportUnpacked(packed.tokens, packed.root, 80_000).report),
  };
}

function typed(source: string, x: string): { app: string; wire: string } {
  return routes(compileSubmission(source, x, "2", "3").node);
}

function literal(source: string): { app: string; wire: string } {
  return routes(compileExpression(source, {}));
}

const load = (x: string): Entry => entry(nodeFromRpn(["x"]), "x", "exact", {}, { x: readScalar(x, "x") });
const unary = (name: string, a: Entry): Entry => {
  const p = pressUnary(name, a);
  return entry(p.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, p.target);
};

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const binary = (name: string, a: Entry, b: Entry): Entry => {
  const p = pressBinary(name, a, b);
  return entry(p.node, name, "exact", p.bound, p.boundNodes, p.skipAgreement, p.target);
};

function keysUnary(op: string, x: string): { app: string; wire: string } {
  const item = unary(op, load(x));
  return routes(item.target ?? item.node);
}

/** Rows pushed and pressed inside one circuit, as the route sweep does. */
const keyed = (build: () => Entry): { app: string; wire: string } => {
  const item = isolateCircuit(build);
  return routes(item.target ?? item.node);
};
const overLn = (num: string, arg: () => Entry): { app: string; wire: string } => keyed(() => binary("div", push(num), unary("ln", arg())));

function loaded(source: string, x: string): { app: string; wire: string } {
  const rpn = variableRpnFromNode(compileExpression(source, { x: V("x") }), 100_000);
  if (rpn === null) return { app: "no-word", wire: "no-word" };
  const tokens = Array.isArray(rpn) ? rpn : rpn.split("");
  const item = entry(nodeFromRpn(tokens), tokens.join(""), "exact", {}, { x: readScalar(x, "x") });
  return routes(item.target ?? item.node);
}


const R = "refused";
const LOW = "−";
type Row = [string, { app: string; wire: string }, string | readonly string[]];

const checkModule: CheckModule = {
  id: 261,
  weight: 200,
  run(ctx) {
    const rows: Row[] = [];
    const want = (label: string, got: { app: string; wire: string }, w: string | readonly string[]) => rows.push([label, got, w]);
    // A negative infinity with −0i is on the lower bank: clog(−∞ − 0i) = ∞ − πi and
    // csqrt(−∞ − 0i) = +0 − ∞i. A loaded word of ln(x) at −∞ may print the upper
    // bank. At −∞ − 0i the gates drop the imaginary −0, so the word stays refused
    // rather than print the upper bank.
    const lowerInf = ["ln", "sqrt"] as const;
    for (const f of lowerInf) {
      const upper = f === "ln" ? "∞ + 3.14159265359i" : "∞i";
      const lower = f === "ln" ? "∞ − 3.14159265359i" : `${LOW}∞i`;
      want(`literal ${f}(-inf-0*i)`, literal(`${f}(-inf-0*i)`), lower);
      want(`literal ${f}(-inf-i*0)`, literal(`${f}(-inf-i*0)`), lower);
      want(`literal ${f}(-inf+0*i)`, literal(`${f}(-inf+0*i)`), upper);
      want(`literal ${f}(-inf)`, literal(`${f}(-inf)`), upper);
      want(`typed ${f}(x) at -inf-0*i`, typed(`${f}(x)`, "-inf-0*i"), lower);
      want(`typed ${f}(x) at -inf`, typed(`${f}(x)`, "-inf"), upper);
      want(`typed ${f}(x-0*i) at -inf`, typed(`${f}(x-0*i)`, "-inf"), lower);
      want(`loaded ${f}(x) at -inf-0*i`, loaded(`${f}(x)`, "-inf-0*i"), [R]);
      want(`loaded ${f}(x) at -inf`, loaded(`${f}(x)`, "-inf"), [upper, R]);
      want(`keys ${f}(-inf-0*i)`, keysUnary(f === "ln" ? "ln" : "sqrt", "-inf-0*i"), lower);
    }
    // Rows pressed one key at a time: a pole row minus 0·i.
    const zi = (): Entry => binary("mul", push("0"), push("i"));
    for (const f of lowerInf) {
      const upper = f === "ln" ? "∞ + 3.14159265359i" : "∞i";
      const lower = f === "ln" ? "∞ − 3.14159265359i" : `${LOW}∞i`;
      want(`keys ${f}(-inf - 0*i) pressed`, keyed(() => unary(f, binary("sub", push("-inf"), zi()))), lower);
      want(`keys ${f}(-inf + 0*i) pressed`, keyed(() => unary(f, binary("add", push("-inf"), zi()))), [upper, R]);
    }
    // A row pressed as 1/(i·∞) keeps the zero's sign too.
    want("keys sqrt(1/(i*inf)-4) pressed", keyed(() => unary("sqrt", binary("sub", binary("div", push("1"), binary("mul", push("i"), push("inf"))), push("4")))), [`${LOW}2i`, R]);
    want("keys sqrt(1/(-i*inf)-4) pressed", keyed(() => unary("sqrt", binary("sub", binary("div", push("1"), binary("mul", unary("minus", push("i")), push("inf"))), push("4")))), ["2i", R]);
    want("literal ln(inf-0*i)", literal("ln(inf-0*i)"), `∞ ${LOW} 0i`);
    want("literal sqrt(inf-0*i)", literal("sqrt(inf-0*i)"), `∞ ${LOW} 0i`);
    // A quotient by an imaginary infinity: 1/(i∞) is +0 − 0i, so −4 + it is −4 − 0i.
    want("literal sqrt(1/(i*inf)-4)", literal("sqrt(1/(i*inf)-4)"), [`${LOW}2i`, R]);
    want("literal sqrt(1/(-i*inf)-4)", literal("sqrt(1/(-i*inf)-4)"), ["2i", R]);
    want("literal sqrt(1/inf-4)", literal("sqrt(1/inf-4)"), "2i");
    want("literal sqrt(-1/inf-4)", literal("sqrt(-1/inf-4)"), "2i");
    want("typed sqrt(x-4) at 1/(i*inf)", typed("sqrt(x-4)", "1/(i*inf)"), [`${LOW}2i`, R]);
    want("typed sqrt(x-4) at 1/(-i*inf)", typed("sqrt(x-4)", "1/(-i*inf)"), ["2i", R]);
    want("loaded sqrt(x-4) at 1/(i*inf)", loaded("sqrt(x-4)", "1/(i*inf)"), [`${LOW}2i`, R]);
    want("keys sqrt(x-4) at 1/(i*inf)", keyed(() => unary("sqrt", binary("sub", push("1/(i*inf)"), push("4")))), [`${LOW}2i`, R]);
    // exp(−∞) is +0, so 1/ln(e^(−∞)) is 1/(−∞) = −0.
    want("literal 1/ln(e^(-inf))", literal("1/ln(e^(-inf))"), [`${LOW}0`, R]);
    want("literal 1/ln(exp(-inf))", literal("1/ln(exp(-inf))"), [`${LOW}0`, R]);
    want("literal -1/ln(e^(-inf))", literal("-1/ln(e^(-inf))"), ["0", R]);
    want("literal 2/ln(e^(-inf))", literal("2/ln(e^(-inf))"), [`${LOW}0`, R]);
    want("typed 1/ln(x) at e^(-inf)", typed("1/ln(x)", "e^(-inf)"), [`${LOW}0`, R]);
    want("loaded 1/ln(x) at e^(-inf)", loaded("1/ln(x)", "e^(-inf)"), [`${LOW}0`, R]);
    want("keys 1/ln(e^(-inf))", overLn("1", () => unary("exp", push("-inf"))), [`${LOW}0`, R]);
    // −sqrt(0) is −0, so its ln is −∞ + πi and the quotient is the refused one, as 1/ln(−0) is.
    want("literal 1/ln(-sqrt(0))", literal("1/ln(-sqrt(0))"), [`${LOW}0`, R]);
    want("literal -1/ln(-sqrt(0))", literal("-1/ln(-sqrt(0))"), ["0", R]);
    want("literal 1/ln(sqrt(0))", literal("1/ln(sqrt(0))"), [`${LOW}0`, R]);
    want("typed 1/ln(x) at -sqrt(0)", typed("1/ln(x)", "-sqrt(0)"), [`${LOW}0`, R]);
    want("keys 1/ln(-sqrt(0))", overLn("1", () => unary("minus", unary("sqrt", push("0")))), [`${LOW}0`, R]);
    for (const [label, got, w] of rows) {
      const ok = (value: string) => (typeof w === "string" ? value === w : w.includes(value));
      if (!ok(got.app)) ctx.fail("FAIL check 261", label, "app", got.app, "want", String(w));
      if (!ok(got.wire)) ctx.fail("FAIL check 261", label, "wire", got.wire, "want", String(w));
    }
  },
};

export default checkModule;
