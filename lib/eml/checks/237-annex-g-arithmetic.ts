import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { engineEnclose } from "../ball-engine";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { V, nodeFromRpn, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import { shown } from "./_shown";
import type { CheckModule } from "./_types";

/**
 * Annex G G.5.1 and G.5.2 on the ball engine. A real or an imaginary is not
 * promoted to complex before the operation, so a signed zero on the unused
 * part is never added in.
 *
 * Pins are the rows of signed-zero-expected-values.md that differ from fully
 * promoted arithmetic (row 7, and the −4 construction in trap 1), plus one
 * neighbor that file does not list: (1 + i·(+0))·i. Screen text drops a ±0
 * part beside a zero of the other kind, so the pin is the parts.
 */
const z = (re: number, im: number) => ({ re, im });

function reportOf(src: string, env: Record<string, { re: number; im: number }>): ExactReport {
  const vars: Record<string, ReturnType<typeof V>> = {};
  for (const name of Object.keys(env)) vars[name] = V(name);
  return ballExactReport(compileExpression(src, vars), env, { maxNodes: 40_000 });
}

function signText(neg: boolean): "0" | "−0" {
  return neg ? "−0" : "0";
}

/** Loaded word: the expression's RPN reloaded with field leaves, as the calculator loads it. */
function certText(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/​/g, "");
}
function loadedNode(source: string, x: string, y: string): Node {
  const word = variableRpnFromNode(compileExpression(source, { x: V("x") as Node, y: V("y") as Node }), 100_000);
  if (!word) throw new Error(`no word for ${source}`);
  const text = Array.isArray(word) ? word.join("") : word;
  const fields: Record<string, Node> = {};
  if (text.includes("x")) fields.x = readScalar(x, "x");
  if (text.includes("y")) fields.y = readScalar(y, "y");
  const item: Entry = entry(nodeFromRpn(text.split("")), text, "exact", {}, fields);
  return item.target ?? item.node;
}
function wiredText(node: Node): string {
  const packed = packCircuit(node);
  return certText(reportUnpacked(packed.tokens, packed.root, 80_000).report);
}

type KeyExpr =
  | { p: string }
  | { v: "x" | "y" | "z" }
  | { u: "minus" | "inv" | "ln"; a: KeyExpr }
  | { b: "add" | "sub" | "mul"; l: KeyExpr; r: KeyExpr };

function buildKeyEntry(expr: KeyExpr, fields: Record<string, string> | null): Entry {
  if ("p" in expr) return entry(readScalar(expr.p, "x"), expr.p, "exact");
  if ("v" in expr) {
    if (!fields) return entry(V(expr.v), expr.v, "exact");
    return entry(nodeFromRpn([expr.v]), expr.v, "exact", {}, { [expr.v]: readScalar(fields[expr.v] ?? "0", expr.v) });
  }
  if ("u" in expr) {
    const arg = buildKeyEntry(expr.a, fields);
    const pressed = pressUnary(expr.u, arg);
    return entry(pressed.node, expr.u, "exact", arg.bound, arg.boundNodes, arg.skipAgreement, pressed.target);
  }
  const left = buildKeyEntry(expr.l, fields);
  const right = buildKeyEntry(expr.r, fields);
  const pressed = pressBinary(expr.b, left, right);
  return entry(pressed.node, expr.b, "exact", pressed.bound, pressed.boundNodes, pressed.skipAgreement, pressed.target);
}

const kP = (p: string): KeyExpr => ({ p });
const kV = (v: "x" | "y" | "z"): KeyExpr => ({ v });
const kU = (u: "minus" | "inv" | "ln", a: KeyExpr): KeyExpr => ({ u, a });
const kB = (b: "add" | "sub" | "mul", l: KeyExpr, r: KeyExpr): KeyExpr => ({ b, l, r });

const kX = kV("x");
const kY = kV("y");
const kI = kP("i");
const kXPlusIY = kB("add", kX, kB("mul", kI, kY));

/**
 * Loaded and loaded-wire rows (review of #233). A field's zero is a gate word, and
 * the gates rebuild a zero as +0, so G.5 may not read its sign; nor the sign of a
 * gate-walked product. Each row is the Annex G value (type-aware G.5.1/G.5.2) or a
 * refusal. The PR head certified the opposite sign or the wrong axis on all of these.
 */
const NEG_ZERO_ROW = /^−0( − 0i)?$/;
const LOADED_ROWS: readonly (readonly [string, string, string, string | RegExp])[] = [
  ["(x+i*y)*x", "0", "2", "0"],
  ["x*(x+i*y)", "0", "2", "0"],
  ["ln((x+i*y)*x)", "0", "2", "−∞"],
  ["ln(x*(x+i*y))", "0", "2", "−∞"],
  ["1/((x*i)*y)", "0", "0", "−∞i"],
  ["1/((x*i)*y)", "0", "2", "−∞i"],
  ["1/(x*(i*y))", "0", "0", "−∞i"],
  ["1/(x*(i*y))", "0", "2", "−∞i"],
  ["1/((x*y)*i)", "0", "0", "−∞i"],
  ["1/((x*y)*i)", "0", "2", "−∞i"],
  ["1/((i*x)+(i*y))", "0", "0", "−∞i"],
  ["1/((i*x)-(i*y))", "0", "0", "−∞i"],
  ["(i*x)*(i*y)", "0", "2", "−0"],
  ["1/((i*x)*(i*y))", "0", "2", "−∞"],
  ["ln((i*x)*(i*y))", "0", "2", /^−∞ \+ 3\.14159\d*i$/],
  ["-((x+i*y)*2)", "0", "0", NEG_ZERO_ROW],
  ["-((x+i*y)*x)", "0", "0", NEG_ZERO_ROW],
  ["-((1+i*x)*y)", "0", "0", NEG_ZERO_ROW],
  ["-((x+i*y)*(1-i*0))", "0", "0", NEG_ZERO_ROW],
  ["ln((-1)*(x+i*y))", "0", "0", /^−∞ − 3\.14159\d*i$/],
];

const checkModule: CheckModule = {
  id: 237,
  weight: 400,
  run(ctx) {
    const checkParts = (label: string, report: ExactReport, re: string, im: string) => {
      const text = shown(report);
      if (text === "unverified" || text.includes("disagrees")) ctx.fail("FAIL check 237", label, text);
      const parts = report.parts;
      const got = parts && parts.re.kind !== "bound" && parts.im.kind !== "bound" ? `${parts.re.text}+${parts.im.text}i` : text;
      if (got !== `${re}+${im}i`) ctx.fail("FAIL check 237", label, "got", got, "want", `${re}+${im}i`);
      if (report.value.re.isZero() !== (re === "0" || re === "−0") || (report.value.re.isZero() && report.value.re.isNeg() !== (re === "−0"))) {
        ctx.fail("FAIL check 237 value re", label, signText(report.value.re.isNeg()));
      }
      if (report.value.im.isZero() !== (im === "0" || im === "−0") || (report.value.im.isZero() && report.value.im.isNeg() !== (im === "−0"))) {
        ctx.fail("FAIL check 237 value im", label, signText(report.value.im.isNeg()));
      }
    };
    const expectParts = (label: string, src: string, env: Record<string, { re: number; im: number }>, re: string, im: string) => {
      checkParts(label, reportOf(src, env), re, im);
    };
    const expectKeyParts = (label: string, expr: KeyExpr, env: Record<string, { re: number; im: number }>, re: string, im: string) => {
      const item = buildKeyEntry(expr, null);
      checkParts(label, ballExactReport(item.target ?? item.node, env, { maxNodes: 40_000 }), re, im);
    };

    // Row 7. Promoted i·(−0) is −0+(+0)i.
    expectParts("i*(−0)", "i*x", { x: z(-0, 0) }, "0", "−0");
    expectParts("(−0)*i", "x*i", { x: z(-0, 0) }, "0", "−0");
    // Row 7. Promoted (+0+0i)·i is +0+(+0)i. The complex zero is a real plus an imaginary, not a binding.
    expectParts("(+0+0i)*i", "(x+(i*z))*i", { x: z(0, 0), z: z(0, 0) }, "−0", "0");
    expectParts("i*(+0+0i)", "i*(x+(i*z))", { x: z(0, 0), z: z(0, 0) }, "−0", "0");
    // Row 7. Promoted (−0+0i)·i is +0+(+0)i. Both zero signs survive.
    expectParts("(−0+0i)*i", "(x+(i*z))*i", { x: z(-0, 0), z: z(0, 0) }, "−0", "−0");
    expectParts("i*(−0+0i)", "i*(x+(i*z))", { x: z(-0, 0), z: z(0, 0) }, "−0", "−0");
    // Row 7. (+0−0i)·i is +0+(+0)i under both conventions. Pin it so the imag sign is not dropped on the way in.
    expectParts("(+0−0i)*i", "(x+(i*z))*i", { x: z(0, 0), z: z(-0, 0) }, "0", "0");
    expectParts("i*(+0−0i)", "i*(x+(i*z))", { x: z(0, 0), z: z(-0, 0) }, "0", "0");
    // Trap 1, the real×complex scale. Promoted 2·(1−0i) adds (+0) onto the imaginary and prints +0.
    expectParts("2*(1−0i)", "x*y", { x: z(2, 0), y: z(1, -0) }, "2", "−0");
    expectParts("(1−0i)*2", "y*x", { x: z(2, 0), y: z(1, -0) }, "2", "−0");
    // Trap 1, G.5.2. Promoted −4+(−0i) is −4+(+0)i.
    expectParts("−4+(−0i)", "x+y", { x: z(-4, 0), y: z(0, -0) }, "−4", "−0");
    expectParts("(−0i)+(−4)", "y+x", { x: z(-4, 0), y: z(0, -0) }, "−4", "−0");
    expectParts("−4+i*(−0)", "-4+i*x", { x: z(-0, 0) }, "−4", "−0");

    // Not in the table. (1+(+0)i)·i = −( (+0)·1 ) + i·1 = −0+i. Promoted real part is +0.
    expectParts("(1+0i)*i", "(1+(i*z))*i", { z: z(0, 0) }, "−0", "1");

    // These agree with promoted arithmetic and with the real rows. They must stay.
    expectParts("i*(+0)", "i*x", { x: z(0, 0) }, "0", "0");
    const same = (src: string, want: string) => {
      const text = shown(reportOf(src, {}));
      if (text !== want) ctx.fail("FAIL check 237 control", src, "got", text, "want", want);
    };
    same("0*(-1)", "−0");
    same("(-0)+(-0)", "−0");
    same("i*0", "0");
    same("i*i", "−1");

    for (const [source, x, y, want] of LOADED_ROWS) {
      const node = loadedNode(source, x, y);
      const ok = (text: string) => text === "refused" || (typeof want === "string" ? text === want : want.test(text));
      const word = certText(ballExactReport(node, {}, { maxNodes: 80_000 }));
      if (!ok(word)) ctx.fail("FAIL check 237 loaded", source, x, y, "got", word, "want", String(want), "or refused");
      const wired = wiredText(node);
      if (!ok(wired)) ctx.fail("FAIL check 237 loaded-wire", source, x, y, "got", wired, "want", String(want), "or refused");
    }

    // Keys route: Annex G pins with key-built circuits on bound V variables, plus
    // key-built field rows (certified and refuse-or-match).
    const kZ = kV("z");
    const kXPlusIZ = kB("add", kX, kB("mul", kI, kZ));
    expectKeyParts("keys i*(−0)", kB("mul", kI, kX), { x: z(-0, 0) }, "0", "−0");
    expectKeyParts("keys (+0+0i)*i", kB("mul", kXPlusIZ, kI), { x: z(0, 0), z: z(0, 0) }, "−0", "0");
    expectKeyParts("keys (−0+0i)*i", kB("mul", kXPlusIZ, kI), { x: z(-0, 0), z: z(0, 0) }, "−0", "−0");
    expectKeyParts("keys 2*(1−0i)", kB("mul", kX, kY), { x: z(2, 0), y: z(1, -0) }, "2", "−0");
    expectKeyParts("keys −4+(−0i)", kB("add", kX, kY), { x: z(-4, 0), y: z(0, -0) }, "−4", "−0");
    expectKeyParts("keys −4+i*(−0)", kB("add", kP("-4"), kB("mul", kI, kX)), { x: z(-0, 0) }, "−4", "−0");
    expectKeyParts("keys (1+0i)*i", kB("mul", kB("add", kP("1"), kB("mul", kI, kZ)), kI), { z: z(0, 0) }, "−0", "1");

    const KEY_FIELD_ROWS: readonly (readonly [string, KeyExpr, string, string, string | RegExp, boolean])[] = [
      ["-(x*y)", kU("minus", kB("mul", kX, kY)), "−0", "−0", "−0", true],
      ["ln(y*x)", kU("ln", kB("mul", kY, kX)), "−0", "−0", "−∞", true],
      ["1/(y-x)", kU("inv", kB("sub", kY, kX)), "−0", "−0", "∞", true],
      ["ln((x+i*y)*i)", kU("ln", kB("mul", kXPlusIY, kI)), "0", "2", /^0\.69314718\d* \+ 3\.14159265\d*i$/, true],
      ["2*(x+i*y)", kB("mul", kP("2"), kXPlusIY), "0", "2", "4i", true],
      ["-( (-1)*(x+i*y) )", kU("minus", kB("mul", kP("-1"), kXPlusIY)), "i*0", "2", "2i", true],
      ["(x+i*y)*x", kB("mul", kXPlusIY, kX), "0", "2", "0", false],
      ["1/((x*i)*y)", kU("inv", kB("mul", kB("mul", kX, kI), kY)), "0", "0", "−∞i", false],
      ["1/((x*i)*y)", kU("inv", kB("mul", kB("mul", kX, kI), kY)), "0", "2", "−∞i", false],
      ["1/((i*x)+(i*y))", kU("inv", kB("add", kB("mul", kI, kX), kB("mul", kI, kY))), "0", "0", "−∞i", false],
      ["(i*x)*(i*y)", kB("mul", kB("mul", kI, kX), kB("mul", kI, kY)), "0", "2", "−0", false],
      ["1/((i*x)*(i*y))", kU("inv", kB("mul", kB("mul", kI, kX), kB("mul", kI, kY))), "0", "2", "−∞", false],
      ["ln((i*x)*(i*y))", kU("ln", kB("mul", kB("mul", kI, kX), kB("mul", kI, kY))), "0", "2", /^−∞ \+ 3\.14159\d*i$/, false],
      ["-((x+i*y)*2)", kU("minus", kB("mul", kXPlusIY, kP("2"))), "0", "0", NEG_ZERO_ROW, false],
      ["ln((-1)*(x+i*y))", kU("ln", kB("mul", kP("-1"), kXPlusIY)), "0", "0", /^−∞ − 3\.14159\d*i$/, false],
    ];
    for (const [label, expr, x, y, want, mustCert] of KEY_FIELD_ROWS) {
      const item = buildKeyEntry(expr, { x, y });
      const node = item.target ?? item.node;
      const matches = (text: string) => (mustCert ? false : text === "refused") || (typeof want === "string" ? text === want : want.test(text));
      const keyOut = certText(ballExactReport(node, {}, { maxNodes: 80_000 }));
      if (!matches(keyOut)) ctx.fail("FAIL check 237 keys", label, x, y, "got", keyOut, "want", String(want));
      const kwire = wiredText(node);
      if (!matches(kwire)) ctx.fail("FAIL check 237 keys-wire", label, x, y, "got", kwire, "want", String(want));
    }

    // The literal product is the imaginary −0i (Annex G, check 265): the root reads 0, and
    // what is built on it refuses. The gate word of its zero still has no certified sign.
    const literal = compileExpression("i*(0*(-1))", {});
    const answered = ballExactReport(literal, {}, { maxNodes: 40_000 });
    if (answered.unverified || certText(answered) !== "0 − 0i") ctx.fail("FAIL check 237 literal product", certText(answered));
    // A bound +0 is a leaf of certain sign. The ball is the Annex G value: (+0)·(−1) = −0, i·(−0) = +0−0i.
    const enc = engineEnclose(compileExpression("i*(x*(-1))", { x: V("x") }), { x: z(0, 0) }, 40, { maxNodes: 40_000, words: true, signed: true });
    if (!enc.ok || enc.balls.length !== 1) ctx.fail("FAIL check 237 literal enclosure", enc.ok ? enc.balls.length : enc.reason);
    else {
      const b = enc.balls[0];
      if (!b || !b.re.exact || !b.im.exact || !b.re.v.isZero() || b.re.v.isNeg() || !b.im.v.isZero() || !b.im.v.isNeg()) {
        ctx.fail("FAIL check 237 literal i*(−0)", "want +0−0i");
      }
    }
  },
};

export default checkModule;
