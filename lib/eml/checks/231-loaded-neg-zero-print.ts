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
 * Annex G real arithmetic at +0 (expected-values §8): a loaded word printed a plain 0
 * where typing prints −0. The word enclosure carried both signs and the screen read
 * that as +0. The sign is the XOR of two known real signs, so loaded prints the typed
 * parts: real −0 is re=−0, im=+0, and y/x at y=±1 is a real infinity.
 * (−2)·x at 0 is the same product with the constant on the left, not one of the filed rows.
 * §7: i·(+0) is +0+(+0)i. i·(−0) may refuse; it must not certify the promoted −0+(+0)i.
 * The #216 review rows: each route prints the IEEE value of the row or refuses.
 */
function cert(report: ExactReport): string {
  if (report.unverified) return "refused";
  const bit = (d: { isFinite: () => boolean; isNeg: () => boolean; isZero: () => boolean }) =>
    !d.isFinite() ? (d.isNeg() ? "-inf" : "+inf") : d.isZero() ? (d.isNeg() ? "-0" : "+0") : "other";
  return `${reportText(report).replace(/\u200b/g, "")} re=${bit(report.value.re)} im=${bit(report.value.im)}`;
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

const checkModule: CheckModule = {
  id: 231,
  weight: 800,
  run(ctx) {
    // §8. x = +0. y/x at y = ±1 is the real infinity; y = 0, x = −1 is 0/(−1) = −0.
    const rows = [
      ["x*(-1)", "0", "2", "−0 re=-0 im=+0"],
      ["-x", "0", "2", "−0 re=-0 im=+0"],
      ["x*y", "0", "-1", "−0 re=-0 im=+0"],
      ["x*y", "0", "1", "0 re=+0 im=+0"],
      ["x/y", "0", "-1", "−0 re=-0 im=+0"],
      ["x/y", "0", "1", "0 re=+0 im=+0"],
      ["y/x", "0", "-1", "−∞ re=-inf im=+0"],
      ["y/x", "0", "1", "∞ re=+inf im=+0"],
      ["y/x", "-1", "0", "−0 re=-0 im=+0"],
      ["(-2)*x", "0", "2", "−0 re=-0 im=+0"],
    ] as const;
    for (const [source, x, y, want] of rows) {
      const typedNode = compileSubmission(source, x, y).node;
      const loadedNode = loaded(source, x, y);
      const typed = cert(ballExactReport(typedNode, {}, { maxNodes: 80_000 }));
      const word = cert(ballExactReport(loadedNode, {}, { maxNodes: 80_000 }));
      const wired = shown(loadedNode);
      if (typed !== want) ctx.fail("FAIL check 231 typed", source, "got", typed, "want", want);
      if (word !== want) ctx.fail("FAIL check 231 loaded", source, "got", word, "want", want);
      if (wired !== want) ctx.fail("FAIL check 231 loaded-wire", source, "got", wired, "want", want);
    }

    // §7. i times a real +0 is +0 + (+0)i. A −0 factor may refuse. A real +0 with
    // imaginary −0 prints 0 − 0i. It must not come back as the promoted −0 + (+0)i.
    const imag = (source: string, x: string) => {
      const node = loaded(source, x, "2");
      return { typed: cert(ballExactReport(compileSubmission(source, x, "2").node, {}, { maxNodes: 80_000 })), loaded: cert(ballExactReport(node, {}, { maxNodes: 80_000 })), wire: shown(node) };
    };
    for (const source of ["i*x", "x*i"] as const) {
      const got = imag(source, "0");
      const want = "0 re=+0 im=+0";
      if (got.loaded !== want) ctx.fail("FAIL check 231 loaded i*0", source, got.loaded);
      if (got.wire !== want) ctx.fail("FAIL check 231 loaded-wire i*0", source, got.wire);
      if (got.typed !== want && got.typed !== "refused") ctx.fail("FAIL check 231 typed i*0", source, got.typed);
    }
    for (const source of ["i*0", "0*i"] as const) {
      const got = cert(ballExactReport(compileExpression(source, {}), {}, { maxNodes: 80_000 }));
      if (got !== "0 re=+0 im=+0") ctx.fail("FAIL check 231 literal i*0", source, got);
    }
    const neg = imag("i*x", "-0");
    const promotion = "−0 re=-0 im=+0";
    for (const [route, got] of [["typed", neg.typed], ["loaded", neg.loaded], ["loaded-wire", neg.wire]] as const) {
      if (got === promotion) ctx.fail("FAIL check 231 i*(-0) promoted", route, got);
      if (got !== "refused" && got !== "−0 re=+0 im=-0" && got !== "0 re=+0 im=-0" && got !== "0 − 0i re=+0 im=-0") ctx.fail("FAIL check 231 i*(-0)", route, got);
    }

    // 0−x and (−x)+0 are not the negation word. At +0 they are +0, and off zero
    // they are still the difference. 0+(−x) is the same sum, kept on the circuit.
    const plus = "0 re=+0 im=+0";
    for (const source of ["0-x", "(-x)+0", "0+(-x)"] as const) {
      const typed = cert(ballExactReport(compileSubmission(source, "0", "2").node, {}, { maxNodes: 80_000 }));
      const node = loaded(source, "0", "2");
      const word = cert(ballExactReport(node, {}, { maxNodes: 80_000 }));
      const wired = shown(node);
      if (typed !== plus) ctx.fail("FAIL check 231 typed alias", source, typed);
      if (word !== plus) ctx.fail("FAIL check 231 loaded alias", source, word);
      if (wired !== plus) ctx.fail("FAIL check 231 loaded-wire alias", source, wired);
    }
    const away = loaded("0-x", "2", "2");
    const awayTyped = cert(ballExactReport(compileSubmission("0-x", "2", "2").node, {}, { maxNodes: 80_000 }));
    const awayLoaded = cert(ballExactReport(away, {}, { maxNodes: 80_000 }));
    if (awayTyped !== "−2 re=other im=+0" || awayLoaded !== awayTyped || shown(away) !== awayTyped) {
      ctx.fail("FAIL check 231 0-x off zero", awayTyped, awayLoaded, shown(away));
    }

    // −(−x) at +0 is +0. Dropping the sign agreement paints the first ball's −0.
    for (const source of ["-(-x)", "-(x*(-1))"] as const) {
      const node = loaded(source, "0", "2");
      const word = cert(ballExactReport(node, {}, { maxNodes: 80_000 }));
      const wired = shown(node);
      if (word !== plus) ctx.fail("FAIL check 231 loaded nested", source, word);
      if (wired !== plus) ctx.fail("FAIL check 231 loaded-wire nested", source, wired);
    }

    // A zero computed through an imaginary is not a real −0. Annex G is +0−0i.
    // The ball product still drops that imaginary sign, so the reading is +0+0i
    // or a refusal, never the promoted real −0.
    for (const [source, x, y] of [["(x/(-y))*(-1)", "0", "i"], ["(y/(-x))*(-1)", "i", "0"]] as const) {
      const node = loaded(source, x, y);
      for (const [route, got] of [["loaded", cert(ballExactReport(node, {}, { maxNodes: 80_000 }))], ["loaded-wire", shown(node)]] as const) {
        if (got === promotion) ctx.fail("FAIL check 231 imag zero promoted", source, route, got);
        if (got !== "refused" && got !== plus && got !== "0 re=+0 im=-0") ctx.fail("FAIL check 231 imag zero", source, route, got);
      }
    }

    // A key link that folded i*0 or −1±(i*0) into a real −0 refuses. A real
    // nested product that already certified −0 still links.
    const noLink = (label: string, item: Entry, x: string, y: string) => {
      if (keyLink(item, x, y) !== null) ctx.fail("FAIL check 231 share-keys linked", label);
    };
    const yesLink = (label: string, item: Entry, x: string, y: string) => {
      const got = keyLink(item, x, y);
      if (got !== promotion) ctx.fail("FAIL check 231 share-keys", label, got);
    };
    noLink("-x at i*0", unary("minus", loadKey("x", "i*0")), "i*0", "2");
    noLink("x*y at (-1-(i*0), 0)", binary("mul", loadKey("x", "-1-(i*0)"), loadKey("y", "0")), "-1-(i*0)", "0");
    noLink("y/x at (-1+i*0, 0)", binary("div", loadKey("y", "0"), loadKey("x", "-1+i*0")), "-1+i*0", "0");
    const neg1 = () => entry(readScalar("-1", "x"), "-1", "exact");
    yesLink("triple (-1)", binary("mul", binary("mul", binary("mul", loadKey("x", "0"), neg1()), neg1()), neg1()), "0", "2");
    yesLink("(x*y)*(-1)*(-1)", binary("mul", binary("mul", binary("mul", loadKey("x", "0"), loadKey("y", "-1")), neg1()), neg1()), "0", "-1");
    yesLink("((-x)*y)*(-1)", binary("mul", binary("mul", unary("minus", loadKey("x", "0")), loadKey("y", "-1")), neg1()), "0", "-1");

    // The #216 review rows (and their x/y mirrors). Each route prints the IEEE value
    // or refuses. 0+b and 0−b are not b and −b when b may be the other zero, and a
    // zero no path signs is not printed as +0.
    let reviewRows = 0;
    for (const [expr, points] of REVIEW_ROWS) {
      const tree = parseRow(expr);
      const source = sourceOf(tree);
      for (const [x, y] of points) {
        const want = ieeeText(evalRow(tree, Number(x), Number(y)));
        const loadedNode = loaded(source, x, y);
        const keyed = keyEntry(tree, x, y);
        const keyNode = keyed.target ?? keyed.node;
        const routes: [string, string][] = [
          ["typed", plain(ballExactReport(compileSubmission(source, x, y).node, {}, { maxNodes: 80_000 }))],
          ["loaded", plain(ballExactReport(loadedNode, {}, { maxNodes: 80_000 }))],
          ["loaded-wire", plainWire(loadedNode)],
          ["keys", plain(ballExactReport(keyNode, {}, { maxNodes: 80_000 }))],
          ["keys-wire", plainWire(keyNode)],
        ];
        for (const [route, got] of routes) {
          reviewRows += 1;
          if (got !== want && got !== "refused") ctx.fail("FAIL check 231 review", route, source, x, y, "got", got, "want", want, "or refused");
        }
      }
    }
    // 1/(i·Z) for a real zero Z: Annex G keeps i·Z imaginary, so the reciprocal is
    // −∞i at Z = +0. A real ∞ from a +0 read as real is wrong; refusing is allowed.
    // Then infinities the sweep turned up once a zero was signed: arithmetic on an
    // axis infinity prints its direction or refuses (−(−∞i) read −∞).
    for (const [source, x, y, want] of IMAG_ROWS) {
      const loadedNode = loaded(source, x, y);
      const routes: [string, string][] = [
        ["typed", plain(ballExactReport(compileSubmission(source, x, y).node, {}, { maxNodes: 80_000 }))],
        ["loaded", plain(ballExactReport(loadedNode, {}, { maxNodes: 80_000 }))],
        ["loaded-wire", plainWire(loadedNode)],
      ];
      for (const [route, got] of routes) {
        reviewRows += 1;
        if (got !== want && got !== "refused") ctx.fail("FAIL check 231 review imag", route, source, x, y, "got", got, "want", want, "or refused");
      }
    }
    const expected = REVIEW_ROWS.reduce((sum, [, points]) => sum + points.length * 5, 0) + IMAG_ROWS.length * 3;
    if (reviewRows !== expected) ctx.fail("FAIL check 231 review rows", reviewRows, "want", expected);
  },
};

/** Review rows as s-expressions: the same tree is typed, loaded as a word, and pressed on keys. */
const REVIEW_ROWS: ReadonlyArray<readonly [string, ReadonlyArray<readonly [string, string]>]> = [
  ["(add 0 (mul x -1))", [["0", "2"]]],
  ["(add (mul x -1) 0)", [["0", "2"]]],
  ["(add 0 (mul y -1))", [["2", "0"]]],
  ["(add (mul y -1) 0)", [["2", "0"]]],
  ["(add 0 (mul x y))", [["-1", "0"], ["0", "-1"]]],
  ["(add (mul x y) 0)", [["-1", "0"], ["0", "-1"]]],
  ["(add 0 (mul y x))", [["-1", "0"], ["0", "-1"]]],
  ["(add 0 (div x y))", [["0", "-1"]]],
  ["(add 0 (div y x))", [["-1", "0"]]],
  ["(sub 0 (mul x 2))", [["0", "2"]]],
  ["(sub 0 (mul y 2))", [["2", "0"]]],
  ["(sub 0 (mul x y))", [["0", "2"], ["2", "0"]]],
  ["(sub 0 (mul y x))", [["0", "2"], ["2", "0"]]],
  ["(sub 0 (add x y))", [["0", "0"]]],
  ["(sub 0 (sub x y))", [["0", "0"]]],
  ["(sub 0 (sub y x))", [["0", "0"]]],
  ["(sub 0 (sub 0 x))", [["0", "2"]]],
  ["(sub 0 (sub 0 y))", [["2", "0"]]],
  ["(sub 0 (sqr x))", [["0", "2"]]],
  ["(sub 0 (sqr y))", [["2", "0"]]],
  ["(sub 0 (add 1 x))", [["-1", "2"]]],
  ["(sub 0 (add 1 y))", [["2", "-1"]]],
  ["(sub (sqrt 0) (add 1 x))", [["-1", "2"]]],
  ["(sub (sqrt 0) (add 1 y))", [["2", "-1"]]],
  ["(sub 0 (sub -1 x))", [["-1", "2"]]],
  ["(sub 0 (sub -1 y))", [["2", "-1"]]],
  ["(sub (add -1 (sub 2 1)) (sqr x))", [["0", "2"]]],
  ["(sub (add -1 (sub 2 1)) (sqr y))", [["2", "0"]]],
  ["(div (mul (add 1 y) 4) (sub x (div 1 2)))", [["0", "-1"], ["0", "2"]]],
  ["(div (mul (add 1 x) 4) (sub y (div 1 2)))", [["-1", "0"]]],
  ["(mul 0 (mul (mul (mul y y) (minus x)) x))", [["0", "0"], ["0", "1"], ["0", "-1"], ["1", "0"], ["-1", "0"], ["0", "2"], ["2", "0"], ["-2", "0"]]],
  ["(mul 0 (mul (mul (mul x x) (minus y)) y))", [["0", "0"], ["1", "0"], ["0", "-1"]]],
  ["(div (sqr x) (inv (minus x)))", [["0", "2"], ["0", "-1"]]],
  ["(div (sqr y) (inv (minus y)))", [["2", "0"], ["-1", "0"]]],
  // A real ±∞ times a ball whose sign the limit cannot read: the gates kept −∞.
  ["(mul (ln x) (sub x 2))", [["0", "2"]]],
  ["(mul (ln y) (sub y 2))", [["2", "0"]]],
  ["(mul (sub y 2) (ln x))", [["0", "0"]]],
  ["(div (sub y 2) (ln x))", [["0", "0"]]],
  // Controls: the signed zeros #216 prints, and the sums off zero.
  ["(minus x)", [["0", "2"], ["2", "0"]]],
  ["(mul x -1)", [["0", "2"]]],
  ["(mul x y)", [["0", "-1"], ["-1", "0"], ["0", "2"]]],
  ["(div x y)", [["0", "-1"]]],
  ["(minus (mul x -1))", [["0", "2"]]],
  ["(sub 0 x)", [["0", "2"], ["2", "0"]]],
  ["(add (minus x) 0)", [["0", "2"]]],
];
const IMAG_ROWS: ReadonlyArray<readonly [string, string, string, string]> = [
  ["1/((x*y)*i)", "2", "0", "−∞i"],
  ["1/((x*y)*i)", "0", "0", "−∞i"],
  ["1/((y*x)*i)", "0", "2", "−∞i"],
  ["1/((x*y)*(i*2))", "0", "2", "−∞i"],
  ["1/((x*y)*(i*2))", "2", "0", "−∞i"],
  ["1/((y*x)*(i*2))", "0", "0", "−∞i"],
  ["-(y/x)", "0", "-i", "∞i"],
  ["-(y/x)", "0", "i", "−∞i"],
  ["-((-(i*y))*((0-y)/(x/2)))", "0", "i", "∞i"],
  ["(y/x)/(i+1)", "0", "-i", "−∞ − ∞i"],
  ["(y/x)*2", "0", "-i", "−∞i"],
  ["(((2-i)*(1+1))/x)+y", "0", "1", "∞ − ∞i"],
  ["(((x+(1/y))/(((-1)-x)/(2+y)))+(((0/x)+(1/i))+(-(-i))))", "-1", "0", "∞"],
];

type Row = { k: "v"; n: "x" | "y" } | { k: "c"; t: string } | { k: "u"; n: string; a: Row } | { k: "b"; n: string; l: Row; r: Row };
function parseRow(text: string): Row {
  const tokens = text.replace(/\(/g, " ( ").replace(/\)/g, " ) ").trim().split(/\s+/);
  let at = 0;
  const go = (): Row => {
    const token = tokens[at++] as string;
    if (token === "(") {
      const name = tokens[at++] as string;
      const args: Row[] = [];
      while (tokens[at] !== ")") args.push(go());
      at += 1;
      return args.length === 1 ? { k: "u", n: name, a: args[0] as Row } : { k: "b", n: name, l: args[0] as Row, r: args[1] as Row };
    }
    return token === "x" || token === "y" ? { k: "v", n: token } : { k: "c", t: token };
  };
  return go();
}
const BIN: Record<string, string> = { add: "+", sub: "-", mul: "*", div: "/" };
function sourceOf(row: Row): string {
  if (row.k === "v") return row.n;
  if (row.k === "c") return row.t.startsWith("-") ? `(${row.t})` : row.t;
  if (row.k === "u") {
    const a = sourceOf(row.a);
    return row.n === "minus" ? `(-${a})` : row.n === "inv" ? `(1/${a})` : row.n === "sqr" ? `(${a})^2` : `${row.n}(${a})`;
  }
  return `(${sourceOf(row.l)}${BIN[row.n]}${sourceOf(row.r)})`;
}
/** IEEE double arithmetic, which has the signed zeros these rows are about. */
function evalRow(row: Row, x: number, y: number): number {
  if (row.k === "v") return row.n === "x" ? x : y;
  if (row.k === "c") return Number(row.t);
  if (row.k === "u") {
    const a = evalRow(row.a, x, y);
    if (row.n === "minus") return -a;
    if (row.n === "inv") return 1 / a;
    if (row.n === "sqr") return a * a;
    if (row.n === "sqrt") return Math.sqrt(a);
    if (row.n === "ln") return Math.log(a);
    throw new Error(`check 231: no rule for ${row.n}`);
  }
  const l = evalRow(row.l, x, y);
  const r = evalRow(row.r, x, y);
  return row.n === "add" ? l + r : row.n === "sub" ? l - r : row.n === "mul" ? l * r : l / r;
}
function ieeeText(v: number): string {
  if (Object.is(v, 0)) return "0";
  if (Object.is(v, -0)) return "−0";
  if (v === Infinity) return "∞";
  if (v === -Infinity) return "−∞";
  if (Number.isInteger(v)) return v < 0 ? `−${-v}` : String(v);
  throw new Error(`check 231: row value ${v} is not one these rows print`);
}
/** The printed value, with a proved-small imaginary remainder of a real row dropped. */
function plain(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "").replace(/ \+ \(\|Im\| < 10\^[−-]\d+\)$/, "");
}
function plainWire(node: Node): string {
  const packed = packCircuit(node);
  return plain(reportUnpacked(packed.tokens, packed.root, 80_000).report);
}
function keyEntry(row: Row, x: string, y: string): Entry {
  if (row.k === "v") return loadKey(row.n, row.n === "x" ? x : y);
  if (row.k === "c") return entry(readScalar(row.t, "x"), row.t, "exact");
  if (row.k === "u") return unary(row.n, keyEntry(row.a, x, y));
  return binary(row.n, keyEntry(row.l, x, y), keyEntry(row.r, x, y));
}

const engine: ExactEngine = { ballExactReport, exactPayload };
const readScreen = (node: Node) => {
  const raw = screenReading(engine, node, "exact").replace(/\u200b/g, "");
  return raw === "unverified" ? "refused" : raw;
};
function loadKey(name: "x" | "y", text: string): Entry {
  const item = entry(nodeFromRpn([name]), name, "exact", {}, { [name]: readScalar(text, name) });
  item.fieldTexts = { [name]: text };
  return item;
}
function unary(name: string, arg: Entry): Entry {
  const pressed = pressUnary(name, arg);
  const item = entry(pressed.node, name, "exact", arg.bound, arg.boundNodes, arg.skipAgreement, pressed.target);
  item.fieldTexts = arg.fieldTexts;
  return item;
}
function binary(name: string, left: Entry, right: Entry): Entry {
  const pressed = pressBinary(name, left, right);
  const item = entry(pressed.node, name, "exact", pressed.bound, pressed.boundNodes, pressed.skipAgreement, pressed.target);
  item.fieldTexts = { ...left.fieldTexts, ...right.fieldTexts };
  return item;
}
/** The part signs a key link opens to, or null when no link is copied. */
function keyLink(item: Entry, x: string, y: string): string | null {
  const target = shareTarget(item, { x, y, z: "3" }, readScreen);
  if (!target?.prog) return null;
  const prog = target.prog;
  if (/[xyz]/.test(prog)) return null;
  return cert(ballExactReport(isolateCircuit(() => nodeFromRpn(prog.split(""))), {}, { maxNodes: 80_000 }));
}

export default checkModule;
