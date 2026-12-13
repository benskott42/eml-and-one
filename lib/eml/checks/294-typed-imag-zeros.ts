import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { seriesShortcutHeld as seriesHeld, signStamped } from "../library";
import { isolateCircuit, nodeFromRpn, resetPrecisionRegistryForTests, type Node, V } from "../node";
import { compileExpression } from "../parse";
import { pressPreviewForNode } from "../presses";
import { reportUnpacked } from "../packed-eval";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Typed imaginary zeros (Annex G G.5.1). An I(±0) prints as `0 − 0i` when the
 * imaginary part is −0 (parts 0/−0) and as `0` when it is +0 (parts 0/0).
 * A real −0 prints `−0` (parts −0/0). A route that cannot carry the sign refuses
 * or offers no word; it never prints the other sign, and a loaded word never prints ∞.
 *
 * Checks 294 (powers), 295 (one state per spelling), 296 (the #267 guards).
 */

const R = "refused";
const NW = "no-word";

function cert(report: ExactReport): string {
  return report.unverified ? R : reportText(report).replace(/​/g, "");
}

function partPair(report: ExactReport): string {
  const parts = report.parts;
  if (!parts || parts.re.kind === "bound" || parts.im.kind === "bound") return "";
  return `${parts.re.text}/${parts.im.text}`;
}

function read(node: Node): { app: string; wire: string; appParts: string; wireParts: string } {
  const packed = packCircuit(node);
  const app = ballExactReport(node, {}, { maxNodes: 80_000 });
  const wire = reportUnpacked(packed.tokens, packed.root, 80_000).report;
  return { app: cert(app), wire: cert(wire), appParts: partPair(app), wireParts: partPair(wire) };
}

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const unary = (name: string, a: Entry): Entry => {
  const p = pressUnary(name, a);
  return entry(p.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, p.target);
};
const binary = (name: string, a: Entry, b: Entry): Entry => {
  const p = pressBinary(name, a, b);
  return entry(p.node, name, "exact", p.bound, p.boundNodes, p.skipAgreement, p.target);
};

type Build = () => Entry;
const P = (text: string): Build => () => push(text);
const U = (name: string, a: Build): Build => () => unary(name, a());
const B = (name: string, a: Build, b: Build): Build => () => binary(name, a(), b());

const iZero: Build = B("mul", P("i"), P("0"));
const z0: Build = B("mul", P("0"), P("i"));
const imZero: Build = B("sub", P("i"), P("i"));
const negIZero: Build = B("mul", U("minus", P("i")), P("0"));
const overI: Build = B("div", P("0"), P("i"));
const cx = (op: "add" | "sub", a: string): Build => B(op, P(a), z0);
const pw = (b: Build, n: string): Build => B("pow", b, P(n));

/** Every route. A withheld word is `no-word`, not a skipped route. */
function routesOf(source: string, keys: Build, sqr?: Build): Record<string, string> {
  const out: Record<string, string> = {};
  const typed = isolateCircuit(() => compileExpression(source, {}));
  const t = read(typed);
  out.typed = t.app;
  out.wire = t.wire;
  const word = isolateCircuit(() => {
    const n = compileExpression(source, { x: V("x"), y: V("y"), z: V("z") });
    return signStamped(n) || seriesHeld(n) ? null : variableRpnFromNode(n, 100_000);
  });
  if (word) {
    const tokens = Array.isArray(word) ? word : word.split("");
    const loaded = isolateCircuit(() => entry(nodeFromRpn(tokens), tokens.join(""), "exact"));
    const l = read(loaded.target ?? loaded.node);
    out.loaded = l.app;
    out["loaded-wire"] = l.wire;
    resetPrecisionRegistryForTests();
    const fresh = isolateCircuit(() => entry(nodeFromRpn(tokens), tokens.join(""), "exact"));
    out.fresh = read(fresh.target ?? fresh.node).app;
  } else {
    out.loaded = NW;
    out["loaded-wire"] = NW;
    out.fresh = NW;
  }
  const item = isolateCircuit(keys);
  const k = read(item.target ?? item.node);
  out.keys = k.app;
  out["keys-wire"] = k.wire;
  const preview = pressPreviewForNode(item.node);
  if (preview?.copyable) {
    const session = isolateCircuit(() => entry(nodeFromRpn(preview.full.replace(/0/g, "E").split("")), "word", "exact"));
    out["fresh-session"] = read(session.target ?? session.node).app;
  } else {
    out["fresh-session"] = NW;
  }
  if (sqr) {
    const squared = isolateCircuit(sqr);
    const s = read(squared.target ?? squared.node);
    out["keys-sqr"] = s.app;
    out["keys-sqr-wire"] = s.wire;
  }
  return out;
}

function partsOf(source: string): { app: string; wire: string } {
  const node = compileExpression(source, {});
  const got = read(node);
  return { app: got.appParts, wire: got.wireParts };
}

type Sign = "+0" | "-0";

/** I(s)^n, Annex G. n = 0 is the real 1. */
function powerScreen(sign: Sign, n: number): string {
  if (n === 0) return "1";
  const m = ((n % 4) + 4) % 4;
  const imag = (s: Sign) => (s === "-0" ? "0 − 0i" : "0");
  if (m === 1) return imag(sign);
  if (m === 2) return "−0";
  if (m === 3) return imag(sign === "+0" ? "-0" : "+0");
  return "0";
}

function powerParts(screen: string): string | null {
  if (screen === "−0") return "−0/0";
  if (screen === "0 − 0i") return "0/−0";
  if (screen === "0") return "0/0";
  return null;
}

const bases: Array<[string, Sign, Build]> = [
  ["i*0", "+0", iZero],
  ["0*i", "+0", z0],
  ["2*(i*0)", "+0", B("mul", P("2"), iZero)],
  ["0/i", "-0", overI],
  ["(-i)*0", "-0", negIZero],
  ["-(i*0)", "-0", U("minus", iZero)],
  ["i*(-0)", "-0", B("mul", P("i"), P("-0"))],
  ["i-i", "+0", imZero],
  ["cos(2)*(i*0)", "-0", B("mul", U("cos", P("2")), iZero)],
  ["(i-i)/(-1)", "-0", B("div", imZero, P("-1"))],
];

const spellings: Array<[string, Build]> = [
  ["cos(2)*(i*0)", B("mul", U("cos", P("2")), iZero)],
  ["(-1)*(i*0)", B("mul", P("-1"), iZero)],
  ["i*(-0)", B("mul", P("i"), P("-0"))],
  ["-(i*0)", U("minus", iZero)],
  ["(i-i)/(-1)", B("div", imZero, P("-1"))],
  ["-(i*0)*5", B("mul", U("minus", iZero), P("5"))],
  ["0/i", overI],
  ["-(i-i)", U("minus", imZero)],
  ["(i*0)/(-1)", B("div", iZero, P("-1"))],
  ["-(0*i)", U("minus", z0)],
];

function expectRoutes(
  ctx: { fail: (message: string, ...details: unknown[]) => void },
  id: number,
  label: string,
  got: Record<string, string>,
  allowed: readonly string[],
): void {
  for (const [route, value] of Object.entries(got)) {
    if (!allowed.includes(value)) ctx.fail(`FAIL check ${id}`, label, route, value, "want", allowed.join(" | "));
  }
}

const check294: CheckModule = {
  id: 294,
  weight: 2600,
  run(ctx) {
    const positive = [0, 1, 2, 3, 4, 5, 6, 8];
    const negative = [-1, -2, -3, -4];
    const named = new Set(["(0*i)^2", "(2*(i*0))^2", "(0/i)^2", "((-i)*0)^2"]);
    for (const [base, sign, build] of bases) {
      for (const n of positive) {
        const source = `(${base})^${n}`;
        const screen = powerScreen(sign, n);
        let got: Record<string, string>;
        try {
          got = routesOf(source, pw(build, String(n)), n === 2 ? U("sqr", build) : undefined);
        } catch (err) {
          ctx.fail("FAIL check 294 threw", source, String(err));
          continue;
        }
        if (got.typed !== screen || got.wire !== screen) {
          ctx.fail("FAIL check 294", source, "typed", got.typed, "wire", got.wire, "want", screen);
        }
        const parts = powerParts(screen);
        if (parts) {
          const seen = partsOf(source);
          if (seen.app !== parts || seen.wire !== parts) ctx.fail("FAIL check 294 parts", source, seen.app, seen.wire, "want", parts);
        }
        // Keys print the Annex G screen or refuse. A loaded word of a signed zero is not offered.
        const keyRoutes = ["keys", "keys-wire", "keys-sqr", "keys-sqr-wire"];
        for (const route of keyRoutes) {
          const value = got[route];
          if (value !== undefined && value !== screen && value !== R) ctx.fail("FAIL check 294", source, route, value, "want", screen, "or", R);
        }
        // A word of +0 or of 1 reads the right value. A word of −0 or of −0i would not, so none is offered.
        const wordOk = screen === "0" || screen === "1" ? [screen, NW, R] : [NW, R];
        for (const route of ["loaded", "loaded-wire", "fresh", "fresh-session"]) {
          const value = got[route];
          if (value !== undefined && !wordOk.includes(value)) ctx.fail("FAIL check 294 word", source, route, value, "want", wordOk.join(" | "));
        }
        if (named.has(source) && (got.typed !== "−0" || got.wire !== "−0")) ctx.fail("FAIL check 294 named square", source, got.typed, got.wire);
      }
      for (const n of negative) {
        const source = `(${base})^${n}`;
        let got: Record<string, string>;
        try {
          got = routesOf(source, pw(build, String(n)));
        } catch (err) {
          ctx.fail("FAIL check 294 threw", source, String(err));
          continue;
        }
        expectRoutes(ctx, 294, source, got, [R, NW]);
        for (const value of Object.values(got)) {
          if (value.includes("∞")) ctx.fail("FAIL check 294 infinity", source, value);
        }
      }
    }
  },
};

const check295: CheckModule = {
  id: 295,
  weight: 1600,
  run(ctx) {
    for (const [source, build] of spellings) {
      let got: Record<string, string>;
      try {
        got = routesOf(source, build);
      } catch (err) {
        ctx.fail("FAIL check 295 threw", source, String(err));
        continue;
      }
      if (got.typed !== "0 − 0i" || got.wire !== "0 − 0i") ctx.fail("FAIL check 295", source, got.typed, got.wire, "want 0 − 0i");
      const parts = partsOf(source);
      if (parts.app !== "0/−0" || parts.wire !== "0/−0") ctx.fail("FAIL check 295 parts", source, parts.app, parts.wire, "want 0/−0");
      for (const [route, value] of Object.entries(got)) {
        if (value === "−0") ctx.fail("FAIL check 295 printed −0 for an imaginary zero", source, route);
        if ((route === "keys" || route === "keys-wire") && value !== "0 − 0i" && value !== R) {
          ctx.fail("FAIL check 295", source, route, value, "want 0 − 0i or refused");
        }
        if ((route === "loaded" || route === "loaded-wire" || route === "fresh" || route === "fresh-session") && value !== NW && value !== R) {
          ctx.fail("FAIL check 295 word", source, route, value);
        }
      }
    }
    // (−(i·0))^3 is I(+0): screen 0, never the real −0.
    const cube = "(-(i*0))^3";
    let got: Record<string, string>;
    try {
      got = routesOf(cube, pw(U("minus", iZero), "3"));
    } catch (err) {
      ctx.fail("FAIL check 295 threw", cube, String(err));
      return;
    }
    expectRoutes(ctx, 295, cube, got, ["0", R, NW]);
    for (const [route, value] of Object.entries(got)) {
      if (value === "−0") ctx.fail("FAIL check 295 cube printed −0", route);
    }
  },
};

type Kind = "I+" | "I-" | "R-" | "R+" | "one";

function kindOf(sign: Sign, n: number): Kind {
  if (n === 0) return "one";
  const m = ((n % 4) + 4) % 4;
  if (m === 1) return sign === "+0" ? "I+" : "I-";
  if (m === 2) return "R-";
  if (m === 3) return sign === "+0" ? "I-" : "I+";
  return "R+";
}

/** Screens a consumer of a typed zero may print. A refusal is always allowed. */
function consumerAllowed(kind: Kind, op: "mul" | "div" | "over" | "ln" | "sqrt"): string[] {
  const any = [R, NW];
  if (kind === "one") {
    const ordinary: Record<typeof op, string[]> = {
      mul: ["2", "2 − 0i"],
      div: ["1", "1 + 0i"],
      over: ["−1", "−1 + 0i"],
      ln: ["0"],
      sqrt: ["1"],
    };
    return [...ordinary[op], ...any];
  }
  if (op === "mul") {
    if (kind === "I+") return ["0", ...any];
    if (kind === "I-") return ["−0", "−0 − 0i", ...any];
    if (kind === "R-") return ["−0", "−0 + 0i", ...any];
    return ["0", "0 − 0i", ...any];
  }
  if (op === "div") return ["0", "0 − 0i", "0 + 0i", ...any];
  // (−1 + 0i) / R(+0) is −∞. Division by a typed −0 or by an imaginary zero refuses rather than print ∞.
  if (op === "over") return kind === "R+" ? ["−∞", "−∞ + 0i", ...any] : any;
  if (op === "ln") {
    if (kind === "R-") return ["−∞ + 3.14159265359i", ...any];
    if (kind === "I-") return ["−∞", "−∞ − 0i", ...any];
    return ["−∞", "−∞ + 0i", "−∞ − 0i", ...any];
  }
  if (kind === "R-") return ["−0", ...any];
  if (kind === "I-") return ["0 − 0i", ...any];
  return ["0", ...any];
}

const check296: CheckModule = {
  id: 296,
  weight: 6500,
  run(ctx) {
    const guard: Array<[string, Build, readonly string[]]> = [
      ["-((i-i)*(2-0*i))", U("minus", B("mul", imZero, cx("sub", "2"))), ["−0", R, NW]],
      ["-(((i-i)/(2+0*i))^2)", U("minus", pw(B("div", imZero, cx("add", "2")), "2")), ["−0", R, NW]],
      ["-(i*((i-i)^3))", U("minus", B("mul", P("i"), pw(imZero, "3"))), ["−0", R, NW]],
      ["((2-0*i)*((i-i)^6))^3", pw(B("mul", cx("sub", "2"), pw(imZero, "6")), "3"), ["0", R, NW]],
      ["(((i-i)^2)/(1+0*i))^7", pw(B("div", pw(imZero, "2"), cx("add", "1")), "7"), ["0", R, NW]],
      ["(((i*0)^6)*(i-i))^3", pw(B("mul", pw(iZero, "6"), imZero), "3"), ["0", R, NW]],
      ["((-1+0*i)/((0*i)^2))", B("div", cx("add", "-1"), pw(z0, "2")), [R, NW]],
      ["((2-0*i)/((i*0)^2))", B("div", cx("sub", "2"), pw(iZero, "2")), [R, NW]],
      ["(((-2-0*i)/((0*i)^2))^7)", pw(B("div", cx("sub", "-2"), pw(z0, "2")), "7"), [R, NW]],
      ["ln((-1+0*i)/((0*i)^2))", U("ln", B("div", cx("add", "-1"), pw(z0, "2"))), [R, NW]],
      ["sqrt((3-0*i)/((i*0)^2))", U("sqrt", B("div", cx("sub", "3"), pw(iZero, "2"))), [R, NW]],
      ["ln((2+0*i)/((0/i)^2))", U("ln", B("div", cx("add", "2"), pw(overI, "2"))), [R, NW]],
      ["ln(i/((i*0)^2))", U("ln", B("div", P("i"), pw(iZero, "2"))), [R, NW]],
      ["((1-0*i)/((i*0)^2))^2", pw(B("div", cx("sub", "1"), pw(iZero, "2")), "2"), [R, NW]],
      ["-((1-0*i)/((-(0*i))^2))", U("minus", B("div", cx("sub", "1"), pw(U("minus", z0), "2"))), [R, NW]],
      ["sqrt(((0*i)^2)/(1+0*i))", U("sqrt", B("div", pw(z0, "2"), cx("add", "1"))), [R, NW]],
      ["sqrt(((i*0)^6)*(2-0*i))", U("sqrt", B("mul", pw(iZero, "6"), cx("sub", "2"))), [R, NW]],
      ["(((0-0*i)*((0*i)^2))^4)", pw(B("mul", B("sub", P("0"), z0), pw(z0, "2")), "4"), [R, NW]],
      ["(((i*0)^2)*(3-0*i))*i", B("mul", B("mul", pw(iZero, "2"), cx("sub", "3")), P("i")), [R, NW]],
      ["((0*i)^2)/(1+0*i)", B("div", pw(z0, "2"), cx("add", "1")), ["0", R, NW]],
      ["((0*i)^2)*5", B("mul", pw(z0, "2"), P("5")), ["−0", R, NW]],
      ["((0*i)^2)*(-1)", B("mul", pw(z0, "2"), P("-1")), ["0", R, NW]],
      ["-((0*i)^2)", U("minus", pw(z0, "2")), ["0", R, NW]],
      ["(0*i)^2-0", B("sub", pw(z0, "2"), P("0")), ["−0", R, NW]],
      ["(0*i)^2+0", B("add", pw(z0, "2"), P("0")), ["0", R, NW]],
      ["(0+0*i)^2", pw(B("add", P("0"), z0), "2"), ["0", R, NW]],
      ["(i*0-0)^4", pw(B("sub", iZero, P("0")), "4"), ["0 − 0i", R, NW]],
      ["(0*i)^2.0", pw(z0, "2.0"), [R, NW]],
      ["(0*i)^(4/2)", pw(z0, "4/2"), [R, NW]],
    ];
    for (const [source, build, allowed] of guard) {
      let got: Record<string, string>;
      try {
        got = routesOf(source, build);
      } catch (err) {
        ctx.fail("FAIL check 296 threw", source, String(err));
        continue;
      }
      expectRoutes(ctx, 296, source, got, allowed);
      if (source === "((0*i)^2)*5" && (got.typed !== "−0" || got.wire !== "−0")) ctx.fail("FAIL check 296", source, got.typed, got.wire);
      if (source === "((0*i)^2)*(-1)" && (got.typed !== "0" || got.wire !== "0")) ctx.fail("FAIL check 296", source, got.typed, got.wire);
      if (source === "-((0*i)^2)" && (got.typed !== "0" || got.wire !== "0")) ctx.fail("FAIL check 296", source, got.typed, got.wire);
      if (source === "(0+0*i)^2" && (got.typed !== "0" || got.wire !== "0")) ctx.fail("FAIL check 296", source, got.typed, got.wire);
      if (source === "1/(0*i)^2") {
        /* filled below */
      }
      for (const value of Object.values(got)) {
        if (source === "(i*0-0)^4" && value === "−0") ctx.fail("FAIL check 296 fourth power printed −0");
        if ((source === "(0*i)^2.0" || source === "(0*i)^(4/2)") && value !== R && value !== NW) ctx.fail("FAIL check 296", source, value);
      }
    }
    // 1/(0*i)^2 is −∞. Loaded and fresh refuse and never print ∞.
    {
      const source = "1/(0*i)^2";
      let got: Record<string, string>;
      try {
        got = routesOf(source, B("div", P("1"), pw(z0, "2")));
      } catch (err) {
        ctx.fail("FAIL check 296 threw", source, String(err));
        got = {};
      }
      for (const [route, value] of Object.entries(got)) {
        const loaded = route === "loaded" || route === "loaded-wire" || route === "fresh" || route === "fresh-session";
        const allowed = loaded ? [R, NW] : ["−∞", R, NW];
        if (!allowed.includes(value) || value === "∞") ctx.fail("FAIL check 296", source, route, value, "want", allowed.join(" | "));
      }
    }
    // INV-T: a consumer of a typed zero is the lattice value or a refusal, on every route.
    const roots: Array<[string, Kind, Build]> = [];
    for (const [base, sign, build] of bases) {
      for (const n of [0, 1, 2, 3, 4, 5, 6, 8]) roots.push([`(${base})^${n}`, kindOf(sign, n), pw(build, String(n))]);
    }
    for (const [source, build] of spellings) roots.push([source, "I-", build]);
    const cPos = cx("sub", "2");
    const one = cx("add", "1");
    const negOne = cx("add", "-1");
    for (const [source, kind, build] of roots) {
      const consumers: Array<["mul" | "div" | "over" | "ln" | "sqrt", string, Build]> = [
        ["mul", `(${source})*(2-0*i)`, B("mul", build, cPos)],
        ["div", `(${source})/(1+0*i)`, B("div", build, one)],
        ["over", `(-1+0*i)/(${source})`, B("div", negOne, build)],
        ["ln", `ln(${source})`, U("ln", build)],
        ["sqrt", `sqrt(${source})`, U("sqrt", build)],
      ];
      for (const [op, label, keys] of consumers) {
        let got: Record<string, string>;
        try {
          got = routesOf(label, keys);
        } catch (err) {
          ctx.fail("FAIL check 296 threw", label, String(err));
          continue;
        }
        const allowed = consumerAllowed(kind, op);
        expectRoutes(ctx, 296, label, got, allowed);
        for (const value of Object.values(got)) {
          if (value === "∞") ctx.fail("FAIL check 296 unsigned infinity", label);
        }
      }
    }
  },
};

const checkModule: CheckModule[] = [check294, check295, check296];
export default checkModule;
