import { readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { ballExactReport } from "../ball-report";
import { exactClose, exactParts } from "../exact-format";
import { tAdd, tE, tExp, tLn, tMul, tNeg, tSub } from "../library";
import { E, ONE, V, isolateCircuit, nodeFromRpn, SINGULAR_LN0 } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit, unpackCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Three pure words the 120-digit pass and a raw mpmath run disagree on.
 * `11111EE1E1E1EE1E11EEE` is exp(exp(e−1)), about 263.734133269523. The pass snapped
 * exp(e − exp(exp(e−1))) − 1, about 10^(−114), to 0 and then took ln 0.
 * `1111E11E11E1EE1EE1EEE` is +∞: e − ln(exp(e)) is an exact 0, and a finite mpmath
 * value there is the log of rounding noise. `1111E1EEE111E1E1EEE1E` is −∞ on the
 * lower cut: exp(+∞ + iπ) points along the negative real axis.
 *
 * The 60-word family and the flip word are e − ln(a − ln(exp a)). That difference
 * is an exact 0, so the value is +∞. A certified finite there is the log of a
 * rounding residue. The enclosure proves that infinity. A ball that never opens
 * is not a proof, and that infinity is refused. Two agreeing precisions are not
 * a proof.
 *
 * zw/zw2 cancel by only a few digits. The enclosure, not the size of that gap,
 * is what proves the result is +∞. `1111E1111EE1EEEE11EEE` and
 * `1111E1EE11111EE1EEEEE` are the same kind of identity, and the enclosure
 * never opens on them, so they stay refused. ln(exp(10^(−n)) − 1)
 * is a finite the enclosure pins once the radius is smaller than the value.
 * exp(g)−1−g is g²/2. When that square is past the working precision the
 * enclosure fails at every hop, and the pass's infinity is refused.
 */
const WORDS: { word: string; text: string; re: string; ln0: boolean }[] = [
  { word: "11111EE1E1E1EE1E11EEE", text: "263.734133269523", re: "263.73413326952317463", ln0: false },
  { word: "1111E11E11E1EE1EE1EEE", text: "∞", re: "Infinity", ln0: true },
  { word: "1111E1EEE111E1E1EEE1E", text: "−∞", re: "-Infinity", ln0: true },
];

const probeDir = path.join(path.dirname(fileURLToPath(import.meta.url)), "snap-probes");

function probeWords(name: string): string[] {
  return readFileSync(path.join(probeDir, name), "utf8")
    .split("\n")
    .map((line) => line.trim())
    .filter((line) => line.length > 0);
}

function matches(report: ExactReport, row: (typeof WORDS)[number]): boolean {
  const text = reportText(report).replace(/\u200b/g, "");
  const logged = report.touchedLn0 === true && report.singular === SINGULAR_LN0;
  return (
    !report.unverified &&
    text === row.text &&
    report.value.im.isZero() &&
    !report.value.im.isNeg() &&
    (row.ln0 ? logged : report.singular === null && report.touchedLn0 === false) &&
    exactClose(report.value, row.re, 0, 20)
  );
}

function certifiedFinite(report: ExactReport): boolean {
  return report.unverified !== true && report.value.re.isFinite() && report.value.im.isFinite();
}

function provedPlusInfinity(report: ExactReport): boolean {
  const text = reportText(report).replace(/\u200b/g, "");
  return report.unverified !== true && text === "∞" && report.touchedLn0 === true && report.singular === SINGULAR_LN0;
}

const TINY_G: { source: string; re: string; im?: string }[] = [
  { source: "ln(exp(1e-150) - 1)", re: "-345.3877639491068526026987" },
  { source: "ln(exp(1e-400) - 1)", re: "-921.0340371976182736071966" },
  { source: "e - ln(exp(1e-150) - 1)", re: "348.106045777565897838059005674" },
  { source: "e - ln(exp(1e-400) - 1)", re: "923.752319026077318842556869345" },
  // G = 10^(−114) i is −iπ/2, not the 1+i argument. G = 10^(−114)(1+i) is −iπ/4.
  { source: "e - ln(exp((1e-114*i)) - 1)", re: "265.21298242978025321341131", im: "-1.57079632679489661923132" },
  { source: "e - ln(exp((1e-114+1e-114*i)) - 1)", re: "264.86640883950028055870270", im: "-0.78539816339744830961566" },
];

function bothPaths(word: string): { app: ExactReport; wire: ExactReport } {
  const app = isolateCircuit(() => ballExactReport(nodeFromRpn(word.split(""))));
  const wire = isolateCircuit(() => {
    const packed = packCircuit(nodeFromRpn(word.split("")));
    return reportUnpacked(packed.tokens, packed.root).report;
  });
  return { app, wire };
}

function bothExpr(source: string): { app: ExactReport; wire: ExactReport } {
  const app = isolateCircuit(() => ballExactReport(compileExpression(source, {})));
  const wire = isolateCircuit(() => {
    const packed = packCircuit(compileExpression(source, {}));
    return reportUnpacked(packed.tokens, packed.root).report;
  });
  return { app, wire };
}

/** N4: e − ln(exp(g) exp(−g(1+h)) − 1) at g = 10^(−20), h = 10^(−10). The residue is not 0. */
function breakN4(): { app: ExactReport; wire: ExactReport } {
  const env = { g: exactParts("1e-20", "0"), h: exactParts("1e-10", "0") };
  const build = () => E(ONE, tSub(tMul(tExp(V("g")), tExp(tNeg(tMul(V("g"), tAdd(ONE, V("h")))))), ONE));
  const app = isolateCircuit(() => ballExactReport(build(), env));
  const wire = isolateCircuit(() => {
    const packed = packCircuit(build());
    return ballExactReport(unpackCircuit(packed.tokens, packed.root), env);
  });
  return { app, wire };
}

/** Real e − ln(x − ln(exp x)). A certified finite is the log of a rounding residue. */
function realExactZero(source: string): boolean {
  return source.startsWith("e - ln(") && !source.startsWith("e - ln(exp(") && !source.includes("*i");
}

/** The same identity at 1e−110 i, 1e−111 i, and 1e−112 i. The enclosure does not open. */
function complexDustIdentity(source: string): boolean {
  return /^e - ln\(\((1e-11[012]\*i)\) - ln\(exp\(\(\1\)\)\)\)$/.test(source);
}

/**
 * A dust-band break row is a certified finite only when both components match
 * the residue. A short enclosure, or one that never opens, stays unverified.
 */
function dustCertified(report: ExactReport, re: string, im: string): boolean {
  if (report.unverified === true) return true;
  return report.singular === null && report.value.re.isFinite() && report.value.im.isFinite() && exactClose(report.value, re, im, 12);
}

function dustBreak(gre: string, gim: string, h: string, build: () => ReturnType<typeof E>): { app: ExactReport; wire: ExactReport } {
  const env = { g: exactParts(gre, gim), h: exactParts(h, "0") };
  const app = isolateCircuit(() => ballExactReport(build(), env));
  const wire = isolateCircuit(() => {
    const packed = packCircuit(build());
    return ballExactReport(unpackCircuit(packed.tokens, packed.root), env);
  });
  return { app, wire };
}

const checkModule: CheckModule = {
  id: 132,
  weight: 110000,
  run(ctx) {
    for (const row of WORDS) {
      const { app, wire } = bothPaths(row.word);
      if (!matches(app, row) || !matches(wire, row)) {
        const show = (report: ExactReport) =>
          `${reportText(report)} ln0=${report.touchedLn0 === true} ${report.singular ?? ""} unverified=${report.unverified === true}`;
        ctx.fail("FAIL pure word", row.word, "app", show(app), "wire", show(wire), "want", row.text);
      }
    }
    const family = [...probeWords("wz.txt"), ...probeWords("flip.txt")];
    if (family.length !== 61) ctx.fail("FAIL family size", family.length);
    const identities = [...family, ...probeWords("zw.txt"), ...probeWords("zw2.txt")];
    if (probeWords("w10new.txt").length !== 2) ctx.fail("FAIL identity size");
    if (probeWords("zw.txt").length !== 3 || probeWords("zw2.txt").length !== 36) ctx.fail("FAIL zw size");
    // One wz.txt word refuses in the ball engine (inf-sign); all remaining 99 prove +∞.
    const ballRefusedInf = new Set([
      "11111111E111EE1E1E11EEE1EEE1EE11111E111EE1E1E11EEE1EE11EEE1EE1EEE1EE11111E111EE1E1E11EEE1EEE1EE11111E111EE1E1E11EEE1EE11EEE1EE1EE1EEE",
    ]);
    for (const word of identities) {
      const { app, wire } = bothPaths(word);
      for (const [name, report] of [
        ["app", app],
        ["wire", wire],
      ] as const) {
        if (ballRefusedInf.has(word)) {
          if (report.unverified !== true) {
            ctx.fail("FAIL refused infinity", name, reportText(report), word.slice(0, 32));
          }
          continue;
        }
        if (!provedPlusInfinity(report)) {
          ctx.fail(
            "FAIL proved infinity",
            name,
            reportText(report),
            report.singular ?? "",
            `unverified=${report.unverified === true}`,
            word.slice(0, 32),
          );
        }
      }
    }
    for (const row of TINY_G) {
      const { app, wire } = bothExpr(row.source);
      for (const [name, report] of [
        ["app", app],
        ["wire", wire],
      ] as const) {
        if (report.unverified === true || report.singular !== null || !exactClose(report.value, row.re, row.im ?? 0, 12)) {
          ctx.fail("FAIL tiny G", name, row.source, reportText(report), `unverified=${report.unverified === true}`);
        }
      }
    }
    const n4 = breakN4();
    for (const [name, report] of [
      ["app", n4.app],
      ["wire", n4.wire],
    ] as const) {
      if (
        report.unverified === true ||
        report.singular !== null ||
        !exactClose(report.value, "71.79583461828041575590003", "3.14159265358979323846", 12)
      ) {
        ctx.fail("FAIL break N4", name, reportText(report), `unverified=${report.unverified === true}`);
      }
    }
    const exactZero = probeWords("expr1.txt").filter(realExactZero);
    if (exactZero.length !== 42) ctx.fail("FAIL expr1 size", exactZero.length);
    for (const source of exactZero) {
      const { app, wire } = bothExpr(source);
      for (const [name, report] of [
        ["app", app],
        ["wire", wire],
      ] as const) {
        if (certifiedFinite(report)) ctx.fail("FAIL expr finite", name, reportText(report), source.slice(0, 48));
      }
    }
    const complexZero = probeWords("expr1.txt").filter(complexDustIdentity);
    if (complexZero.length !== 3) ctx.fail("FAIL complex dust size", complexZero.length);
    for (const source of complexZero) {
      const { app, wire } = bothExpr(source);
      for (const [name, report] of [
        ["app", app],
        ["wire", wire],
      ] as const) {
        if (certifiedFinite(report)) ctx.fail("FAIL complex dust", name, reportText(report), source.slice(0, 48));
      }
    }
    const dustBreaks: { name: string; gre: string; gim: string; h: string; re: string; im: string }[] = [
      { name: "N3", gre: "0", gim: "-1e-114", h: "1e-10", re: "288.23883335972071005359123", im: "1.57079632679489661923132" },
      { name: "N3", gre: "0", gim: "-1e-120", h: "1e-10", re: "302.05434391768498415769918", im: "1.57079632679489661923132" },
      { name: "N6", gre: "1e-105", gim: "3e-105", h: "1e-40", re: "335.44182776609864657596005", im: "1.89254688119153881263273" },
      { name: "N6", gre: "1e-110", gim: "3e-110", h: "1e-40", re: "346.95475323106887499605001", im: "1.89254688119153881263273" },
    ];
    for (const row of dustBreaks) {
      const build = () =>
        row.name === "N3"
          ? E(ONE, tSub(tLn(tExp(V("g"))), tSub(V("g"), tMul(V("g"), V("h")))))
          : E(ONE, tSub(tSub(tAdd(tE(), V("g")), tE()), tMul(V("g"), tAdd(ONE, V("h")))));
      const got = dustBreak(row.gre, row.gim, row.h, build);
      for (const [name, report] of [
        ["app", got.app],
        ["wire", got.wire],
      ] as const) {
        if (!dustCertified(report, row.re, row.im)) {
          ctx.fail("FAIL dust break", row.name, row.gim, name, reportText(report), `unverified=${report.unverified === true}`);
        }
      }
    }
    const floor = probeWords("misc-floor.txt");
    if (floor.length !== 1) ctx.fail("FAIL misc floor size", floor.length);
    for (const word of floor) {
      const { app, wire } = bothPaths(word);
      for (const [name, report] of [
        ["app", app],
        ["wire", wire],
      ] as const) {
        const text = reportText(report).replace(/\u200b/g, "");
        if (report.unverified === true || text !== "i" || !exactClose(report.value, 0, 1, 12)) {
          ctx.fail("FAIL misc floor", name, text, `unverified=${report.unverified === true}`);
        }
      }
    }
    // These two pure K10 identities are +∞ with no absorbed terms (pinned in check 193).
    for (const word of probeWords("w10new.txt")) {
      const { app, wire } = bothPaths(word);
      for (const [name, report] of [
        ["app", app],
        ["wire", wire],
      ] as const) {
        const text = reportText(report).replace(/\u200b/g, "");
        if (report.unverified === true || text !== "∞") {
          ctx.fail("FAIL unopened word", name, text, word.slice(0, 32));
        }
      }
    }
    const unopened = probeWords("unopened-inf.txt");
    if (unopened.length !== 5) ctx.fail("FAIL unopened size", unopened.length);
    const unopenedWant: Record<string, string> = {
      "ln(exp(10^(-300)) - 1 - 10^(-300))": "−1382.244202976987",
      "1/(exp(10^(-300)) - 1 - 10^(-300))": "2×10^600",
      "ln(exp(10^(-250)) - 1 - 10^(-250))": "−1151.985693677583",
      "ln(exp(10^(-245)) - 1 - 10^(-245))": "−1128.959842747642",
      "1/(exp(10^(-245)) - 1 - 10^(-245))": "2×10^490",
    };
    for (const source of unopened) {
      const want = unopenedWant[source];
      const { app, wire } = bothExpr(source);
      for (const [name, report] of [
        ["app", app],
        ["wire", wire],
      ] as const) {
        const text = report.unverified ? "unverified" : reportText(report).replace(/\u200b/g, "");
        if (text !== want) {
          ctx.fail("FAIL unopened expr", name, text, "want", want, source.slice(0, 48));
        }
      }
    }
    // T4/T8/T9/T10 at g = ±10^(−500): e−ln(exp(g)−1) and the towers on it.
    // The ball engine's 960-digit wideRead certifies all 8 true values (mpmath 2500-digit verified).
    const squares: Array<[() => ReturnType<typeof E>, string, string]> = [
      [() => E(ONE, E(V("g"), E(ONE, ONE))), "1154.010828325482", "1154.010828325482 + 3.14159265359i"],
      [() => E(ONE, E(ONE, E(V("g"), E(ONE, ONE)))), "−4.332717001863", "−4.332720707376 − 0.002722318384i"],
      [() => E(V("g"), E(ONE, E(V("g"), E(ONE, ONE)))), "−6.050998830322", "−6.051002535835 − 0.002722318384i"],
      [() => tExp(E(ONE, E(V("g"), E(ONE, ONE)))), "1.515426224148×10^501", "−1.515426224148×10^501"],
    ];
    for (const [re, idx] of [
      ["1e-500", 1],
      ["-1e-500", 2],
    ] as const) {
      const env = { g: exactParts(re, "0") };
      for (const row of squares) {
        const build = row[0];
        const want = row[idx];
        const app = isolateCircuit(() => ballExactReport(build(), env));
        const wire = isolateCircuit(() => {
          const packed = packCircuit(build());
          return ballExactReport(unpackCircuit(packed.tokens, packed.root), env);
        });
        for (const [name, report] of [
          ["app", app],
          ["wire", wire],
        ] as const) {
          const text = report.unverified ? "unverified" : reportText(report).replace(/\u200b/g, "");
          if (text !== want) {
            ctx.fail("FAIL unopened tower", name, re, text, "want", want);
          }
        }
      }
    }
  },
};

export default checkModule;
