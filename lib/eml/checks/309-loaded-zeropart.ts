import { entry } from "../../../components/calculator/entry";
import { readScalar } from "../../../components/keyTables";
import { ballExactReport } from "../ball-report";
import { maskBoundDigits } from "../exact-parts";
import { variableRpnFromNode } from "../export";
import { nodeFromRpn, type Node, V } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import { loadedZeroPartUnits } from "../zero-part";
import type { CheckModule } from "./_types";

/**
 * Loaded sinh(iy) is purely imaginary, loaded cosh(iy) is purely real, and loaded
 * atan(x) at real x is purely real (zero-part.ts).
 *
 * The circuits carry no library notes: sinh and cosh build exp(t)·(1 ∓ exp(−2t))/2
 * (proved by e^{i·(−2θ)} = (e^{iθ})^{−2} and cos²+sin² = 1), and atan builds
 * −i·ln(sqrt(1+ix)/sqrt(1−ix)) (proved by sqrt(conj z) = conj(sqrt z) off (−∞, 0]
 * and clearing |divisor|²·inv = 1 inside |z|² = 1 for ln).
 *
 * Off-axis inputs keep both parts: ±10^(−300) resolves with the derivative's sign,
 * while ±10^(−1000) and ±e^(−2000) stay proved bounds. Zeros stay unsigned or refused,
 * and atan's imaginary cuts/poles stay unchanged.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : maskBoundDigits(reportText(report).replace(/\u200b/g, ""));
}

function routes(node: Node): { app: string; wire: string } {
  const packed = packCircuit(node);
  return {
    app: cert(ballExactReport(node, {}, { maxNodes: 80_000 })),
    wire: cert(reportUnpacked(packed.tokens, packed.root, 80_000).report),
  };
}

function loaded(source: string, x: string): { app: string; wire: string } {
  const word = variableRpnFromNode(compileExpression(source, { x: V("x") }), 100_000);
  if (word === null) return { app: "no-word", wire: "no-word" };
  const item = entry(nodeFromRpn(word.split("")), word, "exact", {}, { x: readScalar(x, "x") });
  return routes(item.target ?? item.node);
}

function fresh(source: string): { app: string; wire: string } {
  const word = variableRpnFromNode(compileExpression(source, {}), 100_000);
  return word === null ? { app: "no-word", wire: "no-word" } : routes(nodeFromRpn(word.split("")));
}

function partState(text: string, part: "re" | "im"): "zero" | "bound" | "refused" | 1 | -1 {
  if (text === "refused" || text === "no-word") return "refused";
  if (part === "re") {
    if (text.startsWith("(|Re|") || text.startsWith("|Re|")) return "bound";
    if (text.startsWith("|Im|")) return "zero";
    const hasSep = text.includes(" + ") || text.includes(" − ");
    if (!hasSep && text.endsWith("i")) return "zero";
    return text.startsWith("−") ? -1 : 1;
  }
  if (text.includes("|Im|")) return "bound";
  if (text.startsWith("|Re|") || text.startsWith("(|Re|")) return "zero";
  if (text.includes(" + ")) return 1;
  if (text.includes(" − ")) return -1;
  if (text.endsWith("i")) return text.startsWith("−") ? -1 : 1;
  return "zero";
}

const SINH_IMAG: Array<[string, string]> = [
  ["i", "0.841470984808i"],
  ["-i", "−0.841470984808i"],
  ["2*i", "0.909297426826i"],
  ["-2*i", "−0.909297426826i"],
  ["0.3*i", "0.295520206661i"],
  ["0.5*i", "0.479425538604i"],
  ["100*i", "−0.50636564111i"],
  ["10^6*i", "−0.349993502171i"],
  ["10^(-5)*i", "0.0000099999999998i"],
  ["pi/2*i", "i"],
  ["3*pi/2*i", "−i"],
  ["pi/3*i", "0.866025403784i"],
  ["(1/3)*i", "0.327194696796i"],
  ["e*i", "0.410781290503i"],
  ["ln(2)*i", "0.638961276314i"],
  ["sqrt(2)*i", "0.987765945993i"],
  ["1.5707963267948966*i", "0.9999999999999999999999999999999998i"],
];

const COSH_IMAG: Array<[string, string]> = [
  ["i", "0.540302305868"],
  ["-i", "0.540302305868"],
  ["2*i", "−0.416146836547"],
  ["-2*i", "−0.416146836547"],
  ["0.3*i", "0.955336489126"],
  ["0.5*i", "0.87758256189"],
  ["100*i", "0.862318872288"],
  ["10^6*i", "0.936752127533"],
  ["10^(-5)*i", "0.9999999999500000000004"],
  ["pi/3*i", "0.5"],
  ["(1/3)*i", "0.944956946315"],
  ["e*i", "−0.911733914787"],
  ["ln(2)*i", "0.769238901364"],
  ["sqrt(2)*i", "0.155943694765"],
  ["1.5707963267948966*i", "1.923132169164×10^−17"],
];

const ATAN_REAL: Array<[string, string]> = [
  ["1", "0.785398163397"],
  ["-1", "−0.785398163397"],
  ["2", "1.107148717794"],
  ["-3", "−1.249045772398"],
  ["0.5", "0.463647609001"],
  ["0.3", "0.291456794478"],
  ["100", "1.560796660108"],
  ["10^6", "1.570795326795"],
  ["10^(-5)", "0.0000099999999997"],
  ["1/3", "0.321750554397"],
  ["pi", "1.262627255679"],
  ["e", "1.218282905017"],
  ["sqrt(2)", "0.955316618125"],
  ["ln(2)", "0.606111934733"],
];

const checkModule: CheckModule = {
  id: 309,
  weight: 35000,
  run(ctx) {
    const u = loadedZeroPartUnits();
    if (!u.sinhImag) ctx.fail("FAIL check 309 unit sinhImag did not prove Re = 0");
    if (u.sinhOff) ctx.fail("FAIL check 309 unit sinhOff falsely proved Re = 0");
    if (!u.coshImag) ctx.fail("FAIL check 309 unit coshImag did not prove Im = 0");
    if (u.coshOff) ctx.fail("FAIL check 309 unit coshOff falsely proved Im = 0");
    if (!u.atanReal) ctx.fail("FAIL check 309 unit atanReal did not prove Re(ln) = 0");
    if (u.atanOff) ctx.fail("FAIL check 309 unit atanOff falsely proved Re(ln) = 0");
    if (u.sqrtOnCut) ctx.fail("FAIL check 309 unit sqrtOnCut paired across (−∞, 0]");
    if (u.divContainsZero) ctx.fail("FAIL check 309 unit divContainsZero cancelled with divisor containing 0");

    for (const [x, want] of SINH_IMAG) {
      const got = loaded("sinh(x)", x);
      if (got.app !== want || got.wire !== want) ctx.fail("FAIL check 309 loaded sinh", x, "got", got.app, got.wire, "want", want);
    }
    for (const [x, want] of COSH_IMAG) {
      const got = loaded("cosh(x)", x);
      if (got.app !== want || got.wire !== want) ctx.fail("FAIL check 309 loaded cosh", x, "got", got.app, got.wire, "want", want);
    }
    for (const [x, want] of ATAN_REAL) {
      const got = loaded("atan(x)", x);
      if (got.app !== want || got.wire !== want) ctx.fail("FAIL check 309 loaded atan", x, "got", got.app, got.wire, "want", want);
    }

    // Fresh unit-quotient logarithms with irrational arguments also prove Re = 0.
    const freshRows: Array<[string, string]> = [
      ["ln((1+i*pi)/(1-i*pi))", "2.525254511358i"],
      ["ln(sqrt(1+2*i)/sqrt(1-2*i))", "1.107148717794i"],
    ];
    for (const [src, want] of freshRows) {
      const got = fresh(src);
      if (got.app !== want || got.wire !== want) ctx.fail("FAIL check 309 fresh", src, "got", got.app, got.wire, "want", want);
    }

    // Zeros, signed zeros, and atan cuts/poles stay unsigned or refused.
    const exactOrRefused: Array<[string, string, string]> = [
      ["sinh(x)", "0", "refused"],
      ["sinh(x)", "-0", "refused"],
      ["cosh(x)", "pi/2*i", "|Re| < 10^−N, |Im| < 10^−N"],
      ["cosh(x)", "3*pi/2*i", "|Re| < 10^−N, |Im| < 10^−N"],
      ["cosh(x)", "0", "1"],
      ["cosh(x)", "pi*i", "−1"],
      ["cosh(x)", "-0", "refused"],
      ["atan(x)", "0", "|Im| < 10^−N"],
      ["atan(x)", "-0", "refused"],
      ["atan(x)", "0.5*i", "0.549306144334i"],
      ["atan(x)", "-0.5*i", "−0.549306144334i"],
      ["atan(x)", "i", "refused"],
      ["atan(x)", "-i", "refused"],
      ["atan(x)", "2*i", "1.570796326795 + 0.549306144334i"],
      ["atan(x)", "-2*i", "refused"],
      ["atan(x)", "2*i+10^(-1000)", "1.570796326795 + 0.549306144334i"],
      ["atan(x)", "2*i-10^(-1000)", "−1.570796326795 + 0.549306144334i"],
    ];
    for (const [src, x, want] of exactOrRefused) {
      const got = loaded(src, x);
      if (got.app !== want || got.wire !== want) ctx.fail("FAIL check 309 special", src, x, "got", got.app, got.wire, "want", want);
    }

    // Off-axis adversarial perturbations: ±10^(−300) resolves with derivative sign,
    // ±10^(−1000) and ±exp(−2000) stay proved bounds and never snap to exact 0.
    const imagPoints: Array<{ y: string; cosSign: 1 | -1; sinSign: 1 | -1 }> = [
      { y: "1", cosSign: 1, sinSign: 1 },
      { y: "2", cosSign: -1, sinSign: 1 },
      { y: "-1", cosSign: 1, sinSign: -1 },
      { y: "0.3", cosSign: 1, sinSign: 1 },
      { y: "100", cosSign: 1, sinSign: -1 },
    ];
    const realOffsets: Array<{ eps: string; resolved: boolean }> = [
      { eps: "10^(-300)", resolved: true },
      { eps: "10^(-1000)", resolved: false },
      { eps: "exp(-2000)", resolved: false },
    ];
    for (const { y, cosSign, sinSign } of imagPoints) {
      for (const { eps, resolved } of realOffsets) {
        for (const side of [1, -1] as const) {
          const field = `${y}*i${side < 0 ? "-" : "+"}${eps}`;
          const sinhGot = loaded("sinh(x)", field);
          const wantSinhRe = (side * cosSign) as 1 | -1;
          for (const [route, text] of [["app", sinhGot.app], ["wire", sinhGot.wire]] as const) {
            const st = partState(text, "re");
            if (st === "zero" || st === "refused") ctx.fail("FAIL check 309 off-axis sinh dropped Re", field, route, text);
            else if (st === "bound") {
              if (resolved) ctx.fail("FAIL check 309 off-axis sinh Re unresolved", field, route, text);
            } else if (st !== wantSinhRe) {
              ctx.fail("FAIL check 309 off-axis sinh Re sign", field, route, text, "want", wantSinhRe);
            }
          }
          const coshGot = loaded("cosh(x)", field);
          const wantCoshIm = (side * sinSign) as 1 | -1;
          for (const [route, text] of [["app", coshGot.app], ["wire", coshGot.wire]] as const) {
            const st = partState(text, "im");
            if (st === "zero" || st === "refused") ctx.fail("FAIL check 309 off-axis cosh dropped Im", field, route, text);
            else if (st === "bound") {
              if (resolved) ctx.fail("FAIL check 309 off-axis cosh Im unresolved", field, route, text);
            } else if (st !== wantCoshIm) {
              ctx.fail("FAIL check 309 off-axis cosh Im sign", field, route, text, "want", wantCoshIm);
            }
          }
        }
      }
    }

    const atanPoints = ["1", "2", "-3", "0.5", "100"];
    const imagOffsets: Array<{ eps: string; resolved: boolean }> = [
      { eps: "10^(-300)*i", resolved: true },
      { eps: "10^(-1000)*i", resolved: false },
      { eps: "i*exp(-2000)", resolved: false },
    ];
    for (const x of atanPoints) {
      for (const { eps, resolved } of imagOffsets) {
        for (const side of [1, -1] as const) {
          const field = `${x}${side < 0 ? "-" : "+"}${eps}`;
          const got = loaded("atan(x)", field);
          for (const [route, text] of [["app", got.app], ["wire", got.wire]] as const) {
            const st = partState(text, "im");
            if (st === "zero" || st === "refused") ctx.fail("FAIL check 309 off-axis atan dropped Im", field, route, text);
            else if (st === "bound") {
              if (resolved) ctx.fail("FAIL check 309 off-axis atan Im unresolved", field, route, text);
            } else if (st !== side) {
              ctx.fail("FAIL check 309 off-axis atan Im sign", field, route, text, "want", side);
            }
          }
        }
      }
    }
  },
};

export default checkModule;
