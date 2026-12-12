import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { nodeFromRpn, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * A power spelling of a tiny number reads as the literal does, and a read the 480-digit
 * walk cannot decide gets one more rung.
 *
 * 10^(−k) with k a proven integer is exactly the decade −k. It used to record that decade
 * only while k + 48 fit in 480 digits, so tan(10^(−5000)) said "0 to 476 digits" and
 * exp(10^(−1000)) − 1, sin(10^(−478)) and exp(3.5·10^(−479)) − 1 were refused, where the
 * literal spelling 1e-5000 gave the value. The decade and the exact decimal are recorded at any k, so
 * the shortcuts and their remainders apply to it as they do to 1e-k.
 *
 * (exp(1200) + 1) − exp(1200) needs 534 digits, past the 480-digit rung. A walk that cannot
 * decide at 480 is run once at 960 (ball-report.ts wideRead), with the same rule.
 *
 * Every value below was read against 2,500-digit mpmath. The rows after them are the ones that stay refused.
 */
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

const typed = (source: string) => routes(compileSubmission(source, "2", "3", "4").node);

/** The word alone, with none of the builders' notes: what a link or a pasted word opens. */
function fresh(source: string): { app: string; wire: string } {
  const word = variableRpnFromNode(compileExpression(source, {}), 100_000);
  return word === null ? { app: "no-word", wire: "no-word" } : routes(nodeFromRpn(word.split("")));
}

const checkModule: CheckModule = {
  id: 266,
  weight: 15000,
  run(ctx) {
    const certified: Array<[string, string]> = [
      ["10^(-433)", "1×10^−433"],
      ["10^(-5000)", "1×10^−5000"],
      ["tan(10^(-5000))", "1×10^−5000"],
      ["tanh(10^(-5000))", "1×10^−5000"],
      ["sin(10^(-478))", "1×10^−478"],
      ["sin(10^(-470))", "1×10^−470"],
      ["asinh(10^(-400))", "1×10^−400"],
      ["asinh(10^(-478))", "1×10^−478"],
      ["asinh(1e-479)", "1×10^−479"],
      ["exp(10^(-1000))-1", "1×10^−1000"],
      ["exp(3.5*10^(-479))-1", "3.5×10^−479"],
      ["ln(1-10^(-500))", "−1×10^−500"],
      ["ln(1+10^(-500))", "1×10^−500"],
      ["(1+10^(-500))-1", "1×10^−500"],
      ["(1-10^(-5000))-1", "−1×10^−5000"],
      ["cos(10^(-433))-1", "−5×10^−867"],
      ["sqrt(1+10^(-1000))-1", "5×10^−1001"],
      ["(exp(1200)+1)-exp(1200)", "1"],
      ["(exp(2000)+1)-exp(2000)", "1"],
      ["(exp(1200)+pi)-exp(1200)", "3.14159265359"],
      ["(exp(1200)+i)-exp(1200)", "i"],
      ["sqrt(1+10^(-250))-1-10^(-250)/2", "−1.25×10^−501"],
    ];
    for (const [source, want] of certified) {
      const t = typed(source);
      if (t.app !== want || t.wire !== want) ctx.fail("FAIL check 266", source, "typed", t.app, t.wire, "want", want);
      const f = fresh(source);
      if (f.app !== want || f.wire !== want) ctx.fail("FAIL check 266 word", source, "fresh", f.app, f.wire, "want", want);
    }
    // The literal spelling and the power spelling agree.
    for (const k of [300, 478, 480, 1000, 5000]) {
      for (const fn of ["tan", "sin", "atan", "tanh", "sinh"]) {
        const power = typed(`${fn}(10^(-${k}))`);
        const literal = typed(`${fn}(1e-${k})`);
        if (power.app !== literal.app || power.wire !== literal.app) ctx.fail("FAIL check 266 spelling", `${fn}, k = ${k}`, power.app, power.wire, literal.app);
      }
    }
    // The typed route (builders' notes included) certifies the tail. A bare word does not carry it.
    const tail: Array<[string, string]> = [["tan(10^(-300))-10^(-300)", "3.333333333333×10^−901"]];
    for (const [source, want] of tail) {
      const t = typed(source);
      if (t.app !== want || t.wire !== want) ctx.fail("FAIL check 266 tail", source, t.app, t.wire, "want", want);
    }
    // Still refused: the answer needs more than 960 digits.
    for (const source of ["(exp(5000)+1)-exp(5000)"]) {
      const t = typed(source);
      if (t.app !== "refused" || t.wire !== "refused") ctx.fail("FAIL check 266 refusal", source, t.app, t.wire);
    }
  },
};

export default checkModule;
