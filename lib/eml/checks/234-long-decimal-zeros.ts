import { ballExactReport } from "../ball-report";
import { decadeOf, exactDecimalOf } from "../facts";
import { formatC } from "../format";
import { EmlError, evaluate } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import { shown } from "./_shown";
import type { CheckModule } from "./_types";

/**
 * A fraction longer than 40 digits threw "Cannot read the number". A run of
 * 300 zeros is 0, and 1 followed by 300 zeros is 1. A 1 in the 300th place is
 * the same number as 1e-300. More than 40 significant digits names the limit.
 *
 * The rows below pin the gaps around that: other lengths, the 40/41 digit
 * cut, a 1 after a run of zeros, leading zeros, a trailing-zero 1.5, a negative
 * tiny (not −0), cancellation, ln and reciprocal, the 10^6 scale cap, and a
 * scale past 1,000. Nonzero magnitudes are the 2,500-digit mpmath values.
 * A negative real sits on Annex G's upper bank (ln|z| + iπ), which is also
 * what mpmath's log returns. −0 is Annex G; mpmath has no signed zero.
 */
const zeros = (n: number) => "0".repeat(n);
const TOO_LONG = "That integer is too long to build from 1.";
const TOO_WIDE = "That exponent is too large to build.";

type Read = {
  screen: string;
  wire: string;
  float: string;
  decimal: { n: string; s: number } | null;
  decade: number | undefined;
};

/** An exact decimal, or none when the scale is past the exact-decimal cap. */
type Fact = { n: string; s: number; decade?: number } | { n: null; decade: number };

function read(source: string): Read {
  const node = compileExpression(source, {});
  const screen = shown(ballExactReport(node, {}, { maxNodes: 80_000 }));
  const packed = packCircuit(node);
  const wire = shown(reportUnpacked(packed.tokens, packed.root, 80_000).report);
  const decimal = exactDecimalOf(node);
  return {
    screen,
    wire,
    float: formatC(evaluate(node)),
    decimal: decimal ? { n: decimal.n.toString(), s: decimal.s } : null,
    decade: decadeOf(node),
  };
}

function factOk(got: Read, fact: Fact): boolean {
  if (fact.n === null) return got.decimal === null && got.decade === fact.decade;
  if (!got.decimal || got.decimal.n !== fact.n || got.decimal.s !== fact.s) return false;
  return fact.decade === undefined || got.decade === fact.decade;
}

const checkModule: CheckModule = {
  id: 234,
  weight: 4297,
  run(ctx) {
    const label = (source: string) => `${source.slice(0, 16)} len ${source.length}`;

    // `floatToo` is false when float64 cannot hold the value (it prints 0, 1,
    // an approximation mark, or a rounding dust imaginary). The certificate is
    // the screen and the wire.
    const expect = (source: string, want: string, fact?: Fact, floatToo = true) => {
      let got: Read;
      try {
        got = read(source);
      } catch (err) {
        ctx.fail(
          "FAIL check 234 threw",
          label(source),
          err instanceof Error ? `${err.name}: ${err.message.slice(0, 80)}` : err,
        );
        return;
      }
      const textOk = got.screen === want && got.wire === want && (!floatToo || got.float === want);
      if (!textOk || (fact && !factOk(got, fact))) {
        ctx.fail("FAIL check 234", label(source), got, "want", want, fact ?? "");
      }
    };

    const expectThrow = (source: string, message: string) => {
      try {
        compileExpression(source, {});
        ctx.fail("FAIL check 234 accepted", label(source));
      } catch (err) {
        if (!(err instanceof EmlError) || err.message !== message) {
          ctx.fail("FAIL check 234 throw", label(source), err instanceof Error ? `${err.name}: ${err.message}` : err);
        }
      }
    };

    expect("0." + zeros(300), "0");
    expect("." + zeros(300), "0");
    expect("1." + zeros(300), "1");
    expect("-0." + zeros(300), "−0");

    // Neighbor, not the filed all-zero literal: one significant digit past the old cap.
    const neighbor = read("0." + zeros(299) + "1");
    const exponent = read("1e-300");
    const same =
      neighbor.screen === "1×10^−300" &&
      neighbor.screen === exponent.screen &&
      neighbor.wire === exponent.wire &&
      neighbor.float === exponent.float;
    if (!same) ctx.fail("FAIL check 234 neighbor", neighbor, "want", exponent);

    expectThrow("0." + "1".repeat(41), TOO_LONG);

    // Other zero-run lengths, including just past the old 40-digit fraction cap.
    // 42 and 1,001 are the unfiled neighbors of 41 and 1,000.
    expect("0." + zeros(40), "0", { n: "0", s: 0 });
    expect("0." + zeros(41), "0", { n: "0", s: 0 });
    expect("0." + zeros(42), "0", { n: "0", s: 0 });
    expect("0." + zeros(100), "0", { n: "0", s: 0 });
    expect("0." + zeros(1000), "0", { n: "0", s: 0 });
    expect("0." + zeros(1001), "0", { n: "0", s: 0 });

    // 40 significant digits are built; 41 and the neighbor 42 are named refusals.
    // The screen rounds to twelve places. The decimal fact is the whole number:
    // twelve places cannot tell 40 ones from 39.
    expect("0." + "1".repeat(40), "0." + "1".repeat(12), { n: "1".repeat(40), s: 40 });
    expectThrow("0." + "1".repeat(42), TOO_LONG);

    // 1.000…0001 with trailing zeros, so the fraction is past 40 digits and the
    // significand is exactly 40. One more significant digit is refused. The
    // neighbor ends in 2.
    const sig = "1" + zeros(38) + "1";
    expect("1." + zeros(38) + "1" + zeros(10), "1." + zeros(38) + "1", { n: sig, s: 39 }, false);
    expect(
      "1." + zeros(38) + "2" + zeros(10),
      "1." + zeros(38) + "2",
      { n: "1" + zeros(38) + "2", s: 39 },
      false,
    );
    expectThrow("1." + zeros(39) + "1" + zeros(10), TOO_LONG);

    // Leading zeros are not digits. The neighbor is a tiny, and a leading-zero
    // −0 stays negative (Annex G).
    expect("0001." + zeros(50), "1", { n: "1", s: 0 });
    expect("000." + zeros(50) + "1", "1×10^−51", { n: "1", s: 51, decade: -51 });
    expect("-000." + zeros(50), "−0");

    // Trailing zeros after a significant fraction. The neighbor is 2.5.
    expect("1.5" + zeros(300), "1.5", { n: "15", s: 1 });
    expect("2.5" + zeros(41), "2.5", { n: "25", s: 1 });

    // −0.000…1 is a negative tiny, not −0. Float64 prints an approximation.
    expect("-0." + zeros(299) + "1", "−1×10^−300", { n: "-1", s: 300 }, false);
    expect("-0." + zeros(41) + "1", "−1×10^−42", { n: "-1", s: 42 }, false);

    // (1 + tiny) − 1 is the tiny, not a float cancellation to 0.
    expect("(1+(0." + zeros(299) + "1))-1", "1×10^−300", { n: "1", s: 300, decade: -300 });
    expect("(1+(0." + zeros(41) + "1))-1", "1×10^−42", { n: "1", s: 42, decade: -42 });

    // ln(1+10^−42) = 10^−42 − ½·10^−84 + …, so the screen's 1×10^−42 is the
    // 2,500-digit value. ln(1−10^−42) is the neighbor, on the other side of 1.
    // Float64 underflows both to 0.
    expect("ln(1+(0." + zeros(41) + "1))", "1×10^−42", undefined, false);
    expect("ln(1-(0." + zeros(41) + "1))", "−1×10^−42", undefined, false);

    expect("1/(0." + zeros(299) + "1)", "1×10^300", { n: "1" + zeros(300), s: 0 });
    expect("1/(0." + zeros(41) + "1)", "1×10^42", { n: "1" + zeros(42), s: 0 });

    // ln(−1−tiny) is ln|z| + iπ. The neighbor approaches −1 from above, so the
    // real part changes sign and the imaginary part stays +π.
    expect("ln(-1-(0." + zeros(41) + "1))", "1×10^−42 + 3.14159265359i", undefined, false);
    expect("ln(-1+(0." + zeros(41) + "1))", "−1×10^−42 + 3.14159265359i", undefined, false);

    // Scale 1,000 still records an exact decimal. 1,001 is past that cap: the
    // value is still certified, with a decade and no decimal fact. 1,002 is
    // the neighbor.
    expect("0." + zeros(999) + "1", "1×10^−1000", { n: "1", s: 1000, decade: -1000 }, false);
    expect("0." + zeros(1000) + "1", "1×10^−1001", { n: null, decade: -1001 }, false);
    expect("0." + zeros(1001) + "1", "1×10^−1002", { n: null, decade: -1002 }, false);

    // The scale cap is 10^6. One place further is refused by name. The largest
    // accepted scale is the neighbor.
    expect("0." + zeros(999_999) + "1", "1×10^−1000000", { n: null, decade: -1000000 }, false);
    expectThrow("0." + zeros(1_000_000) + "1", TOO_WIDE);
  },
};

export default checkModule;
