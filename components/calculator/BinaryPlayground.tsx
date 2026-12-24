import { useMemo, useState } from "react";
import {
  applyBitOpcode,
  balanceBitstring,
  bigintToEmlBinary,
  cycleOrbitAll,
  emlBinaryToBigint,
  emlBinaryToText,
  integerBinaryProgram,
  textToEmlBinary,
} from "@/lib/eml/binary-ops";
import { binaryProgramInfo, binaryToRpn, isValidBinaryProgram } from "@/lib/eml/binary";
import { formatC } from "@/lib/eml/format";
import { evaluateReport, nodeFromRpn } from "@/lib/eml/node";
import { Fold } from "./widgets";
import { LiveHunterSection } from "./LiveHunterSection";

const MAX_WHEEL_BITS = 31;
const MAX_CODEC_GATES = 250;

function parseBitOrHex(raw: string): string | null {
  const s = raw.trim().replace(/[\s_]/g, "");
  if (!s) return null;
  if (/^0x[0-9a-f]+$/i.test(s)) {
    try {
      const v = BigInt(s);
      return v > BigInt(0) ? v.toString(2) : null;
    } catch {
      return null;
    }
  }
  if (/^0b[01]+$/i.test(s)) return s.slice(2);
  if (/^[01]+$/.test(s)) return s;
  return null;
}

function evalPreview(rpn: string): string | null {
  if (rpn.length > 201) return null;
  try {
    const rep = evaluateReport(nodeFromRpn(rpn.split("")));
    if (rep.overflowed) return "overflow";
    return formatC(rep.value);
  } catch {
    return null;
  }
}

function CycleWheelSection({ onLoadProgram }: { onLoadProgram?: (program: string) => void }) {
  const [input, setInput] = useState("0x4e");
  const [offset, setOffset] = useState<number | null>(null);

  const parsed = useMemo(() => {
    const rawBits = parseBitOrHex(input);
    if (!rawBits) return { error: "Enter bits (1001110) or hex (0x4e)." };
    if (rawBits.length > MAX_WHEEL_BITS) {
      return { error: `Wheel shows up to ${MAX_WHEEL_BITS} bits (got ${rawBits.length}).` };
    }
    const balanced = balanceBitstring(rawBits);
    if (balanced.length > MAX_WHEEL_BITS) {
      return { error: `Balanced word needs ${balanced.length} bits (max ${MAX_WHEEL_BITS}).` };
    }
    try {
      const wheel = cycleOrbitAll(balanced);
      return {
        rawBits,
        padded: balanced !== rawBits,
        wheel,
        value: evalPreview(wheel.canonicalRpn),
      };
    } catch (e) {
      return { error: e instanceof Error ? e.message : "Invalid bitstring." };
    }
  }, [input]);

  const activeOffset =
    "wheel" in parsed && parsed.wheel
      ? Math.min(offset ?? 0, parsed.wheel.rotations.length - 1)
      : 0;
  const activeStep = "wheel" in parsed && parsed.wheel ? parsed.wheel.rotations[activeOffset] : null;

  const size = 216;
  const cx = size / 2;
  const cy = size / 2;
  const radius = 76;

  return (
    <div className="ti-bin-section">
      <p className="ti-inspector-note">
        <strong>Raney Cycle-Lemma Wheel</strong> — every balanced (2g+1)-bit ring has{" "}
        <em>exactly one</em> valid rotation.
      </p>
      <div className="ti-manual-actions">
        <input
          type="text"
          className="ti-field ti-bin-input"
          aria-label="Bitstring or hex for Cycle-Lemma wheel"
          value={input}
          onChange={(e) => {
            setInput(e.target.value);
            setOffset(0);
          }}
          placeholder="0x4e or 1001110"
        />
        <button
          type="button"
          className="ti-chip"
          onClick={() => {
            setInput("0x4e");
            setOffset(0);
          }}
        >
          0x4e → 0
        </button>
        <button
          type="button"
          className="ti-chip"
          onClick={() => {
            setInput("0x2e8");
            setOffset(0);
          }}
        >
          0x2e8 → −∞
        </button>
        <button
          type="button"
          className="ti-chip"
          onClick={() => {
            setInput("01011");
            setOffset(0);
          }}
        >
          01011 (K 5)
        </button>
      </div>

      {"error" in parsed ? (
        <p className="ti-inspector-note">{parsed.error}</p>
      ) : (
        <>
          <div className="ti-manual-actions">
            <button
              type="button"
              className="ti-chip"
              onClick={() =>
                setOffset((o) => ((o ?? 0) - 1 + parsed.wheel.rotations.length) % parsed.wheel.rotations.length)
              }
            >
              ↺ Step
            </button>
            <button
              type="button"
              className="ti-chip"
              onClick={() =>
                setOffset((o) => ((o ?? 0) + 1) % parsed.wheel.rotations.length)
              }
            >
              ↻ Step
            </button>
            <button
              type="button"
              className={
                activeOffset === parsed.wheel.canonicalOffset ? "ti-chip ti-chip-active" : "ti-chip"
              }
              onClick={() => setOffset(parsed.wheel.canonicalOffset)}
            >
              Snap to valid cut (+{parsed.wheel.canonicalOffset})
            </button>
            {onLoadProgram ? (
              <button
                type="button"
                className="ti-chip"
                onClick={() => onLoadProgram(parsed.wheel.canonicalRpn)}
              >
                Load {parsed.wheel.canonicalHex ?? "program"}
              </button>
            ) : null}
          </div>

          <figure className="ti-svg-box">
            <figcaption>
              Orbit size {parsed.wheel.rotations.length} ({parsed.wheel.ones} ones, {parsed.wheel.zeros} zeros
              {parsed.padded ? `, auto-balanced from ${parsed.rawBits}` : ""})
            </figcaption>
            <div className="ti-wheel-layout">
              <svg
                viewBox={`0 0 ${size} ${size}`}
                className="ti-svg ti-wheel-svg"
                role="img"
                aria-label={`Cycle Lemma ring of ${parsed.wheel.rotations.length} bits`}
              >
                <circle cx={cx} cy={cy} r={radius} className="ti-svg-ring" />
                {parsed.wheel.inputBits.split("").map((bit, idx) => {
                  const n = parsed.wheel.inputBits.length;
                  // Rotate ring visually so index `activeOffset` sits at the 12 o'clock cut.
                  const visualIdx = (idx - activeOffset + n) % n;
                  const angle = -Math.PI / 2 + (2 * Math.PI * visualIdx) / n;
                  const x = cx + radius * Math.cos(angle);
                  const y = cy + radius * Math.sin(angle);
                  const isStart = idx === activeOffset;
                  const isCanon = idx === parsed.wheel.canonicalOffset;
                  const r = n > 19 ? 9 : 11.5;
                  return (
                    <g
                      key={idx}
                      className={`ti-wheel-bit ${bit === "1" ? "is-one" : "is-zero"} ${isStart ? "is-cut" : ""} ${isCanon ? "is-canon" : ""}`}
                      onClick={() => setOffset(idx)}
                    >
                      <circle cx={x} cy={y} r={r} />
                      <text x={x} y={y + 3.5} textAnchor="middle">
                        {bit}
                      </text>
                      <title>{`Cut at +${idx}: bit ${bit}${isCanon ? " (unique valid Raney cut)" : ""}`}</title>
                    </g>
                  );
                })}
                {/* 12 o'clock read-head indicator */}
                <polygon
                  points={`${cx - 5},${cy - radius - 18} ${cx + 5},${cy - radius - 18} ${cx},${cy - radius - 11}`}
                  className="ti-svg-dot"
                />
                <text x={cx} y={cy - 4} textAnchor="middle" className="ti-wheel-center">
                  {activeStep?.valid ? "VALID" : `min h=${activeStep?.minHeight ?? 0}`}
                </text>
                <text x={cx} y={cy + 12} textAnchor="middle" className="ti-wheel-center-sub">
                  rot +{activeOffset}
                </text>
              </svg>
              <div className="ti-wheel-meta">
                <div>
                  <strong>Cut +{activeOffset}:</strong> <code>{activeStep?.bits}</code>
                </div>
                <div>
                  Hex: <code>{activeStep?.hex ?? "—"}</code> ·{" "}
                  {activeStep?.valid ? "Unique valid EML program ✓" : `Underflows (min stack ${activeStep?.minHeight})`}
                </div>
                <div>
                  Canonical: <code>{parsed.wheel.canonicalHex}</code> ({parsed.wheel.canonicalRpn})
                  {parsed.value ? ` = ${parsed.value}` : ""}
                </div>
              </div>
            </div>
          </figure>
        </>
      )}
    </div>
  );
}

function CodecSection({ onLoadProgram }: { onLoadProgram?: (program: string) => void }) {
  const [mode, setMode] = useState<"encode" | "decode">("encode");
  const [textInput, setTextInput] = useState("EML");
  const [decodeInput, setDecodeInput] = useState("");

  const encoded = useMemo(() => {
    if (mode !== "encode") return null;
    try {
      const res = textToEmlBinary(textInput, MAX_CODEC_GATES);
      const roundTrip = emlBinaryToText(res.bits);
      const val = evalPreview(res.rpn);
      return { res, roundTrip, val };
    } catch (e) {
      return { error: e instanceof Error ? e.message : "Text is too long for live Catalan unranking." };
    }
  }, [mode, textInput]);

  const decoded = useMemo(() => {
    if (mode !== "decode") return null;
    const bits = parseBitOrHex(decodeInput);
    if (!bits) return { error: "Enter a valid binary (110) or hex (0x74) EML program." };
    try {
      const n = BigInt(`0b${bits}`);
      if (!isValidBinaryProgram(n)) {
        return { error: "Not a valid Dyck-prefix binary EML program (try the Cycle-Lemma Wheel above)." };
      }
      const rank = emlBinaryToBigint(n);
      const text = emlBinaryToText(n);
      const rpn = binaryToRpn(bits);
      const info = binaryProgramInfo(bits);
      return {
        rank,
        text,
        rpn,
        hex: info?.hex ?? `0x${n.toString(16)}`,
        k: bits.length,
        val: evalPreview(rpn),
      };
    } catch (e) {
      return { error: e instanceof Error ? e.message : "Could not decode program." };
    }
  }, [mode, decodeInput]);

  const sampleRank = useMemo(() => {
    try {
      return bigintToEmlBinary(BigInt(5));
    } catch {
      return null;
    }
  }, []);

  return (
    <div className="ti-bin-section">
      <p className="ti-inspector-note">
        <strong>Anything → EML Complex Number Codec</strong> — lossless Catalan bijection between UTF-8 text and valid binary EML programs.
      </p>
      <div className="ti-manual-actions">
        <button
          type="button"
          className={mode === "encode" ? "ti-chip ti-chip-active" : "ti-chip"}
          onClick={() => setMode("encode")}
        >
          Text → EML Number
        </button>
        <button
          type="button"
          className={mode === "decode" ? "ti-chip ti-chip-active" : "ti-chip"}
          onClick={() => {
            setMode("decode");
            if (!decodeInput && encoded && "res" in encoded && encoded.res) {
              setDecodeInput(encoded.res.hex);
            }
          }}
        >
          EML Binary → Text / #Rank
        </button>
      </div>

      {mode === "encode" ? (
        <>
          <div className="ti-manual-actions">
            <input
              type="text"
              className="ti-field ti-bin-input"
              aria-label="Text to encode as EML binary program"
              value={textInput}
              onChange={(e) => setTextInput(e.target.value)}
              placeholder="Type short text (e.g. hi, EML, 42)"
            />
            {["hi", "EML", "42", "π"].map((preset) => (
              <button
                key={preset}
                type="button"
                className="ti-chip"
                onClick={() => setTextInput(preset)}
              >
                {preset}
              </button>
            ))}
          </div>
          {encoded && "error" in encoded ? (
            <p className="ti-inspector-note">{encoded.error}</p>
          ) : encoded && "res" in encoded ? (
            <div className="ti-inspector-stack ti-codec-out" aria-live="polite">
              <div>
                <strong>&ldquo;{textInput}&rdquo;</strong> → rank <code>#{encoded.res.rank.toString()}</code> · K {encoded.res.k} ({encoded.res.gates} gates)
              </div>
              <div>
                Hex: <code>{encoded.res.hex}</code>
              </div>
              <div>
                Complex value: <strong>{encoded.val ?? "(K > 201, click Load to evaluate)"}</strong>
              </div>
              <div>
                Lossless decode check: <code>{JSON.stringify(encoded.roundTrip)}</code>{" "}
                {encoded.roundTrip === textInput ? "✓" : "✗"}
              </div>
              {onLoadProgram && encoded.res.k <= 201 ? (
                <div className="ti-manual-actions">
                  <button
                    type="button"
                    className="ti-chip"
                    onClick={() => onLoadProgram(encoded.res.rpn)}
                  >
                    Load into calculator
                  </button>
                  <button
                    type="button"
                    className="ti-chip"
                    onClick={() => {
                      setDecodeInput(encoded.res.hex);
                      setMode("decode");
                    }}
                  >
                    Inspect in Decoder
                  </button>
                </div>
              ) : null}
            </div>
          ) : null}
        </>
      ) : (
        <>
          <div className="ti-manual-actions">
            <input
              type="text"
              className="ti-field ti-bin-input"
              aria-label="Valid EML hex or binary to decode"
              value={decodeInput}
              onChange={(e) => setDecodeInput(e.target.value)}
              placeholder={sampleRank ? `${sampleRank.hex} or 0x...` : "0x74"}
            />
            <button
              type="button"
              className="ti-chip"
              onClick={() => setDecodeInput("0x74")}
            >
              0x74 (0)
            </button>
            <button
              type="button"
              className="ti-chip"
              onClick={() => setDecodeInput(textToEmlBinary("EML", MAX_CODEC_GATES).hex)}
            >
              &ldquo;EML&rdquo; hex
            </button>
          </div>
          {decoded && "error" in decoded ? (
            <p className="ti-inspector-note">{decoded.error}</p>
          ) : decoded && "rank" in decoded ? (
            <div className="ti-inspector-stack ti-codec-out" aria-live="polite">
              <div>
                {decoded.hex} · K {decoded.k} · Catalan rank <code>#{decoded.rank.toString()}</code>
              </div>
              <div>
                UTF-8 payload:{" "}
                {decoded.text !== null ? (
                  <strong>{JSON.stringify(decoded.text)}</strong>
                ) : (
                  <span>(raw integer rank #{decoded.rank.toString()}, not sentinel-framed UTF-8)</span>
                )}
              </div>
              {decoded.val ? <div>Complex value: {decoded.val}</div> : null}
              {onLoadProgram && decoded.k <= 201 ? (
                <div className="ti-manual-actions">
                  <button
                    type="button"
                    className="ti-chip"
                    onClick={() => onLoadProgram(decoded.rpn)}
                  >
                    Load into calculator
                  </button>
                </div>
              ) : null}
            </div>
          ) : null}
        </>
      )}
    </div>
  );
}

const MOBIUS_SHOWCASE: ReadonlyArray<{
  label: string;
  formula: string;
  seedLabel: string;
  rpn: string;
  hex: string;
}> = [
  {
    label: "1/2",
    formula: "0x3522(−∞)",
    seedLabel: "∞/(2∞−1)",
    rpn: "111E11111E1EEEE11E1E1EE1EEE1E",
    hex: "0x1df43522",
  },
  {
    label: "1/3",
    formula: "0x3522(−1)",
    seedLabel: "(−1)/(−3)",
    rpn: "111E111111E1EEEE11EEE11E1E1EE1EEE1E",
    hex: "0x77e863522",
  },
  {
    label: "2/3",
    formula: "0x3522(2)",
    seedLabel: "2/(4−1)",
    rpn: "111E1111111EEE1EE11EE1EEE11E1E1EE1EEE1E",
    hex: "0x77f1323522",
  },
  {
    label: "−2",
    formula: "0x1a8c(∞)",
    seedLabel: "lim (2x−1)/(1−x)",
    rpn: "111111E1EEEE11E1E1EEE11EE",
    hex: "0x1fa1a8c",
  },
  {
    label: "−3/2",
    formula: "0x1a8c(−1)",
    seedLabel: "(−3)/(2)",
    rpn: "1111111E1EEEE11EEE11E1E1EEE11EE",
    hex: "0x7f4391a8c",
  },
  {
    label: "−3",
    formula: "0x1a8c(2)",
    seedLabel: "(3)/(−1)",
    rpn: "11111111EEE1EE11EE1EEE11E1E1EEE11EE",
    hex: "0x7f8991a8c",
  },
  {
    label: "ln 3 (K 35)",
    formula: "11·[3]·0x4",
    seedLabel: "strict ln(3)",
    rpn: "1111111111EEE1EE11EEE1EE11EE1EEE1EE",
    hex: "0x7fe262644",
  },
  {
    label: "√3 (K 71)",
    formula: "strict √3",
    seedLabel: "evolve.rs verified",
    rpn: "111111111EEE1EE11EE1EEEE1EE11111111111EEE1EE11EEE1EE11EE1EEE1EEE1EE1E1E",
    hex: "0x7fc4c84ffe2626444a",
  },
];

const NEW_RECORD_SHOWCASE: ReadonlyArray<{
  label: string;
  formula: string;
  note: string;
  rpn: string;
  hex: string;
}> = [
  {
    label: "π (K 91)",
    formula: "exp(−ln(1/π))",
    note: "Beats K 93 by −2 (branch-independent, uses ln 0)",
    rpn: "11111E1EEEE111111111EEE1EE11EE1EEEE1EE1111111E1EEEE11E1E1EEEE1EE111111E1EEEE11E1E1EEEE1EE1E",
    hex: "0x7d0ff89909fd0d427e86a12",
  },
  {
    label: "π-strict (K 97)",
    formula: "strict π (no ln 0)",
    note: "Pure ℂ, branch-independent",
    rpn: "111111111111EEE1EE11EE1EEEE1EE1111111E1E1EEE1EE11E1EEEE1EE111111E1E1EEE1EE11E1EEEE1EEE1EE11E1EE1E",
    hex: "0x1ffe26427f513427ea26844d2",
  },
  {
    label: "π² (K 71)",
    formula: "−(iπ)²",
    note: "20 presses shorter than π",
    rpn: "11111E1EEEE1111111111E1EEEE11E1E1EEEEE1EE111111E1EEEE11E1E1EEEE1EE1E1EE",
    hex: "0x7d0ffd0d413f435094",
  },
  {
    label: "1/π (K 77)",
    formula: "exp(E(ln(iπ/2), iπ))",
    note: "Exact iπ/2 cancellation on both branches",
    rpn: "111111111EEE1EE11EE1EEEE1EE1111111E1EEEE11E1E1EEEE1EE111111E1EEEE11E1E1EEEE1E",
    hex: "0x1ff13213fa1a84fd0d42",
  },
  {
    label: "φ (K 127)",
    formula: "(1 + √5)/2",
    note: "Golden ratio via half(ln(5/4))",
    rpn: "111111111EEE1EE11EE1EEEE1EE1111E1111111111111EEE1EE11EEE1EE11EEE1EE11EEE1EE11EE1EEE1E1EEEE1EE1E1111111E1EEEE11EEE11E1E1EEE1E1EE",
    hex: "0x7fc4c84f7ffc4c4c4c4c8a12fe863514",
  },
  {
    label: "−i (K 63)",
    formula: "lower-cut −i",
    note: "Exact −i on lower cut (+i principal)",
    rpn: "111111111E1EEEE11E1E1EEE11EEEE1EE1111111E1EEEE11E1E1EEEE1EE1E1E",
    hex: "0x7fd0d4613fa1a84a",
  },
  {
    label: "−ln 2 strict (K 29)",
    formula: "strict −ln 2 (no ln 0)",
    note: "0x1fd44d48 · pure ℂ",
    rpn: "1111111E1E1EEE1EE11E1E1EE1EEE",
    hex: "0x1fd44d48",
  },
  {
    label: "3/4 (K 49)",
    formula: "x/(x−1) on −3",
    note: "Strict rational via Δ=14 projective opcode",
    rpn: "111E111111111EEE1EE11EE1EEE11E1E1EEE11EEE1E1EEE1E",
    hex: "0x1dff1323518a2",
  },
  {
    label: "3/5 (K 45)",
    formula: "x/(x−1) on −3/2",
    note: "Lean-proved rational via Δ=14 projective opcode",
    rpn: "111E11111111E1EEEE11EEE11E1E1EEE11EEE1E1EEE1E",
    hex: "0x1dfe863518a2",
  },
  {
    label: "e^π (K 93)",
    formula: "exp(π)",
    note: "Gelfond's constant (branch-independent, Lean-proved)",
    rpn: "11111E1EEEE111111111EEE1EE11EE1EEEE1EE1111111E1EEEE11E1E1EEEE1EE111111E1EEEE11E1E1EEEE1EE1E1E",
    hex: "0x1f43fe26427f43509fa1a84a",
  },
  {
    label: "√3 (K 71)",
    formula: "sqrt(3)",
    note: "Strict pure ℂ (no ln 0, Lean-proved)",
    rpn: "111111111EEE1EE11EE1EEEE1EE11111111111EEE1EE11EEE1EE11EE1EEE1EEE1EE1E1E",
    hex: "0x7fc4c84ffe2626444a",
  },
  {
    label: "1/√2 (K 63)",
    formula: "exp(half(−ln 2))",
    note: "Beats sqrt(1/2) K 71 by −8 (Lean-proved)",
    rpn: "111111111EEE1EE11EE1EEEE1EE1111E111111E1EEEE11EEE1E1EEEE1EE1E1E",
    hex: "0x7fc4c84f7d0c544a",
  },
  {
    label: "1/4 (K 49)",
    formula: "x/(2x−1) on −1/2",
    note: "Lean-proved via 0x3522 Möbius involution (strict K 51)",
    rpn: "111E11111111E1EEEE11EEE11E1E1EEE1EE11E1E1EE1EEE1E",
    hex: "0x1dfe863513522",
  },
  {
    label: "τ = 2π (K 101)",
    formula: "inv(1/(2π))",
    note: "Circle constant via 2iπ K 31 (strict K 105, Lean-proved)",
    rpn: "11111E1EEEE111111111EEE1EE11EE1EEEE1EE1111111E1EEEE11E1E1EEEE1EE111111E1E1EEEE1EE1111E1E1EEE1EEE1EE1E",
    hex: "0x1f43fe26427f43509fa1a84f4350a4",
  },
  {
    label: "i^i (K 123)",
    formula: "exp(−π/2)",
    note: "Euler's real i^i = e^(−π/2) ≈ 0.20788 (strict K 129, Lean-proved)",
    rpn: "111111111111EEE1EE11EE1EEEE1EE1111111E1EEEE11E1E1EEEE1EE111111E1EEEE11E1E1EEEE1EEE1EE11111111E1EEEE11EEE11E1E1EEE1EE1EE1E1E",
    hex: "0x7ff13213fa1a84fd0d427e27f8635189a",
  },
  {
    label: "e^i (K 59)",
    formula: "cos 1 + i·sin 1",
    note: "Unit-radian Euler phasor (strict K 61, Lean-proved)",
    rpn: "111111111EEE1EE11EE1EEEE1EE1111111E1EEEE11E1E1EEEE1EE1E1E1E",
    hex: "0x7fc4c84fe86a1295",
  },
  {
    label: "cos 1 (K 173)",
    formula: "(e^i + e^(−i))/2",
    note: "Cosine of 1 radian in pure 1 & EML (Lean-proved)",
    rpn: "111111111EEE1EE11EE1EEEE1EE1111111111EEE1EE11EE1EEEE1EE1111111E1EEEE11E1E1EEEE1EE1E1E11111E1EEEE111111111E1EEEE11E1E1EEE11EEEE1EE1111111E1EEEE11E1E1EEEE1EE1E1E1E1EE1EEE1EE1E",
    hex: "0x1ff13213ff89909fd0d4253e87fa1a8c27f4350954524a",
  },
  {
    label: "sin 1 (K 223)",
    formula: "(e^i − e^(−i))/(2i)",
    note: "Sine of 1 radian in pure 1 & EML (Lean-proved)",
    rpn: "11111111111EEE1EE11EE1EEEE1EE1111111111EEE1EE11EE1EEEE1EE1111111E1EEEE11E1E1EEEE1EE1E1E111111111E1EEEE11E1E1EEE11EEEE1EE1111111E1EEEE11E1E1EEEE1EE1E1E1E1EEE1EEE1EE111111111EEE1EE11EE1EEEE1EE1111111E1EEEE11E1E1EEEE1EE1E1EE1E",
    hex: "0x7ffc4c84ffe26427f435094fe86a309fd0d4255113fe26427f435094a",
  },
  {
    label: "ln 10 (K 81)",
    formula: "ln(2 · 5)",
    note: "Strict pure ℂ (no ln 0, beats ln(int(10)) by −24, Lean-proved)",
    rpn: "1111111111EEE1EE11EE1EEEE1EE111111111111EEE1EE11EEE1EE11EEE1EE11EEE1EE11EE1EEE1EE",
    hex: "0x1ff13213ffe2626262644",
  },
  {
    label: "∛2 (K 71)",
    formula: "exp(ln 2 / 3)",
    note: "Delian cube-doubling constant, strict pure ℂ (Lean-proved)",
    rpn: "11111111111EEE1EE11EEE1EE11EE1EEEE1EE111111111EEE1EE11EE1EEE1EEE1EE1E1E",
    hex: "0x7fe2626427fc4c8892",
  },
  {
    label: "1/φ (K 127)",
    formula: "(√5 − 1)/2",
    note: "Golden ratio conjugate, strict pure ℂ (no ln 0, Lean-proved)",
    rpn: "111111111EEE1EE11EE1EEEE1EE1111111111EEE1EE11EE1EEEE1EE111111111111111EEE1EE11EEE1EE11EEE1EE11EEE1EE11EE1EEE1EEE1EE1E11EEE1EE1E",
    hex: "0x7fc4c84ffe26427fff13131313224584a",
  },
];

function IntegerAndMobiusSection({ onLoadProgram }: { onLoadProgram?: (program: string) => void }) {
  const [nVal, setNVal] = useState(4);
  const intProg = useMemo(() => {
    const bits = integerBinaryProgram(nVal);
    const hex = `0x${BigInt(`0b${bits}`).toString(16)}`;
    const rpn = binaryToRpn(bits);
    const mobHalfBits = applyBitOpcode(bits, "mobiusHalf");
    const mobNegBits = applyBitOpcode(bits, "mobiusNeg");
    return {
      bits,
      hex,
      rpn,
      k: bits.length,
      mobHalfRpn: binaryToRpn(mobHalfBits),
      mobHalfFrac: `${nVal}/${2 * nVal - 1}`,
      mobNegRpn: binaryToRpn(mobNegBits),
      mobNegFrac: nVal === 1 ? "pole" : `${2 * nVal - 1}/${1 - nVal}`,
    };
  }, [nVal]);

  return (
    <div className="ti-bin-section">
      <p className="ti-inspector-note">
        <strong>Proved (10n−1)-bit Integer Family &amp; Möbius Bit-Opcodes</strong> — every integer n ≥ 1 is built in plain ℂ (no ln 0) by repeating the <code>0x26</code> hex motif, proved in <code>Eml.BinaryAlgebra</code>.
      </p>
      <label className="ti-inspector-slider">
        <span>
          Integer n = {nVal} · K = {intProg.k} (10×{nVal} − 1) · {intProg.hex}
        </span>
        <input
          type="range"
          min={1}
          max={12}
          value={nVal}
          onChange={(e) => setNVal(Number(e.target.value))}
        />
      </label>
      <div className="ti-inspector-stack ti-codec-out" aria-live="polite">
        <div>
          n = <strong>{nVal}</strong> → <code>{intProg.hex}</code> ({intProg.k} bits)
        </div>
        {onLoadProgram ? (
          <div className="ti-manual-actions">
            <button type="button" className="ti-chip ti-chip-small" onClick={() => onLoadProgram(intProg.rpn)}>
              Load n = {nVal}
            </button>
            <button
              type="button"
              className="ti-chip ti-chip-small"
              onClick={() => onLoadProgram(intProg.mobHalfRpn)}
              title="Apply 0x3522 Möbius involution X/(2X−1)"
            >
              Apply 0x3522 → {intProg.mobHalfFrac}
            </button>
            {nVal > 1 ? (
              <button
                type="button"
                className="ti-chip ti-chip-small"
                onClick={() => onLoadProgram(intProg.mobNegRpn)}
                title="Apply 0x1a8c Möbius map (2X−1)/(1−X)"
              >
                Apply 0x1a8c → {intProg.mobNegFrac}
              </button>
            ) : null}
          </div>
        ) : null}
      </div>

      <p className="ti-inspector-note">
        <strong>Mined Möbius records &amp; evolve.rs strict hits</strong> (click to load):
      </p>
      <div className="ti-manual-actions">
        {MOBIUS_SHOWCASE.map((item) => (
          <button
            key={item.label}
            type="button"
            className="ti-chip ti-chip-small"
            title={`${item.formula} (${item.seedLabel}) · ${item.hex} · K ${item.rpn.length}`}
            onClick={() => onLoadProgram?.(item.rpn)}
          >
            {item.label} · {item.hex}
          </button>
        ))}
      </div>

      <p className="ti-inspector-note">
        <strong>New record showcase</strong> (700-digit &amp; ball-verified hits, click to load):
      </p>
      <div className="ti-manual-actions">
        {NEW_RECORD_SHOWCASE.map((item) => (
          <button
            key={item.label}
            type="button"
            className="ti-chip ti-chip-small"
            title={`${item.formula} · ${item.note} · ${item.hex} · K ${item.rpn.length}`}
            onClick={() => onLoadProgram?.(item.rpn)}
          >
            {item.label}
          </button>
        ))}
      </div>
    </div>
  );
}

function BinaryPlaygroundBody({ onLoadProgram }: { onLoadProgram?: (program: string) => void }) {
  return (
    <div className="ti-inspector">
      <LiveHunterSection onLoadProgram={onLoadProgram} />
      <CycleWheelSection onLoadProgram={onLoadProgram} />
      <CodecSection onLoadProgram={onLoadProgram} />
      <IntegerAndMobiusSection onLoadProgram={onLoadProgram} />
    </div>
  );
}

export function BinaryPlayground({ onLoadProgram }: { onLoadProgram?: (program: string) => void }) {
  return (
    <Fold summary="Binary playground · Live hunter, cycle wheel, codec & Möbius lab">
      <BinaryPlaygroundBody onLoadProgram={onLoadProgram} />
    </Fold>
  );
}
