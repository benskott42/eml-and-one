import { Fold } from "./widgets";

const REPO = "https://github.com/benskott42/eml-and-one/blob/main";

/** How the answers are checked: the short version of docs/verification.md. */
export function ChecksPanel() {
  return (
    <Fold summary="How the answers are checked">
      <ul className="ti-fold-list">
        <li>
          <strong>Exact or nothing.</strong> Exact mode prints only digits its adaptive ball-arithmetic
          engine has certified, prints tiny-part bounds as <code>|Re| &lt; 10^−N</code> /{" "}
          <code>|Im| &lt; 10^−N</code>, and refuses otherwise. Float mode runs the same gates in hardware
          and flags a float that disagrees.
        </li>
        <li>
          <strong>Tests.</strong> 167 check modules across 6 CI shards, 224 golden expressions in both
          in-process and worker-wire modes, and a weekly differential fuzzer that compares 4,000
          expressions against 2,500-digit mpmath.
        </li>
        <li>
          <strong>Lean 4 proofs.</strong> 3,242 axiom-audited declarations across 48 Lean 4 +
          Mathlib modules prove every key&apos;s circuit (including strict K = 33 <code>σ(x)</code>),
          all 100 closed constant records (102 UI links, including <code>π</code> at K = 91,{" "}
          <code>e^π</code> at K = 93, <code>τ = 2π</code> at K = 101, <code>i^i</code> at K = 123,
          <code>φ</code> at K = 127, <code>cos 1</code> at K = 173, and <code>sin 1</code> at
          K = 223), ball-engine
          interval/series/inverse-trig enclosure soundness, Raney&apos;s Cycle Lemma, Tamari binary
          order, unary bit-opcodes (<code>Eml.UnaryOps</code>), the projective{" "}
          <code>0x3522</code>/<code>0x1a8c</code> and Δ = 14 <code>x/(x−1)</code>/
          <code>x/(1−x)</code> Möbius bit-opcodes, strict <code>ln 3</code> (K = 35), and the
          infinite positive-integer binary family. A CI script verifies the compiler&apos;s emitted
          words against Lean token for token.
        </li>
        <li>
          <strong>Not proved.</strong> The TypeScript implementation itself (Decimal.js wiring, parser,
          and UI) and higher minimality bounds beyond K = 15 (checked by computer-assisted arb
          certificates in <code>tools/minimality/</code>). Those are tested rather than extracted from
          Lean.
        </li>
      </ul>
      <p className="ti-inspector-note">
        <a href={`${REPO}/docs/verification.md`} target="_blank" rel="noreferrer">
          docs/verification.md
        </a>{" "}
        has the details; the theorems are in{" "}
        <a href={`${REPO}/formal/lean/README.md`} target="_blank" rel="noreferrer">
          formal/lean
        </a>
        .
      </p>
    </Fold>
  );
}

/** What words in eml and 1 cannot do, in the calculator's sense and the algebraic one. */
export function LimitsPanel() {
  return (
    <Fold summary="What EML can't do">
      <ul className="ti-fold-list">
        <li>
          <strong>Every number.</strong> Words make exp–log closed forms (Chow&apos;s EL numbers). Unless
          Schanuel&apos;s conjecture fails, the real root of x⁵ − x − 1 is not one of them: the algebraic
          EL numbers are the ones written with radicals.
        </li>
        <li>
          <strong>Every function.</strong> erf, Γ, Lambert W and the Bessel functions are not elementary,
          so no word computes them.
        </li>
        <li>
          <strong>|z|, Re z, Im z, conj z</strong> of a complex z: a word is analytic away from its cuts,
          and these are analytic nowhere. For a real x, |x| = √(x²).
        </li>
        <li>
          <strong>Real steps only.</strong> sin, cos and arctan need i inside the circuit: with real values
          throughout, a word is an exp–log function, and those do not oscillate (Hardy).
        </li>
        <li>
          <strong>Algebra without branches.</strong> ln has one branch here (−π ≤ Arg &lt; π, ln 0 = −∞), so
          ln(exp z) = z only in that strip. The keys add rotations to stay exact for every input, which is
          why they press more than the shortest words in the records table.
        </li>
      </ul>
    </Fold>
  );
}
