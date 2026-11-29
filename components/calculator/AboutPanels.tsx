import { Fold } from "./widgets";

const REPO = "https://github.com/benskott42/eml-and-one/blob/main";

/** How the answers are checked: the short version of docs/verification.md. */
export function ChecksPanel() {
  return (
    <Fold summary="How the answers are checked">
      <ul className="ti-fold-list">
        <li>
          <strong>Exact or nothing.</strong> Exact mode prints only digits it has certified, and says it
          could not verify the result otherwise. Float mode runs the same gates in hardware and flags a
          float that disagrees.
        </li>
        <li>
          <strong>Tests.</strong> 31 check modules, 203 golden expressions in both modes, and a nightly
          fuzzer that compares every certified value with 2,500-digit mpmath.
        </li>
        <li>
          <strong>Lean 4 proofs.</strong> Every key&apos;s circuit is proved to compute its function, on a
          model of the gate with this log&apos;s cut and ln 0 = −∞: the asin key&apos;s 24,503 presses are
          Real.arcsin on [−1, 1]. A script checks that the words Lean proves are the words the keys press.
        </li>
        <li>
          <strong>Not proved.</strong> The engines that evaluate the circuits, the parser, and minimality
          (only K 7 for 0 is proved shortest). Those are tested, not proved.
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
