# How the answers are checked

Every key on this calculator presses a word in two symbols: the constant `1` and the gate
`eml(x, y) = exp(x) − ln(y)`. The calculator evaluates that word. This page says what checks the
value, and what each check does and does not cover.

## What "exact" means here

Exact mode evaluates the circuit with arbitrary-precision decimals and prints only digits it has
certified. When it cannot certify them (a value next to a branch cut, a cancellation it cannot
bound, an input past its limits), it says it could not verify the result rather than print a
guess. Float mode evaluates the same gates in hardware doubles and flags a float that disagrees
with the exact value in the digits on screen. [known-limitations.md](known-limitations.md) lists
the cases each mode still gets wrong or refuses.

## The layers

1. **Two engines on one circuit.** The exact engine and the float engine run the same word. The
   float result is never patched toward the exact one; a disagreement is shown.
2. **The check suite** (`npm run eml:check`, 31 modules in `lib/eml/checks/`, run in CI in shards):
   identities, branch cuts, records, the stored words, exact rationals, huge and tiny scales, and
   regressions from every review and fuzz round.
3. **The golden corpus** (`npm run eml:golden`, [golden.md](golden.md)): 203 expressions with
   their exact and float output and their press counts, compared in-process and through the
   worker wire. A change to any of them fails CI until it is reviewed.
4. **Fuzzers** ([tools/fuzz](../tools/fuzz/README.md)). Random expression trees, huge and tiny
   scales, points next to cuts and poles: every certified value is compared with 2,500-digit
   mpmath, nightly on fresh seeds. A parse fuzzer sends malformed and extreme input at the parser.
5. **Lean 4 proofs** ([formal/lean](../formal/lean/README.md)), below.

## What Lean proves

The proofs model the gate the way the calculator computes it: complex numbers, the log's cut at
`Arg ∈ [−π, π)`, and `ln 0 = −∞`, with directed infinities so that words passing through `−∞`
have a meaning (`EmlExt`, `EmlDir`). On that model:

- **Every key's circuit.** For a variable operand, the compiler's word for each of the 38 operator words
  on the keys is proved to compute its function: `x ± y` for all complex inputs, `×`, `÷`, powers,
  roots, logs, the trigonometric and hyperbolic functions and their inverses. For example
  `asin_real_correct` says the 24,503-token word the `asin` key presses is `Real.arcsin` on
  `[−1, 1]`, and `asin_correct` gives its value for every complex input. Some theorems hold
  "up to the sign of zero" (`(−1)·0` is `−0`, as in IEEE).
- **The stored constants.** The records (`0` at K 7, `−1`, `2`, `½`, `i`, `π`, …) evaluate to their
  values, and `0` at K 7 is proved the shortest word for 0.
- **A certificate checker.** `Eml.Cert.certify` evaluates a constant word symbolically, with
  interval bounds the Lean kernel can check; `certify_sound` is proved once, so a certified word
  needs no proof of its own.
- **No gaps.** `AxiomCheck.lean` audits every declaration (1,878 at this writing) for `sorry` and custom axioms:
  only Lean's standard three are used.

The link to the site is checked by script: `scripts/lean-bridge-check.ts` compiles each key in
TypeScript and compares the word with the token list Lean proves, token for token (for the three
longest, Lean builds the list and compares it with the compiler's word). Checks 115 and 117 fail
if the compiler emits a different word than the one proved.

## What Lean does not prove

- **The engines.** The TypeScript that evaluates the circuits (decimals, intervals, floats), the
  parser and the screen are tested (the layers above), not proved.
- **The model choice.** The proofs are about the model: one branch of `ln`, `ln 0 = −∞`, the
  directed-infinity rules. A different convention (the principal branch the paper uses) gives a
  different value for a few words; the records table marks them.
- **Minimality.** Apart from `0` at K 7, every K in the records table is the shortest word known,
  not a proved minimum.
- **The search.** The proofs check fixed circuits. They say nothing about whether an exhaustive
  search found everything: a finite word is a finite term Lean can evaluate symbolically, while a
  search over all words of a length is a different claim.
