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

1. **Two engines on one circuit.** Exact mode and float mode run the same word. Exact mode uses
   the ball engine, below. The float result is never patched toward the exact one; a
   disagreement is shown.
2. **The check suite** (`npm run eml:check`, 127 modules in `lib/eml/checks/`: every `*.ts`
   that does not start with `_`, so `_helpers.ts`, `_shown.ts`, and `_types.ts` are not checks;
   run in CI in six shards):
   identities, branch cuts, records, the stored words, exact rationals, huge and tiny scales, and
   regressions from every review and fuzz round.
3. **The golden corpus** (`npm run eml:golden`, [golden.md](golden.md)): 203 expressions with
   their exact and float output and their press counts, compared in-process and through the
   worker wire. A change to any of them fails CI until it is reviewed.
4. **Fuzzers** ([tools/fuzz](../tools/fuzz/README.md)). Random expression trees, huge and tiny
   scales, points next to cuts and poles: every certified value is compared with 2,500-digit
   mpmath, nightly on fresh seeds. A parse fuzzer sends malformed and extreme input at the parser.
5. **Lean 4 proofs** ([formal/lean](../formal/lean/README.md)), below.

## The ball engine

Since PR #149 (v1.1.0) the default exact engine is the ball engine (`lib/eml/ball-engine.ts`,
reported by `ballExactReport`). It keeps an outward-rounded interval for each value and prints a
digit only when that interval proves it. A part whose interval contains 0, and which is not an
exact 0 by a closed rule, is shown as a bound (`0 to N digits`), not as an exact 0. The point
engine is a test oracle only; there is no user opt-out.

The check suite, the golden corpus, and the nightly fuzz run the ball engine by default:

- **The check suite** pins ball rows, including the fuzz fixes in checks 201 (wire sum notes and
  `tan(inf/i)` / `tan(-inf*i)` → `−i` on both engines), 202 (inverse-trig keys), 203 (the branch
  cut just below −1), 204 (`tArcosh(sqrt(1))` fact-cycle OOM guard), 205 (`atan` imaginary-cut
  outward rounding and `distDown` bounds), 206 (`tPow` integer-power expansion cap against huge
  `BigInt` hangs), and 207 (`P`-digit `π` / `±π/2` branch-point Hölder disc centers in
  `ball-inv.ts`), 208 (adversarial containment), 209 (ball containment), 210 (golf record
  acceptance), 211 (huge integer labels), and 212 (results independent of compile order). Check 189 (`189-ball-soundness-selftest.ts`) validates all 6,200 reference rows
  and runs a deterministic 430-row stratified sample of `cexp`/`cln` enclosures by default
  (`EML_FULL_189=1` runs all 6,000 complex rows).
- **Golden output**, in-process (`npm run eml:golden`) and through the worker wire
  (`npm run eml:golden -- --wire`). CI runs each as four shards. A change to the stored text
  fails until it is reviewed.
- **The nightly fuzz** (`.github/workflows/fuzz.yml`). One fixed seed (`1`) and three fresh seeds.
  `fuzz.ts` fails if the in-process result and the worker-wire result disagree, or if an
  expression reads differently after others have been compiled. `tools/fuzz/oracle.py`
  then checks every certified finite value against 2,500-digit mpmath, each part on its own, so a
  dropped tiny part is a failure. When a `dps=2500` check disagrees, `oracle.py` re-evaluates at
  nearby precisions (`2501`–`2543` via `is_mpmath_cut_flip`) and skips as `cut_flips` only when
  mpmath itself jumps across a branch cut and the ball output matches one of the banks.
  `tools/fuzz/containment.ts` + `tools/fuzz/containment-oracle.py` additionally run 250
  random-precision (`P ∈ [40, 60, 80, 120, 180, 240, 320, 480]`, `words ∈ [true, false]`)
  ball-containment checks per slot against 2,500-digit mpmath, and `tools/fuzz/parse-fuzz.ts`
  runs 20,000 malformed/extreme inputs per slot. `fuzz.yml` run `46884539985` at `8e0dec1`
  (recorded in the 1.2.0 changelog) passed 4/4: 4,000 differential fuzz cases with 0 wrong
  and 0 wire mismatches, 1,000 random-precision containment cases with 0 violations, and
  80,000 parse-fuzz inputs with 0 findings. The same `oracle.py` scores the corpus listings
  under `docs/design/`.

## What Lean proves

The proofs model the gate the way the calculator computes it: complex numbers, the log's cut at
`Arg ∈ [−π, π)`, and `ln 0 = −∞`, with directed infinities so that words passing through `−∞`
have a meaning (`EmlExt`, `EmlDir`). On that model:

- **Every key's circuit.** For a variable operand, the compiler's words are proved to compute
  their functions: subtraction (`APP_SUB_WORD` in `lib/eml/export.ts`, 565 tokens), the 32 words
  in `APP_WORDS` (same file), and the five long words in `lib/eml/appLongWords.ts` (asin 24,503
  tokens, acos 319,227, asinh 38,197, min 16,681, max 16,771). That is 38 words. The keypad is
  the 17 unary keys and 8 binary keys in `UNARY_KEYS` and `BINARY_KEYS` (`lib/eml/library.ts`);
  check 170 compares each key's circuit with the word its theorem names. The proved operations
  are `x ± y` for all complex inputs, `×`, `÷`, powers,
  roots, logs, the trigonometric and hyperbolic functions and their inverses. For example
  `asin_real_correct` says the 24,503-token word the `asin` key presses is `Real.arcsin` on
  `[−1, 1]`, and `asin_correct` gives its value for every complex input. Some theorems hold
  "up to the sign of zero" (`(−1)·0` is `−0`, as in IEEE).
- **The stored constants.** The records (`0` at K 7, `−1`, `2`, `½`, `i`, `π`, …) evaluate to their
  values. `Eml.MinimalityZero` proves `0` at K 7 minimal over both `ℂ` and `EmlExt`, and
  `Eml.MinimalityExt` proves unconditional `EmlExt` (`ln 0 = -∞`) lower bounds `−∞` at K 11,
  `−1` at K 15, and `K > 13` for `2`, `−2`, `i`, `π`, and `iπ`.
- **A certificate checker.** `Eml.Cert.certify` evaluates a constant word symbolically, with
  interval bounds the Lean kernel can check; `certify_sound` is proved once, so a certified word
  needs no proof of its own.
- **Ball-engine arithmetic & enclosure soundness.** Five modules prove soundness of the ball
  engine's mathematical algorithms under directed rounding:
  - `Eml.BallSoundness`: midpoint-radius `RBall`/`CBall` arithmetic, complex `exp` and `lowerLog`
    (off-cut MVT and cut-straddling candidates), EML gate/circuit containment
    (`EmlTree.eval_ball_sound`), and certified zero-bound / monotone-rounding readout.
  - `Eml.BallElemSoundness`: complex `cpow`/`sqrt` off-cut balls (`lib/eml/ball-engine.ts`) and
    fixed-point rounding, Newton `isqrt`, Taylor tails, Machin's `π`, `ln 2`/`ln 10`, and
    `fastExp`/`fastLn` error bounds (`lib/eml/ball-elem.ts`).
  - `Eml.BallInvSoundness`: inverse trig/hyperbolic enclosures (`asin`, `acos`, `acosh`, `atanh`,
    and `atan` on its imaginary cuts), outward-rounded `meetsCut` exclusion, and branch-point
    Hölder disc bounds (`lib/eml/ball-inv.ts`).
  - `Eml.BallSeriesSoundness`: generic `(T)+(D)+(R)` near-zero Taylor enclosures (`‖z‖ ≤ 1/2`)
    across all 9 elementary series (`sin`, `sinh`, `cosm1`, `negcosm1`, `atanh`, `arctan`,
    `arcsin`, `tan`, `tanh`) and `asinAsym` (Theorem A) tail bounds for `|z| ≥ 2`
    (`lib/eml/ball-series.ts`).
  - `Eml.BallTrigSoundness`: trigonometric range reduction, `atan2` argument reduction, rational
    `π`-multiple wrapping, and the closed-image rules R and I.
- **Gaussian-rational lane and unit-circle zero part.** `Eml.GaussianLane` proves that a
  well-defined `ℚ[i]` circuit (`add`, `sub`, `mul`, `div`, `neg`, `inv`, `sq`, `dbl`, rational
  and `i` leaves) embeds into the same circuit over `ℂ` (`evalC_eq_embed`), and that half-even
  rounding to `k` decimal places stays within half a unit in the last place
  (`abs_sub_roundHalfEvenDecimal_le`). `Eml.ZeroPart` proves the Euler formulas for `cos` and
  `sin`, and `tan`, `sinh`, `cosh`, and `tanh` of a real, are real (away from poles), including
  as the EML words `extEmlCos`, `extEmlSin`, `extEmlTan`, `extEmlSinh`, `extEmlCosh`, and
  `extEmlTanh`, and that `log` and `lowerLog` of a unit-modulus number have real part `0`.
- **No gaps.** `AxiomCheck.lean` audits every declaration (**2,656 declarations** across `Eml.*`
  modules)
  for `sorry` and custom axioms: only Lean's standard three are used.

The link to the site is checked by script: `scripts/lean-bridge-check.ts` compiles each key in
TypeScript and compares the word with the token list Lean proves, token for token (for the three
longest, Lean builds the list and compares it with the compiler's word). Checks 115 and 117 fail
if the compiler emits a different word than the one proved.

## What Lean does not prove

- **The TypeScript implementation.** While Lean proves the ball engine's mathematical interval,
  fixed-point, inverse-function, and series enclosure theorems (`Eml.Ball*Soundness`), the
  TypeScript code itself (`Decimal.js` arithmetic, the legacy point engine, floats, exact-layer
  wiring, the parser, and the screen) is tested by the layers above rather than mechanically
  extracted from Lean.
- **The model choice.** The proofs are about the model: one branch of `ln`, `ln 0 = −∞`, the
  directed-infinity rules. A different convention (the principal branch the paper uses) gives a
  different value for a few words; the records table marks them.
- **Minimality.** In Lean, `Eml.MinimalityZero` proves `0` minimal at K 7 over both `ℂ` and `EmlExt`,
  and `Eml.MinimalityExt` proves `EmlExt` (`ln 0 = -∞`) minimality for `−∞` at K 11, `−1` at K 15,
  and `K > 13` for `2`, `−2`, `i`, `π`, and `iπ`. Higher minimality bounds in
  [minimality.md](minimality.md) rely on the computer-assisted certificates in `tools/minimality/`,
  and the remaining entries in the records table are the shortest words known rather than proved
  minima.
- **The search.** The proofs check fixed circuits. They say nothing about whether an exhaustive
  search found everything: a finite word is a finite term Lean can evaluate symbolically, while a
  search over all words of a length is a different claim.
