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

1. **Two views of one circuit.** Exact mode and float mode run the same word. Exact mode uses
   the ball engine, below, the only exact engine. The float result is never patched toward the
   exact one; a disagreement is shown. Float is a hardware view and is not certified
   ([what-is-certified.md](what-is-certified.md)).
2. **The check suite** (`npm run eml:check`, 167 modules in `lib/eml/checks/`: every `*.ts`
   that does not start with `_`, so `_helpers.ts`, `_shown.ts`, and `_types.ts` are not checks;
   run in CI in six shards):
   identities, branch cuts, records, the stored words, exact rationals, huge and tiny scales, and
   regressions from every review and fuzz round. Check 218 runs 68 expressions through the same
   11 entry routes (748 readings) and fails if two routes certify different values: `typed`,
   `wire`, `loaded`, `loaded-wire`, `keys`, `keys-wire`, `late` (read after other circuits were
   compiled), `late-wire`, `share-typed`, `share-keys`, and `share-loaded` (a refusal on one route
   next to an answer on another is not a disagreement). Checks 277, 282, and 294 add a
   `fresh-session` route (the word copied from a keys result, loaded into an isolated session with no precision notes).
3. **The golden corpus** (`npm run eml:golden`, [golden.md](golden.md)): 224 expressions
   (224 rows in `lib/eml/golden/golden.txt` and 224 in `golden-wire.txt`) with
   their exact and float output and their press counts, compared in-process and through the
   worker wire. A change to any of them fails CI until it is reviewed.
4. **Fuzzers** ([tools/fuzz](../tools/fuzz/README.md)). Random expression trees, huge and tiny
   scales, points next to cuts and poles: every certified value is compared with 2,500-digit
   mpmath, weekly: 4 seeds (1 fixed, 3 fresh) of 1,000 expressions each, plus 200 generated sums
   per seed, 250 random-precision containment cases per seed, and 20,000 parse-fuzz inputs per
   seed (`.github/workflows/fuzz.yml`). A parse fuzzer sends malformed and extreme input at the parser.
5. **Lean 4 proofs** ([formal/lean](../formal/lean/README.md)), below.

## The ball engine

Since PR #149 (v1.1.0) the default exact engine is the ball engine (`lib/eml/ball-engine.ts`,
reported by `ballExactReport`). It is the only exact engine. It keeps an outward-rounded interval for each value and prints a
digit only when that interval proves it. A part whose interval contains 0, and which is not an
exact 0 by a closed rule, is shown as a bound (`|Re| < 10^−N` or `|Im| < 10^−N`), not as an exact 0. The legacy
point engine (`lib/eml/exact.ts`) has been retired (guarded by check 216).

The check suite, the golden corpus, and the weekly fuzz all run the ball engine:

- **The check suite** pins ball rows, including the fuzz fixes in checks 201 (wire sum notes and
  `tan(inf/i)` / `tan(-inf*i)` → `−i` in-process and over the wire), 202 (inverse-trig keys), 203 (the branch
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
- **The weekly fuzz** (`.github/workflows/fuzz.yml`). One fixed seed (`1`) and three fresh seeds.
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
  80,000 parse-fuzz inputs with 0 findings. The latest recorded gate, in the 1.4.4 changelog
  entry, was 20 fresh seeds (`1001`-`1020`): 20,000 expressions, 4,000 sum-note cases, and 5,000
  containment checks, with 0 wrong certified values, 0 wire or late mismatches, and 0 violations. The same `oracle.py` scores the corpus listings
  under `docs/design/`.

## What Lean proves

The proofs model the gate the way the calculator computes it: complex numbers, the log's cut at
`Arg ∈ [−π, π)`, and `ln 0 = −∞`, with directed infinities so that words passing through `−∞`
have a meaning (`EmlExt`, `EmlDir`). On that model:

- **Every key's circuit.** For a variable operand, the compiler's words are proved to compute
  their functions: subtraction (`APP_SUB_WORD` in `lib/eml/export.ts`, 249 tokens), the 32 words
  in `APP_WORDS` (same file), and the five long words in `lib/eml/appLongWords.ts` (asin 24,503
  tokens, acos 319,227, asinh 38,197, min 16,681, max 16,771). That is 38 words. The keypad is
  the 17 unary keys and 8 binary keys in `UNARY_KEYS` and `BINARY_KEYS` (`lib/eml/library.ts`);
  check 170 compares each key's circuit with the word its theorem names. The proved operations
  are `x ± y` for all complex inputs, `×`, `÷`, powers,
  roots, logs, the trigonometric and hyperbolic functions and their inverses. For example
  `asin_real_correct` says the 24,503-token word the `asin` key presses is `Real.arcsin` on
  `[−1, 1]`, and `asin_correct` gives its value for every complex input. Some theorems hold
  "up to the sign of zero" (`(−1)·0` is `−0`, as in IEEE).
- **The stored constants.** All 100 closed stored words in `best-known.json` (102 UI theorem links:
  `0` at K 7, `−1`, `2`, `½`, `i` at K 57 / strict K 59, `π` at K 91 / strict K 97, `τ = 2π` K 101 / strict K 105,
  `π²` K 71, `e^π` K 93 / strict K 99, `1/π` K 77 / strict K 81, `i^i` K 123 / strict K 129, `e^i` K 59 / strict K 61,
  `cos 1` K 173, `sin 1` K 223, `φ` K 127 / strict K 129, `1/φ` K 127, `∛2` K 71, `ln 10` K 81, `ln 3` K 35, `√3` K 71, `√5` K 91, …)
  are proved in Lean (`ℂ` or `EmlExt`). `Eml.MinimalityZero` proves `0` at K 7
  minimal over both `ℂ` and `EmlExt`, and `Eml.MinimalityExt` proves unconditional `EmlExt`
  (`ln 0 = -∞`) lower bounds `−∞` at K 11, `−1` at K 15, and `K > 13` for `2`, `−2`, `i`, `π`, and
  `iπ`.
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
- **Binary algebra & coding theory.** `Eml.Binary` and `Eml.BinaryAlgebra` prove that valid binary
  EML programs form a suffix-free code (`valid_suffix_free`), that right Tamari rotation strictly
  increases big-endian integer value (`tamari_bitsToNat_lt`), exact complex semantics for unary
  bit-opcodes (`exp`, `e−X`, `ln`, `X−1`, the Δ = 14 projective bit-opcodes `mobiusSub` $X/(X-1)$
  and `mobiusOneMinus` $X/(1-X)$, and the mined $e^e$-cancelling Möbius bit-circumfixes `0x3522`
  $v/(2v-1)$ and `0x1a8c` $(2v-1)/(1-v)$), strict `ln 3` at K = 35 (`0x7fe262644`), and the
  infinite $(10n-1)$-bit positive-integer family over plain `ℂ` (`evalRpn_intProgramBits`).
- **No gaps.** `AxiomCheck.lean` audits every declaration (**3,242 declarations** across 48
  `Eml.*` modules)
  for `sorry` and custom axioms: only Lean's standard three are used.

The link to the site is checked by script: `scripts/lean-bridge-check.ts` compiles each key in
TypeScript and compares the word with the token list Lean proves, token for token (for the three
longest, Lean builds the list and compares it with the compiler's word). Checks 115 and 117 fail
if the compiler emits a different word than the one proved.

## What Lean does not prove

- **The TypeScript implementation.** While Lean proves the ball engine's mathematical interval,
  fixed-point, inverse-function, and series enclosure theorems (`Eml.Ball*Soundness`), the
  TypeScript code itself (`Decimal.js` arithmetic, floats, exact-layer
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
