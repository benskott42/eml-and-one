# Machine-Checked Lean 4 + Mathlib Formalization (`formal/lean/`)

This directory contains a concrete Lean 4 (`v4.28.0`) + Mathlib (`v4.28.0`) formalization of **EML and One** over `ℂ`, with zero `sorry` (`warningAsError := true` on `lean_lib Eml`) and zero custom axioms. Every declaration across all 48 modules (the root `Eml` module and the 47 files under `Eml/`) is automatically audited by [`AxiomCheck.lean`](AxiomCheck.lean) — currently 3,242 declarations — to depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and [`scripts/lean-bridge-check.ts`](../../scripts/lean-bridge-check.ts) verifies in CI that every UI theorem link, every `Eml.Cert.certify` mirror check, and sample `Copy Lean 4` snippets typecheck in Lean 4.

> **Note on the earlier Lean 4.14 axiomatic version:** An earlier formalization in this directory used abstract uninstantiated typeclasses without Mathlib. Its `EmlExtendedModel` was inconsistent and collapsed to `1 = 0` (`sub_self(negInf)` vs. `sub_negInf` gave `posInf = zero`, `ln_posInf` and `ln_zero` then gave `negInf = zero`, and `exp_negInf` with `exp_zero` gave `one = zero`), its `Transcendental` proofs were tautologies over `cos_def` axioms rather than `eml` words, and `RotSub` assumed `raw(b, b) = unwind(b)` without modeling the rotation into the strip. That entire axiomatic layer has been replaced with concrete Mathlib definitions over `ℂ`, an honest inductive phase-free extended domain `EmlExt`, and a concrete directed-infinity + signed-zero domain `EmlDir`.

## What is proved

### Core operator & branch cut ([`Eml/Basic.lean`](Eml/Basic.lean))

The operator is defined concretely over `ℂ` as `eml x y := Complex.exp x - lowerLog y`, where `lowerLog` is the lower-cut logarithm (`Arg ∈ [-π, π)`): equal to Mathlib's principal `Complex.log` off the negative real axis `(-∞, 0)` and equal to `Complex.log z - 2πi` on it.

- `lowerLog_eq_log_of_not_isNegReal`, `lowerLog_eq_log_sub_of_isNegReal`, `lowerLog_im_mem` (`-π ≤ (lowerLog z).im < π`), `exp_lowerLog` (`z ≠ 0`), `lowerLog_exp` (`-π ≤ z.im < π`).
- `lowerLog_exp_eq_sub_unwind` — `lowerLog (Complex.exp z) = z - 2πi · κ_L(z)` for all `z : ℂ`, where `κ_L(z) = ⌊(z.im + π) / (2π)⌋` (Corless–Jeffrey unwinding number on the lower cut).
- `log_exp_eq_sub_principalUnwind` — `Complex.log (Complex.exp z) = z - 2πi · κ(z)` for all `z : ℂ`, where `κ(z) = ⌈(z.im - π) / (2π)⌉`.
- `cE_eq_exp_one` (`eml 1 1 = exp 1`), `cZero_eq_zero` (K = 7 word `0x74`), `emlExp_eq` (`eml x 1 = exp x`), `emlLn_eq_log` (K = 7 `emlLn x = Complex.log x`, unconditionally the principal logarithm for all `x ≠ 0`; at `x = 0` it agrees with Mathlib's junk value `Complex.log 0 = 0`, whereas `Eml.Extended.extEmlLn_zero` models `ln 0 = -∞`), `append0xc_eq` (`eml x (eml 1 1) = exp x - 1`), `rawSub_eq_sub_add_unwind`, `rawSub_eq`, and `eml_zero_exp`.

### Arithmetic words over `ℂ` ([`Eml/Arithmetic.lean`](Eml/Arithmetic.lean))

Every operation is defined as its actual `eml` word from `docs/rotsub.md` and `lib/eml/best-known.json` (no `ln 0`):

- `emlMul_eq` (K = 17 word `1111xEE1EEyE1EE1E`) — `emlMul a b = a * b` for `a ≠ 0`, `b ≠ 0`, `a ≠ exp(exp 1)`.
- `emlDiv_eq` (K = 17 word `111yEE1EE1xE1EE1E`) — `emlDiv a b = a / b` for `a ≠ 0`, `b ≠ 0`, `b ≠ exp(exp 1)`.
- `emlInv_eq` (`emlDiv 1 x`), `emlSqr_eq` (K = 17 `1111xEE1EExE1EE1E`), `emlAdd_eq` (K = 19 `1111y1EEE1EEx1EE1EE` for `eml 1 (emlExp b) ≠ 0` and `-π < (a + b).im ≤ π`).

### Rotated subtraction & directed infinities ([`Eml/RotSub.lean`](Eml/RotSub.lean), [`Eml/Extended.lean`](Eml/Extended.lean), [`Eml/DirectedInf.lean`](Eml/DirectedInf.lean))

- `Eml/RotSub.lean` (pure `ℂ`, no `ln 0`): proves `rawSub_self_eq_unwind` (`rawSub b b = 2πi · κ_L(b)`), `mul_unwind_im_zero` (`(c · 2πi · k).im = 0` for `c.re = 0`), and `rotSub_eq_sub` for any nonzero purely imaginary `c` (`c.re = 0`, `c ≠ 0`) and `a, b : ℂ` with `a ≠ 0`, `b ≠ 0`, `a ≠ b`, `κ_L(b) ≠ 0`, and `a - b + 2πi · κ_L(b) ≠ 0`.
- `Eml/Extended.lean` (phase-free `EmlExt`): proves `extRotSub_eq_sub` for any nonzero purely imaginary `c` (`c.re = 0`, `c ≠ 0`) and **all** `a, b : ℂ` (covering `κ_L(b) = 0`, `a = 0`, `a = b`, `r1 = 0`, `b = 0`, `x = e^e`).
- `Eml/DirectedInf.lean` (scaled subtraction `k = 1 + √(b²)`, `k · rotSub c (a/k) (b/k)` from `docs/rotsub.md`, built purely from `extEml`/`dirEml` and `.finite 1` with zero smuggled constants):
  - In phase-free `EmlExt`: proves `extScaledSubRot_eq_sub` for any nonzero purely imaginary `c` (`c.re = 0`, `c ≠ 0`) and all `a, b : ℂ` with `b ≠ 0` (including `Re(1 + √(b²)) ≥ 1` so `k ≠ 0`), `extEmlSqr_zero : extEmlSqr (.finite 0) = .finite 0`, AND the **negative result** `extEmlSqrt_zero : extEmlSqrt (.finite 0) = .nan` and `extScaledSubRot_zero : extScaledSubRot (.finite c) (.finite a) (.finite 0) = .nan`, confirming why phase-free infinities cannot handle `b = 0` on the scaled path.
  - In `EmlDir` (concrete inductive type with directed infinities `posInf im | negInf im | dirInf θ` and signed zero `negZero`, implementing `exp(-∞ ± iπ) = -0`, `exp(+∞ + iθ) = ∞·e^{iθ}`, `ln(-∞) = +∞ - iπ`, `ln(-0) = -∞ - iπ`): proves `dirEmlSqrt_zero : dirEmlSqrt (.finite 0) = .finite 0` and `dirScaledSub_eq_sub` for any nonzero purely imaginary `c` (`c.re = 0`, `c ≠ 0`) and **all** `a, b : ℂ`, **including `b = 0`**. The model writes a finite zero as the exact engine's `+0` (`.finite 0`), not an IEEE `−0` (`add_correct` on `(+0, +0)` and `appSub_correct` on `(2, 2)`). `dirLowerLog_posZero` (`clog(+0) = −∞`), `dirLowerLog_negZero_pi` (the model's gate log, `−∞ − iπ`, matching Annex G `clog(−0 − 0i)`; Annex G G.6.3.2 for real `−0 + 0i` gives `−∞ + iπ`), `dirExp_negZero_one` (`cexp(−0) = 1`), and `dirExp_negInf_pi_annex` (`cexp(−∞ + iπ) = −0`) are lemmas about `.finite 0` and `.negZero`. They do not take `RealZeroSign`. Only `annexGCatan` and `annexGCasinh` in [`Eml/InverseTrig.lean`](Eml/InverseTrig.lean) take `RealZeroSign`. The imaginary sign of a complex zero is not a constructor.

### Concrete `ln 0`-free constant records over `ℂ` ([`Eml/Records.lean`](Eml/Records.lean))

Direct RPN stack evaluations `evalRpn (1 : ℂ) eml bits [] = some [v]` on the exact bitstrings from `lib/eml/best-known.json`:

- `evalRpn_negOne_strict` — `11111EEE1EE11E1EE` (K = 17) → `-1`.
- `evalRpn_two` — `111111EEE1EE11EE1EE` (K = 19, `0x7e264`) → `2`.
- `evalRpn_ipi_strict` — `111111E1E1EEE1EE11E1EEE` (K = 23) → `+iπ` on the lower cut (genuinely distinguishes `lowerLog` from `Complex.log`).
- `evalRpn_ln2` — `11111111EEE1EE11EE1EEE1EE` (K = 25, `0x1fe2644`) → `Complex.log 2`.
- `evalRpn_three` — `11111111EEE1EE11EEE1EE11EE1EE` (K = 29, `0x1fe26264`) → `3`.
- `evalRpn_negThree` — `11111111EEE1EE11EE1EEE11E1E1EEE11EE` (K = 35) → `-3`.
- `evalRpn_four` — `1111111111EEE1EE11EEE1EE11EEE1EE11EE1EE` (K = 39) → `4`.
- `evalRpn_twoThirds` — `111E1111111EEE1EE11EE1EEE11E1E1EE1EEE1E` (K = 39) → `2/3`.
- `evalRpn_negThird` — `111E1111111EEE1EE11EE1EEE11E1E1EE1EEE11EE` (K = 41) → `-1/3`.
- `evalRpn_half_strict` (K = 31) → `1/2`, `evalRpn_negHalf_strict` (K = 31) → `-1/2`, `evalRpn_half_alt` (K = 31) → `1/2`, `evalRpn_third_strict` (K = 37) → `1/3`, `evalRpn_sqrt2` (K = 61) → `√2`.

### Extended-domain (`ln 0 = -∞`) RPN constant records ([`Eml/Extended.lean`](Eml/Extended.lean))

Direct RPN stack evaluations `evalRpn (EmlExt.finite 1) extEml bits [] = some [v]`:

- `evalRpn_0x7d0` (K = 11) → `EmlExt.negInf` (`-∞`).
- `evalRpn_0x7d0c` (K = 15) → `EmlExt.finite (-1)`.
- `evalRpn_0x1fa1a8` (K = 21) → `EmlExt.finite (π * I)` (lower cut).
- `evalRpn_0x1fa1a8c` (K = 25) → `EmlExt.finite (-2)` (lower cut).
- `evalRpn_half` (K = 29) → `EmlExt.finite (1 / 2)`.
- `evalRpn_negHalf` (K = 29) → `EmlExt.finite (-1 / 2)`.
- `evalRpn_third` (K = 35) → `EmlExt.finite (1 / 3)`.
- `evalRpn_i` (K = 57) → `EmlExt.finite Complex.I`.
- `evalRpn_pi` (K = 91) → `EmlExt.finite Real.pi` (branch-independent `exp(−(iπ/2 − ln(iπ)))`, and `extCPi_eq_pi` via `extEmlDiv extCIpi extCI`).

### Constant-substitution words ([`Eml/MoreRecords.lean`](Eml/MoreRecords.lean))

The words the compiler substitutes for closed constants, proved from their proved sub-words with a generic gate lemma (`evalRpn_nd`: the program `p ++ q ++ [false]` evaluates to `op a b`):

- Over `ℂ` (no `ln 0`): `evalRpn_eSq` (K = 21) → `e²`, `evalRpn_invE_strict` (K = 19) → `exp (-1)`, `evalRpn_negE_strict` (K = 23) → `-e`, `evalRpn_threeHalves_strict` (K = 41) → `3/2`, `evalRpn_negThreeHalves_strict` (K = 33) → `-3/2`.
- Over `ℂ`, the `±2πi` words (K = 31, lower cut): `evalRpn_twoPiI` → `2πi` and `evalRpn_negTwoPiI` → `−2πi`. The `−2πi` proof bounds `Im(e^e / P) ∈ [−3π, −π)` from `11 < e^e < 20.1` and `3 < π < 3.15`.
- `−ln 2`, `−2/3`, `−5/3` via two general lemmas, `eml_one_scaledEE` (`eml 1 (c·e^e) = −ln c`) and `eml_one_negScaledEE` (`eml 1 (−c·e^e) = −ln c + iπ`) for real `c > 0`: `evalRpn_negLn2` (K = 27, `EmlExt`), `evalRpn_negTwoThirds` (K = 37, `EmlExt`), `evalRpn_negTwoThirds_strict` (K = 39, `ℂ`), `evalRpn_negFiveThirds` (K = 41, `EmlExt`).
- Over `EmlExt` (`ln 0 = -∞`): `evalRpn_invE` (K = 17) → `exp (-1)`, `evalRpn_negE` (K = 17) → `-e`, `evalRpn_threeHalves` (K = 39) → `3/2`, `evalRpn_negThreeHalves` (K = 31) → `-3/2`, `evalRpn_fiveHalves` (K = 41) → `5/2`, `evalRpn_negFiveHalves` (K = 41) → `-5/2`, `evalRpn_piSq` (K = 71) → `π²`.
- Record-hunt strict (`ln 0`-free) words over `ℂ`: `evalRpn_negLn2_strict` (K = 29) → `-ln 2`, `evalRpn_fiveHalves_strict` (K = 43) → `5/2`, `evalRpn_negFiveHalves_strict` (K = 43) → `-5/2`, `evalRpn_negFiveThirds_strict` (K = 43) → `-5/3`, `evalRpn_i_strict` (K = 59) → `i`, `evalRpn_pi_strict` (K = 97) → `π` (branch-independent), plus `Eml.BinaryAlgebra.evalRpn_ln3Bits` (K = 35) → `ln 3`.

### The calculator's own `x − y` circuit ([`Eml/AppSub.lean`](Eml/AppSub.lean))

For general operands the compiler lowers `x − y` (`lib/eml/lowering.ts`, `scaledRot`) to a 249-token circuit: `k · raw(x/k, y/k)` with `k = √(y²) − ln B`, `B = 111E11EEE ∈ (0, 1)`, and the `subOfExp` shortcut `eml(H, exp v)` where the left operand is a word `exp H`. `|y/k| < 1`, so `κ(y/k) = 0` and no rotation is used. Its `mul`, `div`, `sqrt` and `sqr` words are token for token `dirEmlMul`, `dirEmlDiv`, `dirEmlSqrt` and `dirEmlSqr`.

- `appSub_correct` — `evalTok (.finite 1) (.finite a) (.finite b) dirEml appSubToks [] = some [.finite (a - b)]` for **all** `a b : ℂ`, `b = 0` included (in `EmlDir`).
- `Tok.subst` / `evalTok_subst` — a word with its `x` and `y` slots replaced by sub-words evaluates as the word on those results. The trigonometric words are composed this way.
- `appSubToks_eval` — the token list unfolds to `appSub`, the circuit written with Lean's words; `shortSub_eq` — the shortcut is the raw subtraction whenever `exp H` is finite (not for every `EmlDir` value: an infinity at a general angle does not come back from `exp ∘ ln`); `dirCIpi_eq` — the K 21 word is `iπ` in `EmlDir` (the unscaled in-strip rotation; the scaled circuit does not use it).
- `APP_SUB_WORD` in `lib/eml/export.ts` is the same word: check 115 fails if the compiler stops emitting it, and the bridge compares it with `appSubToks` token for token.

### The calculator's other operators ([`Eml/AppOps.lean`](Eml/AppOps.lean))

With variable operands the compiler emits a single stored word for most operators, and `x + y` is `k · raw(x/k, −(y/k))` with the same scale `k` taken from `y` (263 tokens). Each word below is the compiler's own (`APP_WORDS` in `lib/eml/export.ts`; check 115 and the bridge compare them token for token), proved in `EmlDir` for all complex inputs:

- `add_correct` (`x + y`, K 263), `twoMul_correct` (`2·x`), `sq_correct` (`x² = exp(2·ln x)`, `0` included), `sqrt_correct` (principal `a ^ (1/2)`, `0` included), `exp_correct`: exactly the value.
- `mul_correct` (`x · y`) and `neg_correct` (`−x = (−1)·x`): the value up to the sign of zero, read by `valueOf` (`(−1)·0 = −0`, as in IEEE).
- `div_correct` (`x / y`) for `b ≠ 0`, up to the sign of a zero quotient; `inv_correct` (`1/x`) for `a ≠ 0`.
- `ln_correct`: the principal `Complex.log a` for `a ≠ 0`; `ln_zero_correct`: `−∞` at `0`.
- With a constant: `subOne_correct`, `addOne_correct`, `subTwo_correct` (`x − 1`, `x + 1`, `x − 2` are the unscaled rotation `rotSub(x, c)`, `appRot_finite`), `mulTwo_correct`, `divTwo_correct`, `expE_correct` (`e^x = exp(x·ln e)`), and `cube_correct` (`x³ = exp(3·ln x)`, `0` included, with the `3` word's `EmlDir` value from its certificate): exactly the value.
- `pow_correct`: `x ^ y = exp(y·ln x)` is exactly the principal `a ^ b` for `a ≠ 0`.
- Along the way: `dirEmlDiv_eq_of_ne_zero` (no half-plane condition when `a ≠ 0`), `dirEmlMul_zero_left`, `dirEmlMul_negOne_zero` (`(−1)·0 = −0`), `dirEmlMul_pos_negInf` (`r·(−∞) = ∞·e^{iπ}` for real `r > 0`), and `dirEmlMul_ipi_negZero` (`(iπ)·(−0) = +0`).
- [`Eml/CertDir.lean`](Eml/CertDir.lean): `certify_sound_dir` — a certified constant word evaluates to its certificate's value in `EmlDir` too, so certified constants can be used inside compiled circuits (`dirConst_eq`). `certifyDir` evaluates a constant bit program directly in `EmlDir`, keeping infinity phases in units of `π/2`, and returns `none` when a zero test or a phase is not decided. The boxes do decide `π`, `−iπ`, `i`, `1/2`, and `−∞`. `certifyDir` also decides `10` (`dirConst_ten`), `π` (`dirConst_pi`), and `1/2` (`half_dir`; `decide +kernel`, 2.7 s). `i`, `−i`, `2i`, and `10i` are decided only (`i_dir`, `negi_dir`, `twoi_dir`, `tenI_dir`: `(certifyDir _).isSome`, so `certifyDir_sound` applies) and are not named.
- `*_correct_toC'` (`Eml.ToCClean`, `Eml.ToCAdd`, `Eml.ToCSqrt`) reads an operand up to the sign of zero. Scaled subtraction and addition keep `≠ −0` on both operands (`sub_correct_toC`, `add_correct_toC`): a `−0` minuend or left addend paired with a zero returns `−0`, not `.finite 0`. The other `≠ −0` hypotheses are the exact forms of `twoMul` and `divTwo` (`twoMul_correct_toC`, `divTwo_correct_toC`; their `valueOf` forms `twoMul_correct_toC'` and `divTwo_correct_toC'` have none) and the infinite-output cases (`ln`, `inv`, division by `0`, `pow` at `0`). `exp_correct_toC` accepts `−0`.
- Composed from those words with `Tok.subst`: `sigma_correct`, `sinh_correct'`, `cosh_correct'`, `artanh_correct`, `arcosh_correct`, `sin_correct`, `cos_correct`, `tan_correct`, `tanh_correct`, and `arctan_correct`. `sinh_correct'` and `cosh_correct'` hold for every `a`. `i` is `dirCI_eq_I` (`exp(iπ/2)`). `arctan_correct` is the word's formula. On `{iy : y > 1}` that value is `Complex.arctan` and Annex G `catan(+0 + iy)` (`arctanToks_upper_annexG`). On `{iy : y < −1}` it is Annex G `catan(−0 + iy)`, and `Complex.arctan (iy)` (Annex G `catan(+0 + iy)`) is that value plus `π` (`complex_arctan_ofImag_lt_neg_one`, `arctanToks_lower_eq_complex_sub_pi`). `arccos_value_eq_ext` and `extEmlArccos_eq_word` derive `hsum`, so the arccos value is the `InverseTrig` formula. The compiled words `asinToks`, `acosToks`, and `asinhToks` are the flat `substFlat` expansions of those `Tok.subst` builders (`asinToks_flat`, `acosToks_flat`, `asinhToks_flat`; `acosToks` substitutes `π/2` and the `arcsin` word into `x − y`) and evaluate to the `InverseTrig` formulas (`asinToks_linked`, `acosToks_linked`, `asinhToks_linked`, and `*_eq_extEml`).

### Long words from proved words ([`Eml/AppWords.lean`](Eml/AppWords.lean))

`Computes x y w v` says the word `w` evaluates to `v`; `Computes.subst` turns a proved template (`mulToks`, `sqrtToks`, the `x − y` word, …) with proved operands into a proved word, through `evalTok_subst`. The builders `mulW`, `sqrtW`, `addW`, `subW`, `lnW`, … build the compiler's words this way, so a word of 300,000 tokens is proved from a one-line expression and the kernel never evaluates a long list. A `@[csimp]` lemma runs `Tok.subst` as a `flatMap` in compiled code, and `toksString` prints a word, for the bridge's `#eval`.

### `avg`, `hypot`, `log(b, x)`, `abs` ([`Eml/AppMore.lean`](Eml/AppMore.lean))

`avg_correct` (`(x + y)·½`, 699 tokens: `(a + b)/2` up to the sign of zero), `hypot_correct` (`√(x·x + y·y)`, 921: exactly the principal `(a² + b²)^(1/2)` for all inputs; `hypot_real_correct`: `√(x² + y²)` on reals), `logBase_correct` (`ln x / ln y`, 29: `log a / log b` for `a, b ≠ 0`, `log b ≠ 0`), and `abs_correct` / `abs_real_correct` (`√(x·x)`, 59: the principal `√(a·a)` everywhere, **`|x|` on reals**). `|z|` of a complex `z` is not an EML function: it is analytic nowhere, and a word is analytic away from its cuts, so the calculator's `abs`, `min` and `max` refuse a value with a proved imaginary part.

### `arcsin`, `arccos`, `arsinh` ([`Eml/AppAsin.lean`](Eml/AppAsin.lean))

For a variable the compiler builds `S = √(1 − x)·√(1 + x)` (with `1 − x = (−1)·(x − 1)` and the short `x ∓ 1` words `eml(ln x, e^{±1})`), `z = Log(i·x + S) + 10i` (the unscaled rotation), `σ = √(z·z)/z`, and `arcsin x = (−i·σ)·Log(σ·(i·x) + S)`: 24,503 tokens. `arccos x = π/2 − arcsin x` is 319,227 tokens (the `x − y` word repeats its operand) and `arsinh x = −i·arcsin(i·x)` is 38,197, all built with `Eml.AppWords`.

- `asin_correct`: **for every complex `a`** the circuit is `−i·Log(i·a + √(1 − a)·√(1 + a))` (Kahan's principal arcsin), up to the sign of zero. `σ` is `±1` (`cpow_half_mul_self_of_im_pos`); when it is `−1` the circuit takes `Log` of the reciprocal, the same value because `Re S ≥ 0` (`re_kahanS_nonneg`, `log_eq_neg_log_of_mul_eq_one`). `√(−0) = 0` at `a = 1` (`dirEmlSqrt_negZero`).
- `sin_asin_value`: it inverts `sin` everywhere. `asin_real_correct`: **on `[−1, 1]` it is `Real.arcsin`**. `asin_real_gt_one`: for real `x > 1` it is `π/2 − i·log(x + √(x² − 1))`, the value from below the cut (mpmath's).
- `acos_correct`, `cos_acos_value`, `acos_real_correct` (**`Real.arccos` on `[−1, 1]`**), with the K = 91 `π` word `exp(−(iπ/2 − ln(iπ)))` (`dirCPi_eq`).
- `asinh_correct`: `Log(a + √(1 − i·a)·√(1 + i·a))` for every `a`, `sinh_asinh_value`, and `asinh_real_correct`: **`Real.arsinh` on reals**. `kahanS_eq_cpow` identifies Kahan's product of square roots with `√(1 − a²)`, so `asinToks_eq_extEml`, `acosToks_eq_extEml`, and `asinhToks_eq_extEml` are the `InverseTrig` words. On the imaginary cut, `asinhToks_pos_imag_annexG` is Annex G `casinh(+0 + yi)` for `y > 1`, and `asinhToks_neg_imag_annexG` is `casinh(−0 − ti)` for `t > 1`.

### `min`, `max` for reals ([`Eml/AppMinMax.lean`](Eml/AppMinMax.lean))

`min x y = ((x + y) − √((x − y)²))·½` (16,681 tokens) and `max` with `+` (16,771): `min_real_correct`, `max_real_correct`, **`min x y` and `max x y` on reals**, up to the sign of zero.

The five long words are pinned by length and hash in `lib/eml/appLongWords.ts` (check 115); the bridge writes the compiler's words out and Lean compares the lists it builds with them, token for token.

### Proof-carrying certificates ([`Eml/Cert.lean`](Eml/Cert.lean), [`Eml/CertSym.lean`](Eml/CertSym.lean), [`Eml/CertBox.lean`](Eml/CertBox.lean), [`Eml/CertExt.lean`](Eml/CertExt.lean))

`Eml.Cert.certify : List Bool → Option Sym` evaluates a constant program symbolically, and `certify_sound` (proved once) gives both `evalRpn (1 : ℂ) eml bits [] = some [s.denote]` and the same finite value in `EmlExt`, with every `ln` argument proved nonzero. A circuit is then certified by `certify_sound (by decide)`, with no per-circuit proof.

- Structural rules: integer and `kiπ` arithmetic, `exp(ln u) = u` for provably nonzero `u`, `exp(a ± kiπ) = ±exp a`, `ln(exp u) = u` in the strip, `ln(−u) = ln u − iπ` for positive real `u`, and subtraction rules that keep `iπ` multiples outermost.
- `Eml.CertBox`: `bnd s` gives integer fixed-point bounds (scale `2^48`) on the real and imaginary parts, proved by `bnd_sound`. `e` and `π` come from Mathlib's decimal bounds, `exp` on real boxes from `(1 ± x/2^16)^(±2^16)` with outward-rounded squarings, and `ln` from `1 − 1/x ≤ log x ≤ x − 1` (the fallback behind the sharp logarithm in `CertBoxC`). The checker uses boxes to prove values nonzero (`e − exp e`, `exp(e − ln 2) − exp e`), positive or negative real, or inside the strip. All of it is `Int` arithmetic, so the kernel evaluates it.
- `Eml.CertBoxC`: interval product (`imul`) and quotient (`idiv`), the clamp into `[-1, 1]`, fuelled square-root bounds on a box's modulus, the sharp logarithm `lnSLo` / `lnSHi` (a bisection is kept only when `expHi` / `expLo` certify it), cosine and sine at one point (`trigPt_sound`, `|fx t| ≤ 4`), cosine and sine on an interval (`trigI_sound`), and arcsin bounds (`fx_asinLo_le`, `arcsin_le_fx_asinHi`). `trigI` reduces by an integer multiple of `2π`; when the reduced endpoint is outside `[-4, 4]` the box is the trivial `[-1, 1]`. The arcsin bisection is kept only when `trigPt` certifies the sine comparison, and otherwise falls back to `±π/2`. `arg_box` bounds the argument on a box off the nonpositive real axis. `bExp` and `bLn` use those bounds for a nonzero imaginary part, and the real logarithm is the sharp bisection `lnSLo` / `lnSHi`. Trig uses `KH = 4` and scale `2^64`, which divides `D · 2^KH` evenly. The checker now decides every closed stored word, including `π` in `EmlExt` and `−iπ` without `ln 0` in `ℂ`. `dirConst_ten` and `dirConst_pi` are the named certificates of `10` and `π`. `rLn` also handles `ln(−exp u) = u ∓ iπ` whenever `u ∓ iπ` lies in the strip `[−π, π)`.
- `Eml.CertExt`: `certifyExt` runs the same gate in `EmlExt` with `±∞` as symbols (`ln 0 = −∞` for the symbol `0`, `exp(−∞) = 0`, the `extSub` table), and `certifyExt_sound` gives `evalRpn (EmlExt.finite 1) extEml bits [] = some [x.denote]`. It agrees with `certify` wherever that succeeds.
- Coverage: all 100 closed stored words certify: 57 in `ℂ`, including `pi-strict`, `tau-strict`, `e^pi-strict`, `1/pi-strict`, `i^i-strict`, `e^i-strict`, `phi-strict`, `1/phi`, `phi^2-strict`, `ln10`, `cbrt2`, `sqrt3`, `sqrt5`, `sqrt6`, `ln4`, `ln5`, `i-strict`, `-ln2-strict`, `5-strict`, `-4-strict`, `3/4`, `-3/4`, `1/4-strict`, `e^3`, `ln3`, and `-ipi-strict`, and the other 43 in `EmlExt`, including `pi` (K = 91), `tau` (K = 101), `e^pi` (K = 93), `1/pi` (K = 77), `i^i` (K = 123), `e^i` (K = 59), `cos1` (K = 173), `sin1` (K = 223), `phi` (K = 127), `1/sqrt2` (K = 63), `-i` (K = 63), `pi^2` (K = 71), and `-ipi`. Check 114 runs the TypeScript mirror; the kernel decision is in `scripts/lean-bridge-check.ts`.
- `lib/eml/leanCert.ts` is an exact port; the bridge has the kernel re-decide `certify` and `certifyExt` on 294 programs (every program with K ≤ 13 plus every closed stored word) and compares. The inspector shows an EmlExt certificate when there is no `ℂ` one, and `Copy Lean 4` emits a `certifyExt_sound (by decide)` theorem for it.

### Genuine `eml`-word transcendental, circular, hyperbolic & logistic functions ([`Eml/Transcendental.lean`](Eml/Transcendental.lean))

Every function is built solely from `eml` / `extEml` and `1` (using `cTwo`/`extCTwo` K 19 and `extCI` K 57):

- Pure `ℂ` (`ln 0`-free): `emlPow_eq` (`x ^ y`), `emlSqrt_eq` (`x ^ (1/2)`), `emlLogBase_eq` (`log x / log b`).
- Extended `EmlExt` (all `x : ℂ`, zero strip restrictions): `extEmlNeg_eq` (`-x`), `extEmlAddRot_eq` (`a + b`), `extEmlCosh_eq` (`Complex.cosh x`), `extEmlSinh_eq` (`Complex.sinh x`), `extEmlTanh_eq` (`Complex.tanh x` for `cosh x ≠ 0`), `extEmlSigma_eq` (`(1 + exp(-x))⁻¹` for `1 + exp(-x) ≠ 0`), `extEmlCos_eq` (`Complex.cos x`), `extEmlSin_eq` (`Complex.sin x`), `extEmlTan_eq` (`Complex.tan x` for `cos x ≠ 0`), `extEmlPow_eq` (`x ^ y` for `x ≠ 0, y ≠ 0`), `extEmlLogBase_eq` (`log x / log b` for `b ≠ 0, x ≠ 0, log b ≠ 0`).

### Inverse trig & inverse hyperbolic `eml` words & branch cuts ([`Eml/InverseTrig.lean`](Eml/InverseTrig.lean))

Built purely from `extEml` and `.finite 1` (zero smuggled constants):

- `extEmlArtanh_eq`, `tanh_artanh`, and branch-cut theorems `extEmlArtanh_ofReal_gt_one` (`x > 1`) and `extEmlArtanh_ofReal_lt_neg_one` (`x < -1`), matching `mpmath` and `README.md`.
- `extEmlArctan_eq`, `tan_arctan`, and branch-cut theorems `extEmlArctan_ofImag_gt_one` (`y > 1`), `extEmlArctan_ofImag_lt_neg_one` (`y < -1`), and `extEmlArctan_neg_two_I`. On that lower ray the word is Annex G `catan(−0 + iy)` (`annexGCatan y .neg`); `Complex.arctan` is the `+0` bank, one period higher (`annexGCatan_pos_eq_complex`, `annexGCatan_neg_eq_complex_sub_pi`). `annexGCasinh` is the same real-zero choice for `casinh` past `±i`.
- `extEmlArsinh_eq` / `sinh_arsinh`, `extEmlArcosh_eq` / `cosh_arcosh`, `extEmlArcsin_eq` / `sin_arcsin` + `extEmlArcsin_ofReal_gt_one` (`x > 1`), `extEmlArccos_eq` / `cos_arccos` + `extEmlArccos_ofReal_gt_one` (`x > 1`) and `extEmlArccos_two`.

### Ball-engine arithmetic soundness ([`Eml/BallSoundness.lean`](Eml/BallSoundness.lean))

Soundness of the ball engine's midpoint-radius arithmetic (`lib/eml/ball-engine.ts`) with directed rounding (centers within `err`, radii rounded upward, lower bounds rounded downward):

- Real and complex balls (`RBall`, `CBall`), exact points, directed rounding (`RBall.ofRounded`), and strict sign / zero-exclusion predicates (`RBall.pos_of_lt_v`, `RBall.neg_of_v_lt_neg`, `CBall.ne_zero_of_re_or_im`).
- Arithmetic with directed rounding: `RBall.neg_sound`, `RBall.add_sound`, `RBall.sub_sound`, `RBall.mul_sound`, `RBall.inv_sound`, `RBall.div_sound` / `RBall.div_sound_of_lower`, `RBall.sqrt_sound`, `CBall.neg_sound`, `CBall.add_sound`, `CBall.sub_sound`, `CBall.mul_sound`, `CBall.sq_sound`, `CBall.div_sound` (away from 0 via `0 < dist ≤ b.distZero`), and candidate merging `RBall.unite_sound` / `CBall.unite_sound`.
- Complex `exp` (`CBall.exp_sound`): proves `‖exp (c + δ) − exp c‖ ≤ exp (Re c) · expStretchFactor d` with the engine's exact split `d · (1 + d)` for `d ≤ 1` and `d · exp d` for `d > 1` (`exp_sub_one_le_mul_one_add`, `exp_sub_one_le_mul_exp`, `norm_exp_sub_exp_le_stretchFactor`).
- Complex `lowerLog` (`CBall.ln_offCut_sound`, `CBall.abs_log_norm_sub_le`, `lowerLog_im_cut_candidates`): proves the lower bound `distZero = max(|x| − rx, |y| − ry, ‖c‖ − ρ) ≤ ‖z‖`, the off-cut MVT bound `‖lowerLog z − lowerLog c‖ ≤ ρ / dist`, and the cut-straddling two-candidate enclosure `[-π, -π + 1.6·imMax/dist] ∪ [π − 1.6·imMax/dist, π]`.
- Gate, candidate-set, circuit & readout soundness: `eml_gate_sound` (`eml x y = exp x − lowerLog y`), candidate-set containment `ContainsAny` (`ContainsAny_unite`, `gateBalls`, `ContainsAny_gate`), full structural induction over EML syntax trees (`EmlTree.eval_ball_sound`, `EmlTree.eval_gateBalls_sound`), certified zero-bound readout (`RBall.zero_bound_sound`), and monotone-rounding certification (`RBall.monotone_rounding_sound`, `ContainsAny_monotone_rounding_re/im`, `EmlTree.eval_ball_rounding_re/im`).

### Complex `cpow` / `sqrt` balls & `ball-elem.ts` error bounds ([`Eml/BallElemSoundness.lean`](Eml/BallElemSoundness.lean))

Soundness of complex power / principal square root balls off the branch cut and the fixed-point elementary-function algorithms in `lib/eml/ball-elem.ts`:

- Complex `cpow` & principal `sqrt` off the cut: `RBall.half_sound`, `CBall.half_sound`, `CBall.ne_zero_of_offCut`, `cpow_eq_exp_mul_lowerLog`, `CBall.cpow_composed_sound`, `CBall.cpow_sound` (`exp (y * lowerLog x)` with directed rounding), `CBall.sqrt_composed_sound`, `CBall.norm_sqrt_sub_center_le` (`‖z^(1/2) − c^(1/2)‖ ≤ √‖c‖ · expStretchFactor (radSum / dist)`), and `CBall.sqrt_offCut_sound`.
- Fixed-point rounding, truncation & shift errors (`ball-elem.ts:20-21, 51, 153`): `truncInt`, `abs_truncInt_sub_lt_one`, `abs_truncInt_le_abs`, `fixedFloor_err_lt` / `fixedFloor_err_le`, `fixedTrunc_err_lt` / `fixedTrunc_err_le`, `int_ediv_eq_floor`, `fixedShift_err_lt` / `fixedShift_err_le`, `fixedMulShift_err_lt`, and `fixedDiv_err_lt`.
- Integer square root `isqrt` (`ball-elem.ts:79-94`): `eq_nat_sqrt_of_sq_le_lt`, `isqrt_iff_sq_le_lt`, Newton step `newtonStep`, AM-GM invariant `nat_sqrt_le_newtonStep`, strict descent `newtonStep_lt_of_sqrt_lt`, stopping condition `eq_nat_sqrt_of_newton_stop`, full terminating loop `newtonSqrtAux_eq_sqrt`, and fixed-point sqrt error `fixedSqrt_err_bounds`.
- Taylor tail bounds, constant identities & range-reduction error bounds:
  - General Leibniz alternating series remainder (`alternating_partial_sum_bounds`, `alternating_series_tail_le`).
  - `atanInv` / `Real.arctan` unconditional Taylor tail (`arctan_taylor_tail_le`, `atanInv_tail_le`) and Machin's formula `machin_pi` (`π = 16·arctan(1/5) − 4·arctan(1/239)`).
  - `atanhInv` / `atanh` geometric tail (`atanh_taylor_tail_le`, `atanh_taylor_tail_le_of_half` with `4/3` factor on `|u| ≤ 1/2`, `atanhInv_tail_le`) and `log_two_eq_two_atanh_third` / `log_ten_eq_three_log_two_add_atanh_ninth`.
  - `fastExp` Taylor tail (`exp_taylor_tail_le`), range reduction (`exp_range_reduction`), exact halving/squaring amplification (`pow_rel_err_le`, `exp_halving_squaring_err_exact`), and noisy per-step rounded squaring amplification (`iterated_sq_noisy_rel_err`, `iterated_sq_factor_le_exp`, `fastExp_squaring_err`, matching `ball-elem.ts:165-175`).
  - `fastLn` range reduction (`fastLn_range_reduction`) and iterated-sqrt logarithmic error accumulation (`fastLn_iterated_sqrt_log_err`, matching `ball-elem.ts:215-224`).

### Inverse trig / hyperbolic ball enclosures & branch-cut tests ([`Eml/BallInvSoundness.lean`](Eml/BallInvSoundness.lean))

Soundness of the direct inverse-function enclosures and outward-rounded branch-cut tests in `lib/eml/ball-inv.ts` (`asin`, `acos`, `acosh`, `atanh`, and `atan` on its imaginary cuts):

- Complex branch definitions (`invAsin`, `invAcos`, `invAcosh`, `invAtanh`), exact special values at `0, ±1`, right-inverse identities (`sin_invAsin`, `cos_invAcos`, `cosh_invAcosh`, `tanh_invAtanh`), and cut-value formulas (`invAsin_ofReal_gt_one`, `invAcos_ofReal_gt_one`, `invAcosh_ofReal_gt_one`, `invAcosh_ofReal_mem_Ioo`, `invAcosh_ofReal_lt_neg_one`).
- Rectangle geometry & outward-rounded `meetsCut` tests (`ball-inv.ts:62-82, 306-316`): `CBall.distToReal_le_norm` / `CBall.distDown_rounded_le` (`distDown`), `CBall.norm_le_maxDistToReal` (`distUp`), `CBall.norm_sub_center_le_deltaDiag` (`deltaUp`), `CBall.touchesReal_of_contains`, and outward-rounded cut exclusion (`CBall.not_onAsinCut_of_meetsCut_false`, `CBall.not_onAcoshCut_of_meetsCut_false`).
- Slit-plane membership & off-cut complex derivatives (`invAsin_arg_mem_slitPlane`, `invAcosh_arg_mem_slitPlane`, `hasDerivAt_invAsin`, `hasDerivAt_invAcos`, `hasDerivAt_invAcosh`, `hasDerivAt_invAtanh`) with exact Lipschitz constants `(d₊ d₋)^(-1/2)` and `(d₊ d₋)^(-1)`, yielding directed-rounding off-cut soundness (`CBall.invAsin_offCut_sound`, `CBall.invAcos_offCut_sound`, `CBall.invAcosh_offCut_sound`, `CBall.invAtanh_offCut_sound`).
- On-cut real-axis Lipschitz bounds (`acoshReal_lip`, `acosReal_lip`, `halfLog_ratio_lip_gt_one`, `halfLog_ratio_lip_lt_neg_one`) and two-candidate cut-straddling soundness (`CBall.inv_cutStraddle_containsAny`).
- Branch-point Hölder disc bound `hoelderBound R = 2 · arcsin(√(R / 2))` (`ball-inv.ts:84-90, 227-250`): proves `hasDerivAt_hoelderBound`, variable-bound vector MVT (`norm_image_sub_le_of_norm_deriv_le_fun`), Hölder bounds near `±1` (`invAsin_hoelder_one`, `invAcos_hoelder_one`, `invAsin_hoelder_neg_one`, `invAcos_hoelder_neg_one`, `invAcosh_hoelder_one`), and directed-rounding ball soundness (`CBall.invAcos_hoelder_one_sound`, `CBall.invAsin_hoelder_one_sound`, `CBall.invAcosh_hoelder_one_sound`).
- Imaginary branch-cut `atan` enclosures (`CBall.atan_imagCut_above_sound`, `CBall.atan_imagCut_below_sound`) with outward-rounded endpoints and sound distance `gap ≤ |y0| - ry - 1`.

### Taylor power-series enclosures & `asinAsym` ([`Eml/BallSeriesSoundness.lean`](Eml/BallSeriesSoundness.lean))

Soundness of the near-zero Taylor enclosures (`lib/eml/ball-series.ts`) for all 9 elementary functions on `‖z‖ ≤ 1/2` and the asymptotic `asinAsym` (Theorem A) tail bounds for `|z| ≥ 2`:

- Rectangle `L¹` radius & generic power-series `(T) + (D) + (R)` bounds: `CBall.rho0`, `CBall.rhoMax`, `CBall.norm_center_le_rho0`, `CBall.norm_le_rhoMax`, `powerSeries`, `powerSeriesPartial`, `powerSeries_summable`, `norm_powerSeries_le`, truncation tail `powerSeries_trunc_err_le` (`ρ^(N+1)/(1-ρ)`), rectangle propagation `powerSeries_prop_err_le` (`δ·ρ^(m-1)·(m+1)/(1-ρ)^2`), directed-rounding `CBall.seriesEnclose_sound`, and zero-center fast path `CBall.seriesEnclose_zero_center_sound`.
- Real-line & pure-imaginary-line exactness (`ball-series.ts:46-48, 206-209`): `powerSeries_im_zero_of_real`, `powerSeries_im_zero_of_imag_even`, `powerSeries_re_zero_of_imag_odd`, and `CBall`-level wrappers `CBall.seriesEnclose_imZero_real_sound`, `CBall.seriesEnclose_imZero_imag_even_sound`, `CBall.seriesEnclose_reZero_imag_odd_sound`.
- Termwise complex power-series differentiation on `‖z‖ < 1` (`hasDerivAt_powerSeries`, `eq_zero_of_hasDerivAt_zero_on_ball`).
- All 9 coefficient sequences with `|c_n| ≤ 1` (`sinCoeff`, `sinhCoeff`, `cosm1Coeff`, `negcosm1Coeff`, `atanhCoeff`, `arctanCoeff`, `arcsinCoeff`, `tanCoeff` via ODE recurrence `y' = 1 + y²`, `tanhCoeff`), exact `powerSeries_*` identities (`powerSeries_sinh`, `powerSeries_sin`, `powerSeries_cosm1`, `powerSeries_negcosm1`, `powerSeries_invAtanh`, `powerSeries_invArctan`, `powerSeries_invAsin`, `powerSeries_tan`, `powerSeries_tanh`), and all 9 directed-rounding `CBall.seriesEnclose_*_sound` corollaries on `ρ ≤ 1/2`.
- Asymptotic `asinAsym` (Theorem A) for `|z| ≥ 2`: negative cut formula `invAsin_ofReal_lt_neg_one`, real log & ray tails `asinAsym_real_log_tail`, `asinAsym_real_pos_tail`, `asinAsym_real_neg_tail` (`≤ 1 / (2 x²)`), and complex square-root/log tail `asinAsym_complex_tail` (`‖(1 + s)/2 - 1‖ ≤ 1 / (2 ‖z‖²)` and `‖log ((1 + s)/2)‖ ≤ 1 / ‖z‖²`).

### Trigonometric, argument-reduction & closed-image ball rules ([`Eml/BallTrigSoundness.lean`](Eml/BallTrigSoundness.lean))

Soundness of trigonometric range reduction, `atan2` argument reduction, rational `π`-multiple wrapping/axis reductions, and closed-image rules R/I (`lib/eml/ball-elem.ts`, `lib/eml/ball-engine.ts`; 90 public theorems + 7 private helper theorems in this module):

- `qWrap` (`ball-engine.ts:85-91, 974-978`): `qWrapNum_bounds`, `qWrapRat_mem_Ico`, `qWrap_mem_Ico`, `qWrap_eq_sub_two_mul`, `qWrap_eq_self_iff`, `qWrap_idem`, `exp_qWrap_eq`, `lowerLog_exp_qWrap`, and `lowerLog_exp_qWrap_rat` (`lowerLog (exp(a + i q π)) = a + i (qWrap q) π`).
- `axisTrig` (`ball-engine.ts:675-681, 911-939`): `axisCos`, `axisSin`, `real_cos_int_mul_pi_div_two`, `real_sin_int_mul_pi_div_two`, `axisTrig_of_rat_div`, `exp_axis_eq`, `RBall.axisScale_contains`, `CBall.axisTrig_exact_sound`, `CBall.axisTrig_exp_sound`, and `CBall.axisTrig_mag_sound`.
- `fastCosSin` (`ball-elem.ts:259-321`, `ball-engine.ts:431-438`): `cos_sin_quadrant_reduce`, `reduceAngle_err_le` (`ε_θ + |q|·ε_π + ε_r`), global 1-Lipschitz bounds (`abs_cos_sub_cos_le`, `abs_sin_sub_sin_le`), alternating Taylor tails (`cos_taylor_tail_le`, `sin_taylor_tail_le` on `|h| ≤ 1`), exact halving (`cos_sin_halving_iter`), noisy `3^s` double-angle error amplification (`double_angle_step_err`, `double_angle_noisy_err`), `fastCosSin_err_le`, and `CBall.cosSin_sound`.
- `fastAtan2` (`ball-elem.ts:348-406`, `ball-engine.ts:470-473`): `arg_scale_pos`, quadrant formulas (`arg_of_re_pos`, `arg_of_re_neg_im_pos`, `arg_of_re_neg_im_neg`, `arg_of_re_zero_im_pos`, `arg_of_re_zero_im_neg`), octant symmetry (`arctan_add_arctan_inv_pos`, `arctan_add_arctan_inv_neg`), `arg_sign_of_im_ne_zero`, `fastAtan2_tiny_ratio_err`, float-seeded rotation (`fastAtan2_rot_tan_eq`), branch-cut sign safety (`fastAtan2_seed_eq_arg` ruling out `±2π` wraparound), `abs_arctan_sub_arctan_le`, `div_err_le`, `fastAtan2_err_le`, and `CBall.atan2_offCut_sound`.
- `applyMeanings` Rule R & Rule I (`ball-engine.ts:1525-1619`): `CBall.snapImZero_sound`, `CBall.snapReZero_sound`, `ContainsAny_snapImZero`, `ContainsAny_snapReZero`, exact real-axis (`exp`, `sin`, `cos`, `tan`, `sinh`, `cosh`, `tanh`, `atan`, `asinh`, `ln`, `sqrt`, `asin`, `acos`, `atanh`, `pow`, plus pure-imaginary `cos`/`cosh`) and imaginary-axis (`sin`, `sinh`, `tan`, `tanh`, `asin`, `atanh`, `asinh`, `atan`, plus negative-real `sqrt`) preservation lemmas, and end-to-end `MeaningFn.ruleR_im_zero`, `MeaningFn.ruleI_re_zero`, `ContainsAny_applyMeanings_ruleR`, and `ContainsAny_applyMeanings_ruleI`.

### Gaussian-rational lane ([`Eml/GaussianLane.lean`](Eml/GaussianLane.lean))

Exact `ℚ[i]` semantics of the arithmetic lane in `lib/eml/gaussian-lane.ts` (`gaussianArith` in `lib/eml/facts.ts`). A circuit has rational leaves, an `i` leaf, and `add`, `sub`, `mul`, `div`, `neg` (`0 − x`), `inv` (`1 / x`), `sq`, and `dbl` (multiplication by `2`, the `mulTwo` / `twoMul` case). `evalG` returns `none` on division or inversion by zero.

- Field embedding: `embed_add`, `embed_sub`, `embed_neg`, `embed_mul`, `embed_inv`, `embed_div`, `embed_eq_zero`, and `normSq_eq_zero` (a sum of rational squares vanishes only at the origin).
- `evalC_eq_embed`: if `evalG c = some g`, the same circuit evaluated in `ℂ` equals `embed g`. `evalC` is the complex field circuit the EML arithmetic words denote.
- Half-even rounding to `k` decimal places: `roundHalfEven_half` (a tie `n + 1/2` rounds to the even integer; `even_roundHalfEven_half`), `roundHalfEven_intCast`, `roundHalfEvenDecimal_eq_of_int` (a multiple of `10^(−k)` is fixed), and `abs_sub_roundHalfEvenDecimal_le` (`|q − round(q)| ≤ (1/2) · 10^(−k)`, also after casting to `ℝ`).

### Unit-circle zero part ([`Eml/ZeroPart.lean`](Eml/ZeroPart.lean))

Conjugate symmetry for the identities `lib/eml/zero-part.ts` uses when a part is exactly zero. For real `x`, `conj (exp(i x)) = exp(−i x)`, so the Euler formulas are fixed by conjugation and therefore real:

- `eulerCos_im`: `((exp(i x) + exp(−i x)) / 2).im = 0`, and `eulerCos_eq_cos`.
- `eulerSin_im`: `((exp(i x) − exp(−i x)) / (2 i)).im = 0`, and `eulerSin_eq_sin`.
- `tan_ofReal_im` for `cos x ≠ 0`, `sinh_ofReal_real`, `cosh_ofReal_real`, `cosh_ofReal_ne_zero` (no real pole), and `tanh_ofReal_im`.
- The EML words agree: `extEmlCos_ofReal_im`, `extEmlSin_ofReal_im`, `extEmlTan_ofReal_im`, `extEmlSinh_ofReal_im`, `extEmlCosh_ofReal_im`, `extEmlTanh_ofReal_im`, `extEmlCos_ofReal_eq_euler`, and `extEmlSin_ofReal_eq_euler`.
- Unit circle: `norm_exp_mul_I` (`|exp(i x)| = 1`), `log_re_of_norm_one`, and `lowerLog_re_of_norm_one` (real part `0` on and off the cut), so `lowerLog_exp_mul_I_re`. `eulerCos_sq_add_eulerSin_sq` is the Pythagorean reduction `cos² + sin² = 1`.

### Binary encoding, Raney's Cycle Lemma, Catalan counting & minimality bounds

- [`Eml/Binary.lean`](Eml/Binary.lean) & [`Eml/BinaryAlgebra.lean`](Eml/BinaryAlgebra.lean) — Pure inductive proofs of Dyck-prefix validity (`valid_one`, `valid_e`, `valid_zero`, `valid_append_0xc`, `valid_eml_combine`, `valid_program_starts_true`, `valid_program_odd_length`, `evalRpn_append_0xc`), suffix-free coding (`valid_suffix_free`), Tamari order monotonicity (`tamari_bitsToNat_lt`), infinite positive-integer family (`evalRpn_intProgramBits`), strict `ln 3` (`evalRpn_ln3Bits`), and projective Möbius circumfixes (`wrapMobiusHalf_eq`, `wrapMobiusNeg_eq`, and the Δ = 14 opcodes `wrapMobiusSub_eq` for `x/(x-1)` and `wrapMobiusOneMinus_eq` for `x/(1-x)`).
- [`Eml/TreeBijection.lean`](Eml/TreeBijection.lean) — Full bijection `treeEquivValidProgram : EmlTree ≃ { p : List Bool // IsValidProgram p }` (`toRpn_valid`, `toRpn_length`, `evalRpn_toRpn`, `toRpn_injective`, `fromRpn`, `toRpn_fromRpn`, `fromRpn_toRpn`, `evalRpn_eq_eval_fromRpn`).
- [`Eml/CycleLemma.lean`](Eml/CycleLemma.lean) — **Raney's Cycle Lemma** (`raney_cycle_lemma`: every bitstring with `count true = count false + 1` has a unique valid cyclic rotation) and **Catalan enumeration** (`card_emlTreesOfGates`, `card_validProgramsOfGates`: exactly `catalan n` valid EML programs of length `K = 2n + 1`).
- [`Eml/RpnSoundness.lean`](Eml/RpnSoundness.lean) — Stack-depth soundness (`evalRpn_some_of_runDepth`, `valid_program_evals_singleton`) and concrete RPN stack proofs over `ℂ` (`evalRpn_0x1`, `evalRpn_0x6`, `evalRpn_0x74`, `evalRpn_append_0xc_value`).
- [`Eml/MinimalityZero.lean`](Eml/MinimalityZero.lean) — Unconditional machine-checked minimality of `0` at `K = 7` over both `ℂ` (`zero_minimal_k7`) and `EmlExt` (`ext_zero_minimal_k7`): no valid program with `K ≤ 5` evaluates to `0`.
- [`Eml/MinimalityExt.lean`](Eml/MinimalityExt.lean) — Exhaustive Catalan tree enumeration (`treesOfGates`, `treesUpTo`, `mem_treesOfGates_self`, `mem_treesUpTo`) and unconditional machine-checked lower bounds in `EmlExt` (`ln 0 = -∞`) certified via `Eml.Cert.certifyExt`, `Eml.Cert.bnd`, and coarse real-interval bounds: `negInf_minimal_k11` (all 23 programs with `K ≤ 9`), `negOne_minimal_k15` (all 197 programs with `K ≤ 13`), and `K > 13` lower bounds `two_gt_k13`, `negTwo_gt_k13`, `i_gt_k13`, `pi_gt_k13`, and `ipi_gt_k13`.

- **Four-state Annex G complex signed zeros ([`Eml/AnnexGZero.lean`](Eml/AnnexGZero.lean)).** Formalizes all four C99 Annex G complex signed zeros (`+0+0i`, `+0−0i`, `−0+0i`, `−0−0i`), signed-zero arithmetic (`(±0·i)² = −0`, axis reciprocals `1/(+0·i) = −∞i` / `1/(−0·i) = +∞i`), branch-cut bank selection with conjugate symmetry (`annexGLog`, `annexGSqrt`, `annexGAcoshReal` including lower-bank `acosh(x − 0i)` for `x < 1`), and bridges to `annexGCatan`, `annexGCasinh`, and `EmlDir`.

## What is NOT formalized

- **Four-state complex zeros inside `EmlDir`'s 32 compiled operator circuits.** `EmlDir` itself models real `−0` alongside `ℂ` (`RealZeroSign`) so the 32 compiled operator proofs stay over Mathlib's `ℂ`; the full 4-state Annex G complex signed-zero lattice and branch-cut bank selection are formalized separately in [`Eml/AnnexGZero.lean`](Eml/AnnexGZero.lean).
- **Minimality lower bounds beyond `K = 15` (`-1`) / `K > 13`** (excluding `K = 15..23` for `2`, `+iπ`, `-2`, and higher constants): these remain computer-assisted interval/tower certificates in `tools/minimality/`.
- **Floating-point error bounds / exact-mode precision thresholds**: numerical properties in `docs/rotsub.md` and `docs/known-limitations.md` are not formalized. Half-even rounding of a rational to `k` decimal places is proved in `Eml.GaussianLane` (`|q − round(q)| ≤ ½·10^(−k)`). IEEE floating-point and the ball engine's `decimal.js` rounding are not.
- *(All 102 constant/RPN records in `lib/eml/export.ts` — covering all 100 closed words in `lib/eml/best-known.json`, including `pi` K 91, `pi-strict` K 97, `tau` K 101, `e^pi` K 93, `e^pi-strict` K 99, `1/pi` K 77, `i^i` K 123, `e^i` K 59, `cos1` K 173, `sin1` K 223, `phi` K 127, `1/phi` K 127, `cbrt2` K 71, `ln10` K 81, `sqrt3` K 71, `sqrt5` K 91, `sqrt6` K 101, `1/sqrt2` K 63, `-i` K 63, `pi^2` K 71, `ln3` K 35, `ln4` K 45, `ln5` K 55, `-ipi` K 45, and `-ipi-strict` K 47 — are machine-checked in `RpnSoundness.lean`, `Records.lean`, `Extended.lean`, `MoreRecords.lean`, `Round2Records.lean`, `Round3Records.lean`, `UnaryOps.lean`, and `BinaryAlgebra.lean`, and cross-checked against the UI in CI. `lib/eml/checks/112-lean-record-coverage.ts` fails if a stored word has no theorem link or if a link's stored `lean` value disagrees with the exact engine, `scripts/lean-bridge-check.ts` proves each link's word evaluates to exactly that stored value, and `lean.yml` runs when `best-known.json` changes.)*

## Related work

[nasqret/eml-formalization](https://github.com/nasqret/eml-formalization) proves functional completeness for the paper's primitives and upper bounds on several K counts (code under Apache-2.0, prose under CC BY-SA 4.0). It uses Mathlib's principal logarithm, and it has no exact records and no Schanuel-conditional results.

## Building and auditing locally

With [elan](https://github.com/leanprover/elan) installed:

```bash
cd formal/lean
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

Every push or pull request touching `formal/lean/` or `.github/workflows/lean.yml` runs `lake exe cache get`, `lake build`, and the `AxiomCheck.lean` axiom audit in CI.
