/-
  Machine-checked Lean 4 + Mathlib semantics for the vargolf / vargolf2
  unary bit-opcodes and compressed multi-use operator circuits.

  Zero `sorry`, zero custom axioms.

  1-use unary bit-opcodes (valid binary program wrappers `prefix ++ p ++ suffix`):
  - `wrapOneMinusBits`       (Δ = 10, strict `ℂ`):   `1 - v` on `Im v ∈ [-π, π)`
  - `wrapLogitBits`          (Δ = 12, strict `ℂ`):   `-lowerLog ((1 - v) / v)` on `v ≠ 0, 1`
                                                     (`log (v / (1 - v))` on real `(0, 1)`)
  - `wrapLn1pBits`           (Δ = 24, strict `ℂ`):   `Complex.log (1 + v)` on `Im v ∈ (-π, π)`
  - `wrapSoftplusStrictBits` (Δ = 26, strict `ℂ`):   `Complex.log (1 + exp v)` on `Im (exp v) ∈ (-π, π)`
  - `wrapSoftplusLn0Bits`    (Δ = 24, `EmlExt`):     `Complex.log (1 + exp v)` globally (`1 + exp v ≠ 0`)
  - `wrapXDiv1pXStrictBits`  (Δ = 30, strict `ℂ`):   `v / (1 + v)` globally (`v ≠ 0, 1 + v ≠ 0`)
  - `wrapSigmaStrictBits`    (Δ = 32, strict `ℂ`):   `1 / (1 + exp (-v))` globally (`1 + exp (-v) ≠ 0`)

  Multi-use unary and binary operator circuits (`evalTok` over `ℂ`):
  - `sigmaStrictToks` (K = 33, strict 1-use global): `1 / (1 + exp (-a))` (15.2× shorter than K = 503)
  - `cubeStrictToks`  (K = 25, strict):              `a ^ 3`
  - `sinhStrictToks`  (K = 57, strict):              `Complex.sinh a`
  - `exSubEyToks`     (K = 7, strict):               `exp a - exp b`
  - `avgStrictToks`   (K = 53, strict):              `(a + b) / 2` (beats K = 63 `ln 0` by 10 tokens)
  - `xRootYToks`      (K = 25, strict):              `exp (Complex.log a / b)`
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Eml.Basic
import Eml.Binary
import Eml.BinaryAlgebra
import Eml.Extended
import Eml.AppSub

namespace Eml.UnaryOps

open Eml Eml.Binary Eml.BinaryAlgebra Eml.Extended Eml.AppSub

/-! ### Shared helpers -/

private theorem exp_one_im : (Complex.exp (1 : ℂ)).im = 0 := by
  rw [Complex.exp_im]; simp

private theorem exp_exp_one_im : (Complex.exp (Complex.exp (1 : ℂ))).im = 0 := by
  have h1 : Complex.exp (1 : ℂ) = ((Real.exp 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, Complex.ofReal_exp]
  rw [h1, ← Complex.ofReal_exp, Complex.ofReal_im]

private theorem neg_exp_exp_one_im : (-Complex.exp (Complex.exp (1 : ℂ))).im = 0 := by
  simp [exp_exp_one_im]

private theorem exp_one_ne_one : Complex.exp (1 : ℂ) - 1 ≠ 0 := by
  simpa using exp_one_sub_nat_ne_zero 1

private theorem eml_one_one : eml (1 : ℂ) 1 = Complex.exp 1 := cE_eq_exp_one

private theorem eml_ln_eq_log (z : ℂ) : eml (1 : ℂ) (eml (eml 1 z) 1) = Complex.log z := by
  simpa [emlLn] using emlLn_eq_log z

private theorem lowerLog_ofReal_pos_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    lowerLog ((r : ℂ) * z) = (Real.log r : ℂ) + lowerLog z := by
  have hneg_iff : isNegReal ((r : ℂ) * z) ↔ isNegReal z := by
    simp only [isNegReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(mul_neg_iff.mp h1).resolve_right (fun h => by linarith [h.1]) |>.2,
        (mul_eq_zero.mp h2).resolve_left (ne_of_gt hr)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨mul_neg_of_pos_of_neg hr h1, by rw [h2, mul_zero]⟩
  have hlog : Complex.log ((r : ℂ) * z) = (Real.log r : ℂ) + Complex.log z := by
    rw [Complex.log_mul (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)) hz, Complex.ofReal_log hr.le]
    rw [Complex.arg_ofReal_of_nonneg hr.le, zero_add]
    exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩
  by_cases h : isNegReal z
  · have h' : isNegReal ((r : ℂ) * z) := hneg_iff.mpr h
    simp only [lowerLog, h, h', ↓reduceIte, hlog]
    ring
  · have h' : ¬ isNegReal ((r : ℂ) * z) := fun hc => h (hneg_iff.mp hc)
    simp only [lowerLog, h, h', ↓reduceIte, hlog]

/-! ### Strict 21-bit `-e^e` constant (`negEEBits`) -/

/-- Strict 21-bit constant `-e^e` (`111111EEE1EE11E1EEE1E`, no `ln 0`). -/
def negEEBits : List Bool :=
  [true, true, true, true, true, true, false, false, false, true, false, false,
   true, true, false, true, false, false, false, true, false]

theorem negEEBits_valid : IsValidProgram negEEBits := rfl

theorem evalRpn_negEEBits :
    evalRpn (1 : ℂ) eml negEEBits [] = some [-Complex.exp (Complex.exp 1)] := by
  change some [eml (eml 1 (eml (eml 1 (eml (eml 1 (eml 1 (eml 1 1))) 1)) (eml (eml 1 1) 1))) 1] = _
  have hem1 : eml (1 : ℂ) (Complex.exp 1) = Complex.exp 1 - 1 := by
    unfold eml
    rw [lowerLog_exp_of_im_zero (by simp)]
  have hneg1 : eml (Complex.log (Complex.exp 1 - 1)) (eml (Complex.exp 1) 1) = -1 := by
    rw [appendExp_eq]
    unfold eml
    rw [Complex.exp_log exp_one_ne_one, lowerLog_exp_of_im_zero exp_one_im]
    ring
  rw [eml_one_one, hem1, eml_ln_eq_log, hneg1, appendExp_eq]
  unfold eml
  have hlogm1 : lowerLog (-1 : ℂ) = -(Real.pi * Complex.I) := by
    have h := lowerLog_ofReal_neg (r := (-1 : ℝ)) (by norm_num)
    simp at h
    exact h
  rw [hlogm1, sub_neg_eq_add, Complex.exp_add, Complex.exp_pi_mul_I]
  congr 2
  ring

/-! ### 1-use unary bit-opcodes (`BIT_OPCODES`) -/

/-- `1 − v` (Δ = 10, strict `ℂ`): `1110100 ++ p ++ 100`. -/
def wrapOneMinusBits (p : List Bool) : List Bool :=
  [true, true, true, false, true, false, false] ++ p ++ [true, false, false]

theorem valid_wrap_oneMinus (p : List Bool) (hp : IsValidProgram p) :
    IsValidProgram (wrapOneMinusBits p) := by
  unfold wrapOneMinusBits
  unfold IsValidProgram at hp ⊢
  simp only [List.append_assoc, runDepth_append]
  have hp' : runDepth p (0 + 1) = some (1 + 1) := runDepth_shift p 0 1 1 hp
  simp only [Nat.zero_add] at hp'
  have hpre : runDepth [true, true, true, false, true, false, false] 0 = some 1 := rfl
  rw [hpre]
  simp [hp', runDepth]

theorem evalRpn_wrap_oneMinus {α : Type} (one : α) (op : α → α → α)
    (p : List Bool) (v : α) (hp : evalRpn one op p [] = some [v]) :
    evalRpn one op (wrapOneMinusBits p) [] =
      some [op (op one (op (op one one) one)) (op v one)] := by
  unfold wrapOneMinusBits
  rw [evalRpn_append, evalRpn_append]
  have hpre : evalRpn one op [true, true, true, false, true, false, false] [] =
      some [op one (op (op one one) one)] := rfl
  rw [hpre]
  dsimp only
  have hp' := evalRpn_shift one op p [] [v] [op one (op (op one one) one)] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']
  rfl

theorem wrapOneMinus_eq {v : ℂ} (h1 : -Real.pi ≤ v.im) (h2 : v.im < Real.pi) :
    eml (eml 1 (eml (eml 1 1) 1)) (eml v 1) = 1 - v := by
  have hc0 : eml (1 : ℂ) (eml (eml 1 1) 1) = 0 := by
    rw [eml_one_one, appendExp_eq]
    unfold eml
    rw [lowerLog_exp_of_im_zero exp_one_im, sub_self]
  rw [hc0, appendExp_eq]
  unfold eml
  rw [Complex.exp_zero, lowerLog_exp h1 h2]

theorem evalRpn_wrap_oneMinus_value (p : List Bool) (v : ℂ)
    (hp : evalRpn (1 : ℂ) eml p [] = some [v])
    (h1 : -Real.pi ≤ v.im) (h2 : v.im < Real.pi) :
    evalRpn (1 : ℂ) eml (wrapOneMinusBits p) [] = some [1 - v] := by
  rw [evalRpn_wrap_oneMinus (1 : ℂ) eml p v hp, wrapOneMinus_eq h1 h2]

/-- `logit` (`−lowerLog((1 − v)/v)`, Δ = 12, strict `ℂ`): `11 ++ p ++ 0110101000`. -/
def wrapLogitBits (p : List Bool) : List Bool :=
  [true, true] ++ p ++ [false, true, true, false, true, false, true, false, false, false]

theorem valid_wrap_logit (p : List Bool) (hp : IsValidProgram p) :
    IsValidProgram (wrapLogitBits p) := by
  unfold wrapLogitBits
  unfold IsValidProgram at hp ⊢
  simp only [List.append_assoc, runDepth_append]
  have hp' : runDepth p (0 + 2) = some (1 + 2) := runDepth_shift p 0 2 1 hp
  simp only [Nat.zero_add] at hp'
  have hpre : runDepth [true, true] 0 = some 2 := rfl
  rw [hpre]
  simp [hp', runDepth]

theorem evalRpn_wrap_logit {α : Type} (one : α) (op : α → α → α)
    (p : List Bool) (v : α) (hp : evalRpn one op p [] = some [v]) :
    evalRpn one op (wrapLogitBits p) [] =
      some [op one (op (op one v) (op (op (op one one) one) one))] := by
  unfold wrapLogitBits
  rw [evalRpn_append, evalRpn_append]
  have hpre : evalRpn one op [true, true] [] = some [one, one] := rfl
  rw [hpre]
  dsimp only
  have hp' := evalRpn_shift one op p [] [v] [one, one] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']
  rfl

theorem wrapLogit_eq {v : ℂ} (hv : v ≠ 0) (hv1 : 1 - v ≠ 0) :
    eml 1 (eml (eml 1 v) (eml (eml (eml 1 1) 1) 1)) = -lowerLog ((1 - v) / v) := by
  rw [mobiusKernel_eq hv]
  set ee : ℂ := Complex.exp (Complex.exp 1)
  have hB : ee / v - ee = ee * ((1 - v) / v) := by
    field_simp [hv]
  rw [hB]
  unfold eml
  have hpos : (0 : ℝ) < Real.exp (Real.exp 1) := Real.exp_pos _
  have hee_real : ee = ((Real.exp (Real.exp 1) : ℝ) : ℂ) := by
    simp only [ee]
    rw [← Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_exp]
  have hq : (1 - v) / v ≠ 0 := div_ne_zero hv1 hv
  rw [hee_real, lowerLog_ofReal_pos_mul hpos hq, Real.log_exp]
  rw [← Complex.ofReal_one, Complex.ofReal_exp]
  ring

theorem evalRpn_wrap_logit_value (p : List Bool) (v : ℂ)
    (hp : evalRpn (1 : ℂ) eml p [] = some [v]) (hv : v ≠ 0) (hv1 : 1 - v ≠ 0) :
    evalRpn (1 : ℂ) eml (wrapLogitBits p) [] = some [-lowerLog ((1 - v) / v)] := by
  rw [evalRpn_wrap_logit (1 : ℂ) eml p v hp, wrapLogit_eq hv hv1]

/-- On the open unit interval `(0, 1)`, `wrapLogitBits` computes `Real.log(x / (1 - x))`. -/
theorem wrapLogit_eq_real {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    eml 1 (eml (eml 1 (x : ℂ)) (eml (eml (eml 1 1) 1) 1)) =
      (Real.log (x / (1 - x)) : ℂ) := by
  have hx : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h0)
  have h1x : (1 : ℂ) - (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  rw [wrapLogit_eq hx h1x]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div]
  have hpos : (0 : ℝ) < (1 - x) / x := div_pos (by linarith) h0
  rw [lowerLog_ofReal_pos hpos, ← Complex.ofReal_neg, ← Real.log_inv, inv_div]

/-- `ln(1 + v)` (Δ = 24, strict `ℂ`): `11111111000100 ++ p ++ 1001000100`. -/
def wrapLn1pBits (p : List Bool) : List Bool :=
  [true, true, true, true, true, true, true, true, false, false, false, true, false, false] ++
    p ++ [true, false, false, true, false, false, false, true, false, false]

theorem valid_wrap_ln1p (p : List Bool) (hp : IsValidProgram p) :
    IsValidProgram (wrapLn1pBits p) := by
  unfold wrapLn1pBits
  unfold IsValidProgram at hp ⊢
  simp only [List.append_assoc, runDepth_append]
  have hp' : runDepth p (0 + 4) = some (1 + 4) := runDepth_shift p 0 4 1 hp
  simp only [Nat.zero_add] at hp'
  have hpre : runDepth
      [true, true, true, true, true, true, true, true, false, false, false, true, false, false] 0 =
      some 4 := rfl
  rw [hpre]
  simp [hp', runDepth]

theorem evalRpn_wrap_ln1p {α : Type} (one : α) (op : α → α → α)
    (p : List Bool) (v : α) (hp : evalRpn one op p [] = some [v]) :
    evalRpn one op (wrapLn1pBits p) [] =
      some [op one (op (op one (op one (op (op (op one (op (op one (op one (op one one))) one)) (op v one)) one))) one)] := by
  unfold wrapLn1pBits
  rw [evalRpn_append, evalRpn_append]
  have hpre : evalRpn one op
      [true, true, true, true, true, true, true, true, false, false, false, true, false, false] [] =
      some [op one (op (op one (op one (op one one))) one), one, one, one] := rfl
  rw [hpre]
  dsimp only
  have hp' := evalRpn_shift one op p [] [v]
    [op one (op (op one (op one (op one one))) one), one, one, one] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']
  rfl

theorem wrapLn1p_eq {v : ℂ} (h1 : -Real.pi < v.im) (h2 : v.im < Real.pi) :
    eml 1 (eml (eml 1 (eml 1 (eml (eml (eml 1 (eml (eml 1 (eml 1 (eml 1 1))) 1)) (eml v 1)) 1))) 1) =
      Complex.log (1 + v) := by
  have hem1 : eml (1 : ℂ) (Complex.exp 1) = Complex.exp 1 - 1 := by
    unfold eml; rw [lowerLog_exp_of_im_zero (by simp)]
  rw [eml_one_one, hem1, eml_ln_eq_log (Complex.exp 1 - 1)]
  have hmid : eml (Complex.log (Complex.exp 1 - 1)) (eml v 1) = Complex.exp 1 - 1 - v := by
    rw [appendExp_eq]; unfold eml
    rw [Complex.exp_log exp_one_ne_one, lowerLog_exp (le_of_lt h1) h2]
  rw [hmid]
  have him : (Complex.exp 1 - 1 - v).im = -v.im := by simp [exp_one_im]
  have h1p : eml 1 (eml (Complex.exp 1 - 1 - v) 1) = 1 + v := by
    rw [appendExp_eq]; unfold eml
    rw [lowerLog_exp (by rw [him]; linarith) (by rw [him]; linarith)]
    ring
  rw [h1p, eml_ln_eq_log]

theorem evalRpn_wrap_ln1p_value (p : List Bool) (v : ℂ)
    (hp : evalRpn (1 : ℂ) eml p [] = some [v])
    (h1 : -Real.pi < v.im) (h2 : v.im < Real.pi) :
    evalRpn (1 : ℂ) eml (wrapLn1pBits p) [] = some [Complex.log (1 + v)] := by
  rw [evalRpn_wrap_ln1p (1 : ℂ) eml p v hp, wrapLn1p_eq h1 h2]

/-- `ln(1 + exp v)` (Δ = 26, strict `ℂ`): `wrapLn1pBits (p ++ [true, false])`. -/
def wrapSoftplusStrictBits (p : List Bool) : List Bool :=
  wrapLn1pBits (p ++ [true, false])

theorem valid_wrap_softplusStrict (p : List Bool) (hp : IsValidProgram p) :
    IsValidProgram (wrapSoftplusStrictBits p) :=
  valid_wrap_ln1p _ (valid_append_exp p hp)

theorem evalRpn_wrap_softplusStrict_value (p : List Bool) (v : ℂ)
    (hp : evalRpn (1 : ℂ) eml p [] = some [v])
    (h1 : -Real.pi < (Complex.exp v).im) (h2 : (Complex.exp v).im < Real.pi) :
    evalRpn (1 : ℂ) eml (wrapSoftplusStrictBits p) [] = some [Complex.log (1 + Complex.exp v)] :=
  evalRpn_wrap_ln1p_value _ (Complex.exp v) (evalRpn_append_exp_value p v hp) h1 h2

/-- `ln(1 + exp v)` (Δ = 24, global in `EmlExt` via `ln 0 = -∞`):
    `11 ++ p ++ 1111101000011001000100`. -/
def wrapSoftplusLn0Bits (p : List Bool) : List Bool :=
  [true, true] ++ p ++
    [true, true, true, true, true, false, true, false, false, false, false,
     true, true, false, false, true, false, false, false, true, false, false]

theorem valid_wrap_softplusLn0 (p : List Bool) (hp : IsValidProgram p) :
    IsValidProgram (wrapSoftplusLn0Bits p) := by
  unfold wrapSoftplusLn0Bits
  unfold IsValidProgram at hp ⊢
  simp only [List.append_assoc, runDepth_append]
  have hp' : runDepth p (0 + 2) = some (1 + 2) := runDepth_shift p 0 2 1 hp
  simp only [Nat.zero_add] at hp'
  have hpre : runDepth [true, true] 0 = some 2 := rfl
  rw [hpre]
  simp [hp', runDepth]

theorem evalRpn_wrap_softplusLn0_value (p : List Bool) (v : ℂ)
    (hp : evalRpn (.finite 1) extEml p [] = some [.finite v])
    (h1p : 1 + Complex.exp v ≠ 0) :
    evalRpn (.finite 1) extEml (wrapSoftplusLn0Bits p) [] =
      some [.finite (Complex.log (1 + Complex.exp v))] := by
  unfold wrapSoftplusLn0Bits
  rw [evalRpn_append, evalRpn_append]
  have hpre : evalRpn (.finite 1) extEml [true, true] [] = some [.finite 1, .finite 1] := rfl
  rw [hpre]
  dsimp only
  have hp' := evalRpn_shift (.finite 1) extEml p [] [.finite v] [.finite 1, .finite 1] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']
  dsimp only
  change some [extEmlLn (extEml (.finite v) (extEmlExp extCNegOne))] = _
  rw [extCNegOne_eq_negOne, extEmlExp_eq]
  have hexp : extEml (.finite v) (.finite (Complex.exp (-1))) = .finite (1 + Complex.exp v) := by
    rw [extEml_finite (Complex.exp_ne_zero _)]
    congr 1
    unfold eml
    rw [lowerLog_exp_of_im_zero (by simp)]
    ring
  simp only [extExp]
  rw [hexp, extEmlLn_finite_ne_zero h1p]

/-- `v / (1 + v)` (Δ = 30, global strict `ℂ`, no `ln 0`, no strip condition!):
    `11 ++ p ++ [false] ++ negEEBits ++ [true, false, false, false, true, false]`. -/
def wrapXDiv1pXStrictBits (p : List Bool) : List Bool :=
  [true, true] ++ p ++ [false] ++ negEEBits ++ [true, false, false, false, true, false]

theorem valid_wrap_xDiv1pXStrict (p : List Bool) (hp : IsValidProgram p) :
    IsValidProgram (wrapXDiv1pXStrictBits p) := by
  unfold wrapXDiv1pXStrictBits
  unfold IsValidProgram at hp ⊢
  simp only [List.append_assoc, runDepth_append]
  have hp' : runDepth p (0 + 2) = some (1 + 2) := runDepth_shift p 0 2 1 hp
  have hn' : runDepth negEEBits (0 + 2) = some (1 + 2) := runDepth_shift negEEBits 0 2 1 negEEBits_valid
  simp only [Nat.zero_add] at hp' hn'
  have hpre : runDepth [true, true] 0 = some 2 := rfl
  rw [hpre]
  simp [hp', hn', runDepth]

theorem wrapXDiv1pXStrict_eq {v : ℂ} (hv : v ≠ 0) (hv1 : 1 + v ≠ 0) :
    eml (eml 1 (eml (eml 1 v) (eml (-Complex.exp (Complex.exp 1)) 1))) 1 =
      v / (1 + v) := by
  set ee : ℂ := Complex.exp (Complex.exp 1)
  have hee : ee ≠ 0 := Complex.exp_ne_zero _
  have hmid : eml (eml 1 v) (eml (-ee) 1) = ee * (1 + v) / v := by
    rw [appendExp_eq]
    unfold eml
    rw [Complex.exp_sub, exp_lowerLog hv, lowerLog_exp_of_im_zero neg_exp_exp_one_im]
    change ee / v - (-ee) = ee * (1 + v) / v
    field_simp [hv]
    ring
  rw [hmid]
  have hne : ee * (1 + v) / v ≠ 0 := div_ne_zero (mul_ne_zero hee hv1) hv
  rw [appendExp_eq]
  unfold eml
  rw [Complex.exp_sub, exp_lowerLog hne]
  change ee / (ee * (1 + v) / v) = v / (1 + v)
  field_simp [hee, hv, hv1]

theorem evalRpn_wrap_xDiv1pXStrict_value (p : List Bool) (v : ℂ)
    (hp : evalRpn (1 : ℂ) eml p [] = some [v]) (hv : v ≠ 0) (hv1 : 1 + v ≠ 0) :
    evalRpn (1 : ℂ) eml (wrapXDiv1pXStrictBits p) [] = some [v / (1 + v)] := by
  unfold wrapXDiv1pXStrictBits
  rw [evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append]
  have hpre : evalRpn (1 : ℂ) eml [true, true] [] = some [1, 1] := rfl
  rw [hpre]; dsimp only
  have hp' := evalRpn_shift (1 : ℂ) eml p [] [v] [1, 1] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']; dsimp only
  have hstep1 : evalRpn (1 : ℂ) eml [false] [v, 1, 1] = some [eml 1 v, 1] := rfl
  rw [hstep1]; dsimp only
  have hn' := evalRpn_shift (1 : ℂ) eml negEEBits [] [-Complex.exp (Complex.exp 1)] [eml 1 v, 1] evalRpn_negEEBits
  simp only [List.nil_append, List.singleton_append] at hn'
  rw [hn']; dsimp only
  change some [eml (eml 1 (eml (eml 1 v) (eml (-Complex.exp (Complex.exp 1)) 1))) 1] = _
  rw [wrapXDiv1pXStrict_eq hv hv1]

/-- `1 / (1 + exp (-v))` (Δ = 32, global strict `ℂ`, 1-use, no `ln 0`, no strip condition!):
    `wrapXDiv1pXStrictBits (p ++ [true, false])`. -/
def wrapSigmaStrictBits (p : List Bool) : List Bool :=
  wrapXDiv1pXStrictBits (p ++ [true, false])

theorem valid_wrap_sigmaStrict (p : List Bool) (hp : IsValidProgram p) :
    IsValidProgram (wrapSigmaStrictBits p) :=
  valid_wrap_xDiv1pXStrict _ (valid_append_exp p hp)

theorem evalRpn_wrap_sigmaStrict_value (p : List Bool) (v : ℂ)
    (hp : evalRpn (1 : ℂ) eml p [] = some [v])
    (hden : (1 : ℂ) + Complex.exp (-v) ≠ 0) :
    evalRpn (1 : ℂ) eml (wrapSigmaStrictBits p) [] =
      some [1 / (1 + Complex.exp (-v))] := by
  have hexp : Complex.exp v ≠ 0 := Complex.exp_ne_zero v
  have h1p : (1 : ℂ) + Complex.exp v ≠ 0 := by
    intro h
    apply hden
    have hmul : Complex.exp (-v) * (1 + Complex.exp v) = 1 + Complex.exp (-v) := by
      rw [mul_add, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, add_comm]
    rw [← hmul, h, mul_zero]
  rw [wrapSigmaStrictBits, evalRpn_wrap_xDiv1pXStrict_value _ (Complex.exp v)
    (evalRpn_append_exp_value p v hp) hexp h1p]
  congr 2
  rw [Complex.exp_neg]
  have h1p' : Complex.exp v + 1 ≠ 0 := by rwa [add_comm]
  field_simp [hexp, h1p, h1p']
  ring

/-! ### Multi-use unary & binary operator token circuits (`evalTok` over `ℂ`) -/

/-- Lift `evalRpn` over `List Bool` to `evalTok` over `List Tok` (`true ↦ .one`, `false ↦ .gate`). -/
def boolsToToks (bs : List Bool) : List Tok :=
  bs.map (fun b => if b then .one else .gate)

private theorem evalTok_boolsToToks {α : Type} (one x y : α) (op : α → α → α)
    (bs : List Bool) (st : List α) :
    evalTok one x y op (boolsToToks bs) st = evalRpn one op bs st := by
  induction bs generalizing st with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | true => exact ih (one :: st)
    | false =>
      cases st with
      | nil => rfl
      | cons r st1 =>
        cases st1 with
        | nil => rfl
        | cons l st2 => exact ih (op l r :: st2)

private theorem evalTok_shift {α : Type} (one x y : α) (op : α → α → α)
    (ts : List Tok) (st st' extra : List α)
    (h : evalTok one x y op ts st = some st') :
    evalTok one x y op ts (st ++ extra) = some (st' ++ extra) := by
  induction ts generalizing st with
  | nil =>
    simp only [evalTok, Option.some.injEq] at h ⊢
    rw [h]
  | cons t rest ih =>
    cases t with
    | one => exact ih (one :: st) h
    | x => exact ih (x :: st) h
    | y => exact ih (y :: st) h
    | gate =>
      cases st with
      | nil => cases h
      | cons r st1 =>
        cases st1 with
        | nil => cases h
        | cons l st2 => exact ih (op l r :: st2) h

/-- Strict 33-token 1-use global `σ(x) = 1 / (1 + exp(-x))`:
    `11x1EE111111EEE1EE11E1EEE1E1EEE1E`. -/
def sigmaStrictToks : List Tok :=
  [.one, .one, .x, .one, .gate, .gate] ++ boolsToToks negEEBits ++
    [.one, .gate, .gate, .gate, .one, .gate]

theorem sigmaStrictToks_length : sigmaStrictToks.length = 33 := rfl

theorem sigmaStrictToks_eval_C {a : ℂ} (hden : (1 : ℂ) + Complex.exp (-a) ≠ 0) (y : ℂ) :
    evalTok (1 : ℂ) a y eml sigmaStrictToks [] =
      some [1 / (1 + Complex.exp (-a))] := by
  unfold sigmaStrictToks
  rw [evalTok_append, evalTok_append]
  have h1 : evalTok (1 : ℂ) a y eml [.one, .one, .x, .one, .gate, .gate] [] =
      some [eml 1 (eml a 1), 1] := rfl
  rw [h1]; simp only [Option.bind_some]
  have h2 : evalTok (1 : ℂ) a y eml (boolsToToks negEEBits) [eml 1 (eml a 1), 1] =
      some [-Complex.exp (Complex.exp 1), eml 1 (eml a 1), 1] := by
    rw [evalTok_boolsToToks]
    have hs := evalRpn_shift (1 : ℂ) eml negEEBits [] [-Complex.exp (Complex.exp 1)]
      [eml 1 (eml a 1), 1] evalRpn_negEEBits
    simpa using hs
  rw [h2]; simp only [Option.bind_some]
  change some [eml (eml 1 (eml (eml 1 (eml a 1)) (eml (-Complex.exp (Complex.exp 1)) 1))) 1] = _
  rw [appendExp_eq a]
  have hexp : Complex.exp a ≠ 0 := Complex.exp_ne_zero a
  have h1p : (1 : ℂ) + Complex.exp a ≠ 0 := by
    intro h
    apply hden
    have hmul : Complex.exp (-a) * (1 + Complex.exp a) = 1 + Complex.exp (-a) := by
      rw [mul_add, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, add_comm]
    rw [← hmul, h, mul_zero]
  rw [wrapXDiv1pXStrict_eq hexp h1p]
  congr 2
  rw [Complex.exp_neg]
  have h1p' : Complex.exp a + 1 ≠ 0 := by rwa [add_comm]
  field_simp [hexp, h1p, h1p']
  ring

/-- Strict 25-token `x³`: `111111xEE1EExEE1EExE1EE1E`. -/
def cubeStrictToks : List Tok :=
  [.one, .one, .one, .one, .one, .one, .x, .gate, .gate, .one, .gate, .gate,
   .x, .gate, .gate, .one, .gate, .gate, .x, .gate, .one, .gate, .gate, .one, .gate]

theorem cubeStrictToks_length : cubeStrictToks.length = 25 := rfl

theorem cubeStrictToks_eval_C {a : ℂ} (ha : a ≠ 0)
    (h1 : Complex.exp 1 - lowerLog a ≠ 0)
    (h2 : Complex.exp 1 - 2 * lowerLog a ≠ 0) (y : ℂ) :
    evalTok (1 : ℂ) a y eml cubeStrictToks [] = some [a ^ 3] := by
  change some [eml (eml 1 (eml (eml (eml 1 (eml (eml 1 (eml (eml 1 (eml (eml 1 (eml 1 a)) 1)) a)) 1)) a) 1)) 1] = _
  rw [eml_ln_eq_log (eml (1 : ℂ) a)]
  have hs2 : eml (Complex.log (eml (1 : ℂ) a)) a = Complex.exp 1 - 2 * lowerLog a := by
    unfold eml
    rw [Complex.exp_log h1]
    ring
  rw [hs2, eml_ln_eq_log (Complex.exp 1 - 2 * lowerLog a)]
  have hs4 : eml (Complex.log (Complex.exp 1 - 2 * lowerLog a)) a = Complex.exp 1 - 3 * lowerLog a := by
    unfold eml
    rw [Complex.exp_log h2]
    ring
  rw [hs4, appendExp_eq (Complex.exp 1 - 3 * lowerLog a)]
  have hexp3 : Complex.exp (Complex.exp 1 - 3 * lowerLog a) =
      Complex.exp (Complex.exp 1) / a ^ 3 := by
    rw [Complex.exp_sub, show (3 : ℂ) * lowerLog a = ((3 : ℕ) : ℂ) * lowerLog a by norm_num,
      Complex.exp_nat_mul, exp_lowerLog ha]
  rw [hexp3, appendExp_eq]
  have hne : Complex.exp (Complex.exp 1) / a ^ 3 ≠ 0 :=
    div_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero 3 ha)
  unfold eml
  rw [Complex.exp_sub, exp_lowerLog hne]
  have hee : Complex.exp (Complex.exp (1 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  congr 2
  field_simp [hee, pow_ne_zero 3 ha]

/-- Strict 7-token `e^x − e^y`: `xy1E1EE`. -/
def exSubEyToks : List Tok := [.x, .y, .one, .gate, .one, .gate, .gate]

theorem exSubEyToks_length : exSubEyToks.length = 7 := rfl

theorem exSubEyToks_eval_C {a b : ℂ}
    (h1 : -Real.pi ≤ (Complex.exp b).im) (h2 : (Complex.exp b).im < Real.pi) :
    evalTok (1 : ℂ) a b eml exSubEyToks [] = some [Complex.exp a - Complex.exp b] := by
  change some [eml a (eml (eml b 1) 1)] = _
  rw [appendExp_eq, appendExp_eq]
  unfold eml
  rw [lowerLog_exp h1 h2]

/-- Strict 25-token `x^{1/y}` (`exp(Complex.log x / y)`): `111yEE1EE111xE1EEE1EE1E1E`. -/
def xRootYToks : List Tok :=
  [.one, .one, .one, .y, .gate, .gate, .one, .gate, .gate,
   .one, .one, .one, .x, .gate, .one, .gate, .gate, .gate,
   .one, .gate, .gate, .one, .gate, .one, .gate]

theorem xRootYToks_length : xRootYToks.length = 25 := rfl

theorem xRootYToks_eval_C {a b : ℂ} (hb : b ≠ 0) (hlog : Complex.log a ≠ 0)
    (hemb : Complex.exp 1 - lowerLog b ≠ 0) :
    evalTok (1 : ℂ) a b eml xRootYToks [] = some [Complex.exp (Complex.log a / b)] := by
  change some [eml (eml (eml (eml 1 (eml (eml 1 (eml 1 b)) 1)) (eml (eml 1 (eml 1 (eml (eml 1 a) 1))) 1)) 1) 1] = _
  rw [eml_ln_eq_log, eml_ln_eq_log]
  have hR : eml (eml 1 (Complex.log a)) 1 = Complex.exp (Complex.exp 1) / Complex.log a := by
    rw [appendExp_eq]; unfold eml
    rw [Complex.exp_sub, exp_lowerLog hlog]
  rw [hR]
  have hmid : eml (Complex.log (eml (1 : ℂ) b)) (Complex.exp (Complex.exp 1) / Complex.log a) =
      Complex.exp 1 - lowerLog b - lowerLog (Complex.exp (Complex.exp 1) / Complex.log a) := by
    unfold eml; rw [Complex.exp_log hemb]
  rw [hmid, appendExp_eq, appendExp_eq]
  have hne : Complex.exp (Complex.exp 1) / Complex.log a ≠ 0 :=
    div_ne_zero (Complex.exp_ne_zero _) hlog
  congr 2
  rw [Complex.exp_sub, Complex.exp_sub, exp_lowerLog hb, exp_lowerLog hne]
  have hee : Complex.exp (Complex.exp (1 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hee, hb, hlog]

/-! ### `avg` (K = 53 strict) and `sinh` (K = 57 strict) -/

/-- The 27-bit strict constant `ln(e - ln 2)` (`111111111EEE1EE11EE1EEEE1EE`). -/
def lnEMinusLn2Bits : List Bool :=
  [true, true, true, true, true, true, true, true, true, false, false, false, true, false, false,
   true, true, false, false, true, false, false, false, false, true, false, false]

theorem evalRpn_lnEMinusLn2Bits :
    evalRpn (1 : ℂ) eml lnEMinusLn2Bits [] = some [Complex.log (Complex.exp 1 - lowerLog 2)] := by
  have h2 : evalRpn (1 : ℂ) eml (intProgramBits 2) [] = some [2] := by
    simpa using evalRpn_intProgramBits 2 (by omega)
  have hdecomp : lnEMinusLn2Bits =
      [true, true, true] ++ intProgramBits 2 ++ [false, false, true, false, false] := rfl
  rw [hdecomp, evalRpn_append, evalRpn_append]
  have hpre : evalRpn (1 : ℂ) eml [true, true, true] [] = some [1, 1, 1] := rfl
  rw [hpre]; dsimp only
  have h2' := evalRpn_shift (1 : ℂ) eml (intProgramBits 2) [] [2] [1, 1, 1] h2
  simp only [List.nil_append, List.singleton_append] at h2'
  rw [h2']; dsimp only
  change some [eml 1 (eml (eml 1 (eml 1 2)) 1)] = _
  rw [eml_ln_eq_log]; rfl

private theorem e_sub_ln2_ne_zero : Complex.exp (1 : ℂ) - lowerLog 2 ≠ 0 := by
  intro h
  have h2 : lowerLog (2 : ℂ) = (Real.log 2 : ℂ) := by
    simpa using lowerLog_ofReal_pos (r := (2 : ℝ)) (by norm_num)
  have he : Complex.exp (1 : ℂ) = ((Real.exp 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, Complex.ofReal_exp]
  rw [h2, he] at h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
  have hlt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  linarith [Real.exp_one_gt_d9]

/-- Helper: `half_strict u = exp(eml (log(e - ln 2)) (exp(eml 1 u))) = u / 2` for every `u ≠ 0`! -/
theorem halfStrict_eq {u : ℂ} (hu : u ≠ 0) :
    eml (eml (Complex.log (Complex.exp 1 - lowerLog 2)) (eml (eml 1 u) 1)) 1 = u / 2 := by
  rw [appendExp_eq, appendExp_eq]
  unfold eml
  rw [Complex.exp_log e_sub_ln2_ne_zero, Complex.exp_sub, exp_lowerLog (Complex.exp_ne_zero _),
    Complex.exp_sub, Complex.exp_sub, exp_lowerLog hu, exp_lowerLog (by norm_num : (2 : ℂ) ≠ 0)]
  have hee : Complex.exp (Complex.exp (1 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hee, hu]

/-- Strict 53-token `avg(x, y) = (x + y) / 2` (beats K = 63 `ln 0` by 10 tokens, no `ln 0`):
    `111111111EEE1EE11EE1EEEE1EE11111y1EEE1EEx1EE1EEE1EE1E`. -/
def avgStrictToks : List Tok :=
  boolsToToks lnEMinusLn2Bits ++ [.one] ++
    [.one, .one, .one, .one, .y, .one, .gate, .gate, .gate, .one, .gate, .gate,
     .x, .one, .gate, .gate, .one, .gate, .gate] ++
    [.gate, .one, .gate, .gate, .one, .gate]

theorem avgStrictToks_length : avgStrictToks.length = 53 := rfl

theorem avgStrictToks_eval_C {a b : ℂ}
    (hb1 : -Real.pi ≤ b.im) (hb2 : b.im < Real.pi)
    (hemb : Complex.exp 1 - b ≠ 0)
    (hs1 : -Real.pi ≤ (Complex.exp 1 - (a + b)).im) (hs2 : (Complex.exp 1 - (a + b)).im < Real.pi)
    (ha1 : -Real.pi ≤ a.im) (ha2 : a.im < Real.pi)
    (hsum : a + b ≠ 0) :
    evalTok (1 : ℂ) a b eml avgStrictToks [] = some [(a + b) / 2] := by
  unfold avgStrictToks
  rw [evalTok_append, evalTok_append, evalTok_append]
  have hL : evalTok (1 : ℂ) a b eml (boolsToToks lnEMinusLn2Bits) [] =
      some [Complex.log (Complex.exp 1 - lowerLog 2)] := by
    rw [evalTok_boolsToToks]; exact evalRpn_lnEMinusLn2Bits
  rw [hL]; simp only [Option.bind_some]
  have h1 : evalTok (1 : ℂ) a b eml [.one] [Complex.log (Complex.exp 1 - lowerLog 2)] =
      some [1, Complex.log (Complex.exp 1 - lowerLog 2)] := rfl
  rw [h1]; simp only [Option.bind_some]
  have hadd : evalTok (1 : ℂ) a b eml
      [.one, .one, .one, .one, .y, .one, .gate, .gate, .gate, .one, .gate, .gate,
       .x, .one, .gate, .gate, .one, .gate, .gate] [] = some [a + b] := by
    change some [eml 1 (eml (eml (eml 1 (eml (eml 1 (eml 1 (eml b 1))) 1)) (eml a 1)) 1)] = _
    rw [wrapESub_eq hb1 hb2, eml_ln_eq_log]
    have hsub : eml (Complex.log (Complex.exp 1 - b)) (eml a 1) = Complex.exp 1 - (a + b) := by
      rw [appendExp_eq]; unfold eml
      rw [Complex.exp_log hemb, lowerLog_exp ha1 ha2]
      ring
    rw [hsub, wrapESub_eq hs1 hs2]
    congr 2; ring
  have hadd' := evalTok_shift (1 : ℂ) a b eml _ [] [a + b]
    [1, Complex.log (Complex.exp 1 - lowerLog 2)] hadd
  simp only [List.nil_append, List.singleton_append] at hadd'
  rw [hadd']; simp only [Option.bind_some]
  change some [eml (eml (Complex.log (Complex.exp 1 - lowerLog 2)) (eml (eml 1 (a + b)) 1)) 1] = _
  rw [halfStrict_eq hsum]

/-- Strict 57-token `sinh(x)`: `half_strict (e^x - e^{-x})`,
    `111111111EEE1EE11EE1EEEE1EE1x111x1EEE1EE11E1EE1E1EEE1EE1E`. -/
def sinhStrictToks : List Tok :=
  boolsToToks lnEMinusLn2Bits ++ [.one] ++
    [.x, .one, .one, .one, .x, .one, .gate, .gate, .gate, .one, .gate, .gate,
     .one, .one, .gate, .one, .gate, .gate, .one, .gate, .one, .gate, .gate] ++
    [.gate, .one, .gate, .gate, .one, .gate]

theorem sinhStrictToks_length : sinhStrictToks.length = 57 := rfl

theorem sinhStrictToks_eval_C {a : ℂ}
    (ha1 : -Real.pi ≤ a.im) (ha2 : a.im < Real.pi)
    (hema : Complex.exp 1 - a ≠ 0)
    (he1 : -Real.pi ≤ (Complex.exp (-a)).im) (he2 : (Complex.exp (-a)).im < Real.pi)
    (hsh : Complex.sinh a ≠ 0) (y : ℂ) :
    evalTok (1 : ℂ) a y eml sinhStrictToks [] = some [Complex.sinh a] := by
  unfold sinhStrictToks
  rw [evalTok_append, evalTok_append, evalTok_append]
  have hL : evalTok (1 : ℂ) a y eml (boolsToToks lnEMinusLn2Bits) [] =
      some [Complex.log (Complex.exp 1 - lowerLog 2)] := by
    rw [evalTok_boolsToToks]; exact evalRpn_lnEMinusLn2Bits
  rw [hL]; simp only [Option.bind_some]
  have h1 : evalTok (1 : ℂ) a y eml [.one] [Complex.log (Complex.exp 1 - lowerLog 2)] =
      some [1, Complex.log (Complex.exp 1 - lowerLog 2)] := rfl
  rw [h1]; simp only [Option.bind_some]
  have h2sh : evalTok (1 : ℂ) a y eml
      [.x, .one, .one, .one, .x, .one, .gate, .gate, .gate, .one, .gate, .gate,
       .one, .one, .gate, .one, .gate, .gate, .one, .gate, .one, .gate, .gate] [] =
      some [Complex.exp a - Complex.exp (-a)] := by
    change some [eml a (eml (eml (eml (eml 1 (eml (eml 1 (eml 1 (eml a 1))) 1)) (eml (eml 1 1) 1)) 1) 1)] = _
    rw [wrapESub_eq ha1 ha2, eml_ln_eq_log]
    have hneg : eml (Complex.log (Complex.exp 1 - a)) (eml (eml 1 1) 1) = -a := by
      rw [eml_one_one, appendExp_eq]; unfold eml
      rw [Complex.exp_log hema, lowerLog_exp_of_im_zero exp_one_im]
      ring
    rw [hneg, appendExp_eq, appendExp_eq]
    unfold eml
    rw [lowerLog_exp he1 he2]
  have h2sh' := evalTok_shift (1 : ℂ) a y eml _ [] [Complex.exp a - Complex.exp (-a)]
    [1, Complex.log (Complex.exp 1 - lowerLog 2)] h2sh
  simp only [List.nil_append, List.singleton_append] at h2sh'
  rw [h2sh']; simp only [Option.bind_some]
  change some [eml (eml (Complex.log (Complex.exp 1 - lowerLog 2)) (eml (eml 1 (Complex.exp a - Complex.exp (-a))) 1)) 1] = _
  have hne : Complex.exp a - Complex.exp (-a) ≠ 0 := by
    intro h; apply hsh; rw [Complex.sinh, h, zero_div]
  rw [halfStrict_eq hne, Complex.sinh]

/-! ### `EmlDir` lift for `sigmaStrictToks` (used directly by `AppOps.sigmaToks`) -/

open Eml.DirectedInf in
private theorem evalRpn_negEEBits_dir :
    evalRpn (.finite 1) dirEml negEEBits [] =
      some [.finite (-Complex.exp (Complex.exp 1))] := by
  change some [dirEml (dirEml (.finite 1)
    (dirEml (dirEml (.finite 1)
      (dirEml (dirEml (.finite 1) (dirEml (.finite 1) (dirEml (.finite 1) (.finite 1)))) (.finite 1)))
      (dirEml (dirEml (.finite 1) (.finite 1)) (.finite 1)))) (.finite 1)] = _
  have h1 : dirEml (.finite 1) (.finite 1) = .finite (Complex.exp 1) := by
    rw [dirEml_finite one_ne_zero, eml_one_one]
  have h2 : dirEml (.finite 1) (.finite (Complex.exp 1)) = .finite (Complex.exp 1 - 1) := by
    rw [dirEml_finite (Complex.exp_ne_zero _)]
    congr 1; unfold eml; rw [lowerLog_exp_of_im_zero (by simp)]
  have h3 : dirEml (.finite 1) (.finite (Complex.exp 1 - 1)) =
      .finite (eml 1 (Complex.exp 1 - 1)) := dirEml_finite exp_one_ne_one
  have h4 : dirEml (.finite (eml 1 (Complex.exp 1 - 1))) (.finite 1) =
      .finite (Complex.exp (eml 1 (Complex.exp 1 - 1))) := by
    rw [dirEml_finite one_ne_zero, appendExp_eq]
  have h5 : dirEml (.finite 1) (.finite (Complex.exp (eml 1 (Complex.exp 1 - 1)))) =
      .finite (Complex.log (Complex.exp 1 - 1)) := by
    rw [dirEml_finite (Complex.exp_ne_zero _)]
    congr 1
    have h := eml_ln_eq_log (Complex.exp 1 - 1)
    simpa [appendExp_eq] using h
  have h6 : dirEml (.finite (Complex.exp 1)) (.finite 1) =
      .finite (Complex.exp (Complex.exp 1)) := by
    rw [dirEml_finite one_ne_zero, appendExp_eq]
  have h7 : dirEml (.finite (Complex.log (Complex.exp 1 - 1))) (.finite (Complex.exp (Complex.exp 1))) =
      .finite (-1) := by
    rw [dirEml_finite (Complex.exp_ne_zero _)]
    congr 1; unfold eml
    rw [Complex.exp_log exp_one_ne_one, lowerLog_exp_of_im_zero exp_one_im]
    ring
  have h8 : dirEml (.finite 1) (.finite (-1)) = .finite (eml 1 (-1)) :=
    dirEml_finite (by norm_num)
  rw [h1, h2, h3, h4, h5, h6, h7, h8, dirEml_finite one_ne_zero, appendExp_eq]
  congr 2
  unfold eml
  have hlogm1 : lowerLog (-1 : ℂ) = -(Real.pi * Complex.I) := by
    have h := lowerLog_ofReal_neg (r := (-1 : ℝ)) (by norm_num)
    simp at h; exact h
  rw [hlogm1, sub_neg_eq_add, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

open Eml.DirectedInf in
theorem sigmaStrictToks_eval_dir {a : ℂ} (hden : (1 : ℂ) + Complex.exp (-a) ≠ 0) (y : EmlDir) :
    evalTok (.finite 1) (.finite a) y dirEml sigmaStrictToks [] =
      some [.finite (1 / (1 + Complex.exp (-a)))] := by
  unfold sigmaStrictToks
  rw [evalTok_append, evalTok_append]
  have hexp_a : dirEml (.finite a) (.finite 1) = .finite (Complex.exp a) := by
    rw [dirEml_finite one_ne_zero, appendExp_eq]
  have h1a : dirEml (.finite 1) (.finite (Complex.exp a)) = .finite (eml 1 (Complex.exp a)) :=
    dirEml_finite (Complex.exp_ne_zero a)
  have hstep1 : evalTok (.finite 1) (.finite a) y dirEml [.one, .one, .x, .one, .gate, .gate] [] =
      some [.finite (eml 1 (Complex.exp a)), .finite 1] := by
    change some [dirEml (.finite 1) (dirEml (.finite a) (.finite 1)), .finite 1] = _
    rw [hexp_a, h1a]
  rw [hstep1]; simp only [Option.bind_some]
  have hstep2 : evalTok (.finite 1) (.finite a) y dirEml (boolsToToks negEEBits)
      [.finite (eml 1 (Complex.exp a)), .finite 1] =
      some [.finite (-Complex.exp (Complex.exp 1)), .finite (eml 1 (Complex.exp a)), .finite 1] := by
    rw [evalTok_boolsToToks]
    have hs := evalRpn_shift (.finite 1) dirEml negEEBits []
      [.finite (-Complex.exp (Complex.exp 1))]
      [.finite (eml 1 (Complex.exp a)), .finite 1] evalRpn_negEEBits_dir
    simpa using hs
  rw [hstep2]; simp only [Option.bind_some]
  change some [dirEml (dirEml (.finite 1)
    (dirEml (.finite (eml 1 (Complex.exp a)))
      (dirEml (.finite (-Complex.exp (Complex.exp 1))) (.finite 1)))) (.finite 1)] = _
  have hnee : dirEml (.finite (-Complex.exp (Complex.exp 1))) (.finite 1) =
      .finite (eml (-Complex.exp (Complex.exp 1)) 1) := dirEml_finite one_ne_zero
  rw [hnee]
  have hnee_ne : eml (-Complex.exp (Complex.exp 1)) 1 ≠ 0 := by
    rw [appendExp_eq]; exact Complex.exp_ne_zero _
  rw [dirEml_finite hnee_ne]
  have hexp : Complex.exp a ≠ 0 := Complex.exp_ne_zero a
  have h1p : (1 : ℂ) + Complex.exp a ≠ 0 := by
    intro h
    apply hden
    have hmul : Complex.exp (-a) * (1 + Complex.exp a) = 1 + Complex.exp (-a) := by
      rw [mul_add, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, add_comm]
    rw [← hmul, h, mul_zero]
  set ee : ℂ := Complex.exp (Complex.exp 1)
  have hmid : eml (eml 1 (Complex.exp a)) (eml (-ee) 1) = ee * (1 + Complex.exp a) / Complex.exp a := by
    rw [appendExp_eq]; unfold eml
    rw [Complex.exp_sub, exp_lowerLog hexp, lowerLog_exp_of_im_zero neg_exp_exp_one_im]
    change ee / Complex.exp a - (-ee) = ee * (1 + Complex.exp a) / Complex.exp a
    field_simp [hexp]; ring
  have hmid_ne : eml (eml 1 (Complex.exp a)) (eml (-ee) 1) ≠ 0 := by
    rw [hmid]
    exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) h1p) hexp
  rw [dirEml_finite hmid_ne, dirEml_finite one_ne_zero]
  congr 2
  rw [wrapXDiv1pXStrict_eq hexp h1p, Complex.exp_neg]
  have h1p' : Complex.exp a + 1 ≠ 0 := by rwa [add_comm]
  field_simp [hexp, h1p, h1p']
  ring

end Eml.UnaryOps
