/-
  Machine-checked Lean 4 + Mathlib complex algebraic semantics for binary EML
  opcodes and the infinite positive-integer binary program family `intProgramBits`.

  Key theorems (zero `sorry`, zero custom axioms, no `ln 0`):
  - `appendExp_eq`: `eml x 1 = exp x`
  - `wrapESub_eq`: `eml 1 (eml x 1) = e - x` for `Im x ∈ [-π, π)`
  - `wrapDec_eq`: `append0xc (emlLn x) = x - 1` for `x ≠ 0`
  - `exp_one_sub_nat_ne_zero`: `e - m ≠ 0` for every `m : Nat` (via `2 < e < 3`)
  - `evalRpn_eMinusKBits`: `eMinusKBits k` evaluates in plain `ℂ` to `e - (k + 1)`
  - `evalRpn_intProgramBits`: for every `n ≥ 1`, the `(10 * n - 1)`-bit program
    `intProgramBits n` evaluates in plain `ℂ` to `(n : ℂ)`
  - Concrete bitstring verification for `n = 2, 3, 4` (`0x7e264`, `0x1fe26264`, `0x7fe2626264`)
  - `evalRpn_ln3Bits` / `ln3Bits_hex`: strict 35-bit `ln 3` (`0x7fe262644`)
  - `wrapMobiusHalf_eq` / `evalRpn_wrap_mobiusHalf_value` (`0x3522`, `v ↦ v / (2v - 1)`)
    and `2/3` (`0x77f1323522`)
  - `wrapMobiusNeg_eq` / `evalRpn_wrap_mobiusNeg_value` (`0x1a8c`, `v ↦ (2v - 1) / (1 - v)`)
    and `-3` (`0x7f8991a8c`)
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Eml.Basic
import Eml.Binary
import Eml.RpnSoundness

namespace Eml.BinaryAlgebra

open Eml
open Eml.Binary

/-! ### Complex algebraic semantics of binary opcodes in plain `ℂ` -/

/-- `10₂` suffix (`append_exp`): `eml x 1 = exp x`. -/
theorem appendExp_eq (x : ℂ) : eml x 1 = Complex.exp x :=
  emlExp_eq x

/-- `1…100` wrapper (`wrap_eSub`): `eml 1 (eml x 1) = e - x` on the lower strip `Im x ∈ [-π, π)`. -/
theorem wrapESub_eq {x : ℂ} (h1 : -Real.pi ≤ x.im) (h2 : x.im < Real.pi) :
    eml 1 (eml x 1) = Complex.exp 1 - x := by
  unfold eml
  rw [lowerLog_one, sub_zero, lowerLog_exp h1 h2]

/-- `11…0x4c` wrapper (`wrap_dec`): `append0xc (emlLn x) = x - 1` for every `x ≠ 0`. -/
theorem wrapDec_eq {x : ℂ} (hx : x ≠ 0) : append0xc (emlLn x) = x - 1 := by
  rw [append0xc_eq, emlLn_eq_log, Complex.exp_log hx]

/-- RPN end-to-end semantics for `append_exp` over `ℂ`. -/
theorem evalRpn_append_exp_value (p : List Bool) (v : ℂ)
    (hp : evalRpn (1 : ℂ) eml p [] = some [v]) :
    evalRpn (1 : ℂ) eml (p ++ [true, false]) [] = some [Complex.exp v] := by
  rw [evalRpn_append_exp (1 : ℂ) eml p v hp, appendExp_eq]

/-- RPN end-to-end semantics for `wrap_eSub` over `ℂ`. -/
theorem evalRpn_wrap_eSub_value (p : List Bool) (v : ℂ)
    (hp : evalRpn (1 : ℂ) eml p [] = some [v])
    (h1 : -Real.pi ≤ v.im) (h2 : v.im < Real.pi) :
    evalRpn (1 : ℂ) eml (true :: p ++ [true, false, false]) [] = some [Complex.exp 1 - v] := by
  rw [evalRpn_wrap_eSub (1 : ℂ) eml p v hp, wrapESub_eq h1 h2]

/-- RPN end-to-end semantics for `wrap_ln` over `ℂ`. -/
theorem evalRpn_wrap_ln_value (p : List Bool) (v : ℂ)
    (hp : evalRpn (1 : ℂ) eml p [] = some [v]) :
    evalRpn (1 : ℂ) eml ([true, true] ++ p ++ [false, true, false, false]) [] =
      some [Complex.log v] := by
  rw [evalRpn_wrap_ln (1 : ℂ) eml p v hp]
  change some [emlLn v] = some [Complex.log v]
  rw [emlLn_eq_log]

/-- RPN end-to-end semantics for `wrap_dec` over `ℂ`. -/
theorem evalRpn_wrap_dec_value (p : List Bool) (v : ℂ)
    (hp : evalRpn (1 : ℂ) eml p [] = some [v]) (hv : v ≠ 0) :
    evalRpn (1 : ℂ) eml ([true, true] ++ p ++ [false, true, false, false, true, true, false, false]) [] =
      some [v - 1] := by
  rw [evalRpn_wrap_dec (1 : ℂ) eml p v hp]
  change some [append0xc (emlLn v)] = some [v - 1]
  rw [wrapDec_eq hv]

/-! ### Infinite positive-integer program family in plain `ℂ` -/

/-- `e - m ≠ 0` for every natural number `m` (since `2 < e < 3`). -/
theorem exp_one_sub_nat_ne_zero (m : Nat) : Complex.exp 1 - (m : ℂ) ≠ 0 := by
  intro h
  have h1 : Complex.exp (1 : ℂ) = ((Real.exp 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, Complex.ofReal_exp]
  rw [h1] at h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hm : m ≤ 2 ∨ 3 ≤ m := by omega
  rcases hm with hle | hge
  · have hle' : (m : ℝ) ≤ 2 := by exact_mod_cast hle
    linarith
  · have hge' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
    linarith

/-- For every `k : Nat`, `eMinusKBits k` evaluates on the RPN stack over plain `ℂ`
    (without `ln 0`) to `e - (k + 1)`. -/
theorem evalRpn_eMinusKBits (k : Nat) :
    evalRpn (1 : ℂ) eml (eMinusKBits k) [] = some [Complex.exp 1 - ((k + 1 : Nat) : ℂ)] := by
  induction k with
  | zero =>
    change some [eml 1 (eml 1 1)] = some [Complex.exp 1 - ((0 + 1 : Nat) : ℂ)]
    rw [wrapESub_eq (x := (1 : ℂ))]
    · norm_num
    · simp [Real.pi_pos.le]
    · simp [Real.pi_pos]
  | succ k ih =>
    unfold eMinusKBits
    rw [evalRpn_wrap_dec_value (eMinusKBits k) (Complex.exp 1 - ((k + 1 : Nat) : ℂ)) ih
      (exp_one_sub_nat_ne_zero (k + 1))]
    congr 2
    push_cast
    ring

/-- **Infinite positive-integer binary program theorem**:
    for EVERY positive integer `n ≥ 1`, the explicit `(10 * n - 1)`-bit binary
    EML program `intProgramBits n` evaluates in plain `ℂ` (without `ln 0`) to `n`. -/
theorem evalRpn_intProgramBits (n : Nat) (hn : n ≥ 1) :
    evalRpn (1 : ℂ) eml (intProgramBits n) [] = some [(n : ℂ)] := by
  unfold intProgramBits
  have him : (Complex.exp (1 : ℂ) - ((n - 1 + 1 : Nat) : ℂ)).im = 0 := by
    simp [Complex.exp_im]
  rw [evalRpn_wrap_eSub_value (eMinusKBits (n - 1)) _ (evalRpn_eMinusKBits (n - 1))
    (by rw [him]; linarith [Real.pi_pos])
    (by rw [him]; exact Real.pi_pos)]
  have hn' : n - 1 + 1 = n := by omega
  rw [hn']
  congr 2
  ring

/-! ### Concrete verification against `best-known.json` bitstrings (`n = 2, 3, 4`) -/

theorem intProgramBits_2_hex : bitsToNat (intProgramBits 2) = 0x7e264 := rfl
theorem intProgramBits_3_hex : bitsToNat (intProgramBits 3) = 0x1fe26264 := rfl
theorem intProgramBits_4_hex : bitsToNat (intProgramBits 4) = 0x7fe2626264 := rfl

theorem intProgramBits_2_length : (intProgramBits 2).length = 19 := rfl
theorem intProgramBits_3_length : (intProgramBits 3).length = 29 := rfl
theorem intProgramBits_4_length : (intProgramBits 4).length = 39 := rfl

/-! ### Strict `ln 3` (`0x7fe262644`, K = 35) -/

/-- Strict (no `ln 0`) 35-bit binary EML program `ln3Bits` (`0x7fe262644`) evaluates
    in plain `ℂ` to `Complex.log 3`. -/
theorem evalRpn_ln3Bits :
    evalRpn (1 : ℂ) eml ln3Bits [] = some [Complex.log 3] := by
  unfold ln3Bits
  simpa using evalRpn_wrap_ln_value (intProgramBits 3) (3 : ℂ)
    (by simpa using evalRpn_intProgramBits 3 (by omega))

theorem ln3Bits_hex : bitsToNat ln3Bits = 0x7fe262644 := rfl

/-! ### Projective `e^e`-cancelling Möbius bit-opcodes (`0x3522` and `0x1a8c`) -/

private theorem exp_exp_one_im : (Complex.exp (Complex.exp (1 : ℂ))).im = 0 := by
  have h1 : Complex.exp (1 : ℂ) = ((Real.exp 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, Complex.ofReal_exp]
  rw [h1, ← Complex.ofReal_exp, Complex.ofReal_im]

/-- Shared projective `e^e` kernel of both Möbius wrappers:
    for any `v ≠ 0`, `eml (eml 1 v) (eml (eml (eml 1 1) 1) 1) = e^e / v - e^e`. -/
theorem mobiusKernel_eq {v : ℂ} (hv : v ≠ 0) :
    eml (eml 1 v) (eml (eml (eml 1 1) 1) 1) =
      Complex.exp (Complex.exp 1) / v - Complex.exp (Complex.exp 1) := by
  have h1 : eml (1 : ℂ) 1 = Complex.exp 1 := cE_eq_exp_one
  have h2 : eml (Complex.exp (1 : ℂ)) 1 = Complex.exp (Complex.exp 1) := emlExp_eq _
  have h3 : eml (Complex.exp (Complex.exp (1 : ℂ))) 1 = Complex.exp (Complex.exp (Complex.exp 1)) :=
    emlExp_eq _
  rw [h1, h2, h3]
  unfold eml
  rw [Complex.exp_sub, exp_lowerLog hv, lowerLog_exp_of_im_zero exp_exp_one_im]

/-- `0x3522` projective Möbius involution (`wrapMobiusHalfBits`):
    `e^e` cancels identically to yield `v / (2v - 1)` for `v ≠ 0`, `2v - 1 ≠ 0`,
    and `Im(e^e / v) ∈ [-π, π)` (in particular for every real `v ∉ {0, 1/2}`). -/
theorem wrapMobiusHalf_eq {v : ℂ} (hv : v ≠ 0) (hv2 : 2 * v - 1 ≠ 0)
    (h1 : -Real.pi ≤ (Complex.exp (Complex.exp 1) / v).im)
    (h2 : (Complex.exp (Complex.exp 1) / v).im < Real.pi) :
    eml (eml 1 (eml (eml 1 1) (eml (eml (eml 1 v) (eml (eml (eml 1 1) 1) 1)) 1))) 1 =
      v / (2 * v - 1) := by
  rw [mobiusKernel_eq hv]
  set ee : ℂ := Complex.exp (Complex.exp 1)
  have hee : ee ≠ 0 := Complex.exp_ne_zero _
  have hBim : (ee / v - ee).im = (ee / v).im := by
    simp [ee, exp_exp_one_im]
  have hC : eml (eml 1 1) (eml (ee / v - ee) 1) = ee * (2 * v - 1) / v := by
    rw [appendExp_eq, appendExp_eq]
    unfold eml
    rw [lowerLog_exp (by rw [hBim]; exact h1) (by rw [hBim]; exact h2)]
    change ee - (ee / v - ee) = ee * (2 * v - 1) / v
    field_simp [hv]
    ring
  rw [hC]
  have hCne : ee * (2 * v - 1) / v ≠ 0 :=
    div_ne_zero (mul_ne_zero hee hv2) hv
  rw [appendExp_eq]
  unfold eml
  rw [Complex.exp_sub, exp_lowerLog hCne]
  change ee / (ee * (2 * v - 1) / v) = v / (2 * v - 1)
  field_simp [hee, hv, hv2]

/-- End-to-end RPN semantics for `wrapMobiusHalfBits` (`11101…0x3522`) over plain `ℂ`. -/
theorem evalRpn_wrap_mobiusHalf_value (p : List Bool) (v : ℂ)
    (hp : evalRpn (1 : ℂ) eml p [] = some [v])
    (hv : v ≠ 0) (hv2 : 2 * v - 1 ≠ 0)
    (h1 : -Real.pi ≤ (Complex.exp (Complex.exp 1) / v).im)
    (h2 : (Complex.exp (Complex.exp 1) / v).im < Real.pi) :
    evalRpn (1 : ℂ) eml (wrapMobiusHalfBits p) [] = some [v / (2 * v - 1)] := by
  rw [evalRpn_wrap_mobiusHalf (1 : ℂ) eml p v hp, wrapMobiusHalf_eq hv hv2 h1 h2]

/-- `0x1a8c` projective Möbius map (`wrapMobiusNegBits`):
    `e^e` cancels identically to yield `(2v - 1) / (1 - v)` globally for all `v ∈ ℂ \ {0, 1}`
    (no branch-cut strip condition required). -/
theorem wrapMobiusNeg_eq {v : ℂ} (hv : v ≠ 0) (hv1 : 1 - v ≠ 0) :
    eml (eml 1 (eml (eml 1 v) (eml (eml (eml 1 1) 1) 1))) (eml 1 1) =
      (2 * v - 1) / (1 - v) := by
  rw [mobiusKernel_eq hv]
  set ee : ℂ := Complex.exp (Complex.exp 1)
  have hee : ee ≠ 0 := Complex.exp_ne_zero _
  have hB : ee / v - ee = ee * (1 - v) / v := by
    field_simp [hv]
  rw [hB]
  have hBne : ee * (1 - v) / v ≠ 0 :=
    div_ne_zero (mul_ne_zero hee hv1) hv
  change append0xc (eml 1 (ee * (1 - v) / v)) = (2 * v - 1) / (1 - v)
  rw [append0xc_eq]
  unfold eml
  rw [Complex.exp_sub, exp_lowerLog hBne]
  change ee / (ee * (1 - v) / v) - 1 = (2 * v - 1) / (1 - v)
  field_simp [hee, hv, hv1]
  ring

/-- End-to-end RPN semantics for `wrapMobiusNegBits` (`11…0x1a8c`) over plain `ℂ`. -/
theorem evalRpn_wrap_mobiusNeg_value (p : List Bool) (v : ℂ)
    (hp : evalRpn (1 : ℂ) eml p [] = some [v])
    (hv : v ≠ 0) (hv1 : 1 - v ≠ 0) :
    evalRpn (1 : ℂ) eml (wrapMobiusNegBits p) [] = some [(2 * v - 1) / (1 - v)] := by
  rw [evalRpn_wrap_mobiusNeg (1 : ℂ) eml p v hp, wrapMobiusNeg_eq hv hv1]

/-! ### Concrete verification against `best-known.json` (`2/3` and `-3`) -/

theorem mobiusHalf_int2_hex :
    bitsToNat (wrapMobiusHalfBits (intProgramBits 2)) = 0x77f1323522 := rfl

theorem mobiusHalf_int2_length :
    (wrapMobiusHalfBits (intProgramBits 2)).length = 39 := rfl

/-- `wrapMobiusHalfBits (intProgramBits 2)` (`0x77f1323522`, K = 39, `best-known.json` `"2/3"`)
    evaluates in plain `ℂ` to `2 / 3`. -/
theorem evalRpn_mobiusHalf_int2 :
    evalRpn (1 : ℂ) eml (wrapMobiusHalfBits (intProgramBits 2)) [] = some [(2 : ℂ) / 3] := by
  have him : (Complex.exp (Complex.exp (1 : ℂ)) / (2 : ℂ)).im = 0 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, exp_exp_one_im, zero_div]
  have h := evalRpn_wrap_mobiusHalf_value (intProgramBits 2) (2 : ℂ)
    (by simpa using evalRpn_intProgramBits 2 (by omega))
    (by norm_num) (by norm_num)
    (by rw [him]; linarith [Real.pi_pos])
    (by rw [him]; exact Real.pi_pos)
  rw [h]
  congr 2
  norm_num

theorem mobiusNeg_int2_hex :
    bitsToNat (wrapMobiusNegBits (intProgramBits 2)) = 0x7f8991a8c := rfl

theorem mobiusNeg_int2_length :
    (wrapMobiusNegBits (intProgramBits 2)).length = 35 := rfl

/-- `wrapMobiusNegBits (intProgramBits 2)` (`0x7f8991a8c`, K = 35, `best-known.json` `"-3"`)
    evaluates in plain `ℂ` to `-3`. -/
theorem evalRpn_mobiusNeg_int2 :
    evalRpn (1 : ℂ) eml (wrapMobiusNegBits (intProgramBits 2)) [] = some [-3] := by
  have h := evalRpn_wrap_mobiusNeg_value (intProgramBits 2) (2 : ℂ)
    (by simpa using evalRpn_intProgramBits 2 (by omega))
    (by norm_num) (by norm_num)
  rw [h]
  congr 2
  norm_num

/-! ### Newly mined Δ = 14 projective Möbius opcodes (`x/(x - 1)` and `x/(1 - x)`) -/

/-- Δ = 14 projective Möbius involution (`wrapMobiusSubBits`, `11101…010100010`):
    `e^e` cancels identically to yield `v / (v - 1)` for `v ≠ 0`, `v - 1 ≠ 0`,
    and `Im(e^e / v) ∈ [-π, π)`. -/
theorem wrapMobiusSub_eq {v : ℂ} (hv : v ≠ 0) (hv1 : v - 1 ≠ 0)
    (h1 : -Real.pi ≤ (Complex.exp (Complex.exp 1) / v).im)
    (h2 : (Complex.exp (Complex.exp 1) / v).im < Real.pi) :
    eml (eml 1 (eml (eml 1 1) (eml (eml (eml 1 v) 1) 1))) 1 =
      v / (v - 1) := by
  set ee : ℂ := Complex.exp (Complex.exp 1)
  have hee : ee ≠ 0 := Complex.exp_ne_zero _
  have hA : eml (eml 1 v) 1 = ee / v := by
    rw [appendExp_eq]
    unfold eml
    rw [Complex.exp_sub, exp_lowerLog hv]
  rw [hA]
  have hB : eml (eml 1 1) (eml (ee / v) 1) = ee * (v - 1) / v := by
    rw [appendExp_eq, appendExp_eq]
    unfold eml
    rw [lowerLog_exp h1 h2]
    change ee - ee / v = ee * (v - 1) / v
    field_simp [hv]
  rw [hB]
  have hBne : ee * (v - 1) / v ≠ 0 :=
    div_ne_zero (mul_ne_zero hee hv1) hv
  rw [appendExp_eq]
  unfold eml
  rw [Complex.exp_sub, exp_lowerLog hBne]
  change ee / (ee * (v - 1) / v) = v / (v - 1)
  field_simp [hee, hv, hv1]

/-- End-to-end RPN semantics for `wrapMobiusSubBits` (`11101…010100010`) over plain `ℂ`. -/
theorem evalRpn_wrap_mobiusSub_value (p : List Bool) (v : ℂ)
    (hp : evalRpn (1 : ℂ) eml p [] = some [v])
    (hv : v ≠ 0) (hv1 : v - 1 ≠ 0)
    (h1 : -Real.pi ≤ (Complex.exp (Complex.exp 1) / v).im)
    (h2 : (Complex.exp (Complex.exp 1) / v).im < Real.pi) :
    evalRpn (1 : ℂ) eml (wrapMobiusSubBits p) [] = some [v / (v - 1)] := by
  rw [evalRpn_wrap_mobiusSub (1 : ℂ) eml p v hp, wrapMobiusSub_eq hv hv1 h1 h2]

/-- Δ = 14 projective Möbius map (`wrapMobiusOneMinusBits`, `11…011010100010`):
    `e^e` cancels identically to yield `v / (1 - v)` globally on `ℂ \ {0, 1}`
    (no branch-cut strip condition required). -/
theorem wrapMobiusOneMinus_eq {v : ℂ} (hv : v ≠ 0) (hv1 : 1 - v ≠ 0) :
    eml (eml 1 (eml (eml 1 v) (eml (eml (eml 1 1) 1) 1))) 1 =
      v / (1 - v) := by
  rw [mobiusKernel_eq hv]
  set ee : ℂ := Complex.exp (Complex.exp 1)
  have hee : ee ≠ 0 := Complex.exp_ne_zero _
  have hB : ee / v - ee = ee * (1 - v) / v := by
    field_simp [hv]
  rw [hB]
  have hBne : ee * (1 - v) / v ≠ 0 :=
    div_ne_zero (mul_ne_zero hee hv1) hv
  rw [appendExp_eq]
  unfold eml
  rw [Complex.exp_sub, exp_lowerLog hBne]
  change ee / (ee * (1 - v) / v) = v / (1 - v)
  field_simp [hee, hv, hv1]

/-- End-to-end RPN semantics for `wrapMobiusOneMinusBits` (`11…011010100010`) over plain `ℂ`. -/
theorem evalRpn_wrap_mobiusOneMinus_value (p : List Bool) (v : ℂ)
    (hp : evalRpn (1 : ℂ) eml p [] = some [v])
    (hv : v ≠ 0) (hv1 : 1 - v ≠ 0) :
    evalRpn (1 : ℂ) eml (wrapMobiusOneMinusBits p) [] = some [v / (1 - v)] := by
  rw [evalRpn_wrap_mobiusOneMinus (1 : ℂ) eml p v hp, wrapMobiusOneMinus_eq hv hv1]

end Eml.BinaryAlgebra
