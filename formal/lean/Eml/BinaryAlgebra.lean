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

end Eml.BinaryAlgebra
