/-
  Machine-checked Lean 4 + Mathlib proofs for 22 Round 2 constant records:
  - Strict (`ℂ`, zero `ln 0`, 12 records):
    `5` (K=49), `-4` (K=45), `3/4` (K=49), `-3/4` (K=49), `1/4-strict` (K=51),
    `e^3` (K=31), `sqrt3` (K=71), `sqrt5` (K=91), `ln4` (K=45), `ln5` (K=55),
    `1/pi-strict` (K=81), `e^pi-strict` (K=99).
  - With `ln 0 = -∞` (`EmlExt`, 10 records):
    `1/4` (K=49), `3/5` (K=45), `2/5` (K=45), `1/e^2` (K=27), `sqrt_e` (K=31),
    `1/sqrt2` (K=63), `-i` (K=63), `1/pi` (K=77), `e^pi` (K=93), `phi` (K=127).

  Zero `sorry`, zero custom axioms.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Eml.Basic
import Eml.Binary
import Eml.BinaryAlgebra
import Eml.UnaryOps
import Eml.Records
import Eml.Extended
import Eml.MoreRecords

namespace Eml.Round2Records

open Eml Eml.Binary Eml.BinaryAlgebra Eml.UnaryOps Eml.Records Eml.Extended Eml.MoreRecords

/-! ### Shared helpers -/

private theorem eml_one_one : eml (1 : ℂ) 1 = Complex.exp 1 := cE_eq_exp_one

private theorem exp_one_eq_ofReal : Complex.exp (1 : ℂ) = ((Real.exp 1 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_exp]

private theorem exp_exp_one_eq_ofReal :
    Complex.exp (Complex.exp (1 : ℂ)) = ((Real.exp (Real.exp 1) : ℝ) : ℂ) := by
  rw [exp_one_eq_ofReal, ← Complex.ofReal_exp]

private theorem exp_exp_one_im : (Complex.exp (Complex.exp (1 : ℂ))).im = 0 := by
  rw [exp_exp_one_eq_ofReal, Complex.ofReal_im]

private theorem div_real_im_zero (r : ℝ) :
    (Complex.exp (Complex.exp (1 : ℂ)) / (r : ℂ)).im = 0 := by
  rw [Complex.div_ofReal_im, exp_exp_one_im, zero_div]

private theorem e_sub_ln2_ne_zero : Complex.exp (1 : ℂ) - lowerLog 2 ≠ 0 := by
  have h2 : lowerLog (2 : ℂ) = (Real.log 2 : ℂ) := by
    simpa using lowerLog_ofReal_pos (r := (2 : ℝ)) (by norm_num)
  rw [h2, exp_one_eq_ofReal]
  intro hc
  have hre := congrArg Complex.re hc
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
  have hlt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
  linarith [Real.exp_one_gt_d9]

private theorem lowerLog_pi_I :
    lowerLog ((Real.pi : ℂ) * Complex.I) = (Real.log Real.pi : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by
  have hnot : ¬ isNegReal ((Real.pi : ℂ) * Complex.I) := by
    simp [isNegReal, ne_of_gt Real.pi_pos]
  rw [lowerLog_eq_log_of_not_isNegReal hnot]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  rw [Complex.log_mul hpi Complex.I_ne_zero, Complex.ofReal_log Real.pi_pos.le, Complex.log_I]
  · rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le, Complex.arg_I, zero_add]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Lift `intProgramBits n` (`n ≥ 1`) into `EmlExt`. -/
private theorem evalRpn_ext_intProgramBits (n : Nat) (hn : n ≥ 1) :
    evalRpn (.finite 1) extEml (intProgramBits n) [] = some [.finite (n : ℂ)] := by
  have hstep : ∀ k, evalRpn (.finite 1) extEml (eMinusKBits k) [] =
      some [.finite (Complex.exp 1 - ((k + 1 : Nat) : ℂ))] := by
    intro k
    induction k with
    | zero =>
      change some [extEml (.finite 1) (extEml (.finite 1) (.finite 1))] = _
      rw [extEml_finite one_ne_zero, eml_one_one, extEml_finite (Complex.exp_ne_zero _)]
      congr 2; unfold eml; rw [lowerLog_exp_of_im_zero (by simp)]; norm_num
    | succ k ih =>
      unfold eMinusKBits
      rw [evalRpn_wrap_dec (.finite 1) extEml (eMinusKBits k) _ ih]
      have hne : Complex.exp 1 - ((k + 1 : Nat) : ℂ) ≠ 0 := exp_one_sub_nat_ne_zero (k + 1)
      change some [extEml (extEmlLn (.finite (Complex.exp 1 - ((k + 1 : Nat) : ℂ))))
        (extEml (.finite 1) (.finite 1))] = _
      rw [extEmlLn_finite_ne_zero hne, extEml_finite one_ne_zero, eml_one_one,
        extEml_finite (Complex.exp_ne_zero _)]
      congr 2
      unfold eml
      rw [Complex.exp_log hne, lowerLog_exp_of_im_zero (by simp)]
      push_cast; ring
  unfold intProgramBits
  rw [evalRpn_wrap_eSub (.finite 1) extEml (eMinusKBits (n - 1)) _ (hstep (n - 1)),
    extEml_right_one, extEml_finite (Complex.exp_ne_zero _)]
  congr 2
  have him : (Complex.exp (1 : ℂ) - ((n - 1 + 1 : Nat) : ℂ)).im = 0 := by simp [Complex.exp_im]
  unfold eml
  rw [lowerLog_exp_of_im_zero him]
  have hn' : n - 1 + 1 = n := by omega
  rw [hn']; ring

/-- Reusable `sqrt(u)` (`111111111EEE1EE11EE1EEEE1EE111 u E1EEE1EE1E1E`, +42 bits, strict `ℂ`)
    for any real `r > 1` (`log r > 0`). -/
private def wrapSqrtBits (p : List Bool) : List Bool :=
  lnEMinusLn2Bits ++ [true, true, true] ++ p ++
    [false, true, false, false, false, true, false, false, true, false, true, false]

private theorem evalRpn_wrapSqrt_pos_gt_one (p : List Bool) {r : ℝ} (hr : 1 < r)
    (hp : evalRpn (1 : ℂ) eml p [] = some [(r : ℂ)]) :
    evalRpn (1 : ℂ) eml (wrapSqrtBits p) [] = some [(Real.sqrt r : ℂ)] := by
  unfold wrapSqrtBits
  rw [evalRpn_append, evalRpn_append, evalRpn_append]
  rw [evalRpn_lnEMinusLn2Bits]; dsimp only
  have h111 : evalRpn (1 : ℂ) eml [true, true, true]
      [Complex.log (Complex.exp 1 - lowerLog 2)] =
      some [1, 1, 1, Complex.log (Complex.exp 1 - lowerLog 2)] := rfl
  rw [h111]; dsimp only
  have hp' := evalRpn_shift (1 : ℂ) eml p [] [(r : ℂ)]
    [1, 1, 1, Complex.log (Complex.exp 1 - lowerLog 2)] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']; dsimp only
  change some [eml (eml (eml (Complex.log (Complex.exp 1 - lowerLog 2))
    (eml (eml 1 (eml 1 (eml (eml 1 (r : ℂ)) 1))) 1)) 1) 1] = _
  have hln : eml (1 : ℂ) (eml (eml 1 (r : ℂ)) 1) = (Real.log r : ℂ) := by
    have h := emlLn_eq_log (r : ℂ)
    have hpos : (0 : ℝ) < r := by linarith
    simpa [emlLn, Complex.ofReal_log hpos.le] using h
  rw [hln]
  have hlog_ne : (Real.log r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos hr))
  rw [halfStrict_eq hlog_ne, appendExp_eq]
  congr 2
  have hpos : (0 : ℝ) < r := by linarith
  rw [show (Real.log r : ℂ) / 2 = ((Real.log r / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
  congr 1; ring

/-- Helper: lift `wrapMobiusHalfBits` to `EmlExt` on a nonzero finite real `r ∉ {0, 1/2}`. -/
private theorem evalRpn_ext_mobiusHalf_real (p : List Bool) {r : ℝ} (hr0 : r ≠ 0) (hr2 : 2 * r - 1 ≠ 0)
    (hp : evalRpn (.finite 1) extEml p [] = some [.finite (r : ℂ)]) :
    evalRpn (.finite 1) extEml (wrapMobiusHalfBits p) [] =
      some [.finite (((r / (2 * r - 1) : ℝ) : ℂ))] := by
  rw [evalRpn_wrap_mobiusHalf (.finite 1) extEml p (.finite (r : ℂ)) hp]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
  have hr2C : (2 : ℂ) * (r : ℂ) - 1 ≠ 0 := by
    rw [show (2 : ℂ) * (r : ℂ) - 1 = ((2 * r - 1 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hr2
  have h1 : extEml (.finite 1) (.finite 1) = .finite (eml (1 : ℂ) 1) := extEml_finite one_ne_zero
  have h2 : extEml (.finite (eml (1 : ℂ) 1)) (.finite 1) = .finite (eml (eml (1 : ℂ) 1) 1) :=
    extEml_finite one_ne_zero
  have h3 : extEml (.finite (eml (eml (1 : ℂ) 1) 1)) (.finite 1) =
      .finite (eml (eml (eml (1 : ℂ) 1) 1) 1) := extEml_finite one_ne_zero
  have h1v : extEml (.finite 1) (.finite (r : ℂ)) = .finite (eml (1 : ℂ) (r : ℂ)) :=
    extEml_finite hrC
  have h3ne : eml (eml (eml (1 : ℂ) 1) 1) 1 ≠ 0 := by
    rw [eml_one_one, appendExp_eq, appendExp_eq]; exact Complex.exp_ne_zero _
  have hK : extEml (.finite (eml (1 : ℂ) (r : ℂ))) (.finite (eml (eml (eml (1 : ℂ) 1) 1) 1)) =
      .finite (eml (eml (1 : ℂ) (r : ℂ)) (eml (eml (eml (1 : ℂ) 1) 1) 1)) := extEml_finite h3ne
  have hK1 : extEml (.finite (eml (eml (1 : ℂ) (r : ℂ)) (eml (eml (eml (1 : ℂ) 1) 1) 1))) (.finite 1) =
      .finite (eml (eml (eml (1 : ℂ) (r : ℂ)) (eml (eml (eml (1 : ℂ) 1) 1) 1)) 1) :=
    extEml_finite one_ne_zero
  have hK1ne : eml (eml (eml (1 : ℂ) (r : ℂ)) (eml (eml (eml (1 : ℂ) 1) 1) 1)) 1 ≠ 0 := by
    rw [appendExp_eq]; exact Complex.exp_ne_zero _
  have hC : extEml (.finite (eml (1 : ℂ) 1))
      (.finite (eml (eml (eml (1 : ℂ) (r : ℂ)) (eml (eml (eml (1 : ℂ) 1) 1) 1)) 1)) =
      .finite (eml (eml (1 : ℂ) 1) (eml (eml (eml (1 : ℂ) (r : ℂ)) (eml (eml (eml (1 : ℂ) 1) 1) 1)) 1)) :=
    extEml_finite hK1ne
  have hCval : eml (eml (1 : ℂ) 1) (eml (eml (eml (1 : ℂ) (r : ℂ)) (eml (eml (eml (1 : ℂ) 1) 1) 1)) 1) =
      Complex.exp (Complex.exp 1) * (2 * (r : ℂ) - 1) / (r : ℂ) := by
    rw [mobiusKernel_eq hrC, appendExp_eq, appendExp_eq]
    unfold eml
    have him : (Complex.exp (Complex.exp 1) / (r : ℂ) - Complex.exp (Complex.exp 1)).im = 0 := by
      rw [Complex.sub_im, div_real_im_zero, exp_exp_one_im, sub_self]
    rw [lowerLog_exp_of_im_zero him]
    field_simp [hrC]; ring
  have hCne : eml (eml (1 : ℂ) 1) (eml (eml (eml (1 : ℂ) (r : ℂ)) (eml (eml (eml (1 : ℂ) 1) 1) 1)) 1) ≠ 0 := by
    rw [hCval]; exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hr2C) hrC
  rw [h1, h2, h3, h1v, hK, hK1, hC, extEml_finite hCne, extEml_finite one_ne_zero]
  have him : (Complex.exp (Complex.exp (1 : ℂ)) / (r : ℂ)).im = 0 := div_real_im_zero r
  rw [wrapMobiusHalf_eq hrC hr2C (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; exact Real.pi_pos)]
  push_cast; rfl

/-- Helper: lift `wrapMobiusSubBits` to `EmlExt` on a nonzero finite real `r ∉ {0, 1}`. -/
private theorem evalRpn_ext_mobiusSub_real (p : List Bool) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r - 1 ≠ 0)
    (hp : evalRpn (.finite 1) extEml p [] = some [.finite (r : ℂ)]) :
    evalRpn (.finite 1) extEml (wrapMobiusSubBits p) [] =
      some [.finite (((r / (r - 1) : ℝ) : ℂ))] := by
  rw [evalRpn_wrap_mobiusSub (.finite 1) extEml p (.finite (r : ℂ)) hp]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
  have hr1C : (r : ℂ) - 1 ≠ 0 := by
    rw [show (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hr1
  have h1 : extEml (.finite 1) (.finite 1) = .finite (eml (1 : ℂ) 1) := extEml_finite one_ne_zero
  have h1v : extEml (.finite 1) (.finite (r : ℂ)) = .finite (eml (1 : ℂ) (r : ℂ)) := extEml_finite hrC
  have hA : extEml (.finite (eml (1 : ℂ) (r : ℂ))) (.finite 1) = .finite (eml (eml (1 : ℂ) (r : ℂ)) 1) :=
    extEml_finite one_ne_zero
  have hA1 : extEml (.finite (eml (eml (1 : ℂ) (r : ℂ)) 1)) (.finite 1) =
      .finite (eml (eml (eml (1 : ℂ) (r : ℂ)) 1) 1) := extEml_finite one_ne_zero
  have hA1ne : eml (eml (eml (1 : ℂ) (r : ℂ)) 1) 1 ≠ 0 := by
    rw [appendExp_eq]; exact Complex.exp_ne_zero _
  have hB : extEml (.finite (eml (1 : ℂ) 1)) (.finite (eml (eml (eml (1 : ℂ) (r : ℂ)) 1) 1)) =
      .finite (eml (eml (1 : ℂ) 1) (eml (eml (eml (1 : ℂ) (r : ℂ)) 1) 1)) := extEml_finite hA1ne
  have hBval : eml (eml (1 : ℂ) 1) (eml (eml (eml (1 : ℂ) (r : ℂ)) 1) 1) =
      Complex.exp (Complex.exp 1) * ((r : ℂ) - 1) / (r : ℂ) := by
    have hAeq : eml (eml (1 : ℂ) (r : ℂ)) 1 = Complex.exp (Complex.exp 1) / (r : ℂ) := by
      rw [appendExp_eq]; unfold eml; rw [Complex.exp_sub, exp_lowerLog hrC]
    rw [hAeq, appendExp_eq, appendExp_eq]
    unfold eml
    rw [lowerLog_exp_of_im_zero (div_real_im_zero r)]
    field_simp [hrC]
  have hBne : eml (eml (1 : ℂ) 1) (eml (eml (eml (1 : ℂ) (r : ℂ)) 1) 1) ≠ 0 := by
    rw [hBval]; exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hr1C) hrC
  rw [h1, h1v, hA, hA1, hB, extEml_finite hBne, extEml_finite one_ne_zero]
  have him : (Complex.exp (Complex.exp (1 : ℂ)) / (r : ℂ)).im = 0 := div_real_im_zero r
  rw [wrapMobiusSub_eq hrC hr1C (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; exact Real.pi_pos)]
  push_cast; rfl

/-! ### 12 Strict (`ℂ`, zero `ln 0`) Round 2 constant records -/

/-- K = 49 strict → `5`. -/
def bits_five : List Bool := intProgramBits 5

theorem evalRpn_five : evalRpn (1 : ℂ) eml bits_five [] = some [(5 : ℂ)] := by
  simpa [bits_five] using evalRpn_intProgramBits 5 (by omega)

/-- K = 45 strict `dec(-3)` → `-4`. -/
def bits_negFour : List Bool :=
  [true, true] ++ bits_negThree ++ [false, true, false, false, true, true, false, false]

theorem evalRpn_negFour : evalRpn (1 : ℂ) eml bits_negFour [] = some [(-4 : ℂ)] := by
  unfold bits_negFour
  rw [evalRpn_wrap_dec_value bits_negThree (-3 : ℂ) evalRpn_negThree (by norm_num)]
  congr 2; norm_num

/-- K = 49 strict `mobiusSub(-3)` → `3/4`. -/
def bits_threeQuarters : List Bool := wrapMobiusSubBits bits_negThree

theorem evalRpn_threeQuarters : evalRpn (1 : ℂ) eml bits_threeQuarters [] = some [(3 : ℂ) / 4] := by
  unfold bits_threeQuarters
  have him : (Complex.exp (Complex.exp (1 : ℂ)) / (-3 : ℂ)).im = 0 := by
    simpa using div_real_im_zero (-3)
  rw [evalRpn_wrap_mobiusSub_value bits_negThree (-3 : ℂ) evalRpn_negThree
    (by norm_num) (by norm_num) (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; exact Real.pi_pos)]
  congr 2; norm_num

/-- K = 49 strict `mobiusOneMinus(-3)` → `-3/4`. -/
def bits_negThreeQuarters : List Bool := wrapMobiusOneMinusBits bits_negThree

theorem evalRpn_negThreeQuarters :
    evalRpn (1 : ℂ) eml bits_negThreeQuarters [] = some [-(3 : ℂ) / 4] := by
  unfold bits_negThreeQuarters
  rw [evalRpn_wrap_mobiusOneMinus_value bits_negThree (-3 : ℂ) evalRpn_negThree
    (by norm_num) (by norm_num)]
  congr 2; norm_num

/-- K = 51 strict `mobiusHalf(-1/2-strict)` → `1/4`. -/
def bits_quarter_strict : List Bool := wrapMobiusHalfBits bits_negHalf_strict

theorem evalRpn_quarter_strict :
    evalRpn (1 : ℂ) eml bits_quarter_strict [] = some [(1 : ℂ) / 4] := by
  unfold bits_quarter_strict
  have him : (Complex.exp (Complex.exp (1 : ℂ)) / (-(1 : ℂ) / 2)).im = 0 := by
    have h := div_real_im_zero (-1 / 2 : ℝ)
    push_cast at h; exact h
  rw [evalRpn_wrap_mobiusHalf_value bits_negHalf_strict (-(1 : ℂ) / 2)
    (by simpa using evalRpn_negHalf_strict) (by norm_num) (by norm_num)
    (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; exact Real.pi_pos)]
  congr 2; norm_num

/-- K = 31 strict `exp(3)` → `e^3`. -/
def bits_eCubed : List Bool := bits_three ++ [true, false]

theorem evalRpn_eCubed : evalRpn (1 : ℂ) eml bits_eCubed [] = some [Complex.exp 3] :=
  evalRpn_append_exp_value bits_three (3 : ℂ) evalRpn_three

/-- K = 71 strict `sqrt(3)` → `√3`. -/
def bits_sqrt3 : List Bool := wrapSqrtBits bits_three

theorem evalRpn_sqrt3 : evalRpn (1 : ℂ) eml bits_sqrt3 [] = some [(Real.sqrt 3 : ℂ)] :=
  evalRpn_wrapSqrt_pos_gt_one bits_three (r := 3) (by norm_num) (by simpa using evalRpn_three)

/-- K = 91 strict `sqrt(5)` → `√5`. -/
def bits_sqrt5 : List Bool := wrapSqrtBits bits_five

theorem evalRpn_sqrt5 : evalRpn (1 : ℂ) eml bits_sqrt5 [] = some [(Real.sqrt 5 : ℂ)] :=
  evalRpn_wrapSqrt_pos_gt_one bits_five (r := 5) (by norm_num) (by simpa using evalRpn_five)

/-- K = 45 strict `ln(4)` → `Complex.log 4`. -/
def bits_ln4 : List Bool := [true, true] ++ bits_four ++ [false, true, false, false]

theorem evalRpn_ln4 : evalRpn (1 : ℂ) eml bits_ln4 [] = some [Complex.log 4] :=
  evalRpn_wrap_ln_value bits_four (4 : ℂ) evalRpn_four

/-- K = 55 strict `ln(5)` → `Complex.log 5`. -/
def bits_ln5 : List Bool := [true, true] ++ bits_five ++ [false, true, false, false]

theorem evalRpn_ln5 : evalRpn (1 : ℂ) eml bits_ln5 [] = some [Complex.log 5] :=
  evalRpn_wrap_ln_value bits_five (5 : ℂ) evalRpn_five

/-- K = 81 strict `exp(iπ/2 - ln(iπ))` → `1/π` (branch-independent). -/
def bits_invPi_strict : List Bool :=
  (lnEMinusLn2Bits ++ [true] ++ bits_ipi_strict ++ [false, true, false, false] ++ bits_ipi_strict ++ [false]) ++
    [true, false]

theorem evalRpn_invPi_strict :
    evalRpn (1 : ℂ) eml bits_invPi_strict [] = some [1 / (Real.pi : ℂ)] := by
  unfold bits_invPi_strict
  rw [evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append]
  rw [evalRpn_lnEMinusLn2Bits]; dsimp only
  have h1 : evalRpn (1 : ℂ) eml [true] [Complex.log (Complex.exp 1 - lowerLog 2)] =
      some [1, Complex.log (Complex.exp 1 - lowerLog 2)] := rfl
  rw [h1]; dsimp only
  have hipi1 := evalRpn_shift (1 : ℂ) eml bits_ipi_strict [] [Real.pi * Complex.I]
    [1, Complex.log (Complex.exp 1 - lowerLog 2)] evalRpn_ipi_strict
  simp only [List.nil_append, List.singleton_append] at hipi1
  rw [hipi1]; dsimp only
  have hmid : evalRpn (1 : ℂ) eml [false, true, false, false]
      [Real.pi * Complex.I, 1, Complex.log (Complex.exp 1 - lowerLog 2)] =
      some [eml (Complex.log (Complex.exp 1 - lowerLog 2)) (Complex.exp (eml 1 (Real.pi * Complex.I)))] := by
    change some [eml (Complex.log (Complex.exp 1 - lowerLog 2)) (eml (eml 1 (Real.pi * Complex.I)) 1)] = _
    rw [appendExp_eq]
  rw [hmid]; dsimp only
  have hipi_ne : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)) Complex.I_ne_zero
  have hhalf_log : eml (Complex.log (Complex.exp 1 - lowerLog 2)) (Complex.exp (eml 1 (Real.pi * Complex.I))) =
      lowerLog (Real.pi * Complex.I) - (Real.log 2 : ℂ) := by
    have h2 : lowerLog (2 : ℂ) = (Real.log 2 : ℂ) := by
      simpa using lowerLog_ofReal_pos (r := (2 : ℝ)) (by norm_num)
    have him : (Complex.exp (1 : ℂ) - lowerLog (Real.pi * Complex.I)).im = -(Real.pi / 2) := by
      rw [lowerLog_pi_I]; simp [Complex.exp_im]
    unfold eml
    rw [Complex.exp_log e_sub_ln2_ne_zero,
      lowerLog_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.pi_pos]), h2]
    ring
  rw [hhalf_log]
  have hipi2 := evalRpn_shift (1 : ℂ) eml bits_ipi_strict [] [Real.pi * Complex.I]
    [lowerLog (Real.pi * Complex.I) - (Real.log 2 : ℂ)] evalRpn_ipi_strict
  simp only [List.nil_append, List.singleton_append] at hipi2
  rw [hipi2]; dsimp only
  change some [eml (eml (lowerLog (Real.pi * Complex.I) - (Real.log 2 : ℂ)) (Real.pi * Complex.I)) 1] = _
  rw [appendExp_eq]
  congr 2
  unfold eml
  rw [Complex.exp_sub, exp_lowerLog hipi_ne]
  have hhalf_pi : Complex.exp (lowerLog (Real.pi * Complex.I) - (Real.log 2 : ℂ)) =
      (Real.pi / 2 : ℂ) * Complex.I := by
    rw [Complex.exp_sub, exp_lowerLog hipi_ne, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    push_cast; ring
  rw [hhalf_pi, Complex.exp_pi_div_two_mul_I]
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)]

/-- K = 99 strict `exp(π-strict)` → `e^π` (branch-independent). -/
def bits_ePi_strict : List Bool := bits_pi_strict ++ [true, false]

theorem evalRpn_ePi_strict :
    evalRpn (1 : ℂ) eml bits_ePi_strict [] = some [Complex.exp (Real.pi : ℂ)] :=
  evalRpn_append_exp_value bits_pi_strict (Real.pi : ℂ) evalRpn_pi_strict

/-! ### 10 `EmlExt` (`ln 0 = -∞`) Round 2 constant records -/

/-- K = 49 `mobiusHalf(-1/2)` → `1/4`. -/
def bits_quarter : List Bool := wrapMobiusHalfBits bits_negHalf

theorem evalRpn_quarter :
    evalRpn (.finite 1) extEml bits_quarter [] = some [.finite ((1 : ℂ) / 4)] := by
  have h := evalRpn_ext_mobiusHalf_real bits_negHalf (r := -1 / 2) (by norm_num) (by norm_num)
    (by simpa [neg_div] using evalRpn_negHalf)
  simpa [bits_quarter] using by
    rw [h]; congr 2; norm_num

/-- K = 45 `mobiusSub(-3/2)` → `3/5`. -/
def bits_threeFifths : List Bool := wrapMobiusSubBits bits_negThreeHalves

theorem evalRpn_threeFifths :
    evalRpn (.finite 1) extEml bits_threeFifths [] = some [.finite ((3 : ℂ) / 5)] := by
  have h := evalRpn_ext_mobiusSub_real bits_negThreeHalves (r := -3 / 2) (by norm_num) (by norm_num)
    (by simpa [neg_div] using evalRpn_negThreeHalves)
  simpa [bits_threeFifths] using by
    rw [h]; congr 2; norm_num

/-- K = 45 `mobiusHalf(-2)` → `2/5`. -/
def bits_twoFifths : List Bool := wrapMobiusHalfBits bits_0x1fa1a8c

theorem evalRpn_twoFifths :
    evalRpn (.finite 1) extEml bits_twoFifths [] = some [.finite ((2 : ℂ) / 5)] := by
  have h := evalRpn_ext_mobiusHalf_real bits_0x1fa1a8c (r := -2) (by norm_num) (by norm_num)
    (by simpa using evalRpn_0x1fa1a8c)
  simpa [bits_twoFifths] using by
    rw [h]; congr 2; norm_num

/-- K = 27 `exp(-2)` → `1/e^2`. -/
def bits_invESq : List Bool := bits_0x1fa1a8c ++ [true, false]

theorem evalRpn_invESq :
    evalRpn (.finite 1) extEml bits_invESq [] = some [.finite (Complex.exp (-2))] := by
  unfold bits_invESq
  rw [evalRpn_append_exp (.finite 1) extEml bits_0x1fa1a8c (.finite (-2)) evalRpn_0x1fa1a8c,
    extEml_right_one]

/-- K = 31 `exp(1/2)` → `√e`. -/
def bits_sqrtE : List Bool := bits_half ++ [true, false]

theorem evalRpn_sqrtE :
    evalRpn (.finite 1) extEml bits_sqrtE [] = some [.finite (Complex.exp ((1 : ℂ) / 2))] := by
  unfold bits_sqrtE
  rw [evalRpn_append_exp (.finite 1) extEml bits_half (.finite ((1 : ℂ) / 2)) evalRpn_half,
    extEml_right_one]

/-- K = 93 `exp(π)` → `e^π` (Gelfond's constant, branch-independent). -/
def bits_ePi : List Bool := bits_pi ++ [true, false]

theorem evalRpn_ePi :
    evalRpn (.finite 1) extEml bits_ePi [] = some [.finite (Complex.exp (Real.pi : ℂ))] := by
  unfold bits_ePi
  rw [evalRpn_append_exp (.finite 1) extEml bits_pi (.finite (Real.pi : ℂ)) evalRpn_pi,
    extEml_right_one]

/-- Helper: lift `lnEMinusLn2Bits` into `EmlExt`. -/
private theorem evalRpn_ext_lnEMinusLn2 :
    evalRpn (.finite 1) extEml lnEMinusLn2Bits [] =
      some [.finite (Complex.log (Complex.exp 1 - lowerLog 2))] := by
  have h2 : evalRpn (.finite 1) extEml (intProgramBits 2) [] = some [.finite 2] := by
    simpa using evalRpn_ext_intProgramBits 2 (by omega)
  have hdecomp : lnEMinusLn2Bits =
      [true, true, true] ++ intProgramBits 2 ++ [false, false, true, false, false] := rfl
  rw [hdecomp, evalRpn_append, evalRpn_append]
  have hpre : evalRpn (.finite 1) extEml [true, true, true] [] =
      some [.finite 1, .finite 1, .finite 1] := rfl
  rw [hpre]; dsimp only
  have h2' := evalRpn_shift (.finite 1) extEml (intProgramBits 2) [] [.finite 2]
    [.finite 1, .finite 1, .finite 1] h2
  simp only [List.nil_append, List.singleton_append] at h2'
  rw [h2']; dsimp only
  change some [extEmlLn (extEml (.finite 1) (.finite 2))] = _
  rw [extEml_finite (by norm_num : (2 : ℂ) ≠ 0),
    extEmlLn_finite_ne_zero (show eml (1 : ℂ) 2 ≠ 0 from e_sub_ln2_ne_zero)]
  rfl

/-- Helper: lift `halfStrict` (`lnEMinusLn2Bits ++ [true] ++ p ++ [false, true, false, false, true, false]`)
    to `EmlExt` for any nonzero `u : ℂ`. -/
private theorem evalRpn_ext_halfStrict (p : List Bool) {u : ℂ} (hu : u ≠ 0)
    (hp : evalRpn (.finite 1) extEml p [] = some [.finite u]) :
    evalRpn (.finite 1) extEml
      (lnEMinusLn2Bits ++ [true] ++ p ++ [false, true, false, false, true, false]) [] =
      some [.finite (u / 2)] := by
  rw [evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_ext_lnEMinusLn2]; dsimp only
  have h1 : evalRpn (.finite 1) extEml [true]
      [.finite (Complex.log (Complex.exp 1 - lowerLog 2))] =
      some [.finite 1, .finite (Complex.log (Complex.exp 1 - lowerLog 2))] := rfl
  rw [h1]; dsimp only
  have hp' := evalRpn_shift (.finite 1) extEml p [] [.finite u]
    [.finite 1, .finite (Complex.log (Complex.exp 1 - lowerLog 2))] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']; dsimp only
  change some [extEml (extEml (.finite (Complex.log (Complex.exp 1 - lowerLog 2)))
    (extEml (extEml (.finite 1) (.finite u)) (.finite 1))) (.finite 1)] = _
  rw [extEml_finite hu, extEml_right_one, extEml_finite (Complex.exp_ne_zero _), extEml_right_one]
  congr 2
  have h := halfStrict_eq hu
  simpa [appendExp_eq] using h

/-- K = 63 `exp(half(-ln 2))` → `1/√2`. -/
def bits_invSqrt2 : List Bool :=
  (lnEMinusLn2Bits ++ [true] ++ bits_negLn2 ++ [false, true, false, false, true, false]) ++ [true, false]

theorem evalRpn_invSqrt2 :
    evalRpn (.finite 1) extEml bits_invSqrt2 [] = some [.finite (1 / (Real.sqrt 2 : ℂ))] := by
  unfold bits_invSqrt2
  have hne : (-(Real.log 2 : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (by norm_num))))
  have hhalf := evalRpn_ext_halfStrict bits_negLn2 hne (by
    have h := evalRpn_negLn2
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)] at h
    exact h)
  rw [evalRpn_append_exp (.finite 1) extEml _ _ hhalf, extEml_right_one]
  congr 2
  rw [show (-(Real.log 2 : ℂ)) / 2 = ((-(Real.log 2 / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]
  have hlog : Real.log 2 * (1 / 2 : ℝ) = Real.log 2 / 2 := by ring
  rw [hlog]; push_cast; ring

/-- K = 77 `exp(iπ/2 - ln(iπ))` → `1/π` (branch-independent, uses `ln 0`). -/
def bits_invPi : List Bool :=
  (lnEMinusLn2Bits ++ [true] ++ bits_0x1fa1a8 ++ [false, true, false, false] ++ bits_0x1fa1a8 ++ [false]) ++ [true, false]

theorem evalRpn_invPi :
    evalRpn (.finite 1) extEml bits_invPi [] = some [.finite (1 / (Real.pi : ℂ))] := by
  unfold bits_invPi
  rw [evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append]
  rw [evalRpn_ext_lnEMinusLn2]; dsimp only
  have h1 : evalRpn (.finite 1) extEml [true]
      [.finite (Complex.log (Complex.exp 1 - lowerLog 2))] =
      some [.finite 1, .finite (Complex.log (Complex.exp 1 - lowerLog 2))] := rfl
  rw [h1]; dsimp only
  have hipi1 := evalRpn_shift (.finite 1) extEml bits_0x1fa1a8 [] [.finite (Real.pi * Complex.I)]
    [.finite 1, .finite (Complex.log (Complex.exp 1 - lowerLog 2))] evalRpn_0x1fa1a8
  simp only [List.nil_append, List.singleton_append] at hipi1
  rw [hipi1]; dsimp only
  have hipi_ne : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)) Complex.I_ne_zero
  have hmid : evalRpn (.finite 1) extEml [false, true, false, false]
      [.finite (Real.pi * Complex.I), .finite 1, .finite (Complex.log (Complex.exp 1 - lowerLog 2))] =
      some [.finite (eml (Complex.log (Complex.exp 1 - lowerLog 2)) (Complex.exp (eml 1 (Real.pi * Complex.I))))] := by
    change some [extEml (.finite (Complex.log (Complex.exp 1 - lowerLog 2)))
      (extEml (extEml (.finite 1) (.finite (Real.pi * Complex.I))) (.finite 1))] = _
    rw [extEml_finite hipi_ne, extEml_right_one, extEml_finite (Complex.exp_ne_zero _)]
  rw [hmid]; dsimp only
  have hhalf_log : eml (Complex.log (Complex.exp 1 - lowerLog 2)) (Complex.exp (eml 1 (Real.pi * Complex.I))) =
      lowerLog (Real.pi * Complex.I) - (Real.log 2 : ℂ) := by
    have h2 : lowerLog (2 : ℂ) = (Real.log 2 : ℂ) := by
      simpa using lowerLog_ofReal_pos (r := (2 : ℝ)) (by norm_num)
    have him : (Complex.exp (1 : ℂ) - lowerLog (Real.pi * Complex.I)).im = -(Real.pi / 2) := by
      rw [lowerLog_pi_I]; simp [Complex.exp_im]
    unfold eml
    rw [Complex.exp_log e_sub_ln2_ne_zero,
      lowerLog_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.pi_pos]), h2]
    ring
  rw [hhalf_log]
  have hipi2 := evalRpn_shift (.finite 1) extEml bits_0x1fa1a8 [] [.finite (Real.pi * Complex.I)]
    [.finite (lowerLog (Real.pi * Complex.I) - (Real.log 2 : ℂ))] evalRpn_0x1fa1a8
  simp only [List.nil_append, List.singleton_append] at hipi2
  rw [hipi2]; dsimp only
  change some [extEml (extEml (.finite (lowerLog (Real.pi * Complex.I) - (Real.log 2 : ℂ)))
    (.finite (Real.pi * Complex.I))) (.finite 1)] = _
  rw [extEml_finite hipi_ne, extEml_right_one]
  congr 3
  unfold eml
  rw [Complex.exp_sub, exp_lowerLog hipi_ne]
  have hhalf_pi : Complex.exp (lowerLog (Real.pi * Complex.I) - (Real.log 2 : ℂ)) =
      (Real.pi / 2 : ℂ) * Complex.I := by
    rw [Complex.exp_sub, exp_lowerLog hipi_ne, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    push_cast; ring
  rw [hhalf_pi, Complex.exp_pi_div_two_mul_I]
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)]

/-- K = 63 `111111111E1EEEE11E1E1EEE11EEEE1EE1111111E1EEEE11E1E1EEEE1EE1E1E` → `-i` (lower cut, uses `ln 0`). -/
def bits_negI : List Bool :=
  [true, true, true] ++ bits_0x1fa1a8c ++ [false, false, true, false, false, true] ++
    bits_0x1fa1a8 ++ [false, true, false, false, true, false, true, false]

private theorem eml_one_negTwo_ne_zero : Complex.exp (1 : ℂ) - lowerLog (-2) ≠ 0 := by
  have hlog : lowerLog (-2 : ℂ) = (Real.log 2 : ℂ) - Real.pi * Complex.I := by
    have h := lowerLog_ofReal_neg (r := (-2 : ℝ)) (by norm_num)
    rw [show ((-2 : ℝ) : ℂ) = (-2 : ℂ) by norm_num, show -(-2 : ℝ) = (2 : ℝ) by norm_num] at h
    exact h
  rw [hlog, exp_one_eq_ofReal]
  intro hc
  have him := congrArg Complex.im hc
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_im,
    Complex.I_re, Complex.zero_im, mul_one, mul_zero, add_zero] at him
  linarith [Real.pi_pos]

theorem evalRpn_negI :
    evalRpn (.finite 1) extEml bits_negI [] = some [.finite (-Complex.I)] := by
  unfold bits_negI
  rw [evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append]
  have hpre : evalRpn (.finite 1) extEml [true, true, true] [] =
      some [.finite 1, .finite 1, .finite 1] := rfl
  rw [hpre]; dsimp only
  have hm2 := evalRpn_shift (.finite 1) extEml bits_0x1fa1a8c [] [.finite (-2)]
    [.finite 1, .finite 1, .finite 1] evalRpn_0x1fa1a8c
  simp only [List.nil_append, List.singleton_append] at hm2
  rw [hm2]; dsimp only
  have hmid : evalRpn (.finite 1) extEml [false, false, true, false, false, true]
      [.finite (-2), .finite 1, .finite 1, .finite 1] =
      some [.finite 1, .finite (Complex.log (eml (1 : ℂ) (-2)))] := by
    change some [.finite 1, extEmlLn (extEml (.finite 1) (.finite (-2)))] = _
    rw [extEml_finite (by norm_num : (-2 : ℂ) ≠ 0),
      extEmlLn_finite_ne_zero (show eml (1 : ℂ) (-2) ≠ 0 from eml_one_negTwo_ne_zero)]
  rw [hmid]; dsimp only
  have hipi := evalRpn_shift (.finite 1) extEml bits_0x1fa1a8 [] [.finite (Real.pi * Complex.I)]
    [.finite 1, .finite (Complex.log (eml (1 : ℂ) (-2)))] evalRpn_0x1fa1a8
  simp only [List.nil_append, List.singleton_append] at hipi
  rw [hipi]; dsimp only
  have hipi_ne : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)) Complex.I_ne_zero
  change some [extEml (extEml (extEml (.finite (Complex.log (eml (1 : ℂ) (-2))))
    (extEml (extEml (.finite 1) (.finite (Real.pi * Complex.I))) (.finite 1))) (.finite 1)) (.finite 1)] = _
  rw [extEml_finite hipi_ne, extEml_right_one, extEml_finite (Complex.exp_ne_zero _),
    extEml_right_one, extEml_right_one]
  congr 3
  have him : (Complex.exp (1 : ℂ) - lowerLog (Real.pi * Complex.I)).im = -(Real.pi / 2) := by
    rw [lowerLog_pi_I]; simp [Complex.exp_im]
  have hinner : eml (Complex.log (eml (1 : ℂ) (-2))) (Complex.exp (eml 1 (Real.pi * Complex.I))) =
      lowerLog (Real.pi * Complex.I) - lowerLog (-2 : ℂ) := by
    unfold eml
    rw [Complex.exp_log eml_one_negTwo_ne_zero,
      lowerLog_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.pi_pos])]
    ring
  rw [hinner, Complex.exp_sub, exp_lowerLog hipi_ne, exp_lowerLog (by norm_num : (-2 : ℂ) ≠ 0)]
  rw [show (Real.pi : ℂ) * Complex.I / (-2 : ℂ) = -((Real.pi / 2 : ℂ) * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- Strict 61-bit `ln(5/4)` = `mobiusSub(5)` minus trailing `1E`. -/
private def ln54Bits : List Bool :=
  [true, true, true, false, true] ++ bits_five ++ [false, true, false, true, false, false, false]

private theorem evalRpn_ext_ln54 :
    evalRpn (.finite 1) extEml ln54Bits [] = some [.finite (Real.log (5 / 4) : ℂ)] := by
  unfold ln54Bits
  rw [evalRpn_append, evalRpn_append]
  have hpre : evalRpn (.finite 1) extEml [true, true, true, false, true] [] =
      some [.finite 1, extEml (.finite 1) (.finite 1), .finite 1] := rfl
  rw [hpre]; dsimp only
  have h5' := evalRpn_shift (.finite 1) extEml bits_five [] [.finite (5 : ℂ)]
    [.finite 1, extEml (.finite 1) (.finite 1), .finite 1] (by simpa [bits_five] using evalRpn_ext_intProgramBits 5 (by omega))
  simp only [List.nil_append, List.singleton_append] at h5'
  rw [h5']; dsimp only
  change some [extEml (.finite 1)
    (extEml (extEml (.finite 1) (.finite 1))
      (extEml (extEml (extEml (.finite 1) (.finite (5 : ℂ))) (.finite 1)) (.finite 1)))] = _
  have h1 : extEml (.finite 1) (.finite 1) = .finite (Complex.exp 1) := by
    rw [extEml_finite one_ne_zero, eml_one_one]
  have h5ne : (5 : ℂ) ≠ 0 := by norm_num
  have hB : Complex.exp (eml (1 : ℂ) 5) = Complex.exp (Complex.exp 1) / 5 := by
    unfold eml; rw [Complex.exp_sub, exp_lowerLog h5ne]
  rw [h1, extEml_finite h5ne, extEml_right_one, extEml_right_one,
    extEml_finite (Complex.exp_ne_zero _)]
  have hmid : eml (Complex.exp 1) (Complex.exp (Complex.exp (eml (1 : ℂ) 5))) =
      Complex.exp (Complex.exp 1) * (4 : ℂ) / 5 := by
    rw [hB]; unfold eml
    rw [lowerLog_exp_of_im_zero (by simpa using div_real_im_zero 5)]
    ring
  rw [hmid]
  have hmid_ne : Complex.exp (Complex.exp 1) * (4 : ℂ) / 5 ≠ 0 :=
    div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (by norm_num)) h5ne
  rw [extEml_finite hmid_ne]
  congr 2
  unfold eml
  have hpos : (0 : ℝ) < Real.exp (Real.exp 1) * (4 / 5) :=
    mul_pos (Real.exp_pos _) (by norm_num)
  have hcast : Complex.exp (Complex.exp (1 : ℂ)) * (4 : ℂ) / 5 =
      ((Real.exp (Real.exp 1) * (4 / 5) : ℝ) : ℂ) := by
    rw [exp_exp_one_eq_ofReal]; push_cast; ring
  rw [hcast, lowerLog_ofReal_pos hpos, Real.log_mul (ne_of_gt (Real.exp_pos _)) (by norm_num),
    Real.log_exp, exp_one_eq_ofReal,
    show (4 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]
  push_cast; ring

/-- K = 127 golden ratio `φ = (1 + √5)/2` (`exp(half(ln(5/4))) - (-1/2)`, uses `ln 0`). -/
def bits_phi : List Bool :=
  (lnEMinusLn2Bits ++ [true] ++ ln54Bits ++ [false, true, false, false, true, false]) ++
    bits_negHalf ++ [true, false, false]

theorem evalRpn_phi :
    evalRpn (.finite 1) extEml bits_phi [] =
      some [.finite ((1 + (Real.sqrt 5 : ℂ)) / 2)] := by
  unfold bits_phi
  rw [evalRpn_append, evalRpn_append]
  have hlog_ne : (Real.log (5 / 4) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (by norm_num)))
  have hhalf := evalRpn_ext_halfStrict ln54Bits hlog_ne evalRpn_ext_ln54
  rw [hhalf]; dsimp only
  have hnh := evalRpn_shift (.finite 1) extEml bits_negHalf [] [.finite (-(1 : ℂ) / 2)]
    [.finite ((Real.log (5 / 4) : ℂ) / 2)] (by simpa [neg_div] using evalRpn_negHalf)
  simp only [List.nil_append, List.singleton_append] at hnh
  rw [hnh]; dsimp only
  change some [extEml (.finite ((Real.log (5 / 4) : ℂ) / 2))
    (extEml (.finite (-(1 : ℂ) / 2)) (.finite 1))] = _
  rw [extEml_right_one, extEml_finite (Complex.exp_ne_zero _)]
  congr 2
  unfold eml
  have him : (-(1 : ℂ) / 2).im = 0 := by simp
  rw [lowerLog_exp_of_im_zero him]
  have hsqrt : Complex.exp ((Real.log (5 / 4) : ℂ) / 2) = (Real.sqrt 5 : ℂ) / 2 := by
    rw [show (Real.log (5 / 4) : ℂ) / 2 = ((Real.log (5 / 4) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    have hr : Real.exp (Real.log (5 / 4) / 2) = Real.sqrt 5 / 2 := by
      rw [show Real.log (5 / 4) / 2 = Real.log (5 / 4) * (1 / 2) by ring,
        ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5 / 4), ← Real.sqrt_eq_rpow,
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hr]; push_cast; rfl
  rw [hsqrt]; ring

end Eml.Round2Records
