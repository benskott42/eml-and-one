/-
  Machine-checked Lean 4 + Mathlib proofs for 27 Round 3 iconic constant records
  (bringing the total machine-checked closed constant catalog from 73 to 100):

  - Strict (`ℂ`, zero `ln 0`, 14 records):
    `1/(2π)-strict` (K=89), `τ-strict` (K=105), `ln π-strict` (K=95), `2/π-strict` (K=115),
    `π/2-strict` (K=127), `i^i-strict` (K=129), `e^i-strict` (K=61), `φ-strict` (K=129),
    `1/φ` (K=127), `φ²-strict` (K=131), `ln 10` (K=81), `1/ln 2-strict` (K=41),
    `∛2` (K=71), `√6` (K=101).
  - With `ln 0 = -∞` (`EmlExt`, 13 records):
    `1/(2π)` (K=87), `τ` (K=101), `ln π` (K=89), `2/π` (K=111), `π/2` (K=121),
    `π/4` (K=141), `√π` (K=125), `i^i` (K=123), `e^(π/2)` (K=123), `e^i` (K=59),
    `cos 1` (K=173), `sin 1` (K=223), `1/ln 2` (K=39).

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
import Eml.Round2Records
import Eml.Cert

namespace Eml.Round3Records

open Eml Eml.Binary Eml.BinaryAlgebra Eml.UnaryOps Eml.Records Eml.Extended Eml.MoreRecords
  Eml.Round2Records

/-! ### Shared helpers -/

private theorem eml_one_one : eml (1 : ℂ) 1 = Complex.exp 1 := cE_eq_exp_one

private theorem exp_one_eq_ofReal : Complex.exp (1 : ℂ) = ((Real.exp 1 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_exp]

private theorem exp_one_im_zero : (Complex.exp (1 : ℂ)).im = 0 := by
  rw [exp_one_eq_ofReal, Complex.ofReal_im]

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

private theorem lowerLog_pos_mul_I {r : ℝ} (hr : 0 < r) :
    lowerLog ((r : ℂ) * Complex.I) = (Real.log r : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by
  have hnot : ¬ isNegReal ((r : ℂ) * Complex.I) := by
    simp [isNegReal, ne_of_gt hr]
  rw [lowerLog_eq_log_of_not_isNegReal hnot]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  rw [Complex.log_mul hrC Complex.I_ne_zero, Complex.ofReal_log hr.le, Complex.log_I]
  · rw [Complex.arg_ofReal_of_nonneg hr.le, Complex.arg_I, zero_add]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem eml_one_ofReal_pos_ne_zero {r : ℝ} (hr : 0 < r)
    (hne_ee : r ≠ Real.exp (Real.exp 1)) : eml (1 : ℂ) (r : ℂ) ≠ 0 := by
  unfold eml
  rw [lowerLog_ofReal_pos hr, exp_one_eq_ofReal, ← Complex.ofReal_sub]
  apply Complex.ofReal_ne_zero.mpr
  intro hc
  have hlog : Real.log r = Real.exp 1 := by linarith
  exact hne_ee (by rw [← Real.exp_log hr, hlog])

/-- Strict 27-bit `ln(e − ln 2)` = `111111111EEE1EE11EE1EEEE1EE`. -/
private def lnEMinusLn2B : List Bool :=
  [true, true, true] ++ bits_two ++ [false, false, true, false, false]

private theorem evalRpn_lnEMinusLn2B :
    evalRpn (1 : ℂ) eml lnEMinusLn2B [] = some [Complex.log (Complex.exp 1 - lowerLog 2)] := by
  unfold lnEMinusLn2B
  rw [evalRpn_append, evalRpn_append]
  have h1 : evalRpn (1 : ℂ) eml [true, true, true] [] = some [1, 1, 1] := rfl
  rw [h1]; dsimp only
  have h2 := evalRpn_shift (1 : ℂ) eml bits_two [] [2] [1, 1, 1] evalRpn_two
  simp only [List.nil_append, List.singleton_append] at h2
  rw [h2]; dsimp only
  change some [emlLn (eml 1 2)] = _
  rw [emlLn_eq_log]
  rfl

private theorem evalRpn_ext_two :
    evalRpn (.finite 1) extEml bits_two [] = some [.finite 2] := by
  have h := (Eml.Cert.certify_sound (by decide +kernel : Eml.Cert.certify bits_two = some (.int 2))).2
  simpa [Eml.Cert.Sym.denote] using h

private theorem evalRpn_ext_twoPiI :
    evalRpn (.finite 1) extEml bits_twoPiI [] =
      some [.finite ((2 : ℂ) * (Real.pi : ℂ) * Complex.I)] := by
  have his : (Eml.Cert.certify bits_twoPiI).isSome = true := by decide +kernel
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp his
  have ⟨hc, he⟩ := Eml.Cert.certify_sound hs
  have hv : s.denote = (2 : ℂ) * (Real.pi : ℂ) * Complex.I := by
    have h1 := hc.symm.trans evalRpn_twoPiI
    simp only [Option.some.injEq, List.cons.injEq, and_true] at h1
    simpa [mul_assoc] using h1
  rwa [hv] at he

private theorem evalRpn_ext_ln2 :
    evalRpn (.finite 1) extEml bits_ln2 [] = some [.finite (Complex.log 2)] := by
  have h := (Eml.Cert.certify_sound (by decide +kernel : Eml.Cert.certify bits_ln2 = some (.ln (.int 2)))).2
  have hl2 : lowerLog (2 : ℂ) = Complex.log (2 : ℂ) :=
    lowerLog_eq_log_of_not_isNegReal (by simp [isNegReal])
  simpa [Eml.Cert.Sym.denote, hl2] using h

private theorem evalRpn_ext_lnEMinusLn2B :
    evalRpn (.finite 1) extEml lnEMinusLn2B [] =
      some [.finite (Complex.log (Complex.exp 1 - lowerLog 2))] := by
  unfold lnEMinusLn2B
  rw [evalRpn_append, evalRpn_append]
  have h1 : evalRpn (.finite 1) extEml [true, true, true] [] =
      some [.finite 1, .finite 1, .finite 1] := rfl
  rw [h1]; dsimp only
  have h2 := evalRpn_shift (.finite 1) extEml bits_two [] [.finite 2]
    [.finite 1, .finite 1, .finite 1] evalRpn_ext_two
  simp only [List.nil_append, List.singleton_append] at h2
  rw [h2]; dsimp only
  change some [extEmlLn (extEml (.finite 1) (.finite 2))] = _
  rw [extEml_finite (by norm_num : (2 : ℂ) ≠ 0),
    extEmlLn_finite_ne_zero (show eml (1 : ℂ) 2 ≠ 0 from e_sub_ln2_ne_zero)]
  rfl

/-- Reusable `wrapInvStrict` (`111 p EE1EE11E1EE1E`, +16 bits, strict `ℂ`) for positive real `r ≠ e^e`. -/
private def wrapInvStrictLogB (p : List Bool) : List Bool :=
  [true, true, true] ++ p ++
    [false, false, true, false, false, true, true, false, true, false, false]

private def wrapInvStrictB (p : List Bool) : List Bool :=
  wrapInvStrictLogB p ++ [true, false]

private theorem evalRpn_wrapInvStrictLog_pos (p : List Bool) {r : ℝ} (hr : 0 < r)
    (hne_ee : r ≠ Real.exp (Real.exp 1))
    (hp : evalRpn (1 : ℂ) eml p [] = some [(r : ℂ)]) :
    evalRpn (1 : ℂ) eml (wrapInvStrictLogB p) [] = some [-(Real.log r : ℂ)] := by
  unfold wrapInvStrictLogB
  rw [evalRpn_append, evalRpn_append]
  have h1 : evalRpn (1 : ℂ) eml [true, true, true] [] = some [1, 1, 1] := rfl
  rw [h1]; dsimp only
  have hp' := evalRpn_shift (1 : ℂ) eml p [] [(r : ℂ)] [1, 1, 1] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']; dsimp only
  change some [eml (emlLn (eml 1 (r : ℂ))) (eml (eml 1 1) 1)] = _
  have hneC : eml (1 : ℂ) (r : ℂ) ≠ 0 := eml_one_ofReal_pos_ne_zero hr hne_ee
  rw [emlLn_eq_log, eml_one_one, eml_right_one]
  have hval : eml (Complex.log (eml (1 : ℂ) (r : ℂ))) (Complex.exp (Complex.exp (1 : ℂ))) =
      -(Real.log r : ℂ) := by
    rw [eml, Complex.exp_log hneC, eml, lowerLog_ofReal_pos hr,
      lowerLog_exp_of_im_zero exp_one_im_zero]
    ring
  rw [hval]

private theorem evalRpn_wrapInvStrict_pos (p : List Bool) {r : ℝ} (hr : 0 < r)
    (hne_ee : r ≠ Real.exp (Real.exp 1))
    (hp : evalRpn (1 : ℂ) eml p [] = some [(r : ℂ)]) :
    evalRpn (1 : ℂ) eml (wrapInvStrictB p) [] = some [((1 / r : ℝ) : ℂ)] := by
  unfold wrapInvStrictB
  rw [evalRpn_append, evalRpn_wrapInvStrictLog_pos p hr hne_ee hp]; dsimp only
  change some [eml (-(Real.log r : ℂ)) 1] = _
  rw [eml_right_one, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hr]
  congr 2; push_cast; ring

/-- Reusable `wrapInvExt` (`11111E1EEEE p E1E`, +14 bits, `EmlExt`) for `z ≠ 0`. -/
private def wrapInvExtLogB (p : List Bool) : List Bool :=
  bits_0x7d0 ++ p ++ [false]

private def wrapInvExtB (p : List Bool) : List Bool :=
  wrapInvExtLogB p ++ [true, false]

private theorem evalRpn_wrapInvExtLog (p : List Bool) {z : ℂ} (hz : z ≠ 0)
    (hp : evalRpn (.finite 1) extEml p [] = some [.finite z]) :
    evalRpn (.finite 1) extEml (wrapInvExtLogB p) [] = some [.finite (-lowerLog z)] := by
  unfold wrapInvExtLogB
  rw [evalRpn_append, evalRpn_append, evalRpn_0x7d0]; dsimp only
  have hp' := evalRpn_shift (.finite 1) extEml p [] [.finite z] [.negInf] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']; dsimp only
  change some [extEml .negInf (.finite z)] = _
  simp [extEml, extExp, extLowerLog, extSub, hz]

private theorem evalRpn_wrapInvExt (p : List Bool) {z : ℂ} (hz : z ≠ 0)
    (hp : evalRpn (.finite 1) extEml p [] = some [.finite z]) :
    evalRpn (.finite 1) extEml (wrapInvExtB p) [] = some [.finite (1 / z)] := by
  unfold wrapInvExtB
  rw [evalRpn_append, evalRpn_wrapInvExtLog p hz hp]; dsimp only
  change some [extEml (.finite (-lowerLog z)) (.finite 1)] = _
  rw [extEml_right_one]
  congr 3; rw [Complex.exp_neg, exp_lowerLog hz, one_div]

/-- Reusable `wrapMul` (`1111 a EE1EE b E1EE1E`, +15 bits) for positive reals `a, b > 0`, `a ≠ e^e`. -/
private def wrapMulLogB (a b : List Bool) : List Bool :=
  [true, true, true, true] ++ a ++ [false, false, true, false, false] ++ b ++ [false, true, false, false]

private def wrapMulB (a b : List Bool) : List Bool :=
  wrapMulLogB a b ++ [true, false]

private theorem evalRpn_wrapMulLog_pos (a b : List Bool) {ra rb : ℝ} (ha : 0 < ra) (hb : 0 < rb)
    (hne_ee : ra ≠ Real.exp (Real.exp 1))
    (hpa : evalRpn (1 : ℂ) eml a [] = some [(ra : ℂ)])
    (hpb : evalRpn (1 : ℂ) eml b [] = some [(rb : ℂ)]) :
    evalRpn (1 : ℂ) eml (wrapMulLogB a b) [] = some [(Real.log (ra * rb) : ℂ)] := by
  unfold wrapMulLogB
  rw [evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append]
  have h1 : evalRpn (1 : ℂ) eml [true, true, true, true] [] = some [1, 1, 1, 1] := rfl
  rw [h1]; dsimp only
  have ha' := evalRpn_shift (1 : ℂ) eml a [] [(ra : ℂ)] [1, 1, 1, 1] hpa
  simp only [List.nil_append, List.singleton_append] at ha'
  rw [ha']; dsimp only
  have hneC : eml (1 : ℂ) (ra : ℂ) ≠ 0 := eml_one_ofReal_pos_ne_zero ha hne_ee
  have hmid : evalRpn (1 : ℂ) eml [false, false, true, false, false] [(ra : ℂ), 1, 1, 1, 1] =
      some [Complex.log (eml (1 : ℂ) (ra : ℂ)), 1] := by
    change some [emlLn (eml 1 (ra : ℂ)), 1] = _
    rw [emlLn_eq_log]
  rw [hmid]; dsimp only
  have hb' := evalRpn_shift (1 : ℂ) eml b [] [(rb : ℂ)] [Complex.log (eml (1 : ℂ) (ra : ℂ)), 1] hpb
  simp only [List.nil_append, List.singleton_append] at hb'
  rw [hb']; dsimp only
  change some [eml 1 (eml (eml (Complex.log (eml (1 : ℂ) (ra : ℂ))) (rb : ℂ)) 1)] = _
  have hsum : eml (Complex.log (eml (1 : ℂ) (ra : ℂ))) (rb : ℂ) =
      ((Real.exp 1 - Real.log (ra * rb) : ℝ) : ℂ) := by
    rw [eml, Complex.exp_log hneC, eml, lowerLog_ofReal_pos ha, lowerLog_ofReal_pos hb,
      exp_one_eq_ofReal, Real.log_mul (ne_of_gt ha) (ne_of_gt hb)]
    push_cast; ring
  rw [hsum, eml_right_one]
  congr 2; unfold eml
  rw [lowerLog_exp_of_im_zero (Complex.ofReal_im _), exp_one_eq_ofReal]
  push_cast; ring

private theorem evalRpn_wrapMul_pos (a b : List Bool) {ra rb : ℝ} (ha : 0 < ra) (hb : 0 < rb)
    (hne_ee : ra ≠ Real.exp (Real.exp 1))
    (hpa : evalRpn (1 : ℂ) eml a [] = some [(ra : ℂ)])
    (hpb : evalRpn (1 : ℂ) eml b [] = some [(rb : ℂ)]) :
    evalRpn (1 : ℂ) eml (wrapMulB a b) [] = some [((ra * rb : ℝ) : ℂ)] := by
  unfold wrapMulB
  rw [evalRpn_append, evalRpn_wrapMulLog_pos a b ha hb hne_ee hpa hpb]; dsimp only
  change some [eml (Real.log (ra * rb) : ℂ) 1] = _
  rw [eml_right_one, ← Complex.ofReal_exp, Real.exp_log (mul_pos ha hb)]

private theorem evalRpn_ext_wrapMul_pos (a b : List Bool) {ra rb : ℝ} (ha : 0 < ra) (hb : 0 < rb)
    (hne_ee : ra ≠ Real.exp (Real.exp 1))
    (hpa : evalRpn (.finite 1) extEml a [] = some [.finite (ra : ℂ)])
    (hpb : evalRpn (.finite 1) extEml b [] = some [.finite (rb : ℂ)]) :
    evalRpn (.finite 1) extEml (wrapMulB a b) [] = some [.finite ((ra * rb : ℝ) : ℂ)] := by
  unfold wrapMulB wrapMulLogB
  rw [evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append]
  have h1 : evalRpn (.finite 1) extEml [true, true, true, true] [] =
      some [.finite 1, .finite 1, .finite 1, .finite 1] := rfl
  rw [h1]; dsimp only
  have ha' := evalRpn_shift (.finite 1) extEml a [] [.finite (ra : ℂ)]
    [.finite 1, .finite 1, .finite 1, .finite 1] hpa
  simp only [List.nil_append, List.singleton_append] at ha'
  rw [ha']; dsimp only
  have hneC : eml (1 : ℂ) (ra : ℂ) ≠ 0 := eml_one_ofReal_pos_ne_zero ha hne_ee
  have hmid : evalRpn (.finite 1) extEml [false, false, true, false, false]
      [.finite (ra : ℂ), .finite 1, .finite 1, .finite 1, .finite 1] =
      some [.finite (Complex.log (eml (1 : ℂ) (ra : ℂ))), .finite 1] := by
    change some [extEmlLn (extEml (.finite 1) (.finite (ra : ℂ))), .finite 1] = _
    rw [extEml_finite (Complex.ofReal_ne_zero.mpr (ne_of_gt ha)), extEmlLn_finite_ne_zero hneC]
  rw [hmid]; dsimp only
  have hb' := evalRpn_shift (.finite 1) extEml b [] [.finite (rb : ℂ)]
    [.finite (Complex.log (eml (1 : ℂ) (ra : ℂ))), .finite 1] hpb
  simp only [List.nil_append, List.singleton_append] at hb'
  rw [hb']; dsimp only
  change some [extEml (extEml (.finite 1) (extEml (extEml (.finite (Complex.log (eml (1 : ℂ) (ra : ℂ))))
    (.finite (rb : ℂ))) (.finite 1))) (.finite 1)] = _
  rw [extEml_finite (Complex.ofReal_ne_zero.mpr (ne_of_gt hb)), extEml_right_one,
    extEml_finite (Complex.exp_ne_zero _), extEml_right_one]
  congr 3
  have hsum : eml (Complex.log (eml (1 : ℂ) (ra : ℂ))) (rb : ℂ) =
      ((Real.exp 1 - Real.log (ra * rb) : ℝ) : ℂ) := by
    rw [eml, Complex.exp_log hneC, eml, lowerLog_ofReal_pos ha, lowerLog_ofReal_pos hb,
      exp_one_eq_ofReal, Real.log_mul (ne_of_gt ha) (ne_of_gt hb)]
    push_cast; ring
  rw [hsum]; unfold eml
  rw [lowerLog_exp_of_im_zero (Complex.ofReal_im _), exp_one_eq_ofReal]
  have hsimp : ((Real.exp 1 : ℝ) : ℂ) - ((Real.exp 1 - Real.log (ra * rb) : ℝ) : ℂ) =
      ((Real.log (ra * rb) : ℝ) : ℂ) := by push_cast; ring
  rw [hsimp, ← Complex.ofReal_exp, Real.exp_log (mul_pos ha hb)]

/-- Sign-agnostic `wrapDiv` (`111 b EE1EE1 a E1EE1E`, +15 bits) for `ra ≠ 0`, `rb > 0`, `rb ≠ e^e`. -/
private def wrapDivB (a b : List Bool) : List Bool :=
  [true, true, true] ++ b ++ [false, false, true, false, false, true] ++ a ++
    [false, true, false, false, true, false]

private theorem evalRpn_wrapDiv_anyReal (a b : List Bool) {ra rb : ℝ} (ha : ra ≠ 0) (hb : 0 < rb)
    (hne_ee : rb ≠ Real.exp (Real.exp 1))
    (hpa : evalRpn (1 : ℂ) eml a [] = some [(ra : ℂ)])
    (hpb : evalRpn (1 : ℂ) eml b [] = some [(rb : ℂ)]) :
    evalRpn (1 : ℂ) eml (wrapDivB a b) [] = some [((ra / rb : ℝ) : ℂ)] := by
  unfold wrapDivB
  rw [evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append]
  have h1 : evalRpn (1 : ℂ) eml [true, true, true] [] = some [1, 1, 1] := rfl
  rw [h1]; dsimp only
  have hb' := evalRpn_shift (1 : ℂ) eml b [] [(rb : ℂ)] [1, 1, 1] hpb
  simp only [List.nil_append, List.singleton_append] at hb'
  rw [hb']; dsimp only
  have hneC : eml (1 : ℂ) (rb : ℂ) ≠ 0 := eml_one_ofReal_pos_ne_zero hb hne_ee
  have hmid : evalRpn (1 : ℂ) eml [false, false, true, false, false, true] [(rb : ℂ), 1, 1, 1] =
      some [1, Complex.log (eml (1 : ℂ) (rb : ℂ))] := by
    change some [1, emlLn (eml 1 (rb : ℂ))] = _
    rw [emlLn_eq_log]
  rw [hmid]; dsimp only
  have ha' := evalRpn_shift (1 : ℂ) eml a [] [(ra : ℂ)] [1, Complex.log (eml (1 : ℂ) (rb : ℂ))] hpa
  simp only [List.nil_append, List.singleton_append] at ha'
  rw [ha']; dsimp only
  change some [eml (eml (Complex.log (eml (1 : ℂ) (rb : ℂ))) (eml (eml 1 (ra : ℂ)) 1)) 1] = _
  rw [eml_right_one, eml_right_one]
  congr 2
  rw [eml, Complex.exp_sub, Complex.exp_log hneC, exp_lowerLog (Complex.exp_ne_zero _),
    eml, eml, Complex.exp_sub, Complex.exp_sub,
    exp_lowerLog (Complex.ofReal_ne_zero.mpr (ne_of_gt hb)),
    exp_lowerLog (Complex.ofReal_ne_zero.mpr ha)]
  have hexp_ne : Complex.exp (Complex.exp (1 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hrb_ne : (rb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb)
  have hra_ne : (ra : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  push_cast
  field_simp [hexp_ne, hrb_ne, hra_ne]

private theorem evalRpn_ext_wrapDiv_anyReal (a b : List Bool) {ra rb : ℝ} (ha : ra ≠ 0) (hb : 0 < rb)
    (hne_ee : rb ≠ Real.exp (Real.exp 1))
    (hpa : evalRpn (.finite 1) extEml a [] = some [.finite (ra : ℂ)])
    (hpb : evalRpn (.finite 1) extEml b [] = some [.finite (rb : ℂ)]) :
    evalRpn (.finite 1) extEml (wrapDivB a b) [] = some [.finite ((ra / rb : ℝ) : ℂ)] := by
  unfold wrapDivB
  rw [evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append]
  have h1 : evalRpn (.finite 1) extEml [true, true, true] [] =
      some [.finite 1, .finite 1, .finite 1] := rfl
  rw [h1]; dsimp only
  have hb' := evalRpn_shift (.finite 1) extEml b [] [.finite (rb : ℂ)]
    [.finite 1, .finite 1, .finite 1] hpb
  simp only [List.nil_append, List.singleton_append] at hb'
  rw [hb']; dsimp only
  have hneC : eml (1 : ℂ) (rb : ℂ) ≠ 0 := eml_one_ofReal_pos_ne_zero hb hne_ee
  have hmid : evalRpn (.finite 1) extEml [false, false, true, false, false, true]
      [.finite (rb : ℂ), .finite 1, .finite 1, .finite 1] =
      some [.finite 1, .finite (Complex.log (eml (1 : ℂ) (rb : ℂ)))] := by
    change some [.finite 1, extEmlLn (extEml (.finite 1) (.finite (rb : ℂ)))] = _
    rw [extEml_finite (Complex.ofReal_ne_zero.mpr (ne_of_gt hb)), extEmlLn_finite_ne_zero hneC]
  rw [hmid]; dsimp only
  have ha' := evalRpn_shift (.finite 1) extEml a [] [.finite (ra : ℂ)]
    [.finite 1, .finite (Complex.log (eml (1 : ℂ) (rb : ℂ)))] hpa
  simp only [List.nil_append, List.singleton_append] at ha'
  rw [ha']; dsimp only
  change some [extEml (extEml (.finite (Complex.log (eml (1 : ℂ) (rb : ℂ))))
    (extEml (extEml (.finite 1) (.finite (ra : ℂ))) (.finite 1))) (.finite 1)] = _
  rw [extEml_finite (Complex.ofReal_ne_zero.mpr ha), extEml_right_one,
    extEml_finite (Complex.exp_ne_zero _), extEml_right_one]
  congr 3
  rw [eml, Complex.exp_sub, Complex.exp_log hneC, exp_lowerLog (Complex.exp_ne_zero _),
    eml, eml, Complex.exp_sub, Complex.exp_sub,
    exp_lowerLog (Complex.ofReal_ne_zero.mpr (ne_of_gt hb)),
    exp_lowerLog (Complex.ofReal_ne_zero.mpr ha)]
  have hexp_ne : Complex.exp (Complex.exp (1 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hrb_ne : (rb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb)
  have hra_ne : (ra : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  push_cast
  field_simp [hexp_ne, hrb_ne, hra_ne]

/-- Reusable `wrapHalf` (`z / 2` for any `z ≠ 0`). -/
private def wrapHalfB (p : List Bool) : List Bool :=
  lnEMinusLn2B ++ [true] ++ p ++ [false, true, false, false, true, false]

private theorem evalRpn_wrapHalf (p : List Bool) {z : ℂ} (hz : z ≠ 0)
    (hp : evalRpn (1 : ℂ) eml p [] = some [z]) :
    evalRpn (1 : ℂ) eml (wrapHalfB p) [] = some [z / 2] := by
  unfold wrapHalfB
  rw [evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_lnEMinusLn2B]; dsimp only
  have h1 : evalRpn (1 : ℂ) eml [true] [Complex.log (Complex.exp 1 - lowerLog 2)] =
      some [1, Complex.log (Complex.exp 1 - lowerLog 2)] := rfl
  rw [h1]; dsimp only
  have hp' := evalRpn_shift (1 : ℂ) eml p [] [z] [1, Complex.log (Complex.exp 1 - lowerLog 2)] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']; dsimp only
  change some [eml (eml (Complex.log (Complex.exp 1 - lowerLog 2)) (eml (eml 1 z) 1)) 1] = _
  rw [eml_right_one, eml_right_one]
  congr 2
  unfold eml
  rw [Complex.exp_sub, Complex.exp_log e_sub_ln2_ne_zero, exp_lowerLog (Complex.exp_ne_zero _),
    Complex.exp_sub, Complex.exp_sub, exp_lowerLog (by norm_num : (2 : ℂ) ≠ 0), exp_lowerLog hz]
  have hexp_ne : Complex.exp (Complex.exp (1 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hexp_ne, hz]

private theorem evalRpn_ext_wrapHalf (p : List Bool) {z : ℂ} (hz : z ≠ 0)
    (hp : evalRpn (.finite 1) extEml p [] = some [.finite z]) :
    evalRpn (.finite 1) extEml (wrapHalfB p) [] = some [.finite (z / 2)] := by
  unfold wrapHalfB
  rw [evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_ext_lnEMinusLn2B]; dsimp only
  have h1 : evalRpn (.finite 1) extEml [true] [.finite (Complex.log (Complex.exp 1 - lowerLog 2))] =
      some [.finite 1, .finite (Complex.log (Complex.exp 1 - lowerLog 2))] := rfl
  rw [h1]; dsimp only
  have hp' := evalRpn_shift (.finite 1) extEml p [] [.finite z]
    [.finite 1, .finite (Complex.log (Complex.exp 1 - lowerLog 2))] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']; dsimp only
  change some [extEml (extEml (.finite (Complex.log (Complex.exp 1 - lowerLog 2)))
    (extEml (extEml (.finite 1) (.finite z)) (.finite 1))) (.finite 1)] = _
  rw [extEml_finite hz, extEml_right_one, extEml_finite (Complex.exp_ne_zero _), extEml_right_one]
  congr 3
  unfold eml
  rw [Complex.exp_sub, Complex.exp_log e_sub_ln2_ne_zero, exp_lowerLog (Complex.exp_ne_zero _),
    Complex.exp_sub, Complex.exp_sub, exp_lowerLog (by norm_num : (2 : ℂ) ≠ 0), exp_lowerLog hz]
  have hexp_ne : Complex.exp (Complex.exp (1 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hexp_ne, hz]

/-- Append `[true, false]` (`exp`) in `ℂ` and `EmlExt`. -/
private theorem evalRpn_exp (p : List Bool) {z : ℂ}
    (hp : evalRpn (1 : ℂ) eml p [] = some [z]) :
    evalRpn (1 : ℂ) eml (p ++ [true, false]) [] = some [Complex.exp z] := by
  rw [evalRpn_append, hp]; dsimp only
  change some [eml z 1] = _; rw [eml_right_one]

private theorem evalRpn_ext_exp (p : List Bool) {z : ℂ}
    (hp : evalRpn (.finite 1) extEml p [] = some [.finite z]) :
    evalRpn (.finite 1) extEml (p ++ [true, false]) [] = some [.finite (Complex.exp z)] := by
  rw [evalRpn_append, hp]; dsimp only
  change some [extEml (.finite z) (.finite 1)] = _; rw [extEml_right_one]

/-- Reusable `wrapSqrt` in `ℂ` for any real `r > 1`. -/
private def wrapSqrtB (p : List Bool) : List Bool :=
  lnEMinusLn2B ++ [true, true, true] ++ p ++
    [false, true, false, false, false, true, false, false, true, false, true, false]

private theorem evalRpn_wrapSqrt_gt_one (p : List Bool) {r : ℝ} (hr : 1 < r)
    (hp : evalRpn (1 : ℂ) eml p [] = some [(r : ℂ)]) :
    evalRpn (1 : ℂ) eml (wrapSqrtB p) [] = some [(Real.sqrt r : ℂ)] := by
  unfold wrapSqrtB
  rw [evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_lnEMinusLn2B]; dsimp only
  have h111 : evalRpn (1 : ℂ) eml [true, true, true] [Complex.log (Complex.exp 1 - lowerLog 2)] =
      some [1, 1, 1, Complex.log (Complex.exp 1 - lowerLog 2)] := rfl
  rw [h111]; dsimp only
  have hp' := evalRpn_shift (1 : ℂ) eml p [] [(r : ℂ)]
    [1, 1, 1, Complex.log (Complex.exp 1 - lowerLog 2)] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']; dsimp only
  change some [eml (eml (eml (Complex.log (Complex.exp 1 - lowerLog 2))
    (eml (eml 1 (emlLn (r : ℂ))) 1)) 1) 1] = _
  have hr_pos : 0 < r := by linarith
  have hln : emlLn (r : ℂ) = (Real.log r : ℂ) := by
    rw [emlLn_eq_log, Complex.ofReal_log hr_pos.le]
  rw [hln, eml_right_one, eml_right_one, eml_right_one]
  congr 2
  have hlog_pos : 0 < Real.log r := Real.log_pos hr
  have hlog_ne : (Real.log r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hlog_pos)
  have hinner : Complex.exp (eml (Complex.log (Complex.exp 1 - lowerLog 2))
      (Complex.exp (eml 1 (Real.log r : ℂ)))) = (Real.log r : ℂ) / 2 := by
    unfold eml
    rw [Complex.exp_sub, Complex.exp_log e_sub_ln2_ne_zero, exp_lowerLog (Complex.exp_ne_zero _),
      Complex.exp_sub, Complex.exp_sub, exp_lowerLog (by norm_num : (2 : ℂ) ≠ 0), exp_lowerLog hlog_ne]
    have hexp_ne : Complex.exp (Complex.exp (1 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hexp_ne, hlog_ne]
  rw [hinner, show (Real.log r : ℂ) / 2 = ((Real.log r / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]
  congr 1
  rw [show Real.log r / 2 = Real.log r * (1 / 2) by ring, ← Real.rpow_def_of_pos hr_pos,
    ← Real.sqrt_eq_rpow]

/-- Lower bound `10 < e^e` showing `1/π`, `1/(2π)`, `ln 2`, `2`, `3` are all `≠ e^e`. -/
private theorem exp_exp_one_gt_ten : (10 : ℝ) < Real.exp (Real.exp 1) := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : Real.exp (2.7 : ℝ) < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr h1
  have h03 : (1.3 : ℝ) < Real.exp 0.3 := by
    have h := Real.add_one_lt_exp (show (0.3 : ℝ) ≠ 0 by norm_num)
    linarith
  have hpow9 : (1.3 : ℝ) ^ 9 < (Real.exp 0.3) ^ 9 := by gcongr
  have hexp9 : (Real.exp 0.3) ^ 9 = Real.exp (2.7 : ℝ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp9] at hpow9
  linarith [show (10 : ℝ) < (1.3 : ℝ) ^ 9 by norm_num]

private theorem invPi_ne_ee : (1 / Real.pi : ℝ) ≠ Real.exp (Real.exp 1) := by
  have hlt : (1 / Real.pi : ℝ) < 1 := by
    rw [div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
  linarith [exp_exp_one_gt_ten]

private theorem invTwoPi_ne_ee : (1 / (2 * Real.pi) : ℝ) ≠ Real.exp (Real.exp 1) := by
  have hlt : (1 / (2 * Real.pi) : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [Real.pi_gt_three]
  linarith [exp_exp_one_gt_ten]

private theorem ln2_ne_ee : Real.log 2 ≠ Real.exp (Real.exp 1) := by
  have hlt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
  linarith [exp_exp_one_gt_ten]

private theorem two_ne_ee : (2 : ℝ) ≠ Real.exp (Real.exp 1) := by linarith [exp_exp_one_gt_ten]

private theorem three_ne_ee : (3 : ℝ) ≠ Real.exp (Real.exp 1) := by linarith [exp_exp_one_gt_ten]

/-! ### Part 1: 14 Strict (`ℂ`, zero `ln 0`) Round 3 Records -/

/-- K = 89 `1/(2π)` (strict `ℂ`, no `ln 0`). -/
def bits_invTwoPi_strict : List Bool :=
  (lnEMinusLn2B ++ [true] ++ bits_ipi_strict ++ [false, true, false, false] ++ bits_twoPiI ++ [false]) ++ [true, false]

theorem evalRpn_invTwoPi_strict :
    evalRpn (1 : ℂ) eml bits_invTwoPi_strict [] = some [1 / ((2 : ℂ) * (Real.pi : ℂ))] := by
  unfold bits_invTwoPi_strict
  rw [evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append]
  rw [evalRpn_lnEMinusLn2B]; dsimp only
  have h1 : evalRpn (1 : ℂ) eml [true] [Complex.log (Complex.exp 1 - lowerLog 2)] =
      some [1, Complex.log (Complex.exp 1 - lowerLog 2)] := rfl
  rw [h1]; dsimp only
  have hipi := evalRpn_shift (1 : ℂ) eml bits_ipi_strict [] [Real.pi * Complex.I]
    [1, Complex.log (Complex.exp 1 - lowerLog 2)] evalRpn_ipi_strict
  simp only [List.nil_append, List.singleton_append] at hipi
  rw [hipi]; dsimp only
  have hmid : evalRpn (1 : ℂ) eml [false, true, false, false]
      [Real.pi * Complex.I, 1, Complex.log (Complex.exp 1 - lowerLog 2)] =
      some [eml (Complex.log (Complex.exp 1 - lowerLog 2)) (Complex.exp (eml 1 (Real.pi * Complex.I)))] := by
    change some [eml (Complex.log (Complex.exp 1 - lowerLog 2)) (eml (eml 1 (Real.pi * Complex.I)) 1)] = _
    rw [eml_right_one]
  rw [hmid]; dsimp only
  have hhalf_log : eml (Complex.log (Complex.exp 1 - lowerLog 2)) (Complex.exp (eml 1 (Real.pi * Complex.I))) =
      lowerLog (Real.pi * Complex.I) - (Real.log 2 : ℂ) := by
    have h2 : lowerLog (2 : ℂ) = (Real.log 2 : ℂ) := by
      simpa using lowerLog_ofReal_pos (r := (2 : ℝ)) (by norm_num)
    have him : (Complex.exp (1 : ℂ) - lowerLog (Real.pi * Complex.I)).im = -(Real.pi / 2) := by
      rw [lowerLog_pi_I]; simp [exp_one_im_zero]
    unfold eml
    rw [Complex.exp_log e_sub_ln2_ne_zero,
      lowerLog_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.pi_pos]), h2]
    ring
  rw [hhalf_log]
  have h2ipi := evalRpn_shift (1 : ℂ) eml bits_twoPiI [] [(2 : ℂ) * (Real.pi : ℂ) * Complex.I]
    [lowerLog (Real.pi * Complex.I) - (Real.log 2 : ℂ)] (by simpa [mul_assoc] using evalRpn_twoPiI)
  simp only [List.nil_append, List.singleton_append] at h2ipi
  rw [h2ipi]; dsimp only
  change some [eml (eml (lowerLog (Real.pi * Complex.I) - (Real.log 2 : ℂ))
    ((2 : ℂ) * (Real.pi : ℂ) * Complex.I)) 1] = _
  rw [eml_right_one]
  congr 2
  have hipi_ne : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)) Complex.I_ne_zero
  have h2ipi_ne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
      Complex.I_ne_zero
  unfold eml
  rw [Complex.exp_sub, exp_lowerLog h2ipi_ne]
  have hhalf_pi : Complex.exp (lowerLog (Real.pi * Complex.I) - (Real.log 2 : ℂ)) =
      (Real.pi / 2 : ℂ) * Complex.I := by
    rw [Complex.exp_sub, exp_lowerLog hipi_ne, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    push_cast; ring
  rw [hhalf_pi, Complex.exp_pi_div_two_mul_I]
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)]

/-- K = 105 `τ = 2π` (strict `ℂ`, no `ln 0`). -/
def bits_tau_strict : List Bool := wrapInvStrictB bits_invTwoPi_strict

theorem evalRpn_tau_strict :
    evalRpn (1 : ℂ) eml bits_tau_strict [] = some [(2 : ℂ) * (Real.pi : ℂ)] := by
  have hp : evalRpn (1 : ℂ) eml bits_invTwoPi_strict [] = some [((1 / (2 * Real.pi) : ℝ) : ℂ)] := by
    simpa [one_div, mul_assoc] using evalRpn_invTwoPi_strict
  have h := evalRpn_wrapInvStrict_pos bits_invTwoPi_strict (by positivity) invTwoPi_ne_ee hp
  rw [bits_tau_strict, h]
  congr 2; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)]

/-- K = 95 `ln π` (strict `ℂ`, no `ln 0`, `bits_pi_strict` minus trailing `1E`). -/
def bits_lnPi_strict : List Bool := wrapInvStrictLogB bits_invPi_strict

theorem evalRpn_lnPi_strict :
    evalRpn (1 : ℂ) eml bits_lnPi_strict [] = some [Complex.log (Real.pi : ℂ)] := by
  have hp : evalRpn (1 : ℂ) eml bits_invPi_strict [] = some [((1 / Real.pi : ℝ) : ℂ)] := by
    simpa using evalRpn_invPi_strict
  have h := evalRpn_wrapInvStrictLog_pos bits_invPi_strict (by positivity) invPi_ne_ee hp
  rw [bits_lnPi_strict, h, ← Complex.ofReal_log Real.pi_pos.le,
    show (1 / Real.pi : ℝ) = Real.pi⁻¹ by ring, Real.log_inv]
  congr 2; push_cast; ring

/-- K = 115 `2/π` (strict `ℂ`, no `ln 0`). -/
def bits_twoDivPi_strict : List Bool := wrapMulB bits_two bits_invPi_strict

theorem evalRpn_twoDivPi_strict :
    evalRpn (1 : ℂ) eml bits_twoDivPi_strict [] = some [(2 : ℂ) / (Real.pi : ℂ)] := by
  have h2 : evalRpn (1 : ℂ) eml bits_two [] = some [((2 : ℝ) : ℂ)] := by simpa using evalRpn_two
  have hp : evalRpn (1 : ℂ) eml bits_invPi_strict [] = some [((1 / Real.pi : ℝ) : ℂ)] := by
    simpa using evalRpn_invPi_strict
  have h := evalRpn_wrapMul_pos bits_two bits_invPi_strict (by norm_num) (by positivity) two_ne_ee h2 hp
  rw [bits_twoDivPi_strict, h]; congr 2; push_cast; ring

/-- K = 127 `π/2` (strict `ℂ`, no `ln 0`). -/
def bits_piDivTwo_strict : List Bool := wrapDivB bits_half_strict bits_invPi_strict

theorem evalRpn_piDivTwo_strict :
    evalRpn (1 : ℂ) eml bits_piDivTwo_strict [] = some [(Real.pi : ℂ) / 2] := by
  have ha : evalRpn (1 : ℂ) eml bits_half_strict [] = some [((1 / 2 : ℝ) : ℂ)] := by
    simpa using evalRpn_half_strict
  have hb : evalRpn (1 : ℂ) eml bits_invPi_strict [] = some [((1 / Real.pi : ℝ) : ℂ)] := by
    simpa using evalRpn_invPi_strict
  have h := evalRpn_wrapDiv_anyReal bits_half_strict bits_invPi_strict (by norm_num) (by positivity)
    invPi_ne_ee ha hb
  rw [bits_piDivTwo_strict, h]; congr 2; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)]

/-- K = 129 `i^i = e^(−π/2)` (strict `ℂ`, no `ln 0`). -/
def bits_iPowI_strict : List Bool := wrapDivB bits_negHalf_strict bits_invPi_strict ++ [true, false]

theorem evalRpn_iPowI_strict :
    evalRpn (1 : ℂ) eml bits_iPowI_strict [] = some [Complex.exp (-(Real.pi : ℂ) / 2)] := by
  have ha : evalRpn (1 : ℂ) eml bits_negHalf_strict [] = some [((-(1 / 2) : ℝ) : ℂ)] := by
    simpa [neg_div] using evalRpn_negHalf_strict
  have hb : evalRpn (1 : ℂ) eml bits_invPi_strict [] = some [((1 / Real.pi : ℝ) : ℂ)] := by
    simpa using evalRpn_invPi_strict
  have hd := evalRpn_wrapDiv_anyReal bits_negHalf_strict bits_invPi_strict (by norm_num) (by positivity)
    invPi_ne_ee ha hb
  have hd' : evalRpn (1 : ℂ) eml (wrapDivB bits_negHalf_strict bits_invPi_strict) [] =
      some [-(Real.pi : ℂ) / 2] := by
    rw [hd]; congr 2; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)]
  exact evalRpn_exp _ hd'

/-- K = 61 `e^i` (strict `ℂ`, no `ln 0`). -/
def bits_expI_strict : List Bool := bits_i_strict ++ [true, false]

theorem evalRpn_expI_strict :
    evalRpn (1 : ℂ) eml bits_expI_strict [] = some [Complex.exp Complex.I] :=
  evalRpn_exp bits_i_strict evalRpn_i_strict

/-- Strict 61-bit `ln(5/4)` in `ℂ`. -/
private def ln54B : List Bool :=
  [true, true, true, false, true] ++ bits_five ++ [false, true, false, true, false, false, false]

private theorem evalRpn_ln54B :
    evalRpn (1 : ℂ) eml ln54B [] = some [(Real.log (5 / 4) : ℂ)] := by
  unfold ln54B
  rw [evalRpn_append, evalRpn_append]
  have hpre : evalRpn (1 : ℂ) eml [true, true, true, false, true] [] = some [1, eml 1 1, 1] := rfl
  rw [hpre]; dsimp only
  have h5' := evalRpn_shift (1 : ℂ) eml bits_five [] [(5 : ℂ)] [1, eml 1 1, 1] evalRpn_five
  simp only [List.nil_append, List.singleton_append] at h5'
  rw [h5']; dsimp only
  change some [eml 1 (eml (eml 1 1) (eml (eml (eml 1 (5 : ℂ)) 1) 1))] = _
  have h5ne : (5 : ℂ) ≠ 0 := by norm_num
  have hB : Complex.exp (eml (1 : ℂ) 5) = Complex.exp (Complex.exp 1) / 5 := by
    unfold eml; rw [Complex.exp_sub, exp_lowerLog h5ne]
  rw [eml_one_one, eml_right_one, eml_right_one]
  have hmid : eml (Complex.exp 1) (Complex.exp (Complex.exp (eml (1 : ℂ) 5))) =
      Complex.exp (Complex.exp 1) * (4 : ℂ) / 5 := by
    rw [hB]; unfold eml
    rw [lowerLog_exp_of_im_zero (by simpa using div_real_im_zero 5)]; ring
  rw [hmid]
  congr 2; unfold eml
  have hpos : (0 : ℝ) < Real.exp (Real.exp 1) * (4 / 5) := mul_pos (Real.exp_pos _) (by norm_num)
  have hcast : Complex.exp (Complex.exp (1 : ℂ)) * (4 : ℂ) / 5 =
      ((Real.exp (Real.exp 1) * (4 / 5) : ℝ) : ℂ) := by
    rw [exp_exp_one_eq_ofReal]; push_cast; ring
  rw [hcast, lowerLog_ofReal_pos hpos, Real.log_mul (ne_of_gt (Real.exp_pos _)) (by norm_num),
    Real.log_exp, exp_one_eq_ofReal,
    show (4 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]
  push_cast; ring

private theorem exp_half_ln54 :
    Complex.exp ((Real.log (5 / 4) : ℂ) / 2) = (Real.sqrt 5 : ℂ) / 2 := by
  rw [show (Real.log (5 / 4) : ℂ) / 2 = ((Real.log (5 / 4) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]
  have hr : Real.exp (Real.log (5 / 4) / 2) = Real.sqrt 5 / 2 := by
    rw [show Real.log (5 / 4) / 2 = Real.log (5 / 4) * (1 / 2) by ring,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5 / 4), ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hr]; push_cast; rfl

/-- K = 129 `φ = (1 + √5)/2` (strict `ℂ`, no `ln 0`). -/
def bits_phi_strict : List Bool :=
  wrapHalfB ln54B ++ bits_negHalf_strict ++ [true, false, false]

theorem evalRpn_phi_strict :
    evalRpn (1 : ℂ) eml bits_phi_strict [] = some [(1 + (Real.sqrt 5 : ℂ)) / 2] := by
  unfold bits_phi_strict
  rw [evalRpn_append, evalRpn_append]
  have hlog_ne : (Real.log (5 / 4) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (by norm_num)))
  rw [evalRpn_wrapHalf ln54B hlog_ne evalRpn_ln54B]; dsimp only
  have hnh := evalRpn_shift (1 : ℂ) eml bits_negHalf_strict [] [-(1 : ℂ) / 2]
    [(Real.log (5 / 4) : ℂ) / 2] (by simpa [neg_div] using evalRpn_negHalf_strict)
  simp only [List.nil_append, List.singleton_append] at hnh
  rw [hnh]; dsimp only
  change some [eml ((Real.log (5 / 4) : ℂ) / 2) (eml (-(1 : ℂ) / 2) 1)] = _
  rw [eml_right_one]; congr 2; unfold eml
  rw [lowerLog_exp_of_im_zero (by simp), exp_half_ln54]; ring

/-- K = 127 `1/φ = φ − 1 = (√5 − 1)/2` (strict `ℂ`, no `ln 0`: `half(√5 − 1)`). -/
private def sqrt5MinusOneB : List Bool :=
  (lnEMinusLn2B ++ [true, true, true] ++ bits_five ++
    [false, true, false, false, false, true, false, false, true, false]) ++ [true, true, false, false]

private theorem evalRpn_sqrt5MinusOneB :
    evalRpn (1 : ℂ) eml sqrt5MinusOneB [] = some [(Real.sqrt 5 : ℂ) - 1] := by
  unfold sqrt5MinusOneB
  rw [evalRpn_append]
  have hln : evalRpn (1 : ℂ) eml
      (lnEMinusLn2B ++ [true, true, true] ++ bits_five ++
        [false, true, false, false, false, true, false, false, true, false]) [] =
      some [((Real.log 5 / 2 : ℝ) : ℂ)] := by
    rw [evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_lnEMinusLn2B]; dsimp only
    have h111 : evalRpn (1 : ℂ) eml [true, true, true] [Complex.log (Complex.exp 1 - lowerLog 2)] =
        some [1, 1, 1, Complex.log (Complex.exp 1 - lowerLog 2)] := rfl
    rw [h111]; dsimp only
    have hp' := evalRpn_shift (1 : ℂ) eml bits_five [] [(5 : ℂ)]
      [1, 1, 1, Complex.log (Complex.exp 1 - lowerLog 2)] evalRpn_five
    simp only [List.nil_append, List.singleton_append] at hp'
    rw [hp']; dsimp only
    change some [eml (eml (Complex.log (Complex.exp 1 - lowerLog 2))
      (eml (eml 1 (emlLn (5 : ℂ))) 1)) 1] = _
    have hln5 : emlLn (5 : ℂ) = (Real.log 5 : ℂ) := by
      rw [emlLn_eq_log, show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 5)]
    rw [hln5, eml_right_one, eml_right_one]
    congr 2
    have hlog5_ne : (Real.log 5 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (by norm_num)))
    unfold eml
    rw [Complex.exp_sub, Complex.exp_log e_sub_ln2_ne_zero, exp_lowerLog (Complex.exp_ne_zero _),
      Complex.exp_sub, Complex.exp_sub, exp_lowerLog (by norm_num : (2 : ℂ) ≠ 0), exp_lowerLog hlog5_ne]
    have hexp_ne : Complex.exp (Complex.exp (1 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    push_cast; field_simp [hexp_ne, hlog5_ne]
  rw [hln]; dsimp only
  change some [eml ((Real.log 5 / 2 : ℝ) : ℂ) (eml 1 1)] = _
  rw [eml_one_one]; unfold eml
  rw [← Complex.ofReal_exp, lowerLog_exp_of_im_zero (by simp)]
  congr 2
  have hsq : Real.exp (Real.log 5 / 2) = Real.sqrt 5 := by
    rw [show Real.log 5 / 2 = Real.log 5 * (1 / 2) by ring,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5), ← Real.sqrt_eq_rpow]
  rw [hsq]

def bits_invPhi : List Bool := wrapHalfB sqrt5MinusOneB

theorem evalRpn_invPhi :
    evalRpn (1 : ℂ) eml bits_invPhi [] = some [((Real.sqrt 5 : ℂ) - 1) / 2] := by
  have hne : (Real.sqrt 5 : ℂ) - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have : ((Real.sqrt 5 - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    simpa using this
  exact evalRpn_wrapHalf sqrt5MinusOneB hne evalRpn_sqrt5MinusOneB

/-- K = 131 `φ² = (3 + √5)/2` (strict `ℂ`, no `ln 0`). -/
def bits_phiSq_strict : List Bool :=
  wrapHalfB ln54B ++ bits_negThreeHalves_strict ++ [true, false, false]

theorem evalRpn_phiSq_strict :
    evalRpn (1 : ℂ) eml bits_phiSq_strict [] = some [(3 + (Real.sqrt 5 : ℂ)) / 2] := by
  unfold bits_phiSq_strict
  rw [evalRpn_append, evalRpn_append]
  have hlog_ne : (Real.log (5 / 4) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (by norm_num)))
  rw [evalRpn_wrapHalf ln54B hlog_ne evalRpn_ln54B]; dsimp only
  have h32 := evalRpn_shift (1 : ℂ) eml bits_negThreeHalves_strict [] [-(3 : ℂ) / 2]
    [(Real.log (5 / 4) : ℂ) / 2] (by simpa [neg_div] using evalRpn_negThreeHalves_strict)
  simp only [List.nil_append, List.singleton_append] at h32
  rw [h32]; dsimp only
  change some [eml ((Real.log (5 / 4) : ℂ) / 2) (eml (-(3 : ℂ) / 2) 1)] = _
  rw [eml_right_one]; congr 2; unfold eml
  rw [lowerLog_exp_of_im_zero (by simp), exp_half_ln54]; ring

/-- K = 81 `ln 10` (strict `ℂ`, no `ln 0`: `ln(2 · 5)` via `wrapMulLog`). -/
def bits_ln10 : List Bool := wrapMulLogB bits_two bits_five

theorem evalRpn_ln10 :
    evalRpn (1 : ℂ) eml bits_ln10 [] = some [Complex.log 10] := by
  have h2 : evalRpn (1 : ℂ) eml bits_two [] = some [((2 : ℝ) : ℂ)] := by simpa using evalRpn_two
  have h5 : evalRpn (1 : ℂ) eml bits_five [] = some [((5 : ℝ) : ℂ)] := by simpa using evalRpn_five
  have h := evalRpn_wrapMulLog_pos bits_two bits_five (by norm_num) (by norm_num) two_ne_ee h2 h5
  rw [bits_ln10, h]
  congr 2
  rw [show (2 * 5 : ℝ) = (10 : ℝ) by norm_num, Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 10)]
  norm_num

/-- K = 41 `1/ln 2 = log₂ e` (strict `ℂ`, no `ln 0`). -/
def bits_invLn2_strict : List Bool := wrapInvStrictB bits_ln2

theorem evalRpn_invLn2_strict :
    evalRpn (1 : ℂ) eml bits_invLn2_strict [] = some [1 / Complex.log 2] := by
  have h2 : evalRpn (1 : ℂ) eml bits_ln2 [] = some [(Real.log 2 : ℂ)] := by
    rw [evalRpn_ln2, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
  have h := evalRpn_wrapInvStrict_pos bits_ln2 (Real.log_pos (by norm_num)) ln2_ne_ee h2
  rw [bits_invLn2_strict, h]
  congr 2
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast; rfl

/-- K = 71 `∛2 = 2^(1/3)` (strict `ℂ`, no `ln 0`: `exp(ln 2 / 3)`). -/
def bits_cbrt2 : List Bool := wrapDivB bits_ln2 bits_three ++ [true, false]

theorem evalRpn_cbrt2 :
    evalRpn (1 : ℂ) eml bits_cbrt2 [] = some [Complex.exp (Complex.log 2 / 3)] := by
  have ha : evalRpn (1 : ℂ) eml bits_ln2 [] = some [(Real.log 2 : ℂ)] := by
    rw [evalRpn_ln2, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
  have hb : evalRpn (1 : ℂ) eml bits_three [] = some [((3 : ℝ) : ℂ)] := by simpa using evalRpn_three
  have hd := evalRpn_wrapDiv_anyReal bits_ln2 bits_three (ne_of_gt (Real.log_pos (by norm_num)))
    (by norm_num) three_ne_ee ha hb
  have hd' : evalRpn (1 : ℂ) eml (wrapDivB bits_ln2 bits_three) [] = some [Complex.log 2 / 3] := by
    rw [hd]; congr 2
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  exact evalRpn_exp _ hd'

/-- K = 101 `√6` (strict `ℂ`, no `ln 0`). -/
def bits_sqrt6 : List Bool := wrapSqrtB (intProgramBits 6)

theorem evalRpn_sqrt6 :
    evalRpn (1 : ℂ) eml bits_sqrt6 [] = some [(Real.sqrt 6 : ℂ)] := by
  have h6 : evalRpn (1 : ℂ) eml (intProgramBits 6) [] = some [((6 : ℝ) : ℂ)] := by
    simpa using evalRpn_intProgramBits 6 (by omega)
  exact evalRpn_wrapSqrt_gt_one (intProgramBits 6) (by norm_num) h6

/-! ### Part 2: 13 `EmlExt` (`ln 0 = -∞`) Round 3 Records -/

/-- K = 87 `1/(2π)` (`EmlExt`, uses `ln 0`). -/
def bits_invTwoPi : List Bool :=
  (lnEMinusLn2B ++ [true] ++ bits_0x1fa1a8 ++ [false, true, false, false] ++ bits_twoPiI ++ [false]) ++ [true, false]

theorem evalRpn_invTwoPi :
    evalRpn (.finite 1) extEml bits_invTwoPi [] = some [.finite (1 / ((2 : ℂ) * (Real.pi : ℂ)))] := by
  unfold bits_invTwoPi
  rw [evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append]
  rw [evalRpn_ext_lnEMinusLn2B]; dsimp only
  have h1 : evalRpn (.finite 1) extEml [true]
      [.finite (Complex.log (Complex.exp 1 - lowerLog 2))] =
      some [.finite 1, .finite (Complex.log (Complex.exp 1 - lowerLog 2))] := rfl
  rw [h1]; dsimp only
  have hipi := evalRpn_shift (.finite 1) extEml bits_0x1fa1a8 [] [.finite (Real.pi * Complex.I)]
    [.finite 1, .finite (Complex.log (Complex.exp 1 - lowerLog 2))] evalRpn_0x1fa1a8
  simp only [List.nil_append, List.singleton_append] at hipi
  rw [hipi]; dsimp only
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
      rw [lowerLog_pi_I]; simp [exp_one_im_zero]
    unfold eml
    rw [Complex.exp_log e_sub_ln2_ne_zero,
      lowerLog_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.pi_pos]), h2]
    ring
  rw [hhalf_log]
  have h2ipi := evalRpn_shift (.finite 1) extEml bits_twoPiI [] [.finite ((2 : ℂ) * (Real.pi : ℂ) * Complex.I)]
    [.finite (lowerLog (Real.pi * Complex.I) - (Real.log 2 : ℂ))] evalRpn_ext_twoPiI
  simp only [List.nil_append, List.singleton_append] at h2ipi
  rw [h2ipi]; dsimp only
  have h2ipi_ne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
      Complex.I_ne_zero
  change some [extEml (extEml (.finite (lowerLog (Real.pi * Complex.I) - (Real.log 2 : ℂ)))
    (.finite ((2 : ℂ) * (Real.pi : ℂ) * Complex.I))) (.finite 1)] = _
  rw [extEml_finite h2ipi_ne, extEml_right_one]
  congr 3
  unfold eml
  rw [Complex.exp_sub, exp_lowerLog h2ipi_ne]
  have hhalf_pi : Complex.exp (lowerLog (Real.pi * Complex.I) - (Real.log 2 : ℂ)) =
      (Real.pi / 2 : ℂ) * Complex.I := by
    rw [Complex.exp_sub, exp_lowerLog hipi_ne, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    push_cast; ring
  rw [hhalf_pi, Complex.exp_pi_div_two_mul_I]
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)]

/-- K = 101 `τ = 2π` (`EmlExt`, uses `ln 0`). -/
def bits_tau : List Bool := wrapInvExtB bits_invTwoPi

theorem evalRpn_tau :
    evalRpn (.finite 1) extEml bits_tau [] = some [.finite ((2 : ℂ) * (Real.pi : ℂ))] := by
  have hne : (1 / ((2 : ℂ) * (Real.pi : ℂ))) ≠ 0 :=
    div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
  have h := evalRpn_wrapInvExt bits_invTwoPi hne evalRpn_invTwoPi
  rw [bits_tau, h]; congr 3
  field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)]

/-- K = 89 `ln π` (`EmlExt`, uses `ln 0`: `bits_pi` minus trailing `1E`). -/
def bits_lnPi : List Bool := wrapInvExtLogB bits_invPi

theorem evalRpn_lnPi :
    evalRpn (.finite 1) extEml bits_lnPi [] = some [.finite (Complex.log (Real.pi : ℂ))] := by
  have hne : (1 / (Real.pi : ℂ)) ≠ 0 :=
    div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))
  have h := evalRpn_wrapInvExtLog bits_invPi hne evalRpn_invPi
  rw [bits_lnPi, h]; congr 3
  rw [show (1 / (Real.pi : ℂ)) = ((1 / Real.pi : ℝ) : ℂ) by push_cast; rfl,
    lowerLog_ofReal_pos (by positivity), ← Complex.ofReal_log Real.pi_pos.le,
    show (1 / Real.pi : ℝ) = Real.pi⁻¹ by ring, Real.log_inv]
  push_cast; ring

/-- K = 111 `2/π` (`EmlExt`, uses `ln 0`). -/
def bits_twoDivPi : List Bool := wrapMulB bits_two bits_invPi

theorem evalRpn_twoDivPi :
    evalRpn (.finite 1) extEml bits_twoDivPi [] = some [.finite ((2 : ℂ) / (Real.pi : ℂ))] := by
  have h2 : evalRpn (.finite 1) extEml bits_two [] = some [.finite ((2 : ℝ) : ℂ)] := by
    simpa using evalRpn_ext_two
  have hp : evalRpn (.finite 1) extEml bits_invPi [] = some [.finite ((1 / Real.pi : ℝ) : ℂ)] := by
    simpa using evalRpn_invPi
  have h := evalRpn_ext_wrapMul_pos bits_two bits_invPi (by norm_num) (by positivity) two_ne_ee h2 hp
  rw [bits_twoDivPi, h]; congr 3; push_cast; ring

/-- K = 121 `π/2` (`EmlExt`, uses `ln 0`). -/
def bits_piDivTwo : List Bool := wrapDivB bits_half bits_invPi

theorem evalRpn_piDivTwo :
    evalRpn (.finite 1) extEml bits_piDivTwo [] = some [.finite ((Real.pi : ℂ) / 2)] := by
  have ha : evalRpn (.finite 1) extEml bits_half [] = some [.finite ((1 / 2 : ℝ) : ℂ)] := by
    simpa using evalRpn_half
  have hb : evalRpn (.finite 1) extEml bits_invPi [] = some [.finite ((1 / Real.pi : ℝ) : ℂ)] := by
    simpa using evalRpn_invPi
  have h := evalRpn_ext_wrapDiv_anyReal bits_half bits_invPi (by norm_num) (by positivity)
    invPi_ne_ee ha hb
  rw [bits_piDivTwo, h]; congr 3; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)]

/-- K = 141 `π/4` (`EmlExt`, uses `ln 0`). -/
def bits_piDivFour : List Bool := wrapDivB bits_quarter bits_invPi

theorem evalRpn_piDivFour :
    evalRpn (.finite 1) extEml bits_piDivFour [] = some [.finite ((Real.pi : ℂ) / 4)] := by
  have ha : evalRpn (.finite 1) extEml bits_quarter [] = some [.finite ((1 / 4 : ℝ) : ℂ)] := by
    simpa using evalRpn_quarter
  have hb : evalRpn (.finite 1) extEml bits_invPi [] = some [.finite ((1 / Real.pi : ℝ) : ℂ)] := by
    simpa using evalRpn_invPi
  have h := evalRpn_ext_wrapDiv_anyReal bits_quarter bits_invPi (by norm_num) (by positivity)
    invPi_ne_ee ha hb
  rw [bits_piDivFour, h]; congr 3; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)]

/-- K = 125 `√π` (`EmlExt`, uses `ln 0`: `exp(half(ln π))`). -/
def bits_sqrtPi : List Bool := wrapHalfB bits_lnPi ++ [true, false]

theorem evalRpn_sqrtPi :
    evalRpn (.finite 1) extEml bits_sqrtPi [] = some [.finite (Real.sqrt Real.pi : ℂ)] := by
  have hlog_ne : Complex.log (Real.pi : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log Real.pi_pos.le]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (by linarith [Real.pi_gt_three])))
  have hh := evalRpn_ext_wrapHalf bits_lnPi hlog_ne evalRpn_lnPi
  have he := evalRpn_ext_exp (wrapHalfB bits_lnPi) hh
  rw [bits_sqrtPi, he]; congr 3
  rw [← Complex.ofReal_log Real.pi_pos.le,
    show (Real.log Real.pi : ℂ) / 2 = ((Real.log Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]
  congr 1
  rw [show Real.log Real.pi / 2 = Real.log Real.pi * (1 / 2) by ring,
    ← Real.rpow_def_of_pos Real.pi_pos, ← Real.sqrt_eq_rpow]

/-- K = 123 `i^i = e^(−π/2)` (`EmlExt`, uses `ln 0`). -/
def bits_iPowI : List Bool := wrapDivB bits_negHalf bits_invPi ++ [true, false]

theorem evalRpn_iPowI :
    evalRpn (.finite 1) extEml bits_iPowI [] = some [.finite (Complex.exp (-(Real.pi : ℂ) / 2))] := by
  have ha : evalRpn (.finite 1) extEml bits_negHalf [] = some [.finite ((-(1 / 2) : ℝ) : ℂ)] := by
    simpa [neg_div] using evalRpn_negHalf
  have hb : evalRpn (.finite 1) extEml bits_invPi [] = some [.finite ((1 / Real.pi : ℝ) : ℂ)] := by
    simpa using evalRpn_invPi
  have hd := evalRpn_ext_wrapDiv_anyReal bits_negHalf bits_invPi (by norm_num) (by positivity)
    invPi_ne_ee ha hb
  have hd' : evalRpn (.finite 1) extEml (wrapDivB bits_negHalf bits_invPi) [] =
      some [.finite (-(Real.pi : ℂ) / 2)] := by
    rw [hd]; congr 3; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)]
  exact evalRpn_ext_exp _ hd'

/-- K = 123 `e^(π/2)` (`EmlExt`, uses `ln 0`). -/
def bits_expPiDivTwo : List Bool := bits_piDivTwo ++ [true, false]

theorem evalRpn_expPiDivTwo :
    evalRpn (.finite 1) extEml bits_expPiDivTwo [] = some [.finite (Complex.exp ((Real.pi : ℂ) / 2))] :=
  evalRpn_ext_exp bits_piDivTwo evalRpn_piDivTwo

/-- K = 59 `e^i` (`EmlExt`, uses `ln 0`). -/
def bits_expI : List Bool := bits_i ++ [true, false]

theorem evalRpn_expI :
    evalRpn (.finite 1) extEml bits_expI [] = some [.finite (Complex.exp Complex.I)] :=
  evalRpn_ext_exp bits_i evalRpn_i

/-- K = 173 `cos 1` (`EmlExt`, uses `ln 0`: `half(eml(i, exp(-e^(-i))))`). -/
private def twoCos1B : List Bool :=
  bits_i ++ bits_0x7d0 ++ (bits_negI ++ [true, false]) ++ [true, false, false, true, false, false]

private theorem evalRpn_ext_twoCos1 :
    evalRpn (.finite 1) extEml twoCos1B [] = some [.finite ((2 : ℂ) * Complex.cos 1)] := by
  unfold twoCos1B
  rw [evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_i]; dsimp only
  have hinf := evalRpn_shift (.finite 1) extEml bits_0x7d0 [] [.negInf] [.finite Complex.I] evalRpn_0x7d0
  simp only [List.nil_append, List.singleton_append] at hinf
  rw [hinf]; dsimp only
  have heni := evalRpn_ext_exp bits_negI evalRpn_negI
  have heni' := evalRpn_shift (.finite 1) extEml (bits_negI ++ [true, false]) []
    [.finite (Complex.exp (-Complex.I))] [.negInf, .finite Complex.I] heni
  simp only [List.nil_append, List.singleton_append] at heni'
  rw [heni']; dsimp only
  change some [extEml (.finite Complex.I)
    (extEml (extEml .negInf (extEml (.finite (Complex.exp (-Complex.I))) (.finite 1))) (.finite 1))] = _
  rw [extEml_right_one]
  have hneg_step : extEml .negInf (.finite (Complex.exp (Complex.exp (-Complex.I)))) =
      .finite (-Complex.exp (-Complex.I)) := by
    simp only [extEml, extExp, extLowerLog, extSub, Complex.exp_ne_zero, ↓reduceIte, zero_sub]
    congr 1
    have him : (Complex.exp (-Complex.I)).im = -Real.sin 1 := by
      rw [Complex.exp_im]; simp [Real.sin_neg]
    have hlt : -Real.pi ≤ (Complex.exp (-Complex.I)).im := by
      rw [him]; linarith [Real.sin_le_one 1, Real.pi_gt_three]
    have hgt : (Complex.exp (-Complex.I)).im < Real.pi := by
      rw [him]; linarith [Real.neg_one_le_sin 1, Real.pi_gt_three]
    rw [lowerLog_exp hlt hgt]
  rw [hneg_step, extEml_right_one, extEml_finite (Complex.exp_ne_zero _)]
  congr 2
  unfold eml
  have him2 : (-Complex.exp (-Complex.I)).im = Real.sin 1 := by
    rw [Complex.neg_im, Complex.exp_im]; simp [Real.sin_neg]
  have hlt2 : -Real.pi ≤ (-Complex.exp (-Complex.I)).im := by
    rw [him2]; linarith [Real.neg_one_le_sin 1, Real.pi_gt_three]
  have hgt2 : (-Complex.exp (-Complex.I)).im < Real.pi := by
    rw [him2]; linarith [Real.sin_le_one 1, Real.pi_gt_three]
  rw [lowerLog_exp hlt2 hgt2, Complex.cos]
  simp only [one_mul, neg_mul]; ring

def bits_cos1 : List Bool := wrapHalfB twoCos1B

theorem evalRpn_cos1 :
    evalRpn (.finite 1) extEml bits_cos1 [] = some [.finite (Complex.cos 1)] := by
  have hcos_pos : (0 : ℝ) < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hne : (2 : ℂ) * Complex.cos 1 ≠ 0 := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cos]
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt hcos_pos))
  have h := evalRpn_ext_wrapHalf twoCos1B hne evalRpn_ext_twoCos1
  rw [bits_cos1, h]; congr 3; ring

/-- K = 223 `sin 1` (`EmlExt`, uses `ln 0`: `exp(eml(ln(ln(i · sin 1)), i))`). -/
private def twoISin1B : List Bool :=
  bits_i ++ bits_negI ++ [true, false, true, false, false]

private theorem evalRpn_ext_twoISin1 :
    evalRpn (.finite 1) extEml twoISin1B [] =
      some [.finite ((2 : ℂ) * (Real.sin 1 : ℂ) * Complex.I)] := by
  unfold twoISin1B
  rw [evalRpn_append, evalRpn_append, evalRpn_i]; dsimp only
  have hni := evalRpn_shift (.finite 1) extEml bits_negI [] [.finite (-Complex.I)]
    [.finite Complex.I] evalRpn_negI
  simp only [List.nil_append, List.singleton_append] at hni
  rw [hni]; dsimp only
  change some [extEml (.finite Complex.I)
    (extEml (extEml (.finite (-Complex.I)) (.finite 1)) (.finite 1))] = _
  rw [extEml_right_one, extEml_right_one, extEml_finite (Complex.exp_ne_zero _)]
  congr 2
  unfold eml
  have him : (Complex.exp (-Complex.I)).im = -Real.sin 1 := by
    rw [Complex.exp_im]; simp [Real.sin_neg]
  have hlt : -Real.pi ≤ (Complex.exp (-Complex.I)).im := by
    rw [him]; linarith [Real.sin_le_one 1, Real.pi_gt_three]
  have hgt : (Complex.exp (-Complex.I)).im < Real.pi := by
    rw [him]; linarith [Real.neg_one_le_sin 1, Real.pi_gt_three]
  rw [lowerLog_exp hlt hgt]
  have hsin : Complex.sin 1 = (Real.sin 1 : ℂ) := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sin]
  rw [← hsin, Complex.sin]
  simp only [one_mul, neg_mul]
  congr 1
  field_simp [Complex.I_ne_zero]
  rw [Complex.I_sq]; ring

private def lnISin1B : List Bool :=
  lnEMinusLn2B ++ [true] ++ twoISin1B ++ [false, true, false, false]

private theorem evalRpn_ext_lnISin1 :
    evalRpn (.finite 1) extEml lnISin1B [] =
      some [.finite ((Real.log (Real.sin 1) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I)] := by
  unfold lnISin1B
  rw [evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_ext_lnEMinusLn2B]; dsimp only
  have h1 : evalRpn (.finite 1) extEml [true] [.finite (Complex.log (Complex.exp 1 - lowerLog 2))] =
      some [.finite 1, .finite (Complex.log (Complex.exp 1 - lowerLog 2))] := rfl
  rw [h1]; dsimp only
  have h2s := evalRpn_shift (.finite 1) extEml twoISin1B []
    [.finite ((2 : ℂ) * (Real.sin 1 : ℂ) * Complex.I)]
    [.finite 1, .finite (Complex.log (Complex.exp 1 - lowerLog 2))] evalRpn_ext_twoISin1
  simp only [List.nil_append, List.singleton_append] at h2s
  rw [h2s]; dsimp only
  have hsin_pos : (0 : ℝ) < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have h2s_ne : (2 : ℂ) * (Real.sin 1 : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt hsin_pos)))
      Complex.I_ne_zero
  change some [extEml (.finite (Complex.log (Complex.exp 1 - lowerLog 2)))
    (extEml (extEml (.finite 1) (.finite ((2 : ℂ) * (Real.sin 1 : ℂ) * Complex.I))) (.finite 1))] = _
  rw [extEml_finite h2s_ne, extEml_right_one, extEml_finite (Complex.exp_ne_zero _)]
  congr 2
  have hlog2s : lowerLog ((2 : ℂ) * (Real.sin 1 : ℂ) * Complex.I) =
      (Real.log (2 * Real.sin 1) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by
    have hcast : (2 : ℂ) * (Real.sin 1 : ℂ) * Complex.I = ((2 * Real.sin 1 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hcast, lowerLog_pos_mul_I (by positivity)]
  have h2 : lowerLog (2 : ℂ) = (Real.log 2 : ℂ) := by
    simpa using lowerLog_ofReal_pos (r := (2 : ℝ)) (by norm_num)
  have him : (Complex.exp (1 : ℂ) - lowerLog ((2 : ℂ) * (Real.sin 1 : ℂ) * Complex.I)).im =
      -(Real.pi / 2) := by
    rw [hlog2s]; simp [exp_one_im_zero]
  unfold eml
  rw [Complex.exp_log e_sub_ln2_ne_zero,
    lowerLog_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.pi_pos]),
    hlog2s, h2, Real.log_mul (by norm_num) (ne_of_gt hsin_pos)]
  push_cast; ring

def bits_sin1 : List Bool :=
  ([true, true] ++ lnISin1B ++ [false, true, false, false] ++ bits_i ++ [false]) ++ [true, false]

theorem evalRpn_sin1 :
    evalRpn (.finite 1) extEml bits_sin1 [] = some [.finite (Complex.sin 1)] := by
  unfold bits_sin1
  rw [evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append, evalRpn_append]
  have h11 : evalRpn (.finite 1) extEml [true, true] [] = some [.finite 1, .finite 1] := rfl
  rw [h11]; dsimp only
  have hls := evalRpn_shift (.finite 1) extEml lnISin1B []
    [.finite ((Real.log (Real.sin 1) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I)]
    [.finite 1, .finite 1] evalRpn_ext_lnISin1
  simp only [List.nil_append, List.singleton_append] at hls
  rw [hls]; dsimp only
  have hne : (Real.log (Real.sin 1) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I ≠ 0 := by
    intro hc
    have him := congrArg Complex.im hc
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.div_ofNat_im,
      Complex.div_ofNat_re, Complex.ofReal_re, Complex.I_im, Complex.I_re, Complex.zero_im,
      mul_one, mul_zero, add_zero, zero_add] at him
    linarith [Real.pi_pos]
  have hln_step : evalRpn (.finite 1) extEml [false, true, false, false]
      [.finite ((Real.log (Real.sin 1) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I), .finite 1, .finite 1] =
      some [.finite (Complex.log ((Real.log (Real.sin 1) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I))] := by
    change some [extEmlLn (.finite ((Real.log (Real.sin 1) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I))] = _
    rw [extEmlLn_finite_ne_zero hne]
  rw [hln_step]; dsimp only
  have hi := evalRpn_shift (.finite 1) extEml bits_i [] [.finite Complex.I]
    [.finite (Complex.log ((Real.log (Real.sin 1) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I))] evalRpn_i
  simp only [List.nil_append, List.singleton_append] at hi
  rw [hi]; dsimp only
  change some [extEml (extEml
    (.finite (Complex.log ((Real.log (Real.sin 1) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I)))
    (.finite Complex.I)) (.finite 1)] = _
  rw [extEml_finite Complex.I_ne_zero, extEml_right_one]
  congr 3
  have hlogI : lowerLog Complex.I = (Real.pi / 2 : ℂ) * Complex.I := by
    simpa using lowerLog_pos_mul_I (r := (1 : ℝ)) (by norm_num)
  unfold eml
  rw [Complex.exp_log hne, hlogI]
  have hsimp : (Real.log (Real.sin 1) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I -
      (Real.pi / 2 : ℂ) * Complex.I = (Real.log (Real.sin 1) : ℂ) := by ring
  rw [hsimp, ← Complex.ofReal_exp]
  have hsin_pos : (0 : ℝ) < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  rw [Real.exp_log hsin_pos, show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sin]

/-- K = 39 `1/ln 2 = log₂ e` (`EmlExt`, uses `ln 0`). -/
def bits_invLn2 : List Bool := wrapInvExtB bits_ln2

theorem evalRpn_invLn2 :
    evalRpn (.finite 1) extEml bits_invLn2 [] = some [.finite (1 / Complex.log 2)] := by
  have hne : Complex.log (2 : ℂ) ≠ 0 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (by norm_num)))
  exact evalRpn_wrapInvExt bits_ln2 hne evalRpn_ext_ln2

end Eml.Round3Records
