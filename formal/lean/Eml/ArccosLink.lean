import Eml.AppAsin
import Eml.AppOps
import Eml.InverseTrig
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Eml
open Complex Eml.InverseTrig Eml.Extended


/-- C3a: `√(1−z)·√(1+z) = √(1−z²)` for every `z` (principal roots). -/
theorem sqrt_one_sub_mul_sqrt_one_add (z : ℂ) :
    (1 - z) ^ ((1 : ℂ) / 2) * (1 + z) ^ ((1 : ℂ) / 2) = (1 - z * z) ^ ((1 : ℂ) / 2) := by
  have hhalf : (1 : ℂ) / 2 ≠ 0 := by norm_num
  by_cases h1 : 1 - z = 0
  · have : 1 - z * z = 0 := by
      have hz : z = 1 := by linear_combination -h1
      subst hz; ring
    rw [h1, this, zero_cpow hhalf, zero_mul]
  by_cases h2 : 1 + z = 0
  · have : 1 - z * z = 0 := by
      have hz : z = -1 := by linear_combination h2
      subst hz; ring
    rw [h2, this, zero_cpow hhalf, mul_zero]
  have h3 : 1 - z * z = (1 - z) * (1 + z) := by ring
  have him1 : (1 - z).im = -z.im := by simp
  have him2 : (1 + z).im = z.im := by simp
  have hre1 : (1 - z).re = 1 - z.re := by simp
  have hre2 : (1 + z).re = 1 + z.re := by simp
  have harg : arg (1 - z) + arg (1 + z) ∈ Set.Ioc (-Real.pi) Real.pi := by
    have l1 := neg_pi_lt_arg (1 - z); have l2 := neg_pi_lt_arg (1 + z)
    have u1 := arg_le_pi (1 - z); have u2 := arg_le_pi (1 + z)
    rcases lt_trichotomy z.im 0 with hz | hz | hz
    · have a2 : arg (1 + z) < 0 := arg_neg_iff.2 (by rw [him2]; exact hz)
      have a1 : 0 ≤ arg (1 - z) := arg_nonneg_iff.2 (by rw [him1]; linarith)
      constructor <;> linarith
    · have c1 : arg (1 - z) = 0 ∨ arg (1 - z) = Real.pi := by
        by_cases hr : 0 ≤ (1 - z).re
        · exact Or.inl (arg_eq_zero_iff.2 ⟨hr, by rw [him1, hz]; simp⟩)
        · exact Or.inr (arg_eq_pi_iff.2 ⟨by linarith, by rw [him1, hz]; simp⟩)
      have c2 : arg (1 + z) = 0 ∨ arg (1 + z) = Real.pi := by
        by_cases hr : 0 ≤ (1 + z).re
        · exact Or.inl (arg_eq_zero_iff.2 ⟨hr, by rw [him2, hz]⟩)
        · exact Or.inr (arg_eq_pi_iff.2 ⟨by linarith, by rw [him2, hz]⟩)
      have hpi := Real.pi_pos
      rcases c1 with e1 | e1 <;> rcases c2 with e2 | e2
      · rw [e1, e2]; constructor <;> linarith
      · rw [e1, e2]; constructor <;> linarith
      · rw [e1, e2]; constructor <;> linarith
      · exfalso
        have q1 := (arg_eq_pi_iff.1 e1).1; have q2 := (arg_eq_pi_iff.1 e2).1
        rw [hre1] at q1; rw [hre2] at q2; linarith
    · have a1 : arg (1 - z) < 0 := arg_neg_iff.2 (by rw [him1]; linarith)
      have a2 : 0 ≤ arg (1 + z) := arg_nonneg_iff.2 (by rw [him2]; linarith)
      constructor <;> linarith
  rw [h3, cpow_def_of_ne_zero h1, cpow_def_of_ne_zero h2, cpow_def_of_ne_zero (mul_ne_zero h1 h2),
    ← Complex.exp_add, (log_mul_eq_add_log_iff h1 h2).2 harg]
  congr 1; ring

/-- C3b (1): `(iz + R)(R − iz) = 1`, `R = √(1 − z²)`. Uses the landed `sq_sqrt`. -/
theorem asin_arg_mul_conj (z : ℂ) :
    (I * z + (1 - z * z) ^ ((1 : ℂ) / 2)) * ((1 - z * z) ^ ((1 : ℂ) / 2) - I * z) = 1 := by
  have hR := Eml.AppOps.sq_sqrt (1 - z * z)
  linear_combination hR - z * z * Complex.I_sq

theorem sqrt_re_nonneg (u : ℂ) : 0 ≤ (u ^ ((1 : ℂ) / 2)).re := by
  rw [one_div, cpow_inv_two_re]; exact Real.sqrt_nonneg _

/-- C3b (2'): `Re (iz + √(1−z²)) ≥ 0` (stronger than `arg ≠ π`). -/
theorem asin_arg_re_nonneg (z : ℂ) : 0 ≤ (I * z + (1 - z * z) ^ ((1 : ℂ) / 2)).re := by
  set R := (1 - z * z) ^ ((1 : ℂ) / 2) with hRdef
  set w := I * z + R with hw
  have hprod : w * (R - I * z) = 1 := asin_arg_mul_conj z
  have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hu : R - I * z = w⁻¹ := eq_inv_of_mul_eq_one_right hprod
  have hsum : w.re + (R - I * z).re = 2 * R.re := by
    simp only [hw, Complex.add_re, Complex.sub_re]; ring
  have hR : 0 ≤ R.re := sqrt_re_nonneg _
  by_contra h
  push_neg at h
  have hinv : (w⁻¹).re < 0 := by
    rw [Complex.inv_re]; exact div_neg_of_neg_of_pos h (Complex.normSq_pos.2 hw0)
  rw [hu] at hsum
  linarith

theorem asin_arg_ne_negReal (z : ℂ) : (I * z + (1 - z * z) ^ ((1 : ℂ) / 2)).arg ≠ Real.pi := by
  intro h
  have := (arg_eq_pi_iff.1 h).1
  linarith [asin_arg_re_nonneg z]

/-- C3g, for EVERY `a` (no hypotheses): the arccos word's value `π/2 − arcsin a`
equals the InverseTrig `extEmlArccos` right-hand side. -/
theorem arccos_value_eq_ext (a : ℂ) :
    (Real.pi : ℂ) / 2 - -I * log (I * a + (1 - a * a) ^ ((1 : ℂ) / 2)) =
      -I * log (a + I * ((1 - a) ^ ((1 : ℂ) / 2) * (1 + a) ^ ((1 : ℂ) / 2))) := by
  rw [sqrt_one_sub_mul_sqrt_one_add]
  set R := (1 - a * a) ^ ((1 : ℂ) / 2) with hRdef
  set w := I * a + R with hw
  have hprod : w * (R - I * a) = 1 := asin_arg_mul_conj a
  have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hu : R - I * a = w⁻¹ := eq_inv_of_mul_eq_one_right hprod
  have hre : 0 ≤ w.re := asin_arg_re_nonneg a
  have hnpi : w.arg ≠ Real.pi := asin_arg_ne_negReal a
  have habs : |w.arg| ≤ Real.pi / 2 := abs_arg_le_pi_div_two_iff.2 hre
  have hkey : a + I * R = I * w⁻¹ := by
    rw [← hu]; linear_combination a * Complex.I_sq
  have harg : arg I + arg w⁻¹ ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [arg_I, arg_inv, if_neg hnpi]
    have := abs_le.1 habs
    have hpi := Real.pi_pos
    constructor <;> linarith
  rw [hkey, (log_mul_eq_add_log_iff I_ne_zero (inv_ne_zero hw0)).2 harg, log_I, log_inv w hnpi]
  linear_combination ((Real.pi : ℂ) / 2) * Complex.I_sq

/-- Corollary: where the landed `extEmlArccos_eq` applies, it is the word's value.
(`hsum` is automatic: `a + i·R = i·w⁻¹ ≠ 0`.) -/
theorem extEmlArccos_eq_word {a : ℂ} (hm : 1 - a ≠ 0) (hp : 1 + a ≠ 0) :
    extEmlArccos (.finite a) =
      .finite ((Real.pi : ℂ) / 2 - -I * log (I * a + (1 - a * a) ^ ((1 : ℂ) / 2))) := by
  have hsum : a + I * ((1 - a) ^ ((1 : ℂ) / 2) * (1 + a) ^ ((1 : ℂ) / 2)) ≠ 0 := by
    rw [sqrt_one_sub_mul_sqrt_one_add]
    have hprod := asin_arg_mul_conj a
    have hw0 := left_ne_zero_of_mul_eq_one hprod
    have hu := eq_inv_of_mul_eq_one_right hprod
    have : a + I * (1 - a * a) ^ ((1 : ℂ) / 2) = I * (I * a + (1 - a * a) ^ ((1 : ℂ) / 2))⁻¹ := by
      rw [← hu]; linear_combination a * Complex.I_sq
    rw [this]; exact mul_ne_zero I_ne_zero (inv_ne_zero hw0)
  rw [extEmlArccos_eq hm hp hsum, arccos_value_eq_ext]

/-! ### Flat token words for `arcsin`, `arccos`, `arsinh`

`asinToks`, `acosToks`, and `asinhToks` are built with `Tok.subst`. Each equals the
flat `substFlat` expansion the bridge prints, and each evaluates to the
`InverseTrig` formula. `acosToks` is `substFlat` of `π/2` and the `arcsin` word
into the `x − y` word. -/

open Eml.AppAsin Eml.AppOps Eml.AppSub Eml.DirectedInf

theorem kahanS_eq_cpow (a : ℂ) :
    kahanS a = (1 - a * a) ^ ((1 : ℂ) / 2) :=
  sqrt_one_sub_mul_sqrt_one_add a

theorem kahanS_I_eq_cpow (a : ℂ) :
    kahanS (I * a) = (a * a + 1) ^ ((1 : ℂ) / 2) := by
  rw [kahanS_eq_cpow]
  have h : I * a * (I * a) = -(a * a) := by
    calc I * a * (I * a) = I * I * (a * a) := by ring
      _ = -(a * a) := by rw [I_mul_I]; ring
  congr 1
  calc (1 : ℂ) - I * a * (I * a) = 1 - -(a * a) := by rw [h]
    _ = a * a + 1 := by ring

theorem asinToks_flat :
    asinToks = substFlat (mulW negIToks asinSigmaToks)
      (lnW (addW (mulW asinSigmaToks (mulW iToks [.x])) asinSToks)) mulToks := by
  rw [asinToks, mulW, subst_eq_substFlat]

theorem acosToks_flat :
    acosToks = substFlat halfPiToks asinToks appSubToks := by
  rw [acosToks, subW, subst_eq_substFlat]

theorem asinhToks_flat :
    asinhToks = substFlat negIToks (substFlat (mulW iToks [.x]) [.y] asinToks) mulToks := by
  rw [asinhToks, mulW, subst_eq_substFlat]

/-- The flat `arcsin` word is `−i · Log(i a + √(1 − a²))` for every `a`. -/
theorem asinToks_linked (a y : ℂ) :
    valueOf (evalTok (.finite 1) (.finite a) (.finite y) dirEml asinToks []) =
      some (-I * log (I * a + (1 - a * a) ^ ((1 : ℂ) / 2))) := by
  rw [asin_correct, kahanS_eq_cpow]

/-- Where `extEmlArcsin` is finite, it is the value of `asinToks`. -/
theorem asinToks_eq_extEml {a : ℂ} (h1 : 1 - a * a ≠ 0)
    (h2 : I * a + (1 - a * a) ^ ((1 : ℂ) / 2) ≠ 0) (y : ℂ) :
    extEmlArcsin (.finite a) =
      .finite (-I * log (I * a + (1 - a * a) ^ ((1 : ℂ) / 2))) ∧
    valueOf (evalTok (.finite 1) (.finite a) (.finite y) dirEml asinToks []) =
      some (-I * log (I * a + (1 - a * a) ^ ((1 : ℂ) / 2))) :=
  ⟨extEmlArcsin_eq h1 h2, asinToks_linked a y⟩

/-- The flat `arccos` word (`Tok.subst` of `π/2` and `arcsin` into `x − y`) is
    `π/2 − arcsin`, which is the `InverseTrig` formula wherever that applies. -/
theorem acosToks_linked (a y : ℂ) :
    valueOf (evalTok (.finite 1) (.finite a) (.finite y) dirEml acosToks []) =
      some ((Real.pi : ℂ) / 2 - -I * log (I * a + (1 - a * a) ^ ((1 : ℂ) / 2))) := by
  rw [acos_correct, kahanS_eq_cpow]

theorem acosToks_eq_extEml {a : ℂ} (hm : 1 - a ≠ 0) (hp : 1 + a ≠ 0) (y : ℂ) :
    extEmlArccos (.finite a) =
      .finite ((Real.pi : ℂ) / 2 - -I * log (I * a + (1 - a * a) ^ ((1 : ℂ) / 2))) ∧
    valueOf (evalTok (.finite 1) (.finite a) (.finite y) dirEml acosToks []) =
      some ((Real.pi : ℂ) / 2 - -I * log (I * a + (1 - a * a) ^ ((1 : ℂ) / 2))) := by
  refine ⟨?_, acosToks_linked a y⟩
  rw [extEmlArccos_eq_word hm hp]

/-- The flat `arsinh` word is `Log(a + √(a² + 1))`. -/
theorem asinhToks_linked (a y : ℂ) :
    valueOf (evalTok (.finite 1) (.finite a) (.finite y) dirEml asinhToks []) =
      some (log (a + (a * a + 1) ^ ((1 : ℂ) / 2))) := by
  rw [asinh_correct, kahanS_I_eq_cpow]

theorem asinhToks_eq_extEml {a : ℂ} (h1 : a * a + 1 ≠ 0)
    (h2 : a + (a * a + 1) ^ ((1 : ℂ) / 2) ≠ 0) (y : ℂ) :
    extEmlArsinh (.finite a) =
      .finite (log (a + (a * a + 1) ^ ((1 : ℂ) / 2))) ∧
    valueOf (evalTok (.finite 1) (.finite a) (.finite y) dirEml asinhToks []) =
      some (log (a + (a * a + 1) ^ ((1 : ℂ) / 2))) :=
  ⟨extEmlArsinh_eq h1 h2, asinhToks_linked a y⟩

private theorem imagAxis_ne_I {y : ℝ} (hy : y ≠ 1) : (y : ℂ) * I ≠ I := by
  intro h
  have : (y : ℂ) = 1 := (mul_right_inj' I_ne_zero).mp (by simpa using h)
  exact hy (by exact_mod_cast this)

private theorem imagAxis_ne_negI {y : ℝ} (hy : y ≠ -1) : (y : ℂ) * I ≠ -I := by
  intro h
  have hI : I * (y : ℂ) = I * (-1 : ℂ) := by
    calc I * (y : ℂ) = (y : ℂ) * I := by ring
      _ = -I := h
      _ = I * (-1 : ℂ) := by ring
  exact hy (by exact_mod_cast (mul_right_inj' I_ne_zero).mp hI)

theorem arctan_sqrtFormula_lower {y : ℝ} (hy : y < -1) :
    -I * log (((1 + I * ((y : ℂ) * I)) ^ ((1 : ℂ) / 2)) /
      ((1 - I * ((y : ℂ) * I)) ^ ((1 : ℂ) / 2))) = annexGCatan y .neg := by
  have hIy : I * ((y : ℂ) * I) = (-(y : ℝ) : ℂ) := by
    calc I * ((y : ℂ) * I) = (y : ℂ) * (I * I) := by ring
      _ = (-(y : ℝ) : ℂ) := by rw [I_mul_I]; ring
  have hp : (1 : ℂ) + I * ((y : ℂ) * I) ≠ 0 := by
    rw [hIy, show (1 : ℂ) + (-(y : ℝ) : ℂ) = ((1 - y : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.mpr (by linarith)
  have hm : (1 : ℂ) - I * ((y : ℂ) * I) ≠ 0 := by
    rw [hIy, show (1 : ℂ) - (-(y : ℝ) : ℂ) = ((1 + y : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.mpr (by linarith)
  have h1 := extEmlArctan_eq (z := (y : ℂ) * I) hp hm
  have h2 := extEmlArctan_lower_annexG hy
  have hinj := h1.symm.trans h2
  injection hinj

theorem arctan_sqrtFormula_upper {y : ℝ} (hy : 1 < y) :
    -I * log (((1 + I * ((y : ℂ) * I)) ^ ((1 : ℂ) / 2)) /
      ((1 - I * ((y : ℂ) * I)) ^ ((1 : ℂ) / 2))) = annexGCatan y .pos := by
  have hIy : I * ((y : ℂ) * I) = (-(y : ℝ) : ℂ) := by
    calc I * ((y : ℂ) * I) = (y : ℂ) * (I * I) := by ring
      _ = (-(y : ℝ) : ℂ) := by rw [I_mul_I]; ring
  have hp : (1 : ℂ) + I * ((y : ℂ) * I) ≠ 0 := by
    rw [hIy, show (1 : ℂ) + (-(y : ℝ) : ℂ) = ((1 - y : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.mpr (by linarith)
  have hm : (1 : ℂ) - I * ((y : ℂ) * I) ≠ 0 := by
    rw [hIy, show (1 : ℂ) - (-(y : ℝ) : ℂ) = ((1 + y : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.mpr (by linarith)
  have h1 := extEmlArctan_eq (z := (y : ℂ) * I) hp hm
  have h2 := extEmlArctan_upper_annexG hy
  have hinj := h1.symm.trans h2
  injection hinj

/-- On `{i y : y < −1}` the compiled `arctan` word is Annex G `catan(−0 + y i)`,
    which is `Complex.arctan (y i) − π`. -/
theorem arctanToks_lower_annexG {y : ℝ} (hy : y < -1) (ey : EmlDir) :
    evalTok (.finite 1) (.finite ((y : ℂ) * I)) ey dirEml arctanToks [] =
      some [.finite (annexGCatan y .neg)] := by
  rw [arctan_correct (imagAxis_ne_I (by linarith : y ≠ 1))
      (imagAxis_ne_negI (by linarith : y ≠ -1)) ey, arctan_sqrtFormula_lower hy]

theorem arctanToks_lower_eq_complex_sub_pi {y : ℝ} (hy : y < -1) (ey : EmlDir) :
    evalTok (.finite 1) (.finite ((y : ℂ) * I)) ey dirEml arctanToks [] =
      some [.finite (Complex.arctan ((y : ℂ) * I) - Real.pi)] := by
  rw [arctanToks_lower_annexG hy ey, annexGCatan_neg_eq_complex_sub_pi hy]

/-- On `{i y : y > 1}` the compiled `arctan` word is Annex G `catan(+0 + y i)`,
    which is `Complex.arctan`. -/
theorem arctanToks_upper_annexG {y : ℝ} (hy : 1 < y) (ey : EmlDir) :
    evalTok (.finite 1) (.finite ((y : ℂ) * I)) ey dirEml arctanToks [] =
      some [.finite (Complex.arctan ((y : ℂ) * I))] := by
  rw [arctan_correct (imagAxis_ne_I (by linarith : y ≠ 1))
      (imagAxis_ne_negI (by linarith : y ≠ -1)) ey, arctan_sqrtFormula_upper hy,
    annexGCatan_pos_eq_complex (Or.inr hy)]

private theorem asinh_pos_imag_log {y : ℝ} (hy : 1 < y) :
    log ((y : ℂ) * I + ((y : ℂ) * I * ((y : ℂ) * I) + 1) ^ ((1 : ℂ) / 2)) =
      (Real.log (y + Real.sqrt (y ^ 2 - 1)) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I := by
  have hsq : ((y : ℂ) * I) * ((y : ℂ) * I) + 1 = ((1 - y ^ 2 : ℝ) : ℂ) := by
    have : ((y : ℂ) * I) * ((y : ℂ) * I) = (y : ℂ) * (y : ℂ) * (I * I) := by ring
    rw [this, I_mul_I]
    push_cast
    ring
  have hneg : (1 - y ^ 2 : ℝ) < 0 := by nlinarith
  rw [hsq, cpow_half_ofReal_neg hneg]
  have hsqrt : Real.sqrt (-(1 - y ^ 2)) = Real.sqrt (y ^ 2 - 1) := by
    congr 1
    ring
  rw [hsqrt]
  have hsum : (y : ℂ) * I + (Real.sqrt (y ^ 2 - 1) : ℂ) * I =
      ((y + Real.sqrt (y ^ 2 - 1) : ℝ) : ℂ) * I := by
    push_cast
    ring
  have hpos : 0 < y + Real.sqrt (y ^ 2 - 1) := by
    have := Real.sqrt_nonneg (y ^ 2 - 1)
    linarith
  rw [hsum, log_ofReal_mul_I hpos]

/-- For `y > 1` the compiled `arsinh` word is Annex G `casinh(+0 + y i)`. -/
theorem asinhToks_pos_imag_annexG {y : ℝ} (hy : 1 < y) (ey : ℂ) :
    valueOf (evalTok (.finite 1) (.finite ((y : ℂ) * I)) (.finite ey) dirEml asinhToks []) =
      some (annexGCasinh y .pos) := by
  rw [asinh_correct, kahanS_I_eq_cpow]
  have harg : (y : ℂ) * I * ((y : ℂ) * I) + 1 =
      ((y : ℂ) * I) * ((y : ℂ) * I) + 1 := by ring
  rw [harg, asinh_pos_imag_log hy]
  unfold annexGCasinh
  rw [if_pos (by decide : RealZeroSign.pos = .pos), if_pos (by linarith : 0 ≤ y),
    abs_of_pos (by linarith : 0 < y)]

private theorem log_ofReal_mul_negI {r : ℝ} (hr : 0 < r) :
    log ((r : ℂ) * -I) = (Real.log r : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * I := by
  apply Complex.ext
  · simp [Complex.log_re, abs_of_pos hr]
  · rw [Complex.log_im, Complex.arg_real_mul (-I) hr, Complex.arg_neg_I]
    simp [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]

private theorem asinh_neg_imag_log {t : ℝ} (ht : 1 < t) :
    log ((-(t : ℂ)) * I + ((-(t : ℂ)) * I * ((-(t : ℂ)) * I) + 1) ^ ((1 : ℂ) / 2)) =
      -((Real.log (t + Real.sqrt (t ^ 2 - 1)) : ℂ)) - ((Real.pi / 2 : ℝ) : ℂ) * I := by
  have hsq : ((-(t : ℂ)) * I) * ((-(t : ℂ)) * I) + 1 = ((1 - t ^ 2 : ℝ) : ℂ) := by
    have : ((-(t : ℂ)) * I) * ((-(t : ℂ)) * I) = (t : ℂ) * (t : ℂ) * (I * I) := by ring
    rw [this, I_mul_I]
    push_cast
    ring
  have hneg : (1 - t ^ 2 : ℝ) < 0 := by nlinarith
  rw [hsq, cpow_half_ofReal_neg hneg]
  have hsqrt : Real.sqrt (-(1 - t ^ 2)) = Real.sqrt (t ^ 2 - 1) := by
    congr 1
    ring
  rw [hsqrt]
  set s : ℝ := Real.sqrt (t ^ 2 - 1)
  have hrpos : 0 < t - s := by
    have hs : s < t := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    linarith
  have hsum : (-(t : ℂ)) * I + (s : ℂ) * I = ((t - s : ℝ) : ℂ) * -I := by
    push_cast
    ring
  rw [hsum, log_ofReal_mul_negI hrpos]
  have hinv : t - s = (t + s)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have hsqs : s ^ 2 = t ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    nlinarith
  have hlog : Real.log (t - s) = -Real.log (t + s) := by
    rw [hinv, Real.log_inv]
  rw [hlog, Complex.ofReal_neg]

/-- For `t > 1` the compiled `arsinh` word at `−t i` is Annex G `casinh(−0 − t i)`.
    `casinh(+0 − t i)` is the other real-zero bank; `.finite (−t i)` does not record it. -/
theorem asinhToks_neg_imag_annexG {t : ℝ} (ht : 1 < t) (ey : ℂ) :
    valueOf (evalTok (.finite 1) (.finite ((-(t : ℂ)) * I)) (.finite ey) dirEml asinhToks []) =
      some (annexGCasinh (-t) .neg) := by
  rw [asinh_correct, kahanS_I_eq_cpow]
  have harg : (-(t : ℂ)) * I * ((-(t : ℂ)) * I) + 1 =
      ((-(t : ℂ)) * I) * ((-(t : ℂ)) * I) + 1 := by ring
  rw [harg, asinh_neg_imag_log ht]
  unfold annexGCasinh
  rw [if_neg (by decide : ¬ RealZeroSign.neg = .pos), if_neg (by linarith : ¬ 0 ≤ -t),
    abs_of_neg (by linarith : -t < 0), show (-t) ^ 2 = t ^ 2 by ring]
  congr 1
  push_cast
  ring_nf

end Eml
