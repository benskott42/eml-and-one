/-
  Exact real and imaginary parts for the identities `lib/eml/zero-part.ts` uses
  on the real axis and on the unit circle.

  Conjugate symmetry: `conj (exp (i x)) = exp (-i x)` for real `x`, so
  `(exp(i x) + exp(-i x)) / 2` and `(exp(i x) - exp(-i x)) / (2 i)` are fixed
  by conjugation and therefore real. The same argument gives `sinh`, `cosh`,
  and (away from poles) `tan` and `tanh` of a real. These are the values of
  the EML words `extEmlCos`, `extEmlSin`, `extEmlTan`, `extEmlSinh`,
  `extEmlCosh`, and `extEmlTanh`.

  Unit circle: `|exp(i x)| = 1`, so the real part of `Complex.log` and of the
  lower-cut `lowerLog` is `log 1 = 0`.

  Zero `sorry`, zero custom axioms.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Eml.Basic
import Eml.Transcendental

namespace Eml.ZeroPart

open Complex
open scoped ComplexConjugate
open Eml
open Eml.Extended
open Eml.Transcendental

/-- `conj (x · i) = -(x · i)` for real `x`. -/
theorem conj_mul_I (x : ℝ) : conj ((x : ℂ) * I) = -((x : ℂ) * I) := by
  rw [map_mul, conj_ofReal, conj_I, mul_neg]

/-- `conj (exp(i x)) = exp(-i x)`. -/
theorem conj_exp_mul_I (x : ℝ) : conj (exp ((x : ℂ) * I)) = exp (-((x : ℂ) * I)) := by
  rw [← exp_conj, conj_mul_I]

/-- `|exp(i x)| = 1` for real `x`. -/
theorem norm_exp_mul_I (x : ℝ) : ‖exp ((x : ℂ) * I)‖ = 1 := by
  rw [norm_exp]
  have hre : ((x : ℂ) * I).re = 0 := by
    simp [mul_re, ofReal_re, ofReal_im, I_re, I_im]
  simp [hre, Real.exp_zero]

/-- Euler cosine `(exp(i x) + exp(-i x)) / 2`. -/
noncomputable def eulerCos (x : ℝ) : ℂ :=
  (exp ((x : ℂ) * I) + exp (-((x : ℂ) * I))) / 2

/-- Euler sine `(exp(i x) - exp(-i x)) / (2 i)`. -/
noncomputable def eulerSin (x : ℝ) : ℂ :=
  (exp ((x : ℂ) * I) - exp (-((x : ℂ) * I))) / (2 * I)

theorem eulerCos_eq_cos (x : ℝ) : eulerCos x = cos (x : ℂ) := by
  unfold eulerCos cos
  rw [neg_mul]

theorem eulerSin_eq_sin (x : ℝ) : eulerSin x = sin (x : ℂ) := by
  unfold eulerSin
  rw [sin, neg_mul (x : ℂ) I]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hI : I ≠ 0 := I_ne_zero
  field_simp [h2, hI]
  ring_nf
  rw [I_sq]
  ring

theorem eulerCos_conj (x : ℝ) : conj (eulerCos x) = eulerCos x := by
  unfold eulerCos
  rw [map_div₀, map_add, ← exp_conj, ← exp_conj, conj_mul_I, map_neg, conj_mul_I, neg_neg,
    add_comm, map_ofNat]

theorem eulerSin_conj (x : ℝ) : conj (eulerSin x) = eulerSin x := by
  unfold eulerSin
  rw [map_div₀, map_sub, ← exp_conj, ← exp_conj, conj_mul_I, map_neg, conj_mul_I, neg_neg]
  have hnum :
      exp (-((x : ℂ) * I)) - exp ((x : ℂ) * I) =
        -(exp ((x : ℂ) * I) - exp (-((x : ℂ) * I))) := by
    ring
  have hden : conj (2 * I) = -(2 * I) := by
    rw [map_mul, map_ofNat, conj_I]
    ring
  rw [hnum, hden, neg_div_neg_eq]

/-- `(exp(i x) + exp(-i x)) / 2` is real. -/
theorem eulerCos_im (x : ℝ) : (eulerCos x).im = 0 :=
  conj_eq_iff_im.mp (eulerCos_conj x)

/-- `(exp(i x) - exp(-i x)) / (2 i)` is real. -/
theorem eulerSin_im (x : ℝ) : (eulerSin x).im = 0 :=
  conj_eq_iff_im.mp (eulerSin_conj x)

theorem cos_ofReal_im' (x : ℝ) : (cos (x : ℂ)).im = 0 := by
  rw [← eulerCos_eq_cos]
  exact eulerCos_im x

theorem sin_ofReal_im' (x : ℝ) : (sin (x : ℂ)).im = 0 := by
  rw [← eulerSin_eq_sin]
  exact eulerSin_im x

/-- A quotient of two reals is real. -/
theorem im_div_of_im_zero {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) : (a / b).im = 0 := by
  have ha' : a = (a.re : ℂ) := ((conj_eq_iff_re).mp ((conj_eq_iff_im).mpr ha)).symm
  have hb' : b = (b.re : ℂ) := ((conj_eq_iff_re).mp ((conj_eq_iff_im).mpr hb)).symm
  rw [ha', hb', ← ofReal_div]
  exact ofReal_im (a.re / b.re)

/-- `tan` of a real, away from the zeros of `cos`, is real. -/
theorem tan_ofReal_im {x : ℝ} (h : cos (x : ℂ) ≠ 0) : (tan (x : ℂ)).im = 0 := by
  have _hRe : (cos (x : ℂ)).re ≠ 0 := by
    intro hz
    exact h (Complex.ext hz (cos_ofReal_im' x))
  rw [tan]
  exact im_div_of_im_zero (sin_ofReal_im' x) (cos_ofReal_im' x)

/-- `exp` of a real is fixed by conjugation. -/
theorem exp_ofReal_conj (x : ℝ) : conj (exp (x : ℂ)) = exp (x : ℂ) := by
  rw [← exp_conj, conj_ofReal]

theorem cosh_ofReal_im' (x : ℝ) : (cosh (x : ℂ)).im = 0 := by
  apply conj_eq_iff_im.mp
  rw [cosh, map_div₀, map_add, exp_ofReal_conj x]
  have hneg : conj (exp (-(x : ℂ))) = exp (-(x : ℂ)) := by
    rw [← exp_conj, map_neg, conj_ofReal]
  rw [hneg, map_ofNat]

theorem sinh_ofReal_im' (x : ℝ) : (sinh (x : ℂ)).im = 0 := by
  apply conj_eq_iff_im.mp
  rw [sinh, map_div₀, map_sub, exp_ofReal_conj x]
  have hneg : conj (exp (-(x : ℂ))) = exp (-(x : ℂ)) := by
    rw [← exp_conj, map_neg, conj_ofReal]
  rw [hneg, map_ofNat]

/-- `cosh` of a real is never zero, so `tanh` has no real pole. -/
theorem cosh_ofReal_ne_zero (x : ℝ) : cosh (x : ℂ) ≠ 0 := by
  rw [← ofReal_cosh]
  exact_mod_cast (Real.cosh_pos x).ne'

/-- `sinh` of a real is real. -/
theorem sinh_ofReal_real (x : ℝ) : (sinh (x : ℂ)).im = 0 :=
  sinh_ofReal_im' x

/-- `cosh` of a real is real. -/
theorem cosh_ofReal_real (x : ℝ) : (cosh (x : ℂ)).im = 0 :=
  cosh_ofReal_im' x

/-- `tanh` of a real is real. -/
theorem tanh_ofReal_im (x : ℝ) : (tanh (x : ℂ)).im = 0 := by
  rw [tanh]
  exact im_div_of_im_zero (sinh_ofReal_im' x) (cosh_ofReal_im' x)

/-- `cos² + sin² = 1` for the Euler formulas (the unit-circle Pythagorean reduction). -/
theorem eulerCos_sq_add_eulerSin_sq (x : ℝ) : eulerCos x ^ 2 + eulerSin x ^ 2 = 1 := by
  rw [eulerCos_eq_cos, eulerSin_eq_sin, cos_sq_add_sin_sq]

/-! ### Unit circle: the logarithm has real part 0 -/

/-- Principal `log` of a unit-modulus number has real part `0`. -/
theorem log_re_of_norm_one {z : ℂ} (hn : ‖z‖ = 1) : (log z).re = 0 := by
  rw [log_re, hn, Real.log_one]

/-- Lower-cut `lowerLog` of a unit-modulus number has real part `0`, on and off the cut. -/
theorem lowerLog_re_of_norm_one {z : ℂ} (hn : ‖z‖ = 1) : (lowerLog z).re = 0 := by
  by_cases hneg : isNegReal z
  · rw [lowerLog_eq_log_sub_of_isNegReal hneg, sub_re, log_re, hn, Real.log_one]
    simp [mul_re, ofReal_re, ofReal_im, I_re, I_im]
  · rw [lowerLog_eq_log_of_not_isNegReal hneg, log_re_of_norm_one hn]

/-- `lowerLog (exp(i x))` is purely imaginary. -/
theorem lowerLog_exp_mul_I_re (x : ℝ) : (lowerLog (exp ((x : ℂ) * I))).re = 0 :=
  lowerLog_re_of_norm_one (norm_exp_mul_I x)

/-- `log (exp(i x))` is purely imaginary. -/
theorem log_exp_mul_I_re (x : ℝ) : (log (exp ((x : ℂ) * I))).re = 0 :=
  log_re_of_norm_one (norm_exp_mul_I x)

/-! ### The EML words on a real argument -/

theorem extEmlCos_ofReal_im (x : ℝ) :
    ∃ z : ℂ, extEmlCos (EmlExt.finite (x : ℂ)) = EmlExt.finite z ∧ z.im = 0 := by
  refine ⟨cos (x : ℂ), extEmlCos_eq _, ?_⟩
  exact cos_ofReal_im' x

theorem extEmlSin_ofReal_im (x : ℝ) :
    ∃ z : ℂ, extEmlSin (EmlExt.finite (x : ℂ)) = EmlExt.finite z ∧ z.im = 0 := by
  refine ⟨sin (x : ℂ), extEmlSin_eq _, ?_⟩
  exact sin_ofReal_im' x

theorem extEmlTan_ofReal_im {x : ℝ} (h : cos (x : ℂ) ≠ 0) :
    ∃ z : ℂ, extEmlTan (EmlExt.finite (x : ℂ)) = EmlExt.finite z ∧ z.im = 0 := by
  refine ⟨tan (x : ℂ), extEmlTan_eq h, tan_ofReal_im h⟩

theorem extEmlSinh_ofReal_im (x : ℝ) :
    ∃ z : ℂ, extEmlSinh (EmlExt.finite (x : ℂ)) = EmlExt.finite z ∧ z.im = 0 :=
  ⟨sinh (x : ℂ), extEmlSinh_eq _, sinh_ofReal_real x⟩

theorem extEmlCosh_ofReal_im (x : ℝ) :
    ∃ z : ℂ, extEmlCosh (EmlExt.finite (x : ℂ)) = EmlExt.finite z ∧ z.im = 0 :=
  ⟨cosh (x : ℂ), extEmlCosh_eq _, cosh_ofReal_real x⟩

theorem extEmlTanh_ofReal_im (x : ℝ) :
    ∃ z : ℂ, extEmlTanh (EmlExt.finite (x : ℂ)) = EmlExt.finite z ∧ z.im = 0 := by
  refine ⟨tanh (x : ℂ), extEmlTanh_eq (cosh_ofReal_ne_zero x), tanh_ofReal_im x⟩

theorem extEmlCos_ofReal_eq_euler (x : ℝ) :
    extEmlCos (EmlExt.finite (x : ℂ)) = EmlExt.finite (eulerCos x) := by
  rw [extEmlCos_eq, eulerCos_eq_cos]

theorem extEmlSin_ofReal_eq_euler (x : ℝ) :
    extEmlSin (EmlExt.finite (x : ℂ)) = EmlExt.finite (eulerSin x) := by
  rw [extEmlSin_eq, eulerSin_eq_sin]

end Eml.ZeroPart
