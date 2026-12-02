/-
  Machine-checked soundness of direct inverse-trig and inverse-hyperbolic ball
  enclosures and outward-rounded branch-cut tests (`lib/eml/ball-inv.ts`, PR #160).

  Models the five inverse functions handled in `ball-inv.ts` (`asin`, `acos`,
  `acosh`, `atanh`, and `atan` on its imaginary cuts) over `ℂ`:
    1. Exact branch definitions (`invAsin`, `invAcos`, `invAcosh`, `invAtanh`),
       exact special values at `0, ±1`, right-inverse identities (`sin`, `cos`,
       `cosh`, `tanh`), and exact cut-value formulas (`cutValue`, `ball-inv.ts:320-366`).
    2. Rectangle geometry (`distToReal` / `distDown`, `maxDistToReal` / `distUp`,
       `deltaDiag` / `deltaUp`, `touches`) and outward-rounded branch-cut tests
       (`meetsCut`, `ball-inv.ts:306-316`, PR #160: `DF` for `lo`, `DC` for `hi`).
    3. Slit-plane membership, complex derivatives, and exact Lipschitz constants
       off the cuts (`|f'(z)| = (‖z - 1‖ · ‖z + 1‖)^(-1/2)` for `asin`/`acos`/`acosh`,
       `|f'(z)| = (‖z - 1‖ · ‖z + 1‖)^(-1)` for `atanh`), yielding directed-rounding
       off-cut ball soundness (`CBall.invAsin_offCut_sound`, `CBall.invAcos_offCut_sound`,
       `CBall.invAcosh_offCut_sound`, `CBall.invAtanh_offCut_sound`).
    4. Real-axis cut Lipschitz bounds (`acoshReal_lip`, `acosReal_lip`, `atanhCutReal_lip`)
       and two-candidate cut-straddling enclosure soundness (`CBall.inv_cutStraddle_containsAny`,
       `ball-inv.ts:264-277`).
    5. Branch-point Hölder disc bound `h(R) = 2 · arcsin(√(R / 2))` for `0 ≤ R ≤ 2`
       (`ball-inv.ts:84-90, 227-250`): proves `h'(u) = 1 / √(u (2 - u))`, variable-bound
       vector MVT, and full directed-rounding Hölder ball soundness around `±1` for
       `asin`, `acos`, and `acosh`.
    6. Imaginary branch-cut enclosure for `atan` (`y > 1` and `y < -1`) with outward-rounded
       endpoints and sound distance `gap ≤ |y0| - ry - 1` (`CBall.atan_imagCut_above_sound`,
       `CBall.atan_imagCut_below_sound`).

  Zero `sorry`, zero custom axioms.
-/
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Eml.BallSoundness
import Eml.BallElemSoundness

namespace Eml.Ball

open Eml

/-! ### Complex inverse trig / hyperbolic definitions & exact special values -/

/-- Kahan's principal complex `arcsin` (`ball-inv.ts:140-146`):
    `-i · log(i · z + √(1 - z) · √(1 + z))`. -/
noncomputable def invAsin (z : ℂ) : ℂ :=
  -Complex.I * Complex.log (Complex.I * z + (1 - z) ^ ((1 : ℂ) / 2) * (1 + z) ^ ((1 : ℂ) / 2))

/-- Principal complex `arccos` (`ball-inv.ts:380-386`): `π/2 - invAsin z`. -/
noncomputable def invAcos (z : ℂ) : ℂ :=
  (Real.pi / 2 : ℂ) - invAsin z

/-- Principal complex `arcosh` (`ball-inv.ts:388-396`):
    `log(z + √(z - 1) · √(z + 1))`. -/
noncomputable def invAcosh (z : ℂ) : ℂ :=
  Complex.log (z + (z - 1) ^ ((1 : ℂ) / 2) * (z + 1) ^ ((1 : ℂ) / 2))

/-- Principal complex `artanh` off the cuts (`ball-inv.ts:404-410`):
    `(log(1 + z) - log(1 - z)) / 2`. -/
noncomputable def invAtanh (z : ℂ) : ℂ :=
  (Complex.log (1 + z) - Complex.log (1 - z)) / 2

/-- Branch cut of `asin`, `acos`, and `atanh`: `(-∞, -1] ∪ [1, ∞)`. -/
def OnAsinCut (z : ℂ) : Prop :=
  z.im = 0 ∧ (z.re ≤ -1 ∨ 1 ≤ z.re)

/-- Branch cut of `acosh`: `(-∞, 1]`. -/
def OnAcoshCut (z : ℂ) : Prop :=
  z.im = 0 ∧ z.re ≤ 1

private theorem cpow_half_sq' {w : ℂ} (hw : w ≠ 0) :
    (w ^ ((1 : ℂ) / 2)) ^ 2 = w := by
  rw [sq, ← Complex.cpow_add _ _ hw]
  norm_num

private theorem cpow_half_ofReal_nonneg' {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) ^ ((1 : ℂ) / 2)) = (Real.sqrt r : ℂ) := by
  by_cases h0 : r = 0
  · subst h0; simp
  · have hpos : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.ofReal_log hr]
    have hmul : (Real.log r : ℂ) * ((1 : ℂ) / 2) = ((Real.log r / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hmul, ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos,
      show Real.log r / 2 = Real.log r * (1 / 2) by ring]

private theorem cpow_half_ofReal_neg' {r : ℝ} (hr : r < 0) :
    ((r : ℂ) ^ ((1 : ℂ) / 2)) = (Real.sqrt (-r) : ℂ) * Complex.I := by
  have hpos : 0 < -r := by linarith
  have heq : (r : ℂ) = Complex.exp ((Real.log (-r) : ℂ) + Real.pi * Complex.I) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hpos]
    push_cast; ring
  have hlog : Complex.log (r : ℂ) = (Real.log (-r) : ℂ) + Real.pi * Complex.I := by
    rw [heq, Complex.log_exp]
    · simp; linarith [Real.pi_pos]
    · simp
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne), hlog]
  have hmul : ((Real.log (-r) : ℂ) + Real.pi * Complex.I) * ((1 : ℂ) / 2) =
      ((Real.log (-r) / 2 : ℝ) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; ring
  rw [hmul, Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← Complex.ofReal_exp,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos,
    show Real.log (-r) / 2 = Real.log (-r) * (1 / 2) by ring]

private theorem log_I_eq : Complex.log Complex.I = (Real.pi / 2 : ℂ) * Complex.I := by
  have h : Complex.I = Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) :=
    Complex.exp_pi_div_two_mul_I.symm
  conv_lhs => rw [h]
  exact Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])

private theorem log_neg_I_eq : Complex.log (-Complex.I) = -(Real.pi / 2 : ℂ) * Complex.I := by
  have h : -Complex.I = Complex.exp (-(Real.pi / 2 : ℂ) * Complex.I) := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  conv_lhs => rw [h]
  exact Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])

private theorem log_neg_one_eq : Complex.log (-1 : ℂ) = (Real.pi : ℂ) * Complex.I := by
  have h : (-1 : ℂ) = Complex.exp ((Real.pi : ℂ) * Complex.I) := Complex.exp_pi_mul_I.symm
  conv_lhs => rw [h]
  exact Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp)

theorem invAsin_zero : invAsin 0 = 0 := by
  simp [invAsin]

theorem invAsin_one : invAsin 1 = (Real.pi / 2 : ℂ) := by
  unfold invAsin
  simp [log_I_eq]
  linear_combination -(Real.pi / 2 : ℂ) * Complex.I_mul_I

theorem invAsin_neg_one : invAsin (-1) = -(Real.pi / 2 : ℂ) := by
  unfold invAsin
  have h0 : (1 : ℂ) + -1 = 0 := by ring
  rw [h0]
  simp [log_neg_I_eq]
  linear_combination (Real.pi / 2 : ℂ) * Complex.I_mul_I

theorem invAcos_zero : invAcos 0 = (Real.pi / 2 : ℂ) := by
  simp [invAcos, invAsin_zero]

theorem invAcos_one : invAcos 1 = 0 := by
  simp [invAcos, invAsin_one]

theorem invAcos_neg_one : invAcos (-1) = (Real.pi : ℂ) := by
  simp [invAcos, invAsin_neg_one]

theorem invAcosh_zero : invAcosh 0 = (Real.pi / 2 : ℂ) * Complex.I := by
  unfold invAcosh
  have h1 : ((-1 : ℂ)) ^ ((1 : ℂ) / 2) = Complex.I := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, cpow_half_ofReal_neg' (by norm_num)]
    simp
  rw [zero_sub, zero_add, zero_add, Complex.one_cpow, mul_one, h1, log_I_eq]

theorem invAcosh_one : invAcosh 1 = 0 := by
  unfold invAcosh
  simp

theorem invAcosh_neg_one : invAcosh (-1) = (Real.pi : ℂ) * Complex.I := by
  unfold invAcosh
  have h0 : (-1 : ℂ) + 1 = 0 := by ring
  rw [h0]
  simp [log_neg_one_eq]

theorem invAtanh_zero : invAtanh 0 = 0 := by
  simp [invAtanh]

/-- Right-inverse identity: `sin (invAsin z) = z` for all `z : ℂ`. -/
theorem sin_invAsin (z : ℂ) : Complex.sin (invAsin z) = z := by
  by_cases h1 : z = 1
  · subst h1; rw [invAsin_one, Complex.sin_pi_div_two]
  by_cases hm1 : z = -1
  · subst hm1; rw [invAsin_neg_one, Complex.sin_neg, Complex.sin_pi_div_two]
  have h1m : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h1p : 1 + z ≠ 0 := by intro h; exact hm1 (by linear_combination h)
  set s : ℂ := (1 - z) ^ ((1 : ℂ) / 2) * (1 + z) ^ ((1 : ℂ) / 2)
  have hs2 : s ^ 2 = 1 - z ^ 2 := by
    simp only [s, mul_pow, cpow_half_sq' h1m, cpow_half_sq' h1p]; ring
  have hw : Complex.I * z + s ≠ 0 := by
    intro h0
    have hprod : (Complex.I * z + s) * (s - Complex.I * z) = 1 := by
      linear_combination hs2 - z ^ 2 * Complex.I_mul_I
    rw [h0, zero_mul] at hprod
    exact zero_ne_one hprod
  unfold invAsin
  set w : ℂ := Complex.log (Complex.I * z + s)
  rw [Complex.sin]
  have hmul : (-Complex.I * w) * Complex.I = w := by
    linear_combination -w * Complex.I_mul_I
  rw [show -(-Complex.I * w) * Complex.I = -w by rw [neg_mul, hmul], hmul,
    Complex.exp_neg, Complex.exp_log hw]
  have hinv : (Complex.I * z + s)⁻¹ = s - Complex.I * z := by
    symm
    apply eq_inv_of_mul_eq_one_left
    linear_combination hs2 - z ^ 2 * Complex.I_mul_I
  rw [hinv]
  linear_combination -z * Complex.I_mul_I

/-- Right-inverse identity: `cos (invAcos z) = z` for all `z : ℂ`. -/
theorem cos_invAcos (z : ℂ) : Complex.cos (invAcos z) = z := by
  unfold invAcos
  rw [Complex.cos_pi_div_two_sub, sin_invAsin]

/-- Right-inverse identity: `cosh (invAcosh z) = z` for all `z : ℂ`. -/
theorem cosh_invAcosh (z : ℂ) : Complex.cosh (invAcosh z) = z := by
  by_cases h1 : z = 1
  · subst h1; rw [invAcosh_one, Complex.cosh_zero]
  by_cases hm1 : z = -1
  · subst hm1
    rw [invAcosh_neg_one, Complex.cosh, Complex.exp_pi_mul_I, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  have hm : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hp : z + 1 ≠ 0 := by intro h; exact hm1 (by linear_combination h)
  set s : ℂ := (z - 1) ^ ((1 : ℂ) / 2) * (z + 1) ^ ((1 : ℂ) / 2)
  have hs2 : s ^ 2 = z ^ 2 - 1 := by
    simp only [s, mul_pow, cpow_half_sq' hm, cpow_half_sq' hp]; ring
  have hw : z + s ≠ 0 := by
    intro h0
    have hprod : (z + s) * (z - s) = 1 := by linear_combination -hs2
    rw [h0, zero_mul] at hprod
    exact zero_ne_one hprod
  unfold invAcosh
  rw [Complex.cosh, Complex.exp_neg, Complex.exp_log hw]
  have hinv : (z + s)⁻¹ = z - s := by
    symm
    apply eq_inv_of_mul_eq_one_left
    linear_combination -hs2
  rw [hinv]; ring

/-- Right-inverse identity: `tanh (invAtanh z) = z` for all `z ≠ ±1`. -/
theorem tanh_invAtanh {z : ℂ} (hp : 1 + z ≠ 0) (hm : 1 - z ≠ 0) :
    Complex.tanh (invAtanh z) = z := by
  unfold invAtanh
  set w : ℂ := (Complex.log (1 + z) - Complex.log (1 - z)) / 2
  have hexp2 : Complex.exp (2 * w) = (1 + z) / (1 - z) := by
    have h2w : 2 * w = Complex.log (1 + z) - Complex.log (1 - z) := by ring
    rw [h2w, Complex.exp_sub, Complex.exp_log hp, Complex.exp_log hm]
  rw [Complex.tanh_eq_sinh_div_cosh, Complex.sinh, Complex.cosh]
  have hew_ne : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
  have hden : Complex.exp w + Complex.exp (-w) ≠ 0 := by
    intro h0
    have h1 : Complex.exp (2 * w) + 1 = 0 := by
      have hm := congrArg (· * Complex.exp w) h0
      dsimp only at hm
      rw [add_mul, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
        zero_mul, show w + w = 2 * w by ring] at hm
      exact hm
    rw [hexp2] at h1
    have h2 : (1 + z) + (1 - z) = 0 := by
      have := congrArg (· * (1 - z)) h1
      simp only [add_mul, div_mul_cancel₀ _ hm, one_mul, zero_mul] at this
      exact this
    have h3 : (2 : ℂ) = 0 := by linear_combination h2
    exact two_ne_zero h3
  have hstep : (Complex.exp w - Complex.exp (-w)) / 2 / ((Complex.exp w + Complex.exp (-w)) / 2) =
      (Complex.exp (2 * w) - 1) / (Complex.exp (2 * w) + 1) := by
    have h2w : Complex.exp (2 * w) = Complex.exp w * Complex.exp w := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [Complex.exp_neg, h2w]
    have hden' : Complex.exp w * Complex.exp w + 1 ≠ 0 := by
      intro h0
      apply hden
      rw [Complex.exp_neg]
      field_simp [hew_ne]
      simpa [sq] using h0
    field_simp [hew_ne, hden, hden']
  rw [hstep, hexp2]
  have hsum_ne : (1 + z) / (1 - z) + 1 ≠ 0 := by
    intro h0
    have := congrArg (· * (1 - z)) h0
    simp only [add_mul, div_mul_cancel₀ _ hm, one_mul, zero_mul] at this
    exact two_ne_zero (by linear_combination this : (2 : ℂ) = 0)
  field_simp [hm, hsum_ne]
  ring

/-! ### Exact cut-value formulas (`cutValue` in `ball-inv.ts:320-366`) -/

/-- `invAsin x = π/2 - i · ln(x + √(x^2 - 1))` for real `x > 1` (`ball-inv.ts:324-331`). -/
theorem invAsin_ofReal_gt_one {x : ℝ} (hx : 1 < x) :
    invAsin (x : ℂ) =
      (Real.pi / 2 : ℂ) - Complex.I * (Real.log (x + Real.sqrt (x ^ 2 - 1)) : ℂ) := by
  unfold invAsin
  have h1 : ((1 : ℂ) - (x : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt (x - 1) : ℂ) * Complex.I := by
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
      cpow_half_ofReal_neg' (by linarith), show -(1 - x) = x - 1 by ring]
  have h2 : ((1 : ℂ) + (x : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt (x + 1) : ℂ) := by
    rw [show (1 : ℂ) + (x : ℂ) = ((x + 1 : ℝ) : ℂ) by push_cast; ring]
    exact cpow_half_ofReal_nonneg' (by linarith)
  have hsq : Real.sqrt (x - 1) * Real.sqrt (x + 1) = Real.sqrt (x ^ 2 - 1) := by
    rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
  set r : ℝ := x + Real.sqrt (x ^ 2 - 1)
  have hr_pos : 0 < r := by positivity
  have harg : Complex.I * (x : ℂ) + ((1 : ℂ) - (x : ℂ)) ^ ((1 : ℂ) / 2) *
      ((1 : ℂ) + (x : ℂ)) ^ ((1 : ℂ) / 2) = (r : ℂ) * Complex.I := by
    rw [h1, h2]
    have hmul : (Real.sqrt (x - 1) : ℂ) * (Real.sqrt (x + 1) : ℂ) = (Real.sqrt (x ^ 2 - 1) : ℂ) := by
      exact_mod_cast hsq
    simp only [r]; push_cast
    linear_combination Complex.I * hmul
  rw [harg]
  have hexp : Complex.exp ((Real.log r : ℂ) + (Real.pi / 2 : ℂ) * Complex.I) =
      (r : ℂ) * Complex.I := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_pos, Complex.exp_pi_div_two_mul_I]
  rw [← hexp, Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])]
  linear_combination -(Real.pi / 2 : ℂ) * Complex.I_mul_I

/-- `invAcos x = +i · ln(x + √(x^2 - 1))` for real `x > 1` (`ball-inv.ts:333-339`). -/
theorem invAcos_ofReal_gt_one {x : ℝ} (hx : 1 < x) :
    invAcos (x : ℂ) = Complex.I * (Real.log (x + Real.sqrt (x ^ 2 - 1)) : ℂ) := by
  unfold invAcos
  rw [invAsin_ofReal_gt_one hx]
  ring

/-- `invAcosh x = ln(x + √(x^2 - 1))` for real `x > 1`. -/
theorem invAcosh_ofReal_gt_one {x : ℝ} (hx : 1 < x) :
    invAcosh (x : ℂ) = (Real.log (x + Real.sqrt (x ^ 2 - 1)) : ℂ) := by
  unfold invAcosh
  have h1 : ((x : ℂ) - 1) ^ ((1 : ℂ) / 2) = (Real.sqrt (x - 1) : ℂ) := by
    rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring]
    exact cpow_half_ofReal_nonneg' (by linarith)
  have h2 : ((x : ℂ) + 1) ^ ((1 : ℂ) / 2) = (Real.sqrt (x + 1) : ℂ) := by
    rw [show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; ring]
    exact cpow_half_ofReal_nonneg' (by linarith)
  have hsq : Real.sqrt (x - 1) * Real.sqrt (x + 1) = Real.sqrt (x ^ 2 - 1) := by
    rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
  rw [h1, h2, ← Complex.ofReal_mul, hsq, ← Complex.ofReal_add,
    ← Complex.ofReal_log (by positivity)]

/-- `invAcosh x = i · arccos x` for real `x ∈ (-1, 1)` (`ball-inv.ts:342-345`). -/
theorem invAcosh_ofReal_mem_Ioo {x : ℝ} (hlo : -1 < x) (hhi : x < 1) :
    invAcosh (x : ℂ) = Complex.I * (Real.arccos x : ℂ) := by
  unfold invAcosh
  have h1 : ((x : ℂ) - 1) ^ ((1 : ℂ) / 2) = (Real.sqrt (1 - x) : ℂ) * Complex.I := by
    rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring,
      cpow_half_ofReal_neg' (by linarith), show -(x - 1) = 1 - x by ring]
  have h2 : ((x : ℂ) + 1) ^ ((1 : ℂ) / 2) = (Real.sqrt (1 + x) : ℂ) := by
    rw [show (x : ℂ) + 1 = ((1 + x : ℝ) : ℂ) by push_cast; ring]
    exact cpow_half_ofReal_nonneg' (by linarith)
  have hsq : Real.sqrt (1 - x) * Real.sqrt (1 + x) = Real.sqrt (1 - x ^ 2) := by
    rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
  have harg : (x : ℂ) + ((x : ℂ) - 1) ^ ((1 : ℂ) / 2) * ((x : ℂ) + 1) ^ ((1 : ℂ) / 2) =
      Complex.exp (Complex.I * (Real.arccos x : ℂ)) := by
    rw [h1, h2]
    have hmul : (Real.sqrt (1 - x) : ℂ) * (Real.sqrt (1 + x) : ℂ) =
        (Real.sqrt (1 - x ^ 2) : ℂ) := by exact_mod_cast hsq
    rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arccos hlo.le hhi.le, Real.sin_arccos]
    linear_combination Complex.I * hmul
  rw [harg, Complex.log_exp]
  · simp; linarith [Real.pi_pos, Real.arccos_nonneg x]
  · simp [Real.arccos_le_pi x]

/-- `invAcosh x = ln(-x + √(x^2 - 1)) + iπ` for real `x < -1` (`ball-inv.ts:347-350`). -/
theorem invAcosh_ofReal_lt_neg_one {x : ℝ} (hx : x < -1) :
    invAcosh (x : ℂ) = (Real.log (-x + Real.sqrt (x ^ 2 - 1)) : ℂ) + (Real.pi : ℂ) * Complex.I := by
  unfold invAcosh
  have h1 : ((x : ℂ) - 1) ^ ((1 : ℂ) / 2) = (Real.sqrt (1 - x) : ℂ) * Complex.I := by
    rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring,
      cpow_half_ofReal_neg' (by linarith), show -(x - 1) = 1 - x by ring]
  have h2 : ((x : ℂ) + 1) ^ ((1 : ℂ) / 2) = (Real.sqrt (-1 - x) : ℂ) * Complex.I := by
    rw [show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; ring,
      cpow_half_ofReal_neg' (by linarith), show -(x + 1) = -1 - x by ring]
  have hsq : Real.sqrt (1 - x) * Real.sqrt (-1 - x) = Real.sqrt (x ^ 2 - 1) := by
    rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
  set r : ℝ := -x + Real.sqrt (x ^ 2 - 1)
  have hr_pos : 0 < r := by
    have : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
    linarith
  have harg : (x : ℂ) + ((x : ℂ) - 1) ^ ((1 : ℂ) / 2) * ((x : ℂ) + 1) ^ ((1 : ℂ) / 2) =
      Complex.exp ((Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I) := by
    rw [h1, h2, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_pos, Complex.exp_pi_mul_I]
    have hmul : (Real.sqrt (1 - x) : ℂ) * (Real.sqrt (-1 - x) : ℂ) =
        (Real.sqrt (x ^ 2 - 1) : ℂ) := by exact_mod_cast hsq
    simp only [r]; push_cast
    calc (x : ℂ) + (Real.sqrt (1 - x) : ℂ) * Complex.I * ((Real.sqrt (-1 - x) : ℂ) * Complex.I)
        = (x : ℂ) + (Complex.I * Complex.I) * ((Real.sqrt (1 - x) : ℂ) * (Real.sqrt (-1 - x) : ℂ)) := by ring
      _ = (x : ℂ) - (Real.sqrt (x ^ 2 - 1) : ℂ) := by rw [Complex.I_mul_I, hmul]; ring
      _ = (-x + Real.sqrt (x ^ 2 - 1) : ℂ) * (-1) := by ring
  rw [harg, Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp)]

/-! ### Rectangle geometry & outward-rounded branch-cut tests (`ball-inv.ts:62-82, 306-316`) -/

/-- Exact lower bound on distance from rectangle `b` to real point `t + 0i` (`distDown`). -/
noncomputable def CBall.distToReal (b : CBall) (t : ℝ) : ℝ :=
  Real.sqrt ((max 0 (|b.re.v - t| - b.re.r)) ^ 2 + (max 0 (|b.im.v| - b.im.r)) ^ 2)

/-- Exact upper bound on distance from rectangle `b` to real point `t + 0i` (`distUp`). -/
noncomputable def CBall.maxDistToReal (b : CBall) (t : ℝ) : ℝ :=
  Real.sqrt ((|b.re.v - t| + b.re.r) ^ 2 + (|b.im.v| + b.im.r) ^ 2)

/-- Euclidean half-diagonal `√(rx^2 + ry^2)` (`deltaUp` in `ball-inv.ts:76-78`). -/
noncomputable def CBall.deltaDiag (b : CBall) : ℝ :=
  Real.sqrt (b.re.r ^ 2 + b.im.r ^ 2)

theorem CBall.distToReal_nonneg (b : CBall) (t : ℝ) : 0 ≤ b.distToReal t :=
  Real.sqrt_nonneg _

theorem CBall.deltaDiag_nonneg (b : CBall) : 0 ≤ b.deltaDiag :=
  Real.sqrt_nonneg _

theorem CBall.norm_sub_center_le_deltaDiag {b : CBall} {z : ℂ} (hz : b.Contains z) :
    ‖z - b.center‖ ≤ b.deltaDiag := by
  unfold CBall.deltaDiag
  rw [Complex.norm_def, Complex.normSq_apply]
  apply Real.sqrt_le_sqrt
  have h1 : (z - b.center).re * (z - b.center).re ≤ b.re.r ^ 2 := by
    have hre : |(z - b.center).re| ≤ b.re.r := hz.1
    rw [← sq, ← sq_abs (z - b.center).re]
    exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have h2 : (z - b.center).im * (z - b.center).im ≤ b.im.r ^ 2 := by
    have him : |(z - b.center).im| ≤ b.im.r := hz.2
    rw [← sq, ← sq_abs (z - b.center).im]
    exact pow_le_pow_left₀ (abs_nonneg _) him 2
  linarith

/-- Soundness of `distDown` (`ball-inv.ts:63-67`): `b.distToReal t ≤ ‖z - t‖` for all `z ∈ b`. -/
theorem CBall.distToReal_le_norm {b : CBall} {t : ℝ} {z : ℂ} (hz : b.Contains z) :
    b.distToReal t ≤ ‖z - (t : ℂ)‖ := by
  unfold CBall.distToReal
  rw [Complex.norm_def, Complex.normSq_apply]
  apply Real.sqrt_le_sqrt
  have hre : max 0 (|b.re.v - t| - b.re.r) ≤ |z.re - t| := by
    refine max_le (abs_nonneg _) ?_
    have htri : |b.re.v - t| ≤ |b.re.v - z.re| + |z.re - t| := by
      have : b.re.v - t = (b.re.v - z.re) + (z.re - t) := by ring
      rw [this]; exact abs_add_le _ _
    rw [abs_sub_comm b.re.v z.re] at htri
    have hz1 : |z.re - b.re.v| ≤ b.re.r := hz.1
    linarith
  have him : max 0 (|b.im.v| - b.im.r) ≤ |z.im| := by
    refine max_le (abs_nonneg _) ?_
    have htri : |b.im.v| ≤ |b.im.v - z.im| + |z.im| := by
      have : b.im.v = (b.im.v - z.im) + z.im := by ring
      conv_lhs => rw [this]
      exact abs_add_le _ _
    rw [abs_sub_comm b.im.v z.im] at htri
    have hz2 : |z.im - b.im.v| ≤ b.im.r := hz.2
    linarith
  have hre_sq : (max 0 (|b.re.v - t| - b.re.r)) ^ 2 ≤ (z - (t : ℂ)).re * (z - (t : ℂ)).re := by
    have hsub : (z - (t : ℂ)).re = z.re - t := by simp
    rw [hsub, ← sq, ← sq_abs (z.re - t)]
    exact pow_le_pow_left₀ (le_max_left _ _) hre 2
  have him_sq : (max 0 (|b.im.v| - b.im.r)) ^ 2 ≤ (z - (t : ℂ)).im * (z - (t : ℂ)).im := by
    have hsub : (z - (t : ℂ)).im = z.im := by simp
    rw [hsub, ← sq, ← sq_abs z.im]
    exact pow_le_pow_left₀ (le_max_left _ _) him 2
  linarith

/-- Directed-rounding soundness for `distDown` (`ball-inv.ts:63-67`). -/
theorem CBall.distDown_rounded_le {b : CBall} {t dx dy dHat : ℝ}
    (hdx0 : 0 ≤ dx) (hdx : dx ≤ max 0 (|b.re.v - t| - b.re.r))
    (hdy0 : 0 ≤ dy) (hdy : dy ≤ max 0 (|b.im.v| - b.im.r))
    (hd : dHat ≤ Real.sqrt (dx ^ 2 + dy ^ 2))
    {z : ℂ} (hz : b.Contains z) :
    dHat ≤ ‖z - (t : ℂ)‖ := by
  have hle : Real.sqrt (dx ^ 2 + dy ^ 2) ≤ b.distToReal t := by
    unfold CBall.distToReal
    apply Real.sqrt_le_sqrt
    exact add_le_add (pow_le_pow_left₀ hdx0 hdx 2) (pow_le_pow_left₀ hdy0 hdy 2)
  exact le_trans hd (le_trans hle (b.distToReal_le_norm hz))

/-- Soundness of `distUp` (`ball-inv.ts:70-74`): `‖z - t‖ ≤ b.maxDistToReal t` for all `z ∈ b`. -/
theorem CBall.norm_le_maxDistToReal {b : CBall} {t : ℝ} {z : ℂ} (hz : b.Contains z) :
    ‖z - (t : ℂ)‖ ≤ b.maxDistToReal t := by
  unfold CBall.maxDistToReal
  rw [Complex.norm_def, Complex.normSq_apply]
  apply Real.sqrt_le_sqrt
  have hre : |z.re - t| ≤ |b.re.v - t| + b.re.r := by
    have htri : |z.re - t| ≤ |z.re - b.re.v| + |b.re.v - t| := by
      have : z.re - t = (z.re - b.re.v) + (b.re.v - t) := by ring
      rw [this]; exact abs_add_le _ _
    have hz1 : |z.re - b.re.v| ≤ b.re.r := hz.1
    linarith
  have him : |z.im| ≤ |b.im.v| + b.im.r := by
    have htri : |z.im| ≤ |z.im - b.im.v| + |b.im.v| := by
      have : z.im = (z.im - b.im.v) + b.im.v := by ring
      conv_lhs => rw [this]
      exact abs_add_le _ _
    have hz2 : |z.im - b.im.v| ≤ b.im.r := hz.2
    linarith
  have hre_sq : (z - (t : ℂ)).re * (z - (t : ℂ)).re ≤ (|b.re.v - t| + b.re.r) ^ 2 := by
    have hsub : (z - (t : ℂ)).re = z.re - t := by simp
    rw [hsub, ← sq, ← sq_abs (z.re - t)]
    exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have him_sq : (z - (t : ℂ)).im * (z - (t : ℂ)).im ≤ (|b.im.v| + b.im.r) ^ 2 := by
    have hsub : (z - (t : ℂ)).im = z.im := by simp
    rw [hsub, ← sq, ← sq_abs z.im]
    exact pow_le_pow_left₀ (abs_nonneg _) him 2
  linarith

/-- Soundness of `touches` (`ball-inv.ts:80-82`). -/
theorem CBall.touchesReal_of_contains {b : CBall} {t : ℝ} (ht : b.Contains (t : ℂ)) :
    |b.re.v - t| ≤ b.re.r ∧ |b.im.v| ≤ b.im.r := by
  refine ⟨?_, ?_⟩
  · have h := ht.1
    dsimp [RBall.Contains] at h
    simpa [abs_sub_comm] using h
  · have h := ht.2
    dsimp [RBall.Contains] at h
    simpa using h

/-- Soundness of outward-rounded `meetsCut` for `asin`/`acos`/`atanh` (`ball-inv.ts:281, 306-315`,
    PR #160): with outward-rounded real endpoints `lo ≤ x0 - rx` (`DF`) and `x0 + rx ≤ hi` (`DC`),
    positive distances to `±1`, and `meetsCut = false`, every point in `b` is strictly off the cut
    `(-∞, -1] ∪ [1, ∞)`. -/
theorem CBall.not_onAsinCut_of_meetsCut_false {b : CBall} {lo hi : ℝ}
    (hlo : lo ≤ b.re.v - b.re.r) (hhi : b.re.v + b.re.r ≤ hi)
    (hdPos : 0 < b.distToReal 1) (hdNeg : 0 < b.distToReal (-1))
    (hnoCut : ¬ (|b.im.v| ≤ b.im.r ∧ (1 < hi ∨ lo < -1)))
    {z : ℂ} (hz : b.Contains z) :
    ¬ OnAsinCut z := by
  rintro ⟨him0, hre⟩
  have him_le : |b.im.v| ≤ b.im.r := by
    have h := hz.2
    dsimp [RBall.Contains] at h
    rw [him0, zero_sub, abs_neg] at h
    exact h
  have hre_bounds := abs_sub_le_iff.mp hz.1
  have hz_lo : lo ≤ z.re := by linarith
  have hz_hi : z.re ≤ hi := by linarith
  have hnot_out : ¬ (1 < hi ∨ lo < -1) := fun h => hnoCut ⟨him_le, h⟩
  push_neg at hnot_out
  rcases hre with hle_neg1 | hge_pos1
  · have hzm1 : z = (-1 : ℂ) := by
      apply Complex.ext
      · simp; linarith
      · simp [him0]
    have h0 := b.distToReal_le_norm (t := -1) hz
    rw [hzm1] at h0
    simp at h0
    linarith
  · have hz1 : z = (1 : ℂ) := by
      apply Complex.ext
      · simp; linarith
      · simp [him0]
    have h0 := b.distToReal_le_norm (t := 1) hz
    rw [hz1] at h0
    simp at h0
    linarith

/-- Soundness of outward-rounded `meetsCut` for `acosh` (`ball-inv.ts:281, 306-315`, PR #160):
    with outward-rounded lower endpoint `lo ≤ x0 - rx` (`DF`), positive distance to `+1`,
    and `meetsCut = false`, every point in `b` is strictly off the cut `(-∞, 1]`. -/
theorem CBall.not_onAcoshCut_of_meetsCut_false {b : CBall} {lo : ℝ}
    (hlo : lo ≤ b.re.v - b.re.r)
    (hdPos : 0 < b.distToReal 1)
    (hnoCut : ¬ (|b.im.v| ≤ b.im.r ∧ lo < 1))
    {z : ℂ} (hz : b.Contains z) :
    ¬ OnAcoshCut z := by
  rintro ⟨him0, hre⟩
  have him_le : |b.im.v| ≤ b.im.r := by
    have h := hz.2
    dsimp [RBall.Contains] at h
    rw [him0, zero_sub, abs_neg] at h
    exact h
  have hre_bounds := abs_sub_le_iff.mp hz.1
  have hz_lo : lo ≤ z.re := by linarith
  have hnot_lt : ¬ lo < 1 := fun h => hnoCut ⟨him_le, h⟩
  have hz1 : z = (1 : ℂ) := by
    apply Complex.ext
    · simp; linarith
    · simp [him0]
  have h0 := b.distToReal_le_norm (t := 1) hz
  rw [hz1] at h0
  simp at h0
  linarith

/-! ### Slit-plane membership & complex derivatives off the cuts -/

theorem one_sub_mem_slitPlane_of_not_onAsinCut {z : ℂ} (hz : ¬ OnAsinCut z) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    have : ¬ (z.re ≤ -1 ∨ 1 ≤ z.re) := fun h => hz ⟨him, h⟩
    push_neg at this
    simp; linarith
  · right; simp [him]

theorem one_add_mem_slitPlane_of_not_onAsinCut {z : ℂ} (hz : ¬ OnAsinCut z) :
    1 + z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    have : ¬ (z.re ≤ -1 ∨ 1 ≤ z.re) := fun h => hz ⟨him, h⟩
    push_neg at this
    simp; linarith
  · right; simp [him]

theorem sub_one_mem_slitPlane_of_not_onAcoshCut {z : ℂ} (hz : ¬ OnAcoshCut z) :
    z - 1 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    have : ¬ z.re ≤ 1 := fun h => hz ⟨him, h⟩
    simp; linarith
  · right; simp [him]

theorem add_one_mem_slitPlane_of_not_onAcoshCut {z : ℂ} (hz : ¬ OnAcoshCut z) :
    z + 1 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    have : ¬ z.re ≤ 1 := fun h => hz ⟨him, h⟩
    simp; linarith
  · right; simp [him]

/-- Off the cut `(-∞, -1] ∪ [1, ∞)`, the logarithm argument `i·z + √(1 - z)·√(1 + z)`
    of `invAsin` stays strictly in `Complex.slitPlane`. -/
theorem invAsin_arg_mem_slitPlane {z : ℂ} (hz : ¬ OnAsinCut z) :
    Complex.I * z + (1 - z) ^ ((1 : ℂ) / 2) * (1 + z) ^ ((1 : ℂ) / 2) ∈ Complex.slitPlane := by
  have hm_slit := one_sub_mem_slitPlane_of_not_onAsinCut hz
  have hp_slit := one_add_mem_slitPlane_of_not_onAsinCut hz
  have hm : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hm_slit
  have hp : 1 + z ≠ 0 := Complex.slitPlane_ne_zero hp_slit
  set s : ℂ := (1 - z) ^ ((1 : ℂ) / 2) * (1 + z) ^ ((1 : ℂ) / 2)
  have hs2 : s ^ 2 = 1 - z ^ 2 := by
    simp only [s, mul_pow, cpow_half_sq' hm, cpow_half_sq' hp]; ring
  set w : ℂ := Complex.I * z + s
  have hw_prod : w * (s - Complex.I * z) = 1 := by
    simp only [w]; linear_combination hs2 - z ^ 2 * Complex.I_mul_I
  have hw_ne : w ≠ 0 := fun h0 => zero_ne_one (by rw [h0, zero_mul] at hw_prod; exact hw_prod)
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨hw_re_le, hw_im_zero⟩
  have hw_re_neg : w.re < 0 := by
    refine lt_of_le_of_ne hw_re_le fun h0 => hw_ne (Complex.ext (by simp [h0]) (by simp [hw_im_zero]))
  set r : ℝ := -w.re
  have hr_pos : 0 < r := by linarith
  have hw_eq : w = (-r : ℂ) := Complex.ext (by simp [r]) (by simp [hw_im_zero])
  have hwinv : s - Complex.I * z = (-(r⁻¹) : ℂ) := by
    have h := eq_inv_of_mul_eq_one_right hw_prod
    rw [hw_eq] at h
    simpa [inv_neg] using h
  have h2s : 2 * s = -((r + r⁻¹ : ℝ) : ℂ) := by
    have : 2 * s = w + (s - Complex.I * z) := by simp only [w]; ring
    rw [this, hw_eq, hwinv]; push_cast; ring
  have h2iz : 2 * (Complex.I * z) = ((r⁻¹ - r : ℝ) : ℂ) := by
    have : 2 * (Complex.I * z) = w - (s - Complex.I * z) := by simp only [w]; ring
    rw [this, hw_eq, hwinv]; push_cast; ring
  have hz_re : z.re = 0 := by
    have hre_eq := congrArg Complex.im h2iz
    simp at hre_eq
    linarith
  have hconj : 1 - z = starRingEnd ℂ (1 + z) := by
    apply Complex.ext <;> simp [hz_re]
  have hcpow_conj : (1 - z) ^ ((1 : ℂ) / 2) = starRingEnd ℂ ((1 + z) ^ ((1 : ℂ) / 2)) := by
    rw [hconj]
    have h := Complex.cpow_conj (1 + z) ((1 : ℂ) / 2) (by
      intro harg
      have hnr : isNegReal (1 + z) := Complex.arg_eq_pi_iff.mp harg
      rcases (Complex.mem_slitPlane_iff.mp hp_slit) with hre | him
      · linarith [hnr.1]
      · exact him hnr.2)
    have h' := congrArg (starRingEnd ℂ) h
    simpa [map_ofNat] using h'.symm
  have hs_re_nonneg : 0 ≤ s.re := by
    simp only [s, hcpow_conj]
    have hmul := Complex.conj_mul' ((1 + z) ^ ((1 : ℂ) / 2))
    rw [hmul, ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  have hs_re_neg : s.re < 0 := by
    have h := congrArg Complex.re h2s
    simp at h
    have hr_inv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
    linarith
  linarith

/-- Off the cut `(-∞, 1]`, the logarithm argument `z + √(z - 1)·√(z + 1)`
    of `invAcosh` stays strictly in `Complex.slitPlane`. -/
theorem invAcosh_arg_mem_slitPlane {z : ℂ} (hz : ¬ OnAcoshCut z) :
    z + (z - 1) ^ ((1 : ℂ) / 2) * (z + 1) ^ ((1 : ℂ) / 2) ∈ Complex.slitPlane := by
  have hm_slit := sub_one_mem_slitPlane_of_not_onAcoshCut hz
  have hp_slit := add_one_mem_slitPlane_of_not_onAcoshCut hz
  have hm : z - 1 ≠ 0 := Complex.slitPlane_ne_zero hm_slit
  have hp : z + 1 ≠ 0 := Complex.slitPlane_ne_zero hp_slit
  set s : ℂ := (z - 1) ^ ((1 : ℂ) / 2) * (z + 1) ^ ((1 : ℂ) / 2)
  have hs2 : s ^ 2 = z ^ 2 - 1 := by
    simp only [s, mul_pow, cpow_half_sq' hm, cpow_half_sq' hp]; ring
  set w : ℂ := z + s
  have hw_prod : w * (z - s) = 1 := by
    simp only [w]; linear_combination -hs2
  have hw_ne : w ≠ 0 := fun h0 => zero_ne_one (by rw [h0, zero_mul] at hw_prod; exact hw_prod)
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨hw_re_le, hw_im_zero⟩
  have hw_re_neg : w.re < 0 :=
    lt_of_le_of_ne hw_re_le fun h0 => hw_ne (Complex.ext (by simp [h0]) (by simp [hw_im_zero]))
  set r : ℝ := -w.re
  have hr_pos : 0 < r := by linarith
  have hw_eq : w = (-r : ℂ) := Complex.ext (by simp [r]) (by simp [hw_im_zero])
  have hwinv : z - s = (-(r⁻¹) : ℂ) := by
    have h := eq_inv_of_mul_eq_one_right hw_prod
    rw [hw_eq] at h
    simpa [inv_neg] using h
  have h2z : 2 * z = -((r + r⁻¹ : ℝ) : ℂ) := by
    have : 2 * z = w + (z - s) := by simp only [w]; ring
    rw [this, hw_eq, hwinv]; push_cast; ring
  have hz_im : z.im = 0 := by
    have h := congrArg Complex.im h2z
    simp at h; linarith
  have hz_re : z.re ≤ 1 := by
    have h := congrArg Complex.re h2z
    simp at h
    have hr_inv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
    linarith
  exact hz ⟨hz_im, hz_re⟩

private theorem hasDerivAt_cpow_half {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (fun u : ℂ => u ^ ((1 : ℂ) / 2)) ((2 * w ^ ((1 : ℂ) / 2))⁻¹) w := by
  have hne : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hlog := (Complex.hasDerivAt_log hw).mul_const ((1 : ℂ) / 2)
  have hexp := hlog.cexp
  have heq : (fun u : ℂ => u ^ ((1 : ℂ) / 2)) =ᶠ[nhds w]
      (fun u : ℂ => Complex.exp (Complex.log u * ((1 : ℂ) / 2))) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hw] with u hu
    exact Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hu) _
  have hd := hexp.congr_of_eventuallyEq heq
  convert hd using 1
  rw [← Complex.cpow_def_of_ne_zero hne]
  have hw2 : (w ^ ((1 : ℂ) / 2)) ^ 2 = w := cpow_half_sq' hne
  have hpow_ne : w ^ ((1 : ℂ) / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _
  field_simp [hne, hpow_ne]
  linear_combination -hw2

/-- Complex derivative of `invAsin` off `(-∞, -1] ∪ [1, ∞)`. -/
theorem hasDerivAt_invAsin {z : ℂ} (hz : ¬ OnAsinCut z) :
    HasDerivAt invAsin (((1 - z) ^ ((1 : ℂ) / 2) * (1 + z) ^ ((1 : ℂ) / 2))⁻¹) z := by
  have hm_slit := one_sub_mem_slitPlane_of_not_onAsinCut hz
  have hp_slit := one_add_mem_slitPlane_of_not_onAsinCut hz
  have hw_slit := invAsin_arg_mem_slitPlane hz
  have hm : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hm_slit
  have hp : 1 + z ≠ 0 := Complex.slitPlane_ne_zero hp_slit
  have hw : Complex.I * z + (1 - z) ^ ((1 : ℂ) / 2) * (1 + z) ^ ((1 : ℂ) / 2) ≠ 0 :=
    Complex.slitPlane_ne_zero hw_slit
  set a : ℂ := (1 - z) ^ ((1 : ℂ) / 2)
  set b : ℂ := (1 + z) ^ ((1 : ℂ) / 2)
  have ha_ne : a ≠ 0 := by
    dsimp only [a]; rw [Complex.cpow_def_of_ne_zero hm]; exact Complex.exp_ne_zero _
  have hb_ne : b ≠ 0 := by
    dsimp only [b]; rw [Complex.cpow_def_of_ne_zero hp]; exact Complex.exp_ne_zero _
  have ha2 : a ^ 2 = 1 - z := cpow_half_sq' hm
  have hb2 : b ^ 2 = 1 + z := cpow_half_sq' hp
  have hd_sub : HasDerivAt (fun u : ℂ => 1 - u) (-1) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)
  have hd_add : HasDerivAt (fun u : ℂ => 1 + u) 1 z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).add (hasDerivAt_id z)
  have hd_a : HasDerivAt (fun u : ℂ => (1 - u) ^ ((1 : ℂ) / 2)) ((2 * a)⁻¹ * (-1)) z :=
    (hasDerivAt_cpow_half hm_slit).comp z hd_sub
  have hd_b : HasDerivAt (fun u : ℂ => (1 + u) ^ ((1 : ℂ) / 2)) ((2 * b)⁻¹ * 1) z :=
    (hasDerivAt_cpow_half hp_slit).comp z hd_add
  have hd_s : HasDerivAt (fun u : ℂ => (1 - u) ^ ((1 : ℂ) / 2) * (1 + u) ^ ((1 : ℂ) / 2))
      ((2 * a)⁻¹ * (-1) * b + a * ((2 * b)⁻¹ * 1)) z := hd_a.mul hd_b
  have hd_iz : HasDerivAt (fun u : ℂ => Complex.I * u) Complex.I z := by
    simpa using (hasDerivAt_id z).const_mul Complex.I
  have hd_w := hd_iz.add hd_s
  have hd_log := (Complex.hasDerivAt_log hw_slit).comp z hd_w
  have hd_all := hd_log.const_mul (-Complex.I)
  convert hd_all using 1
  have hs_deriv : (2 * a)⁻¹ * (-1) * b + a * ((2 * b)⁻¹ * 1) = -z / (a * b) := by
    field_simp [ha_ne, hb_ne]
    linear_combination ha2 - hb2
  rw [hs_deriv]
  field_simp [ha_ne, hb_ne, hw]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Complex derivative of `invAcos` off `(-∞, -1] ∪ [1, ∞)`. -/
theorem hasDerivAt_invAcos {z : ℂ} (hz : ¬ OnAsinCut z) :
    HasDerivAt invAcos (-((1 - z) ^ ((1 : ℂ) / 2) * (1 + z) ^ ((1 : ℂ) / 2))⁻¹) z := by
  have h := (hasDerivAt_const z (Real.pi / 2 : ℂ)).sub (hasDerivAt_invAsin hz)
  simpa [invAcos] using h

/-- Complex derivative of `invAcosh` off `(-∞, 1]`. -/
theorem hasDerivAt_invAcosh {z : ℂ} (hz : ¬ OnAcoshCut z) :
    HasDerivAt invAcosh (((z - 1) ^ ((1 : ℂ) / 2) * (z + 1) ^ ((1 : ℂ) / 2))⁻¹) z := by
  have hm_slit := sub_one_mem_slitPlane_of_not_onAcoshCut hz
  have hp_slit := add_one_mem_slitPlane_of_not_onAcoshCut hz
  have hw_slit := invAcosh_arg_mem_slitPlane hz
  have hm : z - 1 ≠ 0 := Complex.slitPlane_ne_zero hm_slit
  have hp : z + 1 ≠ 0 := Complex.slitPlane_ne_zero hp_slit
  have hw : z + (z - 1) ^ ((1 : ℂ) / 2) * (z + 1) ^ ((1 : ℂ) / 2) ≠ 0 :=
    Complex.slitPlane_ne_zero hw_slit
  set a : ℂ := (z - 1) ^ ((1 : ℂ) / 2)
  set b : ℂ := (z + 1) ^ ((1 : ℂ) / 2)
  have ha_ne : a ≠ 0 := by
    dsimp only [a]; rw [Complex.cpow_def_of_ne_zero hm]; exact Complex.exp_ne_zero _
  have hb_ne : b ≠ 0 := by
    dsimp only [b]; rw [Complex.cpow_def_of_ne_zero hp]; exact Complex.exp_ne_zero _
  have ha2 : a ^ 2 = z - 1 := cpow_half_sq' hm
  have hb2 : b ^ 2 = z + 1 := cpow_half_sq' hp
  have hd_sub : HasDerivAt (fun u : ℂ => u - 1) 1 z := by
    simpa using (hasDerivAt_id z).sub_const (1 : ℂ)
  have hd_add : HasDerivAt (fun u : ℂ => u + 1) 1 z := by
    simpa using (hasDerivAt_id z).add_const (1 : ℂ)
  have hd_a := (hasDerivAt_cpow_half hm_slit).comp z hd_sub
  have hd_b := (hasDerivAt_cpow_half hp_slit).comp z hd_add
  have hd_w := (hasDerivAt_id z).add (hd_a.mul hd_b)
  have hd_all := (Complex.hasDerivAt_log hw_slit).comp z hd_w
  convert hd_all using 1
  have hs_deriv : (2 * a)⁻¹ * 1 * b + a * ((2 * b)⁻¹ * 1) = z / (a * b) := by
    field_simp [ha_ne, hb_ne]
    linear_combination ha2 + hb2
  change (a * b)⁻¹ = (z + a * b)⁻¹ * (1 + ((2 * a)⁻¹ * 1 * b + a * ((2 * b)⁻¹ * 1)))
  rw [hs_deriv]
  field_simp [ha_ne, hb_ne, hw]
  ring

/-- Complex derivative of `invAtanh` off `(-∞, -1] ∪ [1, ∞)`. -/
theorem hasDerivAt_invAtanh {z : ℂ} (hz : ¬ OnAsinCut z) :
    HasDerivAt invAtanh ((1 - z ^ 2)⁻¹) z := by
  have hm_slit := one_sub_mem_slitPlane_of_not_onAsinCut hz
  have hp_slit := one_add_mem_slitPlane_of_not_onAsinCut hz
  have hm : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hm_slit
  have hp : 1 + z ≠ 0 := Complex.slitPlane_ne_zero hp_slit
  have h1z2 : 1 - z ^ 2 ≠ 0 := by
    rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
    exact mul_ne_zero hm hp
  have hd_p : HasDerivAt (fun u : ℂ => Complex.log (1 + u)) ((1 + z)⁻¹ * 1) z :=
    (Complex.hasDerivAt_log hp_slit).comp z (by simpa using (hasDerivAt_const z (1 : ℂ)).add (hasDerivAt_id z))
  have hd_m : HasDerivAt (fun u : ℂ => Complex.log (1 - u)) ((1 - z)⁻¹ * (-1)) z :=
    (Complex.hasDerivAt_log hm_slit).comp z (by simpa using (hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z))
  have hd_all := (hd_p.sub hd_m).div_const (2 : ℂ)
  convert hd_all using 1
  field_simp [hm, hp, h1z2]
  ring

private theorem norm_cpow_half (w : ℂ) : ‖w ^ ((1 : ℂ) / 2)‖ = Real.sqrt ‖w‖ := by
  by_cases h0 : w = 0
  · subst h0; simp
  · rw [Complex.cpow_def_of_ne_zero h0, Complex.norm_exp]
    have hre : (Complex.log w * ((1 : ℂ) / 2)).re = Real.log ‖w‖ / 2 := by
      simp [Complex.log_re, div_eq_mul_inv]
    rw [hre, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (norm_pos_iff.mpr h0)]
    congr 1; ring

theorem norm_inv_sqrt_one_sub_sq (z : ℂ) :
    ‖((1 - z) ^ ((1 : ℂ) / 2) * (1 + z) ^ ((1 : ℂ) / 2))⁻¹‖ =
      (Real.sqrt (‖z - 1‖ * ‖z + 1‖))⁻¹ := by
  rw [norm_inv, norm_mul, norm_cpow_half, norm_cpow_half, ← Real.sqrt_mul (norm_nonneg _),
    norm_sub_rev 1 z, add_comm (1 : ℂ) z]

theorem norm_inv_sqrt_sq_sub_one (z : ℂ) :
    ‖((z - 1) ^ ((1 : ℂ) / 2) * (z + 1) ^ ((1 : ℂ) / 2))⁻¹‖ =
      (Real.sqrt (‖z - 1‖ * ‖z + 1‖))⁻¹ := by
  rw [norm_inv, norm_mul, norm_cpow_half, norm_cpow_half, ← Real.sqrt_mul (norm_nonneg _)]

theorem norm_inv_one_sub_sq (z : ℂ) :
    ‖(1 - z ^ 2)⁻¹‖ = (‖z - 1‖ * ‖z + 1‖)⁻¹ := by
  rw [norm_inv, show 1 - z ^ 2 = (1 - z) * (1 + z) by ring, norm_mul,
    norm_sub_rev 1 z, add_comm (1 : ℂ) z]

/-! ### Off-cut Lipschitz ball soundness (`ball-inv.ts:279-304`) -/

/-- Generic complex-ball MVT soundness along the segment `[b.center, z]`:
    if `f` is complex-differentiable with `‖f'(w)‖ ≤ M` at every point `w ∈ b`,
    then `‖f z - f b.center‖ ≤ b.deltaDiag * M`. -/
theorem CBall.norm_sub_center_le_of_deriv_le {b : CBall} {f f' : ℂ → ℂ} {M : ℝ}
    (_hM : 0 ≤ M)
    (hderiv : ∀ w, b.Contains w → HasDerivAt f (f' w) w)
    (hbound : ∀ w, b.Contains w → ‖f' w‖ ≤ M)
    {z : ℂ} (hz : b.Contains z) :
    ‖f z - f b.center‖ ≤ b.deltaDiag * M := by
  let γ : ℝ → ℂ := fun t => b.center + (t : ℂ) * (z - b.center)
  let g : ℝ → ℂ := fun t => f (γ t)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, b.Contains (γ t) :=
    fun t ht => b.segment_subset hz ht.1 ht.2
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (f' (γ t) * (z - b.center)) t := by
    intro t ht
    have h1 : HasDerivAt γ (z - b.center) t := by
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * (z - b.center)) (z - b.center) t := by
        simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - b.center)
      simpa [γ] using hlin.const_add b.center
    exact (hderiv (γ t) (hγ_mem t ht)).comp t h1
  have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖f' (γ t) * (z - b.center)‖ ≤ b.deltaDiag * M := by
    intro t ht
    rw [norm_mul, mul_comm]
    exact mul_le_mul (CBall.norm_sub_center_le_deltaDiag hz)
      (hbound (γ t) (hγ_mem t ⟨ht.1, ht.2.le⟩)) (norm_nonneg _) b.deltaDiag_nonneg
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := (0 : ℝ)) (b := 1)
    (C := b.deltaDiag * M)
    (fun t ht => (hg_deriv t ht).hasDerivWithinAt)
    hbd 1 ⟨zero_le_one, le_rfl⟩
  simpa [g, γ] using hmvt

/-- Off-cut Lipschitz ball soundness for `invAsin` (`ball-inv.ts:279-304`). -/
theorem CBall.invAsin_offCut_sound {b : CBall} {dPos dNeg M : ℝ}
    (hoff : ∀ w, b.Contains w → ¬ OnAsinCut w)
    (hdPos_pos : 0 < dPos) (hdPos_le : dPos ≤ b.distToReal 1)
    (hdNeg_pos : 0 < dNeg) (hdNeg_le : dNeg ≤ b.distToReal (-1))
    (hM : (Real.sqrt (dPos * dNeg))⁻¹ ≤ M)
    {z : ℂ} (hz : b.Contains z)
    {vre erre rre vim erim rim : ℝ}
    (hre_err : |vre - (invAsin b.center).re| ≤ erre)
    (him_err : |vim - (invAsin b.center).im| ≤ erim)
    (hre_r : b.deltaDiag * M + erre ≤ rre)
    (him_r : b.deltaDiag * M + erim ≤ rim) :
    let hM0 : 0 ≤ M := le_trans (by positivity) hM
    let hrre : 0 ≤ rre :=
      le_trans (add_nonneg (mul_nonneg b.deltaDiag_nonneg hM0) (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim :=
      le_trans (add_nonneg (mul_nonneg b.deltaDiag_nonneg hM0) (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (invAsin z) := by
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  have hnorm : ‖invAsin z - invAsin b.center‖ ≤ b.deltaDiag * M := by
    refine b.norm_sub_center_le_of_deriv_le hM0 (fun w hw => hasDerivAt_invAsin (hoff w hw)) ?_ hz
    intro w hw
    rw [norm_inv_sqrt_one_sub_sq]
    have h1 : dPos ≤ ‖w - (1 : ℂ)‖ := le_trans hdPos_le (by simpa using b.distToReal_le_norm (t := 1) hw)
    have h2 : dNeg ≤ ‖w + (1 : ℂ)‖ := by
      have := le_trans hdNeg_le (b.distToReal_le_norm (t := -1) hw)
      simpa [sub_neg_eq_add] using this
    have hprod : dPos * dNeg ≤ ‖w - 1‖ * ‖w + 1‖ :=
      mul_le_mul h1 h2 hdNeg_pos.le (le_trans hdPos_pos.le h1)
    exact le_trans (inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hdPos_pos hdNeg_pos))
      (Real.sqrt_le_sqrt hprod)) hM
  constructor
  · refine RBall.ofRounded (vExact := (invAsin b.center).re)
      (rExact := b.deltaDiag * M) ?_ hre_err hre_r
    have : |(invAsin z).re - (invAsin b.center).re| = |(invAsin z - invAsin b.center).re| := rfl
    rw [this]; exact le_trans (Complex.abs_re_le_norm _) hnorm
  · refine RBall.ofRounded (vExact := (invAsin b.center).im)
      (rExact := b.deltaDiag * M) ?_ him_err him_r
    have : |(invAsin z).im - (invAsin b.center).im| = |(invAsin z - invAsin b.center).im| := rfl
    rw [this]; exact le_trans (Complex.abs_im_le_norm _) hnorm

/-- Off-cut Lipschitz ball soundness for `invAcos` (`ball-inv.ts:279-304`). -/
theorem CBall.invAcos_offCut_sound {b : CBall} {dPos dNeg M : ℝ}
    (hoff : ∀ w, b.Contains w → ¬ OnAsinCut w)
    (hdPos_pos : 0 < dPos) (hdPos_le : dPos ≤ b.distToReal 1)
    (hdNeg_pos : 0 < dNeg) (hdNeg_le : dNeg ≤ b.distToReal (-1))
    (hM : (Real.sqrt (dPos * dNeg))⁻¹ ≤ M)
    {z : ℂ} (hz : b.Contains z)
    {vre erre rre vim erim rim : ℝ}
    (hre_err : |vre - (invAcos b.center).re| ≤ erre)
    (him_err : |vim - (invAcos b.center).im| ≤ erim)
    (hre_r : b.deltaDiag * M + erre ≤ rre)
    (him_r : b.deltaDiag * M + erim ≤ rim) :
    let hM0 : 0 ≤ M := le_trans (by positivity) hM
    let hrre : 0 ≤ rre :=
      le_trans (add_nonneg (mul_nonneg b.deltaDiag_nonneg hM0) (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim :=
      le_trans (add_nonneg (mul_nonneg b.deltaDiag_nonneg hM0) (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (invAcos z) := by
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  have hnorm : ‖invAcos z - invAcos b.center‖ ≤ b.deltaDiag * M := by
    refine b.norm_sub_center_le_of_deriv_le hM0 (fun w hw => hasDerivAt_invAcos (hoff w hw)) ?_ hz
    intro w hw
    rw [norm_neg, norm_inv_sqrt_one_sub_sq]
    have h1 : dPos ≤ ‖w - (1 : ℂ)‖ := le_trans hdPos_le (by simpa using b.distToReal_le_norm (t := 1) hw)
    have h2 : dNeg ≤ ‖w + (1 : ℂ)‖ := by
      have := le_trans hdNeg_le (b.distToReal_le_norm (t := -1) hw)
      simpa [sub_neg_eq_add] using this
    have hprod : dPos * dNeg ≤ ‖w - 1‖ * ‖w + 1‖ :=
      mul_le_mul h1 h2 hdNeg_pos.le (le_trans hdPos_pos.le h1)
    exact le_trans (inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hdPos_pos hdNeg_pos))
      (Real.sqrt_le_sqrt hprod)) hM
  constructor
  · refine RBall.ofRounded (vExact := (invAcos b.center).re)
      (rExact := b.deltaDiag * M) ?_ hre_err hre_r
    have : |(invAcos z).re - (invAcos b.center).re| = |(invAcos z - invAcos b.center).re| := rfl
    rw [this]; exact le_trans (Complex.abs_re_le_norm _) hnorm
  · refine RBall.ofRounded (vExact := (invAcos b.center).im)
      (rExact := b.deltaDiag * M) ?_ him_err him_r
    have : |(invAcos z).im - (invAcos b.center).im| = |(invAcos z - invAcos b.center).im| := rfl
    rw [this]; exact le_trans (Complex.abs_im_le_norm _) hnorm

/-- Off-cut Lipschitz ball soundness for `invAcosh` (`ball-inv.ts:279-304`). -/
theorem CBall.invAcosh_offCut_sound {b : CBall} {dPos dNeg M : ℝ}
    (hoff : ∀ w, b.Contains w → ¬ OnAcoshCut w)
    (hdPos_pos : 0 < dPos) (hdPos_le : dPos ≤ b.distToReal 1)
    (hdNeg_pos : 0 < dNeg) (hdNeg_le : dNeg ≤ b.distToReal (-1))
    (hM : (Real.sqrt (dPos * dNeg))⁻¹ ≤ M)
    {z : ℂ} (hz : b.Contains z)
    {vre erre rre vim erim rim : ℝ}
    (hre_err : |vre - (invAcosh b.center).re| ≤ erre)
    (him_err : |vim - (invAcosh b.center).im| ≤ erim)
    (hre_r : b.deltaDiag * M + erre ≤ rre)
    (him_r : b.deltaDiag * M + erim ≤ rim) :
    let hM0 : 0 ≤ M := le_trans (by positivity) hM
    let hrre : 0 ≤ rre :=
      le_trans (add_nonneg (mul_nonneg b.deltaDiag_nonneg hM0) (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim :=
      le_trans (add_nonneg (mul_nonneg b.deltaDiag_nonneg hM0) (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (invAcosh z) := by
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  have hnorm : ‖invAcosh z - invAcosh b.center‖ ≤ b.deltaDiag * M := by
    refine b.norm_sub_center_le_of_deriv_le hM0 (fun w hw => hasDerivAt_invAcosh (hoff w hw)) ?_ hz
    intro w hw
    rw [norm_inv_sqrt_sq_sub_one]
    have h1 : dPos ≤ ‖w - (1 : ℂ)‖ := le_trans hdPos_le (by simpa using b.distToReal_le_norm (t := 1) hw)
    have h2 : dNeg ≤ ‖w + (1 : ℂ)‖ := by
      have := le_trans hdNeg_le (b.distToReal_le_norm (t := -1) hw)
      simpa [sub_neg_eq_add] using this
    have hprod : dPos * dNeg ≤ ‖w - 1‖ * ‖w + 1‖ :=
      mul_le_mul h1 h2 hdNeg_pos.le (le_trans hdPos_pos.le h1)
    exact le_trans (inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hdPos_pos hdNeg_pos))
      (Real.sqrt_le_sqrt hprod)) hM
  constructor
  · refine RBall.ofRounded (vExact := (invAcosh b.center).re)
      (rExact := b.deltaDiag * M) ?_ hre_err hre_r
    have : |(invAcosh z).re - (invAcosh b.center).re| = |(invAcosh z - invAcosh b.center).re| := rfl
    rw [this]; exact le_trans (Complex.abs_re_le_norm _) hnorm
  · refine RBall.ofRounded (vExact := (invAcosh b.center).im)
      (rExact := b.deltaDiag * M) ?_ him_err him_r
    have : |(invAcosh z).im - (invAcosh b.center).im| = |(invAcosh z - invAcosh b.center).im| := rfl
    rw [this]; exact le_trans (Complex.abs_im_le_norm _) hnorm

/-- Off-cut Lipschitz ball soundness for `invAtanh` (`ball-inv.ts:279-304`, `M = (dPos * dNeg)⁻¹`). -/
theorem CBall.invAtanh_offCut_sound {b : CBall} {dPos dNeg M : ℝ}
    (hoff : ∀ w, b.Contains w → ¬ OnAsinCut w)
    (hdPos_pos : 0 < dPos) (hdPos_le : dPos ≤ b.distToReal 1)
    (hdNeg_pos : 0 < dNeg) (hdNeg_le : dNeg ≤ b.distToReal (-1))
    (hM : (dPos * dNeg)⁻¹ ≤ M)
    {z : ℂ} (hz : b.Contains z)
    {vre erre rre vim erim rim : ℝ}
    (hre_err : |vre - (invAtanh b.center).re| ≤ erre)
    (him_err : |vim - (invAtanh b.center).im| ≤ erim)
    (hre_r : b.deltaDiag * M + erre ≤ rre)
    (him_r : b.deltaDiag * M + erim ≤ rim) :
    let hM0 : 0 ≤ M := le_trans (by positivity) hM
    let hrre : 0 ≤ rre :=
      le_trans (add_nonneg (mul_nonneg b.deltaDiag_nonneg hM0) (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim :=
      le_trans (add_nonneg (mul_nonneg b.deltaDiag_nonneg hM0) (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (invAtanh z) := by
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  have hnorm : ‖invAtanh z - invAtanh b.center‖ ≤ b.deltaDiag * M := by
    refine b.norm_sub_center_le_of_deriv_le hM0 (fun w hw => hasDerivAt_invAtanh (hoff w hw)) ?_ hz
    intro w hw
    rw [norm_inv_one_sub_sq]
    have h1 : dPos ≤ ‖w - (1 : ℂ)‖ := le_trans hdPos_le (by simpa using b.distToReal_le_norm (t := 1) hw)
    have h2 : dNeg ≤ ‖w + (1 : ℂ)‖ := by
      have := le_trans hdNeg_le (b.distToReal_le_norm (t := -1) hw)
      simpa [sub_neg_eq_add] using this
    have hprod : dPos * dNeg ≤ ‖w - 1‖ * ‖w + 1‖ :=
      mul_le_mul h1 h2 hdNeg_pos.le (le_trans hdPos_pos.le h1)
    exact le_trans (inv_anti₀ (mul_pos hdPos_pos hdNeg_pos) hprod) hM
  constructor
  · refine RBall.ofRounded (vExact := (invAtanh b.center).re)
      (rExact := b.deltaDiag * M) ?_ hre_err hre_r
    have : |(invAtanh z).re - (invAtanh b.center).re| = |(invAtanh z - invAtanh b.center).re| := rfl
    rw [this]; exact le_trans (Complex.abs_re_le_norm _) hnorm
  · refine RBall.ofRounded (vExact := (invAtanh b.center).im)
      (rExact := b.deltaDiag * M) ?_ him_err him_r
    have : |(invAtanh z).im - (invAtanh b.center).im| = |(invAtanh z - invAtanh b.center).im| := rfl
    rw [this]; exact le_trans (Complex.abs_im_le_norm _) hnorm

/-! ### On-cut real-axis Lipschitz bounds & cut-straddling two-candidate soundness -/

/-- Derivative of `acoshReal x = log (x + √(x^2 - 1))` for `x > 1`. -/
private theorem hasDerivAt_acoshReal {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => Real.log (t + Real.sqrt (t ^ 2 - 1)))
      ((Real.sqrt (x ^ 2 - 1))⁻¹) x := by
  have hx2 : 0 < x ^ 2 - 1 := by nlinarith
  have hs_pos : 0 < Real.sqrt (x ^ 2 - 1) := Real.sqrt_pos.mpr hx2
  have hsum_pos : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith
  have hinner : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).sub_const (1 : ℝ))
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 - 1))
      (2 * x / (2 * Real.sqrt (x ^ 2 - 1))) x :=
    hinner.sqrt hx2.ne'
  have hsum := (hasDerivAt_id x).add hsqrt
  have hlog := hsum.log hsum_pos.ne'
  convert hlog using 1
  dsimp only [Pi.add_apply, id_eq]
  field_simp [hs_pos.ne', hsum_pos.ne']
  ring

/-- Real-axis cut Lipschitz bound for `acoshReal` (`ball-inv.ts:254-263, 324-351`):
    for `1 < lo ≤ x, x₀`, `|acoshReal x - acoshReal x₀| ≤ |x - x₀| / √((lo - 1)(lo + 1))`. -/
theorem acoshReal_lip {lo x x₀ : ℝ} (hlo : 1 < lo) (hx : lo ≤ x) (hx₀ : lo ≤ x₀) :
    |Real.log (x + Real.sqrt (x ^ 2 - 1)) - Real.log (x₀ + Real.sqrt (x₀ ^ 2 - 1))| ≤
      |x - x₀| / Real.sqrt ((lo - 1) * (lo + 1)) := by
  wlog hle : x₀ ≤ x generalizing x x₀
  · rw [abs_sub_comm, abs_sub_comm x x₀]
    exact this hx₀ hx (le_of_not_ge hle)
  have hlo2 : 0 < (lo - 1) * (lo + 1) := by nlinarith
  have hsq_pos : 0 < Real.sqrt ((lo - 1) * (lo + 1)) := Real.sqrt_pos.mpr hlo2
  have hderiv : ∀ t ∈ Set.Icc x₀ x,
      HasDerivAt (fun u : ℝ => Real.log (u + Real.sqrt (u ^ 2 - 1)))
        ((Real.sqrt (t ^ 2 - 1))⁻¹) t :=
    fun t ht => hasDerivAt_acoshReal (lt_of_lt_of_le hlo (le_trans hx₀ ht.1))
  have hbd : ∀ t ∈ Set.Ico x₀ x,
      ‖(Real.sqrt (t ^ 2 - 1))⁻¹‖ ≤ (Real.sqrt ((lo - 1) * (lo + 1)))⁻¹ := by
    intro t ht
    have ht_ge : lo ≤ t := le_trans hx₀ ht.1
    have ht2 : (lo - 1) * (lo + 1) ≤ t ^ 2 - 1 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le hlo2 ht2)))]
    exact inv_anti₀ hsq_pos (Real.sqrt_le_sqrt ht2)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u : ℝ => Real.log (u + Real.sqrt (u ^ 2 - 1))) (a := x₀) (b := x)
    (C := (Real.sqrt ((lo - 1) * (lo + 1)))⁻¹)
    (fun t ht => (hderiv t ht).hasDerivWithinAt)
    hbd x ⟨hle, le_rfl⟩
  rw [Real.norm_eq_abs] at hmvt
  rw [abs_of_nonneg (sub_nonneg.mpr hle), div_eq_mul_inv, mul_comm]
  exact hmvt

/-- Real-axis cut Lipschitz bound for `arccos` on `[lo, hi] ⊂ (-1, 1)` (`ball-inv.ts:342-345`). -/
theorem acosReal_lip {lo hi x x₀ : ℝ}
    (hlo : -1 < lo) (hhi : hi < 1)
    (hx1 : lo ≤ x) (hx2 : x ≤ hi) (hx₀1 : lo ≤ x₀) (hx₀2 : x₀ ≤ hi) :
    |Real.arccos x - Real.arccos x₀| ≤
      |x - x₀| / Real.sqrt ((1 - hi) * (1 + lo)) := by
  wlog hle : x₀ ≤ x generalizing x x₀
  · rw [abs_sub_comm, abs_sub_comm x x₀]
    exact this hx₀1 hx₀2 hx1 hx2 (le_of_not_ge hle)
  have hprod_pos : 0 < (1 - hi) * (1 + lo) := by nlinarith
  have hsq_pos : 0 < Real.sqrt ((1 - hi) * (1 + lo)) := Real.sqrt_pos.mpr hprod_pos
  have hderiv : ∀ t ∈ Set.Icc x₀ x,
      HasDerivAt Real.arccos (-(Real.sqrt (1 - t ^ 2))⁻¹) t := by
    intro t ht
    have ht_gt : -1 < t := lt_of_lt_of_le hlo (le_trans hx₀1 ht.1)
    have ht_lt : t < 1 := lt_of_le_of_lt (le_trans ht.2 hx2) hhi
    simpa [one_div] using Real.hasDerivAt_arccos ht_gt.ne' ht_lt.ne
  have hbd : ∀ t ∈ Set.Ico x₀ x,
      ‖-(Real.sqrt (1 - t ^ 2))⁻¹‖ ≤ (Real.sqrt ((1 - hi) * (1 + lo)))⁻¹ := by
    intro t ht
    have ht1 : lo ≤ t := le_trans hx₀1 ht.1
    have ht2 : t ≤ hi := le_trans ht.2.le hx2
    have h1 : 1 - hi ≤ 1 - t := by linarith
    have h2 : 1 + lo ≤ 1 + t := by linarith
    have hmul : (1 - hi) * (1 + lo) ≤ 1 - t ^ 2 := by
      have : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
      rw [this]
      exact mul_le_mul h1 h2 (by linarith) (by linarith)
    rw [Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le hprod_pos hmul)))]
    exact inv_anti₀ hsq_pos (Real.sqrt_le_sqrt hmul)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := Real.arccos) (a := x₀) (b := x)
    (C := (Real.sqrt ((1 - hi) * (1 + lo)))⁻¹)
    (fun t ht => (hderiv t ht).hasDerivWithinAt)
    hbd x ⟨hle, le_rfl⟩
  rw [Real.norm_eq_abs] at hmvt
  rw [abs_of_nonneg (sub_nonneg.mpr hle), div_eq_mul_inv, mul_comm]
  exact hmvt

/-- Real-axis Lipschitz bound for `g(y) = (1/2) ln((y + 1) / (y - 1))` on `[lo, ∞)` with `lo > 1`,
    backing BOTH `atanh` on its real cut (`ball-inv.ts:355-359`) AND `atan` on its upper
    imaginary cut (`ball-inv.ts:215-220`). -/
theorem halfLog_ratio_lip_gt_one {lo y y₀ : ℝ} (hlo : 1 < lo) (hy : lo ≤ y) (hy₀ : lo ≤ y₀) :
    |(1 / 2 : ℝ) * Real.log ((y + 1) / (y - 1)) -
      (1 / 2 : ℝ) * Real.log ((y₀ + 1) / (y₀ - 1))| ≤
      |y - y₀| / ((lo - 1) * (lo + 1)) := by
  wlog hle : y₀ ≤ y generalizing y y₀
  · rw [abs_sub_comm, abs_sub_comm y y₀]
    exact this hy₀ hy (le_of_not_ge hle)
  have hlo2 : 0 < (lo - 1) * (lo + 1) := by nlinarith
  have hderiv : ∀ t ∈ Set.Icc y₀ y,
      HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * Real.log ((u + 1) / (u - 1)))
        (-(t ^ 2 - 1)⁻¹) t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hlo (le_trans hy₀ ht.1)
    have h1 : HasDerivAt (fun u : ℝ => u + 1) 1 t := by simpa using (hasDerivAt_id t).add_const (1 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ => u - 1) 1 t := by simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
    have hq := h1.div h2 (by linarith : t - 1 ≠ 0)
    have hq_pos : (t + 1) / (t - 1) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    have hlog := (hq.log hq_pos).const_mul (1 / 2 : ℝ)
    convert hlog using 1
    dsimp only [Pi.div_apply]
    have ht2 : t ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [show t + 1 ≠ 0 by linarith, show t - 1 ≠ 0 by linarith, ht2]
    ring
  have hbd : ∀ t ∈ Set.Ico y₀ y,
      ‖-(t ^ 2 - 1)⁻¹‖ ≤ ((lo - 1) * (lo + 1))⁻¹ := by
    intro t ht
    have ht_ge : lo ≤ t := le_trans hy₀ ht.1
    have ht2 : (lo - 1) * (lo + 1) ≤ t ^ 2 - 1 := by nlinarith
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hlo2 ht2))]
    exact inv_anti₀ hlo2 ht2
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u : ℝ => (1 / 2 : ℝ) * Real.log ((u + 1) / (u - 1))) (a := y₀) (b := y)
    (C := ((lo - 1) * (lo + 1))⁻¹)
    (fun t ht => (hderiv t ht).hasDerivWithinAt)
    hbd y ⟨hle, le_rfl⟩
  rw [Real.norm_eq_abs] at hmvt
  have hrhs : ((lo - 1) * (lo + 1))⁻¹ * (y - y₀) = |y - y₀| / ((lo - 1) * (lo + 1)) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hle), div_eq_mul_inv, mul_comm]
  exact le_trans hmvt (le_of_eq hrhs)

/-- Symmetric Lipschitz bound for `g(y) = (1/2) ln((y + 1) / (y - 1))` on `(-∞, hi]` with `hi < -1`. -/
theorem halfLog_ratio_lip_lt_neg_one {hi y y₀ : ℝ} (hhi : hi < -1) (hy : y ≤ hi) (hy₀ : y₀ ≤ hi) :
    |(1 / 2 : ℝ) * Real.log ((y + 1) / (y - 1)) -
      (1 / 2 : ℝ) * Real.log ((y₀ + 1) / (y₀ - 1))| ≤
      |y - y₀| / ((-hi - 1) * (-hi + 1)) := by
  have h := halfLog_ratio_lip_gt_one (lo := -hi) (y := -y) (y₀ := -y₀)
    (by linarith) (by linarith) (by linarith)
  have h1 : ((-y) + 1) / ((-y) - 1) = ((y + 1) / (y - 1))⁻¹ := by
    have hne1 : y - 1 ≠ 0 := by linarith
    have hne2 : y + 1 ≠ 0 := by linarith
    have hne3 : -y - 1 ≠ 0 := by linarith
    field_simp [hne1, hne2, hne3]; ring
  have h2 : ((-y₀) + 1) / ((-y₀) - 1) = ((y₀ + 1) / (y₀ - 1))⁻¹ := by
    have hne1 : y₀ - 1 ≠ 0 := by linarith
    have hne2 : y₀ + 1 ≠ 0 := by linarith
    have hne3 : -y₀ - 1 ≠ 0 := by linarith
    field_simp [hne1, hne2, hne3]; ring
  rw [h1, h2, Real.log_inv, Real.log_inv] at h
  have hlhs :
      (1 / 2 : ℝ) * -Real.log ((y + 1) / (y - 1)) - (1 / 2 : ℝ) * -Real.log ((y₀ + 1) / (y₀ - 1)) =
      -((1 / 2 : ℝ) * Real.log ((y + 1) / (y - 1)) - (1 / 2 : ℝ) * Real.log ((y₀ + 1) / (y₀ - 1))) := by
    ring
  rw [hlhs, abs_neg, show -y - -y₀ = -(y - y₀) by ring, abs_neg] at h
  exact h

/-- Two-candidate cut-straddling enclosure soundness (`ball-inv.ts:264-277`):
    when a rectangle `b` straddles the real cut (`|y0| ≤ ry`), let `span = √(rx^2 + (|y0| + ry)^2)`.
    Any function `f` whose distance to `vUp` (on `{z ∈ b | z.im > 0}`) and to `vDown`
    (on `{z ∈ b | z.im < 0}`) is bounded by `M · ‖z - x0‖`, and which lies within `M · ‖z - x0‖`
    of either `vUp` or `vDown` on `{z ∈ b | z.im = 0}`, is enclosed by the two-ball candidate list
    `[bUp, bDown]` with radius `span * M + err`. -/
theorem CBall.inv_cutStraddle_containsAny {b : CBall} {f : ℂ → ℂ} {vUp vDown : ℂ} {M : ℝ}
    (hM : 0 ≤ M)
    (hUp : ∀ z, b.Contains z → 0 < z.im → ‖f z - vUp‖ ≤ M * ‖z - (b.re.v : ℂ)‖)
    (hDown : ∀ z, b.Contains z → z.im < 0 → ‖f z - vDown‖ ≤ M * ‖z - (b.re.v : ℂ)‖)
    (hReal : ∀ z, b.Contains z → z.im = 0 →
      ‖f z - vUp‖ ≤ M * ‖z - (b.re.v : ℂ)‖ ∨ ‖f z - vDown‖ ≤ M * ‖z - (b.re.v : ℂ)‖)
    {vUpHat vDownHat : ℂ} {errUp errDown rUp rDown : ℝ}
    (herrUp_re : |vUpHat.re - vUp.re| ≤ errUp) (herrUp_im : |vUpHat.im - vUp.im| ≤ errUp)
    (herrDn_re : |vDownHat.re - vDown.re| ≤ errDown) (herrDn_im : |vDownHat.im - vDown.im| ≤ errDown)
    (hrUp : Real.sqrt (b.re.r ^ 2 + (|b.im.v| + b.im.r) ^ 2) * M + errUp ≤ rUp)
    (hrDown : Real.sqrt (b.re.r ^ 2 + (|b.im.v| + b.im.r) ^ 2) * M + errDown ≤ rDown)
    {z : ℂ} (hz : b.Contains z) :
    let hrU : 0 ≤ rUp :=
      le_trans (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM) (le_trans (abs_nonneg _) herrUp_re)) hrUp
    let hrD : 0 ≤ rDown :=
      le_trans (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM) (le_trans (abs_nonneg _) herrDn_re)) hrDown
    ContainsAny
      [CBall.mk ⟨vUpHat.re, rUp, hrU⟩ ⟨vUpHat.im, rUp, hrU⟩,
       CBall.mk ⟨vDownHat.re, rDown, hrD⟩ ⟨vDownHat.im, rDown, hrD⟩]
      (f z) := by
  set span := Real.sqrt (b.re.r ^ 2 + (|b.im.v| + b.im.r) ^ 2)
  have hnorm_le : ‖z - (b.re.v : ℂ)‖ ≤ span := by
    rw [Complex.norm_def, Complex.normSq_apply]
    apply Real.sqrt_le_sqrt
    have hre_sq : (z - (b.re.v : ℂ)).re * (z - (b.re.v : ℂ)).re ≤ b.re.r ^ 2 := by
      have hsub : (z - (b.re.v : ℂ)).re = z.re - b.re.v := by simp
      rw [hsub, ← sq, ← sq_abs (z.re - b.re.v)]
      exact pow_le_pow_left₀ (abs_nonneg _) hz.1 2
    have him_le : |z.im| ≤ |b.im.v| + b.im.r := by
      have htri : |z.im| ≤ |z.im - b.im.v| + |b.im.v| := by
        have : z.im = (z.im - b.im.v) + b.im.v := by ring
        conv_lhs => rw [this]
        exact abs_add_le _ _
      have hz2 : |z.im - b.im.v| ≤ b.im.r := hz.2
      linarith
    have him_sq : (z - (b.re.v : ℂ)).im * (z - (b.re.v : ℂ)).im ≤ (|b.im.v| + b.im.r) ^ 2 := by
      have hsub : (z - (b.re.v : ℂ)).im = z.im := by simp
      rw [hsub, ← sq, ← sq_abs z.im]
      exact pow_le_pow_left₀ (abs_nonneg _) him_le 2
    linarith
  have hdisj : ‖f z - vUp‖ ≤ span * M ∨ ‖f z - vDown‖ ≤ span * M := by
    rcases lt_trichotomy z.im 0 with hlt | heq | hgt
    · right
      exact le_trans (hDown z hz hlt) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnorm_le hM)
    · rcases hReal z hz heq with h1 | h2
      · left; exact le_trans h1 (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnorm_le hM)
      · right; exact le_trans h2 (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnorm_le hM)
    · left
      exact le_trans (hUp z hz hgt) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnorm_le hM)
  rcases hdisj with h1 | h2
  · refine ⟨_, List.mem_cons_self, ?_⟩
    constructor
    · refine RBall.ofRounded (vExact := vUp.re) (rExact := span * M) ?_ herrUp_re hrUp
      have : |(f z).re - vUp.re| = |(f z - vUp).re| := rfl
      rw [this]; exact le_trans (Complex.abs_re_le_norm _) h1
    · refine RBall.ofRounded (vExact := vUp.im) (rExact := span * M) ?_ herrUp_im hrUp
      have : |(f z).im - vUp.im| = |(f z - vUp).im| := rfl
      rw [this]; exact le_trans (Complex.abs_im_le_norm _) h1
  · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    constructor
    · refine RBall.ofRounded (vExact := vDown.re) (rExact := span * M) ?_ herrDn_re hrDown
      have : |(f z).re - vDown.re| = |(f z - vDown).re| := rfl
      rw [this]; exact le_trans (Complex.abs_re_le_norm _) h2
    · refine RBall.ofRounded (vExact := vDown.im) (rExact := span * M) ?_ herrDn_im hrDown
      have : |(f z).im - vDown.im| = |(f z - vDown).im| := rfl
      rw [this]; exact le_trans (Complex.abs_im_le_norm _) h2

/-! ### Branch-point Hölder disc bound (`hoelder(R) = 2 · arcsin(√(R/2))`, `ball-inv.ts:84-90, 227-250`) -/

/-- The Hölder modulus `h(R) = 2 · arcsin(√(R / 2))` (`hoelder` in `ball-inv.ts:85-90`). -/
noncomputable def hoelderBound (R : ℝ) : ℝ :=
  2 * Real.arcsin (Real.sqrt (R / 2))

theorem hoelderBound_zero : hoelderBound 0 = 0 := by
  simp [hoelderBound]

theorem hoelderBound_nonneg (R : ℝ) : 0 ≤ hoelderBound R := by
  unfold hoelderBound
  exact mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _))

theorem hoelderBound_mono {R₁ R₂ : ℝ} (h12 : R₁ ≤ R₂) :
    hoelderBound R₁ ≤ hoelderBound R₂ := by
  unfold hoelderBound
  exact mul_le_mul_of_nonneg_left
    (Real.arcsin_le_arcsin (Real.sqrt_le_sqrt (by linarith))) (by norm_num)

theorem continuous_hoelderBound : Continuous hoelderBound := by
  unfold hoelderBound
  exact continuous_const.mul (Real.continuous_arcsin.comp (Real.continuous_sqrt.comp (continuous_id.div_const 2)))

/-- Exact derivative of the Hölder modulus:
    `d/du [2 · arcsin(√(u / 2))] = 1 / √(u · (2 - u))` for `0 < u < 2`. -/
theorem hasDerivAt_hoelderBound {u : ℝ} (hu0 : 0 < u) (hu2 : u < 2) :
    HasDerivAt hoelderBound ((Real.sqrt (u * (2 - u)))⁻¹) u := by
  have hu_half_pos : 0 < u / 2 := by linarith
  have hsq_pos : 0 < Real.sqrt (u / 2) := Real.sqrt_pos.mpr hu_half_pos
  have hsq_lt_one : Real.sqrt (u / 2) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hdiv : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) u := by
    simpa using (hasDerivAt_id u).div_const (2 : ℝ)
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (t / 2))
      ((1 / 2) / (2 * Real.sqrt (u / 2))) u :=
    hdiv.sqrt hu_half_pos.ne'
  have hasin : HasDerivAt Real.arcsin
      ((Real.sqrt (1 - (Real.sqrt (u / 2)) ^ 2))⁻¹) (Real.sqrt (u / 2)) := by
    simpa [one_div] using Real.hasDerivAt_arcsin (by linarith : Real.sqrt (u / 2) ≠ -1) hsq_lt_one.ne
  have hcomp := (hasin.comp u hsqrt).const_mul (2 : ℝ)
  convert hcomp using 1
  rw [Real.sq_sqrt hu_half_pos.le]
  have h1 : 0 < 1 - u / 2 := by linarith
  have hmul : Real.sqrt (1 - u / 2) * Real.sqrt (u / 2) = Real.sqrt (u * (2 - u)) / 2 := by
    rw [← Real.sqrt_mul h1.le]
    have h4 : (1 - u / 2) * (u / 2) = u * (2 - u) / 4 := by ring
    rw [h4, Real.sqrt_div (by nlinarith), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq_u : Real.sqrt (u * (2 - u)) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hsq_1 : Real.sqrt (1 - u / 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hcalc : (Real.sqrt (1 - u / 2))⁻¹ * ((1 / 2) / (2 * Real.sqrt (u / 2))) =
      (4 * (Real.sqrt (1 - u / 2) * Real.sqrt (u / 2)))⁻¹ := by
    field_simp [hsq_1, hsq_pos.ne']
    ring
  rw [hcalc, hmul]
  field_simp [hsq_u]
  norm_num

/-- Vector-valued variable-bound MVT: if `f : ℝ → ℂ` and `g : ℝ → ℝ` are continuous on `[a, b]`
    with `HasDerivAt f (f' t) t`, `HasDerivAt g (g' t) t`, and `‖f' t‖ ≤ g' t` for all
    `t ∈ (a, b)`, then `‖f b - f a‖ ≤ g b - g a`. -/
theorem norm_image_sub_le_of_norm_deriv_le_fun {f f' : ℝ → ℂ} {g g' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hf_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hg_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt g (g' t) t)
    (hbound : ∀ t ∈ Set.Ioo a b, ‖f' t‖ ≤ g' t) :
    ‖f b - f a‖ ≤ g b - g a := by
  by_cases hzero : f b - f a = 0
  · rw [hzero, norm_zero]
    have hmono : MonotoneOn g (Set.Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hg_cont ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t ht).deriv]
        exact le_trans (norm_nonneg _) (hbound t ht)
    have := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    linarith
  · set d : ℂ := f b - f a
    set u : ℂ := ((‖d‖ : ℝ) : ℂ)⁻¹ * d
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hzero
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd_pos]
      exact inv_mul_cancel₀ hd_pos.ne'
    let φ : ℝ → ℝ := fun t => g t - (starRingEnd ℂ u * f t).re
    have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
      hg_cont.sub (Complex.continuous_re.comp_continuousOn
        (continuousOn_const.mul hf_cont))
    have hφ_deriv : ∀ t ∈ Set.Ioo a b,
        HasDerivAt φ (g' t - (starRingEnd ℂ u * f' t).re) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => starRingEnd ℂ u * f s) (starRingEnd ℂ u * f' t) t :=
        (hf_deriv t ht).const_mul (starRingEnd ℂ u)
      have h2 : HasDerivAt (fun s => (starRingEnd ℂ u * f s).re) (starRingEnd ℂ u * f' t).re t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
      exact (hg_deriv t ht).sub h2
    have hmono : MonotoneOn φ (Set.Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hφ_cont ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (hφ_deriv t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hφ_deriv t ht).deriv]
        have hre_le : (starRingEnd ℂ u * f' t).re ≤ ‖f' t‖ := by
          calc (starRingEnd ℂ u * f' t).re
              ≤ ‖starRingEnd ℂ u * f' t‖ := Complex.re_le_norm _
            _ = ‖starRingEnd ℂ u‖ * ‖f' t‖ := norm_mul _ _
            _ = ‖u‖ * ‖f' t‖ := by simp
            _ = ‖f' t‖ := by rw [hu_norm, one_mul]
        linarith [hbound t ht]
    have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    have hre_diff : (starRingEnd ℂ u * f b).re - (starRingEnd ℂ u * f a).re = ‖d‖ := by
      have h1 : (starRingEnd ℂ u * f b).re - (starRingEnd ℂ u * f a).re =
          (starRingEnd ℂ u * d).re := by
        simp [d, mul_sub]
      rw [h1]
      have h2 : starRingEnd ℂ u * d = ((‖d‖ : ℝ) : ℂ) := by
        simp only [u, map_mul, map_inv₀, Complex.conj_ofReal]
        rw [mul_assoc, Complex.conj_mul']
        have hne : ((‖d‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
        field_simp [hne]
      rw [h2]; simp
    dsimp only [φ] at hle
    linarith

private theorem hoelder_of_ray {f f' : ℂ → ℂ} {c z f₀ : ℂ} {R : ℝ}
    (hc : c = 1 ∨ c = -1)
    (hR : ‖z - c‖ ≤ R) (hR2 : R ≤ 2)
    (hz_ne : z ≠ c)
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f (f' (c + (t : ℂ) * (z - c))) (c + (t : ℂ) * (z - c)))
    (hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ‖f' (c + (t : ℂ) * (z - c))‖ ≤
        (Real.sqrt (‖(c + (t : ℂ) * (z - c)) - 1‖ * ‖(c + (t : ℂ) * (z - c)) + 1‖))⁻¹)
    (hf_cont_z : ContinuousAt f z)
    (hf_lim_0 : Filter.Tendsto (fun t : ℝ => f (c + (t : ℂ) * (z - c)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds f₀)) :
    ‖f z - f₀‖ ≤ hoelderBound R := by
  set r : ℝ := ‖z - c‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
  have hr2 : r ≤ 2 := le_trans hR hR2
  let γ : ℝ → ℂ := fun t => c + (t : ℂ) * (z - c)
  have hseg_bound : ∀ ε τ : ℝ, 0 < ε → ε ≤ τ → τ < 1 →
      ‖f (γ τ) - f (γ ε)‖ ≤ hoelderBound (τ * r) - hoelderBound (ε * r) := by
    intro ε τ hε hετ hτ
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (z - c) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * (z - c)) (z - c) t := by
        simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - c)
      simpa [γ] using hlin.const_add c
    have hf_d : ∀ t ∈ Set.Icc ε τ, HasDerivAt (fun s => f (γ s)) (f' (γ t) * (z - c)) t := by
      intro t ht
      have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hε ht.1, lt_of_le_of_lt ht.2 hτ⟩
      exact (hderiv t ht01).comp t (hγ_deriv t)
    have hg_d : ∀ t ∈ Set.Icc ε τ,
        HasDerivAt (fun s => hoelderBound (s * r)) (r * (Real.sqrt ((t * r) * (2 - t * r)))⁻¹) t := by
      intro t ht
      have ht_pos : 0 < t * r := mul_pos (lt_of_lt_of_le hε ht.1) hr_pos
      have ht_lt2 : t * r < 2 := by nlinarith [ht.2, hτ, hr2, hr_pos]
      have hlin : HasDerivAt (fun s : ℝ => s * r) r t := by
        simpa using (hasDerivAt_id t).mul_const r
      have hcomp := (hasDerivAt_hoelderBound ht_pos ht_lt2).comp t hlin
      simpa [mul_comm] using hcomp
    refine norm_image_sub_le_of_norm_deriv_le_fun hετ
      (fun t ht => (hf_d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_d t ht).continuousAt.continuousWithinAt)
      (fun t ht => hf_d t ⟨ht.1.le, ht.2.le⟩)
      (fun t ht => hg_d t ⟨ht.1.le, ht.2.le⟩) ?_
    intro t ht
    have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hε ht.1, lt_trans ht.2 hτ⟩
    have ht_pos : 0 < t := ht01.1
    rw [norm_mul]
    have hnorm_tr : ‖γ t - c‖ = t * r := by
      simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht_pos, r]
    have hprod_ge : (t * r) * (2 - t * r) ≤ ‖γ t - 1‖ * ‖γ t + 1‖ := by
      rcases hc with rfl | rfl
      · have h1 : ‖γ t - 1‖ = t * r := hnorm_tr
        have h2 : 2 - t * r ≤ ‖γ t + 1‖ := by
          have htri : ‖(2 : ℂ)‖ - ‖γ t - 1‖ ≤ ‖(2 : ℂ) + (γ t - 1)‖ := by
            have := norm_sub_norm_le (2 : ℂ) (1 - γ t)
            rw [norm_sub_rev 1 (γ t), show (2 : ℂ) - (1 - γ t) = 2 + (γ t - 1) by ring] at this
            exact this
          have h2eq : (2 : ℂ) + (γ t - 1) = γ t + 1 := by ring
          rw [h2eq, h1] at htri
          norm_num at htri
          linarith
        rw [h1]
        exact mul_le_mul_of_nonneg_left h2 (mul_pos ht_pos hr_pos).le
      · have h1 : ‖γ t + 1‖ = t * r := by simpa [sub_neg_eq_add] using hnorm_tr
        have h2 : 2 - t * r ≤ ‖γ t - 1‖ := by
          have htri : ‖(2 : ℂ)‖ - ‖γ t + 1‖ ≤ ‖(2 : ℂ) - (γ t + 1)‖ := norm_sub_norm_le _ _
          have h2eq : (2 : ℂ) - (γ t + 1) = -(γ t - 1) := by ring
          rw [h2eq, norm_neg, h1] at htri
          norm_num at htri
          linarith
        rw [h1, mul_comm (t * r)]
        exact mul_le_mul_of_nonneg_right h2 (mul_pos ht_pos hr_pos).le
    have hpos_tr : 0 < (t * r) * (2 - t * r) := by
      have h1 : 0 < t * r := mul_pos ht_pos hr_pos
      have h2 : 0 < 2 - t * r := by nlinarith [ht01.2, hr2, hr_pos]
      exact mul_pos h1 h2
    have hf'le : ‖f' (γ t)‖ ≤ (Real.sqrt ((t * r) * (2 - t * r)))⁻¹ :=
      le_trans (hbound t ht01) (inv_anti₀ (Real.sqrt_pos.mpr hpos_tr) (Real.sqrt_le_sqrt hprod_ge))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hf'le hr_pos.le
  -- First send `ε → 0⁺` for any fixed `τ ∈ (0, 1)`
  have htau_bound : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ‖f (γ τ) - f₀‖ ≤ hoelderBound (τ * r) := by
    intro τ hτ
    have hlhs : Filter.Tendsto (fun ε : ℝ => ‖f (γ τ) - f (γ ε)‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖f (γ τ) - f₀‖) :=
      ((tendsto_const_nhds.sub hf_lim_0).norm)
    have hrhs : Filter.Tendsto (fun ε : ℝ => hoelderBound (τ * r) - hoelderBound (ε * r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (hoelderBound (τ * r))) := by
      have h0 : Filter.Tendsto (fun ε : ℝ => hoelderBound (ε * r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (hoelderBound (0 * r))) :=
        (continuous_hoelderBound.comp (continuous_id.mul continuous_const)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      simpa [hoelderBound_zero] using tendsto_const_nhds.sub h0
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖f (γ τ) - f (γ ε)‖ ≤ hoelderBound (τ * r) - hoelderBound (ε * r) := by
      have hmem : Set.Ioo (0 : ℝ) τ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT hτ.1
      exact Filter.eventually_of_mem hmem fun ε hε => hseg_bound ε τ hε.1 hε.2.le hτ.2
    exact le_of_tendsto_of_tendsto hlhs hrhs hev
  -- Next send `τ → 1⁻`
  have hγ_tendsto_z : Filter.Tendsto γ (nhdsWithin 1 (Set.Iio 1)) (nhds z) := by
    have hcont : Continuous γ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h1 : γ 1 = z := by simp [γ]
    rw [← h1]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlhs1 : Filter.Tendsto (fun τ : ℝ => ‖f (γ τ) - f₀‖)
      (nhdsWithin 1 (Set.Iio 1)) (nhds ‖f z - f₀‖) :=
    ((hf_cont_z.tendsto.comp hγ_tendsto_z).sub tendsto_const_nhds).norm
  have hrhs1 : Filter.Tendsto (fun τ : ℝ => hoelderBound (τ * r))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (hoelderBound r)) := by
    have h : Filter.Tendsto (fun τ : ℝ => hoelderBound (τ * r))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (hoelderBound (1 * r))) :=
      (continuous_hoelderBound.comp (continuous_id.mul continuous_const)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    simpa using h
  have hev1 : ∀ᶠ τ in nhdsWithin (1 : ℝ) (Set.Iio 1),
      ‖f (γ τ) - f₀‖ ≤ hoelderBound (τ * r) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
      Ioo_mem_nhdsLT zero_lt_one
    exact Filter.eventually_of_mem hmem fun τ hτ => htau_bound τ hτ
  exact le_trans (le_of_tendsto_of_tendsto hlhs1 hrhs1 hev1) (hoelderBound_mono hR)

private theorem tendsto_cpow_half_zero {u : ℝ → ℂ} {l : Filter ℝ}
    (hu : Filter.Tendsto u l (nhds 0)) :
    Filter.Tendsto (fun t => (u t) ^ ((1 : ℂ) / 2)) l (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hu ⊢
  have hsq : Filter.Tendsto (fun t => Real.sqrt ‖u t‖) l (nhds (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hu
  have hnorm : (fun t => ‖(u t) ^ ((1 : ℂ) / 2)‖) = (fun t => Real.sqrt ‖u t‖) :=
    funext fun t => norm_cpow_half (u t)
  rw [hnorm]
  simpa using hsq

private theorem ray_off_asinCut_one {z : ℂ} (hz : ¬ OnAsinCut z) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ¬ OnAsinCut (1 + (t : ℂ) * (z - 1)) := by
  rintro ⟨him, hre⟩
  have hzim : z.im = 0 := by
    have : t * z.im = 0 := by simpa using him
    exact (mul_eq_zero.mp this).resolve_left ht0.ne'
  have hzre : -1 < z.re ∧ z.re < 1 := by
    have : ¬ (z.re ≤ -1 ∨ 1 ≤ z.re) := fun h => hz ⟨hzim, h⟩
    push_neg at this; exact this
  have hre' : (1 + (t : ℂ) * (z - 1)).re = 1 + t * (z.re - 1) := by simp
  rw [hre'] at hre
  rcases hre with h1 | h2 <;> nlinarith

private theorem ray_off_asinCut_neg_one {z : ℂ} (hz : ¬ OnAsinCut z) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ¬ OnAsinCut (-1 + (t : ℂ) * (z + 1)) := by
  rintro ⟨him, hre⟩
  have hzim : z.im = 0 := by
    have : t * z.im = 0 := by simpa using him
    exact (mul_eq_zero.mp this).resolve_left ht0.ne'
  have hzre : -1 < z.re ∧ z.re < 1 := by
    have : ¬ (z.re ≤ -1 ∨ 1 ≤ z.re) := fun h => hz ⟨hzim, h⟩
    push_neg at this; exact this
  have hre' : (-1 + (t : ℂ) * (z + 1)).re = -1 + t * (z.re + 1) := by simp
  rw [hre'] at hre
  rcases hre with h1 | h2 <;> nlinarith

private theorem ray_off_acoshCut_one {z : ℂ} (hz : ¬ OnAcoshCut z) {t : ℝ} (ht0 : 0 < t) :
    ¬ OnAcoshCut (1 + (t : ℂ) * (z - 1)) := by
  rintro ⟨him, hre⟩
  have hzim : z.im = 0 := by
    have : t * z.im = 0 := by simpa using him
    exact (mul_eq_zero.mp this).resolve_left ht0.ne'
  have hzre : 1 < z.re := by
    have : ¬ z.re ≤ 1 := fun h => hz ⟨hzim, h⟩
    linarith
  have hre' : (1 + (t : ℂ) * (z - 1)).re = 1 + t * (z.re - 1) := by simp
  rw [hre'] at hre
  nlinarith

/-- Branch-point Hölder bound for `invAsin` near `+1` (`ball-inv.ts:236-239`):
    for `z ∉ (-∞, -1] ∪ [1, ∞)` with `‖z - 1‖ ≤ R ≤ 2`,
    `‖invAsin z - π/2‖ ≤ 2 · arcsin(√(R / 2))`. -/
theorem invAsin_hoelder_one {z : ℂ} {R : ℝ}
    (hz : ¬ OnAsinCut z) (hR : ‖z - 1‖ ≤ R) (hR2 : R ≤ 2) :
    ‖invAsin z - (Real.pi / 2 : ℂ)‖ ≤ hoelderBound R := by
  have hz_ne : z ≠ 1 := fun h => hz (by subst h; exact ⟨by simp, Or.inr le_rfl⟩)
  refine hoelder_of_ray (f := invAsin)
    (f' := fun w => ((1 - w) ^ ((1 : ℂ) / 2) * (1 + w) ^ ((1 : ℂ) / 2))⁻¹)
    (c := 1) (Or.inl rfl) hR hR2 hz_ne
    (fun t ht => hasDerivAt_invAsin (ray_off_asinCut_one hz ht.1 ht.2))
    (fun t _ => by rw [norm_inv_sqrt_one_sub_sq])
    (hasDerivAt_invAsin hz).continuousAt ?_
  -- Limit as `t → 0⁺` along `γ(t) = 1 + t * (z - 1)`: argument tends to `I ∈ slitPlane`
  have hγ_lim : Filter.Tendsto (fun t : ℝ => (1 : ℂ) + (t : ℂ) * (z - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hcont : Continuous (fun t : ℝ => (1 : ℂ) + (t : ℂ) * (z - 1)) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    simpa using hcont.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
  have h1m_lim : Filter.Tendsto (fun t : ℝ => (1 : ℂ) - (1 + (t : ℂ) * (z - 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := tendsto_const_nhds (x := (1 : ℂ)).sub hγ_lim
    simpa using h
  have ha_lim : Filter.Tendsto (fun t : ℝ => ((1 : ℂ) - (1 + (t : ℂ) * (z - 1))) ^ ((1 : ℂ) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_cpow_half_zero h1m_lim
  have hb_lim : Filter.Tendsto (fun t : ℝ => ((1 : ℂ) + (1 + (t : ℂ) * (z - 1))) ^ ((1 : ℂ) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 : ℂ) ^ ((1 : ℂ) / 2))) := by
    have h2slit : (2 : ℂ) ∈ Complex.slitPlane := by rw [Complex.mem_slitPlane_iff]; left; norm_num
    have h1p : Filter.Tendsto (fun t : ℝ => (1 : ℂ) + (1 + (t : ℂ) * (z - 1)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
      have h := tendsto_const_nhds (x := (1 : ℂ)).add hγ_lim
      simpa [one_add_one_eq_two] using h
    exact (hasDerivAt_cpow_half h2slit).continuousAt.tendsto.comp h1p
  have hw_lim : Filter.Tendsto
      (fun t : ℝ => Complex.I * (1 + (t : ℂ) * (z - 1)) +
        ((1 : ℂ) - (1 + (t : ℂ) * (z - 1))) ^ ((1 : ℂ) / 2) *
        ((1 : ℂ) + (1 + (t : ℂ) * (z - 1))) ^ ((1 : ℂ) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Complex.I) := by
    have h := (tendsto_const_nhds (x := Complex.I).mul hγ_lim).add (ha_lim.mul hb_lim)
    simpa using h
  have hI_slit : Complex.I ∈ Complex.slitPlane := by rw [Complex.mem_slitPlane_iff]; right; simp
  have hlog_lim := (Complex.hasDerivAt_log hI_slit).continuousAt.tendsto.comp hw_lim
  have hfin := tendsto_const_nhds (x := -Complex.I).mul hlog_lim
  have hval : -Complex.I * Complex.log Complex.I = (Real.pi / 2 : ℂ) := by
    rw [log_I_eq]; linear_combination -(Real.pi / 2 : ℂ) * Complex.I_mul_I
  simpa [invAsin, hval] using hfin

/-- Branch-point Hölder bound for `invAcos` near `+1` (`ball-inv.ts:232-235`):
    for `z ∉ (-∞, -1] ∪ [1, ∞)` with `‖z - 1‖ ≤ R ≤ 2`,
    `‖invAcos z‖ ≤ 2 · arcsin(√(R / 2))`. -/
theorem invAcos_hoelder_one {z : ℂ} {R : ℝ}
    (hz : ¬ OnAsinCut z) (hR : ‖z - 1‖ ≤ R) (hR2 : R ≤ 2) :
    ‖invAcos z‖ ≤ hoelderBound R := by
  have h := invAsin_hoelder_one hz hR hR2
  unfold invAcos
  rwa [norm_sub_rev]

/-- Branch-point Hölder bound for `invAsin` near `-1` (`ball-inv.ts:236-239`):
    for `z ∉ (-∞, -1] ∪ [1, ∞)` with `‖z + 1‖ ≤ R ≤ 2`,
    `‖invAsin z - (-π/2)‖ ≤ 2 · arcsin(√(R / 2))`. -/
theorem invAsin_hoelder_neg_one {z : ℂ} {R : ℝ}
    (hz : ¬ OnAsinCut z) (hR : ‖z + 1‖ ≤ R) (hR2 : R ≤ 2) :
    ‖invAsin z - (-(Real.pi / 2 : ℂ))‖ ≤ hoelderBound R := by
  have hz_ne : z ≠ -1 := fun h => hz (by subst h; exact ⟨by simp, Or.inl le_rfl⟩)
  have hR' : ‖z - (-1 : ℂ)‖ ≤ R := by simpa [sub_neg_eq_add] using hR
  refine hoelder_of_ray (f := invAsin)
    (f' := fun w => ((1 - w) ^ ((1 : ℂ) / 2) * (1 + w) ^ ((1 : ℂ) / 2))⁻¹)
    (c := -1) (Or.inr rfl) hR' hR2 hz_ne
    (fun t ht => hasDerivAt_invAsin (by simpa [sub_neg_eq_add] using ray_off_asinCut_neg_one hz ht.1 ht.2))
    (fun t _ => by rw [norm_inv_sqrt_one_sub_sq])
    (hasDerivAt_invAsin hz).continuousAt ?_
  have hγ_lim : Filter.Tendsto (fun t : ℝ => (-1 : ℂ) + (t : ℂ) * (z - (-1 : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
    have hcont : Continuous (fun t : ℝ => (-1 : ℂ) + (t : ℂ) * (z - (-1 : ℂ))) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    simpa using hcont.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
  have h1p_lim : Filter.Tendsto (fun t : ℝ => (1 : ℂ) + (-1 + (t : ℂ) * (z - (-1 : ℂ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := tendsto_const_nhds (x := (1 : ℂ)).add hγ_lim
    simpa using h
  have hb_lim : Filter.Tendsto (fun t : ℝ => ((1 : ℂ) + (-1 + (t : ℂ) * (z - (-1 : ℂ)))) ^ ((1 : ℂ) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_cpow_half_zero h1p_lim
  have ha_lim : Filter.Tendsto (fun t : ℝ => ((1 : ℂ) - (-1 + (t : ℂ) * (z - (-1 : ℂ)))) ^ ((1 : ℂ) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 : ℂ) ^ ((1 : ℂ) / 2))) := by
    have h2slit : (2 : ℂ) ∈ Complex.slitPlane := by rw [Complex.mem_slitPlane_iff]; left; norm_num
    have h1m : Filter.Tendsto (fun t : ℝ => (1 : ℂ) - (-1 + (t : ℂ) * (z - (-1 : ℂ))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
      have h := tendsto_const_nhds (x := (1 : ℂ)).sub hγ_lim
      simpa [show (1 : ℂ) - (-1 : ℂ) = 2 by ring] using h
    exact (hasDerivAt_cpow_half h2slit).continuousAt.tendsto.comp h1m
  have hw_lim : Filter.Tendsto
      (fun t : ℝ => Complex.I * (-1 + (t : ℂ) * (z - (-1 : ℂ))) +
        ((1 : ℂ) - (-1 + (t : ℂ) * (z - (-1 : ℂ)))) ^ ((1 : ℂ) / 2) *
        ((1 : ℂ) + (-1 + (t : ℂ) * (z - (-1 : ℂ)))) ^ ((1 : ℂ) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Complex.I)) := by
    have h := (tendsto_const_nhds (x := Complex.I).mul hγ_lim).add (ha_lim.mul hb_lim)
    simpa using h
  have hnI_slit : -Complex.I ∈ Complex.slitPlane := by rw [Complex.mem_slitPlane_iff]; right; simp
  have hlog_lim := (Complex.hasDerivAt_log hnI_slit).continuousAt.tendsto.comp hw_lim
  have hfin := tendsto_const_nhds (x := -Complex.I).mul hlog_lim
  have hval : -Complex.I * Complex.log (-Complex.I) = -(Real.pi / 2 : ℂ) := by
    rw [log_neg_I_eq]; linear_combination (Real.pi / 2 : ℂ) * Complex.I_mul_I
  simpa [invAsin, hval] using hfin

/-- Branch-point Hölder bound for `invAcos` near `-1` (`ball-inv.ts:232-235`):
    for `z ∉ (-∞, -1] ∪ [1, ∞)` with `‖z + 1‖ ≤ R ≤ 2`,
    `‖invAcos z - π‖ ≤ 2 · arcsin(√(R / 2))`. -/
theorem invAcos_hoelder_neg_one {z : ℂ} {R : ℝ}
    (hz : ¬ OnAsinCut z) (hR : ‖z + 1‖ ≤ R) (hR2 : R ≤ 2) :
    ‖invAcos z - (Real.pi : ℂ)‖ ≤ hoelderBound R := by
  have h := invAsin_hoelder_neg_one hz hR hR2
  have heq : invAcos z - (Real.pi : ℂ) = -(invAsin z - -(Real.pi / 2 : ℂ)) := by
    unfold invAcos; ring
  rw [heq, norm_neg]
  exact h

/-- Branch-point Hölder bound for `invAcosh` near `+1` (`ball-inv.ts:241`):
    for `z ∉ (-∞, 1]` with `‖z - 1‖ ≤ R ≤ 2`,
    `‖invAcosh z‖ ≤ 2 · arcsin(√(R / 2))`. -/
theorem invAcosh_hoelder_one {z : ℂ} {R : ℝ}
    (hz : ¬ OnAcoshCut z) (hR : ‖z - 1‖ ≤ R) (hR2 : R ≤ 2) :
    ‖invAcosh z‖ ≤ hoelderBound R := by
  have hz_ne : z ≠ 1 := fun h => hz (by subst h; exact ⟨by simp, le_rfl⟩)
  have h := hoelder_of_ray (f := invAcosh)
    (f' := fun w => ((w - 1) ^ ((1 : ℂ) / 2) * (w + 1) ^ ((1 : ℂ) / 2))⁻¹)
    (c := 1) (f₀ := 0) (Or.inl rfl) hR hR2 hz_ne
    (fun t ht => hasDerivAt_invAcosh (ray_off_acoshCut_one hz ht.1))
    (fun t _ => by rw [norm_inv_sqrt_sq_sub_one])
    (hasDerivAt_invAcosh hz).continuousAt ?_
  · simpa using h
  have hγ_lim : Filter.Tendsto (fun t : ℝ => (1 : ℂ) + (t : ℂ) * (z - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hcont : Continuous (fun t : ℝ => (1 : ℂ) + (t : ℂ) * (z - 1)) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    simpa using hcont.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
  have hm_lim : Filter.Tendsto (fun t : ℝ => (1 + (t : ℂ) * (z - 1)) - 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := hγ_lim.sub (tendsto_const_nhds (x := (1 : ℂ)))
    simpa using h
  have ha_lim : Filter.Tendsto (fun t : ℝ => ((1 + (t : ℂ) * (z - 1)) - 1) ^ ((1 : ℂ) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_cpow_half_zero hm_lim
  have hb_lim : Filter.Tendsto (fun t : ℝ => ((1 + (t : ℂ) * (z - 1)) + 1) ^ ((1 : ℂ) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 : ℂ) ^ ((1 : ℂ) / 2))) := by
    have h2slit : (2 : ℂ) ∈ Complex.slitPlane := by rw [Complex.mem_slitPlane_iff]; left; norm_num
    have hp : Filter.Tendsto (fun t : ℝ => (1 + (t : ℂ) * (z - 1)) + 1)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
      have h := hγ_lim.add (tendsto_const_nhds (x := (1 : ℂ)))
      simpa [one_add_one_eq_two] using h
    exact (hasDerivAt_cpow_half h2slit).continuousAt.tendsto.comp hp
  have hw_lim : Filter.Tendsto
      (fun t : ℝ => (1 + (t : ℂ) * (z - 1)) +
        ((1 + (t : ℂ) * (z - 1)) - 1) ^ ((1 : ℂ) / 2) *
        ((1 + (t : ℂ) * (z - 1)) + 1) ^ ((1 : ℂ) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h := hγ_lim.add (ha_lim.mul hb_lim)
    simpa using h
  have h1_slit : (1 : ℂ) ∈ Complex.slitPlane := by rw [Complex.mem_slitPlane_iff]; left; norm_num
  have hlog_lim := (Complex.hasDerivAt_log h1_slit).continuousAt.tendsto.comp hw_lim
  simpa [invAcosh] using hlog_lim

/-- Directed-rounding Hölder ball soundness for `invAcos` around `+1` (`ball-inv.ts:232-235`). -/
theorem CBall.invAcos_hoelder_one_sound {b : CBall} {R hHat : ℝ}
    (hR_ge : b.maxDistToReal 1 ≤ R) (hR2 : R ≤ 2) (hh : hoelderBound R ≤ hHat)
    {z : ℂ} (hz : b.Contains z) (hoff : ¬ OnAsinCut z) :
    let hr0 : 0 ≤ hHat := le_trans (hoelderBound_nonneg R) hh
    (CBall.mk ⟨0, hHat, hr0⟩ ⟨0, hHat, hr0⟩).Contains (invAcos z) := by
  have hnorm : ‖invAcos z‖ ≤ hoelderBound R :=
    invAcos_hoelder_one hoff (le_trans (by simpa using b.norm_le_maxDistToReal (t := 1) hz) hR_ge) hR2
  constructor
  · dsimp [RBall.Contains]; rw [sub_zero]
    exact le_trans (Complex.abs_re_le_norm _) (le_trans hnorm hh)
  · dsimp [RBall.Contains]; rw [sub_zero]
    exact le_trans (Complex.abs_im_le_norm _) (le_trans hnorm hh)

/-- Directed-rounding Hölder ball soundness for `invAsin` around `+1` (`ball-inv.ts:236-239`). -/
theorem CBall.invAsin_hoelder_one_sound {b : CBall} {R vre err rre rim : ℝ}
    (hR_ge : b.maxDistToReal 1 ≤ R) (hR2 : R ≤ 2)
    (herr : |vre - Real.pi / 2| ≤ err)
    (hrre : hoelderBound R + err ≤ rre)
    (hrim : hoelderBound R ≤ rim)
    {z : ℂ} (hz : b.Contains z) (hoff : ¬ OnAsinCut z) :
    let hre0 : 0 ≤ rre :=
      le_trans (add_nonneg (hoelderBound_nonneg R) (le_trans (abs_nonneg _) herr)) hrre
    let him0 : 0 ≤ rim := le_trans (hoelderBound_nonneg R) hrim
    (CBall.mk ⟨vre, rre, hre0⟩ ⟨0, rim, him0⟩).Contains (invAsin z) := by
  have hnorm : ‖invAsin z - (Real.pi / 2 : ℂ)‖ ≤ hoelderBound R :=
    invAsin_hoelder_one hoff (le_trans (by simpa using b.norm_le_maxDistToReal (t := 1) hz) hR_ge) hR2
  constructor
  · refine RBall.ofRounded (vExact := Real.pi / 2) (rExact := hoelderBound R) ?_ herr hrre
    have : |(invAsin z).re - Real.pi / 2| = |(invAsin z - (Real.pi / 2 : ℂ)).re| := by simp
    rw [this]; exact le_trans (Complex.abs_re_le_norm _) hnorm
  · dsimp [RBall.Contains]; rw [sub_zero]
    have : |(invAsin z).im| = |(invAsin z - (Real.pi / 2 : ℂ)).im| := by simp
    rw [this]; exact le_trans (Complex.abs_im_le_norm _) (le_trans hnorm hrim)

/-- Directed-rounding Hölder ball soundness for `invAcosh` around `+1` (`ball-inv.ts:241`). -/
theorem CBall.invAcosh_hoelder_one_sound {b : CBall} {R hHat : ℝ}
    (hR_ge : b.maxDistToReal 1 ≤ R) (hR2 : R ≤ 2) (hh : hoelderBound R ≤ hHat)
    {z : ℂ} (hz : b.Contains z) (hoff : ¬ OnAcoshCut z) :
    let hr0 : 0 ≤ hHat := le_trans (hoelderBound_nonneg R) hh
    (CBall.mk ⟨0, hHat, hr0⟩ ⟨0, hHat, hr0⟩).Contains (invAcosh z) := by
  have hnorm : ‖invAcosh z‖ ≤ hoelderBound R :=
    invAcosh_hoelder_one hoff (le_trans (by simpa using b.norm_le_maxDistToReal (t := 1) hz) hR_ge) hR2
  constructor
  · dsimp [RBall.Contains]; rw [sub_zero]
    exact le_trans (Complex.abs_re_le_norm _) (le_trans hnorm hh)
  · dsimp [RBall.Contains]; rw [sub_zero]
    exact le_trans (Complex.abs_im_le_norm _) (le_trans hnorm hh)

/-! ### `atan` on its imaginary cuts (`ball-inv.ts:205-221`) -/

/-- Exact value of `atan(y · i)` on the upper imaginary cut (`y > 1`):
    `π/2 + i · (1/2) ln((y + 1) / (y - 1))` (matching `Eml.InverseTrig.extEmlArctan_ofImag_gt_one`). -/
noncomputable def invAtanImagAbove (y : ℝ) : ℂ :=
  (Real.pi / 2 : ℂ) + (((1 / 2 : ℝ) * Real.log ((y + 1) / (y - 1)) : ℝ) : ℂ) * Complex.I

/-- Exact value of `atan(y · i)` on the lower imaginary cut (`y < -1`):
    `-π/2 + i · (1/2) ln((y + 1) / (y - 1))` (matching `Eml.InverseTrig.extEmlArctan_ofImag_lt_neg_one`). -/
noncomputable def invAtanImagBelow (y : ℝ) : ℂ :=
  -(Real.pi / 2 : ℂ) + (((1 / 2 : ℝ) * Real.log ((y + 1) / (y - 1)) : ℝ) : ℂ) * Complex.I

/-- Sound directed-rounding enclosure for `atan(y · i)` on the upper imaginary cut (`y > 1`),
    using outward-rounded lower endpoint `1 < yLo ≤ y0 - ry` and `0 < gap ≤ yLo - 1`
    (noting that `gap` must bound `yLo - 1 = y0 - ry - 1`, not merely `y0 - 1`). -/
theorem CBall.atan_imagCut_above_sound {by_ : RBall} {y yLo gap vim err rim : ℝ}
    (hy : by_.Contains y)
    (hlo_gt : 1 < yLo) (hlo_le : yLo ≤ by_.v - by_.r)
    (hgap_pos : 0 < gap) (hgap_le : gap ≤ yLo - 1)
    (herr : |vim - (1 / 2 : ℝ) * Real.log ((by_.v + 1) / (by_.v - 1))| ≤ err)
    (hr : by_.r / (gap * (gap + 2)) + err ≤ rim) :
    let hden : 0 < gap * (gap + 2) := by positivity
    let hrim : 0 ≤ rim :=
      le_trans (add_nonneg (div_nonneg by_.hr hden.le) (le_trans (abs_nonneg _) herr)) hr
    (CBall.mk (RBall.exact (Real.pi / 2)) ⟨vim, rim, hrim⟩).Contains (invAtanImagAbove y) := by
  have hy_ge : yLo ≤ y := by linarith [(abs_sub_le_iff.mp hy).2]
  have hy0_ge : yLo ≤ by_.v := by linarith [by_.hr]
  have hlip := halfLog_ratio_lip_gt_one hlo_gt hy_ge hy0_ge
  have hden_pos : 0 < gap * (gap + 2) := by positivity
  have hden_le : gap * (gap + 2) ≤ (yLo - 1) * (yLo + 1) := by nlinarith
  have hbound : |(1 / 2 : ℝ) * Real.log ((y + 1) / (y - 1)) -
      (1 / 2 : ℝ) * Real.log ((by_.v + 1) / (by_.v - 1))| ≤ by_.r / (gap * (gap + 2)) :=
    le_trans hlip (div_le_div₀ by_.hr hy hden_pos hden_le)
  constructor
  · simp [RBall.exact_contains_iff, invAtanImagAbove]
  · refine RBall.ofRounded (vExact := (1 / 2 : ℝ) * Real.log ((by_.v + 1) / (by_.v - 1)))
      (rExact := by_.r / (gap * (gap + 2))) ?_ herr hr
    simpa [invAtanImagAbove] using hbound

/-- Sound directed-rounding enclosure for `atan(y · i)` on the lower imaginary cut (`y < -1`),
    using outward-rounded upper endpoint `y0 + ry ≤ yHi < -1` and `0 < gap ≤ -yHi - 1`. -/
theorem CBall.atan_imagCut_below_sound {by_ : RBall} {y yHi gap vim err rim : ℝ}
    (hy : by_.Contains y)
    (hhi_lt : yHi < -1) (hhi_ge : by_.v + by_.r ≤ yHi)
    (hgap_pos : 0 < gap) (hgap_le : gap ≤ -yHi - 1)
    (herr : |vim - (1 / 2 : ℝ) * Real.log ((by_.v + 1) / (by_.v - 1))| ≤ err)
    (hr : by_.r / (gap * (gap + 2)) + err ≤ rim) :
    let hden : 0 < gap * (gap + 2) := by positivity
    let hrim : 0 ≤ rim :=
      le_trans (add_nonneg (div_nonneg by_.hr hden.le) (le_trans (abs_nonneg _) herr)) hr
    (CBall.mk (RBall.exact (-(Real.pi / 2))) ⟨vim, rim, hrim⟩).Contains (invAtanImagBelow y) := by
  have hy_le : y ≤ yHi := by linarith [(abs_sub_le_iff.mp hy).1]
  have hy0_le : by_.v ≤ yHi := by linarith [by_.hr]
  have hlip := halfLog_ratio_lip_lt_neg_one hhi_lt hy_le hy0_le
  have hden_pos : 0 < gap * (gap + 2) := by positivity
  have hden_le : gap * (gap + 2) ≤ (-yHi - 1) * (-yHi + 1) := by nlinarith
  have hbound : |(1 / 2 : ℝ) * Real.log ((y + 1) / (y - 1)) -
      (1 / 2 : ℝ) * Real.log ((by_.v + 1) / (by_.v - 1))| ≤ by_.r / (gap * (gap + 2)) :=
    le_trans hlip (div_le_div₀ by_.hr hy hden_pos hden_le)
  constructor
  · simp [RBall.exact_contains_iff, invAtanImagBelow]
  · refine RBall.ofRounded (vExact := (1 / 2 : ℝ) * Real.log ((by_.v + 1) / (by_.v - 1)))
      (rExact := by_.r / (gap * (gap + 2))) ?_ herr hr
    simpa [invAtanImagBelow] using hbound

end Eml.Ball
