/-
  Machine-checked soundness of trigonometric, argument-reduction, and
  closed-image ball rules in `lib/eml/ball-elem.ts` and `lib/eml/ball-engine.ts`:

    1. `qWrap` (`ball-engine.ts:85-91, 974-978`): exact rational periodicity
       wrapping `q mod 2 ∈ [-1, 1)` preserving `exp(a + i q π)` and restoring
       the lower-cut principal logarithm `lowerLog (exp(a + i q π))`.
    2. `axisTrig` (`ball-engine.ts:675-681, 870-893, 911-939`): exact axis
       `π/2`-multiple trig values `(axisCos, axisSin)`, `exp(a + i k π/2)`, and
       exact-zero axis rotation on `CBall` (including magnitude-preserving `ln A`).
    3. `fastCosSin` (`ball-elem.ts:259-321`): quadrant range reduction
       `θ = q·(π/2) + r`, reduction error bound `ε_θ + |q|·ε_π + ε_r`, alternating
       Taylor remainder bounds for `cos` and `sin` on `|h| ≤ 1`, exact and noisy
       `3^s` double-angle error amplification, and directed-rounding `CBall`
       enclosure.
    4. `fastAtan2` (`ball-elem.ts:348-406`): scale invariance, quadrant & octant
       formulas for `Complex.arg (x + i y)`, tiny-`y/x` shortcut bound, exact
       float-seeded rotation `tan(θ - θ₀) = num / den` with branch-cut sign
       check ruling out `2π` wraparound, perturbation/Taylor error bounds, and
       directed-rounding `RBall` enclosure.
    5. `applyMeanings` Rule R and Rule I (`ball-engine.ts:1525-1619`): exact
       real-axis (`Im(f z) = 0`) and imaginary-axis (`Re(f z) = 0`) theorems
       for all library functions, plus `CBall` / `ContainsAny` soundness when
       snapping a zero-containing component to `RBall.exact 0`.

  Zero `sorry`, zero custom axioms.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Eml.BallSoundness
import Eml.BallElemSoundness
import Eml.BallInvSoundness
import Eml.BallSeriesSoundness

namespace Eml.Ball

open Eml

private theorem abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [sub_eq_add_neg]
  simpa [abs_neg] using abs_add_le a (-b)

/-! ### 1. `qWrap`: quadrant / periodicity wrapping (`ball-engine.ts:85-91, 974-978`) -/

/-- Wrapped numerator for `q = n / d` (`d > 0`):
    `((n + d) mod (2d)) - d ∈ [-d, d)`. -/
def qWrapNum (n : ℤ) (d : ℕ) : ℤ :=
  (n + (d : ℤ)) % (2 * (d : ℤ)) - (d : ℤ)

/-- Wrapped rational `q mod 2 ∈ [-1, 1)` for `q = n / d` (`d > 0`). -/
def qWrapRat (n : ℤ) (d : ℕ) : ℚ :=
  (qWrapNum n d : ℚ) / (d : ℚ)

/-- Rational `qWrap` on `ℚ`: `q mod 2 ∈ [-1, 1)`. -/
def qWrap (q : ℚ) : ℚ :=
  qWrapRat q.num q.den

theorem qWrapNum_bounds {n : ℤ} {d : ℕ} (hd : 0 < d) :
    -(d : ℤ) ≤ qWrapNum n d ∧ qWrapNum n d < (d : ℤ) := by
  have hd_pos : (0 : ℤ) < 2 * (d : ℤ) := by positivity
  have h0 : 0 ≤ (n + (d : ℤ)) % (2 * (d : ℤ)) := Int.emod_nonneg _ hd_pos.ne'
  have hlt : (n + (d : ℤ)) % (2 * (d : ℤ)) < 2 * (d : ℤ) := Int.emod_lt_of_pos _ hd_pos
  unfold qWrapNum
  omega

theorem qWrapRat_mem_Ico {n : ℤ} {d : ℕ} (hd : 0 < d) :
    (-1 : ℝ) ≤ (qWrapRat n d : ℝ) ∧ (qWrapRat n d : ℝ) < 1 := by
  have hb := qWrapNum_bounds (n := n) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 : -(d : ℝ) ≤ (qWrapNum n d : ℝ) := by exact_mod_cast hb.1
  have h2 : (qWrapNum n d : ℝ) < (d : ℝ) := by exact_mod_cast hb.2
  have hcast : ((qWrapRat n d : ℚ) : ℝ) = (qWrapNum n d : ℝ) / (d : ℝ) := by
    simp [qWrapRat]
  rw [hcast]
  constructor
  · rw [le_div_iff₀ hd_pos]; linarith
  · rw [div_lt_iff₀ hd_pos]; linarith

theorem qWrap_mem_Ico (q : ℚ) : (-1 : ℚ) ≤ qWrap q ∧ qWrap q < 1 := by
  have hb := qWrapNum_bounds (n := q.num) q.pos
  have hd_pos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
  have h1 : -(q.den : ℚ) ≤ (qWrapNum q.num q.den : ℚ) := by exact_mod_cast hb.1
  have h2 : (qWrapNum q.num q.den : ℚ) < (q.den : ℚ) := by exact_mod_cast hb.2
  unfold qWrap qWrapRat
  constructor
  · rw [le_div_iff₀ hd_pos]; linarith
  · rw [div_lt_iff₀ hd_pos]; linarith

/-- Explicit shift by an even integer: `qWrapRat n d = n / d - 2 * ((n + d) / (2 * d))`. -/
theorem qWrapRat_eq_sub_two_mul {n : ℤ} {d : ℕ} (hd : 0 < d) :
    qWrapRat n d = (n : ℚ) / (d : ℚ) - 2 * (((n + (d : ℤ)) / (2 * (d : ℤ)) : ℤ) : ℚ) := by
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdiv : (2 * (d : ℤ)) * ((n + (d : ℤ)) / (2 * (d : ℤ))) +
      (n + (d : ℤ)) % (2 * (d : ℤ)) = n + (d : ℤ) := Int.mul_ediv_add_emod _ _
  have hdivQ : (2 * (d : ℚ)) * (((n + (d : ℤ)) / (2 * (d : ℤ)) : ℤ) : ℚ) +
      (((n + (d : ℤ)) % (2 * (d : ℤ)) : ℤ) : ℚ) = (n : ℚ) + (d : ℚ) := by
    exact_mod_cast hdiv
  unfold qWrapRat qWrapNum
  push_cast
  field_simp [hd_ne]
  linarith

theorem qWrap_eq_sub_two_mul (q : ℚ) :
    ∃ k : ℤ, qWrap q = q - 2 * (k : ℚ) := by
  refine ⟨(q.num + (q.den : ℤ)) / (2 * (q.den : ℤ)), ?_⟩
  unfold qWrap
  rw [qWrapRat_eq_sub_two_mul q.pos, Rat.num_div_den]

theorem qWrap_eq_self_iff {q : ℚ} : qWrap q = q ↔ (-1 : ℚ) ≤ q ∧ q < 1 := by
  constructor
  · intro h
    rw [← h]
    exact qWrap_mem_Ico q
  · rintro ⟨h1, h2⟩
    obtain ⟨k, hk⟩ := qWrap_eq_sub_two_mul q
    have hmem := qWrap_mem_Ico q
    have hk_bounds : -1 < (k : ℚ) ∧ (k : ℚ) < 1 := by
      constructor <;> linarith
    have hk0 : k = 0 := by
      have hk1 : (-1 : ℤ) < k := by exact_mod_cast hk_bounds.1
      have hk2 : k < (1 : ℤ) := by exact_mod_cast hk_bounds.2
      omega
    subst hk0
    simpa using hk

theorem qWrap_idem (q : ℚ) : qWrap (qWrap q) = qWrap q :=
  qWrap_eq_self_iff.mpr (qWrap_mem_Ico q)

/-- `Complex.exp` is invariant under `qWrap`:
    `exp(a + i · (qWrapRat n d) · π) = exp(a + i · (n / d) · π)`. -/
theorem exp_qWrap_eq (a : ℂ) {n : ℤ} {d : ℕ} (hd : 0 < d) :
    Complex.exp (a + ((qWrapRat n d : ℝ) * Real.pi : ℂ) * Complex.I) =
      Complex.exp (a + (((n : ℝ) / (d : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) := by
  set k : ℤ := (n + (d : ℤ)) / (2 * (d : ℤ))
  have hq : (qWrapRat n d : ℝ) = (n : ℝ) / (d : ℝ) - 2 * (k : ℝ) := by
    have := congrArg ((↑) : ℚ → ℝ) (qWrapRat_eq_sub_two_mul (n := n) hd)
    simpa [k] using this
  have hsplit : a + ((qWrapRat n d : ℝ) * Real.pi : ℂ) * Complex.I =
      (a + (((n : ℝ) / (d : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) -
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hq]
    push_cast
    ring
  rw [hsplit, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- Exact lower-cut logarithm after `qWrap` (`ball-engine.ts:974-978`):
    `lowerLog (exp(a + i · (n / d) · π)) = a + i · (qWrapRat n d) · π` for real `a`. -/
theorem lowerLog_exp_qWrap (a : ℝ) {n : ℤ} {d : ℕ} (hd : 0 < d) :
    lowerLog (Complex.exp ((a : ℂ) + (((n : ℝ) / (d : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I)) =
      (a : ℂ) + ((qWrapRat n d : ℝ) * Real.pi : ℂ) * Complex.I := by
  rw [← exp_qWrap_eq (a : ℂ) hd]
  have hmem := qWrapRat_mem_Ico (n := n) hd
  have him : ((a : ℂ) + ((qWrapRat n d : ℝ) * Real.pi : ℂ) * Complex.I).im =
      (qWrapRat n d : ℝ) * Real.pi := by
    simp
  apply lowerLog_exp
  · rw [him]
    nlinarith [Real.pi_pos]
  · rw [him]
    nlinarith [Real.pi_pos]

/-- `qWrap` form of `lowerLog_exp_qWrap` on `q : ℚ`. -/
theorem lowerLog_exp_qWrap_rat (a : ℝ) (q : ℚ) :
    lowerLog (Complex.exp ((a : ℂ) + ((q : ℝ) * Real.pi : ℂ) * Complex.I)) =
      (a : ℂ) + ((qWrap q : ℝ) * Real.pi : ℂ) * Complex.I := by
  have hcast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    have := congrArg ((↑) : ℚ → ℝ) q.num_div_den
    simpa using this.symm
  unfold qWrap
  have h := lowerLog_exp_qWrap a q.pos (n := q.num)
  simpa [← hcast] using h

/-! ### 2. `axisTrig`: exact axis `π/2`-multiple reductions (`ball-engine.ts:675-681, 911-939`) -/

/-- Exact cosine of `k · π / 2` for `k : ℤ` (`axisTrig` in `ball-engine.ts:680`). -/
def axisCos (k : ℤ) : ℝ :=
  match k % 4 with
  | 0 => 1
  | 2 => -1
  | _ => 0

/-- Exact sine of `k · π / 2` for `k : ℤ` (`axisTrig` in `ball-engine.ts:680`). -/
def axisSin (k : ℤ) : ℝ :=
  match k % 4 with
  | 1 => 1
  | 3 => -1
  | _ => 0

theorem axisCos_sq_add_axisSin_sq (k : ℤ) : axisCos k ^ 2 + axisSin k ^ 2 = 1 := by
  unfold axisCos axisSin
  have hm0 : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
  have hm4 : k % 4 < 4 := Int.emod_lt_of_pos k (by norm_num)
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h <;>
    simp [h]

theorem real_cos_int_mul_pi_div_two (k : ℤ) :
    Real.cos ((k : ℝ) * (Real.pi / 2)) = axisCos k := by
  have hdiv : 4 * (k / 4) + k % 4 = k := Int.mul_ediv_add_emod k 4
  have hangle : (k : ℝ) * (Real.pi / 2) =
      ((k % 4 : ℤ) : ℝ) * (Real.pi / 2) + ((k / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
    have hcast : (k : ℝ) = 4 * ((k / 4 : ℤ) : ℝ) + ((k % 4 : ℤ) : ℝ) := by exact_mod_cast hdiv.symm
    rw [hcast]
    ring
  rw [hangle, Real.cos_periodic.int_mul (k / 4) (((k % 4 : ℤ) : ℝ) * (Real.pi / 2))]
  have hm0 : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
  have hm4 : k % 4 < 4 := Int.emod_lt_of_pos k (by norm_num)
  unfold axisCos
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]
  · rw [h]
    have h3 : (((3 : ℤ) : ℝ) * (Real.pi / 2)) = (Real.pi / 2) + Real.pi := by
      push_cast; ring
    rw [h3, Real.cos_add_pi]
    simp

theorem real_sin_int_mul_pi_div_two (k : ℤ) :
    Real.sin ((k : ℝ) * (Real.pi / 2)) = axisSin k := by
  have hdiv : 4 * (k / 4) + k % 4 = k := Int.mul_ediv_add_emod k 4
  have hangle : (k : ℝ) * (Real.pi / 2) =
      ((k % 4 : ℤ) : ℝ) * (Real.pi / 2) + ((k / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
    have hcast : (k : ℝ) = 4 * ((k / 4 : ℤ) : ℝ) + ((k % 4 : ℤ) : ℝ) := by exact_mod_cast hdiv.symm
    rw [hcast]
    ring
  rw [hangle, Real.sin_periodic.int_mul (k / 4) (((k % 4 : ℤ) : ℝ) * (Real.pi / 2))]
  have hm0 : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
  have hm4 : k % 4 < 4 := Int.emod_lt_of_pos k (by norm_num)
  unfold axisSin
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]
  · rw [h]
    have h3 : (((3 : ℤ) : ℝ) * (Real.pi / 2)) = (Real.pi / 2) + Real.pi := by
      push_cast; ring
    rw [h3, Real.sin_add_pi]
    simp

/-- When `d ∣ 2 * n` (`d > 0`), `((n / d) * π)` is `(k * (π / 2))` for `k = (2 * n) / d`,
    matching `axisTrig` in `ball-engine.ts:678-680`. -/
theorem axisTrig_of_rat_div {n : ℤ} {d : ℕ} (hd : 0 < d) (hdvd : (d : ℤ) ∣ 2 * n) :
    let k : ℤ := (2 * n) / (d : ℤ)
    Real.cos (((n : ℝ) / (d : ℝ)) * Real.pi) = axisCos k ∧
    Real.sin (((n : ℝ) / (d : ℝ)) * Real.pi) = axisSin k := by
  intro k
  have hk_eq : (k : ℤ) * (d : ℤ) = 2 * n := Int.ediv_mul_cancel hdvd
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hcast : (k : ℝ) * (d : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hk_eq
  have hangle : ((n : ℝ) / (d : ℝ)) * Real.pi = (k : ℝ) * (Real.pi / 2) := by
    field_simp [hd_ne]
    linarith
  rw [hangle]
  exact ⟨real_cos_int_mul_pi_div_two k, real_sin_int_mul_pi_div_two k⟩

/-- Exact complex exponential on an axis angle:
    `exp(a + i · k π / 2) = exp(a) · axisCos k + i · exp(a) · axisSin k`. -/
theorem exp_axis_eq (a : ℝ) (k : ℤ) :
    Complex.exp ((a : ℂ) + ((k : ℝ) * (Real.pi / 2) : ℂ) * Complex.I) =
      ((Real.exp a * axisCos k : ℝ) : ℂ) + ((Real.exp a * axisSin k : ℝ) : ℂ) * Complex.I := by
  have hcast : ((k : ℝ) * (Real.pi / 2) : ℂ) = (((k : ℝ) * (Real.pi / 2) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [Complex.exp_add, ← Complex.ofReal_exp, hcast, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    real_cos_int_mul_pi_div_two k, real_sin_int_mul_pi_div_two k]
  push_cast
  ring

/-- Helper: axis-signed real ball (`0 ↦ exact 0`, `1 ↦ b`, `-1 ↦ b.neg`). -/
noncomputable def RBall.axisScale (b : RBall) (u : ℝ) : RBall :=
  if u = 0 then RBall.exact 0 else if u < 0 then b.neg else b

theorem RBall.axisScale_contains {b : RBall} {x u : ℝ}
    (hx : b.Contains x) (hu : u = 0 ∨ u = 1 ∨ u = -1) :
    (b.axisScale u).Contains (x * u) := by
  rcases hu with rfl | rfl | rfl
  · simp [RBall.axisScale, RBall.exact_contains_iff]
  · simp only [RBall.axisScale, one_ne_zero, ↓reduceIte, not_lt.mpr zero_le_one, mul_one]
    exact hx
  · simp only [RBall.axisScale, neg_eq_zero, one_ne_zero, ↓reduceIte, Left.neg_neg_iff, zero_lt_one,
      mul_neg, mul_one]
    exact RBall.neg_sound hx

private theorem axisCos_cases (k : ℤ) : axisCos k = 0 ∨ axisCos k = 1 ∨ axisCos k = -1 := by
  unfold axisCos
  split <;> simp

private theorem axisSin_cases (k : ℤ) : axisSin k = 0 ∨ axisSin k = 1 ∨ axisSin k = -1 := by
  unfold axisSin
  split <;> simp

/-- Exact point case of `axisTrig` (`a = 0`, `ball-engine.ts:928-930`):
    `exp(i · k π / 2)` is exactly enclosed with zero radius on both parts. -/
theorem CBall.axisTrig_exact_sound (k : ℤ) :
    (CBall.exact ⟨axisCos k, axisSin k⟩).Contains
      (Complex.exp (((k : ℝ) * (Real.pi / 2) : ℂ) * Complex.I)) := by
  have h := exp_axis_eq 0 k
  simp only [Complex.ofReal_zero, zero_add, Real.exp_zero, one_mul] at h
  rw [h, CBall.exact_contains_iff]
  apply Complex.ext <;> simp

/-- Directed-rounding `axisTrig` enclosure for `exp(a + i · k π / 2)` (`ball-engine.ts:926-938`):
    the zero axis component stays `RBall.exact 0`, and the nonzero axis component gets `±bm`. -/
theorem CBall.axisTrig_exp_sound {ba : RBall} {a mHat err rHat : ℝ} (k : ℤ)
    (ha : ba.Contains a)
    (herr : |mHat - Real.exp ba.v| ≤ err)
    (hr : Real.exp ba.v * expStretchFactor ba.r + err ≤ rHat) :
    let hr0 : 0 ≤ rHat :=
      le_trans (add_nonneg (mul_nonneg (Real.exp_pos _).le (expStretchFactor_nonneg ba.hr))
        (le_trans (abs_nonneg _) herr)) hr
    let bm : RBall := ⟨mHat, rHat, hr0⟩
    (CBall.mk (bm.axisScale (axisCos k)) (bm.axisScale (axisSin k))).Contains
      (Complex.exp ((a : ℂ) + ((k : ℝ) * (Real.pi / 2) : ℂ) * Complex.I)) := by
  intro hr0 bm
  have hexp_a : bm.Contains (Real.exp a) := by
    refine RBall.ofRounded (vExact := Real.exp ba.v) (rExact := Real.exp ba.v * expStretchFactor ba.r)
      ?_ herr hr
    have hnorm := norm_exp_sub_exp_le_stretchFactor (c := (ba.v : ℂ)) (δ := ((a - ba.v : ℝ) : ℂ))
      (d := ba.r) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha)
    have hadd : (ba.v : ℂ) + ((a - ba.v : ℝ) : ℂ) = (a : ℂ) := by push_cast; ring
    rw [hadd, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm
  have heq := exp_axis_eq a k
  rw [heq]
  constructor
  · have hre : (((Real.exp a * axisCos k : ℝ) : ℂ) +
        ((Real.exp a * axisSin k : ℝ) : ℂ) * Complex.I).re = Real.exp a * axisCos k := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    rw [hre]
    exact RBall.axisScale_contains hexp_a (axisCos_cases k)
  · have him : (((Real.exp a * axisCos k : ℝ) : ℂ) +
        ((Real.exp a * axisSin k : ℝ) : ℂ) * Complex.I).im = Real.exp a * axisSin k := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
        Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re]
    rw [him]
    exact RBall.axisScale_contains hexp_a (axisSin_cases k)

/-- Exact-magnitude `axisTrig` rotation (`exp(ln A + i · k π / 2) = A · i^k`, `ball-engine.ts:912-923`):
    preserves `mag`'s exactness and puts `RBall.exact 0` on the zero axis component. -/
theorem CBall.axisTrig_mag_sound {bmag : RBall} {A : ℝ} (hA : 0 < A) (hmag : bmag.Contains A)
    (k : ℤ) :
    (CBall.mk (bmag.axisScale (axisCos k)) (bmag.axisScale (axisSin k))).Contains
      (Complex.exp ((Real.log A : ℂ) + ((k : ℝ) * (Real.pi / 2) : ℂ) * Complex.I)) := by
  have heq := exp_axis_eq (Real.log A) k
  rw [Real.exp_log hA] at heq
  rw [heq]
  constructor
  · have hre : (((A * axisCos k : ℝ) : ℂ) +
        ((A * axisSin k : ℝ) : ℂ) * Complex.I).re = A * axisCos k := by simp
    rw [hre]
    exact RBall.axisScale_contains hmag (axisCos_cases k)
  · have him : (((A * axisCos k : ℝ) : ℂ) +
        ((A * axisSin k : ℝ) : ℂ) * Complex.I).im = A * axisSin k := by simp
    rw [him]
    exact RBall.axisScale_contains hmag (axisSin_cases k)

/-! ### 3. `fastCosSin`: range reduction, Taylor tail, double-angle propagation (`ball-elem.ts:259-321`) -/

/-- Exact quadrant reduction (`ball-elem.ts:294-298, 319`):
    if `θ = q · (π/2) + r`, then
    `cos θ = axisCos q · cos r - axisSin q · sin r` and
    `sin θ = axisSin q · cos r + axisCos q · sin r`. -/
theorem cos_sin_quadrant_reduce {θ r : ℝ} {q : ℤ} (h : θ = (q : ℝ) * (Real.pi / 2) + r) :
    Real.cos θ = axisCos q * Real.cos r - axisSin q * Real.sin r ∧
    Real.sin θ = axisSin q * Real.cos r + axisCos q * Real.sin r := by
  rw [h, Real.cos_add, Real.sin_add,
    real_cos_int_mul_pi_div_two q, real_sin_int_mul_pi_div_two q]
  constructor <;> ring

/-- Quadrant reduction error bound (`ball-elem.ts:305-307`):
    if `|THat - θ| ≤ ε_θ`, `|halfPiHat - π/2| ≤ ε_π`, and `|rHat - (THat - q · halfPiHat)| ≤ ε_r`,
    then `|rHat - (θ - q · (π/2))| ≤ ε_θ + |q| · ε_π + ε_r`. -/
theorem reduceAngle_err_le {θ THat halfPiHat rHat ε_θ ε_π ε_r : ℝ} (q : ℤ)
    (hT : |THat - θ| ≤ ε_θ)
    (hpi : |halfPiHat - Real.pi / 2| ≤ ε_π)
    (hr : |rHat - (THat - (q : ℝ) * halfPiHat)| ≤ ε_r) :
    |rHat - (θ - (q : ℝ) * (Real.pi / 2))| ≤ ε_θ + |(q : ℝ)| * ε_π + ε_r := by
  have hsplit : rHat - (θ - (q : ℝ) * (Real.pi / 2)) =
      (rHat - (THat - (q : ℝ) * halfPiHat)) + (THat - θ) -
        (q : ℝ) * (halfPiHat - Real.pi / 2) := by ring
  rw [hsplit]
  have h1 := abs_sub_le_add_abs ((rHat - (THat - (q : ℝ) * halfPiHat)) + (THat - θ))
    ((q : ℝ) * (halfPiHat - Real.pi / 2))
  have h2 := abs_add_le (rHat - (THat - (q : ℝ) * halfPiHat)) (THat - θ)
  rw [abs_mul] at h1
  have h3 : |(q : ℝ)| * |halfPiHat - Real.pi / 2| ≤ |(q : ℝ)| * ε_π :=
    mul_le_mul_of_nonneg_left hpi (abs_nonneg _)
  linarith

/-- Global 1-Lipschitz bound for `Real.cos`: `|cos a - cos b| ≤ |a - b|`. -/
theorem abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two]
  have hsin1 : |Real.sin ((a + b) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hsin2 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have hmul : 2 * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)| ≤ 2 * 1 * |(a - b) / 2| := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hsin1 (by norm_num)) hsin2 (abs_nonneg _) (by norm_num)
  have hrhs : 2 * 1 * |(a - b) / 2| = |a - b| := by
    rw [mul_one, abs_div, abs_two]; ring
  linarith

/-- Global 1-Lipschitz bound for `Real.sin`: `|sin a - sin b| ≤ |a - b|`. -/
theorem abs_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
  have hcos : |Real.cos ((a + b) / 2)| ≤ 1 := Real.abs_cos_le_one _
  have hsin : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have hmul : 2 * |Real.sin ((a - b) / 2)| * |Real.cos ((a + b) / 2)| ≤ 2 * |(a - b) / 2| * 1 := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hsin (by norm_num)) hcos (abs_nonneg _) (by positivity)
  have hrhs : 2 * |(a - b) / 2| * 1 = |a - b| := by
    rw [mul_one, abs_div, abs_two]; ring
  linarith

/-- Partial sum of `cos h` (`ball-elem.ts:274-283`). -/
noncomputable def cosPartial (h : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * h ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)

/-- Partial sum of `sin h` (`ball-elem.ts:275-283`). -/
noncomputable def sinPartial (h : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * h ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)

private theorem cos_hasSum_even (h : ℝ) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * h ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) (Real.cos h) := by
  have hsum_cm1 : Summable (fun n : ℕ => (cosm1Coeff n : ℂ) * (h : ℂ) ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => |h| ^ n / (Nat.factorial n : ℝ))
      (Real.summable_pow_div_factorial |h|) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    unfold cosm1Coeff
    split_ifs
    · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by exact_mod_cast Nat.factorial_pos n), one_div_mul_eq_div]
    · simp; positivity
  have h1 : HasSum (fun n : ℕ => (cosm1Coeff n : ℂ) * (h : ℂ) ^ n) (Complex.cos (h : ℂ) - 1) := by
    rw [← powerSeries_cosm1 (h : ℂ)]
    exact hsum_cm1.hasSum
  have hre := Complex.reCLM.hasSum h1
  have hre_eq : Complex.reCLM (Complex.cos (h : ℂ) - 1) = Real.cos h - 1 := by
    simp [← Complex.ofReal_cos]
  rw [hre_eq] at hre
  have h0 : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else cosm1Coeff n * h ^ n) (Real.cos h) := by
    have hs0 : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 := by
      simpa using (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
    have hadd := hs0.add hre
    have hsum1 : (1 : ℝ) + (Real.cos h - 1) = Real.cos h := by ring
    rw [hsum1] at hadd
    refine hadd.congr_fun fun n => ?_
    cases n with
    | zero => simp [cosm1Coeff]
    | succ m =>
      simp [Complex.reCLM_apply, ← Complex.ofReal_pow]
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := by
    intro a b hab; dsimp at hab; omega
  have hcomp : HasSum ((fun n : ℕ => if n = 0 then (1 : ℝ) else cosm1Coeff n * h ^ n) ∘
      (fun k : ℕ => 2 * k)) (Real.cos h) := by
    refine (Function.Injective.hasSum_iff hinj ?_).mpr h0
    intro n hn
    cases n with
    | zero => exfalso; exact hn ⟨0, rfl⟩
    | succ m =>
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have hodd : ¬ (2 ≤ m + 1 ∧ (m + 1) % 2 = 0) := by
        intro ⟨_, hev⟩; apply hn; exact ⟨(m + 1) / 2, by dsimp only; omega⟩
      rw [if_neg hne, cosm1Coeff, if_neg hodd, zero_mul]
  refine hcomp.congr_fun fun k => ?_
  dsimp only [Function.comp_apply]
  cases k with
  | zero => simp
  | succ m =>
    have hne : 2 * (m + 1) ≠ 0 := by omega
    have hcond : 2 ≤ 2 * (m + 1) ∧ (2 * (m + 1)) % 2 = 0 := by omega
    rw [if_neg hne, cosm1Coeff, if_pos hcond, show 2 * (m + 1) / 2 = m + 1 by omega]
    ring

private theorem sin_hasSum_odd (h : ℝ) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * h ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) (Real.sin h) := by
  have hsum_sin : Summable (fun n : ℕ => (sinCoeff n : ℂ) * (h : ℂ) ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => |h| ^ n / (Nat.factorial n : ℝ))
      (Real.summable_pow_div_factorial |h|) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    unfold sinCoeff
    split_ifs
    · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by exact_mod_cast Nat.factorial_pos n), one_div_mul_eq_div]
    · simp; positivity
  have h1 : HasSum (fun n : ℕ => (sinCoeff n : ℂ) * (h : ℂ) ^ n) (Complex.sin (h : ℂ)) := by
    rw [← powerSeries_sin (h : ℂ)]
    exact hsum_sin.hasSum
  have hre := Complex.reCLM.hasSum h1
  have hre_eq : Complex.reCLM (Complex.sin (h : ℂ)) = Real.sin h := by
    simp [← Complex.ofReal_sin]
  rw [hre_eq] at hre
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro a b hab; dsimp at hab; omega
  have hcomp : HasSum ((fun n : ℕ => Complex.reCLM ((sinCoeff n : ℂ) * (h : ℂ) ^ n)) ∘
      (fun k : ℕ => 2 * k + 1)) (Real.sin h) := by
    refine (Function.Injective.hasSum_iff hinj ?_).mpr hre
    intro n hn
    have hev : n % 2 ≠ 1 := by
      intro h1; apply hn; exact ⟨n / 2, by dsimp only; omega⟩
    rw [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
      sinCoeff, if_neg hev, zero_mul]
  refine hcomp.congr_fun fun k => ?_
  dsimp only [Function.comp_apply]
  have hodd : (2 * k + 1) % 2 = 1 := by omega
  rw [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
    sinCoeff, if_pos hodd, show (2 * k + 1) / 2 = k by omega]
  ring

/-- Alternating Taylor remainder bound for `Real.cos` on `|h| ≤ 1` (`ball-elem.ts:265, 278-283`):
    `|cos h - cosPartial h N| ≤ |h|^(2N) / (2N)!`. -/
theorem cos_taylor_tail_le {h : ℝ} (hh : |h| ≤ 1) (N : ℕ) :
    |Real.cos h - cosPartial h N| ≤ |h| ^ (2 * N) / (Nat.factorial (2 * N) : ℝ) := by
  let a : ℕ → ℝ := fun k => |h| ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)
  have hnn : ∀ k, 0 ≤ a k := fun k => by positivity
  have hanti : Antitone a := by
    refine antitone_nat_of_succ_le fun k => ?_
    dsimp only [a]
    have hpow : |h| ^ (2 * (k + 1)) ≤ |h| ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg h) _) (by nlinarith [abs_nonneg h])
    have hfac : (Nat.factorial (2 * k) : ℝ) ≤ (Nat.factorial (2 * (k + 1)) : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : 2 * k ≤ 2 * (k + 1))
    exact div_le_div₀ (pow_nonneg (abs_nonneg h) _) hpow (by exact_mod_cast Nat.factorial_pos (2 * k)) hfac
  have hsum : HasSum (fun k => (-1 : ℝ) ^ k * a k) (Real.cos h) := by
    refine (cos_hasSum_even h).congr_fun fun k => ?_
    dsimp only [a]
    rw [← abs_pow, abs_of_nonneg (by rw [pow_mul]; positivity)]
    ring
  have hbd := alternating_series_tail_le hanti hnn hsum N
  have hpart : (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k) = cosPartial h N := by
    unfold cosPartial
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [a]
    rw [← abs_pow, abs_of_nonneg (by rw [pow_mul]; positivity)]
    ring
  simpa [hpart, a] using hbd

/-- Alternating Taylor remainder bound for `Real.sin` on `|h| ≤ 1` (`ball-elem.ts:265, 278-283`):
    `|sin h - sinPartial h N| ≤ |h|^(2N+1) / (2N+1)!`. -/
theorem sin_taylor_tail_le {h : ℝ} (hh : |h| ≤ 1) (N : ℕ) :
    |Real.sin h - sinPartial h N| ≤ |h| ^ (2 * N + 1) / (Nat.factorial (2 * N + 1) : ℝ) := by
  let a : ℕ → ℝ := fun k => |h| ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)
  have hnn : ∀ k, 0 ≤ a k := fun k => by positivity
  have hanti : Antitone a := by
    refine antitone_nat_of_succ_le fun k => ?_
    dsimp only [a]
    have hpow : |h| ^ (2 * (k + 1) + 1) ≤ |h| ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg h) _) (by nlinarith [abs_nonneg h])
    have hfac : (Nat.factorial (2 * k + 1) : ℝ) ≤ (Nat.factorial (2 * (k + 1) + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : 2 * k + 1 ≤ 2 * (k + 1) + 1)
    exact div_le_div₀ (pow_nonneg (abs_nonneg h) _) hpow
      (by exact_mod_cast Nat.factorial_pos (2 * k + 1)) hfac
  rcases le_total 0 h with hh0 | hh0
  · have hsum : HasSum (fun k => (-1 : ℝ) ^ k * a k) (Real.sin h) := by
      refine (sin_hasSum_odd h).congr_fun fun k => ?_
      dsimp only [a]
      rw [abs_of_nonneg hh0]
      ring
    have hbd := alternating_series_tail_le hanti hnn hsum N
    have hpart : (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k) = sinPartial h N := by
      unfold sinPartial
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [a]
      rw [abs_of_nonneg hh0]
      ring
    simpa [hpart, a] using hbd
  · have hsum : HasSum (fun k => (-1 : ℝ) ^ k * a k) (Real.sin (-h)) := by
      refine (sin_hasSum_odd (-h)).congr_fun fun k => ?_
      dsimp only [a]
      rw [abs_of_nonpos hh0]
      ring
    have hbd := alternating_series_tail_le hanti hnn hsum N
    have hpart : (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k) = -sinPartial h N := by
      unfold sinPartial
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [a]
      rw [abs_of_nonpos hh0, neg_pow h (2 * k + 1),
        show (-1 : ℝ) ^ (2 * k + 1) = -1 by simp [pow_succ, pow_mul]]
      ring
    rw [Real.sin_neg, hpart, show -Real.sin h - -sinPartial h N = -(Real.sin h - sinPartial h N) by ring,
      abs_neg] at hbd
    exact hbd

/-- Double-angle step `(c, s) ↦ (c² - s², 2 c s)` (`ball-elem.ts:284-289`). -/
def doubleAngleStep (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 ^ 2 - p.2 ^ 2, 2 * p.1 * p.2)

/-- Exact double-angle halving identity (`ball-elem.ts:272, 284-290`):
    iterating `doubleAngleStep` `s` times from `(cos(r / 2^s), sin(r / 2^s))`
    recovers `(cos r, sin r)`. -/
theorem cos_sin_halving_iter (r : ℝ) (s : ℕ) :
    doubleAngleStep^[s] (Real.cos (r / (2 : ℝ) ^ s), Real.sin (r / (2 : ℝ) ^ s)) =
      (Real.cos r, Real.sin r) := by
  induction s generalizing r with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply]
    have hstep : doubleAngleStep (Real.cos (r / (2 : ℝ) ^ (s + 1)), Real.sin (r / (2 : ℝ) ^ (s + 1))) =
        (Real.cos (r / (2 : ℝ) ^ s), Real.sin (r / (2 : ℝ) ^ s)) := by
      unfold doubleAngleStep
      have harg : r / (2 : ℝ) ^ s = 2 * (r / (2 : ℝ) ^ (s + 1)) := by
        rw [pow_succ]
        have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
        field_simp [h2]
      rw [harg, Real.cos_two_mul', Real.sin_two_mul]
      ext <;> ring
    rw [hstep]
    exact ih r

/-- Single noisy double-angle error step (`ball-elem.ts:266`):
    if `|cHat - cos θ| ≤ e`, `|sHat - sin θ| ≤ e`, and `e ≤ 1 / 16`
    (so `2 * (√2 + e) ≤ 3`), then the rounded double-angle step with
    rounding error `≤ δ` satisfies error `≤ 3 * e + δ`. -/
theorem double_angle_step_err {θ cHat sHat cNext sNext e δ : ℝ}
    (he : 0 ≤ e) (he_small : e ≤ 1 / 16)
    (hc : |cHat - Real.cos θ| ≤ e) (hs : |sHat - Real.sin θ| ≤ e)
    (hc_next : |cNext - (cHat ^ 2 - sHat ^ 2)| ≤ δ)
    (hs_next : |sNext - 2 * cHat * sHat| ≤ δ) :
    |cNext - Real.cos (2 * θ)| ≤ 3 * e + δ ∧
    |sNext - Real.sin (2 * θ)| ≤ 3 * e + δ := by
  have hcs_sum : |Real.cos θ| + |Real.sin θ| ≤ Real.sqrt 2 := by
    have hsq : (|Real.cos θ| + |Real.sin θ|) ^ 2 ≤ 2 := by
      have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have h2 : 2 * |Real.cos θ| * |Real.sin θ| ≤ Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
        have : 0 ≤ (|Real.cos θ| - |Real.sin θ|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (Real.cos θ), sq_abs (Real.sin θ)]
      nlinarith [sq_abs (Real.cos θ), sq_abs (Real.sin θ)]
    rw [← Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact Real.sqrt_le_sqrt hsq
  have hsqrt2 : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hcoeff : 2 * (|Real.cos θ| + |Real.sin θ| + e) ≤ 3 := by
    linarith
  have hc_abs : |cHat| ≤ |Real.cos θ| + e := by
    have h1 := abs_add_le (Real.cos θ) (cHat - Real.cos θ)
    have h2 : Real.cos θ + (cHat - Real.cos θ) = cHat := by ring
    rw [h2] at h1
    linarith
  have hs_abs : |sHat| ≤ |Real.sin θ| + e := by
    have h1 := abs_add_le (Real.sin θ) (sHat - Real.sin θ)
    have h2 : Real.sin θ + (sHat - Real.sin θ) = sHat := by ring
    rw [h2] at h1
    linarith
  constructor
  · have hcos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
    have hdiff : (cHat ^ 2 - sHat ^ 2) - Real.cos (2 * θ) =
        (cHat - Real.cos θ) * (cHat + Real.cos θ) - (sHat - Real.sin θ) * (sHat + Real.sin θ) := by
      rw [hcos2]; ring
    have hc_sum : |cHat + Real.cos θ| ≤ 2 * |Real.cos θ| + e := by
      have h1 := abs_add_le (cHat - Real.cos θ) (2 * Real.cos θ)
      have h2 : (cHat - Real.cos θ) + 2 * Real.cos θ = cHat + Real.cos θ := by ring
      rw [h2, abs_mul, abs_two] at h1
      linarith
    have hs_sum : |sHat + Real.sin θ| ≤ 2 * |Real.sin θ| + e := by
      have h1 := abs_add_le (sHat - Real.sin θ) (2 * Real.sin θ)
      have h2 : (sHat - Real.sin θ) + 2 * Real.sin θ = sHat + Real.sin θ := by ring
      rw [h2, abs_mul, abs_two] at h1
      linarith
    have herr_sq : |(cHat ^ 2 - sHat ^ 2) - Real.cos (2 * θ)| ≤ 3 * e := by
      rw [hdiff]
      calc |(cHat - Real.cos θ) * (cHat + Real.cos θ) - (sHat - Real.sin θ) * (sHat + Real.sin θ)|
          ≤ |(cHat - Real.cos θ) * (cHat + Real.cos θ)| +
            |(sHat - Real.sin θ) * (sHat + Real.sin θ)| := abs_sub_le_add_abs _ _
        _ = |cHat - Real.cos θ| * |cHat + Real.cos θ| +
            |sHat - Real.sin θ| * |sHat + Real.sin θ| := by rw [abs_mul, abs_mul]
        _ ≤ e * (2 * |Real.cos θ| + e) + e * (2 * |Real.sin θ| + e) :=
            add_le_add
              (mul_le_mul hc hc_sum (abs_nonneg _) he)
              (mul_le_mul hs hs_sum (abs_nonneg _) he)
        _ = e * (2 * (|Real.cos θ| + |Real.sin θ| + e)) := by ring
        _ ≤ e * 3 := mul_le_mul_of_nonneg_left hcoeff he
        _ = 3 * e := by ring
    have htri : |cNext - Real.cos (2 * θ)| ≤
        |cNext - (cHat ^ 2 - sHat ^ 2)| + |(cHat ^ 2 - sHat ^ 2) - Real.cos (2 * θ)| := by
      have : cNext - Real.cos (2 * θ) =
          (cNext - (cHat ^ 2 - sHat ^ 2)) + ((cHat ^ 2 - sHat ^ 2) - Real.cos (2 * θ)) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  · have hsin2 : Real.sin (2 * θ) = 2 * Real.cos θ * Real.sin θ := by
      rw [Real.sin_two_mul]; ring
    have hdiff : 2 * cHat * sHat - Real.sin (2 * θ) =
        2 * (cHat * (sHat - Real.sin θ) + Real.sin θ * (cHat - Real.cos θ)) := by
      rw [hsin2]; ring
    have herr_mul : |2 * cHat * sHat - Real.sin (2 * θ)| ≤ 3 * e := by
      rw [hdiff, abs_mul, abs_two]
      have h1 : |cHat * (sHat - Real.sin θ) + Real.sin θ * (cHat - Real.cos θ)| ≤
          |cHat| * |sHat - Real.sin θ| + |Real.sin θ| * |cHat - Real.cos θ| := by
        simpa [abs_mul] using abs_add_le (cHat * (sHat - Real.sin θ)) (Real.sin θ * (cHat - Real.cos θ))
      have h2 : |cHat| * |sHat - Real.sin θ| + |Real.sin θ| * |cHat - Real.cos θ| ≤
          (|Real.cos θ| + e) * e + |Real.sin θ| * e :=
        add_le_add
          (mul_le_mul hc_abs hs (abs_nonneg _) (add_nonneg (abs_nonneg _) he))
          (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
      have h3 : 2 * ((|Real.cos θ| + e) * e + |Real.sin θ| * e) =
          e * (2 * (|Real.cos θ| + |Real.sin θ| + e)) := by ring
      nlinarith
    have htri : |sNext - Real.sin (2 * θ)| ≤
        |sNext - 2 * cHat * sHat| + |2 * cHat * sHat - Real.sin (2 * θ)| := by
      have : sNext - Real.sin (2 * θ) =
          (sNext - 2 * cHat * sHat) + (2 * cHat * sHat - Real.sin (2 * θ)) := by ring
      rw [this]; exact abs_add_le _ _
    linarith

/-- Iterated noisy double-angle error amplification (`ball-elem.ts:266-267`):
    after `s` rounded double-angle steps, error grows at most to `3^s · e₀ + ((3^s - 1)/2) · δ`
    (hence `≤ 3^s · (e₀ + δ)`). -/
theorem double_angle_noisy_err {r e₀ δ : ℝ} {cHat sHat : ℕ → ℝ}
    (he₀ : 0 ≤ e₀) (hδ : 0 ≤ δ) (s : ℕ)
    (hc0 : |cHat 0 - Real.cos (r / (2 : ℝ) ^ s)| ≤ e₀)
    (hs0 : |sHat 0 - Real.sin (r / (2 : ℝ) ^ s)| ≤ e₀)
    (hstep : ∀ j < s, |cHat (j + 1) - (cHat j ^ 2 - sHat j ^ 2)| ≤ δ ∧
                      |sHat (j + 1) - 2 * cHat j * sHat j| ≤ δ)
    (hsmall : (3 : ℝ) ^ s * e₀ + ((3 : ℝ) ^ s - 1) / 2 * δ ≤ 1 / 16) :
    |cHat s - Real.cos r| ≤ (3 : ℝ) ^ s * e₀ + ((3 : ℝ) ^ s - 1) / 2 * δ ∧
    |sHat s - Real.sin r| ≤ (3 : ℝ) ^ s * e₀ + ((3 : ℝ) ^ s - 1) / 2 * δ := by
  let e : ℕ → ℝ := fun j => (3 : ℝ) ^ j * e₀ + ((3 : ℝ) ^ j - 1) / 2 * δ
  have he_nn : ∀ j, 0 ≤ e j := by
    intro j
    dsimp only [e]
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    exact add_nonneg (mul_nonneg (by positivity) he₀) (mul_nonneg (by linarith) hδ)
  have he_mono : ∀ j k, j ≤ k → e j ≤ e k := by
    intro j k hjk
    dsimp only [e]
    have hpow : (3 : ℝ) ^ j ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hjk
    nlinarith
  have he_succ : ∀ j, e (j + 1) = 3 * e j + δ := by
    intro j; dsimp only [e]; rw [pow_succ]; ring
  have hmain : ∀ j ≤ s,
      |cHat j - Real.cos ((2 : ℝ) ^ j * (r / (2 : ℝ) ^ s))| ≤ e j ∧
      |sHat j - Real.sin ((2 : ℝ) ^ j * (r / (2 : ℝ) ^ s))| ≤ e j := by
    intro j hjs
    induction j with
    | zero =>
      simpa [e] using And.intro hc0 hs0
    | succ j ih =>
      have ihj := ih (Nat.le_of_succ_le hjs)
      have hej_small : e j ≤ 1 / 16 := le_trans (he_mono j s (Nat.le_of_succ_le hjs)) hsmall
      have hst := hstep j hjs
      have hda := double_angle_step_err (he_nn j) hej_small ihj.1 ihj.2 hst.1 hst.2
      rw [← he_succ j] at hda
      have harg : (2 : ℝ) ^ (j + 1) * (r / (2 : ℝ) ^ s) = 2 * ((2 : ℝ) ^ j * (r / (2 : ℝ) ^ s)) := by
        rw [pow_succ]; ring
      simpa [harg] using hda
  have hres := hmain s le_rfl
  have h2s : (2 : ℝ) ^ s * (r / (2 : ℝ) ^ s) = r := by
    have hne : (2 : ℝ) ^ s ≠ 0 := by positivity
    field_simp [hne]
  simpa [e, h2s] using hres

/-- Combined `fastCosSin` soundness theorem (`ball-elem.ts:310-321`):
    combining quadrant reduction error `δ_r = ε_θ + |q| · ε_π + ε_r`, double-angle
    amplified error `e_s ≤ 3^s · (e₀ + δ)`, exact quadrant swap/negation, and
    final rounding `ε_out` bounds `|cOut - cos θ|` and `|sOut - sin θ|`. -/
theorem fastCosSin_err_le {θ THat halfPiHat rHat e₀ δ ε_θ ε_π ε_r ε_out : ℝ}
    {q : ℤ} {s : ℕ} {cHat sHat : ℕ → ℝ} {cOut sOut : ℝ}
    (he₀ : 0 ≤ e₀) (hδ : 0 ≤ δ)
    (hT : |THat - θ| ≤ ε_θ)
    (hpi : |halfPiHat - Real.pi / 2| ≤ ε_π)
    (hr : |rHat - (THat - (q : ℝ) * halfPiHat)| ≤ ε_r)
    (h0c : |cHat 0 - Real.cos (rHat / (2 : ℝ) ^ s)| ≤ e₀)
    (h0s : |sHat 0 - Real.sin (rHat / (2 : ℝ) ^ s)| ≤ e₀)
    (hstep : ∀ j < s, |cHat (j + 1) - (cHat j ^ 2 - sHat j ^ 2)| ≤ δ ∧
                      |sHat (j + 1) - 2 * cHat j * sHat j| ≤ δ)
    (hsmall : (3 : ℝ) ^ s * e₀ + ((3 : ℝ) ^ s - 1) / 2 * δ ≤ 1 / 16)
    (hcOut : |cOut - (axisCos q * cHat s - axisSin q * sHat s)| ≤ ε_out)
    (hsOut : |sOut - (axisSin q * cHat s + axisCos q * sHat s)| ≤ ε_out) :
    let δ_r := ε_θ + |(q : ℝ)| * ε_π + ε_r
    let e_s := (3 : ℝ) ^ s * e₀ + ((3 : ℝ) ^ s - 1) / 2 * δ
    |cOut - Real.cos θ| ≤ δ_r + e_s + ε_out ∧
    |sOut - Real.sin θ| ≤ δ_r + e_s + ε_out := by
  intro δ_r e_s
  set r : ℝ := θ - (q : ℝ) * (Real.pi / 2)
  have hr_err : |rHat - r| ≤ δ_r := reduceAngle_err_le q hT hpi hr
  have hda := double_angle_noisy_err he₀ hδ s h0c h0s hstep hsmall
  have hda1 : |cHat s - Real.cos rHat| ≤ e_s := hda.1
  have hda2 : |sHat s - Real.sin rHat| ≤ e_s := hda.2
  have hquad := cos_sin_quadrant_reduce (θ := θ) (r := r) (q := q) (by simp only [r]; ring)
  have hcos_r : |cHat s - Real.cos r| ≤ δ_r + e_s := by
    have htri : |cHat s - Real.cos r| ≤ |cHat s - Real.cos rHat| + |Real.cos rHat - Real.cos r| := by
      have : cHat s - Real.cos r = (cHat s - Real.cos rHat) + (Real.cos rHat - Real.cos r) := by ring
      rw [this]; exact abs_add_le _ _
    linarith [hda1, abs_cos_sub_cos_le rHat r]
  have hsin_r : |sHat s - Real.sin r| ≤ δ_r + e_s := by
    have htri : |sHat s - Real.sin r| ≤ |sHat s - Real.sin rHat| + |Real.sin rHat - Real.sin r| := by
      have : sHat s - Real.sin r = (sHat s - Real.sin rHat) + (Real.sin rHat - Real.sin r) := by ring
      rw [this]; exact abs_add_le _ _
    linarith [hda2, abs_sin_sub_sin_le rHat r]
  have hsum_unit : |axisCos q| + |axisSin q| = 1 := by
    rcases axisCos_cases q with hc0 | hc1 | hcm1 <;>
    rcases axisSin_cases q with hs0 | hs1 | hsm1
    all_goals
      have hsq := axisCos_sq_add_axisSin_sq q
      simp_all
  have hrot_c : |(axisCos q * cHat s - axisSin q * sHat s) - Real.cos θ| ≤ δ_r + e_s := by
    rw [hquad.1]
    have hdiff : (axisCos q * cHat s - axisSin q * sHat s) -
        (axisCos q * Real.cos r - axisSin q * Real.sin r) =
        axisCos q * (cHat s - Real.cos r) - axisSin q * (sHat s - Real.sin r) := by ring
    rw [hdiff]
    calc |axisCos q * (cHat s - Real.cos r) - axisSin q * (sHat s - Real.sin r)|
        ≤ |axisCos q * (cHat s - Real.cos r)| + |axisSin q * (sHat s - Real.sin r)| :=
            abs_sub_le_add_abs _ _
      _ = |axisCos q| * |cHat s - Real.cos r| + |axisSin q| * |sHat s - Real.sin r| := by
          rw [abs_mul, abs_mul]
      _ ≤ |axisCos q| * (δ_r + e_s) + |axisSin q| * (δ_r + e_s) :=
          add_le_add (mul_le_mul_of_nonneg_left hcos_r (abs_nonneg _))
                     (mul_le_mul_of_nonneg_left hsin_r (abs_nonneg _))
      _ = (|axisCos q| + |axisSin q|) * (δ_r + e_s) := by ring
      _ = δ_r + e_s := by rw [hsum_unit, one_mul]
  have hrot_s : |(axisSin q * cHat s + axisCos q * sHat s) - Real.sin θ| ≤ δ_r + e_s := by
    rw [hquad.2]
    have hdiff : (axisSin q * cHat s + axisCos q * sHat s) -
        (axisSin q * Real.cos r + axisCos q * Real.sin r) =
        axisSin q * (cHat s - Real.cos r) + axisCos q * (sHat s - Real.sin r) := by ring
    rw [hdiff]
    calc |axisSin q * (cHat s - Real.cos r) + axisCos q * (sHat s - Real.sin r)|
        ≤ |axisSin q * (cHat s - Real.cos r)| + |axisCos q * (sHat s - Real.sin r)| := abs_add_le _ _
      _ = |axisSin q| * |cHat s - Real.cos r| + |axisCos q| * |sHat s - Real.sin r| := by
          rw [abs_mul, abs_mul]
      _ ≤ |axisSin q| * (δ_r + e_s) + |axisCos q| * (δ_r + e_s) :=
          add_le_add (mul_le_mul_of_nonneg_left hcos_r (abs_nonneg _))
                     (mul_le_mul_of_nonneg_left hsin_r (abs_nonneg _))
      _ = (|axisCos q| + |axisSin q|) * (δ_r + e_s) := by ring
      _ = δ_r + e_s := by rw [hsum_unit, one_mul]
  constructor
  · have htri : |cOut - Real.cos θ| ≤
        |cOut - (axisCos q * cHat s - axisSin q * sHat s)| +
        |(axisCos q * cHat s - axisSin q * sHat s) - Real.cos θ| := by
      have : cOut - Real.cos θ =
          (cOut - (axisCos q * cHat s - axisSin q * sHat s)) +
          ((axisCos q * cHat s - axisSin q * sHat s) - Real.cos θ) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  · have htri : |sOut - Real.sin θ| ≤
        |sOut - (axisSin q * cHat s + axisCos q * sHat s)| +
        |(axisSin q * cHat s + axisCos q * sHat s) - Real.sin θ| := by
      have : sOut - Real.sin θ =
          (sOut - (axisSin q * cHat s + axisCos q * sHat s)) +
          ((axisSin q * cHat s + axisCos q * sHat s) - Real.sin θ) := by ring
      rw [this]; exact abs_add_le _ _
    linarith

/-- Directed-rounding ball enclosure for `(cos θ, sin θ)` (`cosSinBall` in `ball-engine.ts:431-438`). -/
theorem CBall.cosSin_sound {bθ : RBall} {θ cHat sHat err rHat : ℝ}
    (hθ : bθ.Contains θ)
    (hc : |cHat - Real.cos bθ.v| ≤ err)
    (hs : |sHat - Real.sin bθ.v| ≤ err)
    (hr : bθ.r + err ≤ rHat) :
    let hr0 : 0 ≤ rHat := le_trans (add_nonneg bθ.hr (le_trans (abs_nonneg _) hc)) hr
    (CBall.mk ⟨cHat, rHat, hr0⟩ ⟨sHat, rHat, hr0⟩).Contains ⟨Real.cos θ, Real.sin θ⟩ := by
  constructor
  · exact RBall.ofRounded (abs_cos_sub_cos_le θ bθ.v |>.trans hθ) hc hr
  · exact RBall.ofRounded (abs_sin_sub_sin_le θ bθ.v |>.trans hθ) hs hr

/-! ### 4. `fastAtan2`: octant/argument reduction, seed cut check, and enclosure (`ball-elem.ts:348-406`) -/

private theorem arg_eq_of_polar {z : ℂ} (hz : z ≠ 0) {θ : ℝ}
    (hlo : -Real.pi < θ) (hhi : θ ≤ Real.pi)
    (hre : ‖z‖ * Real.cos θ = z.re) (him : ‖z‖ * Real.sin θ = z.im) :
    Complex.arg z = θ := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcos_arg : ‖z‖ * Real.cos (Complex.arg z) = z.re := Complex.norm_mul_cos_arg z
  have hsin_arg : ‖z‖ * Real.sin (Complex.arg z) = z.im := Complex.norm_mul_sin_arg z
  have hcos_diff : Real.cos (Complex.arg z - θ) = 1 := by
    rw [Real.cos_sub]
    have hsq : ‖z‖ * ‖z‖ * (Real.cos (Complex.arg z) * Real.cos θ +
        Real.sin (Complex.arg z) * Real.sin θ) = ‖z‖ * ‖z‖ * 1 := by
      have h1 : ‖z‖ * ‖z‖ * (Real.cos (Complex.arg z) * Real.cos θ +
          Real.sin (Complex.arg z) * Real.sin θ) =
          (‖z‖ * Real.cos (Complex.arg z)) * (‖z‖ * Real.cos θ) +
          (‖z‖ * Real.sin (Complex.arg z)) * (‖z‖ * Real.sin θ) := by ring
      rw [h1, hcos_arg, hre, hsin_arg, him]
      have hnsq : ‖z‖ * ‖z‖ = z.re * z.re + z.im * z.im := by
        rw [← sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      rw [hnsq]; ring
    exact mul_left_cancel₀ (mul_ne_zero hnorm_pos.ne' hnorm_pos.ne') hsq
  have hsin_diff : Real.sin (Complex.arg z - θ) = 0 := by
    have hsq : Real.sin (Complex.arg z - θ) ^ 2 = 0 := by
      nlinarith [Real.cos_sq_add_sin_sq (Complex.arg z - θ), hcos_diff]
    exact sq_eq_zero_iff.mp hsq
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_diff
  have hcos_k : Real.cos ((k : ℝ) * Real.pi) = 1 := by simpa [hk] using hcos_diff
  have hk_even : Even k := by
    by_contra hodd
    rw [Real.cos_int_mul_pi] at hcos_k
    rcases Int.not_even_iff_odd.mp hodd with ⟨m, rfl⟩
    have hm1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
    rw [hm1] at hcos_k
    linarith
  obtain ⟨m, rfl⟩ := hk_even
  have harg_lo : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
  have harg_hi : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
  have hm_eq : Complex.arg z - θ = 2 * (m : ℝ) * Real.pi := by
    rw [← hk]; push_cast; ring
  have hm_bounds : -1 < (m : ℝ) ∧ (m : ℝ) < 1 := by
    constructor <;> nlinarith [Real.pi_pos]
  have hm0 : m = 0 := by
    have hm1 : (-1 : ℤ) < m := by exact_mod_cast hm_bounds.1
    have hm2 : m < (1 : ℤ) := by exact_mod_cast hm_bounds.2
    omega
  subst hm0
  simp at hm_eq
  linarith

/-- Positive scaling invariance of `Complex.arg` (`ball-elem.ts:352-353`):
    multiplying by `s > 0` (such as `10^(-top)`) leaves `atan2` unchanged. -/
theorem arg_scale_pos {s : ℝ} (hs : 0 < s) (z : ℂ) :
    Complex.arg ((s : ℂ) * z) = Complex.arg z :=
  Complex.arg_real_mul z hs

/-- Exact `atan2` formula in the right half-plane `x > 0`. -/
theorem arg_of_re_pos {x y : ℝ} (hx : 0 < x) :
    Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) = Real.arctan (y / x) := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz_ne : z ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [z] at this; linarith
  have hnorm : ‖z‖ = x * Real.sqrt (1 + (y / x) ^ 2) := by
    have hre : z.re = x := by simp [z]
    have him : z.im = y := by simp [z]
    have hinner : x ^ 2 + y ^ 2 = x ^ 2 * (1 + (y / x) ^ 2) := by
      field_simp [hx.ne']
    calc ‖z‖
        = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
            rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
      _ = Real.sqrt (x ^ 2 + y ^ 2) := by rw [hre, him]
      _ = Real.sqrt (x ^ 2 * (1 + (y / x) ^ 2)) := by rw [hinner]
      _ = Real.sqrt (x ^ 2) * Real.sqrt (1 + (y / x) ^ 2) := Real.sqrt_mul (sq_nonneg x) _
      _ = x * Real.sqrt (1 + (y / x) ^ 2) := by rw [Real.sqrt_sq hx.le]
  have hlo : -Real.pi < Real.arctan (y / x) := by
    linarith [Real.neg_pi_div_two_lt_arctan (y / x), Real.pi_pos]
  have hhi : Real.arctan (y / x) ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two (y / x), Real.pi_pos]
  apply arg_eq_of_polar hz_ne hlo hhi
  · rw [hnorm, Real.cos_arctan]
    have hsq : Real.sqrt (1 + (y / x) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    field_simp [hsq]
  · rw [hnorm, Real.sin_arctan]
    have hsq : Real.sqrt (1 + (y / x) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re]
    field_simp [hsq, hx.ne']

/-- Exact `atan2` formula in the second quadrant `x < 0, y > 0`:
    `arg(x + y i) = arctan(y / x) + π`. -/
theorem arg_of_re_neg_im_pos {x y : ℝ} (hx : x < 0) (hy : 0 < y) :
    Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) = Real.arctan (y / x) + Real.pi := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz_ne : z ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [z] at this; linarith
  have hnorm : ‖z‖ = (-x) * Real.sqrt (1 + (y / x) ^ 2) := by
    have hre : z.re = x := by simp [z]
    have him : z.im = y := by simp [z]
    have hinner : x ^ 2 + y ^ 2 = (-x) ^ 2 * (1 + (y / x) ^ 2) := by
      field_simp [hx.ne]
    calc ‖z‖
        = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
            rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
      _ = Real.sqrt (x ^ 2 + y ^ 2) := by rw [hre, him]
      _ = Real.sqrt ((-x) ^ 2 * (1 + (y / x) ^ 2)) := by rw [hinner]
      _ = Real.sqrt ((-x) ^ 2) * Real.sqrt (1 + (y / x) ^ 2) := Real.sqrt_mul (sq_nonneg (-x)) _
      _ = (-x) * Real.sqrt (1 + (y / x) ^ 2) := by rw [Real.sqrt_sq (by linarith)]
  have hneg : Real.arctan (y / x) < 0 := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono (div_neg_of_pos_of_neg hy hx)
  have hlo : -Real.pi < Real.arctan (y / x) + Real.pi := by
    linarith [Real.neg_pi_div_two_lt_arctan (y / x), Real.pi_pos]
  have hhi : Real.arctan (y / x) + Real.pi ≤ Real.pi := by linarith
  apply arg_eq_of_polar hz_ne hlo hhi
  · rw [hnorm, Real.cos_add_pi, Real.cos_arctan]
    have hsq : Real.sqrt (1 + (y / x) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    rw [mul_neg, mul_div_assoc', mul_comm (-x), mul_assoc, mul_div_cancel_left₀ _ hsq]
    ring
  · rw [hnorm, Real.sin_add_pi, Real.sin_arctan]
    have hsq : Real.sqrt (1 + (y / x) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re]
    rw [mul_neg, mul_div_assoc', mul_comm (-x), mul_assoc, mul_div_cancel_left₀ _ hsq]
    field_simp [hx.ne]

/-- Exact `atan2` formula in the third quadrant `x < 0, y < 0`:
    `arg(x + y i) = arctan(y / x) - π`. -/
theorem arg_of_re_neg_im_neg {x y : ℝ} (hx : x < 0) (hy : y < 0) :
    Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) = Real.arctan (y / x) - Real.pi := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz_ne : z ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [z] at this; linarith
  have hnorm : ‖z‖ = (-x) * Real.sqrt (1 + (y / x) ^ 2) := by
    have hre : z.re = x := by simp [z]
    have him : z.im = y := by simp [z]
    have hinner : x ^ 2 + y ^ 2 = (-x) ^ 2 * (1 + (y / x) ^ 2) := by
      field_simp [hx.ne]
    calc ‖z‖
        = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
            rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
      _ = Real.sqrt (x ^ 2 + y ^ 2) := by rw [hre, him]
      _ = Real.sqrt ((-x) ^ 2 * (1 + (y / x) ^ 2)) := by rw [hinner]
      _ = Real.sqrt ((-x) ^ 2) * Real.sqrt (1 + (y / x) ^ 2) := Real.sqrt_mul (sq_nonneg (-x)) _
      _ = (-x) * Real.sqrt (1 + (y / x) ^ 2) := by rw [Real.sqrt_sq (by linarith)]
  have hpos : 0 < Real.arctan (y / x) := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono (div_pos_of_neg_of_neg hy hx)
  have hlo : -Real.pi < Real.arctan (y / x) - Real.pi := by linarith
  have hhi : Real.arctan (y / x) - Real.pi ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two (y / x), Real.pi_pos]
  apply arg_eq_of_polar hz_ne hlo hhi
  · rw [hnorm, Real.cos_sub_pi, Real.cos_arctan]
    have hsq : Real.sqrt (1 + (y / x) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    rw [mul_neg, mul_div_assoc', mul_comm (-x), mul_assoc, mul_div_cancel_left₀ _ hsq]
    ring
  · rw [hnorm, Real.sin_sub_pi, Real.sin_arctan]
    have hsq : Real.sqrt (1 + (y / x) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re]
    rw [mul_neg, mul_div_assoc', mul_comm (-x), mul_assoc, mul_div_cancel_left₀ _ hsq]
    field_simp [hx.ne]

/-- Exact `atan2` on the positive imaginary axis (`y > 0`): `arg(y i) = π/2`. -/
theorem arg_of_re_zero_im_pos {y : ℝ} (hy : 0 < y) :
    Complex.arg ((y : ℂ) * Complex.I) = Real.pi / 2 := by
  rw [Complex.arg_real_mul Complex.I hy, Complex.arg_I]

/-- Exact `atan2` on the negative imaginary axis (`y < 0`): `arg(y i) = -π/2`. -/
theorem arg_of_re_zero_im_neg {y : ℝ} (hy : y < 0) :
    Complex.arg ((y : ℂ) * Complex.I) = -(Real.pi / 2) := by
  have hy_pos : 0 < -y := by linarith
  have heq : (y : ℂ) * Complex.I = ((-y : ℝ) : ℂ) * (-Complex.I) := by push_cast; ring
  rw [heq, Complex.arg_real_mul (-Complex.I) hy_pos, Complex.arg_neg_I]

/-- Octant reciprocal symmetry for `Real.arctan`:
    for `t > 0`, `arctan t + arctan (1 / t) = π / 2`. -/
theorem arctan_add_arctan_inv_pos {t : ℝ} (ht : 0 < t) :
    Real.arctan t + Real.arctan (1 / t) = Real.pi / 2 := by
  have h1 : 0 < Real.arctan t := by
    rw [← Real.arctan_zero]; exact Real.arctan_strictMono ht
  have h2 : Real.arctan t < Real.pi / 2 := Real.arctan_lt_pi_div_two t
  have htan : Real.tan (Real.pi / 2 - Real.arctan t) = 1 / t := by
    rw [Real.tan_pi_div_two_sub, Real.tan_arctan, one_div]
  have hat : Real.arctan (1 / t) = Real.pi / 2 - Real.arctan t := by
    rw [← htan]
    exact Real.arctan_tan (by linarith) (by linarith)
  linarith

/-- Octant reciprocal symmetry for `Real.arctan`:
    for `t < 0`, `arctan t + arctan (1 / t) = -π / 2`. -/
theorem arctan_add_arctan_inv_neg {t : ℝ} (ht : t < 0) :
    Real.arctan t + Real.arctan (1 / t) = -(Real.pi / 2) := by
  have h := arctan_add_arctan_inv_pos (by linarith : 0 < -t)
  rw [show 1 / (-t) = -(1 / t) by ring, Real.arctan_neg, Real.arctan_neg] at h
  linarith

/-- Sign correspondence of `Complex.arg (x + y i)` with `y ≠ 0`:
    `y > 0 → arg ∈ (0, π)` and `y < 0 → arg ∈ (-π, 0)`. -/
theorem arg_sign_of_im_ne_zero {x y : ℝ} (_hy : y ≠ 0) :
    (0 < y → 0 < Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) ∧
      Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) < Real.pi) ∧
    (y < 0 → -Real.pi < Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) ∧
      Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) < 0) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · constructor
    · intro hy_pos
      rw [arg_of_re_neg_im_pos hx hy_pos]
      have hneg : Real.arctan (y / x) < 0 := by
        rw [← Real.arctan_zero]
        exact Real.arctan_strictMono (div_neg_of_pos_of_neg hy_pos hx)
      exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (y / x)], by linarith⟩
    · intro hy_neg
      rw [arg_of_re_neg_im_neg hx hy_neg]
      have hpos : 0 < Real.arctan (y / x) := by
        rw [← Real.arctan_zero]
        exact Real.arctan_strictMono (div_pos_of_neg_of_neg hy_neg hx)
      exact ⟨by linarith, by linarith [Real.arctan_lt_pi_div_two (y / x)]⟩
  · constructor
    · intro hy_pos
      rw [show ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I = (y : ℂ) * Complex.I by simp,
        arg_of_re_zero_im_pos hy_pos]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · intro hy_neg
      rw [show ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I = (y : ℂ) * Complex.I by simp,
        arg_of_re_zero_im_neg hy_neg]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · constructor
    · intro hy_pos
      rw [arg_of_re_pos (y := y) hx]
      have hpos : 0 < Real.arctan (y / x) := by
        rw [← Real.arctan_zero]
        exact Real.arctan_strictMono (div_pos hy_pos hx)
      exact ⟨hpos, by linarith [Real.arctan_lt_pi_div_two (y / x), Real.pi_pos]⟩
    · intro hy_neg
      rw [arg_of_re_pos (y := y) hx]
      have hneg : Real.arctan (y / x) < 0 := by
        rw [← Real.arctan_zero]
        exact Real.arctan_strictMono (div_neg_of_neg_of_pos hy_neg hx)
      exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (y / x), Real.pi_pos], hneg⟩

/-- Tiny-`y/x` shortcut in `fastAtan2` (`ball-elem.ts:375`):
    for `x > 0`, `arg(x + y i) = arctan(y / x)` and `|arg(x + y i) - y / x| ≤ |y / x|³ / 3`. -/
theorem fastAtan2_tiny_ratio_err {x y : ℝ} (hx : 0 < x) :
    |Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) - y / x| ≤ |y / x| ^ 3 / 3 := by
  rw [arg_of_re_pos hx]
  have h := arctan_taylor_tail_le (y / x) 1
  norm_num at h
  exact h

/-- Exact float-seeded angle-rotation identity (`ball-elem.ts:354-356, 388-391`):
    for `z = x + y i ≠ 0` with `θ = Complex.arg z` and any seed `θ₀ : ℝ`,
    `y cos θ₀ - x sin θ₀ = ‖z‖ · sin(θ - θ₀)` and
    `x cos θ₀ + y sin θ₀ = ‖z‖ · cos(θ - θ₀)`.
    Consequently, if `x cos θ₀ + y sin θ₀ > 0`, then `cos(θ - θ₀) > 0` and
    `tan(θ - θ₀) = (y cos θ₀ - x sin θ₀) / (x cos θ₀ + y sin θ₀)`. -/
theorem fastAtan2_rot_tan_eq (x y θ₀ : ℝ) :
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    let θ : ℝ := Complex.arg z
    y * Real.cos θ₀ - x * Real.sin θ₀ = ‖z‖ * Real.sin (θ - θ₀) ∧
    x * Real.cos θ₀ + y * Real.sin θ₀ = ‖z‖ * Real.cos (θ - θ₀) := by
  intro z θ
  have hre : ‖z‖ * Real.cos θ = x := by
    have h := Complex.norm_mul_cos_arg z
    have hzre : z.re = x := by simp [z]
    rw [hzre] at h
    exact h
  have him : ‖z‖ * Real.sin θ = y := by
    have h := Complex.norm_mul_sin_arg z
    have hzim : z.im = y := by simp [z]
    rw [hzim] at h
    exact h
  constructor
  · calc y * Real.cos θ₀ - x * Real.sin θ₀
        = (‖z‖ * Real.sin θ) * Real.cos θ₀ - (‖z‖ * Real.cos θ) * Real.sin θ₀ := by rw [him, hre]
      _ = ‖z‖ * (Real.sin θ * Real.cos θ₀ - Real.cos θ * Real.sin θ₀) := by ring
      _ = ‖z‖ * Real.sin (θ - θ₀) := by rw [Real.sin_sub]
  · calc x * Real.cos θ₀ + y * Real.sin θ₀
        = (‖z‖ * Real.cos θ) * Real.cos θ₀ + (‖z‖ * Real.sin θ) * Real.sin θ₀ := by rw [hre, him]
      _ = ‖z‖ * (Real.cos θ * Real.cos θ₀ + Real.sin θ * Real.sin θ₀) := by ring
      _ = ‖z‖ * Real.cos (θ - θ₀) := by rw [Real.cos_sub]

/-- Branch-cut safety of `fastAtan2`'s seed + sign check (`ball-elem.ts:361-362, 404`):
    given `y ≠ 0`, a seed `θ₀ ∈ [-π, π]`, positive rotated denominator
    `den = x cos θ₀ + y sin θ₀ > 0`, if `θHat := θ₀ + arctan(num / den)` has the
    same strict sign as `y`, then `θHat` cannot wrap by `±2π` across the negative
    real cut: `θHat = Complex.arg (x + y i)` exactly. -/
theorem fastAtan2_seed_eq_arg {x y θ₀ : ℝ} (hy : y ≠ 0)
    (hθ₀_lo : -Real.pi ≤ θ₀) (hθ₀_hi : θ₀ ≤ Real.pi)
    (hden : 0 < x * Real.cos θ₀ + y * Real.sin θ₀)
    (hsign : (0 < y ∧ 0 < θ₀ + Real.arctan ((y * Real.cos θ₀ - x * Real.sin θ₀) /
        (x * Real.cos θ₀ + y * Real.sin θ₀))) ∨
      (y < 0 ∧ θ₀ + Real.arctan ((y * Real.cos θ₀ - x * Real.sin θ₀) /
        (x * Real.cos θ₀ + y * Real.sin θ₀)) < 0)) :
    θ₀ + Real.arctan ((y * Real.cos θ₀ - x * Real.sin θ₀) /
      (x * Real.cos θ₀ + y * Real.sin θ₀)) =
      Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  set θ : ℝ := Complex.arg z
  set num : ℝ := y * Real.cos θ₀ - x * Real.sin θ₀
  set den : ℝ := x * Real.cos θ₀ + y * Real.sin θ₀
  set δ : ℝ := Real.arctan (num / den)
  have hrot := fastAtan2_rot_tan_eq x y θ₀
  have hnorm_pos : 0 < ‖z‖ := by
    have hz_ne : z ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp [z] at this; exact hy this
    exact norm_pos_iff.mpr hz_ne
  have hcos_pos : 0 < Real.cos (θ - θ₀) := by
    have h2 : ‖z‖ * Real.cos (θ - θ₀) = den := hrot.2.symm
    nlinarith
  have htan_eq : Real.tan (θ - θ₀) = Real.tan δ := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_arctan]
    have hnum_eq : num = ‖z‖ * Real.sin (θ - θ₀) := hrot.1
    have hden_eq : den = ‖z‖ * Real.cos (θ - θ₀) := hrot.2
    rw [hnum_eq, hden_eq]
    field_simp [hnorm_pos.ne', hcos_pos.ne']
  have hsin_sub : Real.sin ((θ - θ₀) - δ) = 0 := by
    rw [Real.sin_sub]
    have hcos_δ : 0 < Real.cos δ := Real.cos_arctan _ ▸ by positivity
    have h1 : Real.sin (θ - θ₀) / Real.cos (θ - θ₀) = Real.sin δ / Real.cos δ := by
      simpa [Real.tan_eq_sin_div_cos] using htan_eq
    have h2 : Real.sin (θ - θ₀) * Real.cos δ = Real.sin δ * Real.cos (θ - θ₀) := by
      field_simp [hcos_pos.ne', hcos_δ.ne'] at h1
      linarith
    linarith
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_sub
  -- Check `cos ((θ - θ₀) - δ) > 0`, so `k` must be even (`k = 2m`).
  have hcos_sub_pos : 0 < Real.cos ((θ - θ₀) - δ) := by
    rw [Real.cos_sub]
    have hcos_δ : 0 < Real.cos δ := Real.cos_arctan _ ▸ by positivity
    have htan_eq' : Real.sin (θ - θ₀) * Real.cos δ = Real.sin δ * Real.cos (θ - θ₀) := by
      have h1 : Real.sin (θ - θ₀) / Real.cos (θ - θ₀) = Real.sin δ / Real.cos δ := by
        simpa [Real.tan_eq_sin_div_cos] using htan_eq
      field_simp [hcos_pos.ne', hcos_δ.ne'] at h1
      linarith
    have hprod : Real.cos (θ - θ₀) * Real.cos δ + Real.sin (θ - θ₀) * Real.sin δ =
        Real.cos δ / Real.cos (θ - θ₀) := by
      have hsq : Real.cos (θ - θ₀) ^ 2 + Real.sin (θ - θ₀) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq (θ - θ₀)
      field_simp [hcos_pos.ne']
      linear_combination Real.cos δ * hsq - Real.sin (θ - θ₀) * htan_eq'
    rw [hprod]
    exact div_pos hcos_δ hcos_pos
  have hk_even : Even k := by
    by_contra hodd
    rw [← hk] at hcos_sub_pos
    have hcos_k : Real.cos ((k : ℝ) * Real.pi) = (-1 : ℝ) ^ k := Real.cos_int_mul_pi k
    rcases Int.not_even_iff_odd.mp hodd with ⟨m, rfl⟩
    have hm1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    rw [hcos_k, hm1] at hcos_sub_pos
    linarith
  obtain ⟨m, rfl⟩ := hk_even
  have hm_eq : (θ₀ + δ) - θ = -(2 * (m : ℝ) * Real.pi) := by
    push_cast at hk
    linarith
  have hδ_lo : -(Real.pi / 2) < δ := Real.neg_pi_div_two_lt_arctan _
  have hδ_hi : δ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have harg_sign := arg_sign_of_im_ne_zero (x := x) hy
  have hm0 : m = 0 := by
    rcases hsign with ⟨hy_pos, hhat_pos⟩ | ⟨hy_neg, hhat_neg⟩
    · have hθ_bd := harg_sign.1 hy_pos
      have hm_bd : -(3 * Real.pi / 2) < 2 * (m : ℝ) * Real.pi ∧
          2 * (m : ℝ) * Real.pi < Real.pi := by
        constructor <;> linarith
      have hm_real : -1 < (m : ℝ) ∧ (m : ℝ) < 1 := by
        constructor <;> nlinarith [Real.pi_pos]
      have hm1 : (-1 : ℤ) < m := by exact_mod_cast hm_real.1
      have hm2 : m < (1 : ℤ) := by exact_mod_cast hm_real.2
      omega
    · have hθ_bd := harg_sign.2 hy_neg
      have hm_bd : -Real.pi < 2 * (m : ℝ) * Real.pi ∧
          2 * (m : ℝ) * Real.pi < 3 * Real.pi / 2 := by
        constructor <;> linarith
      have hm_real : -1 < (m : ℝ) ∧ (m : ℝ) < 1 := by
        constructor <;> nlinarith [Real.pi_pos]
      have hm1 : (-1 : ℤ) < m := by exact_mod_cast hm_real.1
      have hm2 : m < (1 : ℤ) := by exact_mod_cast hm_real.2
      omega
  subst hm0
  simp at hm_eq
  linarith

/-- Global 1-Lipschitz bound for `Real.arctan`: `|arctan a - arctan b| ≤ |a - b|`. -/
theorem abs_arctan_sub_arctan_le (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm a b, abs_sub_comm (Real.arctan a) (Real.arctan b)]
    exact this b a (le_of_not_ge hab)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := Real.arctan) (a := b) (b := a)
    (C := 1)
    (fun t _ => by
      have hd : HasDerivWithinAt Real.arctan (1 / (1 + t ^ 2)) (Set.Icc b a) t :=
        (Real.hasDerivAt_arctan t).hasDerivWithinAt
      simpa [one_div] using hd)
    (fun t _ => by
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : 0 < 1 + t ^ 2)]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg t]))
    a ⟨hab, le_rfl⟩
  rw [Real.norm_eq_abs, one_mul] at hmvt
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)]

/-- Quotient perturbation bound (`ball-elem.ts:388-391`):
    if `|numHat - num| ≤ ε_n`, `|denHat - den| ≤ ε_d`, `0 < dMin ≤ denHat`, and `0 < dEx ≤ den`,
    then `|numHat / denHat - num / den| ≤ (den * ε_n + |num| * ε_d) / (dMin * dEx)`. -/
theorem div_err_le {num numHat den denHat ε_n ε_d dMin dEx : ℝ}
    (hnum : |numHat - num| ≤ ε_n) (hden : |denHat - den| ≤ ε_d)
    (hdMin_pos : 0 < dMin) (hdMin : dMin ≤ denHat)
    (hdEx_pos : 0 < dEx) (hdEx : dEx ≤ den) :
    |numHat / denHat - num / den| ≤ (den * ε_n + |num| * ε_d) / (dMin * dEx) := by
  have hdenHat_pos : 0 < denHat := lt_of_lt_of_le hdMin_pos hdMin
  have hden_pos : 0 < den := lt_of_lt_of_le hdEx_pos hdEx
  have hsplit : numHat / denHat - num / den =
      (den * (numHat - num) - num * (denHat - den)) / (denHat * den) := by
    field_simp [hdenHat_pos.ne', hden_pos.ne']
    ring
  rw [hsplit, abs_div, abs_of_pos (mul_pos hdenHat_pos hden_pos)]
  have hnum_bd : |den * (numHat - num) - num * (denHat - den)| ≤ den * ε_n + |num| * ε_d := by
    calc |den * (numHat - num) - num * (denHat - den)|
        ≤ |den * (numHat - num)| + |num * (denHat - den)| := abs_sub_le_add_abs _ _
      _ = |den| * |numHat - num| + |num| * |denHat - den| := by rw [abs_mul, abs_mul]
      _ = den * |numHat - num| + |num| * |denHat - den| := by rw [abs_of_pos hden_pos]
      _ ≤ den * ε_n + |num| * ε_d :=
          add_le_add (mul_le_mul_of_nonneg_left hnum hden_pos.le)
                     (mul_le_mul_of_nonneg_left hden (abs_nonneg _))
  have hrhs_nn : 0 ≤ den * ε_n + |num| * ε_d :=
    add_nonneg (mul_nonneg hden_pos.le (le_trans (abs_nonneg _) hnum))
      (mul_nonneg (abs_nonneg _) (le_trans (abs_nonneg _) hden))
  exact div_le_div₀ hrhs_nn hnum_bd (mul_pos hdMin_pos hdEx_pos)
    (mul_le_mul hdMin hdEx hdEx_pos.le hdenHat_pos.le)

/-- Combined `fastAtan2` error bound (`ball-elem.ts:356-362, 388-405`):
    combines seed rotation quotient perturbation, `arctan` 1-Lipschitz bound,
    `arctan` Taylor truncation error, and final output rounding. -/
theorem fastAtan2_err_le {x y θ₀ numHat denHat tHat sHat θOut ε_n ε_d dMin dEx ε_t ε_sum ε_out : ℝ}
    (hy : y ≠ 0)
    (hθ₀_lo : -Real.pi ≤ θ₀) (hθ₀_hi : θ₀ ≤ Real.pi)
    (hdEx_pos : 0 < dEx) (hdEx : dEx ≤ x * Real.cos θ₀ + y * Real.sin θ₀)
    (hsign : (0 < y ∧ 0 < θ₀ + Real.arctan ((y * Real.cos θ₀ - x * Real.sin θ₀) /
        (x * Real.cos θ₀ + y * Real.sin θ₀))) ∨
      (y < 0 ∧ θ₀ + Real.arctan ((y * Real.cos θ₀ - x * Real.sin θ₀) /
        (x * Real.cos θ₀ + y * Real.sin θ₀)) < 0))
    (hnum : |numHat - (y * Real.cos θ₀ - x * Real.sin θ₀)| ≤ ε_n)
    (hden : |denHat - (x * Real.cos θ₀ + y * Real.sin θ₀)| ≤ ε_d)
    (hdMin_pos : 0 < dMin) (hdMin : dMin ≤ denHat)
    (ht : |tHat - numHat / denHat| ≤ ε_t)
    (hsum : |sHat - Real.arctan tHat| ≤ ε_sum)
    (hout : |θOut - (θ₀ + sHat)| ≤ ε_out) :
    let num := y * Real.cos θ₀ - x * Real.sin θ₀
    let den := x * Real.cos θ₀ + y * Real.sin θ₀
    |θOut - Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I)| ≤
      (den * ε_n + |num| * ε_d) / (dMin * dEx) + ε_t + ε_sum + ε_out := by
  intro num den
  have harg := fastAtan2_seed_eq_arg hy hθ₀_lo hθ₀_hi (lt_of_lt_of_le hdEx_pos hdEx) hsign
  rw [← harg]
  have hq := div_err_le hnum hden hdMin_pos hdMin hdEx_pos hdEx
  have hlip := abs_arctan_sub_arctan_le tHat (num / den)
  have ht_tri : |tHat - num / den| ≤ |tHat - numHat / denHat| + |numHat / denHat - num / den| := by
    have : tHat - num / den = (tHat - numHat / denHat) + (numHat / denHat - num / den) := by ring
    rw [this]; exact abs_add_le _ _
  have hs_tri : |sHat - Real.arctan (num / den)| ≤
      |sHat - Real.arctan tHat| + |Real.arctan tHat - Real.arctan (num / den)| := by
    have : sHat - Real.arctan (num / den) =
        (sHat - Real.arctan tHat) + (Real.arctan tHat - Real.arctan (num / den)) := by ring
    rw [this]; exact abs_add_le _ _
  have hout_tri : |(θ₀ + sHat) - (θ₀ + Real.arctan (num / den))| =
      |sHat - Real.arctan (num / den)| := by
    congr 1; ring
  have hfin : |θOut - (θ₀ + Real.arctan (num / den))| ≤
      |θOut - (θ₀ + sHat)| + |(θ₀ + sHat) - (θ₀ + Real.arctan (num / den))| := by
    have : θOut - (θ₀ + Real.arctan (num / den)) =
        (θOut - (θ₀ + sHat)) + ((θ₀ + sHat) - (θ₀ + Real.arctan (num / den))) := by ring
    rw [this]; exact abs_add_le _ _
  linarith

/-- Directed-rounding ball enclosure for `Complex.arg` (`atan2Ball` in `ball-engine.ts:470-473`)
    on an off-cut complex ball `b` (`0 < dist ≤ b.distZero`):
    reuses `CBall.ln_offCut_sound` since `(lowerLog z).im = Complex.arg z` off the negative real axis. -/
theorem CBall.atan2_offCut_sound {b : CBall} {dist vHat err rHat : ℝ} {z : ℂ}
    (hoff : b.OffCut) (hdpos : 0 < dist) (hdle : dist ≤ b.distZero)
    (hz : b.Contains z)
    (herr : |vHat - Complex.arg b.center| ≤ err)
    (hr : b.radSum / dist + err ≤ rHat) :
    let hr0 : 0 ≤ rHat :=
      le_trans (add_nonneg (div_nonneg b.radSum_nonneg hdpos.le) (le_trans (abs_nonneg _) herr)) hr
    (RBall.mk vHat rHat hr0).Contains (Complex.arg z) := by
  intro hr0
  have hnot_z : ¬ isNegReal z := b.not_isNegReal_of_offCut hoff hz
  have hcenter : b.Contains b.center :=
    ⟨by simp [RBall.Contains, CBall.center, b.re.hr],
     by simp [RBall.Contains, CBall.center, b.im.hr]⟩
  have hnot_c : ¬ isNegReal b.center := b.not_isNegReal_of_offCut hoff hcenter
  have him_c : (lowerLog b.center).im = Complex.arg b.center := by
    rw [lowerLog_eq_log_of_not_isNegReal hnot_c, Complex.log_im]
  have hln := CBall.ln_offCut_sound hoff hdpos hdle hz
    (vre := (lowerLog b.center).re) (erre := 0) (rre := b.radSum / dist)
    (vim := vHat) (erim := err) (rim := rHat)
    (by simp) (by rw [him_c]; exact herr) (by linarith) hr
  have him_z : (lowerLog z).im = Complex.arg z := by
    rw [lowerLog_eq_log_of_not_isNegReal hnot_z, Complex.log_im]
  simpa [him_z] using hln.2

/-! ### 5. `applyMeanings` Rule R and Rule I (`ball-engine.ts:1525-1619`) -/

/-- Principal complex `arsinh` (`AppAsin.lean:763`, `ball-engine.ts:1537, 1592`):
    `-i · invAsin (i · z)`. -/
noncomputable def invAsinh (z : ℂ) : ℂ :=
  -Complex.I * invAsin (Complex.I * z)

/-- Snapping a ball's imaginary part to `RBall.exact 0` preserves containment whenever
    the enclosed value has `w.im = 0` (`applyMeanings` Rule R, `ball-engine.ts:1566-1578`). -/
theorem CBall.snapImZero_sound {b : CBall} {w : ℂ}
    (hw : b.Contains w) (him : w.im = 0) :
    (CBall.mk b.re (RBall.exact 0)).Contains w :=
  ⟨hw.1, (RBall.exact_contains_iff 0 w.im).mpr him⟩

/-- Snapping a ball's real part to `RBall.exact 0` preserves containment whenever
    the enclosed value has `w.re = 0` (`applyMeanings` Rule I, `ball-engine.ts:1604-1616`). -/
theorem CBall.snapReZero_sound {b : CBall} {w : ℂ}
    (hw : b.Contains w) (hre : w.re = 0) :
    (CBall.mk (RBall.exact 0) b.im).Contains w :=
  ⟨(RBall.exact_contains_iff 0 w.re).mpr hre, hw.2⟩

/-- Candidate-list soundness for Rule R (`ball-engine.ts:1566-1578`):
    snapping `b.im` to `0` on every ball whose imaginary part contains `0`
    preserves `ContainsAny` when `w.im = 0`. -/
theorem ContainsAny_snapImZero {bs : List CBall} {w : ℂ}
    (hw : ContainsAny bs w) (him : w.im = 0) :
    ContainsAny (bs.map fun b =>
      if |b.im.v| ≤ b.im.r then CBall.mk b.re (RBall.exact 0) else b) w := by
  obtain ⟨b, hb_mem, hb_w⟩ := hw
  refine ⟨if |b.im.v| ≤ b.im.r then CBall.mk b.re (RBall.exact 0) else b,
    List.mem_map.mpr ⟨b, hb_mem, rfl⟩, ?_⟩
  split_ifs with h0
  · exact CBall.snapImZero_sound hb_w him
  · exact hb_w

/-- Candidate-list soundness for Rule I (`ball-engine.ts:1604-1616`):
    snapping `b.re` to `0` on every ball whose real part contains `0`
    preserves `ContainsAny` when `w.re = 0`. -/
theorem ContainsAny_snapReZero {bs : List CBall} {w : ℂ}
    (hw : ContainsAny bs w) (hre : w.re = 0) :
    ContainsAny (bs.map fun b =>
      if |b.re.v| ≤ b.re.r then CBall.mk (RBall.exact 0) b.im else b) w := by
  obtain ⟨b, hb_mem, hb_w⟩ := hw
  refine ⟨if |b.re.v| ≤ b.re.r then CBall.mk (RBall.exact 0) b.im else b,
    List.mem_map.mpr ⟨b, hb_mem, rfl⟩, ?_⟩
  split_ifs with h0
  · exact CBall.snapReZero_sound hb_w hre
  · exact hb_w

/-- Interval predicates checked in `applyMeanings` (`ball-engine.ts:1462-1466`):
    `nonNeg`, `absLeOne`, `absLtOne` imply their pointwise properties. -/
theorem RBall.nonNeg_of_contains {b : RBall} {x : ℝ} (h : 0 ≤ b.v - b.r) (hx : b.Contains x) :
    0 ≤ x := by
  have := (abs_sub_le_iff.mp hx).2
  linarith

theorem RBall.absLeOne_of_contains {b : RBall} {x : ℝ} (h : |b.v| + b.r ≤ 1) (hx : b.Contains x) :
    |x| ≤ 1 := by
  have h1 : |x| ≤ |b.v| + |x - b.v| := by
    have : x = b.v + (x - b.v) := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  have h2 : |x - b.v| ≤ b.r := hx
  linarith

theorem RBall.absLtOne_of_contains {b : RBall} {x : ℝ} (h : |b.v| + b.r < 1) (hx : b.Contains x) :
    |x| < 1 := by
  have h1 : |x| ≤ |b.v| + |x - b.v| := by
    have : x = b.v + (x - b.v) := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  have h2 : |x - b.v| ≤ b.r := hx
  linarith

/-! #### Exact real-axis preservation theorems (Rule R, `ball-engine.ts:1527-1565`) -/

theorem exp_ofReal_im (x : ℝ) : (Complex.exp (x : ℂ)).im = 0 := by
  rw [← Complex.ofReal_exp, Complex.ofReal_im]

theorem sin_ofReal_im (x : ℝ) : (Complex.sin (x : ℂ)).im = 0 := by
  rw [← Complex.ofReal_sin, Complex.ofReal_im]

theorem cos_ofReal_im (x : ℝ) : (Complex.cos (x : ℂ)).im = 0 := by
  rw [← Complex.ofReal_cos, Complex.ofReal_im]

theorem tan_ofReal_im (x : ℝ) : (Complex.tan (x : ℂ)).im = 0 := by
  rw [← Complex.ofReal_tan, Complex.ofReal_im]

theorem sinh_ofReal_im (x : ℝ) : (Complex.sinh (x : ℂ)).im = 0 := by
  rw [← Complex.ofReal_sinh, Complex.ofReal_im]

theorem cosh_ofReal_im (x : ℝ) : (Complex.cosh (x : ℂ)).im = 0 := by
  rw [← Complex.ofReal_cosh, Complex.ofReal_im]

theorem tanh_ofReal_im (x : ℝ) : (Complex.tanh (x : ℂ)).im = 0 := by
  rw [← Complex.ofReal_tanh, Complex.ofReal_im]

theorem invAtanh_ofReal_eq {x : ℝ} (hx : |x| < 1) :
    invAtanh (x : ℂ) = (((1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) : ℝ) : ℂ) := by
  have hlt := abs_lt.mp hx
  have hp : 0 < 1 + x := by linarith
  have hm : 0 < 1 - x := by linarith
  unfold invAtanh
  rw [show (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log hp.le, ← Complex.ofReal_log hm.le,
      ← Complex.ofReal_sub, ← Real.log_div hp.ne' hm.ne']
  push_cast
  ring

theorem invAtanh_ofReal_abs_lt_one_im {x : ℝ} (hx : |x| < 1) :
    (invAtanh (x : ℂ)).im = 0 := by
  rw [invAtanh_ofReal_eq hx, Complex.ofReal_im]

theorem invArctan_ofReal_eq (x : ℝ) :
    invArctan (x : ℂ) = (Real.arctan x : ℂ) := by
  have hnorm_p : ‖(1 : ℂ) + Complex.I * (x : ℂ)‖ = Real.sqrt (1 + x ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  have hnorm_m : ‖(1 : ℂ) - Complex.I * (x : ℂ)‖ = Real.sqrt (1 + x ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  have harg_p : Complex.arg ((1 : ℂ) + Complex.I * (x : ℂ)) = Real.arctan x := by
    have := arg_of_re_pos (x := 1) (y := x) zero_lt_one
    simpa [mul_comm Complex.I (x : ℂ)] using this
  have harg_m : Complex.arg ((1 : ℂ) - Complex.I * (x : ℂ)) = -Real.arctan x := by
    have := arg_of_re_pos (x := 1) (y := -x) zero_lt_one
    simpa [sub_eq_add_neg, mul_comm Complex.I (x : ℂ), Real.arctan_neg] using this
  have hy_eq : Complex.log (1 + Complex.I * (x : ℂ)) - Complex.log (1 - Complex.I * (x : ℂ)) =
      ((2 * Real.arctan x : ℝ) : ℂ) * Complex.I := by
    rw [Complex.log, Complex.log, hnorm_p, hnorm_m, harg_p, harg_m]
    push_cast
    ring
  unfold invArctan invAtanh
  rw [hy_eq]
  calc -Complex.I * (((2 * Real.arctan x : ℝ) : ℂ) * Complex.I / 2)
      = -(Complex.I * Complex.I) * ((2 * Real.arctan x : ℝ) : ℂ) / 2 := by ring
    _ = -(-1) * ((2 * Real.arctan x : ℝ) : ℂ) / 2 := by rw [Complex.I_mul_I]
    _ = (Real.arctan x : ℂ) := by push_cast; ring

theorem invArctan_ofReal_im (x : ℝ) : (invArctan (x : ℂ)).im = 0 := by
  rw [invArctan_ofReal_eq x, Complex.ofReal_im]

private theorem cpow_half_ofReal_nonneg_trig {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) ^ ((1 : ℂ) / 2)) = (Real.sqrt r : ℂ) := by
  rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hr, ← Real.sqrt_eq_rpow]

theorem sqrt_ofReal_nonneg_im {x : ℝ} (hx : 0 ≤ x) :
    (((x : ℂ) ^ ((1 : ℂ) / 2))).im = 0 := by
  rw [cpow_half_ofReal_nonneg_trig hx, Complex.ofReal_im]

theorem cpow_ofReal_pos_im {x y : ℝ} (hx : 0 < x) :
    (((x : ℂ) ^ (y : ℂ))).im = 0 := by
  rw [← Complex.ofReal_cpow hx.le, Complex.ofReal_im]

theorem lowerLog_ofReal_pos_im {x : ℝ} (hx : 0 < x) :
    (lowerLog (x : ℂ)).im = 0 := by
  rw [lowerLog_ofReal_pos hx, Complex.ofReal_im]

theorem invAsin_ofReal_eq {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    invAsin (x : ℂ) = (Real.arcsin x : ℂ) := by
  have h1m : 0 ≤ 1 - x := by linarith
  have h1p : 0 ≤ 1 + x := by linarith
  have hprod : ((1 - (x : ℂ)) ^ ((1 : ℂ) / 2) * (1 + (x : ℂ)) ^ ((1 : ℂ) / 2)) =
      (Real.sqrt (1 - x ^ 2) : ℂ) := by
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
        show (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) by push_cast; ring,
        cpow_half_ofReal_nonneg_trig h1m, cpow_half_ofReal_nonneg_trig h1p,
        ← Complex.ofReal_mul, ← Real.sqrt_mul h1m]
    congr 2
    ring
  have hexp : Complex.I * (x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) =
      Complex.exp ((Real.arcsin x : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.sin_arcsin h1 h2, Real.cos_arcsin x]
    ring
  unfold invAsin
  rw [hprod, hexp, Complex.log_exp]
  · rw [show -Complex.I * ((Real.arcsin x : ℂ) * Complex.I) =
        -(Complex.I * Complex.I) * (Real.arcsin x : ℂ) by ring, Complex.I_mul_I]
    ring
  · simp; linarith [Real.pi_pos, Real.neg_pi_div_two_le_arcsin x]
  · simp; linarith [Real.pi_pos, Real.arcsin_le_pi_div_two x]

theorem invAsin_ofReal_mem_Icc_im {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    (invAsin (x : ℂ)).im = 0 := by
  rw [invAsin_ofReal_eq h1 h2, Complex.ofReal_im]

theorem invAcos_ofReal_eq {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    invAcos (x : ℂ) = (Real.arccos x : ℂ) := by
  unfold invAcos
  rw [invAsin_ofReal_eq h1 h2, Real.arccos_eq_pi_div_two_sub_arcsin]
  push_cast
  ring

theorem invAcos_ofReal_mem_Icc_im {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    (invAcos (x : ℂ)).im = 0 := by
  rw [invAcos_ofReal_eq h1 h2, Complex.ofReal_im]

theorem invAsinh_ofReal_eq (x : ℝ) :
    invAsinh (x : ℂ) = (Real.arsinh x : ℂ) := by
  set p : ℂ := (1 - Complex.I * (x : ℂ)) ^ ((1 : ℂ) / 2)
  have hp_sq : p * p = 1 - Complex.I * (x : ℂ) := by
    have hne : 1 - Complex.I * (x : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    dsimp only [p]
    rw [← Complex.cpow_add _ _ hne]
    norm_num
  have harg : (1 + Complex.I * (x : ℂ)).arg ≠ Real.pi := by
    intro h
    have := (Complex.arg_eq_pi_iff.mp h).1
    simp at this
    linarith
  have hconj : (1 + Complex.I * (x : ℂ)) ^ ((1 : ℂ) / 2) = (starRingEnd ℂ) p := by
    have h := Complex.cpow_conj (1 + Complex.I * (x : ℂ)) ((1 : ℂ) / 2) harg
    have hc : (starRingEnd ℂ) ((1 : ℂ) / 2) = (1 : ℂ) / 2 := by
      rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
    have hc' : (starRingEnd ℂ) (1 + Complex.I * (x : ℂ)) = 1 - Complex.I * (x : ℂ) := by
      simp [Complex.conj_ofReal]
      ring
    rw [hc, hc'] at h
    exact h
  have hprod : (1 - Complex.I * (x : ℂ)) ^ ((1 : ℂ) / 2) *
      (1 + Complex.I * (x : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt (1 + x ^ 2) : ℂ) := by
    change p * (1 + Complex.I * (x : ℂ)) ^ ((1 : ℂ) / 2) = _
    rw [hconj, Complex.mul_conj]
    have hsq : Complex.normSq p ^ 2 = 1 + x ^ 2 := by
      rw [sq, ← Complex.normSq_mul, hp_sq, Complex.normSq_apply]
      simp [sq]
    congr 1
    rw [← hsq, Real.sqrt_sq (Complex.normSq_nonneg p)]
  have hpos_neg : 0 < -x + Real.sqrt (1 + x ^ 2) := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + x ^ 2 by positivity)
    have hn := Real.sqrt_nonneg (1 + x ^ 2)
    nlinarith
  have hpos_pos : 0 < x + Real.sqrt (1 + x ^ 2) := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + x ^ 2 by positivity)
    have hn := Real.sqrt_nonneg (1 + x ^ 2)
    nlinarith
  have hmul1 : (-x + Real.sqrt (1 + x ^ 2)) * (x + Real.sqrt (1 + x ^ 2)) = 1 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + x ^ 2 by positivity)
    nlinarith
  have hlog_neg : Real.log (-x + Real.sqrt (1 + x ^ 2)) = -Real.log (x + Real.sqrt (1 + x ^ 2)) := by
    rw [← Real.log_inv]
    congr 1
    field_simp [hpos_pos.ne']
    linarith
  unfold invAsinh invAsin
  have hI : Complex.I * (Complex.I * (x : ℂ)) = -(x : ℂ) := by
    rw [← mul_assoc, Complex.I_mul_I]; ring
  rw [hI, hprod]
  have hsum_real : -(x : ℂ) + (Real.sqrt (1 + x ^ 2) : ℂ) =
      ((-x + Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) := by push_cast; ring
  rw [hsum_real, ← Complex.ofReal_log hpos_neg.le, hlog_neg]
  calc -Complex.I * (-Complex.I * ((-Real.log (x + Real.sqrt (1 + x ^ 2)) : ℝ) : ℂ))
      = (Complex.I * Complex.I) * ((-Real.log (x + Real.sqrt (1 + x ^ 2)) : ℝ) : ℂ) := by ring
    _ = (-1) * ((-Real.log (x + Real.sqrt (1 + x ^ 2)) : ℝ) : ℂ) := by rw [Complex.I_mul_I]
    _ = (Real.arsinh x : ℂ) := by
        rw [Real.arsinh]; push_cast; ring

theorem invAsinh_ofReal_im (x : ℝ) : (invAsinh (x : ℂ)).im = 0 := by
  rw [invAsinh_ofReal_eq x, Complex.ofReal_im]

theorem cos_ofImag_im (y : ℝ) : (Complex.cos ((y : ℂ) * Complex.I)).im = 0 := by
  rw [Complex.cos_mul_I, ← Complex.ofReal_cosh, Complex.ofReal_im]

theorem cosh_ofImag_im (y : ℝ) : (Complex.cosh ((y : ℂ) * Complex.I)).im = 0 := by
  rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, Complex.ofReal_im]

/-! #### Exact imaginary-axis preservation theorems (Rule I, `ball-engine.ts:1580-1603`) -/

theorem sin_ofImag_re (y : ℝ) : (Complex.sin ((y : ℂ) * Complex.I)).re = 0 := by
  rw [Complex.sin_mul_I, ← Complex.ofReal_sinh]
  simp

theorem sinh_ofImag_re (y : ℝ) : (Complex.sinh ((y : ℂ) * Complex.I)).re = 0 := by
  rw [Complex.sinh_mul_I, ← Complex.ofReal_sin]
  simp

theorem tan_ofImag_re (y : ℝ) : (Complex.tan ((y : ℂ) * Complex.I)).re = 0 := by
  rw [Complex.tan_mul_I, ← Complex.ofReal_tanh]
  simp

theorem tanh_ofImag_re (y : ℝ) : (Complex.tanh ((y : ℂ) * Complex.I)).re = 0 := by
  rw [Complex.tanh_mul_I, ← Complex.ofReal_tan]
  simp

theorem invAsin_ofImag_eq (y : ℝ) :
    invAsin ((y : ℂ) * Complex.I) = (Real.arsinh y : ℂ) * Complex.I := by
  have h := invAsinh_ofReal_eq y
  unfold invAsinh at h
  have hmul := congrArg (Complex.I * ·) h
  dsimp only at hmul
  have hI : Complex.I * (-Complex.I * invAsin (Complex.I * (y : ℂ))) =
      invAsin (Complex.I * (y : ℂ)) := by
    calc Complex.I * (-Complex.I * invAsin (Complex.I * (y : ℂ)))
        = -(Complex.I * Complex.I) * invAsin (Complex.I * (y : ℂ)) := by ring
      _ = -(-1) * invAsin (Complex.I * (y : ℂ)) := by rw [Complex.I_mul_I]
      _ = invAsin (Complex.I * (y : ℂ)) := by ring
  rw [hI, mul_comm Complex.I (y : ℂ)] at hmul
  rw [hmul, mul_comm]

theorem invAsin_ofImag_re (y : ℝ) : (invAsin ((y : ℂ) * Complex.I)).re = 0 := by
  rw [invAsin_ofImag_eq y]
  simp

theorem invAtanh_ofImag_eq (y : ℝ) :
    invAtanh ((y : ℂ) * Complex.I) = (Real.arctan y : ℂ) * Complex.I := by
  have h := invArctan_ofReal_eq y
  unfold invArctan at h
  have hmul := congrArg (Complex.I * ·) h
  dsimp only at hmul
  have hI : Complex.I * (-Complex.I * invAtanh (Complex.I * (y : ℂ))) =
      invAtanh (Complex.I * (y : ℂ)) := by
    calc Complex.I * (-Complex.I * invAtanh (Complex.I * (y : ℂ)))
        = -(Complex.I * Complex.I) * invAtanh (Complex.I * (y : ℂ)) := by ring
      _ = -(-1) * invAtanh (Complex.I * (y : ℂ)) := by rw [Complex.I_mul_I]
      _ = invAtanh (Complex.I * (y : ℂ)) := by ring
  rw [hI, mul_comm Complex.I (y : ℂ)] at hmul
  rw [hmul, mul_comm]

theorem invAtanh_ofImag_re (y : ℝ) : (invAtanh ((y : ℂ) * Complex.I)).re = 0 := by
  rw [invAtanh_ofImag_eq y]
  simp

theorem invAsinh_ofImag_abs_le_one_re {y : ℝ} (hy : |y| ≤ 1) :
    (invAsinh ((y : ℂ) * Complex.I)).re = 0 := by
  have hbounds := abs_le.mp hy
  unfold invAsinh
  have hI : Complex.I * ((y : ℂ) * Complex.I) = ((-y : ℝ) : ℂ) := by
    rw [show Complex.I * ((y : ℂ) * Complex.I) = (Complex.I * Complex.I) * (y : ℂ) by ring,
      Complex.I_mul_I]
    push_cast; ring
  rw [hI, invAsin_ofReal_eq (by linarith) (by linarith), Real.arcsin_neg]
  simp

theorem invArctan_ofImag_abs_lt_one_re {y : ℝ} (hy : |y| < 1) :
    (invArctan ((y : ℂ) * Complex.I)).re = 0 := by
  unfold invArctan
  have hI : Complex.I * ((y : ℂ) * Complex.I) = ((-y : ℝ) : ℂ) := by
    rw [show Complex.I * ((y : ℂ) * Complex.I) = (Complex.I * Complex.I) * (y : ℂ) by ring,
      Complex.I_mul_I]
    push_cast; ring
  rw [hI, invAtanh_ofReal_eq (by simpa [abs_neg] using hy)]
  simp

theorem sqrt_ofReal_neg_re {x : ℝ} (hx : x < 0) :
    (((x : ℂ) ^ ((1 : ℂ) / 2))).re = 0 := by
  have hpos : 0 < -x := by linarith
  have heq : (x : ℂ) = Complex.exp ((Real.log (-x) : ℂ) + Real.pi * Complex.I) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hpos]
    push_cast; ring
  have hlog : Complex.log (x : ℂ) = (Real.log (-x) : ℂ) + Real.pi * Complex.I := by
    rw [heq, Complex.log_exp]
    · simp; linarith [Real.pi_pos]
    · simp
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne), hlog]
  have hmul : ((Real.log (-x) : ℂ) + Real.pi * Complex.I) * ((1 : ℂ) / 2) =
      ((Real.log (-x) / 2 : ℝ) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; ring
  rw [hmul, Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← Complex.ofReal_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self]

/-! #### End-to-end `applyMeanings` Rule R & Rule I ball soundness (`ball-engine.ts:1525-1619`) -/

/-- The library functions covered by `applyMeanings` Rule R and Rule I. -/
inductive MeaningFn
  | exp | sin | cos | tan | sinh | cosh | tanh
  | atan | asinh | ln | sqrt | asin | acos | atanh | pow

/-- Exact mathematical evaluation of a `MeaningFn` over `ℂ` (with optional second exponent `y`). -/
noncomputable def MeaningFn.eval (fn : MeaningFn) (x y : ℂ) : ℂ :=
  match fn with
  | .exp => Complex.exp x
  | .sin => Complex.sin x
  | .cos => Complex.cos x
  | .tan => Complex.tan x
  | .sinh => Complex.sinh x
  | .cosh => Complex.cosh x
  | .tanh => Complex.tanh x
  | .atan => invArctan x
  | .asinh => invAsinh x
  | .ln => lowerLog x
  | .sqrt => x ^ ((1 : ℂ) / 2)
  | .asin => invAsin x
  | .acos => invAcos x
  | .atanh => invAtanh x
  | .pow => x ^ y

/-- Exact Rule R condition (`realOutput` in `ball-engine.ts:1526-1565`):
    either `argBalls` are exact real (`im = 0`) and satisfy the function's real domain
    condition, or `argBalls` are exact imaginary (`re = 0`) for `cos` / `cosh`. -/
def MeaningFn.RuleRCond (fn : MeaningFn) (argBalls yBalls : List CBall) : Prop :=
  let argReal := ∀ a ∈ argBalls, a.im = RBall.exact 0
  let argImag := ∀ a ∈ argBalls, a.re = RBall.exact 0
  (argReal ∧ match fn with
    | .exp | .sin | .cos | .tan | .sinh | .cosh | .tanh | .atan | .asinh => True
    | .ln => ∀ a ∈ argBalls, a.re.r < a.re.v
    | .sqrt => ∀ a ∈ argBalls, 0 ≤ a.re.v - a.re.r
    | .asin | .acos => ∀ a ∈ argBalls, |a.re.v| + a.re.r ≤ 1
    | .atanh => ∀ a ∈ argBalls, |a.re.v| + a.re.r < 1
    | .pow => (∀ b ∈ yBalls, b.im = RBall.exact 0) ∧ ∀ a ∈ argBalls, a.re.r < a.re.v)
  ∨ (argImag ∧ (fn = .cos ∨ fn = .cosh))

/-- Exact Rule I condition (`imagOutput` in `ball-engine.ts:1581-1603`):
    either `argBalls` are exact imaginary (`re = 0`) and satisfy the function's imaginary
    domain condition, or `argBalls` are exact real (`im = 0`) with strictly negative real
    part for `sqrt`. -/
def MeaningFn.RuleICond (fn : MeaningFn) (argBalls : List CBall) : Prop :=
  let argReal := ∀ a ∈ argBalls, a.im = RBall.exact 0
  let argImag := ∀ a ∈ argBalls, a.re = RBall.exact 0
  (argImag ∧ match fn with
    | .sin | .sinh | .tan | .tanh | .asin | .atanh => True
    | .asinh => ∀ a ∈ argBalls, |a.im.v| + a.im.r ≤ 1
    | .atan => ∀ a ∈ argBalls, |a.im.v| + a.im.r < 1
    | _ => False)
  ∨ (argReal ∧ fn = .sqrt ∧ ∀ a ∈ argBalls, a.re.v < -a.re.r)

theorem MeaningFn.ruleR_im_zero {fn : MeaningFn} {argBalls yBalls : List CBall} {x y : ℂ}
    (hcond : fn.RuleRCond argBalls yBalls)
    (hx : ContainsAny argBalls x) (hy : fn = .pow → ContainsAny yBalls y) :
    (fn.eval x y).im = 0 := by
  obtain ⟨a, ha_mem, ha_x⟩ := hx
  rcases hcond with ⟨hreal, hdom⟩ | ⟨himag, hfn⟩
  · have haim : a.im = RBall.exact 0 := hreal a ha_mem
    have hxim : x.im = 0 := (RBall.exact_contains_iff 0 x.im).mp (by simpa [haim] using ha_x.2)
    have hx_eq : x = (x.re : ℂ) := Complex.ext rfl (by simpa using hxim)
    rw [hx_eq]
    cases fn with
    | exp => exact exp_ofReal_im x.re
    | sin => exact sin_ofReal_im x.re
    | cos => exact cos_ofReal_im x.re
    | tan => exact tan_ofReal_im x.re
    | sinh => exact sinh_ofReal_im x.re
    | cosh => exact cosh_ofReal_im x.re
    | tanh => exact tanh_ofReal_im x.re
    | atan => exact invArctan_ofReal_im x.re
    | asinh => exact invAsinh_ofReal_im x.re
    | ln => exact lowerLog_ofReal_pos_im (RBall.pos_of_lt_v (hdom a ha_mem) ha_x.1)
    | sqrt => exact sqrt_ofReal_nonneg_im (RBall.nonNeg_of_contains (hdom a ha_mem) ha_x.1)
    | asin =>
      have habs := abs_le.mp (RBall.absLeOne_of_contains (hdom a ha_mem) ha_x.1)
      exact invAsin_ofReal_mem_Icc_im habs.1 habs.2
    | acos =>
      have habs := abs_le.mp (RBall.absLeOne_of_contains (hdom a ha_mem) ha_x.1)
      exact invAcos_ofReal_mem_Icc_im habs.1 habs.2
    | atanh => exact invAtanh_ofReal_abs_lt_one_im (RBall.absLtOne_of_contains (hdom a ha_mem) ha_x.1)
    | pow =>
      obtain ⟨b, hb_mem, hb_y⟩ := hy rfl
      have hbim : b.im = RBall.exact 0 := hdom.1 b hb_mem
      have hyim : y.im = 0 := (RBall.exact_contains_iff 0 y.im).mp (by simpa [hbim] using hb_y.2)
      have hy_eq : y = (y.re : ℂ) := Complex.ext rfl (by simpa using hyim)
      rw [MeaningFn.eval, hy_eq]
      exact cpow_ofReal_pos_im (RBall.pos_of_lt_v (hdom.2 a ha_mem) ha_x.1)
  · have hare : a.re = RBall.exact 0 := himag a ha_mem
    have hxre : x.re = 0 := (RBall.exact_contains_iff 0 x.re).mp (by simpa [hare] using ha_x.1)
    have hx_eq : x = (x.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hxre]
    rw [hx_eq]
    rcases hfn with rfl | rfl
    · exact cos_ofImag_im x.im
    · exact cosh_ofImag_im x.im

theorem MeaningFn.ruleI_re_zero {fn : MeaningFn} {argBalls : List CBall} {x y : ℂ}
    (hcond : fn.RuleICond argBalls) (hx : ContainsAny argBalls x) :
    (fn.eval x y).re = 0 := by
  obtain ⟨a, ha_mem, ha_x⟩ := hx
  rcases hcond with ⟨himag, hdom⟩ | ⟨hreal, rfl, hneg⟩
  · have hare : a.re = RBall.exact 0 := himag a ha_mem
    have hxre : x.re = 0 := (RBall.exact_contains_iff 0 x.re).mp (by simpa [hare] using ha_x.1)
    have hx_eq : x = (x.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hxre]
    rw [hx_eq]
    cases fn with
    | sin => exact sin_ofImag_re x.im
    | sinh => exact sinh_ofImag_re x.im
    | tan => exact tan_ofImag_re x.im
    | tanh => exact tanh_ofImag_re x.im
    | asin => exact invAsin_ofImag_re x.im
    | atanh => exact invAtanh_ofImag_re x.im
    | asinh => exact invAsinh_ofImag_abs_le_one_re (RBall.absLeOne_of_contains (hdom a ha_mem) ha_x.2)
    | atan => exact invArctan_ofImag_abs_lt_one_re (RBall.absLtOne_of_contains (hdom a ha_mem) ha_x.2)
    | exp | cos | cosh | ln | sqrt | acos | pow => exact False.elim hdom
  · have haim : a.im = RBall.exact 0 := hreal a ha_mem
    have hxim : x.im = 0 := (RBall.exact_contains_iff 0 x.im).mp (by simpa [haim] using ha_x.2)
    have hx_eq : x = (x.re : ℂ) := Complex.ext rfl (by simpa using hxim)
    rw [MeaningFn.eval, hx_eq]
    exact sqrt_ofReal_neg_re (RBall.neg_of_v_lt_neg (hneg a ha_mem) ha_x.1)

/-- Full candidate-list soundness for `applyMeanings` Rule R (`ball-engine.ts:1525-1578`). -/
theorem ContainsAny_applyMeanings_ruleR {fn : MeaningFn} {argBalls yBalls cur : List CBall}
    {x y : ℂ}
    (hcur : ContainsAny cur (fn.eval x y))
    (hcond : fn.RuleRCond argBalls yBalls)
    (hx : ContainsAny argBalls x)
    (hy : fn = .pow → ContainsAny yBalls y) :
    ContainsAny (cur.map fun b =>
      if |b.im.v| ≤ b.im.r then CBall.mk b.re (RBall.exact 0) else b) (fn.eval x y) :=
  ContainsAny_snapImZero hcur (MeaningFn.ruleR_im_zero hcond hx hy)

/-- Full candidate-list soundness for `applyMeanings` Rule I (`ball-engine.ts:1580-1616`). -/
theorem ContainsAny_applyMeanings_ruleI {fn : MeaningFn} {argBalls cur : List CBall}
    {x y : ℂ}
    (hcur : ContainsAny cur (fn.eval x y))
    (hcond : fn.RuleICond argBalls)
    (hx : ContainsAny argBalls x) :
    ContainsAny (cur.map fun b =>
      if |b.re.v| ≤ b.re.r then CBall.mk (RBall.exact 0) b.im else b) (fn.eval x y) :=
  ContainsAny_snapReZero hcur (MeaningFn.ruleI_re_zero hcond hx)

end Eml.Ball
