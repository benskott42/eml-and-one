/-
  Machine-checked soundness of rigorous Taylor series enclosures in
  `lib/eml/ball-series.ts` (`sin`, `sinh`, `cos - 1`, `1 - cos`, `arctan`,
  `atanh`, `arcsin`, `tan`, `tanh`).

  Models the generic power-series enclosure framework (`ball-series.ts:16-50, 144-214`):
    1. Rectangle L1 norm bounds `ρ₀ = |x₀| + |y₀|`, `δ = rx + ry`, `ρ = ρ₀ + δ`,
       showing `‖z‖ ≤ ρ` for every `z ∈ b` (`CBall.norm_le_rhoMax`).
    2. Generic power-series bounds for any `c : ℕ → ℝ` with `∀ n, |c n| ≤ 1` and
       lowest degree `m ≥ 1` (`∀ n < m, c n = 0`) on `‖z‖ ≤ ρ < 1`:
       - Convergence and partial-sum bound `M = ρ^m / (1 - ρ)` (`powerSeries_summable`,
         `norm_powerSeries_le`),
       - `(T)` Truncation remainder `‖f(z₀) - p_N(z₀)‖ ≤ ρ^(N+1) / (1 - ρ)`
         (`powerSeries_trunc_err_le`),
       - `(D)` Propagation / Lipschitz bound
         `‖f(z) - f(z₀)‖ ≤ δ · ρ^(m-1) · (m + 1) / (1 - ρ)^2`
         (`powerSeries_prop_err_le`, proved algebraically from `z^n - z₀^n`),
       - Combined directed-rounding ball soundness (`CBall.seriesEnclose_sound`,
         `CBall.seriesEnclose_zero_center_sound`),
       - Exact-zero real-line & imaginary-line symmetry (`powerSeries_im_zero_of_real`,
         `powerSeries_im_zero_of_imag_even`, `powerSeries_re_zero_of_imag_odd`,
         matching `imZero` / `reZero` in `ball-series.ts:206-209`).
    3. Complex power-series differentiation on `‖z‖ < 1` (`hasDerivAt_powerSeries`)
       and Cauchy-product identity.
    4. Exact coefficient definitions, `|c n| ≤ 1` bounds, lowest degrees, parity,
       and exact `HasSum` equality with the analytic functions on `‖z‖ ≤ 1/2`
       (or `‖z‖ < 1` / all `ℂ`) for ALL NINE functions in `ball-series.ts`:
       - `sin`, `sinh`, `cosm1` (`cos z - 1`), `negcosm1` (`1 - cos z`),
       - `atanh` (`invAtanh`), `arctan` (`invArctan`),
       - `arcsin` (`invAsin`, including `Nat.choose (2 * k) k ≤ 4 ^ k`),
       - `tan` (`Complex.tan`, proving `0 ≤ tanCoeff n ≤ 1` by induction on the
         ODE recurrence `(n + 1) a_{n+1} = ∑ a_j a_{n-j}`) and `tanh` (`Complex.tanh`).
    5. Ready-to-use per-function `CBall.seriesEnclose_*_sound` corollaries on `ρ ≤ 1/2`.

  Zero `sorry`, zero custom axioms.
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Eml.BallSoundness
import Eml.BallElemSoundness
import Eml.BallInvSoundness

namespace Eml.Ball

open Eml

/-! ### Rectangle L1 radius bounds (`ball-series.ts:30-31, 155-158`) -/

/-- L1 norm of center `ρ₀ = |x₀| + |y₀|` (`ball-series.ts:156`). -/
def CBall.rho0 (b : CBall) : ℝ :=
  |b.re.v| + |b.im.v|

/-- Upper bound `ρ = ρ₀ + δ` on `‖z‖` across the rectangle `b` (`ball-series.ts:157`). -/
def CBall.rhoMax (b : CBall) : ℝ :=
  b.rho0 + b.radSum

theorem CBall.rho0_nonneg (b : CBall) : 0 ≤ b.rho0 :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem CBall.rhoMax_nonneg (b : CBall) : 0 ≤ b.rhoMax :=
  add_nonneg b.rho0_nonneg b.radSum_nonneg

theorem CBall.norm_center_le_rho0 (b : CBall) : ‖b.center‖ ≤ b.rho0 := by
  simpa [CBall.center, CBall.rho0] using Complex.norm_le_abs_re_add_abs_im b.center

theorem CBall.norm_le_rhoMax {b : CBall} {z : ℂ} (hz : b.Contains z) :
    ‖z‖ ≤ b.rhoMax := by
  have h1 : ‖z‖ ≤ ‖b.center‖ + ‖z - b.center‖ := by
    have : z = b.center + (z - b.center) := by ring
    conv_lhs => rw [this]
    exact norm_add_le _ _
  unfold CBall.rhoMax
  linarith [b.norm_center_le_rho0, b.norm_sub_center_le hz]

/-! ### Generic power-series convergence, `(T)` truncation, and `(D)` propagation -/

/-- Helper: bound `‖∑' k, f k‖ ≤ ∑' k, g k` when `∀ k, ‖f k‖ ≤ g k` and `g` is summable. -/
private theorem norm_tsum_le_of_le {f : ℕ → ℂ} {g : ℕ → ℝ}
    (hle : ∀ k, ‖f k‖ ≤ g k) (hg : Summable g) :
    ‖∑' k : ℕ, f k‖ ≤ ∑' k : ℕ, g k := by
  have hf_norm : Summable (fun k => ‖f k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg
  exact le_trans (norm_tsum_le_tsum_norm hf_norm) (hf_norm.tsum_le_tsum hle hg)

/-- Helper: `Summable (fun k : ℕ => (k : ℝ) * ρ ^ k)` for `0 ≤ ρ < 1`. -/
private theorem summable_nat_mul_geom {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun k : ℕ => (k : ℝ) * ρ ^ k) :=
  (hasSum_coe_mul_geometric_of_norm_lt_one
    (by rw [Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρ1)).summable

/-- Power series evaluation `∑' n, (c n : ℂ) * z ^ n`. -/
noncomputable def powerSeries (c : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (c n : ℂ) * z ^ n

/-- Partial sum `p_N(z) = ∑_{n ≤ N} c_n z^n` (`Finset.range (N + 1)`). -/
noncomputable def powerSeriesPartial (c : ℕ → ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), (c n : ℂ) * z ^ n

theorem powerSeries_summable {c : ℕ → ℝ} {z : ℂ} {ρ : ℝ}
    (hc : ∀ n, |c n| ≤ 1) (hz : ‖z‖ ≤ ρ) (hρ : ρ < 1) :
    Summable (fun n : ℕ => (c n : ℂ) * z ^ n) := by
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg z) hz
  refine Summable.of_norm_bounded (g := fun n : ℕ => ρ ^ n)
    (summable_geometric_of_lt_one hρ0 hρ) fun n => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  have h1 : |c n| * ‖z‖ ^ n ≤ 1 * ρ ^ n :=
    mul_le_mul (hc n) (pow_le_pow_left₀ (norm_nonneg z) hz n) (pow_nonneg (norm_nonneg z) n) zero_le_one
  simpa using h1

/-- Tail geometric sum `∑' k, ρ ^ (k + m) = ρ ^ m / (1 - ρ)` for `0 ≤ ρ < 1`. -/
theorem tsum_geometric_shift {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    (∑' k : ℕ, ρ ^ (k + m)) = ρ ^ m / (1 - ρ) := by
  have h : (fun k : ℕ => ρ ^ (k + m)) = fun k : ℕ => ρ ^ m * ρ ^ k := by
    ext k; rw [pow_add, mul_comm]
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]

/-- Uniform modulus bound `‖f(z)‖ ≤ ρ ^ m / (1 - ρ)` (`M` in `ball-series.ts:41, 202`). -/
theorem norm_powerSeries_le {c : ℕ → ℝ} {m : ℕ} {z : ℂ} {ρ : ℝ}
    (hc : ∀ n, |c n| ≤ 1) (hm : ∀ n < m, c n = 0)
    (hz : ‖z‖ ≤ ρ) (hρ1 : ρ < 1) :
    ‖powerSeries c z‖ ≤ ρ ^ m / (1 - ρ) := by
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg z) hz
  have hsum := powerSeries_summable hc hz hρ1
  unfold powerSeries
  have hshift : (∑' n : ℕ, (c n : ℂ) * z ^ n) = ∑' k : ℕ, (c (k + m) : ℂ) * z ^ (k + m) := by
    have hsplit := hsum.sum_add_tsum_nat_add m
    have hzero : ∑ n ∈ Finset.range m, (c n : ℂ) * z ^ n = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [hm n (Finset.mem_range.mp hn)]; simp
    rw [hzero, zero_add] at hsplit
    exact hsplit.symm
  rw [hshift]
  have hsum_g : Summable (fun k : ℕ => ρ ^ (k + m)) := by
    have : (fun k : ℕ => ρ ^ (k + m)) = fun k : ℕ => ρ ^ m * ρ ^ k := by
      ext k; rw [pow_add, mul_comm]
    rw [this]
    exact (summable_geometric_of_lt_one hρ0 hρ1).mul_left (ρ ^ m)
  have hle : ‖∑' k : ℕ, (c (k + m) : ℂ) * z ^ (k + m)‖ ≤ ∑' k : ℕ, ρ ^ (k + m) := by
    refine norm_tsum_le_of_le (fun k => ?_) hsum_g
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    have h1 := mul_le_mul (hc (k + m)) (pow_le_pow_left₀ (norm_nonneg z) hz (k + m))
      (pow_nonneg (norm_nonneg z) (k + m)) zero_le_one
    simpa using h1
  rwa [tsum_geometric_shift hρ0 hρ1 m] at hle

/-- `(T)` Truncation remainder bound (`ball-series.ts:33, 183`):
    `‖powerSeries c z₀ - powerSeriesPartial c N z₀‖ ≤ ρ ^ (N + 1) / (1 - ρ)`. -/
theorem powerSeries_trunc_err_le {c : ℕ → ℝ} {z₀ : ℂ} {ρ : ℝ}
    (hc : ∀ n, |c n| ≤ 1) (hz : ‖z₀‖ ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ‖powerSeries c z₀ - powerSeriesPartial c N z₀‖ ≤ ρ ^ (N + 1) / (1 - ρ) := by
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg z₀) hz
  have hsum := powerSeries_summable hc hz hρ1
  unfold powerSeries powerSeriesPartial
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  have hdiff : (∑' n : ℕ, (c n : ℂ) * z₀ ^ n) - ∑ n ∈ Finset.range (N + 1), (c n : ℂ) * z₀ ^ n =
      ∑' k : ℕ, (c (k + (N + 1)) : ℂ) * z₀ ^ (k + (N + 1)) := by
    rw [← hsplit, add_sub_cancel_left]
  rw [hdiff]
  have hsum_g : Summable (fun k : ℕ => ρ ^ (k + (N + 1))) := by
    have : (fun k : ℕ => ρ ^ (k + (N + 1))) = fun k : ℕ => ρ ^ (N + 1) * ρ ^ k := by
      ext k; rw [pow_add, mul_comm]
    rw [this]
    exact (summable_geometric_of_lt_one hρ0 hρ1).mul_left (ρ ^ (N + 1))
  have hle : ‖∑' k : ℕ, (c (k + (N + 1)) : ℂ) * z₀ ^ (k + (N + 1))‖ ≤
      ∑' k : ℕ, ρ ^ (k + (N + 1)) := by
    refine norm_tsum_le_of_le (fun k => ?_) hsum_g
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    have h1 := mul_le_mul (hc (k + (N + 1))) (pow_le_pow_left₀ (norm_nonneg z₀) hz (k + (N + 1)))
      (pow_nonneg (norm_nonneg z₀) (k + (N + 1))) zero_le_one
    simpa using h1
  rwa [tsum_geometric_shift hρ0 hρ1 (N + 1)] at hle

/-- Elementary algebraic Lipschitz bound for monomials:
    `‖z^n - w^n‖ ≤ ‖z - w‖ * n * ρ^(n - 1)` when `‖z‖ ≤ ρ`, `‖w‖ ≤ ρ`. -/
theorem norm_pow_sub_pow_le {z w : ℂ} {ρ : ℝ}
    (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) (n : ℕ) :
    ‖z ^ n - w ^ n‖ ≤ ‖z - w‖ * (n : ℝ) * ρ ^ (n - 1) := by
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg z) hz
  cases n with
  | zero => simp
  | succ k =>
    have hmul : (z - w) * ∑ i ∈ Finset.range (k + 1), z ^ i * w ^ (k - i) =
        z ^ (k + 1) - w ^ (k + 1) := by
      have h := geom_sum₂_mul z w (k + 1)
      rw [mul_comm] at h
      simpa [Nat.succ_sub_succ_eq_sub] using h
    rw [← hmul, norm_mul, Nat.add_sub_cancel]
    have hsum_le : ‖∑ i ∈ Finset.range (k + 1), z ^ i * w ^ (k - i)‖ ≤
        ((k + 1 : ℕ) : ℝ) * ρ ^ k := by
      calc ‖∑ i ∈ Finset.range (k + 1), z ^ i * w ^ (k - i)‖
          ≤ ∑ i ∈ Finset.range (k + 1), ‖z ^ i * w ^ (k - i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range (k + 1), ρ ^ k := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [norm_mul, norm_pow, norm_pow]
            calc ‖z‖ ^ i * ‖w‖ ^ (k - i)
                ≤ ρ ^ i * ρ ^ (k - i) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz i)
                    (pow_le_pow_left₀ (norm_nonneg w) hw (k - i))
                    (pow_nonneg (norm_nonneg w) (k - i)) (pow_nonneg hρ0 i)
              _ = ρ ^ k := by rw [← pow_add, Nat.add_sub_of_le hik]
        _ = ((k + 1 : ℕ) : ℝ) * ρ ^ k := by simp
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)

/-- Exact sum `∑' k, (k + m) * ρ^k = m / (1 - ρ) + ρ / (1 - ρ)^2` for `0 ≤ ρ < 1`. -/
theorem tsum_add_mul_geometric {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    (∑' k : ℕ, ((k + m : ℕ) : ℝ) * ρ ^ k) = (m : ℝ) / (1 - ρ) + ρ / (1 - ρ) ^ 2 := by
  have h1 : Summable (fun k : ℕ => (k : ℝ) * ρ ^ k) := summable_nat_mul_geom hρ0 hρ1
  have h2 : Summable (fun k : ℕ => (m : ℝ) * ρ ^ k) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left (m : ℝ)
  have hsplit : (fun k : ℕ => ((k + m : ℕ) : ℝ) * ρ ^ k) =
      fun k : ℕ => (k : ℝ) * ρ ^ k + (m : ℝ) * ρ ^ k := by
    ext k; push_cast; ring
  rw [hsplit, h1.tsum_add h2,
    tsum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρ1),
    tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
  ring

/-- `(D)` Propagation / Lipschitz bound (`ball-series.ts:34-36, 164-165`):
    for `m ≥ 1`, `∀ n, |c n| ≤ 1`, `∀ n < m, c n = 0`, and `‖z‖, ‖z₀‖ ≤ ρ < 1`:
    `‖powerSeries c z - powerSeries c z₀‖ ≤ ‖z - z₀‖ * ρ^(m - 1) * (m + 1) / (1 - ρ)^2`. -/
theorem powerSeries_prop_err_le {c : ℕ → ℝ} {m : ℕ} {z z₀ : ℂ} {ρ : ℝ}
    (hm_pos : 1 ≤ m) (hc : ∀ n, |c n| ≤ 1) (hm : ∀ n < m, c n = 0)
    (hz : ‖z‖ ≤ ρ) (hz₀ : ‖z₀‖ ≤ ρ) (hρ1 : ρ < 1) :
    ‖powerSeries c z - powerSeries c z₀‖ ≤
      ‖z - z₀‖ * ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2 := by
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg z) hz
  have hsum_z := powerSeries_summable hc hz hρ1
  have hsum_z0 := powerSeries_summable hc hz₀ hρ1
  unfold powerSeries
  rw [← hsum_z.tsum_sub hsum_z0]
  have hsub_eq : (fun n : ℕ => (c n : ℂ) * z ^ n - (c n : ℂ) * z₀ ^ n) =
      fun n : ℕ => (c n : ℂ) * (z ^ n - z₀ ^ n) := by
    ext n; ring
  rw [hsub_eq]
  have hsum_diff : Summable (fun n : ℕ => (c n : ℂ) * (z ^ n - z₀ ^ n)) := by
    simpa [mul_sub] using hsum_z.sub hsum_z0
  have hshift : (∑' n : ℕ, (c n : ℂ) * (z ^ n - z₀ ^ n)) =
      ∑' k : ℕ, (c (k + m) : ℂ) * (z ^ (k + m) - z₀ ^ (k + m)) := by
    have hsp := hsum_diff.sum_add_tsum_nat_add m
    have hzero : ∑ n ∈ Finset.range m, (c n : ℂ) * (z ^ n - z₀ ^ n) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [hm n (Finset.mem_range.mp hn)]; simp
    rw [hzero, zero_add] at hsp
    exact hsp.symm
  rw [hshift]
  have hsum_km : Summable (fun k : ℕ => ((k + m : ℕ) : ℝ) * ρ ^ k) := by
    have h1 : Summable (fun k : ℕ => (k : ℝ) * ρ ^ k) := summable_nat_mul_geom hρ0 hρ1
    have h2 : Summable (fun k : ℕ => (m : ℝ) * ρ ^ k) :=
      (summable_geometric_of_lt_one hρ0 hρ1).mul_left (m : ℝ)
    simpa [Nat.cast_add, add_mul] using h1.add h2
  have hsum_g : Summable (fun k : ℕ => ‖z - z₀‖ * ρ ^ (m - 1) * (((k + m : ℕ) : ℝ) * ρ ^ k)) :=
    hsum_km.mul_left (‖z - z₀‖ * ρ ^ (m - 1))
  have hle : ‖∑' k : ℕ, (c (k + m) : ℂ) * (z ^ (k + m) - z₀ ^ (k + m))‖ ≤
      ∑' k : ℕ, ‖z - z₀‖ * ρ ^ (m - 1) * (((k + m : ℕ) : ℝ) * ρ ^ k) := by
    refine norm_tsum_le_of_le (fun k => ?_) hsum_g
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hp := norm_pow_sub_pow_le hz hz₀ (k + m)
    have hpow : ρ ^ (k + m - 1) = ρ ^ (m - 1) * ρ ^ k := by
      rw [← pow_add, show m - 1 + k = k + m - 1 by omega]
    rw [hpow] at hp
    have h1 : |c (k + m)| * ‖z ^ (k + m) - z₀ ^ (k + m)‖ ≤
        1 * (‖z - z₀‖ * ((k + m : ℕ) : ℝ) * (ρ ^ (m - 1) * ρ ^ k)) :=
      mul_le_mul (hc (k + m)) hp (norm_nonneg _) zero_le_one
    linarith
  rw [tsum_mul_left, tsum_add_mul_geometric hρ0 hρ1 m] at hle
  have hfrac : (m : ℝ) / (1 - ρ) + ρ / (1 - ρ) ^ 2 ≤ ((m : ℝ) + 1) / (1 - ρ) ^ 2 := by
    have h1mr : 0 < 1 - ρ := by linarith
    have h1mr2 : 0 < (1 - ρ) ^ 2 := by positivity
    have hcombine : (m : ℝ) / (1 - ρ) + ρ / (1 - ρ) ^ 2 = ((m : ℝ) * (1 - ρ) + ρ) / (1 - ρ) ^ 2 := by
      field_simp [h1mr.ne']
    rw [hcombine]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    exact div_le_div_of_nonneg_right (by nlinarith) h1mr2.le
  have hscale := mul_le_mul_of_nonneg_left hfrac
    (mul_nonneg (norm_nonneg (z - z₀)) (pow_nonneg hρ0 (m - 1)))
  have hsimp : ‖z - z₀‖ * ρ ^ (m - 1) * (((m : ℝ) + 1) / (1 - ρ) ^ 2) =
      ‖z - z₀‖ * ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2 := by ring
  linarith

/-! ### Exact-zero real-line & imaginary-line symmetries (`ball-series.ts:46-48, 206-209`) -/

/-- On the real line (`z.im = 0`), any real-coefficient power series has zero imaginary part. -/
theorem powerSeries_im_zero_of_real {c : ℕ → ℝ} {z : ℂ} {ρ : ℝ}
    (hc : ∀ n, |c n| ≤ 1) (hz : ‖z‖ ≤ ρ) (hρ1 : ρ < 1) (him : z.im = 0) :
    (powerSeries c z).im = 0 := by
  have hsum := powerSeries_summable hc hz hρ1
  unfold powerSeries
  have hre_z : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [Complex.im_tsum hsum]
  have hterm : ∀ n : ℕ, ((c n : ℂ) * z ^ n).im = 0 := by
    intro n
    rw [hre_z, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
  simp [hterm]

/-- On the imaginary line (`z.re = 0`), any even real-coefficient power series has zero imaginary part. -/
theorem powerSeries_im_zero_of_imag_even {c : ℕ → ℝ} {z : ℂ} {ρ : ℝ}
    (hc : ∀ n, |c n| ≤ 1) (heven : ∀ n, n % 2 = 1 → c n = 0)
    (hz : ‖z‖ ≤ ρ) (hρ1 : ρ < 1) (hre : z.re = 0) :
    (powerSeries c z).im = 0 := by
  have hsum := powerSeries_summable hc hz hρ1
  unfold powerSeries
  have him_z : z = (z.im : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
  rw [Complex.im_tsum hsum]
  have hterm : ∀ n : ℕ, ((c n : ℂ) * z ^ n).im = 0 := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [him_z, show k + k = 2 * k by omega, mul_pow, pow_mul Complex.I 2 k, Complex.I_sq,
        ← Complex.ofReal_pow, show (-1 : ℂ) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_im]
    · rw [heven (2 * k + 1) (by omega)]; simp
  simp [hterm]

/-- On the imaginary line (`z.re = 0`), any odd real-coefficient power series has zero real part. -/
theorem powerSeries_re_zero_of_imag_odd {c : ℕ → ℝ} {z : ℂ} {ρ : ℝ}
    (hc : ∀ n, |c n| ≤ 1) (hodd : ∀ n, n % 2 = 0 → c n = 0)
    (hz : ‖z‖ ≤ ρ) (hρ1 : ρ < 1) (hre : z.re = 0) :
    (powerSeries c z).re = 0 := by
  have hsum := powerSeries_summable hc hz hρ1
  unfold powerSeries
  have him_z : z = (z.im : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
  rw [Complex.re_tsum hsum]
  have hterm : ∀ n : ℕ, ((c n : ℂ) * z ^ n).re = 0 := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [hodd (k + k) (by omega)]; simp
    · rw [him_z, mul_pow, pow_succ Complex.I (2 * k), pow_mul Complex.I 2 k, Complex.I_sq]
      have hreal : (c (2 * k + 1) : ℂ) * ((z.im : ℂ) ^ (2 * k + 1) * ((-1 : ℂ) ^ k * Complex.I)) =
          ((c (2 * k + 1) * z.im ^ (2 * k + 1) * (-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hreal, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  simp [hterm]

/-! ### Full directed-rounding `seriesEnclose` soundness (`ball-series.ts:144-214`) -/

/-- Full soundness of `seriesEnclose` (`ball-series.ts:144-214`) with outward-rounded
    `ρ ≥ b.rhoMax`, `δ ≥ b.radSum`, `trunc`, `prop`, `roundErr`, and per-part center rounding. -/
theorem CBall.seriesEnclose_sound {b : CBall} {c : ℕ → ℝ} {m N : ℕ}
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ}
    {vre erre rre vim erim rim : ℝ}
    (hm_pos : 1 ≤ m) (hc : ∀ n, |c n| ≤ 1) (hm : ∀ n < m, c n = 0)
    (hρ_ge : b.rhoMax ≤ ρ) (hρ1 : ρ < 1)
    (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 1) / (1 - ρ) ≤ trunc)
    (hprop : δ * ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial c N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let h1mr : 0 < 1 - ρ := by linarith
    let hT0 : 0 ≤ trunc := le_trans (by positivity) htrunc
    let hP0 : 0 ≤ prop := le_trans (mul_nonneg (mul_nonneg (le_trans b.radSum_nonneg hδ_ge)
      (pow_nonneg hρ0 (m - 1))) (by positivity) |> fun h => div_nonneg h (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans (norm_nonneg (pHat - powerSeriesPartial c N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (powerSeries c z) := by
  have hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
  have hz_le : ‖z‖ ≤ ρ := le_trans (b.norm_le_rhoMax hz) hρ_ge
  have hc_le : ‖b.center‖ ≤ ρ := le_trans b.norm_center_le_rho0 (by
    have := b.radSum_nonneg; unfold CBall.rhoMax at hρ_ge; linarith)
  have hT := powerSeries_trunc_err_le hc hc_le hρ1 N
  have hD := powerSeries_prop_err_le hm_pos hc hm hz_le hc_le hρ1
  have hD' : ‖powerSeries c z - powerSeries c b.center‖ ≤ prop := by
    have hdz : ‖z - b.center‖ ≤ δ := le_trans (b.norm_sub_center_le hz) hδ_ge
    have hmul : ‖z - b.center‖ * ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2 ≤
        δ * ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2 := by
      have hfac : 0 ≤ ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2 := by positivity
      have h1 : ‖z - b.center‖ * (ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2) ≤
          δ * (ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2) :=
        mul_le_mul_of_nonneg_right hdz hfac
      linarith [show ‖z - b.center‖ * (ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2) =
          ‖z - b.center‖ * ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2 by ring,
        show δ * (ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2) =
          δ * ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2 by ring]
    exact le_trans (le_trans hD hmul) hprop
  have hnorm : ‖powerSeries c z - pHat‖ ≤ trunc + prop + roundErr := by
    have hsplit : powerSeries c z - pHat =
        (powerSeries c z - powerSeries c b.center) +
        (powerSeries c b.center - powerSeriesPartial c N b.center) +
        (powerSeriesPartial c N b.center - pHat) := by ring
    rw [hsplit]
    have h1 : ‖(powerSeries c z - powerSeries c b.center) +
        (powerSeries c b.center - powerSeriesPartial c N b.center) +
        (powerSeriesPartial c N b.center - pHat)‖ ≤
        ‖powerSeries c z - powerSeries c b.center‖ +
        ‖powerSeries c b.center - powerSeriesPartial c N b.center‖ +
        ‖powerSeriesPartial c N b.center - pHat‖ :=
      le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_sub_rev (powerSeriesPartial c N b.center) pHat] at h1
    linarith
  constructor
  · refine RBall.ofRounded (vExact := pHat.re) (rExact := trunc + prop + roundErr) ?_ hre_err hre_r
    have : |(powerSeries c z).re - pHat.re| = |(powerSeries c z - pHat).re| := rfl
    rw [this]; exact le_trans (Complex.abs_re_le_norm _) hnorm
  · refine RBall.ofRounded (vExact := pHat.im) (rExact := trunc + prop + roundErr) ?_ him_err him_r
    have : |(powerSeries c z).im - pHat.im| = |(powerSeries c z - pHat).im| := rfl
    rw [this]; exact le_trans (Complex.abs_im_le_norm _) hnorm

/-- Zero-center fast path of `seriesEnclose` (`ball-series.ts:172`, `ρ₀ = 0`):
    when `b.center = 0`, `powerSeries c 0 = 0`, so the propagation bound `prop` alone
    encloses `powerSeries c z` around `0`. -/
theorem CBall.seriesEnclose_zero_center_sound {b : CBall} {c : ℕ → ℝ} {m : ℕ}
    {ρ δ prop : ℝ}
    (hm_pos : 1 ≤ m) (hc : ∀ n, |c n| ≤ 1) (hm : ∀ n < m, c n = 0)
    (hcenter0 : b.center = 0)
    (hρ_ge : b.rhoMax ≤ ρ) (hρ1 : ρ < 1)
    (hδ_ge : b.radSum ≤ δ)
    (hprop : δ * ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2 ≤ prop)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hP0 : 0 ≤ prop := le_trans (div_nonneg
      (mul_nonneg (mul_nonneg (le_trans b.radSum_nonneg hδ_ge) (pow_nonneg hρ0 (m - 1)))
        (by positivity)) (by positivity)) hprop
    (CBall.mk ⟨0, prop, hP0⟩ ⟨0, prop, hP0⟩).Contains (powerSeries c z) := by
  have hz0 : powerSeries c 0 = 0 := by
    unfold powerSeries
    have hterm : ∀ n : ℕ, (c n : ℂ) * (0 : ℂ) ^ n = 0 := by
      intro n
      cases n with
      | zero => rw [hm 0 (by omega)]; simp
      | succ k => simp
    simp [hterm]
  have hD := powerSeries_prop_err_le (z := z) (z₀ := (0 : ℂ)) hm_pos hc hm
    (le_trans (b.norm_le_rhoMax hz) hρ_ge)
    (by rw [norm_zero]; exact le_trans b.rhoMax_nonneg hρ_ge) hρ1
  rw [hz0, sub_zero, sub_zero] at hD
  have hdz : ‖z‖ ≤ δ := by
    have := b.norm_sub_center_le hz
    rw [hcenter0, sub_zero] at this
    exact le_trans this hδ_ge
  have hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
  have hnorm : ‖powerSeries c z‖ ≤ prop := by
    have hfac : 0 ≤ ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2 := by positivity
    have h1 : ‖z‖ * (ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2) ≤
        δ * (ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2) :=
      mul_le_mul_of_nonneg_right hdz hfac
    have h2 : ‖z‖ * ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2 ≤
        δ * ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2 := by
      linarith [show ‖z‖ * (ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2) =
          ‖z‖ * ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2 by ring,
        show δ * (ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2) =
          δ * ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2 by ring]
    exact le_trans (le_trans hD h2) hprop
  constructor
  · dsimp [RBall.Contains]; rw [sub_zero]; exact le_trans (Complex.abs_re_le_norm _) hnorm
  · dsimp [RBall.Contains]; rw [sub_zero]; exact le_trans (Complex.abs_im_le_norm _) hnorm

/-- Real-line exactness of `seriesEnclose` (`ball-series.ts:46, 206-207`):
    when `b.im.v = 0` and `b.im.r = 0` (`y0 = ry = 0`), the output imaginary part is exact `0`. -/
theorem CBall.seriesEnclose_imZero_real_sound {b : CBall} {c : ℕ → ℝ} {m N : ℕ}
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre : ℝ}
    (hm_pos : 1 ≤ m) (hc : ∀ n, |c n| ≤ 1) (hm : ∀ n < m, c n = 0)
    (hy0 : b.im.v = 0) (hry : b.im.r = 0)
    (hρ_ge : b.rhoMax ≤ ρ) (hρ1 : ρ < 1)
    (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 1) / (1 - ρ) ≤ trunc)
    (hprop : δ * ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial c N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let h1mr : 0 < 1 - ρ := by linarith
    let hT0 : 0 ≤ trunc := le_trans (by positivity) htrunc
    let hP0 : 0 ≤ prop := le_trans (mul_nonneg (mul_nonneg (le_trans b.radSum_nonneg hδ_ge)
      (pow_nonneg hρ0 (m - 1))) (by positivity) |> fun h => div_nonneg h (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans (norm_nonneg (pHat - powerSeriesPartial c N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    (CBall.mk ⟨vre, rre, hrre⟩ (RBall.exact 0)).Contains (powerSeries c z) := by
  have hmain := CBall.seriesEnclose_sound hm_pos hc hm hρ_ge hρ1 hδ_ge htrunc hprop hround
    hre_err (show |pHat.im - pHat.im| ≤ 0 by simp) hre_r
    (le_refl (trunc + prop + roundErr + 0)) hz
  refine ⟨hmain.1, ?_⟩
  have hzim : z.im = 0 := by
    have h := hz.2; dsimp [RBall.Contains] at h
    rw [hy0, hry, sub_zero] at h
    exact abs_nonpos_iff.mp h
  have him0 := powerSeries_im_zero_of_real hc (le_trans (b.norm_le_rhoMax hz) hρ_ge) hρ1 hzim
  simp [RBall.Contains, RBall.exact, him0]

/-- Pure-imaginary-line exactness for even series (`cosm1`, `negcosm1`, `ball-series.ts:47, 206-207`):
    when `b.re.v = 0` and `b.re.r = 0` (`x0 = rx = 0`), the output imaginary part is exact `0`. -/
theorem CBall.seriesEnclose_imZero_imag_even_sound {b : CBall} {c : ℕ → ℝ} {m N : ℕ}
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre : ℝ}
    (hm_pos : 1 ≤ m) (hc : ∀ n, |c n| ≤ 1) (hm : ∀ n < m, c n = 0)
    (heven : ∀ n, n % 2 = 1 → c n = 0)
    (hx0 : b.re.v = 0) (hrx : b.re.r = 0)
    (hρ_ge : b.rhoMax ≤ ρ) (hρ1 : ρ < 1)
    (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 1) / (1 - ρ) ≤ trunc)
    (hprop : δ * ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial c N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let h1mr : 0 < 1 - ρ := by linarith
    let hT0 : 0 ≤ trunc := le_trans (by positivity) htrunc
    let hP0 : 0 ≤ prop := le_trans (mul_nonneg (mul_nonneg (le_trans b.radSum_nonneg hδ_ge)
      (pow_nonneg hρ0 (m - 1))) (by positivity) |> fun h => div_nonneg h (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans (norm_nonneg (pHat - powerSeriesPartial c N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    (CBall.mk ⟨vre, rre, hrre⟩ (RBall.exact 0)).Contains (powerSeries c z) := by
  have hmain := CBall.seriesEnclose_sound hm_pos hc hm hρ_ge hρ1 hδ_ge htrunc hprop hround
    hre_err (show |pHat.im - pHat.im| ≤ 0 by simp) hre_r
    (le_refl (trunc + prop + roundErr + 0)) hz
  refine ⟨hmain.1, ?_⟩
  have hzre : z.re = 0 := by
    have h := hz.1; dsimp [RBall.Contains] at h
    rw [hx0, hrx, sub_zero] at h
    exact abs_nonpos_iff.mp h
  have him0 := powerSeries_im_zero_of_imag_even hc heven (le_trans (b.norm_le_rhoMax hz) hρ_ge) hρ1 hzre
  simp [RBall.Contains, RBall.exact, him0]

/-- Pure-imaginary-line exactness for odd series (`sin`, `sinh`, `tan`, `tanh`, `arctan`, `atanh`,
    `arcsin`, `ball-series.ts:48, 208-209`): when `b.re.v = 0` and `b.re.r = 0` (`x0 = rx = 0`),
    the output real part is exact `0`. -/
theorem CBall.seriesEnclose_reZero_imag_odd_sound {b : CBall} {c : ℕ → ℝ} {m N : ℕ}
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vim erim rim : ℝ}
    (hm_pos : 1 ≤ m) (hc : ∀ n, |c n| ≤ 1) (hm : ∀ n < m, c n = 0)
    (hodd : ∀ n, n % 2 = 0 → c n = 0)
    (hx0 : b.re.v = 0) (hrx : b.re.r = 0)
    (hρ_ge : b.rhoMax ≤ ρ) (hρ1 : ρ < 1)
    (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 1) / (1 - ρ) ≤ trunc)
    (hprop : δ * ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial c N b.center‖ ≤ roundErr)
    (him_err : |vim - pHat.im| ≤ erim)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let h1mr : 0 < 1 - ρ := by linarith
    let hT0 : 0 ≤ trunc := le_trans (by positivity) htrunc
    let hP0 : 0 ≤ prop := le_trans (mul_nonneg (mul_nonneg (le_trans b.radSum_nonneg hδ_ge)
      (pow_nonneg hρ0 (m - 1))) (by positivity) |> fun h => div_nonneg h (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans (norm_nonneg (pHat - powerSeriesPartial c N b.center)) hround
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk (RBall.exact 0) ⟨vim, rim, hrim⟩).Contains (powerSeries c z) := by
  have hmain := CBall.seriesEnclose_sound hm_pos hc hm hρ_ge hρ1 hδ_ge htrunc hprop hround
    (show |pHat.re - pHat.re| ≤ 0 by simp) him_err
    (le_refl (trunc + prop + roundErr + 0)) him_r hz
  refine ⟨?_, hmain.2⟩
  have hzre : z.re = 0 := by
    have h := hz.1; dsimp [RBall.Contains] at h
    rw [hx0, hrx, sub_zero] at h
    exact abs_nonpos_iff.mp h
  have hre0 := powerSeries_re_zero_of_imag_odd hc hodd (le_trans (b.norm_le_rhoMax hz) hρ_ge) hρ1 hzre
  simp [RBall.Contains, RBall.exact, hre0]

/-! ### Complex power-series differentiation on the open unit disc `‖z‖ < 1` -/

/-- Termwise derivative of `powerSeries c` on `‖z‖ < 1` when `∀ n, |c n| ≤ 1`. -/
theorem hasDerivAt_powerSeries {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (powerSeries c)
      (∑' n : ℕ, (c (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * z ^ n) z := by
  set r : ℝ := (‖z‖ + 1) / 2
  have hzr : ‖z‖ < r := by simp only [r]; linarith
  have hr1 : r < 1 := by simp only [r]; linarith
  have hr0 : 0 ≤ r := le_trans (norm_nonneg z) hzr.le
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hzr
  have hsum_n1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ n) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := summable_nat_mul_geom hr0 hr1
    have h2 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
    simpa [Nat.cast_add, add_mul] using h1.add h2
  have hsum_n2 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ n) := by
    have hgeom : Summable (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) := by
      set s : ℝ := (r + 1) / 2
      have hrs : r < s := by simp only [s]; linarith
      have hs1 : s < 1 := by simp only [s]; linarith
      have hs0 : 0 < s := lt_trans hr_pos hrs
      have hratio : |r / s| < 1 := by
        rw [abs_of_nonneg (div_nonneg hr0 hs0.le), div_lt_one hs0]
        exact hrs
      have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (r / s) ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hratio
      have hbdd : ∀ᶠ n : ℕ in Filter.atTop, |(n : ℝ) ^ 2 * (r / s) ^ n| ≤ 1 := by
        have := htend.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
        refine this.mono fun n hn => ?_
        rw [Real.dist_eq, sub_zero] at hn
        exact hn.le
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hbdd
      rw [← summable_nat_add_iff M]
      refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
        ((summable_geometric_of_lt_one hs0.le hs1).comp_injective (add_left_injective M))
      intro k
      have hk := hM (k + M) (Nat.le_add_left M k)
      rw [abs_of_nonneg (by positivity), div_pow] at hk
      have hs_pow : 0 < s ^ (k + M) := pow_pos hs0 _
      have := mul_le_mul_of_nonneg_right hk hs_pow.le
      field_simp [hs_pow.ne'] at this
      simpa using this
    have h1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := summable_nat_mul_geom hr0 hr1
    have h2 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
    have hcomb : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ n) =
        fun n : ℕ => (n : ℝ) ^ 2 * r ^ n + (2 * ((n : ℝ) * r ^ n) + r ^ n) := by
      ext n; push_cast; ring
    rw [hcomb]
    exact hgeom.add ((h1.mul_left 2).add h2)
  have hsum_deriv : Summable (fun n : ℕ => (c (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * z ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ n) hsum_n1 fun n => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, norm_pow]
    have h1 : |c (n + 1)| * ((n + 1 : ℕ) : ℝ) * ‖z‖ ^ n ≤ 1 * ((n + 1 : ℕ) : ℝ) * r ^ n := by
      have ha : |c (n + 1)| * ((n + 1 : ℕ) : ℝ) ≤ 1 * ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (hc (n + 1)) (Nat.cast_nonneg _)
      exact mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg z) hzr.le n) (pow_nonneg (norm_nonneg z) n)
        (by positivity)
    simpa using h1
  set C : ℝ := (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ n) / r
  rw [hasDerivAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff]
  have htend_bound : Filter.Tendsto (fun w : ℂ => C * ‖w - z‖) (nhdsWithin z {z}ᶜ) (nhds 0) := by
    have h : Filter.Tendsto (fun w : ℂ => C * ‖w - z‖) (nhdsWithin z {z}ᶜ) (nhds (C * ‖z - z‖)) :=
      (continuous_const.mul (continuous_id.sub continuous_const).norm).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    simpa using h
  refine squeeze_zero_norm' ?_ htend_bound
  have hball : Metric.ball z (r - ‖z‖) ∈ nhds z := Metric.ball_mem_nhds z (by linarith)
  filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with w hw_ball hw_ne
  have hw_lt : ‖w‖ < r := by
    have hdist : ‖w - z‖ < r - ‖z‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
    have htri : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
      have : w = z + (w - z) := by ring
      conv_lhs => rw [this]
      exact norm_add_le _ _
    linarith
  have hw_ne_z : w - z ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hw_ne)
  have hsum_w := powerSeries_summable hc hw_lt.le hr1
  have hsum_z := powerSeries_summable hc hzr.le hr1
  have hslope_eq : slope (powerSeries c) z w -
      ∑' n : ℕ, (c (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * z ^ n =
      ∑' n : ℕ, (c (n + 1) : ℂ) *
        ((∑ i ∈ Finset.range (n + 1), w ^ i * z ^ (n - i)) - ((n + 1 : ℕ) : ℂ) * z ^ n) := by
    rw [slope_def_field]
    unfold powerSeries
    rw [← hsum_w.tsum_sub hsum_z, ← tsum_div_const]
    have hshift : (∑' n : ℕ, ((c n : ℂ) * w ^ n - (c n : ℂ) * z ^ n) / (w - z)) =
        ∑' n : ℕ, ((c (n + 1) : ℂ) * w ^ (n + 1) - (c (n + 1) : ℂ) * z ^ (n + 1)) / (w - z) := by
      have hsp := ((hsum_w.sub hsum_z).div_const (w - z)).sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, pow_zero, mul_one, sub_self, zero_div, zero_add] at hsp
      exact hsp.symm
    rw [hshift]
    have hsum1 : Summable (fun n : ℕ =>
        ((c (n + 1) : ℂ) * w ^ (n + 1) - (c (n + 1) : ℂ) * z ^ (n + 1)) / (w - z)) := by
      have h := ((hsum_w.sub hsum_z).div_const (w - z)).comp_injective Nat.succ_injective
      simpa using h
    rw [← hsum1.tsum_sub hsum_deriv]
    refine tsum_congr fun n => ?_
    have hgeom : (w - z) * ∑ i ∈ Finset.range (n + 1), w ^ i * z ^ (n - i) =
        w ^ (n + 1) - z ^ (n + 1) := by
      have h := geom_sum₂_mul w z (n + 1)
      rw [mul_comm] at h
      simpa [Nat.succ_sub_succ_eq_sub] using h
    have hdiv : ((c (n + 1) : ℂ) * w ^ (n + 1) - (c (n + 1) : ℂ) * z ^ (n + 1)) / (w - z) =
        (c (n + 1) : ℂ) * ∑ i ∈ Finset.range (n + 1), w ^ i * z ^ (n - i) := by
      rw [← mul_sub, ← hgeom, ← mul_assoc, mul_comm (c (n + 1) : ℂ) (w - z), mul_assoc,
        mul_div_cancel_left₀ _ hw_ne_z]
    rw [hdiv]; ring
  rw [hslope_eq]
  have hterm_le : ∀ n : ℕ,
      ‖(c (n + 1) : ℂ) * ((∑ i ∈ Finset.range (n + 1), w ^ i * z ^ (n - i)) -
        ((n + 1 : ℕ) : ℂ) * z ^ n)‖ ≤
      (‖w - z‖ / r) * (((n + 1 : ℕ) : ℝ) ^ 2 * r ^ n) := by
    intro n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hrewrite : (∑ i ∈ Finset.range (n + 1), w ^ i * z ^ (n - i)) - ((n + 1 : ℕ) : ℂ) * z ^ n =
        ∑ i ∈ Finset.range (n + 1), (w ^ i - z ^ i) * z ^ (n - i) := by
      have hconst : ((n + 1 : ℕ) : ℂ) * z ^ n = ∑ _i ∈ Finset.range (n + 1), z ^ n := by simp
      rw [hconst, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [sub_mul, ← pow_add, Nat.add_sub_of_le hin]
    rw [hrewrite]
    have hsum_bd : ‖∑ i ∈ Finset.range (n + 1), (w ^ i - z ^ i) * z ^ (n - i)‖ ≤
        (‖w - z‖ / r) * (((n + 1 : ℕ) : ℝ) ^ 2 * r ^ n) := by
      calc ‖∑ i ∈ Finset.range (n + 1), (w ^ i - z ^ i) * z ^ (n - i)‖
          ≤ ∑ i ∈ Finset.range (n + 1), ‖(w ^ i - z ^ i) * z ^ (n - i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range (n + 1), (‖w - z‖ / r) * (((n + 1 : ℕ) : ℝ) * r ^ n) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [norm_mul, norm_pow]
            cases i with
            | zero =>
              simp only [pow_zero, sub_self, norm_zero, zero_mul]
              positivity
            | succ j =>
              have hp := norm_pow_sub_pow_le hw_lt.le hzr.le (j + 1)
              have hzn : ‖z‖ ^ (n - (j + 1)) ≤ r ^ (n - (j + 1)) :=
                pow_le_pow_left₀ (norm_nonneg z) hzr.le _
              have hprod : ‖w ^ (j + 1) - z ^ (j + 1)‖ * ‖z‖ ^ (n - (j + 1)) ≤
                  (‖w - z‖ * ((j + 1 : ℕ) : ℝ) * r ^ j) * r ^ (n - (j + 1)) :=
                mul_le_mul hp hzn (pow_nonneg (norm_nonneg z) _) (by positivity)
              have hpow_r : r ^ j * r ^ (n - (j + 1)) = r ^ n / r := by
                rw [← pow_add, eq_div_iff hr_pos.ne', ← pow_succ]
                congr 1; omega
              have hj_le : ((j + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ n + 1)
              calc ‖w ^ (j + 1) - z ^ (j + 1)‖ * ‖z‖ ^ (n - (j + 1))
                  ≤ ‖w - z‖ * ((j + 1 : ℕ) : ℝ) * (r ^ j * r ^ (n - (j + 1))) := by linarith
                _ = (‖w - z‖ / r) * (((j + 1 : ℕ) : ℝ) * r ^ n) := by rw [hpow_r]; ring
                _ ≤ (‖w - z‖ / r) * (((n + 1 : ℕ) : ℝ) * r ^ n) := by
                    gcongr
        _ = (‖w - z‖ / r) * (((n + 1 : ℕ) : ℝ) ^ 2 * r ^ n) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
    have hmul := mul_le_mul (hc (n + 1)) hsum_bd (norm_nonneg _) zero_le_one
    simpa using hmul
  have hle := norm_tsum_le_of_le hterm_le (hsum_n2.mul_left (‖w - z‖ / r))
  rw [tsum_mul_left] at hle
  have hC : (‖w - z‖ / r) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ n = C * ‖w - z‖ := by
    simp only [C]; ring
  linarith

/-- Helper: if `f : ℂ → ℂ` has derivative `0` everywhere on the open disc `‖w‖ < R` (`R > 0`),
    then `f z = f 0` for all `‖z‖ < R`. -/
private theorem eq_zero_of_hasDerivAt_zero_on_ball {f : ℂ → ℂ} {R : ℝ}
    (hderiv : ∀ w : ℂ, ‖w‖ < R → HasDerivAt f 0 w) {z : ℂ} (hz : ‖z‖ < R) :
    f z = f 0 := by
  let g : ℝ → ℂ := fun t => f ((t : ℂ) * z)
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have hnorm : ‖(t : ℂ) * z‖ < R := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) ht.2) hz
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    simpa [g] using (hderiv ((t : ℂ) * z) hnorm).comp t hlin
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := (0 : ℝ)) (b := 1)
    (C := 0) (fun t ht => (hg t ht).hasDerivWithinAt) (fun _ _ => by simp) 1 ⟨zero_le_one, le_rfl⟩
  simp only [g, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, zero_mul,
    norm_le_zero_iff, sub_eq_zero] at hmvt
  exact hmvt

/-! ### Exact coefficient definitions, `|c_n| ≤ 1` bounds & `HasSum` for all 9 `ball-series.ts` functions -/

/-- Taylor coefficients of `sin z` (`ball-series.ts:19, 118-119`). -/
noncomputable def sinCoeff (n : ℕ) : ℝ :=
  if n % 2 = 1 then (-1 : ℝ) ^ (n / 2) / (Nat.factorial n : ℝ) else 0

/-- Taylor coefficients of `sinh z` (`ball-series.ts:120-121`). -/
noncomputable def sinhCoeff (n : ℕ) : ℝ :=
  if n % 2 = 1 then 1 / (Nat.factorial n : ℝ) else 0

/-- Taylor coefficients of `cos z - 1` (`ball-series.ts:20, 108-112`). -/
noncomputable def cosm1Coeff (n : ℕ) : ℝ :=
  if 2 ≤ n ∧ n % 2 = 0 then (-1 : ℝ) ^ (n / 2) / (Nat.factorial n : ℝ) else 0

/-- Taylor coefficients of `1 - cos z` (`ball-series.ts:108-112`). -/
noncomputable def negcosm1Coeff (n : ℕ) : ℝ :=
  -cosm1Coeff n

/-- Taylor coefficients of `atanh z` (`ball-series.ts:124-125`). -/
noncomputable def atanhCoeff (n : ℕ) : ℝ :=
  if n % 2 = 1 then 1 / (n : ℝ) else 0

/-- Taylor coefficients of `arctan z` (`ball-series.ts:21, 122-123`). -/
noncomputable def arctanCoeff (n : ℕ) : ℝ :=
  if n % 2 = 1 then (-1 : ℝ) ^ (n / 2) / (n : ℝ) else 0

/-- Taylor coefficients of `arcsin z` (`ball-series.ts:22, 126-127`). -/
noncomputable def arcsinCoeff (n : ℕ) : ℝ :=
  if n % 2 = 1 then (Nat.choose (n - 1) (n / 2) : ℝ) / ((4 : ℝ) ^ (n / 2) * (n : ℝ)) else 0

/-- Taylor coefficients of `tan z` via the ODE recurrence `(n+1) a_{n+1} = ∑_{j=0}^n a_j a_{n-j}`
    (`ball-series.ts:23-25, 128-132`). -/
noncomputable def tanCoeff : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    ((Finset.range (n + 2)).attach.sum fun ⟨j, hj⟩ =>
      have : j < n + 2 := Finset.mem_range.mp hj
      have : n + 1 - j < n + 2 := by omega
      tanCoeff j * tanCoeff (n + 1 - j)) / ((n + 2 : ℕ) : ℝ)
termination_by n => n

theorem tanCoeff_zero : tanCoeff 0 = 0 := by rw [tanCoeff]

theorem tanCoeff_one : tanCoeff 1 = 1 := by rw [tanCoeff]

theorem tanCoeff_succ_succ (n : ℕ) :
    tanCoeff (n + 2) =
      (∑ j ∈ Finset.range (n + 2), tanCoeff j * tanCoeff (n + 1 - j)) / ((n + 2 : ℕ) : ℝ) := by
  conv_lhs => rw [tanCoeff]
  congr 1
  exact Finset.sum_attach (Finset.range (n + 2)) (fun j => tanCoeff j * tanCoeff (n + 1 - j))

/-- Taylor coefficients of `tanh z` (`ball-series.ts:26, 128-132`). -/
noncomputable def tanhCoeff (n : ℕ) : ℝ :=
  if n % 2 = 1 then (-1 : ℝ) ^ (n / 2) * tanCoeff n else 0

/-- Principal complex `arctan` via `invAtanh`: `-i · invAtanh (i · z)`. -/
noncomputable def invArctan (z : ℂ) : ℂ :=
  -Complex.I * invAtanh (Complex.I * z)

theorem tan_invArctan {z : ℂ} (hp : 1 + Complex.I * z ≠ 0) (hm : 1 - Complex.I * z ≠ 0) :
    Complex.tan (invArctan z) = z := by
  unfold invArctan
  set w : ℂ := invAtanh (Complex.I * z)
  have htanh : Complex.tanh w = Complex.I * z := tanh_invAtanh hp hm
  rw [Complex.tan_eq_sin_div_cos, Complex.sin, Complex.cos]
  have h1 : (-Complex.I * w) * Complex.I = w := by linear_combination -w * Complex.I_mul_I
  have h2 : -(-Complex.I * w) * Complex.I = -w := by rw [neg_mul, h1]
  rw [h2, h1]
  have hcosh_ne : Complex.exp w + Complex.exp (-w) ≠ 0 := by
    intro h0
    rw [Complex.tanh_eq_sinh_div_cosh, Complex.cosh, h0, zero_div, div_zero] at htanh
    have hz0 : z = 0 := (mul_eq_zero.mp htanh.symm).resolve_left Complex.I_ne_zero
    subst hz0
    simp [w, invAtanh_zero] at h0
  have hstep : (Complex.exp (-w) - Complex.exp w) * Complex.I / 2 /
      ((Complex.exp w + Complex.exp (-w)) / 2) = -Complex.I * Complex.tanh w := by
    rw [Complex.tanh_eq_sinh_div_cosh, Complex.sinh, Complex.cosh]
    field_simp [hcosh_ne]
    ring
  rw [hstep, htanh]
  linear_combination -z * Complex.I_mul_I

/-! #### Coefficient bounds `|c n| ≤ 1`, lowest degree & parity -/

theorem sinCoeff_abs_le_one (n : ℕ) : |sinCoeff n| ≤ 1 := by
  unfold sinCoeff
  split_ifs
  · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by exact_mod_cast Nat.factorial_pos n)]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos n) (by exact_mod_cast (Nat.factorial_pos n).le)
  · simp

theorem sinhCoeff_abs_le_one (n : ℕ) : |sinhCoeff n| ≤ 1 := by
  unfold sinhCoeff
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos n) (by exact_mod_cast (Nat.factorial_pos n).le)
  · simp

theorem cosm1Coeff_abs_le_one (n : ℕ) : |cosm1Coeff n| ≤ 1 := by
  unfold cosm1Coeff
  split_ifs
  · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by exact_mod_cast Nat.factorial_pos n)]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos n) (by exact_mod_cast (Nat.factorial_pos n).le)
  · simp

theorem negcosm1Coeff_abs_le_one (n : ℕ) : |negcosm1Coeff n| ≤ 1 := by
  unfold negcosm1Coeff
  rw [abs_neg]
  exact cosm1Coeff_abs_le_one n

theorem atanhCoeff_abs_le_one (n : ℕ) : |atanhCoeff n| ≤ 1 := by
  unfold atanhCoeff
  split_ifs with h
  · have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ hn (by positivity)
  · simp

theorem arctanCoeff_abs_le_one (n : ℕ) : |arctanCoeff n| ≤ 1 := by
  unfold arctanCoeff
  split_ifs with h
  · have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by linarith)]
    exact div_le_one_of_le₀ hn (by linarith)
  · simp

/-- Central binomial bound (`ball-series.ts:22`): `C(2k, k) ≤ 4^k`. -/
theorem choose_two_mul_le_four_pow (k : ℕ) : Nat.choose (2 * k) k ≤ 4 ^ k := by
  have hmem : k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
  have h1 : Nat.choose (2 * k) k ≤ ∑ i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  rw [Nat.sum_range_choose (2 * k)] at h1
  have h2 : 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
  omega

theorem arcsinCoeff_abs_le_one (n : ℕ) : |arcsinCoeff n| ≤ 1 := by
  unfold arcsinCoeff
  split_ifs with h
  · rw [abs_of_nonneg (by positivity)]
    have hch : (Nat.choose (n - 1) (n / 2) : ℝ) ≤ (4 : ℝ) ^ (n / 2) := by
      have h2k : n - 1 = 2 * (n / 2) := by omega
      rw [h2k]
      exact_mod_cast choose_two_mul_le_four_pow (n / 2)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hden : (4 : ℝ) ^ (n / 2) ≤ (4 : ℝ) ^ (n / 2) * (n : ℝ) :=
      le_mul_of_one_le_right (by positivity) hn1
    exact div_le_one_of_le₀ (le_trans hch hden) (by positivity)
  · simp

/-- Tangent coefficients vanish at all even indices (`ball-series.ts:23, 114`). -/
theorem tanCoeff_even : ∀ n : ℕ, n % 2 = 0 → tanCoeff n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro heven
    match n with
    | 0 => exact tanCoeff_zero
    | 1 => omega
    | k + 2 =>
      rw [tanCoeff_succ_succ]
      have hzero : ∑ j ∈ Finset.range (k + 2), tanCoeff j * tanCoeff (k + 1 - j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjlt : j < k + 2 := Finset.mem_range.mp hj
        by_cases hje : j % 2 = 0
        · rw [ih j hjlt hje, zero_mul]
        · have hother : (k + 1 - j) % 2 = 0 := by omega
          rw [ih (k + 1 - j) (by omega) hother, mul_zero]
      rw [hzero, zero_div]

/-- Tangent coefficients satisfy `0 ≤ tanCoeff n ≤ 1` for ALL `n : ℕ`
    (`ball-series.ts:23-25`, proved directly from the ODE recurrence!). -/
theorem tanCoeff_bounds : ∀ n : ℕ, 0 ≤ tanCoeff n ∧ tanCoeff n ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [tanCoeff_zero]
    | 1 => simp [tanCoeff_one]
    | k + 2 =>
      rw [tanCoeff_succ_succ]
      have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      constructor
      · refine div_nonneg (Finset.sum_nonneg fun j hj => ?_) hpos.le
        have hjlt : j < k + 2 := Finset.mem_range.mp hj
        exact mul_nonneg (ih j hjlt).1 (ih (k + 1 - j) (by omega)).1
      · rw [div_le_one hpos]
        have hsum_le : ∑ j ∈ Finset.range (k + 2), tanCoeff j * tanCoeff (k + 1 - j) ≤
            ∑ _j ∈ Finset.range (k + 2), (1 : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjlt : j < k + 2 := Finset.mem_range.mp hj
          have h1 := ih j hjlt
          have h2 := ih (k + 1 - j) (by omega)
          nlinarith
        simpa using hsum_le

theorem tanCoeff_abs_le_one (n : ℕ) : |tanCoeff n| ≤ 1 := by
  have h := tanCoeff_bounds n
  rw [abs_of_nonneg h.1]
  exact h.2

theorem tanhCoeff_abs_le_one (n : ℕ) : |tanhCoeff n| ≤ 1 := by
  unfold tanhCoeff
  split_ifs
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact tanCoeff_abs_le_one n
  · simp

theorem tanCoeff_three : tanCoeff 3 = 1 / 3 := by
  have h2 : tanCoeff 2 = 0 := tanCoeff_even 2 (by decide)
  rw [tanCoeff_succ_succ]
  simp [Finset.sum_range_succ, tanCoeff_zero, tanCoeff_one, h2]

/-! #### Exact `HasSum` / `powerSeries` identities for all 9 functions -/

/-- Exact power series for `Complex.sinh z` on all of `ℂ`. -/
theorem powerSeries_sinh (z : ℂ) : powerSeries sinhCoeff z = Complex.sinh z := by
  have h1 : HasSum (fun n : ℕ => z ^ n / (Nat.factorial n : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have h2 : HasSum (fun n : ℕ => (-z) ^ n / (Nat.factorial n : ℂ)) (Complex.exp (-z)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (-z)
  have hsub := (h1.sub h2).div_const (2 : ℂ)
  rw [← Complex.sinh] at hsub
  have heq : (fun n : ℕ => (sinhCoeff n : ℂ) * z ^ n) =
      fun n : ℕ => (z ^ n / (Nat.factorial n : ℂ) - (-z) ^ n / (Nat.factorial n : ℂ)) / 2 := by
    ext n
    unfold sinhCoeff
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hmod : (k + k) % 2 ≠ 1 := by omega
      rw [if_neg hmod, show k + k = 2 * k by omega, neg_pow,
        show (-1 : ℂ) ^ (2 * k) = 1 by simp [pow_mul]]
      simp
    · have hmod : (2 * k + 1) % 2 = 1 := by omega
      rw [if_pos hmod, neg_pow, show (-1 : ℂ) ^ (2 * k + 1) = -1 by simp [pow_succ, pow_mul]]
      push_cast; ring
  unfold powerSeries
  rw [heq, hsub.tsum_eq]

/-- Exact power series for `Complex.sin z` on all of `ℂ`. -/
theorem powerSeries_sin (z : ℂ) : powerSeries sinCoeff z = Complex.sin z := by
  have h := powerSeries_sinh (z * Complex.I)
  have hsin : Complex.sin z = -Complex.I * Complex.sinh (z * Complex.I) := by
    rw [Complex.sin, Complex.sinh]
    have hmul : -(z * Complex.I) = -z * Complex.I := by ring
    rw [hmul]
    ring
  rw [hsin, ← h]
  unfold powerSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold sinCoeff sinhCoeff
  split_ifs with hodd
  · rw [mul_pow]
    have hn : n = 2 * (n / 2) + 1 := by omega
    have hIpow : Complex.I ^ n = (-1 : ℂ) ^ (n / 2) * Complex.I := by
      conv_lhs => rw [hn]
      rw [pow_succ, pow_mul, Complex.I_sq]
    rw [hIpow]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp

/-- Exact power series for `Complex.cos z - 1` on all of `ℂ`. -/
theorem powerSeries_cosm1 (z : ℂ) : powerSeries cosm1Coeff z = Complex.cos z - 1 := by
  have h1 : HasSum (fun n : ℕ => (z * Complex.I) ^ n / (Nat.factorial n : ℂ))
      (Complex.exp (z * Complex.I)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (z * Complex.I)
  have h2 : HasSum (fun n : ℕ => (-(z * Complex.I)) ^ n / (Nat.factorial n : ℂ))
      (Complex.exp (-(z * Complex.I))) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (-(z * Complex.I))
  have hadd := (h1.add h2).div_const (2 : ℂ)
  rw [show -(z * Complex.I) = -z * Complex.I by ring, ← Complex.cos] at hadd
  have hsum_all := hadd.summable
  have hsplit := hsum_all.sum_add_tsum_nat_add 1
  rw [hadd.tsum_eq] at hsplit
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsplit
  have h11 : ((1 : ℂ) + 1) / 2 = 1 := by norm_num
  rw [h11] at hsplit
  have hcos_sub : Complex.cos z - 1 =
      ∑' k : ℕ, ((z * Complex.I) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ) +
        (-z * Complex.I) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ)) / 2 := by
    linear_combination -hsplit
  rw [hcos_sub]
  have hsum_cm1 : Summable (fun n : ℕ => (cosm1Coeff n : ℂ) * z ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ‖z‖ ^ n / (Nat.factorial n : ℝ))
      (Real.summable_pow_div_factorial ‖z‖) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    unfold cosm1Coeff
    split_ifs
    · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by exact_mod_cast Nat.factorial_pos n),
        one_div_mul_eq_div]
    · simp; positivity
  unfold powerSeries
  have hshift := hsum_cm1.sum_add_tsum_nat_add 1
  have h0 : cosm1Coeff 0 = 0 := by simp [cosm1Coeff]
  simp only [Finset.sum_range_one, h0, Complex.ofReal_zero, zero_mul, zero_add] at hshift
  rw [← hshift]
  refine tsum_congr fun k => ?_
  unfold cosm1Coeff
  have hneg : (-z * Complex.I) ^ (k + 1) = (-1 : ℂ) ^ (k + 1) * (z * Complex.I) ^ (k + 1) := by
    rw [show -z * Complex.I = -(z * Complex.I) by ring, neg_pow]
  rw [hneg]
  rcases Nat.even_or_odd (k + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hcond : 2 ≤ k + 1 ∧ (k + 1) % 2 = 0 := by omega
    rw [if_pos hcond, show (-1 : ℂ) ^ (k + 1) = 1 by rw [hj, show j + j = 2 * j by omega]; simp [pow_mul],
      mul_pow]
    have hIpow : Complex.I ^ (k + 1) = (-1 : ℂ) ^ ((k + 1) / 2) := by
      have : k + 1 = 2 * ((k + 1) / 2) := by omega
      conv_lhs => rw [this]
      rw [pow_mul, Complex.I_sq]
    rw [hIpow]
    push_cast; ring
  · have hcond : ¬ (2 ≤ k + 1 ∧ (k + 1) % 2 = 0) := by omega
    rw [if_neg hcond, show (-1 : ℂ) ^ (k + 1) = -1 by rw [hj]; simp [pow_succ, pow_mul]]
    simp; ring

/-- Exact power series for `1 - Complex.cos z` on all of `ℂ`. -/
theorem powerSeries_negcosm1 (z : ℂ) : powerSeries negcosm1Coeff z = 1 - Complex.cos z := by
  have h : powerSeries negcosm1Coeff z = -powerSeries cosm1Coeff z := by
    unfold powerSeries negcosm1Coeff
    rw [← tsum_neg]
    refine tsum_congr fun n => by push_cast; ring
  rw [h, powerSeries_cosm1 z]; ring

/-- Exact power series for `invAtanh z` on the open unit disc `‖z‖ < 1`. -/
theorem powerSeries_invAtanh {z : ℂ} (hz : ‖z‖ < 1) :
    powerSeries atanhCoeff z = invAtanh z := by
  have hnot_cut : ∀ w : ℂ, ‖w‖ < 1 → ¬ OnAsinCut w := by
    intro w hw ⟨him, hre⟩
    have hnorm : |w.re| = ‖w‖ := by
      rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq, Real.sqrt_sq_eq_abs]
    rcases hre with h1 | h2
    · rw [abs_of_neg (by linarith)] at hnorm; linarith
    · rw [abs_of_pos (by linarith)] at hnorm; linarith
  have hderiv : ∀ w : ℂ, ‖w‖ < 1 →
      HasDerivAt (fun u => powerSeries atanhCoeff u - invAtanh u) 0 w := by
    intro w hw
    have hd1 := hasDerivAt_powerSeries atanhCoeff_abs_le_one hw
    have hd2 := hasDerivAt_invAtanh (hnot_cut w hw)
    have hgeom : (∑' n : ℕ, (atanhCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) = (1 - w ^ 2)⁻¹ := by
      have hw2 : ‖w ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg w]
      have hgs := hasSum_geometric_of_norm_lt_one hw2
      have hterm : (fun n : ℕ => (atanhCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) =
          fun n : ℕ => if n % 2 = 0 then w ^ n else 0 := by
        ext n
        unfold atanhCoeff
        split_ifs with h1 h2 h2
        · have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          push_cast; field_simp [hne]
        · omega
        · omega
        · simp
      rw [hterm]
      have heven_sum : HasSum (fun n : ℕ => if n % 2 = 0 then w ^ n else 0) ((1 - w ^ 2)⁻¹) := by
        have hinj : Function.Injective (fun k : ℕ => 2 * k) := by
          intro a b hab; dsimp only at hab; omega
        rw [← Function.Injective.hasSum_iff hinj]
        · convert hgs using 1
          ext k
          dsimp only [Function.comp_apply]
          have hmod : (2 * k) % 2 = 0 := by omega
          rw [if_pos hmod, pow_mul]
        · intro n hn
          have hodd : n % 2 ≠ 0 := by
            intro hev; apply hn; exact ⟨n / 2, by dsimp only; omega⟩
          rw [if_neg hodd]
      exact heven_sum.tsum_eq
    rw [hgeom] at hd1
    simpa using hd1.sub hd2
  have heq := eq_zero_of_hasDerivAt_zero_on_ball hderiv hz
  have h0 : powerSeries atanhCoeff 0 = 0 := by
    unfold powerSeries
    have hterm : ∀ n : ℕ, (atanhCoeff n : ℂ) * (0 : ℂ) ^ n = 0 := by
      intro n; cases n with
      | zero => simp [atanhCoeff]
      | succ k => simp
    simp [hterm]
  rw [h0, invAtanh_zero, sub_zero, sub_eq_zero] at heq
  exact heq

/-- Exact power series for `invArctan z` on the open unit disc `‖z‖ < 1`. -/
theorem powerSeries_invArctan {z : ℂ} (hz : ‖z‖ < 1) :
    powerSeries arctanCoeff z = invArctan z := by
  have hIz : ‖Complex.I * z‖ < 1 := by simpa [norm_mul] using hz
  unfold invArctan
  rw [← powerSeries_invAtanh hIz]
  unfold powerSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold arctanCoeff atanhCoeff
  split_ifs with hodd
  · rw [mul_pow]
    have hn : n = 2 * (n / 2) + 1 := by omega
    have hIpow : Complex.I ^ n = (-1 : ℂ) ^ (n / 2) * Complex.I := by
      conv_lhs => rw [hn]
      rw [pow_succ, pow_mul, Complex.I_sq]
    rw [hIpow]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp

private theorem cpow_half_sq_series {w : ℂ} (hw : w ≠ 0) :
    (w ^ ((1 : ℂ) / 2)) ^ 2 = w := by
  rw [sq, ← Complex.cpow_add _ _ hw]
  norm_num

private theorem hasDerivAt_cpow_half_series {w : ℂ} (hw : w ∈ Complex.slitPlane) :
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
  have hw2 : (w ^ ((1 : ℂ) / 2)) ^ 2 = w := cpow_half_sq_series hne
  have hpow_ne : w ^ ((1 : ℂ) / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _
  field_simp [hne, hpow_ne]
  linear_combination -hw2

/-- Exact power series for `invAsin z` on the open unit disc `‖z‖ < 1`. -/
theorem powerSeries_invAsin {z : ℂ} (hz : ‖z‖ < 1) :
    powerSeries arcsinCoeff z = invAsin z := by
  let b : ℕ → ℝ := fun k => (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k
  have hb_le : ∀ k, |b k| ≤ 1 := by
    intro k
    simp only [b, abs_of_nonneg (by positivity : 0 ≤ (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k)]
    exact div_le_one_of_le₀ (by exact_mod_cast choose_two_mul_le_four_pow k) (by positivity)
  have hb_rec : ∀ k : ℕ, 2 * ((k + 1 : ℕ) : ℝ) * b (k + 1) = (2 * (k : ℝ) + 1) * b k := by
    intro k
    simp only [b]
    have hch : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have h1 := Nat.add_one_mul_choose_eq (2 * k + 1) k
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
        have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
        rw [show 2 * k + 1 - k = k + 1 by omega] at h
        exact h
      have h4 : Nat.choose (2 * (k + 1)) (k + 1) =
          Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ]
      have h1' := Nat.add_one_mul_choose_eq (2 * k) k
      nlinarith
    have hchR : ((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
      exact_mod_cast hch
    rw [pow_succ (4 : ℝ) k]
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h4]
    linarith
  -- Step 1: `(1 - w) * (powerSeries b w)^2 = 1` on `‖w‖ < 1`
  have hg_sq : ∀ w : ℂ, ‖w‖ < 1 → (1 - w) * (powerSeries b w) ^ 2 = 1 := by
    have hode : ∀ w : ℂ, ‖w‖ < 1 →
        HasDerivAt (fun u => (1 - u) * (powerSeries b u) ^ 2) 0 w := by
      intro w hw
      have hd_g := hasDerivAt_powerSeries hb_le hw
      have hd_1m : HasDerivAt (fun u : ℂ => 1 - u) (-1) w := by
        simpa using (hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)
      have hd_g2 : HasDerivAt (fun u : ℂ => (powerSeries b u) ^ 2)
          (2 * powerSeries b w * ∑' n : ℕ, (b (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) w := by
        have := hd_g.pow 2
        simpa [pow_one, mul_comm, mul_assoc, mul_left_comm] using this
      have hd_prod := hd_1m.mul hd_g2
      -- Show `2 * (1 - w) * g'(w) = g(w)`
      have h2g' : 2 * (1 - w) * (∑' n : ℕ, (b (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) =
          powerSeries b w := by
        have hsum_d : Summable (fun n : ℕ => (b (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) := by
          set r := (‖w‖ + 1) / 2
          have hwr : ‖w‖ ≤ r := by simp only [r]; linarith
          have hr1 : r < 1 := by simp only [r]; linarith
          have hr0 : 0 ≤ r := le_trans (norm_nonneg w) hwr
          have h1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := summable_nat_mul_geom hr0 hr1
          have h2 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
          refine Summable.of_norm_bounded (g := fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ n)
            (by simpa [Nat.cast_add, add_mul] using h1.add h2) fun n => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, norm_pow]
          have := mul_le_mul (mul_le_mul_of_nonneg_right (hb_le (n + 1)) (Nat.cast_nonneg (n + 1)))
            (pow_le_pow_left₀ (norm_nonneg w) hwr n) (pow_nonneg (norm_nonneg w) n) (by positivity)
          simpa using this
        have hsum_wd : Summable (fun n : ℕ =>
            2 * (b n : ℂ) * (n : ℂ) * w ^ n) := by
          have hsh := (hsum_d.mul_left (2 * w))
          rw [← summable_nat_add_iff 1]
          refine hsh.congr fun n => ?_
          rw [pow_succ]; ring
        have hmul_w : 2 * w * (∑' n : ℕ, (b (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) =
            ∑' n : ℕ, 2 * (b n : ℂ) * (n : ℂ) * w ^ n := by
          rw [← tsum_mul_left]
          have hsp := hsum_wd.sum_add_tsum_nat_add 1
          simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, zero_add] at hsp
          rw [← hsp]
          refine tsum_congr fun n => by rw [pow_succ]; ring
        have hmul_2 : 2 * (∑' n : ℕ, (b (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) =
            ∑' n : ℕ, 2 * (b (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n := by
          rw [← tsum_mul_left]
          refine tsum_congr fun n => by ring
        have hsplit : 2 * (1 - w) * (∑' n : ℕ, (b (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) =
            2 * (∑' n : ℕ, (b (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) -
            2 * w * (∑' n : ℕ, (b (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) := by ring
        rw [hsplit, hmul_2, hmul_w]
        have hsum_2d : Summable (fun n : ℕ => 2 * (b (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) := by
          simpa [mul_assoc] using hsum_d.mul_left (2 : ℂ)
        rw [← hsum_2d.tsum_sub hsum_wd]
        unfold powerSeries
        refine tsum_congr fun n => ?_
        have hrecC : 2 * ((n + 1 : ℕ) : ℂ) * (b (n + 1) : ℂ) = (2 * (n : ℂ) + 1) * (b n : ℂ) := by
          exact_mod_cast hb_rec n
        linear_combination hrecC * w ^ n
      convert hd_prod using 1
      have h : (-1 : ℂ) * powerSeries b w ^ 2 +
          (1 - w) * (2 * powerSeries b w * ∑' n : ℕ, (b (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) =
          powerSeries b w *
            (2 * (1 - w) * (∑' n : ℕ, (b (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) - powerSeries b w) := by
        ring
      rw [h, h2g', sub_self, mul_zero]
    intro w hw
    have heq := eq_zero_of_hasDerivAt_zero_on_ball hode hw
    have hb0 : powerSeries b 0 = 1 := by
      unfold powerSeries
      have hsp := (powerSeries_summable hb_le (by simp : ‖(0 : ℂ)‖ ≤ (0 : ℝ)) zero_lt_one).sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, pow_zero, mul_one, b, mul_zero, Nat.choose_zero_right,
        Nat.cast_one, div_one, zero_pow (Nat.succ_ne_zero _), mul_zero, tsum_zero, add_zero] at hsp
      exact hsp.symm
    rw [hb0] at heq
    simpa using heq
  -- Step 2: `powerSeries b (w^2) = ((1 - w)^(1/2) * (1 + w)^(1/2))⁻¹` on `‖w‖ < 1`
  have hnot_cut : ∀ w : ℂ, ‖w‖ < 1 → ¬ OnAsinCut w := by
    intro w hw ⟨him, hre⟩
    have hnorm : |w.re| = ‖w‖ := by
      rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq, Real.sqrt_sq_eq_abs]
    rcases hre with h1 | h2
    · rw [abs_of_neg (by linarith)] at hnorm; linarith
    · rw [abs_of_pos (by linarith)] at hnorm; linarith
  have hmatch : ∀ w : ℂ, ‖w‖ < 1 →
      powerSeries b (w ^ 2) = ((1 - w) ^ ((1 : ℂ) / 2) * (1 + w) ^ ((1 : ℂ) / 2))⁻¹ := by
    intro w hw
    let h : ℝ → ℂ := fun t =>
      powerSeries b (((t : ℂ) * w) ^ 2) *
        ((1 - (t : ℂ) * w) ^ ((1 : ℂ) / 2) * (1 + (t : ℂ) * w) ^ ((1 : ℂ) / 2))
    have hh_sq : ∀ t ∈ Set.Icc (0 : ℝ) 1, (h t) ^ 2 = 1 := by
      intro t ht
      have htw : ‖(t : ℂ) * w‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg w) ht.2) hw
      have htw2 : ‖((t : ℂ) * w) ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg ((t : ℂ) * w)]
      have h1m : 1 - (t : ℂ) * w ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_not_onAsinCut (hnot_cut _ htw))
      have h1p : 1 + (t : ℂ) * w ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane_of_not_onAsinCut (hnot_cut _ htw))
      dsimp only [h]
      have hmul2 : ((1 - (t : ℂ) * w) ^ ((1 : ℂ) / 2) * (1 + (t : ℂ) * w) ^ ((1 : ℂ) / 2)) ^ 2 =
          (1 - (t : ℂ) * w) * (1 + (t : ℂ) * w) := by
        rw [mul_pow, cpow_half_sq_series h1m, cpow_half_sq_series h1p]
      rw [mul_pow, hmul2]
      have hprod : (1 - (t : ℂ) * w) * (1 + (t : ℂ) * w) = 1 - ((t : ℂ) * w) ^ 2 := by ring
      rw [hprod, mul_comm]
      exact hg_sq _ htw2
    have hh_cont : ContinuousOn h (Set.Icc 0 1) := by
      intro t ht
      have htw : ‖(t : ℂ) * w‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg w) ht.2) hw
      have htw2 : ‖((t : ℂ) * w) ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg ((t : ℂ) * w)]
      have hc1 : ContinuousAt (fun s : ℝ => powerSeries b (((s : ℂ) * w) ^ 2)) t := by
        have hsq_c : ContinuousAt (fun s : ℝ => ((s : ℂ) * w) ^ 2) t :=
          ((Complex.continuous_ofReal.mul continuous_const).pow 2).continuousAt
        exact ContinuousAt.comp (g := powerSeries b) (f := fun s : ℝ => ((s : ℂ) * w) ^ 2)
          (hasDerivAt_powerSeries hb_le htw2).continuousAt hsq_c
      have hc2 : ContinuousAt (fun s : ℝ => (1 - (s : ℂ) * w) ^ ((1 : ℂ) / 2)) t := by
        have hlin : ContinuousAt (fun s : ℝ => (1 : ℂ) - (s : ℂ) * w) t :=
          (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousAt
        exact ContinuousAt.comp (g := fun u : ℂ => u ^ ((1 : ℂ) / 2))
          (f := fun s : ℝ => (1 : ℂ) - (s : ℂ) * w)
          (hasDerivAt_cpow_half_series
            (one_sub_mem_slitPlane_of_not_onAsinCut (hnot_cut _ htw))).continuousAt hlin
      have hc3 : ContinuousAt (fun s : ℝ => (1 + (s : ℂ) * w) ^ ((1 : ℂ) / 2)) t := by
        have hlin : ContinuousAt (fun s : ℝ => (1 : ℂ) + (s : ℂ) * w) t :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
        exact ContinuousAt.comp (g := fun u : ℂ => u ^ ((1 : ℂ) / 2))
          (f := fun s : ℝ => (1 : ℂ) + (s : ℂ) * w)
          (hasDerivAt_cpow_half_series
            (one_add_mem_slitPlane_of_not_onAsinCut (hnot_cut _ htw))).continuousAt hlin
      exact (hc1.mul (hc2.mul hc3)).continuousWithinAt
    -- Since `(h t).re ∈ {-1, 1}` on the connected interval `[0, 1]` and `h 0 = 1`, `h 1 = 1`
    have hh0 : h 0 = 1 := by
      dsimp only [h]
      have hb0 : powerSeries b 0 = 1 := by
        unfold powerSeries
        have hsp := (powerSeries_summable hb_le (by simp : ‖(0 : ℂ)‖ ≤ (0 : ℝ)) zero_lt_one).sum_add_tsum_nat_add 1
        simp only [Finset.sum_range_one, pow_zero, mul_one, b, mul_zero, Nat.choose_zero_right,
          Nat.cast_one, div_one, zero_pow (Nat.succ_ne_zero _), mul_zero, tsum_zero, add_zero] at hsp
        exact hsp.symm
      simp [hb0]
    have hh_re_pos : 0 < (h 1).re := by
      by_contra hle
      push_neg at hle
      have hre_cont : ContinuousOn (fun t => (h t).re) (Set.Icc 0 1) :=
        Complex.continuous_re.comp_continuousOn hh_cont
      have h0_mem : (0 : ℝ) ∈ Set.Icc (h 1).re (h 0).re := ⟨hle, by simp [hh0]⟩
      obtain ⟨t0, ht0_mem, ht0_eq⟩ :=
        intermediate_value_Icc' zero_le_one hre_cont h0_mem
      dsimp only at ht0_eq
      have hsq := hh_sq t0 ht0_mem
      have hval : h t0 = 1 ∨ h t0 = -1 := sq_eq_one_iff.mp hsq
      rcases hval with h1 | hm1
      · rw [h1] at ht0_eq; simp at ht0_eq
      · rw [hm1] at ht0_eq; simp at ht0_eq
    have hh1 : h 1 = 1 := by
      rcases sq_eq_one_iff.mp (hh_sq 1 ⟨zero_le_one, le_rfl⟩) with h1 | hm1
      · exact h1
      · rw [hm1] at hh_re_pos; norm_num at hh_re_pos
    dsimp only [h] at hh1
    simp only [Complex.ofReal_one, one_mul] at hh1
    exact eq_inv_of_mul_eq_one_left hh1
  -- Step 3: derivative of `powerSeries arcsinCoeff` equals `powerSeries b (w^2) = invAsin' w`
  have hderiv : ∀ w : ℂ, ‖w‖ < 1 →
      HasDerivAt (fun u => powerSeries arcsinCoeff u - invAsin u) 0 w := by
    intro w hw
    have hd1 := hasDerivAt_powerSeries arcsinCoeff_abs_le_one hw
    have hd2 := hasDerivAt_invAsin (hnot_cut w hw)
    have hd_eq : (∑' n : ℕ, (arcsinCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) =
        powerSeries b (w ^ 2) := by
      have hw2 : ‖w ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg w]
      have hsum_b := powerSeries_summable hb_le (le_refl ‖w ^ 2‖) hw2
      have hterm : (fun n : ℕ => (arcsinCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) =
          fun n : ℕ => if n % 2 = 0 then (b (n / 2) : ℂ) * w ^ n else 0 := by
        ext n
        unfold arcsinCoeff
        split_ifs with h1 h2 h2
        · have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          have hdiv : (n + 1) / 2 = n / 2 := by omega
          have h2k : 2 * (n / 2) = n := by omega
          simp only [b, Nat.add_sub_cancel, hdiv, h2k]
          push_cast; field_simp [hne]
        · omega
        · omega
        · simp
      rw [hterm]
      have hinj : Function.Injective (fun k : ℕ => 2 * k) := by
        intro a b hab; dsimp only at hab; omega
      have hhas : HasSum (fun n : ℕ => if n % 2 = 0 then (b (n / 2) : ℂ) * w ^ n else 0)
          (powerSeries b (w ^ 2)) := by
        rw [← Function.Injective.hasSum_iff hinj]
        · convert hsum_b.hasSum using 1
          ext k
          dsimp only [Function.comp_apply]
          have hmod : (2 * k) % 2 = 0 := by omega
          have hdiv : (2 * k) / 2 = k := by omega
          rw [if_pos hmod, hdiv, pow_mul]
        · intro n hn
          have hodd : n % 2 ≠ 0 := fun hev => hn ⟨n / 2, by dsimp only; omega⟩
          rw [if_neg hodd]
      exact hhas.tsum_eq
    rw [hd_eq, hmatch w hw] at hd1
    simpa using hd1.sub hd2
  have heq := eq_zero_of_hasDerivAt_zero_on_ball hderiv hz
  have h0 : powerSeries arcsinCoeff 0 = 0 := by
    unfold powerSeries
    have hterm : ∀ n : ℕ, (arcsinCoeff n : ℂ) * (0 : ℂ) ^ n = 0 := by
      intro n; cases n with
      | zero => simp [arcsinCoeff]
      | succ k => simp
    simp [hterm]
  rw [h0, invAsin_zero, sub_zero, sub_eq_zero] at heq
  exact heq

/-- Exact power series for `Complex.tan z` on the closed disc `‖z‖ ≤ 1/2` (`ball-series.ts:23-28`). -/
theorem powerSeries_tan {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    powerSeries tanCoeff z = Complex.tan z := by
  -- Step 1: `f' w = 1 + (f w)^2` on `‖w‖ < 1`
  have hode : ∀ w : ℂ, ‖w‖ < 1 →
      HasDerivAt (powerSeries tanCoeff) (1 + (powerSeries tanCoeff w) ^ 2) w := by
    intro w hw
    have hd := hasDerivAt_powerSeries tanCoeff_abs_le_one hw
    have hsum_w := powerSeries_summable tanCoeff_abs_le_one (le_refl ‖w‖) hw
    have hsq : (powerSeries tanCoeff w) ^ 2 =
        ∑' n : ℕ, (∑ j ∈ Finset.range (n + 1), (tanCoeff j : ℂ) * (tanCoeff (n - j) : ℂ)) * w ^ n := by
      rw [sq]
      unfold powerSeries
      have hmul := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_w.norm hsum_w.norm
      rw [hmul]
      refine tsum_congr fun n => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hjn]
    have hderiv_eq : (∑' n : ℕ, (tanCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) =
        1 + (powerSeries tanCoeff w) ^ 2 := by
      rw [hsq]
      have hsum_sq : Summable (fun n : ℕ =>
          (∑ j ∈ Finset.range (n + 1), (tanCoeff j : ℂ) * (tanCoeff (n - j) : ℂ)) * w ^ n) := by
        have h1 : Summable (fun n : ℕ => (n : ℝ) * ‖w‖ ^ n) :=
          summable_nat_mul_geom (norm_nonneg w) hw
        have h2 : Summable (fun n : ℕ => ‖w‖ ^ n) :=
          summable_geometric_of_lt_one (norm_nonneg w) hw
        refine Summable.of_norm_bounded (g := fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖w‖ ^ n)
          (by simpa [Nat.cast_add, add_mul] using h1.add h2) fun n => ?_
        rw [norm_mul, norm_pow]
        have hsb : ‖∑ j ∈ Finset.range (n + 1), (tanCoeff j : ℂ) * (tanCoeff (n - j) : ℂ)‖ ≤
            ((n + 1 : ℕ) : ℝ) := by
          calc ‖∑ j ∈ Finset.range (n + 1), (tanCoeff j : ℂ) * (tanCoeff (n - j) : ℂ)‖
              ≤ ∑ j ∈ Finset.range (n + 1), ‖(tanCoeff j : ℂ) * (tanCoeff (n - j) : ℂ)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _j ∈ Finset.range (n + 1), (1 : ℝ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
                have := mul_le_mul (tanCoeff_abs_le_one j) (tanCoeff_abs_le_one (n - j))
                  (abs_nonneg _) zero_le_one
                simpa using this
            _ = ((n + 1 : ℕ) : ℝ) := by simp
        exact mul_le_mul_of_nonneg_right hsb (pow_nonneg (norm_nonneg w) n)
      have hsp1 := hsum_sq.sum_add_tsum_nat_add 1
      have hsum_lhs : Summable (fun n : ℕ => (tanCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) := by
        set r := (‖w‖ + 1) / 2
        have hwr : ‖w‖ ≤ r := by simp only [r]; linarith
        have hr1 : r < 1 := by simp only [r]; linarith
        have hr0 : 0 ≤ r := le_trans (norm_nonneg w) hwr
        have h1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := summable_nat_mul_geom hr0 hr1
        have h2 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
        refine Summable.of_norm_bounded (g := fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ n)
          (by simpa [Nat.cast_add, add_mul] using h1.add h2) fun n => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, norm_pow]
        have := mul_le_mul (mul_le_mul_of_nonneg_right (tanCoeff_abs_le_one (n + 1)) (Nat.cast_nonneg (n + 1)))
          (pow_le_pow_left₀ (norm_nonneg w) hwr n) (pow_nonneg (norm_nonneg w) n) (by positivity)
        simpa using this
      have hsp2 := hsum_lhs.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, pow_zero, mul_one, tanCoeff_zero, tanCoeff_one,
        Complex.ofReal_zero, Complex.ofReal_one, Nat.cast_one, zero_mul, zero_add] at hsp1 hsp2
      rw [← hsp2, ← hsp1]
      congr 1
      refine tsum_congr fun k => ?_
      rw [tanCoeff_succ_succ]
      have hne : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
      push_cast
      field_simp [hne]
      ring
    rwa [hderiv_eq] at hd
  -- Step 2: `‖powerSeries tanCoeff w‖ < 1` on `‖w‖ < 3/5` (which contains `‖w‖ ≤ 1/2`)
  have hnorm_lt : ∀ w : ℂ, ‖w‖ < 3 / 5 → ‖powerSeries tanCoeff w‖ < 1 := by
    intro w hw
    have hw_le : ‖w‖ ≤ 3 / 5 := hw.le
    have hT := powerSeries_trunc_err_le tanCoeff_abs_le_one hw_le (by norm_num) 4
    have hp4 : powerSeriesPartial tanCoeff 4 w = w + (1 / 3 : ℂ) * w ^ 3 := by
      unfold powerSeriesPartial
      have h2 : tanCoeff 2 = 0 := tanCoeff_even 2 (by decide)
      have h4 : tanCoeff 4 = 0 := tanCoeff_even 4 (by decide)
      simp [Finset.sum_range_succ, tanCoeff_zero, tanCoeff_one, h2, tanCoeff_three, h4]
    have htri : ‖powerSeries tanCoeff w‖ ≤
        ‖powerSeries tanCoeff w - powerSeriesPartial tanCoeff 4 w‖ +
        ‖powerSeriesPartial tanCoeff 4 w‖ := by
      have hsp : powerSeries tanCoeff w =
          (powerSeries tanCoeff w - powerSeriesPartial tanCoeff 4 w) +
          powerSeriesPartial tanCoeff 4 w := by ring
      conv_lhs => rw [hsp]
      exact norm_add_le _ _
    have hp4_le : ‖powerSeriesPartial tanCoeff 4 w‖ ≤ (3 / 5 : ℝ) + (1 / 3) * (3 / 5) ^ 3 := by
      rw [hp4]
      have h1 := norm_add_le w ((1 / 3 : ℂ) * w ^ 3)
      rw [norm_mul, norm_pow] at h1
      have hthird : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
      rw [hthird] at h1
      have hw3 : ‖w‖ ^ 3 ≤ (3 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg w) hw_le 3
      linarith
    norm_num at hT hp4_le
    linarith
  -- Step 3: `d/dw [invArctan (powerSeries tanCoeff w) - w] = 0` on `‖w‖ < 3/5`
  have hnot_cut : ∀ u : ℂ, ‖u‖ < 1 → ¬ OnAsinCut (Complex.I * u) := by
    intro u hu ⟨him, hre⟩
    have hnorm : |(Complex.I * u).re| = ‖Complex.I * u‖ := by
      rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq, Real.sqrt_sq_eq_abs]
    have hIu : ‖Complex.I * u‖ < 1 := by simpa [norm_mul] using hu
    rcases hre with h1 | h2
    · rw [abs_of_neg (by linarith)] at hnorm; linarith
    · rw [abs_of_pos (by linarith)] at hnorm; linarith
  have hd_invArctan : ∀ u : ℂ, ‖u‖ < 1 → HasDerivAt invArctan ((1 + u ^ 2)⁻¹) u := by
    intro u hu
    have h1 := hasDerivAt_invAtanh (hnot_cut u hu)
    have h2 : HasDerivAt (fun x : ℂ => Complex.I * x) Complex.I u := by
      simpa using (hasDerivAt_id u).const_mul Complex.I
    have hcomp := (h1.comp u h2).const_mul (-Complex.I)
    convert hcomp using 1
    have hsq : 1 - (Complex.I * u) ^ 2 = 1 + u ^ 2 := by
      rw [mul_pow, Complex.I_sq]; ring
    rw [hsq]
    have hne : 1 + u ^ 2 ≠ 0 := by
      intro h0
      have h1 : ‖u ^ 2‖ = 1 := by
        have : u ^ 2 = -1 := by linear_combination h0
        rw [this, norm_neg, norm_one]
      rw [norm_pow] at h1
      nlinarith [norm_nonneg u]
    field_simp [hne]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hcomp_zero : ∀ w : ℂ, ‖w‖ < 3 / 5 →
      HasDerivAt (fun u => invArctan (powerSeries tanCoeff u) - u) 0 w := by
    intro w hw
    have hf_lt := hnorm_lt w hw
    have hd_f := hode w (by linarith)
    have hd_a := hd_invArctan (powerSeries tanCoeff w) hf_lt
    have hd_comp := hd_a.comp w hd_f
    have hne : 1 + (powerSeries tanCoeff w) ^ 2 ≠ 0 := by
      intro h0
      have h1 : ‖(powerSeries tanCoeff w) ^ 2‖ = 1 := by
        have : (powerSeries tanCoeff w) ^ 2 = -1 := by linear_combination h0
        rw [this, norm_neg, norm_one]
      rw [norm_pow] at h1
      nlinarith [norm_nonneg (powerSeries tanCoeff w)]
    have h1 : (1 + powerSeries tanCoeff w ^ 2)⁻¹ * (1 + powerSeries tanCoeff w ^ 2) = 1 :=
      inv_mul_cancel₀ hne
    rw [h1] at hd_comp
    simpa using hd_comp.sub (hasDerivAt_id w)
  have hz35 : ‖z‖ < 3 / 5 := by linarith
  have heq := eq_zero_of_hasDerivAt_zero_on_ball hcomp_zero hz35
  have hf0 : powerSeries tanCoeff 0 = 0 := by
    unfold powerSeries
    have hterm : ∀ n : ℕ, (tanCoeff n : ℂ) * (0 : ℂ) ^ n = 0 := by
      intro n; cases n with
      | zero => simp [tanCoeff_zero]
      | succ k => simp
    simp [hterm]
  have ha0 : invArctan 0 = 0 := by simp [invArctan, invAtanh_zero]
  rw [hf0, ha0, sub_zero, sub_eq_zero] at heq
  have hf_lt := hnorm_lt z hz35
  have hp : 1 + Complex.I * powerSeries tanCoeff z ≠ 0 :=
    Complex.slitPlane_ne_zero (one_add_mem_slitPlane_of_not_onAsinCut (hnot_cut _ hf_lt))
  have hm : 1 - Complex.I * powerSeries tanCoeff z ≠ 0 :=
    Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_not_onAsinCut (hnot_cut _ hf_lt))
  conv_rhs => rw [← heq]
  rw [tan_invArctan hp hm]

/-- Exact power series for `Complex.tanh z` on the closed disc `‖z‖ ≤ 1/2` (`ball-series.ts:26-28`). -/
theorem powerSeries_tanh {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    powerSeries tanhCoeff z = Complex.tanh z := by
  have hIz : ‖Complex.I * z‖ ≤ 1 / 2 := by simpa [norm_mul] using hz
  have htanh : Complex.tanh z = -Complex.I * Complex.tan (Complex.I * z) := by
    rw [Complex.tanh_eq_sinh_div_cosh, Complex.tan_eq_sin_div_cos, Complex.sinh, Complex.cosh,
      Complex.sin, Complex.cos]
    have h1 : Complex.I * z * Complex.I = -z := by linear_combination z * Complex.I_mul_I
    have h2 : -(Complex.I * z) * Complex.I = z := by rw [neg_mul, h1, neg_neg]
    rw [h1, h2]
    have hden_ne : Complex.exp z + Complex.exp (-z) ≠ 0 := by
      -- Since `‖z‖ ≤ 1/2`, `cosh z ≠ 0`
      intro h0
      have h2z : Complex.exp (2 * z) = -1 := by
        have hm := congrArg (· * Complex.exp z) h0
        dsimp only at hm
        rw [add_mul, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
          zero_mul, show z + z = 2 * z by ring] at hm
        linear_combination hm
      have hnorm_e : ‖Complex.exp (2 * z) - 1‖ ≤ ‖2 * z‖ * (1 + ‖2 * z‖) := by
        refine norm_exp_sub_one_le_mul_one_add ?_
        rw [norm_mul, Complex.norm_ofNat]; linarith
      rw [h2z] at hnorm_e
      have h2norm : ‖(-1 : ℂ) - 1‖ = 2 := by
        rw [show (-1 : ℂ) - 1 = (-2 : ℂ) by ring, norm_neg, Complex.norm_ofNat]
      rw [h2norm, norm_mul, Complex.norm_ofNat] at hnorm_e
      have hz_im_bound : |(2 * z).im| ≤ 1 := by
        calc |(2 * z).im| ≤ ‖2 * z‖ := Complex.abs_im_le_norm _
          _ = 2 * ‖z‖ := by rw [norm_mul, Complex.norm_ofNat]
          _ ≤ 1 := by linarith
      have hcos_pos : 0 < Real.cos (2 * z).im :=
        Real.cos_pos_of_mem_Ioo
          ⟨by linarith [Real.pi_gt_three, (abs_le.mp hz_im_bound).1],
           by linarith [Real.pi_gt_three, (abs_le.mp hz_im_bound).2]⟩
      have hre_pos : 0 < (Complex.exp (2 * z)).re := by
        rw [Complex.exp_re]; exact mul_pos (Real.exp_pos _) hcos_pos
      rw [h2z] at hre_pos; norm_num at hre_pos
    have hden_ne' : Complex.exp (-z) + Complex.exp z ≠ 0 := by rwa [add_comm]
    field_simp [hden_ne, hden_ne']
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [htanh, ← powerSeries_tan hIz]
  unfold powerSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold tanhCoeff
  split_ifs with hodd
  · rw [mul_pow]
    have hn : n = 2 * (n / 2) + 1 := by omega
    have hIpow : Complex.I ^ n = (-1 : ℂ) ^ (n / 2) * Complex.I := by
      conv_lhs => rw [hn]
      rw [pow_succ, pow_mul, Complex.I_sq]
    rw [hIpow]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · rw [tanCoeff_even n (by omega)]; simp

/-! ### Ready-to-use per-function `seriesEnclose` soundness corollaries on `ρ ≤ 1/2` -/

theorem CBall.seriesEnclose_sin_sound {b : CBall} {N : ℕ}
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 1) / (1 - ρ) ≤ trunc)
    (hprop : δ * 2 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial sinCoeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hT0 : 0 ≤ trunc := le_trans (div_nonneg (pow_nonneg (le_trans b.rhoMax_nonneg hρ_ge) _) (by linarith)) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (le_trans b.radSum_nonneg hδ_ge) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans (norm_nonneg (pHat - powerSeriesPartial sinCoeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0) (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0) (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (Complex.sin z) := by
  rw [← powerSeries_sin z]
  exact CBall.seriesEnclose_sound (m := 1) (N := N) le_rfl sinCoeff_abs_le_one
    (fun n hn => by obtain rfl : n = 0 := (by omega); simp [sinCoeff])
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge htrunc
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_cosm1_sound {b : CBall} {N : ℕ}
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 1) / (1 - ρ) ≤ trunc)
    (hprop : δ * ρ * 3 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial cosm1Coeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans (div_nonneg (pow_nonneg hρ0 _) (by linarith)) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (mul_nonneg (le_trans b.radSum_nonneg hδ_ge) hρ0) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans (norm_nonneg (pHat - powerSeriesPartial cosm1Coeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0) (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0) (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (Complex.cos z - 1) := by
  rw [← powerSeries_cosm1 z]
  exact CBall.seriesEnclose_sound (m := 2) (N := N) (by decide) cosm1Coeff_abs_le_one
    (fun n hn => by unfold cosm1Coeff; rw [if_neg (by omega)])
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge htrunc
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_tan_sound {b : CBall} {N : ℕ}
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 1) / (1 - ρ) ≤ trunc)
    (hprop : δ * 2 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial tanCoeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hT0 : 0 ≤ trunc := le_trans (div_nonneg (pow_nonneg (le_trans b.rhoMax_nonneg hρ_ge) _) (by linarith)) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (le_trans b.radSum_nonneg hδ_ge) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans (norm_nonneg (pHat - powerSeriesPartial tanCoeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0) (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0) (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (Complex.tan z) := by
  have hz_half : ‖z‖ ≤ 1 / 2 := le_trans (le_trans (b.norm_le_rhoMax hz) hρ_ge) hρ_half
  rw [← powerSeries_tan hz_half]
  exact CBall.seriesEnclose_sound (m := 1) (N := N) le_rfl tanCoeff_abs_le_one
    (fun n hn => by obtain rfl : n = 0 := (by omega); exact tanCoeff_zero)
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge htrunc
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_tanh_sound {b : CBall} {N : ℕ}
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 1) / (1 - ρ) ≤ trunc)
    (hprop : δ * 2 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial tanhCoeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hT0 : 0 ≤ trunc := le_trans (div_nonneg (pow_nonneg (le_trans b.rhoMax_nonneg hρ_ge) _) (by linarith)) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (le_trans b.radSum_nonneg hδ_ge) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans (norm_nonneg (pHat - powerSeriesPartial tanhCoeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0) (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0) (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (Complex.tanh z) := by
  have hz_half : ‖z‖ ≤ 1 / 2 := le_trans (le_trans (b.norm_le_rhoMax hz) hρ_ge) hρ_half
  rw [← powerSeries_tanh hz_half]
  exact CBall.seriesEnclose_sound (m := 1) (N := N) le_rfl tanhCoeff_abs_le_one
    (fun n hn => by obtain rfl : n = 0 := (by omega); simp [tanhCoeff])
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge htrunc
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_arcsin_sound {b : CBall} {N : ℕ}
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 1) / (1 - ρ) ≤ trunc)
    (hprop : δ * 2 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial arcsinCoeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hT0 : 0 ≤ trunc := le_trans (div_nonneg (pow_nonneg (le_trans b.rhoMax_nonneg hρ_ge) _) (by linarith)) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (le_trans b.radSum_nonneg hδ_ge) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans (norm_nonneg (pHat - powerSeriesPartial arcsinCoeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0) (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0) (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (invAsin z) := by
  have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt (le_trans (le_trans (b.norm_le_rhoMax hz) hρ_ge) hρ_half) (by norm_num)
  rw [← powerSeries_invAsin hz_lt]
  exact CBall.seriesEnclose_sound (m := 1) (N := N) le_rfl arcsinCoeff_abs_le_one
    (fun n hn => by obtain rfl : n = 0 := (by omega); simp [arcsinCoeff])
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge htrunc
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_arctan_sound {b : CBall} {N : ℕ}
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 1) / (1 - ρ) ≤ trunc)
    (hprop : δ * 2 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial arctanCoeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hT0 : 0 ≤ trunc := le_trans (div_nonneg (pow_nonneg (le_trans b.rhoMax_nonneg hρ_ge) _) (by linarith)) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (le_trans b.radSum_nonneg hδ_ge) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans (norm_nonneg (pHat - powerSeriesPartial arctanCoeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0) (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0) (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (invArctan z) := by
  have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt (le_trans (le_trans (b.norm_le_rhoMax hz) hρ_ge) hρ_half) (by norm_num)
  rw [← powerSeries_invArctan hz_lt]
  exact CBall.seriesEnclose_sound (m := 1) (N := N) le_rfl arctanCoeff_abs_le_one
    (fun n hn => by obtain rfl : n = 0 := (by omega); simp [arctanCoeff])
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge htrunc
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_atanh_sound {b : CBall} {N : ℕ}
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 1) / (1 - ρ) ≤ trunc)
    (hprop : δ * 2 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial atanhCoeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hT0 : 0 ≤ trunc := le_trans (div_nonneg (pow_nonneg (le_trans b.rhoMax_nonneg hρ_ge) _) (by linarith)) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (le_trans b.radSum_nonneg hδ_ge) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans (norm_nonneg (pHat - powerSeriesPartial atanhCoeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0) (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0) (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (invAtanh z) := by
  have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt (le_trans (le_trans (b.norm_le_rhoMax hz) hρ_ge) hρ_half) (by norm_num)
  rw [← powerSeries_invAtanh hz_lt]
  exact CBall.seriesEnclose_sound (m := 1) (N := N) le_rfl atanhCoeff_abs_le_one
    (fun n hn => by obtain rfl : n = 0 := (by omega); simp [atanhCoeff])
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge htrunc
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_sinh_sound {b : CBall} {N : ℕ}
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 1) / (1 - ρ) ≤ trunc)
    (hprop : δ * 2 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial sinhCoeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hT0 : 0 ≤ trunc := le_trans (div_nonneg (pow_nonneg (le_trans b.rhoMax_nonneg hρ_ge) _) (by linarith)) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (le_trans b.radSum_nonneg hδ_ge) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans (norm_nonneg (pHat - powerSeriesPartial sinhCoeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0) (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0) (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (Complex.sinh z) := by
  rw [← powerSeries_sinh z]
  exact CBall.seriesEnclose_sound (m := 1) (N := N) le_rfl sinhCoeff_abs_le_one
    (fun n hn => by obtain rfl : n = 0 := (by omega); simp [sinhCoeff])
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge htrunc
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_negcosm1_sound {b : CBall} {N : ℕ}
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 1) / (1 - ρ) ≤ trunc)
    (hprop : δ * ρ * 3 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial negcosm1Coeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans (div_nonneg (pow_nonneg hρ0 _) (by linarith)) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (mul_nonneg (le_trans b.radSum_nonneg hδ_ge) hρ0) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans (norm_nonneg (pHat - powerSeriesPartial negcosm1Coeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0) (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0) (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (1 - Complex.cos z) := by
  rw [← powerSeries_negcosm1 z]
  exact CBall.seriesEnclose_sound (m := 2) (N := N) (by decide) negcosm1Coeff_abs_le_one
    (fun n hn => by unfold negcosm1Coeff cosm1Coeff; rw [if_neg (by omega)]; simp)
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge htrunc
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

/-! ### Asymptotic `asinAsym` (Theorem A) for `|z| ≥ 2` -/

/-- Negative real cut formula for `invAsin`:
    for real `x < -1`, `invAsin x = -π/2 + i · ln(-x + √(x^2 - 1))`. -/
theorem invAsin_ofReal_lt_neg_one {x : ℝ} (hx : x < -1) :
    invAsin (x : ℂ) =
      -(Real.pi / 2 : ℂ) + Complex.I * (Real.log (-x + Real.sqrt (x ^ 2 - 1)) : ℂ) := by
  have h1 : invAsin (-(x : ℂ)) = -invAsin (x : ℂ) := by
    have hneg_pos : 1 < -x := by linarith
    have hp : (1 : ℂ) + (x : ℂ) ≠ 0 := by
      rw [show (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    have hm : (1 : ℂ) - (x : ℂ) ≠ 0 := by
      rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    unfold invAsin
    have h1p : ((1 : ℂ) + (x : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt (-1 - x) : ℂ) * Complex.I := by
      have hpos : 0 < -1 - x := by linarith
      have harg : (1 : ℂ) + (x : ℂ) = Complex.exp ((Real.log (-1 - x) : ℂ) + Real.pi * Complex.I) := by
        rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hpos]
        push_cast; ring
      have hlog : Complex.log ((1 : ℂ) + (x : ℂ)) = (Real.log (-1 - x) : ℂ) + Real.pi * Complex.I := by
        rw [harg, Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp)]
      rw [Complex.cpow_def_of_ne_zero hp, hlog]
      have hmul : ((Real.log (-1 - x) : ℂ) + Real.pi * Complex.I) * ((1 : ℂ) / 2) =
          ((Real.log (-1 - x) / 2 : ℝ) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by push_cast; ring
      rw [hmul, Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← Complex.ofReal_exp,
        Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos,
        show Real.log (-1 - x) / 2 = Real.log (-1 - x) * (1 / 2) by ring]
    have h1m : ((1 : ℂ) - (x : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt (1 - x) : ℂ) := by
      have hpos : 0 < 1 - x := by linarith
      rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
        ← Complex.ofReal_log hpos.le]
      have hmul : (Real.log (1 - x) : ℂ) * ((1 : ℂ) / 2) = ((Real.log (1 - x) / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hmul, ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos,
        show Real.log (1 - x) / 2 = Real.log (1 - x) * (1 / 2) by ring]
    have hsq : Real.sqrt (1 - x) * Real.sqrt (-1 - x) = Real.sqrt (x ^ 2 - 1) := by
      rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
    set r : ℝ := -x + Real.sqrt (x ^ 2 - 1)
    have hr_pos : 0 < r := by
      have : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
      linarith
    have harg_x : Complex.I * (x : ℂ) + ((1 : ℂ) - (x : ℂ)) ^ ((1 : ℂ) / 2) *
        ((1 : ℂ) + (x : ℂ)) ^ ((1 : ℂ) / 2) = (r⁻¹ : ℂ) * (-Complex.I) := by
      rw [h1m, h1p]
      have hmul : (Real.sqrt (1 - x) : ℂ) * (Real.sqrt (-1 - x) : ℂ) =
          (Real.sqrt (x ^ 2 - 1) : ℂ) := by exact_mod_cast hsq
      have hinv : -x - Real.sqrt (x ^ 2 - 1) = r⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        dsimp only [r]
        nlinarith [Real.sq_sqrt (show 0 ≤ x ^ 2 - 1 by nlinarith)]
      have hinvC : ((-x - Real.sqrt (x ^ 2 - 1) : ℝ) : ℂ) = (r⁻¹ : ℂ) := by exact_mod_cast hinv
      rw [← hinvC]
      push_cast
      linear_combination Complex.I * hmul
    have hexp_x : (r⁻¹ : ℂ) * (-Complex.I) =
        Complex.exp (-(Real.log r : ℂ) - (Real.pi / 2 : ℂ) * Complex.I) := by
      rw [Complex.exp_sub, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hr_pos,
        Complex.exp_pi_div_two_mul_I, div_eq_mul_inv, Complex.inv_I]
    have hlog_x : Complex.log ((r⁻¹ : ℂ) * (-Complex.I)) =
        -(Real.log r : ℂ) - (Real.pi / 2 : ℂ) * Complex.I := by
      rw [hexp_x, Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])]
    have hneg_val := invAsin_ofReal_gt_one hneg_pos
    unfold invAsin at hneg_val
    have hneg_cast : ((-x : ℝ) : ℂ) = -(x : ℂ) := by push_cast; ring
    rw [← hneg_cast, hneg_val, harg_x, hlog_x]
    have hsq_eq : (-x) ^ 2 - 1 = x ^ 2 - 1 := by ring
    rw [hsq_eq]
    dsimp only [r]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hneg_pos : 1 < -x := by linarith
  have hpos := invAsin_ofReal_gt_one hneg_pos
  have hneg_cast : ((-x : ℝ) : ℂ) = -(x : ℂ) := by push_cast; ring
  rw [hneg_cast, h1] at hpos
  have hsq_eq : (-x) ^ 2 - 1 = x ^ 2 - 1 := by ring
  rw [hsq_eq] at hpos
  linear_combination -hpos

/-- Real asymptotic log tail (`asinAsym`, Theorem A) for `x ≥ 2`:
    `0 ≤ ln(2x) - ln(x + √(x^2 - 1)) ≤ 1 / (2 x^2)`. -/
theorem asinAsym_real_log_tail {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ Real.log (2 * x) - Real.log (x + Real.sqrt (x ^ 2 - 1)) ∧
    Real.log (2 * x) - Real.log (x + Real.sqrt (x ^ 2 - 1)) ≤ 1 / (2 * x ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hx2_pos : 0 < x ^ 2 - 1 := by nlinarith
  have hsq_lt : Real.sqrt (x ^ 2 - 1) ≤ x := by
    rw [Real.sqrt_le_left hx_pos.le]; nlinarith
  have hsum_pos : 0 < x + Real.sqrt (x ^ 2 - 1) := by positivity
  constructor
  · have hle : x + Real.sqrt (x ^ 2 - 1) ≤ 2 * x := by linarith
    linarith [Real.log_le_log hsum_pos hle]
  · rw [← Real.log_div (by positivity : 2 * x ≠ 0) hsum_pos.ne']
    have hlog_le := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < 2 * x) hsum_pos)
    have hsub : 2 * x / (x + Real.sqrt (x ^ 2 - 1)) - 1 =
        (x - Real.sqrt (x ^ 2 - 1)) / (x + Real.sqrt (x ^ 2 - 1)) := by
      field_simp [hsum_pos.ne']; ring
    have hprod : (x - Real.sqrt (x ^ 2 - 1)) * (x + Real.sqrt (x ^ 2 - 1)) = 1 := by
      nlinarith [Real.sq_sqrt hx2_pos.le]
    have hrat : (x - Real.sqrt (x ^ 2 - 1)) / (x + Real.sqrt (x ^ 2 - 1)) =
        1 / (x + Real.sqrt (x ^ 2 - 1)) ^ 2 := by
      field_simp [hsum_pos.ne']
      linarith
    have hsq_ge : x / 2 ≤ Real.sqrt (x ^ 2 - 1) := by
      rw [Real.le_sqrt (by positivity) hx2_pos.le]
      nlinarith
    have hden_ge : 2 * x ^ 2 ≤ (x + Real.sqrt (x ^ 2 - 1)) ^ 2 := by nlinarith
    have hdiv_le : 1 / (x + Real.sqrt (x ^ 2 - 1)) ^ 2 ≤ 1 / (2 * x ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hden_ge
    linarith

/-- Asymptotic `asinAsym` bound on the positive ray `x ≥ 2`:
    `‖invAsin x - (π/2 - i · ln(2x))‖ ≤ 1 / (2 x^2)`. -/
theorem asinAsym_real_pos_tail {x : ℝ} (hx : 2 ≤ x) :
    ‖invAsin (x : ℂ) - ((Real.pi / 2 : ℂ) - Complex.I * (Real.log (2 * x) : ℂ))‖ ≤
      1 / (2 * x ^ 2) := by
  rw [invAsin_ofReal_gt_one (by linarith : 1 < x)]
  have hdiff : ((Real.pi / 2 : ℂ) - Complex.I * (Real.log (x + Real.sqrt (x ^ 2 - 1)) : ℂ)) -
      ((Real.pi / 2 : ℂ) - Complex.I * (Real.log (2 * x) : ℂ)) =
      Complex.I * ((Real.log (2 * x) - Real.log (x + Real.sqrt (x ^ 2 - 1)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hdiff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have ht := asinAsym_real_log_tail hx
  rw [abs_of_nonneg ht.1]
  exact ht.2

/-- Asymptotic `asinAsym` bound on the negative ray `x ≤ -2`:
    `‖invAsin x - (-π/2 + i · ln(-2x))‖ ≤ 1 / (2 x^2)`. -/
theorem asinAsym_real_neg_tail {x : ℝ} (hx : x ≤ -2) :
    ‖invAsin (x : ℂ) - (-(Real.pi / 2 : ℂ) + Complex.I * (Real.log (-2 * x) : ℂ))‖ ≤
      1 / (2 * x ^ 2) := by
  rw [invAsin_ofReal_lt_neg_one (by linarith : x < -1)]
  have hdiff : (-(Real.pi / 2 : ℂ) + Complex.I * (Real.log (-x + Real.sqrt (x ^ 2 - 1)) : ℂ)) -
      (-(Real.pi / 2 : ℂ) + Complex.I * (Real.log (-2 * x) : ℂ)) =
      -Complex.I * ((Real.log (2 * (-x)) - Real.log ((-x) + Real.sqrt ((-x) ^ 2 - 1)) : ℝ) : ℂ) := by
    have h1 : (-x) ^ 2 - 1 = x ^ 2 - 1 := by ring
    have h2 : 2 * (-x) = -2 * x := by ring
    rw [h1, h2]; push_cast; ring
  rw [hdiff, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have ht := asinAsym_real_log_tail (by linarith : 2 ≤ -x)
  rw [abs_of_nonneg ht.1]
  simpa [neg_sq] using ht.2

/-- Complex asymptotic `asinAsym` factor bound for `‖z‖ ≥ 2`:
    letting `s = √(1 - z⁻¹) · √(1 + z⁻¹)`, the normalized argument `(1 + s) / 2` satisfies
    `‖(1 + s) / 2 - 1‖ ≤ 1 / (2 ‖z‖^2)` and `‖log ((1 + s) / 2)‖ ≤ 1 / ‖z‖^2`. -/
theorem asinAsym_complex_tail {z : ℂ} (hz : 2 ≤ ‖z‖) :
    let s : ℂ := (1 - z⁻¹) ^ ((1 : ℂ) / 2) * (1 + z⁻¹) ^ ((1 : ℂ) / 2)
    ‖(1 + s) / 2 - 1‖ ≤ 1 / (2 * ‖z‖ ^ 2) ∧
    ‖Complex.log ((1 + s) / 2)‖ ≤ 1 / ‖z‖ ^ 2 := by
  intro s
  have hz_pos : 0 < ‖z‖ := by linarith
  have hu_le : ‖z⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv]
    exact (inv_le_comm₀ hz_pos (by norm_num)).mpr (by linarith)
  have hu_lt : ‖z⁻¹‖ < 1 := lt_of_le_of_lt hu_le (by norm_num)
  have h1m_re : 1 / 2 ≤ (1 - z⁻¹).re := by
    have h := Complex.abs_re_le_norm z⁻¹
    simp only [Complex.sub_re, Complex.one_re]
    linarith [(abs_le.mp (le_trans h hu_le)).2]
  have h1p_re : 1 / 2 ≤ (1 + z⁻¹).re := by
    have h := Complex.abs_re_le_norm z⁻¹
    simp only [Complex.add_re, Complex.one_re]
    linarith [(abs_le.mp (le_trans h hu_le)).1]
  have h1m_ne : 1 - z⁻¹ ≠ 0 := by intro h0; rw [h0] at h1m_re; norm_num at h1m_re
  have h1p_ne : 1 + z⁻¹ ≠ 0 := by intro h0; rw [h0] at h1p_re; norm_num at h1p_re
  have hs2 : s ^ 2 = 1 - (z⁻¹) ^ 2 := by
    simp only [s, mul_pow, cpow_half_sq_series h1m_ne, cpow_half_sq_series h1p_ne]; ring
  -- Both `(1 ∓ z⁻¹)` lie in the right half-plane (`|arg| < π/2`), so their square roots have `|arg| < π/4`,
  -- hence `s` has `|arg| < π/2` and `Re s > 0`, giving `‖s + 1‖ ≥ 1`.
  have harg_half : ∀ w : ℂ, 0 < w.re → |w.arg| < Real.pi / 2 := by
    intro w hw
    have hcos : 0 < Real.cos w.arg := by
      have hw_ne : w ≠ 0 := by intro h0; rw [h0] at hw; simp at hw
      rw [Complex.cos_arg hw_ne]
      exact div_pos hw (norm_pos_iff.mpr hw_ne)
    have hmem := Complex.arg_mem_Ioc w
    rw [abs_lt]
    constructor
    · by_contra hle; push_neg at hle
      have hneg_le : Real.cos (-w.arg) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hmem.1, Real.pi_pos])
      rw [Real.cos_neg] at hneg_le
      linarith
    · by_contra hle; push_neg at hle
      have : Real.cos w.arg ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hmem.2, Real.pi_pos])
      linarith
  have hs_re_pos : 0 < s.re := by
    have h1m_arg := harg_half (1 - z⁻¹) (by linarith)
    have h1p_arg := harg_half (1 + z⁻¹) (by linarith)
    have h1m_exp : (1 - z⁻¹) ^ ((1 : ℂ) / 2) =
        Complex.exp ((Real.log ‖1 - z⁻¹‖ / 2 : ℂ) + ((1 - z⁻¹).arg / 2 : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero h1m_ne]
      congr 1
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, div_eq_mul_inv]
    have h1p_exp : (1 + z⁻¹) ^ ((1 : ℂ) / 2) =
        Complex.exp ((Real.log ‖1 + z⁻¹‖ / 2 : ℂ) + ((1 + z⁻¹).arg / 2 : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero h1p_ne]
      congr 1
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, div_eq_mul_inv]
    have hs_exp : s = Complex.exp
        (((Real.log ‖1 - z⁻¹‖ / 2 + Real.log ‖1 + z⁻¹‖ / 2 : ℝ) : ℂ) +
         (((1 - z⁻¹).arg / 2 + (1 + z⁻¹).arg / 2 : ℝ) : ℂ) * Complex.I) := by
      dsimp only [s]
      rw [h1m_exp, h1p_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hs_exp, Complex.exp_re]
    have hre_simp :
        (((Real.log ‖1 - z⁻¹‖ / 2 + Real.log ‖1 + z⁻¹‖ / 2 : ℝ) : ℂ) +
         (((1 - z⁻¹).arg / 2 + (1 + z⁻¹).arg / 2 : ℝ) : ℂ) * Complex.I).im =
        (1 - z⁻¹).arg / 2 + (1 + z⁻¹).arg / 2 := by simp
    rw [hre_simp]
    have hcos_pos : 0 < Real.cos ((1 - z⁻¹).arg / 2 + (1 + z⁻¹).arg / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp h1m_arg).1, (abs_lt.mp h1p_arg).1],
        by linarith [(abs_lt.mp h1m_arg).2, (abs_lt.mp h1p_arg).2]⟩
    exact mul_pos (Real.exp_pos _) hcos_pos
  have hs1_ge : 1 ≤ ‖s + 1‖ := by
    have hre : 1 ≤ (s + 1).re := by simp; linarith
    exact le_trans hre (Complex.re_le_norm _)
  have hs_sub : ‖s - 1‖ ≤ 1 / ‖z‖ ^ 2 := by
    have hfac : (s - 1) * (s + 1) = -((z⁻¹) ^ 2) := by linear_combination hs2
    have hnorm_fac : ‖s - 1‖ * ‖s + 1‖ = 1 / ‖z‖ ^ 2 := by
      rw [← norm_mul, hfac, norm_neg, norm_pow, norm_inv, inv_pow, one_div]
    have hle : ‖s - 1‖ * 1 ≤ ‖s - 1‖ * ‖s + 1‖ :=
      mul_le_mul_of_nonneg_left hs1_ge (norm_nonneg _)
    linarith
  have hhalf_sub : ‖(1 + s) / 2 - 1‖ ≤ 1 / (2 * ‖z‖ ^ 2) := by
    have heq : (1 + s) / 2 - 1 = (s - 1) / 2 := by ring
    rw [heq, norm_div, Complex.norm_ofNat]
    have h := div_le_div_of_nonneg_right hs_sub (by norm_num : (0 : ℝ) ≤ 2)
    simpa [div_div, mul_comm (‖z‖ ^ 2)] using h
  refine ⟨hhalf_sub, ?_⟩
  -- Apply MVT on `Complex.log` along the segment from `1` to `(1 + s) / 2` (distance to `0` is `≥ 1/2`)
  let w : ℂ := (1 + s) / 2
  have hw_le : ‖w - 1‖ ≤ 1 / 8 := le_trans hhalf_sub (by
    have : (8 : ℝ) ≤ 2 * ‖z‖ ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (by norm_num) this)
  let γ : ℝ → ℂ := fun t => 1 + (t : ℂ) * (w - 1)
  have hγ_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ≤ ‖γ t‖ := by
    intro t ht
    have htri : ‖(1 : ℂ)‖ - ‖(t : ℂ) * (w - 1)‖ ≤ ‖(1 : ℂ) + (t : ℂ) * (w - 1)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * (w - 1)))
      simpa [sub_neg_eq_add] using this
    have ht_norm : ‖(t : ℂ) * (w - 1)‖ ≤ 1 / 8 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _) ht.2) hw_le
    simp only [γ, norm_one] at htri ⊢
    linarith
  have hγ_slit : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff]
    left
    have ht_re : |((t : ℂ) * (w - 1)).re| ≤ 1 / 8 := by
      calc |((t : ℂ) * (w - 1)).re| ≤ ‖(t : ℂ) * (w - 1)‖ := Complex.abs_re_le_norm _
        _ = t * ‖w - 1‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        _ ≤ 1 / 8 := le_trans (mul_le_of_le_one_left (norm_nonneg _) ht.2) hw_le
    simp only [γ, Complex.add_re, Complex.one_re]
    linarith [(abs_le.mp ht_re).1]
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => Complex.log (γ u)) ((w - 1) / γ t) t := by
    intro t ht
    have hlin : HasDerivAt γ (w - 1) t := by
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * (w - 1)) (w - 1) t := by
        simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - 1)
      simpa [γ] using h1.const_add 1
    simpa [div_eq_mul_inv, mul_comm] using (Complex.hasDerivAt_log (hγ_slit t ht)).comp t hlin
  have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖(w - 1) / γ t‖ ≤ 1 / ‖z‖ ^ 2 := by
    intro t ht
    rw [norm_div]
    have hden := hγ_norm t ⟨ht.1, ht.2.le⟩
    have hdiv := div_le_div₀ (by positivity) hhalf_sub (by norm_num : (0 : ℝ) < 1 / 2) hden
    have hsimp : 1 / (2 * ‖z‖ ^ 2) / (1 / 2) = 1 / ‖z‖ ^ 2 := by
      field_simp [hz_pos.ne']
    linarith
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u : ℝ => Complex.log (γ u)) (a := (0 : ℝ)) (b := 1)
    (C := 1 / ‖z‖ ^ 2)
    (fun t ht => (hg_deriv t ht).hasDerivWithinAt)
    hbd 1 ⟨zero_le_one, le_rfl⟩
  simpa [γ, w] using hmvt

end Eml.Ball
