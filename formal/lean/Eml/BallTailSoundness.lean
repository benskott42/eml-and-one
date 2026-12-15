/-
  Machine-checked tail remainders for the Out 5 exclusive Taylor balls.

  Proves the closed-form `provedTail` bounds (exp, step-2 factorial, atan,
  unit, `tanT1`, and `sqrt`), the coefficient families `expm1` / `expm2` /
  `coshm1` / `negcoshm1` / `sqrtm1` / `sqrtm2` and the degree-3 residuals
  `sin3` … `asin3`, the identities `f(z) − lead`, and a generic enclosure
  theorem that takes any proved truncation bound.

  Zero `sorry`, zero `admit`, zero `native_decide`.
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Eml.BallSeriesSoundness

namespace Eml.Ball

open Eml

/-! ### Dropped-degree coefficients and the new families -/

/-- `c` with every degree below `k` set to 0. -/
def dropBelow (k : ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n < k then 0 else c n

/-- Coefficients of `exp z - 1`. -/
noncomputable def expm1Coeff (n : ℕ) : ℝ :=
  if n = 0 then 0 else 1 / (Nat.factorial n : ℝ)

/-- Coefficients of `cosh z - 1`. -/
noncomputable def coshm1Coeff (n : ℕ) : ℝ :=
  if 2 ≤ n ∧ n % 2 = 0 then 1 / (Nat.factorial n : ℝ) else 0

/-- Coefficients of `1 - cosh z`. -/
noncomputable def negcoshm1Coeff (n : ℕ) : ℝ :=
  -coshm1Coeff n

noncomputable def sin3Coeff : ℕ → ℝ := dropBelow 3 sinCoeff
noncomputable def sinh3Coeff : ℕ → ℝ := dropBelow 3 sinhCoeff
noncomputable def tan3Coeff : ℕ → ℝ := dropBelow 3 tanCoeff
noncomputable def tanh3Coeff : ℕ → ℝ := dropBelow 3 tanhCoeff
noncomputable def atan3Coeff : ℕ → ℝ := dropBelow 3 arctanCoeff
noncomputable def atanh3Coeff : ℕ → ℝ := dropBelow 3 atanhCoeff
noncomputable def asin3Coeff : ℕ → ℝ := dropBelow 3 arcsinCoeff

/-- `tan 1` rounded up: the constant `TAN_T1 = 1.5574077246549023`. -/
noncomputable def tanT1 : ℝ := 15574077246549023 / 10 ^ 16

theorem dropBelow_of_lt {k n : ℕ} {c : ℕ → ℝ} (h : n < k) : dropBelow k c n = 0 := by
  unfold dropBelow
  rw [if_pos h]

theorem dropBelow_of_le {k n : ℕ} {c : ℕ → ℝ} (h : k ≤ n) : dropBelow k c n = c n := by
  unfold dropBelow
  rw [if_neg (not_lt.mpr h)]

theorem abs_dropBelow_le {k : ℕ} {c : ℕ → ℝ} (n : ℕ) : |dropBelow k c n| ≤ |c n| := by
  unfold dropBelow
  split_ifs
  · rw [abs_zero]
    exact abs_nonneg _
  · exact le_rfl

/-- Dropping degrees `≤ K` subtracts the partial sum `p_K`. -/
theorem powerSeries_dropBelow {c : ℕ → ℝ} {z : ℂ} {ρ : ℝ}
    (hc : ∀ n, |c n| ≤ 1) (hz : ‖z‖ ≤ ρ) (hρ1 : ρ < 1) (K : ℕ) :
    powerSeries (dropBelow (K + 1) c) z =
      powerSeries c z - powerSeriesPartial c K z := by
  have hc' : ∀ n, |dropBelow (K + 1) c n| ≤ 1 := fun n => (abs_dropBelow_le n).trans (hc n)
  unfold powerSeries powerSeriesPartial
  have hsplit := (powerSeries_summable hc hz hρ1).sum_add_tsum_nat_add (K + 1)
  have hsplitd := (powerSeries_summable hc' hz hρ1).sum_add_tsum_nat_add (K + 1)
  have hzero : ∑ n ∈ Finset.range (K + 1), ((dropBelow (K + 1) c n : ℂ) * z ^ n) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [dropBelow_of_lt (Finset.mem_range.mp hn), Complex.ofReal_zero, zero_mul]
  rw [hzero, zero_add] at hsplitd
  have hcong : ∀ k, (dropBelow (K + 1) c (k + (K + 1)) : ℂ) * z ^ (k + (K + 1)) =
      (c (k + (K + 1)) : ℂ) * z ^ (k + (K + 1)) := by
    intro k
    rw [dropBelow_of_le (show K + 1 ≤ k + (K + 1) by omega)]
  rw [tsum_congr hcong] at hsplitd
  calc
    ∑' n : ℕ, (dropBelow (K + 1) c n : ℂ) * z ^ n
        = ∑' k : ℕ, (c (k + (K + 1)) : ℂ) * z ^ (k + (K + 1)) := hsplitd.symm
    _ = (∑ n ∈ Finset.range (K + 1), (c n : ℂ) * z ^ n) +
          ∑' k : ℕ, (c (k + (K + 1)) : ℂ) * z ^ (k + (K + 1)) -
          ∑ n ∈ Finset.range (K + 1), (c n : ℂ) * z ^ n := by
        rw [add_sub_cancel_left]
    _ = (∑' n : ℕ, (c n : ℂ) * z ^ n) -
          ∑ n ∈ Finset.range (K + 1), (c n : ℂ) * z ^ n := by
        rw [hsplit]

/-- Step-1 geometric tail (exp family). -/
theorem powerSeries_tail_le_geom1 {c : ℕ → ℝ} {z : ℂ} {ρ q A : ℝ} {N : ℕ}
    (hc : ∀ n, |c n| ≤ 1) (hz : ‖z‖ ≤ ρ) (hρ1 : ρ < 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hmaj : ∀ k : ℕ, |c (N + 1 + k)| * ρ ^ (N + 1 + k) ≤ A * q ^ k) :
    ‖powerSeries c z - powerSeriesPartial c N z‖ ≤ A / (1 - q) := by
  have hsum := powerSeries_summable hc hz hρ1
  unfold powerSeries powerSeriesPartial
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  have hdiff : (∑' n : ℕ, (c n : ℂ) * z ^ n) -
      ∑ n ∈ Finset.range (N + 1), (c n : ℂ) * z ^ n =
      ∑' k : ℕ, (c (k + (N + 1)) : ℂ) * z ^ (k + (N + 1)) := by
    rw [← hsplit, add_sub_cancel_left]
  rw [hdiff]
  have hg : HasSum (fun k : ℕ => A * q ^ k) (A / (1 - q)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hq0 hq1).mul_left A
  refine tsum_of_norm_bounded hg fun k => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  have hidx : k + (N + 1) = N + 1 + k := by omega
  calc
    |c (k + (N + 1))| * ‖z‖ ^ (k + (N + 1))
        ≤ |c (k + (N + 1))| * ρ ^ (k + (N + 1)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (abs_nonneg _)
    _ = |c (N + 1 + k)| * ρ ^ (N + 1 + k) := by rw [hidx]
    _ ≤ A * q ^ k := hmaj k

/-- Step-2 geometric tail: the degree `N+1+2j` gap terms vanish. -/
theorem powerSeries_tail_le_geom2 {c : ℕ → ℝ} {z : ℂ} {ρ q A : ℝ} {N : ℕ}
    (hc : ∀ n, |c n| ≤ 1) (hz : ‖z‖ ≤ ρ) (hρ1 : ρ < 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hgap : ∀ j : ℕ, c (N + 1 + 2 * j) = 0)
    (hmaj : ∀ j : ℕ, |c (N + 2 + 2 * j)| * ρ ^ (N + 2 + 2 * j) ≤ A * q ^ j) :
    ‖powerSeries c z - powerSeriesPartial c N z‖ ≤ A / (1 - q) := by
  have hsum := powerSeries_summable hc hz hρ1
  unfold powerSeries powerSeriesPartial
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  let f : ℕ → ℂ := fun k => (c (k + (N + 1)) : ℂ) * z ^ (k + (N + 1))
  have hdiff : (∑' n : ℕ, (c n : ℂ) * z ^ n) -
      ∑ n ∈ Finset.range (N + 1), (c n : ℂ) * z ^ n = ∑' k, f k := by
    rw [← hsplit, add_sub_cancel_left]
  rw [hdiff]
  have hf_sum : Summable f := hsum.comp_injective (add_left_injective (N + 1))
  have hinj_even : Function.Injective (fun j : ℕ => 2 * j) :=
    mul_right_injective₀ (two_ne_zero' ℕ)
  have hinj_odd : Function.Injective (fun j : ℕ => 2 * j + 1) :=
    (add_left_injective (1 : ℕ)).comp (mul_right_injective₀ (two_ne_zero' ℕ))
  have he_sum : Summable (fun j => f (2 * j)) := hf_sum.comp_injective hinj_even
  have ho_sum : Summable (fun j => f (2 * j + 1)) := hf_sum.comp_injective hinj_odd
  have he0 : ∑' j, f (2 * j) = 0 := by
    have hf0 : (fun j => f (2 * j)) = fun _ => (0 : ℂ) := by
      ext j
      have hidx : 2 * j + (N + 1) = N + 1 + 2 * j := by omega
      simp only [f]
      rw [hidx, hgap j, Complex.ofReal_zero, zero_mul]
    rw [hf0, tsum_zero]
  rw [← tsum_even_add_odd he_sum ho_sum, he0, zero_add]
  have hg : HasSum (fun j : ℕ => A * q ^ j) (A / (1 - q)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hq0 hq1).mul_left A
  refine tsum_of_norm_bounded hg fun j => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  have hidx : 2 * j + 1 + (N + 1) = N + 2 + 2 * j := by omega
  calc
    |c (2 * j + 1 + (N + 1))| * ‖z‖ ^ (2 * j + 1 + (N + 1))
        ≤ |c (2 * j + 1 + (N + 1))| * ρ ^ (2 * j + 1 + (N + 1)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (abs_nonneg _)
    _ = |c (N + 2 + 2 * j)| * ρ ^ (N + 2 + 2 * j) := by rw [hidx]
    _ ≤ A * q ^ j := hmaj j

/-- `‖b.center‖ ≤ ρ` whenever `ρ` bounds the rectangle's L1 radius. -/
theorem CBall.norm_center_le_of_rhoMax {b : CBall} {ρ : ℝ} (h : b.rhoMax ≤ ρ) :
    ‖b.center‖ ≤ ρ :=
  le_trans b.norm_center_le_rho0 (by
    have := b.radSum_nonneg
    unfold CBall.rhoMax at h
    linarith)

/-- `seriesEnclose` with the truncation hypothesis replaced by any proved tail bound. -/
theorem CBall.seriesEnclose_sound_of_tail {b : CBall} {c : ℕ → ℝ} {m N : ℕ}
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hm_pos : 1 ≤ m) (hc : ∀ n, |c n| ≤ 1) (hm : ∀ n < m, c n = 0)
    (hρ_ge : b.rhoMax ≤ ρ) (hρ1 : ρ < 1) (hδ_ge : b.radSum ≤ δ)
    (htail : ‖powerSeries c b.center - powerSeriesPartial c N b.center‖ ≤ trunc)
    (hprop : δ * ρ ^ (m - 1) * ((m : ℝ) + 1) / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial c N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans (norm_nonneg
      (powerSeries c b.center - powerSeriesPartial c N b.center)) htail
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (mul_nonneg
      (le_trans b.radSum_nonneg hδ_ge) (pow_nonneg hρ0 (m - 1)))
      (by positivity : 0 ≤ (m : ℝ) + 1)) (by positivity : 0 ≤ (1 - ρ) ^ 2)) hprop
    let hR0 : 0 ≤ roundErr := le_trans (norm_nonneg
      (pHat - powerSeriesPartial c N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (powerSeries c z) := by
  have hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
  have hz_le : ‖z‖ ≤ ρ := le_trans (b.norm_le_rhoMax hz) hρ_ge
  have hc_le : ‖b.center‖ ≤ ρ := b.norm_center_le_of_rhoMax hρ_ge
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

/-! ### Majorant arithmetic -/

theorem factorial_mul_sq_pow_le (N j : ℕ) :
    (N + 2).factorial * ((N + 3) * (N + 4)) ^ j ≤ (N + 2 + 2 * j).factorial := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    refine le_trans (Nat.mul_le_mul_right ((N + 3) * (N + 4)) ih) ?_
    have hm : N + 2 + 2 * (j + 1) = (N + 2 + 2 * j + 1) + 1 := by omega
    rw [hm, Nat.factorial_succ, Nat.factorial_succ]
    have hbase : (N + 3) * (N + 4) ≤
        (N + 2 + 2 * j + 2) * (N + 2 + 2 * j + 1) := by
      have h3 : N + 3 ≤ N + 2 + 2 * j + 1 := by omega
      have h4 : N + 4 ≤ N + 2 + 2 * j + 2 := by omega
      rw [mul_comm (N + 3)]
      exact Nat.mul_le_mul h4 h3
    refine le_trans (Nat.mul_le_mul_left (N + 2 + 2 * j).factorial hbase) ?_
    apply le_of_eq
    ring

theorem exp_majorant {ρ : ℝ} (hρ : 0 ≤ ρ) (N k : ℕ) :
    1 / (Nat.factorial (N + 1 + k) : ℝ) * ρ ^ (N + 1 + k) ≤
      ρ ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) * (ρ / ((N : ℝ) + 2)) ^ k := by
  have hfactR : ((N + 1).factorial : ℝ) * ((N : ℝ) + 2) ^ k ≤
      ((N + 1 + k).factorial : ℝ) := by
    have hidx : N + 1 + 1 = N + 2 := by omega
    have hnat : (N + 1).factorial * (N + 2) ^ k ≤ (N + 1 + k).factorial := by
      simpa [hidx] using @Nat.factorial_mul_pow_le_factorial (N + 1) k
    exact_mod_cast hnat
  have hden : 0 < ((N + 1).factorial : ℝ) * ((N : ℝ) + 2) ^ k := by positivity
  have hrhs :
      ρ ^ (N + 1) / ((N + 1).factorial : ℝ) * (ρ / ((N : ℝ) + 2)) ^ k =
        ρ ^ (N + 1 + k) / (((N + 1).factorial : ℝ) * ((N : ℝ) + 2) ^ k) := by
    rw [div_pow, div_mul_div_comm, ← pow_add]
  calc
    1 / ((N + 1 + k).factorial : ℝ) * ρ ^ (N + 1 + k)
        = ρ ^ (N + 1 + k) / ((N + 1 + k).factorial : ℝ) := by ring
    _ ≤ ρ ^ (N + 1 + k) / (((N + 1).factorial : ℝ) * ((N : ℝ) + 2) ^ k) :=
      div_le_div_of_nonneg_left (pow_nonneg hρ _) hden hfactR
    _ = ρ ^ (N + 1) / ((N + 1).factorial : ℝ) * (ρ / ((N : ℝ) + 2)) ^ k := hrhs.symm

theorem fact2_majorant {ρ : ℝ} (hρ : 0 ≤ ρ) (N j : ℕ) :
    1 / (Nat.factorial (N + 2 + 2 * j) : ℝ) * ρ ^ (N + 2 + 2 * j) ≤
      ρ ^ (N + 2) / (Nat.factorial (N + 2) : ℝ) *
        (ρ ^ 2 / (((N : ℝ) + 3) * ((N : ℝ) + 4))) ^ j := by
  have hfactR : ((N + 2).factorial : ℝ) * (((N + 3) * (N + 4) : ℕ) : ℝ) ^ j ≤
      ((N + 2 + 2 * j).factorial : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_pow] using
      (Nat.cast_le (α := ℝ)).mpr (factorial_mul_sq_pow_le N j)
  have hcast : (((N + 3) * (N + 4) : ℕ) : ℝ) = ((N : ℝ) + 3) * ((N : ℝ) + 4) := by
    norm_cast
  rw [hcast] at hfactR
  have hden : 0 < ((N + 2).factorial : ℝ) *
      (((N : ℝ) + 3) * ((N : ℝ) + 4)) ^ j := by positivity
  have hrhs :
      ρ ^ (N + 2) / ((N + 2).factorial : ℝ) *
          (ρ ^ 2 / (((N : ℝ) + 3) * ((N : ℝ) + 4))) ^ j =
        ρ ^ (N + 2 + 2 * j) /
          (((N + 2).factorial : ℝ) * (((N : ℝ) + 3) * ((N : ℝ) + 4)) ^ j) := by
    rw [div_pow, ← pow_mul, div_mul_div_comm, ← pow_add]
  calc
    1 / ((N + 2 + 2 * j).factorial : ℝ) * ρ ^ (N + 2 + 2 * j)
        = ρ ^ (N + 2 + 2 * j) / ((N + 2 + 2 * j).factorial : ℝ) := by ring
    _ ≤ ρ ^ (N + 2 + 2 * j) /
          (((N + 2).factorial : ℝ) * (((N : ℝ) + 3) * ((N : ℝ) + 4)) ^ j) :=
      div_le_div_of_nonneg_left (pow_nonneg hρ _) hden hfactR
    _ = ρ ^ (N + 2) / ((N + 2).factorial : ℝ) *
          (ρ ^ 2 / (((N : ℝ) + 3) * ((N : ℝ) + 4))) ^ j := hrhs.symm

theorem atan_majorant {ρ : ℝ} (hρ : 0 ≤ ρ) (N j : ℕ) :
    1 / ((N + 2 + 2 * j : ℕ) : ℝ) * ρ ^ (N + 2 + 2 * j) ≤
      ρ ^ (N + 2) / ((N : ℝ) + 2) * (ρ ^ 2) ^ j := by
  have hle : (N : ℝ) + 2 ≤ ((N + 2 + 2 * j : ℕ) : ℝ) := by
    exact_mod_cast show N + 2 ≤ N + 2 + 2 * j by omega
  have hdiv : 1 / ((N + 2 + 2 * j : ℕ) : ℝ) ≤ 1 / ((N : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) hle
  have hpow : ρ ^ (N + 2 + 2 * j) = ρ ^ (N + 2) * (ρ ^ 2) ^ j := by
    rw [← pow_mul, ← pow_add]
  calc
    1 / ((N + 2 + 2 * j : ℕ) : ℝ) * ρ ^ (N + 2 + 2 * j)
        ≤ (1 / ((N : ℝ) + 2)) * ρ ^ (N + 2 + 2 * j) :=
      mul_le_mul_of_nonneg_right hdiv (pow_nonneg hρ _)
    _ = ρ ^ (N + 2) / ((N : ℝ) + 2) * (ρ ^ 2) ^ j := by
      rw [hpow]
      ring

/-! ### Coefficient bounds and parity -/

theorem expm1Coeff_abs_le (n : ℕ) : |expm1Coeff n| ≤ 1 / (Nat.factorial n : ℝ) := by
  unfold expm1Coeff
  split_ifs
  · simp
  · rw [abs_of_nonneg (by positivity)]

theorem coshm1Coeff_abs_le (n : ℕ) : |coshm1Coeff n| ≤ 1 / (Nat.factorial n : ℝ) := by
  unfold coshm1Coeff
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
  · simp

theorem negcoshm1Coeff_abs_le (n : ℕ) : |negcoshm1Coeff n| ≤ 1 / (Nat.factorial n : ℝ) := by
  unfold negcoshm1Coeff
  rw [abs_neg]
  exact coshm1Coeff_abs_le n

theorem sinCoeff_abs_le_inv_fact (n : ℕ) : |sinCoeff n| ≤ 1 / (Nat.factorial n : ℝ) := by
  unfold sinCoeff
  split_ifs
  · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by exact_mod_cast Nat.factorial_pos n)]
  · simp

theorem sinhCoeff_abs_le_inv_fact (n : ℕ) : |sinhCoeff n| ≤ 1 / (Nat.factorial n : ℝ) := by
  unfold sinhCoeff
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
  · simp

theorem cosm1Coeff_abs_le_inv_fact (n : ℕ) : |cosm1Coeff n| ≤ 1 / (Nat.factorial n : ℝ) := by
  unfold cosm1Coeff
  split_ifs
  · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by exact_mod_cast Nat.factorial_pos n)]
  · simp

theorem arctanCoeff_abs_le_inv (n : ℕ) : |arctanCoeff n| ≤ 1 / (n : ℝ) := by
  unfold arctanCoeff
  split_ifs
  · have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hn]
  · simp

theorem atanhCoeff_abs_le_inv (n : ℕ) : |atanhCoeff n| ≤ 1 / (n : ℝ) := by
  unfold atanhCoeff
  split_ifs with h
  · have hn : 0 < n := by omega
    rw [abs_of_nonneg (div_nonneg zero_le_one (by exact_mod_cast hn.le))]
  · simp

theorem inv_fact_le_one (n : ℕ) : 1 / (Nat.factorial n : ℝ) ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n))
    (by exact_mod_cast (Nat.factorial_pos n).le)

theorem evenCoeff_gap {c : ℕ → ℝ} (hc : ∀ n, n % 2 = 1 → c n = 0) {N : ℕ}
    (hN : N % 2 = 0) : ∀ j, c (N + 1 + 2 * j) = 0 := by
  intro j
  exact hc _ (by omega)

theorem oddCoeff_gap {c : ℕ → ℝ} (hc : ∀ n, n % 2 = 0 → c n = 0) {N : ℕ}
    (hN : N % 2 = 1) : ∀ j, c (N + 1 + 2 * j) = 0 := by
  intro j
  exact hc _ (by omega)

theorem dropBelow_odd {k : ℕ} {c : ℕ → ℝ} (hc : ∀ n, n % 2 = 0 → c n = 0) :
    ∀ n, n % 2 = 0 → dropBelow k c n = 0 := by
  intro n hn
  unfold dropBelow
  split_ifs
  · rfl
  · exact hc n hn

theorem coshm1Coeff_odd_zero : ∀ n, n % 2 = 1 → coshm1Coeff n = 0 := by
  intro n hn
  unfold coshm1Coeff
  rw [if_neg (by omega)]

theorem tanhCoeff_even_zero : ∀ n, n % 2 = 0 → tanhCoeff n = 0 := by
  intro n hn
  unfold tanhCoeff
  rw [if_neg (by omega)]

/-! ### Series identities -/

private lemma powerSeriesPartial_deg2 {c : ℕ → ℝ} {z : ℂ}
    (h0 : c 0 = 0) (h1 : c 1 = 1) (h2 : c 2 = 0) :
    powerSeriesPartial c 2 z = z := by
  unfold powerSeriesPartial
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [h0, h1, h2, pow_zero, pow_one, Complex.ofReal_zero, Complex.ofReal_one]

theorem powerSeries_expm1 (z : ℂ) : powerSeries expm1Coeff z = Complex.exp z - 1 := by
  have h1 : HasSum (fun n : ℕ => z ^ n / (Nat.factorial n : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have hsplit := h1.summable.sum_add_tsum_nat_add 1
  rw [h1.tsum_eq, Finset.sum_range_one] at hsplit
  have hterm0 : z ^ 0 / (Nat.factorial 0 : ℂ) = 1 := by simp [pow_zero, Nat.factorial_zero]
  rw [hterm0] at hsplit
  have hexp : Complex.exp z - 1 =
      ∑' k : ℕ, z ^ (k + 1) / (Nat.factorial (k + 1) : ℂ) := by
    rw [← hsplit]
    ring
  have hsum_e : Summable (fun n : ℕ => (expm1Coeff n : ℂ) * z ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ‖z‖ ^ n / (Nat.factorial n : ℝ))
      (Real.summable_pow_div_factorial ‖z‖) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    unfold expm1Coeff
    split_ifs
    · simp
      positivity
    · rw [abs_of_nonneg (by positivity), one_div_mul_eq_div]
  rw [hexp]
  unfold powerSeries
  have hshift := hsum_e.sum_add_tsum_nat_add 1
  have h0 : expm1Coeff 0 = 0 := by simp [expm1Coeff]
  simp only [Finset.sum_range_one, h0, Complex.ofReal_zero, zero_mul, zero_add] at hshift
  rw [← hshift]
  refine tsum_congr fun k => ?_
  unfold expm1Coeff
  rw [if_neg (by omega : k + 1 ≠ 0)]
  push_cast
  ring

theorem powerSeries_coshm1 (z : ℂ) : powerSeries coshm1Coeff z = Complex.cosh z - 1 := by
  have h1 : HasSum (fun n : ℕ => z ^ n / (Nat.factorial n : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have h2 : HasSum (fun n : ℕ => (-z) ^ n / (Nat.factorial n : ℂ)) (Complex.exp (-z)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (-z)
  have hadd := (h1.add h2).div_const (2 : ℂ)
  rw [← Complex.cosh] at hadd
  have hsplit := hadd.summable.sum_add_tsum_nat_add 1
  rw [hadd.tsum_eq, Finset.sum_range_one] at hsplit
  have hterm0 : (z ^ 0 / (Nat.factorial 0 : ℂ) + (-z) ^ 0 / (Nat.factorial 0 : ℂ)) / 2 = 1 := by
    simp [pow_zero, Nat.factorial_zero]
  rw [hterm0] at hsplit
  have hcosh : Complex.cosh z - 1 =
      ∑' k : ℕ, (z ^ (k + 1) / (Nat.factorial (k + 1) : ℂ) +
        (-z) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ)) / 2 := by
    rw [← hsplit]
    ring
  have hsum_c : Summable (fun n : ℕ => (coshm1Coeff n : ℂ) * z ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ‖z‖ ^ n / (Nat.factorial n : ℝ))
      (Real.summable_pow_div_factorial ‖z‖) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    unfold coshm1Coeff
    split_ifs
    · rw [abs_of_nonneg (by positivity), one_div_mul_eq_div]
    · simp
      positivity
  rw [hcosh]
  unfold powerSeries
  have hshift := hsum_c.sum_add_tsum_nat_add 1
  have h0 : coshm1Coeff 0 = 0 := by simp [coshm1Coeff]
  simp only [Finset.sum_range_one, h0, Complex.ofReal_zero, zero_mul, zero_add] at hshift
  rw [← hshift]
  refine tsum_congr fun k => ?_
  unfold coshm1Coeff
  rcases Nat.even_or_odd (k + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hj]
    have hcond : 2 ≤ j + j ∧ (j + j) % 2 = 0 := by omega
    rw [if_pos hcond, show j + j = 2 * j by omega, neg_pow,
      show (-1 : ℂ) ^ (2 * j) = 1 by simp [pow_mul], one_mul]
    push_cast
    ring
  · rw [hj]
    have hcond : ¬ (2 ≤ 2 * j + 1 ∧ (2 * j + 1) % 2 = 0) := by omega
    rw [if_neg hcond, neg_pow, show (-1 : ℂ) ^ (2 * j + 1) = -1 by simp [pow_succ, pow_mul]]
    simp
    ring

theorem powerSeries_negcoshm1 (z : ℂ) : powerSeries negcoshm1Coeff z = 1 - Complex.cosh z := by
  have h : powerSeries negcoshm1Coeff z = -powerSeries coshm1Coeff z := by
    unfold powerSeries negcoshm1Coeff
    rw [← tsum_neg]
    refine tsum_congr fun n => by push_cast; ring
  rw [h, powerSeries_coshm1 z]
  ring

theorem powerSeries_sin3 {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    powerSeries sin3Coeff z = Complex.sin z - z := by
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  rw [show sin3Coeff = dropBelow (2 + 1) sinCoeff by rfl]
  rw [powerSeries_dropBelow sinCoeff_abs_le_one hz hρ1 2, powerSeries_sin]
  have h0 : sinCoeff 0 = 0 := by simp [sinCoeff]
  have h2 : sinCoeff 2 = 0 := by simp [sinCoeff]
  have h1 : sinCoeff 1 = 1 := by unfold sinCoeff; norm_num
  rw [powerSeriesPartial_deg2 h0 h1 h2]

theorem powerSeries_sinh3 {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    powerSeries sinh3Coeff z = Complex.sinh z - z := by
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  rw [show sinh3Coeff = dropBelow (2 + 1) sinhCoeff by rfl]
  rw [powerSeries_dropBelow sinhCoeff_abs_le_one hz hρ1 2, powerSeries_sinh]
  have h0 : sinhCoeff 0 = 0 := by simp [sinhCoeff]
  have h2 : sinhCoeff 2 = 0 := by simp [sinhCoeff]
  have h1 : sinhCoeff 1 = 1 := by unfold sinhCoeff; norm_num
  rw [powerSeriesPartial_deg2 h0 h1 h2]

theorem powerSeries_tan3 {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    powerSeries tan3Coeff z = Complex.tan z - z := by
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  rw [show tan3Coeff = dropBelow (2 + 1) tanCoeff by rfl]
  rw [powerSeries_dropBelow tanCoeff_abs_le_one hz hρ1 2, powerSeries_tan hz]
  rw [powerSeriesPartial_deg2 tanCoeff_zero tanCoeff_one (tanCoeff_even 2 (by decide))]

theorem powerSeries_tanh3 {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    powerSeries tanh3Coeff z = Complex.tanh z - z := by
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  rw [show tanh3Coeff = dropBelow (2 + 1) tanhCoeff by rfl]
  rw [powerSeries_dropBelow tanhCoeff_abs_le_one hz hρ1 2, powerSeries_tanh hz]
  have h0 : tanhCoeff 0 = 0 := by simp [tanhCoeff]
  have h2 : tanhCoeff 2 = 0 := by simp [tanhCoeff]
  have h1 : tanhCoeff 1 = 1 := by
    unfold tanhCoeff
    rw [if_pos (by decide : 1 % 2 = 1), tanCoeff_one]
    norm_num
  rw [powerSeriesPartial_deg2 h0 h1 h2]

theorem powerSeries_atan3 {z : ℂ} (hz : ‖z‖ < 1) :
    powerSeries atan3Coeff z = invArctan z - z := by
  have hzρ : ‖z‖ ≤ (‖z‖ + 1) / 2 := by linarith [norm_nonneg z]
  have hρ1 : (‖z‖ + 1) / 2 < 1 := by linarith
  rw [show atan3Coeff = dropBelow (2 + 1) arctanCoeff by rfl]
  rw [powerSeries_dropBelow arctanCoeff_abs_le_one hzρ hρ1 2, powerSeries_invArctan hz]
  have h0 : arctanCoeff 0 = 0 := by simp [arctanCoeff]
  have h2 : arctanCoeff 2 = 0 := by simp [arctanCoeff]
  have h1 : arctanCoeff 1 = 1 := by unfold arctanCoeff; norm_num
  rw [powerSeriesPartial_deg2 h0 h1 h2]

theorem powerSeries_atanh3 {z : ℂ} (hz : ‖z‖ < 1) :
    powerSeries atanh3Coeff z = invAtanh z - z := by
  have hzρ : ‖z‖ ≤ (‖z‖ + 1) / 2 := by linarith [norm_nonneg z]
  have hρ1 : (‖z‖ + 1) / 2 < 1 := by linarith
  rw [show atanh3Coeff = dropBelow (2 + 1) atanhCoeff by rfl]
  rw [powerSeries_dropBelow atanhCoeff_abs_le_one hzρ hρ1 2, powerSeries_invAtanh hz]
  have h0 : atanhCoeff 0 = 0 := by simp [atanhCoeff]
  have h2 : atanhCoeff 2 = 0 := by simp [atanhCoeff]
  have h1 : atanhCoeff 1 = 1 := by unfold atanhCoeff; norm_num
  rw [powerSeriesPartial_deg2 h0 h1 h2]

theorem powerSeries_asin3 {z : ℂ} (hz : ‖z‖ < 1) :
    powerSeries asin3Coeff z = invAsin z - z := by
  have hzρ : ‖z‖ ≤ (‖z‖ + 1) / 2 := by linarith [norm_nonneg z]
  have hρ1 : (‖z‖ + 1) / 2 < 1 := by linarith
  rw [show asin3Coeff = dropBelow (2 + 1) arcsinCoeff by rfl]
  rw [powerSeries_dropBelow arcsinCoeff_abs_le_one hzρ hρ1 2, powerSeries_invAsin hz]
  have h0 : arcsinCoeff 0 = 0 := by simp [arcsinCoeff]
  have h2 : arcsinCoeff 2 = 0 := by simp [arcsinCoeff]
  have h1 : arcsinCoeff 1 = 1 := by
    unfold arcsinCoeff
    rw [if_pos (by decide : 1 % 2 = 1)]
    have hdiv : (1 : ℕ) / 2 = 0 := by decide
    rw [hdiv, pow_zero, Nat.choose_zero_right]
    norm_num
  rw [powerSeriesPartial_deg2 h0 h1 h2]

/-! ### The five `provedTail` formulas -/

/-- Family exp: `ρ^(N+1) / (N+1)! / (1 - ρ/(N+2))`. -/
theorem tail_exp_le {c : ℕ → ℝ} {z : ℂ} {ρ : ℝ} {N : ℕ}
    (hc : ∀ n, |c n| ≤ 1 / (Nat.factorial n : ℝ)) (hz : ‖z‖ ≤ ρ) (hρ1 : ρ < 1) :
    ‖powerSeries c z - powerSeriesPartial c N z‖ ≤
      ρ ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) / (1 - ρ / ((N : ℝ) + 2)) := by
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg z) hz
  have hc1 : ∀ n, |c n| ≤ 1 := fun n => (hc n).trans (inv_fact_le_one n)
  have hq0 : 0 ≤ ρ / ((N : ℝ) + 2) := div_nonneg hρ0 (by positivity)
  have hq1 : ρ / ((N : ℝ) + 2) < 1 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast (show 1 ≤ N + 2 by omega)
    exact lt_of_le_of_lt (div_le_self hρ0 h1) hρ1
  refine powerSeries_tail_le_geom1 (q := ρ / ((N : ℝ) + 2))
    (A := ρ ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) hc1 hz hρ1 hq0 hq1 ?_
  intro k
  calc
    |c (N + 1 + k)| * ρ ^ (N + 1 + k)
        ≤ (1 / (Nat.factorial (N + 1 + k) : ℝ)) * ρ ^ (N + 1 + k) :=
      mul_le_mul_of_nonneg_right (hc _) (pow_nonneg hρ0 _)
    _ ≤ ρ ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) * (ρ / ((N : ℝ) + 2)) ^ k :=
      exp_majorant hρ0 N k

/-- Families cos and sin: `ρ^(N+2) / (N+2)! / (1 - ρ²/((N+3)(N+4)))`. -/
theorem tail_fact2_le {c : ℕ → ℝ} {z : ℂ} {ρ : ℝ} {N : ℕ}
    (hc : ∀ n, |c n| ≤ 1 / (Nat.factorial n : ℝ))
    (hgap : ∀ j, c (N + 1 + 2 * j) = 0)
    (hz : ‖z‖ ≤ ρ) (hρ1 : ρ < 1) :
    ‖powerSeries c z - powerSeriesPartial c N z‖ ≤
      ρ ^ (N + 2) / (Nat.factorial (N + 2) : ℝ) /
        (1 - ρ ^ 2 / (((N : ℝ) + 3) * ((N : ℝ) + 4))) := by
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg z) hz
  have hc1 : ∀ n, |c n| ≤ 1 := fun n => (hc n).trans (inv_fact_le_one n)
  set q : ℝ := ρ ^ 2 / (((N : ℝ) + 3) * ((N : ℝ) + 4))
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have hden : (1 : ℝ) ≤ ((N : ℝ) + 3) * ((N : ℝ) + 4) := by
      have h3 : (1 : ℝ) ≤ (N : ℝ) + 3 := by exact_mod_cast (show 1 ≤ N + 3 by omega)
      have h4 : (1 : ℝ) ≤ (N : ℝ) + 4 := by exact_mod_cast (show 1 ≤ N + 4 by omega)
      nlinarith
    have hqle : q ≤ ρ ^ 2 := div_le_self (sq_nonneg ρ) hden
    have hsq : ρ ^ 2 < 1 := by nlinarith
    exact lt_of_le_of_lt hqle hsq
  refine powerSeries_tail_le_geom2 (q := q)
    (A := ρ ^ (N + 2) / (Nat.factorial (N + 2) : ℝ)) hc1 hz hρ1 hq0 hq1 hgap ?_
  intro j
  calc
    |c (N + 2 + 2 * j)| * ρ ^ (N + 2 + 2 * j)
        ≤ (1 / (Nat.factorial (N + 2 + 2 * j) : ℝ)) * ρ ^ (N + 2 + 2 * j) :=
      mul_le_mul_of_nonneg_right (hc _) (pow_nonneg hρ0 _)
    _ ≤ ρ ^ (N + 2) / (Nat.factorial (N + 2) : ℝ) *
          (ρ ^ 2 / (((N : ℝ) + 3) * ((N : ℝ) + 4))) ^ j :=
      fact2_majorant hρ0 N j

/-- Family atan: `ρ^(N+2) / (N+2) / (1 - ρ²)`. -/
theorem tail_atan_le {c : ℕ → ℝ} {z : ℂ} {ρ : ℝ} {N : ℕ}
    (hc : ∀ n, |c n| ≤ 1 / (n : ℝ)) (hgap : ∀ j, c (N + 1 + 2 * j) = 0)
    (hz : ‖z‖ ≤ ρ) (hρ1 : ρ < 1) :
    ‖powerSeries c z - powerSeriesPartial c N z‖ ≤
      ρ ^ (N + 2) / ((N : ℝ) + 2) / (1 - ρ ^ 2) := by
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg z) hz
  have hc1 : ∀ n, |c n| ≤ 1 := by
    intro n
    refine le_trans (hc n) ?_
    cases n with
    | zero => simp
    | succ n =>
      exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
        (Nat.cast_nonneg _)
  have hq0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hq1 : ρ ^ 2 < 1 := by nlinarith
  refine powerSeries_tail_le_geom2 (q := ρ ^ 2)
    (A := ρ ^ (N + 2) / ((N : ℝ) + 2)) hc1 hz hρ1 hq0 hq1 hgap ?_
  intro j
  calc
    |c (N + 2 + 2 * j)| * ρ ^ (N + 2 + 2 * j)
        ≤ (1 / ((N + 2 + 2 * j : ℕ) : ℝ)) * ρ ^ (N + 2 + 2 * j) :=
      mul_le_mul_of_nonneg_right (hc _) (pow_nonneg hρ0 _)
    _ ≤ ρ ^ (N + 2) / ((N : ℝ) + 2) * (ρ ^ 2) ^ j := atan_majorant hρ0 N j

/-- Families asin and tan from `|c| ≤ 1`: `ρ^(N+2) / (1 - ρ²)`. -/
theorem tail_unit2_le {c : ℕ → ℝ} {z : ℂ} {ρ : ℝ} {N : ℕ}
    (hc : ∀ n, |c n| ≤ 1) (hgap : ∀ j, c (N + 1 + 2 * j) = 0)
    (hz : ‖z‖ ≤ ρ) (hρ1 : ρ < 1) :
    ‖powerSeries c z - powerSeriesPartial c N z‖ ≤ ρ ^ (N + 2) / (1 - ρ ^ 2) := by
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg z) hz
  have hq0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hq1 : ρ ^ 2 < 1 := by nlinarith
  refine powerSeries_tail_le_geom2 (q := ρ ^ 2) (A := ρ ^ (N + 2))
    hc hz hρ1 hq0 hq1 hgap ?_
  intro j
  calc
    |c (N + 2 + 2 * j)| * ρ ^ (N + 2 + 2 * j)
        ≤ 1 * ρ ^ (N + 2 + 2 * j) :=
      mul_le_mul_of_nonneg_right (hc _) (pow_nonneg hρ0 _)
    _ = ρ ^ (N + 2) * (ρ ^ 2) ^ j := by
      rw [one_mul, ← pow_mul, ← pow_add]

/-- Family tan as written with `TAN_T1`: `tanT1 · ρ^(N+2) / (1 - ρ²)`. -/
theorem tail_tan_le_T1 {c : ℕ → ℝ} {z : ℂ} {ρ : ℝ} {N : ℕ}
    (hc : ∀ n, |c n| ≤ 1) (hgap : ∀ j, c (N + 1 + 2 * j) = 0)
    (hz : ‖z‖ ≤ ρ) (hρ1 : ρ < 1) :
    ‖powerSeries c z - powerSeriesPartial c N z‖ ≤ tanT1 * ρ ^ (N + 2) / (1 - ρ ^ 2) := by
  refine le_trans (tail_unit2_le hc hgap hz hρ1) ?_
  have h1 : (1 : ℝ) ≤ tanT1 := by unfold tanT1; norm_num
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg z) hz
  have hnn : 0 ≤ ρ ^ (N + 2) / (1 - ρ ^ 2) := by
    have hsq : ρ ^ 2 < 1 := by nlinarith
    exact div_nonneg (pow_nonneg hρ0 _) (by linarith)
  calc
    ρ ^ (N + 2) / (1 - ρ ^ 2)
        ≤ tanT1 * (ρ ^ (N + 2) / (1 - ρ ^ 2)) := le_mul_of_one_le_left hnn h1
    _ = tanT1 * ρ ^ (N + 2) / (1 - ρ ^ 2) := by ring

/-! ### Non-negativity of the closed forms (used by the enclosure corollaries) -/

private lemma expTailBound_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    0 ≤ ρ ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) / (1 - ρ / ((N : ℝ) + 2)) := by
  have hden1 : (1 : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast (show 1 ≤ N + 2 by omega)
  have hq : ρ / ((N : ℝ) + 2) ≤ ρ := div_le_self hρ0 hden1
  have hpos : 0 < 1 - ρ / ((N : ℝ) + 2) := by linarith
  exact div_nonneg (div_nonneg (pow_nonneg hρ0 _)
    (by exact_mod_cast (Nat.factorial_pos (N + 1)).le)) hpos.le

private lemma fact2TailBound_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    0 ≤ ρ ^ (N + 2) / (Nat.factorial (N + 2) : ℝ) /
      (1 - ρ ^ 2 / (((N : ℝ) + 3) * ((N : ℝ) + 4))) := by
  have hden : (1 : ℝ) ≤ ((N : ℝ) + 3) * ((N : ℝ) + 4) := by
    have h3 : (1 : ℝ) ≤ (N : ℝ) + 3 := by exact_mod_cast (show 1 ≤ N + 3 by omega)
    have h4 : (1 : ℝ) ≤ (N : ℝ) + 4 := by exact_mod_cast (show 1 ≤ N + 4 by omega)
    nlinarith
  have hfrac : ρ ^ 2 / (((N : ℝ) + 3) * ((N : ℝ) + 4)) ≤ ρ ^ 2 :=
    div_le_self (sq_nonneg ρ) hden
  have hsq : ρ ^ 2 < 1 := by nlinarith
  have hpos : 0 < 1 - ρ ^ 2 / (((N : ℝ) + 3) * ((N : ℝ) + 4)) := by linarith
  exact div_nonneg (div_nonneg (pow_nonneg hρ0 _)
    (by exact_mod_cast (Nat.factorial_pos (N + 2)).le)) hpos.le

private lemma atanTailBound_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    0 ≤ ρ ^ (N + 2) / ((N : ℝ) + 2) / (1 - ρ ^ 2) := by
  have hsq : ρ ^ 2 < 1 := by nlinarith
  exact div_nonneg (div_nonneg (pow_nonneg hρ0 _)
      (by exact_mod_cast (show (0 : ℕ) ≤ N + 2 by omega))) (by linarith)

private lemma unit2TailBound_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    0 ≤ ρ ^ (N + 2) / (1 - ρ ^ 2) := by
  have hsq : ρ ^ 2 < 1 := by nlinarith
  exact div_nonneg (pow_nonneg hρ0 _) (by linarith)

private lemma tanT1TailBound_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    0 ≤ tanT1 * ρ ^ (N + 2) / (1 - ρ ^ 2) := by
  have h1 : (0 : ℝ) < tanT1 := by unfold tanT1; norm_num
  have hsq : ρ ^ 2 < 1 := by nlinarith
  exact div_nonneg (mul_nonneg h1.le (pow_nonneg hρ0 _)) (by linarith)

/-! ### Per-function enclosures -/

theorem CBall.seriesEnclose_expm1_tail_sound {b : CBall} {N : ℕ}
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) /
      (1 - ρ / ((N : ℝ) + 2)) ≤ trunc)
    (hprop : δ * 2 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial expm1Coeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans
      (expTailBound_nonneg hρ0 (lt_of_le_of_lt hρ_half (by norm_num)) N) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg
      (mul_nonneg (le_trans b.radSum_nonneg hδ_ge) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans
      (norm_nonneg (pHat - powerSeriesPartial expm1Coeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (Complex.exp z - 1) := by
  rw [← powerSeries_expm1 z]
  exact CBall.seriesEnclose_sound_of_tail (m := 1) (N := N) le_rfl
    (fun n => (expm1Coeff_abs_le n).trans (inv_fact_le_one n))
    (fun n hn => by
      have hn0 : n = 0 := by omega
      subst hn0
      unfold expm1Coeff
      rfl)
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge
    ((tail_exp_le expm1Coeff_abs_le (b.norm_center_le_of_rhoMax hρ_ge)
      (lt_of_le_of_lt hρ_half (by norm_num))).trans htrunc)
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_coshm1_tail_sound {b : CBall} {N : ℕ} (hN : N % 2 = 0)
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 2) / (Nat.factorial (N + 2) : ℝ) /
      (1 - ρ ^ 2 / (((N : ℝ) + 3) * ((N : ℝ) + 4))) ≤ trunc)
    (hprop : δ * ρ * 3 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial coshm1Coeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans
      (fact2TailBound_nonneg hρ0 (lt_of_le_of_lt hρ_half (by norm_num)) N) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (mul_nonneg
      (le_trans b.radSum_nonneg hδ_ge) hρ0) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans
      (norm_nonneg (pHat - powerSeriesPartial coshm1Coeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (Complex.cosh z - 1) := by
  rw [← powerSeries_coshm1 z]
  exact CBall.seriesEnclose_sound_of_tail (m := 2) (N := N) (by decide)
    (fun n => (coshm1Coeff_abs_le n).trans (inv_fact_le_one n))
    (fun n hn => by unfold coshm1Coeff; rw [if_neg (by omega)])
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge
    ((tail_fact2_le coshm1Coeff_abs_le (evenCoeff_gap coshm1Coeff_odd_zero hN)
      (b.norm_center_le_of_rhoMax hρ_ge) (lt_of_le_of_lt hρ_half (by norm_num))).trans htrunc)
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_negcoshm1_tail_sound {b : CBall} {N : ℕ} (hN : N % 2 = 0)
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 2) / (Nat.factorial (N + 2) : ℝ) /
      (1 - ρ ^ 2 / (((N : ℝ) + 3) * ((N : ℝ) + 4))) ≤ trunc)
    (hprop : δ * ρ * 3 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial negcoshm1Coeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans
      (fact2TailBound_nonneg hρ0 (lt_of_le_of_lt hρ_half (by norm_num)) N) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (mul_nonneg
      (le_trans b.radSum_nonneg hδ_ge) hρ0) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans
      (norm_nonneg (pHat - powerSeriesPartial negcoshm1Coeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (1 - Complex.cosh z) := by
  have hodd : ∀ n, n % 2 = 1 → negcoshm1Coeff n = 0 := by
    intro n hn
    unfold negcoshm1Coeff coshm1Coeff
    rw [if_neg (by omega)]
    simp
  rw [← powerSeries_negcoshm1 z]
  exact CBall.seriesEnclose_sound_of_tail (m := 2) (N := N) (by decide)
    (fun n => (negcoshm1Coeff_abs_le n).trans (inv_fact_le_one n))
    (fun n hn => by
      unfold negcoshm1Coeff coshm1Coeff
      rw [if_neg (by omega)]
      simp)
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge
    ((tail_fact2_le negcoshm1Coeff_abs_le (evenCoeff_gap hodd hN)
      (b.norm_center_le_of_rhoMax hρ_ge) (lt_of_le_of_lt hρ_half (by norm_num))).trans htrunc)
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_sin3_tail_sound {b : CBall} {N : ℕ} (hN : N % 2 = 1)
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 2) / (Nat.factorial (N + 2) : ℝ) /
      (1 - ρ ^ 2 / (((N : ℝ) + 3) * ((N : ℝ) + 4))) ≤ trunc)
    (hprop : δ * ρ ^ 2 * 4 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial sin3Coeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans
      (fact2TailBound_nonneg hρ0 (lt_of_le_of_lt hρ_half (by norm_num)) N) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (mul_nonneg
      (le_trans b.radSum_nonneg hδ_ge) (pow_nonneg hρ0 2)) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans
      (norm_nonneg (pHat - powerSeriesPartial sin3Coeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (Complex.sin z - z) := by
  have hz_half : ‖z‖ ≤ 1 / 2 := le_trans (le_trans (b.norm_le_rhoMax hz) hρ_ge) hρ_half
  have hρ1 : ρ < 1 := lt_of_le_of_lt hρ_half (by norm_num)
  have hc_fact : ∀ n, |sin3Coeff n| ≤ 1 / (Nat.factorial n : ℝ) :=
    fun n => le_trans (abs_dropBelow_le n) (sinCoeff_abs_le_inv_fact n)
  have hgap : ∀ j, sin3Coeff (N + 1 + 2 * j) = 0 :=
    oddCoeff_gap (dropBelow_odd (fun n hn => by rw [sinCoeff, if_neg (by omega)])) hN
  rw [← powerSeries_sin3 hz_half]
  exact CBall.seriesEnclose_sound_of_tail (m := 3) (N := N) (by decide)
    (fun n => le_trans (abs_dropBelow_le n) (sinCoeff_abs_le_one n))
    (fun _ hn => dropBelow_of_lt hn)
    hρ_ge hρ1 hδ_ge
    ((tail_fact2_le hc_fact hgap (b.norm_center_le_of_rhoMax hρ_ge) hρ1).trans htrunc)
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_sinh3_tail_sound {b : CBall} {N : ℕ} (hN : N % 2 = 1)
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 2) / (Nat.factorial (N + 2) : ℝ) /
      (1 - ρ ^ 2 / (((N : ℝ) + 3) * ((N : ℝ) + 4))) ≤ trunc)
    (hprop : δ * ρ ^ 2 * 4 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial sinh3Coeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans
      (fact2TailBound_nonneg hρ0 (lt_of_le_of_lt hρ_half (by norm_num)) N) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (mul_nonneg
      (le_trans b.radSum_nonneg hδ_ge) (pow_nonneg hρ0 2)) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans
      (norm_nonneg (pHat - powerSeriesPartial sinh3Coeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (Complex.sinh z - z) := by
  have hz_half : ‖z‖ ≤ 1 / 2 := le_trans (le_trans (b.norm_le_rhoMax hz) hρ_ge) hρ_half
  have hρ1 : ρ < 1 := lt_of_le_of_lt hρ_half (by norm_num)
  have hc_fact : ∀ n, |sinh3Coeff n| ≤ 1 / (Nat.factorial n : ℝ) :=
    fun n => le_trans (abs_dropBelow_le n) (sinhCoeff_abs_le_inv_fact n)
  have hgap : ∀ j, sinh3Coeff (N + 1 + 2 * j) = 0 :=
    oddCoeff_gap (dropBelow_odd (fun n hn => by rw [sinhCoeff, if_neg (by omega)])) hN
  rw [← powerSeries_sinh3 hz_half]
  exact CBall.seriesEnclose_sound_of_tail (m := 3) (N := N) (by decide)
    (fun n => le_trans (abs_dropBelow_le n) (sinhCoeff_abs_le_one n))
    (fun _ hn => dropBelow_of_lt hn)
    hρ_ge hρ1 hδ_ge
    ((tail_fact2_le hc_fact hgap (b.norm_center_le_of_rhoMax hρ_ge) hρ1).trans htrunc)
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_tan3_tail_sound {b : CBall} {N : ℕ} (hN : N % 2 = 1)
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : tanT1 * ρ ^ (N + 2) / (1 - ρ ^ 2) ≤ trunc)
    (hprop : δ * ρ ^ 2 * 4 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial tan3Coeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans
      (tanT1TailBound_nonneg hρ0 (lt_of_le_of_lt hρ_half (by norm_num)) N) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (mul_nonneg
      (le_trans b.radSum_nonneg hδ_ge) (pow_nonneg hρ0 2)) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans
      (norm_nonneg (pHat - powerSeriesPartial tan3Coeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (Complex.tan z - z) := by
  have hz_half : ‖z‖ ≤ 1 / 2 := le_trans (le_trans (b.norm_le_rhoMax hz) hρ_ge) hρ_half
  have hρ1 : ρ < 1 := lt_of_le_of_lt hρ_half (by norm_num)
  have hc1 : ∀ n, |tan3Coeff n| ≤ 1 :=
    fun n => le_trans (abs_dropBelow_le n) (tanCoeff_abs_le_one n)
  have hgap : ∀ j, tan3Coeff (N + 1 + 2 * j) = 0 :=
    oddCoeff_gap (dropBelow_odd tanCoeff_even) hN
  rw [← powerSeries_tan3 hz_half]
  exact CBall.seriesEnclose_sound_of_tail (m := 3) (N := N) (by decide) hc1
    (fun _ hn => dropBelow_of_lt hn)
    hρ_ge hρ1 hδ_ge
    ((tail_tan_le_T1 hc1 hgap (b.norm_center_le_of_rhoMax hρ_ge) hρ1).trans htrunc)
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_tanh3_tail_sound {b : CBall} {N : ℕ} (hN : N % 2 = 1)
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : tanT1 * ρ ^ (N + 2) / (1 - ρ ^ 2) ≤ trunc)
    (hprop : δ * ρ ^ 2 * 4 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial tanh3Coeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans
      (tanT1TailBound_nonneg hρ0 (lt_of_le_of_lt hρ_half (by norm_num)) N) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (mul_nonneg
      (le_trans b.radSum_nonneg hδ_ge) (pow_nonneg hρ0 2)) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans
      (norm_nonneg (pHat - powerSeriesPartial tanh3Coeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (Complex.tanh z - z) := by
  have hz_half : ‖z‖ ≤ 1 / 2 := le_trans (le_trans (b.norm_le_rhoMax hz) hρ_ge) hρ_half
  have hρ1 : ρ < 1 := lt_of_le_of_lt hρ_half (by norm_num)
  have hc1 : ∀ n, |tanh3Coeff n| ≤ 1 :=
    fun n => le_trans (abs_dropBelow_le n) (tanhCoeff_abs_le_one n)
  have hgap : ∀ j, tanh3Coeff (N + 1 + 2 * j) = 0 :=
    oddCoeff_gap (dropBelow_odd tanhCoeff_even_zero) hN
  rw [← powerSeries_tanh3 hz_half]
  exact CBall.seriesEnclose_sound_of_tail (m := 3) (N := N) (by decide) hc1
    (fun _ hn => dropBelow_of_lt hn)
    hρ_ge hρ1 hδ_ge
    ((tail_tan_le_T1 hc1 hgap (b.norm_center_le_of_rhoMax hρ_ge) hρ1).trans htrunc)
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_atan3_tail_sound {b : CBall} {N : ℕ} (hN : N % 2 = 1)
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 2) / ((N : ℝ) + 2) / (1 - ρ ^ 2) ≤ trunc)
    (hprop : δ * ρ ^ 2 * 4 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial atan3Coeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans
      (atanTailBound_nonneg hρ0 (lt_of_le_of_lt hρ_half (by norm_num)) N) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (mul_nonneg
      (le_trans b.radSum_nonneg hδ_ge) (pow_nonneg hρ0 2)) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans
      (norm_nonneg (pHat - powerSeriesPartial atan3Coeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (invArctan z - z) := by
  have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt (le_trans (b.norm_le_rhoMax hz) hρ_ge)
    (lt_of_le_of_lt hρ_half (by norm_num))
  have hρ1 : ρ < 1 := lt_of_le_of_lt hρ_half (by norm_num)
  have hc_inv : ∀ n, |atan3Coeff n| ≤ 1 / (n : ℝ) :=
    fun n => le_trans (abs_dropBelow_le n) (arctanCoeff_abs_le_inv n)
  have hgap : ∀ j, atan3Coeff (N + 1 + 2 * j) = 0 :=
    oddCoeff_gap (dropBelow_odd (fun n hn => by rw [arctanCoeff, if_neg (by omega)])) hN
  rw [← powerSeries_atan3 hz_lt]
  exact CBall.seriesEnclose_sound_of_tail (m := 3) (N := N) (by decide)
    (fun n => le_trans (abs_dropBelow_le n) (arctanCoeff_abs_le_one n))
    (fun _ hn => dropBelow_of_lt hn)
    hρ_ge hρ1 hδ_ge
    ((tail_atan_le hc_inv hgap (b.norm_center_le_of_rhoMax hρ_ge) hρ1).trans htrunc)
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_atanh3_tail_sound {b : CBall} {N : ℕ} (hN : N % 2 = 1)
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 2) / ((N : ℝ) + 2) / (1 - ρ ^ 2) ≤ trunc)
    (hprop : δ * ρ ^ 2 * 4 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial atanh3Coeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans
      (atanTailBound_nonneg hρ0 (lt_of_le_of_lt hρ_half (by norm_num)) N) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (mul_nonneg
      (le_trans b.radSum_nonneg hδ_ge) (pow_nonneg hρ0 2)) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans
      (norm_nonneg (pHat - powerSeriesPartial atanh3Coeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (invAtanh z - z) := by
  have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt (le_trans (b.norm_le_rhoMax hz) hρ_ge)
    (lt_of_le_of_lt hρ_half (by norm_num))
  have hρ1 : ρ < 1 := lt_of_le_of_lt hρ_half (by norm_num)
  have hc_inv : ∀ n, |atanh3Coeff n| ≤ 1 / (n : ℝ) :=
    fun n => le_trans (abs_dropBelow_le n) (atanhCoeff_abs_le_inv n)
  have hgap : ∀ j, atanh3Coeff (N + 1 + 2 * j) = 0 :=
    oddCoeff_gap (dropBelow_odd (fun n hn => by rw [atanhCoeff, if_neg (by omega)])) hN
  rw [← powerSeries_atanh3 hz_lt]
  exact CBall.seriesEnclose_sound_of_tail (m := 3) (N := N) (by decide)
    (fun n => le_trans (abs_dropBelow_le n) (atanhCoeff_abs_le_one n))
    (fun _ hn => dropBelow_of_lt hn)
    hρ_ge hρ1 hδ_ge
    ((tail_atan_le hc_inv hgap (b.norm_center_le_of_rhoMax hρ_ge) hρ1).trans htrunc)
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_asin3_tail_sound {b : CBall} {N : ℕ} (hN : N % 2 = 1)
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 2) / (1 - ρ ^ 2) ≤ trunc)
    (hprop : δ * ρ ^ 2 * 4 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial asin3Coeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans
      (unit2TailBound_nonneg hρ0 (lt_of_le_of_lt hρ_half (by norm_num)) N) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (mul_nonneg
      (le_trans b.radSum_nonneg hδ_ge) (pow_nonneg hρ0 2)) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans
      (norm_nonneg (pHat - powerSeriesPartial asin3Coeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (invAsin z - z) := by
  have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt (le_trans (b.norm_le_rhoMax hz) hρ_ge)
    (lt_of_le_of_lt hρ_half (by norm_num))
  have hρ1 : ρ < 1 := lt_of_le_of_lt hρ_half (by norm_num)
  have hc1 : ∀ n, |asin3Coeff n| ≤ 1 :=
    fun n => le_trans (abs_dropBelow_le n) (arcsinCoeff_abs_le_one n)
  have hgap : ∀ j, asin3Coeff (N + 1 + 2 * j) = 0 :=
    oddCoeff_gap (dropBelow_odd (fun n hn => by rw [arcsinCoeff, if_neg (by omega)])) hN
  rw [← powerSeries_asin3 hz_lt]
  exact CBall.seriesEnclose_sound_of_tail (m := 3) (N := N) (by decide) hc1
    (fun _ hn => dropBelow_of_lt hn)
    hρ_ge hρ1 hδ_ge
    ((tail_unit2_le hc1 hgap (b.norm_center_le_of_rhoMax hρ_ge) hρ1).trans htrunc)
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_sin_tail_sound {b : CBall} {N : ℕ} (hN : N % 2 = 1)
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 2) / (Nat.factorial (N + 2) : ℝ) /
      (1 - ρ ^ 2 / (((N : ℝ) + 3) * ((N : ℝ) + 4))) ≤ trunc)
    (hprop : δ * 2 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial sinCoeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans
      (fact2TailBound_nonneg hρ0 (lt_of_le_of_lt hρ_half (by norm_num)) N) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg
      (mul_nonneg (le_trans b.radSum_nonneg hδ_ge) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans
      (norm_nonneg (pHat - powerSeriesPartial sinCoeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (Complex.sin z) := by
  have hgap : ∀ j, sinCoeff (N + 1 + 2 * j) = 0 :=
    oddCoeff_gap (fun n hn => by rw [sinCoeff, if_neg (by omega)]) hN
  rw [← powerSeries_sin z]
  exact CBall.seriesEnclose_sound_of_tail (m := 1) (N := N) le_rfl
    (fun n => (sinCoeff_abs_le_inv_fact n).trans (inv_fact_le_one n))
    (fun n hn => by
      have hn0 : n = 0 := by omega
      subst hn0
      unfold sinCoeff
      rfl)
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge
    ((tail_fact2_le sinCoeff_abs_le_inv_fact hgap (b.norm_center_le_of_rhoMax hρ_ge)
      (lt_of_le_of_lt hρ_half (by norm_num))).trans htrunc)
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_sinh_tail_sound {b : CBall} {N : ℕ} (hN : N % 2 = 1)
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 2) / (Nat.factorial (N + 2) : ℝ) /
      (1 - ρ ^ 2 / (((N : ℝ) + 3) * ((N : ℝ) + 4))) ≤ trunc)
    (hprop : δ * 2 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial sinhCoeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans
      (fact2TailBound_nonneg hρ0 (lt_of_le_of_lt hρ_half (by norm_num)) N) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg
      (mul_nonneg (le_trans b.radSum_nonneg hδ_ge) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans
      (norm_nonneg (pHat - powerSeriesPartial sinhCoeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (Complex.sinh z) := by
  have hgap : ∀ j, sinhCoeff (N + 1 + 2 * j) = 0 :=
    oddCoeff_gap (fun n hn => by rw [sinhCoeff, if_neg (by omega)]) hN
  rw [← powerSeries_sinh z]
  exact CBall.seriesEnclose_sound_of_tail (m := 1) (N := N) le_rfl
    (fun n => (sinhCoeff_abs_le_inv_fact n).trans (inv_fact_le_one n))
    (fun n hn => by
      have hn0 : n = 0 := by omega
      subst hn0
      unfold sinhCoeff
      rfl)
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge
    ((tail_fact2_le sinhCoeff_abs_le_inv_fact hgap (b.norm_center_le_of_rhoMax hρ_ge)
      (lt_of_le_of_lt hρ_half (by norm_num))).trans htrunc)
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_cosm1_tail_sound {b : CBall} {N : ℕ} (hN : N % 2 = 0)
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 2) / (Nat.factorial (N + 2) : ℝ) /
      (1 - ρ ^ 2 / (((N : ℝ) + 3) * ((N : ℝ) + 4))) ≤ trunc)
    (hprop : δ * ρ * 3 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial cosm1Coeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans
      (fact2TailBound_nonneg hρ0 (lt_of_le_of_lt hρ_half (by norm_num)) N) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (mul_nonneg
      (le_trans b.radSum_nonneg hδ_ge) hρ0) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans
      (norm_nonneg (pHat - powerSeriesPartial cosm1Coeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (Complex.cos z - 1) := by
  have hodd : ∀ n, n % 2 = 1 → cosm1Coeff n = 0 := by
    intro n hn
    unfold cosm1Coeff
    rw [if_neg (by omega)]
  rw [← powerSeries_cosm1 z]
  exact CBall.seriesEnclose_sound_of_tail (m := 2) (N := N) (by decide)
    (fun n => (cosm1Coeff_abs_le_inv_fact n).trans (inv_fact_le_one n))
    (fun n hn => by unfold cosm1Coeff; rw [if_neg (by omega)])
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge
    ((tail_fact2_le cosm1Coeff_abs_le_inv_fact (evenCoeff_gap hodd hN)
      (b.norm_center_le_of_rhoMax hρ_ge) (lt_of_le_of_lt hρ_half (by norm_num))).trans htrunc)
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_negcosm1_tail_sound {b : CBall} {N : ℕ} (hN : N % 2 = 0)
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 2) / (Nat.factorial (N + 2) : ℝ) /
      (1 - ρ ^ 2 / (((N : ℝ) + 3) * ((N : ℝ) + 4))) ≤ trunc)
    (hprop : δ * ρ * 3 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial negcosm1Coeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans
      (fact2TailBound_nonneg hρ0 (lt_of_le_of_lt hρ_half (by norm_num)) N) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (mul_nonneg
      (le_trans b.radSum_nonneg hδ_ge) hρ0) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans
      (norm_nonneg (pHat - powerSeriesPartial negcosm1Coeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (1 - Complex.cos z) := by
  have hodd : ∀ n, n % 2 = 1 → negcosm1Coeff n = 0 := by
    intro n hn
    unfold negcosm1Coeff cosm1Coeff
    rw [if_neg (by omega)]
    simp
  have hc_fact : ∀ n, |negcosm1Coeff n| ≤ 1 / (Nat.factorial n : ℝ) := by
    intro n
    rw [negcosm1Coeff, abs_neg]
    exact cosm1Coeff_abs_le_inv_fact n
  rw [← powerSeries_negcosm1 z]
  exact CBall.seriesEnclose_sound_of_tail (m := 2) (N := N) (by decide)
    (fun n => (hc_fact n).trans (inv_fact_le_one n))
    (fun n hn => by
      unfold negcosm1Coeff cosm1Coeff
      rw [if_neg (by omega)]
      simp)
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge
    ((tail_fact2_le hc_fact (evenCoeff_gap hodd hN)
      (b.norm_center_le_of_rhoMax hρ_ge) (lt_of_le_of_lt hρ_half (by norm_num))).trans htrunc)
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

/-! ### `expm2`, `sqrtm1`, and `sqrtm2` (`ball-series.ts:157-166, 278-287`) -/

/-- Coefficients of `exp z - 1 - z`. -/
noncomputable def expm2Coeff : ℕ → ℝ := dropBelow 2 expm1Coeff

theorem expm2Coeff_abs_le (n : ℕ) : |expm2Coeff n| ≤ 1 / (Nat.factorial n : ℝ) :=
  (abs_dropBelow_le n).trans (expm1Coeff_abs_le n)

theorem powerSeries_expm2 {z : ℂ} (hz : ‖z‖ < 1) :
    powerSeries expm2Coeff z = Complex.exp z - 1 - z := by
  have h1 : powerSeries (dropBelow 2 expm1Coeff) z =
      powerSeries expm1Coeff z - powerSeriesPartial expm1Coeff 1 z :=
    powerSeries_dropBelow (fun n => (expm1Coeff_abs_le n).trans (inv_fact_le_one n))
      le_rfl hz 1
  have hp1 : powerSeriesPartial expm1Coeff 1 z = z := by
    unfold powerSeriesPartial
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [expm1Coeff]
  unfold expm2Coeff
  rw [h1, powerSeries_expm1 z, hp1]

theorem CBall.seriesEnclose_expm2_tail_sound {b : CBall} {N : ℕ}
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : ρ ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) /
      (1 - ρ / ((N : ℝ) + 2)) ≤ trunc)
    (hprop : δ * ρ * 3 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial expm2Coeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans
      (expTailBound_nonneg hρ0 (lt_of_le_of_lt hρ_half (by norm_num)) N) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (mul_nonneg
      (le_trans b.radSum_nonneg hδ_ge) hρ0) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans
      (norm_nonneg (pHat - powerSeriesPartial expm2Coeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (Complex.exp z - 1 - z) := by
  have hz1 : ‖z‖ < 1 :=
    lt_of_le_of_lt (le_trans (b.norm_le_rhoMax hz) hρ_ge) (lt_of_le_of_lt hρ_half (by norm_num))
  rw [← powerSeries_expm2 hz1]
  exact CBall.seriesEnclose_sound_of_tail (m := 2) (N := N) (by decide)
    (fun n => (expm2Coeff_abs_le n).trans (inv_fact_le_one n))
    (fun n hn => dropBelow_of_lt hn)
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge
    ((tail_exp_le expm2Coeff_abs_le (b.norm_center_le_of_rhoMax hρ_ge)
      (lt_of_le_of_lt hρ_half (by norm_num))).trans htrunc)
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

/-- Binomial series coefficients `binom(1/2, n)` for `√(1 + z)` via the recurrence
`(n + 1) c_{n+1} = (1/2 - n) c_n`. -/
noncomputable def sqrtCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => sqrtCoeff n * ((1 / 2 : ℝ) - (n : ℝ)) / ((n : ℝ) + 1)

/-- Coefficients of `√(1 + z) - 1` (`ball-series.ts:161-166`). -/
noncomputable def sqrtm1Coeff : ℕ → ℝ := dropBelow 1 sqrtCoeff

/-- Coefficients of `√(1 + z) - 1 - z/2` (`ball-series.ts:161-166`). -/
noncomputable def sqrtm2Coeff : ℕ → ℝ := dropBelow 2 sqrtCoeff

/-- Closed-form factorial formula matching `seriesCoefficient("sqrtm1", n)` in `ball-series.ts:163-165`. -/
theorem sqrtCoeff_eq_closed : ∀ n : ℕ, 1 ≤ n →
    sqrtCoeff n = (-1 : ℝ) ^ (n - 1) * (Nat.factorial (2 * n - 2) : ℝ) /
      ((2 : ℝ) ^ (2 * n - 1) * (Nat.factorial (n - 1) : ℝ) * (Nat.factorial n : ℝ))
  | 0, h => absurd h (by omega)
  | 1, _ => by
    simp [sqrtCoeff]
  | n + 2, _ => by
    have ih := sqrtCoeff_eq_closed (n + 1) (by omega)
    rw [sqrtCoeff, ih]
    have h2 : 2 * (n + 2) - 2 = 2 * n + 2 := by omega
    have h2' : 2 * (n + 1) - 2 = 2 * n := by omega
    have hp : 2 * (n + 2) - 1 = (2 * (n + 1) - 1) + 2 := by omega
    have hs1 : n + 2 - 1 = n + 1 := by omega
    have hs0 : n + 1 - 1 = n := by omega
    rw [h2, h2', hp, hs1, hs0, pow_add]
    simp only [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne1 : (Nat.factorial (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : (2 : ℝ) ^ (2 * (n + 1) - 1) ≠ 0 := by positivity
    have hne4 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    have hne5 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

theorem sqrtCoeff_abs_succ_le (n : ℕ) : |sqrtCoeff (n + 1)| ≤ |sqrtCoeff n| := by
  rw [sqrtCoeff, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hnum : |(1 / 2 : ℝ) - (n : ℝ)| ≤ (n : ℝ) + 1 := by
    rw [abs_le]
    constructor <;> linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have hstep : |sqrtCoeff n| * |(1 / 2 : ℝ) - (n : ℝ)| ≤ |sqrtCoeff n| * ((n : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hnum (abs_nonneg _)
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr hstep

theorem sqrtCoeff_abs_antitone {m n : ℕ} (h : m ≤ n) : |sqrtCoeff n| ≤ |sqrtCoeff m| := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (sqrtCoeff_abs_succ_le _).trans ih

theorem sqrtCoeff_abs_le_one (n : ℕ) : |sqrtCoeff n| ≤ 1 := by
  have h := sqrtCoeff_abs_antitone (Nat.zero_le n)
  simpa [sqrtCoeff] using h

theorem sqrtm1Coeff_abs_le_one (n : ℕ) : |sqrtm1Coeff n| ≤ 1 :=
  (abs_dropBelow_le n).trans (sqrtCoeff_abs_le_one n)

theorem sqrtm2Coeff_abs_le_one (n : ℕ) : |sqrtm2Coeff n| ≤ 1 :=
  (abs_dropBelow_le n).trans (sqrtCoeff_abs_le_one n)

private theorem eq_const_of_hasDerivAt_zero_ball {f : ℂ → ℂ} {R : ℝ}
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
  simp only [g, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
    norm_le_zero_iff, sub_eq_zero] at hmvt
  exact hmvt

/-- Exact analytic identity for the binomial series of `√(1 + z)` on `‖z‖ < 1`. -/
theorem powerSeries_sqrt {z : ℂ} (hz : ‖z‖ < 1) :
    powerSeries sqrtCoeff z = Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + z)) := by
  let h : ℂ → ℂ := fun w => powerSeries sqrtCoeff w * Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 + w))
  have hderiv : ∀ w : ℂ, ‖w‖ < 1 → HasDerivAt h 0 w := by
    intro w hw
    have hre : 0 < (1 + w).re := by
      have habs : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
      have hge : -‖w‖ ≤ w.re := neg_le_of_abs_le habs
      simp only [Complex.add_re, Complex.one_re]
      linarith
    have hne : (1 + w) ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    have h1w : HasDerivAt (fun u : ℂ => 1 + u) 1 w := (hasDerivAt_id w).const_add 1
    have hlog : HasDerivAt (fun u : ℂ => Complex.log (1 + u)) (1 / (1 + w)) w := by
      have hl := Complex.hasDerivAt_log (Or.inl hre)
      simpa [one_div] using hl.comp w h1w
    have hexp : HasDerivAt (fun u : ℂ => Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 + u)))
        (Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 + w)) * (-(1 / 2 : ℂ) * (1 / (1 + w)))) w := by
      have hm := hlog.const_mul (-(1 / 2 : ℂ))
      simpa [mul_assoc] using hm.cexp
    have hfp := hasDerivAt_powerSeries sqrtCoeff_abs_le_one hw
    -- Show `2 * (1 + w) * f'(w) = f(w)` via termwise identity `(n + 1) c_{n+1} + n c_n = (1/2) c_n`.
    have hsum_f : Summable (fun n : ℕ => (sqrtCoeff n : ℂ) * w ^ n) :=
      powerSeries_summable sqrtCoeff_abs_le_one le_rfl hw
    have hsum_fp : Summable (fun n : ℕ => (sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖w‖ ^ n) ?_ fun n => ?_
      · have h1 : Summable (fun n : ℕ => (n : ℝ) * ‖w‖ ^ n) :=
          (hasSum_coe_mul_geometric_of_norm_lt_one
            (by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w)]; exact hw)).summable
        have h2 : Summable (fun n : ℕ => ‖w‖ ^ n) :=
          summable_geometric_of_lt_one (norm_nonneg w) hw
        simpa [Nat.cast_add, add_mul] using h1.add h2
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, norm_pow]
        have hc := sqrtCoeff_abs_le_one (n + 1)
        have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * ‖w‖ ^ n := by positivity
        nlinarith
    have hsum_wfp : Summable (fun n : ℕ => (sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ (n + 1)) := by
      have := hsum_fp.mul_left w
      refine this.congr fun n => ?_
      rw [pow_succ]; ring
    have hode : (2 : ℂ) * (1 + w) * (∑' n : ℕ, (sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) =
        powerSeries sqrtCoeff w := by
      have hterm : ∀ n : ℕ, (2 : ℂ) * ((sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ)) =
          (sqrtCoeff n : ℂ) * (1 - 2 * (n : ℂ)) := by
        intro n
        have hreal : 2 * (sqrtCoeff (n + 1) * ((n + 1 : ℕ) : ℝ)) = sqrtCoeff n * (1 - 2 * (n : ℝ)) := by
          rw [sqrtCoeff]
          have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
          push_cast
          field_simp
        exact_mod_cast hreal
      have hleft : (2 : ℂ) * (1 + w) * (∑' n : ℕ, (sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) =
          (∑' n : ℕ, (2 : ℂ) * ((sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ)) * w ^ n) +
          (∑' n : ℕ, (2 : ℂ) * ((sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ)) * w ^ (n + 1)) := by
        rw [← tsum_mul_left]
        have hs1 : Summable (fun n : ℕ => (2 : ℂ) * ((sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n)) :=
          hsum_fp.mul_left 2
        have hs2 : Summable (fun n : ℕ => (2 : ℂ) * w * ((sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n)) :=
          hsum_fp.mul_left (2 * w)
        calc
          (∑' n : ℕ, (2 : ℂ) * (1 + w) * ((sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n))
              = ∑' n : ℕ, ((2 : ℂ) * ((sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) +
                  (2 : ℂ) * w * ((sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n)) := by
                refine tsum_congr fun n => ?_; ring
          _ = (∑' n : ℕ, (2 : ℂ) * ((sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n)) +
              (∑' n : ℕ, (2 : ℂ) * w * ((sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n)) :=
                hs1.tsum_add hs2
          _ = (∑' n : ℕ, (2 : ℂ) * ((sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ)) * w ^ n) +
              (∑' n : ℕ, (2 : ℂ) * ((sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ)) * w ^ (n + 1)) := by
                congr 1
                · refine tsum_congr fun n => ?_; ring
                · refine tsum_congr fun n => ?_; rw [pow_succ]; ring
      rw [hleft]
      have h1sum : Summable (fun n : ℕ => (sqrtCoeff n : ℂ) * (1 - 2 * (n : ℂ)) * w ^ n) := by
        refine (hsum_fp.mul_left 2).congr fun n => ?_
        rw [← hterm n]; ring
      have hshift_sum : Summable (fun n : ℕ => (2 : ℂ) * ((sqrtCoeff n : ℂ) * (n : ℂ)) * w ^ n) := by
        have hs0 : Summable (fun n : ℕ => (2 : ℂ) * ((sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ)) * w ^ (n + 1)) := by
          refine (hsum_wfp.mul_left 2).congr fun n => ?_; ring
        exact (summable_nat_add_iff 1 (f := fun n : ℕ => (2 : ℂ) * ((sqrtCoeff n : ℂ) * (n : ℂ)) * w ^ n)).mp hs0
      have h2eq : (∑' n : ℕ, (2 : ℂ) * ((sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ)) * w ^ (n + 1)) =
          ∑' n : ℕ, (2 : ℂ) * ((sqrtCoeff n : ℂ) * (n : ℂ)) * w ^ n := by
        have hsp := hshift_sum.sum_add_tsum_nat_add 1
        simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, zero_add] at hsp
        exact hsp
      have h1eq : (∑' n : ℕ, (2 : ℂ) * ((sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ)) * w ^ n) =
          ∑' n : ℕ, (sqrtCoeff n : ℂ) * (1 - 2 * (n : ℂ)) * w ^ n := by
        refine tsum_congr fun n => ?_; rw [hterm n]
      rw [h1eq, h2eq, ← h1sum.tsum_add hshift_sum]
      unfold powerSeries
      refine tsum_congr fun n => ?_
      ring
    have hmul : HasDerivAt h
        ((∑' n : ℕ, (sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) *
            Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 + w)) +
          powerSeries sqrtCoeff w *
            (Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 + w)) * (-(1 / 2 : ℂ) * (1 / (1 + w))))) w :=
      hfp.mul hexp
    have hzero : (∑' n : ℕ, (sqrtCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * w ^ n) *
          Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 + w)) +
        powerSeries sqrtCoeff w *
          (Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 + w)) * (-(1 / 2 : ℂ) * (1 / (1 + w)))) = 0 := by
      rw [← hode]
      field_simp [hne]
      ring
    rw [hzero] at hmul
    exact hmul
  have heq := eq_const_of_hasDerivAt_zero_ball hderiv hz
  have hf0 : powerSeries sqrtCoeff 0 = 1 := by
    unfold powerSeries
    have hsp := (powerSeries_summable sqrtCoeff_abs_le_one (by simp : ‖(0 : ℂ)‖ ≤ (0 : ℝ)) zero_lt_one).sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, pow_zero, mul_one, sqrtCoeff, zero_pow (Nat.succ_ne_zero _),
      mul_zero, tsum_zero, add_zero] at hsp
    simpa using hsp.symm
  have hh0 : h 0 = 1 := by
    simp [h, hf0]
  rw [hh0] at heq
  have hinv : Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 + z)) *
      Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + z)) = 1 := by
    rw [← Complex.exp_add]
    have : -(1 / 2 : ℂ) * Complex.log (1 + z) + (1 / 2 : ℂ) * Complex.log (1 + z) = 0 := by ring
    rw [this, Complex.exp_zero]
  calc
    powerSeries sqrtCoeff z
        = powerSeries sqrtCoeff z * (Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 + z)) *
            Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + z))) := by rw [hinv, mul_one]
    _ = h z * Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + z)) := by simp [h, mul_assoc]
    _ = Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + z)) := by rw [heq, one_mul]

theorem powerSeries_sqrtm1 {z : ℂ} (hz : ‖z‖ < 1) :
    powerSeries sqrtm1Coeff z = Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + z)) - 1 := by
  have h1 : powerSeries (dropBelow 1 sqrtCoeff) z =
      powerSeries sqrtCoeff z - powerSeriesPartial sqrtCoeff 0 z :=
    powerSeries_dropBelow sqrtCoeff_abs_le_one le_rfl hz 0
  have hp0 : powerSeriesPartial sqrtCoeff 0 z = 1 := by
    unfold powerSeriesPartial
    simp [sqrtCoeff]
  unfold sqrtm1Coeff
  rw [h1, powerSeries_sqrt hz, hp0]

theorem powerSeries_sqrtm2 {z : ℂ} (hz : ‖z‖ < 1) :
    powerSeries sqrtm2Coeff z = Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + z)) - 1 - z / 2 := by
  have h1 : powerSeries (dropBelow 2 sqrtCoeff) z =
      powerSeries sqrtCoeff z - powerSeriesPartial sqrtCoeff 1 z :=
    powerSeries_dropBelow sqrtCoeff_abs_le_one le_rfl hz 1
  have hp1 : powerSeriesPartial sqrtCoeff 1 z = 1 + z / 2 := by
    unfold powerSeriesPartial
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [sqrtCoeff]
    ring
  unfold sqrtm2Coeff
  rw [h1, powerSeries_sqrt hz, hp1]
  ring

/-- `provedTail` for the `sqrt` family (`ball-series.ts:278-287`):
`|c_{N+1}| · ρ^{N+1} / (1 - ρ)`. -/
theorem tail_sqrt_le {c : ℕ → ℝ} {z : ℂ} {ρ : ℝ} {N : ℕ}
    (hc : ∀ n, |c n| ≤ |sqrtCoeff n|) (hz : ‖z‖ ≤ ρ) (hρ1 : ρ < 1) :
    ‖powerSeries c z - powerSeriesPartial c N z‖ ≤
      |sqrtCoeff (N + 1)| * ρ ^ (N + 1) / (1 - ρ) := by
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg z) hz
  have hc1 : ∀ n, |c n| ≤ 1 := fun n => (hc n).trans (sqrtCoeff_abs_le_one n)
  refine powerSeries_tail_le_geom1 hc1 hz hρ1 hρ0 hρ1 fun k => ?_
  calc
    |c (N + 1 + k)| * ρ ^ (N + 1 + k)
        ≤ |sqrtCoeff (N + 1 + k)| * ρ ^ (N + 1 + k) :=
      mul_le_mul_of_nonneg_right (hc _) (pow_nonneg hρ0 _)
    _ ≤ |sqrtCoeff (N + 1)| * ρ ^ (N + 1 + k) :=
      mul_le_mul_of_nonneg_right (sqrtCoeff_abs_antitone (by omega)) (pow_nonneg hρ0 _)
    _ = |sqrtCoeff (N + 1)| * ρ ^ (N + 1) * ρ ^ k := by rw [pow_add, mul_assoc]

private lemma sqrtTailBound_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    0 ≤ |sqrtCoeff (N + 1)| * ρ ^ (N + 1) / (1 - ρ) :=
  div_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hρ0 _)) (by linarith)

theorem CBall.seriesEnclose_sqrtm1_tail_sound {b : CBall} {N : ℕ}
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : |sqrtCoeff (N + 1)| * ρ ^ (N + 1) / (1 - ρ) ≤ trunc)
    (hprop : δ * 2 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial sqrtm1Coeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans
      (sqrtTailBound_nonneg hρ0 (lt_of_le_of_lt hρ_half (by norm_num)) N) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg
      (mul_nonneg (le_trans b.radSum_nonneg hδ_ge) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans
      (norm_nonneg (pHat - powerSeriesPartial sqrtm1Coeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains
      (Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + z)) - 1) := by
  have hz1 : ‖z‖ < 1 :=
    lt_of_le_of_lt (le_trans (b.norm_le_rhoMax hz) hρ_ge) (lt_of_le_of_lt hρ_half (by norm_num))
  rw [← powerSeries_sqrtm1 hz1]
  exact CBall.seriesEnclose_sound_of_tail (m := 1) (N := N) le_rfl
    sqrtm1Coeff_abs_le_one
    (fun n hn => dropBelow_of_lt hn)
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge
    ((tail_sqrt_le (fun n => abs_dropBelow_le n) (b.norm_center_le_of_rhoMax hρ_ge)
      (lt_of_le_of_lt hρ_half (by norm_num))).trans htrunc)
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

theorem CBall.seriesEnclose_sqrtm2_tail_sound {b : CBall} {N : ℕ}
    {ρ δ trunc prop roundErr : ℝ} {pHat : ℂ} {vre erre rre vim erim rim : ℝ}
    (hρ_ge : b.rhoMax ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hδ_ge : b.radSum ≤ δ)
    (htrunc : |sqrtCoeff (N + 1)| * ρ ^ (N + 1) / (1 - ρ) ≤ trunc)
    (hprop : δ * ρ * 3 / (1 - ρ) ^ 2 ≤ prop)
    (hround : ‖pHat - powerSeriesPartial sqrtm2Coeff N b.center‖ ≤ roundErr)
    (hre_err : |vre - pHat.re| ≤ erre) (him_err : |vim - pHat.im| ≤ erim)
    (hre_r : trunc + prop + roundErr + erre ≤ rre)
    (him_r : trunc + prop + roundErr + erim ≤ rim)
    {z : ℂ} (hz : b.Contains z) :
    let hρ0 : 0 ≤ ρ := le_trans b.rhoMax_nonneg hρ_ge
    let hT0 : 0 ≤ trunc := le_trans
      (sqrtTailBound_nonneg hρ0 (lt_of_le_of_lt hρ_half (by norm_num)) N) htrunc
    let hP0 : 0 ≤ prop := le_trans (div_nonneg (mul_nonneg (mul_nonneg
      (le_trans b.radSum_nonneg hδ_ge) hρ0) (by norm_num)) (by positivity)) hprop
    let hR0 : 0 ≤ roundErr := le_trans
      (norm_nonneg (pHat - powerSeriesPartial sqrtm2Coeff N b.center)) hround
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg (add_nonneg hT0 hP0) hR0)
      (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains
      (Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + z)) - 1 - z / 2) := by
  have hz1 : ‖z‖ < 1 :=
    lt_of_le_of_lt (le_trans (b.norm_le_rhoMax hz) hρ_ge) (lt_of_le_of_lt hρ_half (by norm_num))
  rw [← powerSeries_sqrtm2 hz1]
  exact CBall.seriesEnclose_sound_of_tail (m := 2) (N := N) (by decide)
    sqrtm2Coeff_abs_le_one
    (fun n hn => dropBelow_of_lt hn)
    hρ_ge (lt_of_le_of_lt hρ_half (by norm_num)) hδ_ge
    ((tail_sqrt_le (fun n => abs_dropBelow_le n) (b.norm_center_le_of_rhoMax hρ_ge)
      (lt_of_le_of_lt hρ_half (by norm_num))).trans htrunc)
    (by convert hprop using 2; norm_num)
    hround hre_err him_err hre_r him_r hz

end Eml.Ball
