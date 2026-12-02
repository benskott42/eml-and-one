/-
  Machine-checked soundness for complex `cpow` / `sqrt` balls and the fixed-point
  elementary functions in `lib/eml/ball-elem.ts` (`isqrt`, `atanInv`, `atanhInv`,
  `fastExp`, `fastLn`).

  Proves:
    1. Complex `cpow` (`CBall.cpow_sound`, `CBall.cpow_composed_sound`) and principal
       `sqrt` (`CBall.sqrt_offCut_sound`, `CBall.sqrt_composed_sound`,
       `CBall.norm_sqrt_sub_center_le`) ball soundness off the branch cut via
       `exp (y * lowerLog x)` and `exp ((1/2) * lowerLog z)` (`ball-engine.ts:1278-1283`).
    2. Fixed-point rounding, truncation, right-shift, multiplication-shift, and
       division error bounds (`fixedFloor_err_lt`, `fixedTrunc_err_lt`,
       `fixedShift_err_lt`, `fixedMulShift_err_lt`, `fixedDiv_err_lt`), matching
       `ball-elem.ts:20-21, 51, 153`.
    3. Integer square root (`isqrt`) correctness (`eq_nat_sqrt_of_sq_le_lt`,
       `nat_sqrt_le_newtonStep`, `newtonStep_lt_of_sqrt_lt`,
       `eq_nat_sqrt_of_newton_stop`, `newtonSqrtAux_eq_sqrt`, `fixedSqrt_err_lt`),
       matching Newton's stopping condition `y ≥ x` in `ball-elem.ts:79-94`.
    4. Taylor tail bounds, constant identities, range reductions, and error
       amplification bounds for `ball-elem.ts`:
       - General alternating series remainder (`alternating_series_tail_le`),
       - `atanInv` / `Real.arctan` Taylor tail (`arctan_taylor_tail_le`,
         `atanInv_tail_le`) and Machin's formula (`machin_pi`, `ball-elem.ts:143`),
       - `atanhInv` / `atanh` geometric tail (`atanh_taylor_tail_le`,
         `atanh_taylor_tail_le_of_half`, `atanhInv_tail_le`) and `ln 2`, `ln 10`
         identities (`ball-elem.ts:141-142`),
       - `fastExp` Taylor tail (`exp_taylor_tail_le`), range reduction
         (`exp_range_reduction`), and halving/squaring relative-error amplification
         both exact and with per-step rounding (`exp_halving_squaring_err_exact`,
         `iterated_sq_noisy_rel_err`, `fastExp_squaring_err`, `ball-elem.ts:165-175`),
       - `fastLn` range reduction (`fastLn_range_reduction`) and iterated-sqrt
         logarithmic error accumulation (`fastLn_iterated_sqrt_log_err`,
         `ball-elem.ts:215-224`).

  Zero `sorry`, zero custom axioms.
-/
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Eml.BallSoundness

namespace Eml.Ball

open Eml

/-! ### Complex `cpow` and principal `sqrt` ball soundness -/

/-- Real ball halving with directed rounding (`halfComp` in `ball-engine.ts:1281`). -/
theorem RBall.half_sound {b : RBall} {x vHat err rHat : ℝ}
    (hx : b.Contains x)
    (herr : |vHat - b.v / 2| ≤ err)
    (hr : b.r / 2 + err ≤ rHat) :
    let hr0 : 0 ≤ rHat :=
      le_trans (add_nonneg (div_nonneg b.hr (by norm_num)) (le_trans (abs_nonneg _) herr)) hr
    (RBall.mk vHat rHat hr0).Contains (x / 2) := by
  refine RBall.ofRounded (vExact := b.v / 2) (rExact := b.r / 2) ?_ herr hr
  have h1 : x / 2 - b.v / 2 = (x - b.v) / 2 := by ring
  rw [h1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right hx (by norm_num)

/-- Complex ball halving with directed rounding. -/
theorem CBall.half_sound {b : CBall} {z : ℂ}
    {vre erre rre vim erim rim : ℝ}
    (hz : b.Contains z)
    (hre_err : |vre - b.re.v / 2| ≤ erre) (hre_r : b.re.r / 2 + erre ≤ rre)
    (him_err : |vim - b.im.v / 2| ≤ erim) (him_r : b.im.r / 2 + erim ≤ rim) :
    let hrre : 0 ≤ rre :=
      le_trans (add_nonneg (div_nonneg b.re.hr (by norm_num)) (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim :=
      le_trans (add_nonneg (div_nonneg b.im.hr (by norm_num)) (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (((1 : ℂ) / 2) * z) := by
  have hre : (((1 : ℂ) / 2) * z).re = z.re / 2 := by
    simp [div_eq_mul_inv, mul_comm]
  have him : (((1 : ℂ) / 2) * z).im = z.im / 2 := by
    simp [div_eq_mul_inv, mul_comm]
  exact ⟨by rw [hre]; exact RBall.half_sound hz.1 hre_err hre_r,
    by rw [him]; exact RBall.half_sound hz.2 him_err him_r⟩

/-- Any point inside an off-cut ball is nonzero. -/
theorem CBall.ne_zero_of_offCut {b : CBall} (hoff : b.OffCut) {z : ℂ} (hz : b.Contains z) :
    z ≠ 0 :=
  Complex.slitPlane_ne_zero (b.slitPlane_of_offCut hoff hz)

/-- Off the negative real axis (and away from `0`), `x ^ y = exp (y * lowerLog x)`. -/
theorem cpow_eq_exp_mul_lowerLog {x : ℂ} (hx0 : x ≠ 0) (hnot : ¬ isNegReal x) (y : ℂ) :
    x ^ y = Complex.exp (y * lowerLog x) := by
  rw [Complex.cpow_def_of_ne_zero hx0, lowerLog_eq_log_of_not_isNegReal hnot, mul_comm]

/-- Compositional ball soundness for `x ^ y` off the branch cut:
    any sound off-cut log enclosure, product enclosure, and exp enclosure compose
    to enclose `x ^ y`. -/
theorem CBall.cpow_composed_sound {bx by_ bln bprod bexp : CBall} {x y : ℂ}
    (hoff : bx.OffCut) (hx : bx.Contains x) (_hy : by_.Contains y)
    (_hln : bln.Contains (lowerLog x))
    (_hprod : bprod.Contains (y * lowerLog x))
    (hexp : bexp.Contains (Complex.exp (y * lowerLog x))) :
    bexp.Contains (x ^ y) := by
  rw [cpow_eq_exp_mul_lowerLog (bx.ne_zero_of_offCut hoff hx) (bx.not_isNegReal_of_offCut hoff hx)]
  exact hexp

/-- End-to-end ball soundness for complex power `x ^ y` off the branch cut,
    via `exp (y * lowerLog x)` with directed rounding on the output ball. -/
theorem CBall.cpow_sound {bx by_ : CBall} {x y : ℂ}
    (hoff : bx.OffCut) {dist : ℝ} (hdpos : 0 < dist) (hdle : dist ≤ bx.distZero)
    (hx : bx.Contains x) (hy : by_.Contains y)
    {vre erre rre vim erim rim : ℝ}
    (hre_err : |vre - (Complex.exp (by_.center * lowerLog bx.center)).re| ≤ erre)
    (him_err : |vim - (Complex.exp (by_.center * lowerLog bx.center)).im| ≤ erim)
    (hre_r :
      let rl := bx.radSum / dist
      let lc := lowerLog bx.center
      let rpre :=
        (|by_.re.v| * rl + |lc.re| * by_.re.r + by_.re.r * rl) +
        (|by_.im.v| * rl + |lc.im| * by_.im.r + by_.im.r * rl)
      let rpim :=
        (|by_.re.v| * rl + |lc.im| * by_.re.r + by_.re.r * rl) +
        (|by_.im.v| * rl + |lc.re| * by_.im.r + by_.im.r * rl)
      Real.exp (by_.center * lc).re * expStretchFactor (rpre + rpim) + erre ≤ rre)
    (him_r :
      let rl := bx.radSum / dist
      let lc := lowerLog bx.center
      let rpre :=
        (|by_.re.v| * rl + |lc.re| * by_.re.r + by_.re.r * rl) +
        (|by_.im.v| * rl + |lc.im| * by_.im.r + by_.im.r * rl)
      let rpim :=
        (|by_.re.v| * rl + |lc.im| * by_.re.r + by_.re.r * rl) +
        (|by_.im.v| * rl + |lc.re| * by_.im.r + by_.im.r * rl)
      Real.exp (by_.center * lc).re * expStretchFactor (rpre + rpim) + erim ≤ rim) :
    let rl := bx.radSum / dist
    let lc := lowerLog bx.center
    let rpre :=
      (|by_.re.v| * rl + |lc.re| * by_.re.r + by_.re.r * rl) +
      (|by_.im.v| * rl + |lc.im| * by_.im.r + by_.im.r * rl)
    let rpim :=
      (|by_.re.v| * rl + |lc.im| * by_.re.r + by_.re.r * rl) +
      (|by_.im.v| * rl + |lc.re| * by_.im.r + by_.im.r * rl)
    let hrl : 0 ≤ rl := div_nonneg bx.radSum_nonneg hdpos.le
    let hrp : 0 ≤ rpre + rpim := by
      have h1 : 0 ≤ by_.re.r := by_.re.hr
      have h2 : 0 ≤ by_.im.r := by_.im.hr
      positivity
    let hrre : 0 ≤ rre :=
      le_trans (add_nonneg (mul_nonneg (Real.exp_pos _).le (expStretchFactor_nonneg hrp))
        (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim :=
      le_trans (add_nonneg (mul_nonneg (Real.exp_pos _).le (expStretchFactor_nonneg hrp))
        (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (x ^ y) := by
  rw [cpow_eq_exp_mul_lowerLog (bx.ne_zero_of_offCut hoff hx) (bx.not_isNegReal_of_offCut hoff hx)]
  have hln := CBall.ln_offCut_sound hoff hdpos hdle hx
    (vre := (lowerLog bx.center).re) (erre := 0) (rre := bx.radSum / dist)
    (vim := (lowerLog bx.center).im) (erim := 0) (rim := bx.radSum / dist)
    (by simp) (by simp) (by linarith) (by linarith)
  have hprod := CBall.mul_sound hy hln
    (vre := by_.re.v * (lowerLog bx.center).re - by_.im.v * (lowerLog bx.center).im) (erre := 0)
    (rre :=
      (|by_.re.v| * (bx.radSum / dist) + |(lowerLog bx.center).re| * by_.re.r +
        by_.re.r * (bx.radSum / dist)) +
      (|by_.im.v| * (bx.radSum / dist) + |(lowerLog bx.center).im| * by_.im.r +
        by_.im.r * (bx.radSum / dist)))
    (vim := by_.re.v * (lowerLog bx.center).im + by_.im.v * (lowerLog bx.center).re) (erim := 0)
    (rim :=
      (|by_.re.v| * (bx.radSum / dist) + |(lowerLog bx.center).im| * by_.re.r +
        by_.re.r * (bx.radSum / dist)) +
      (|by_.im.v| * (bx.radSum / dist) + |(lowerLog bx.center).re| * by_.im.r +
        by_.im.r * (bx.radSum / dist)))
    (by simp) (by linarith) (by simp) (by linarith)
  have hcenter :
      ∀ (r1 : ℝ) (h1 : 0 ≤ r1) (r2 : ℝ) (h2 : 0 ≤ r2),
      (CBall.mk
        ⟨by_.re.v * (lowerLog bx.center).re - by_.im.v * (lowerLog bx.center).im, r1, h1⟩
        ⟨by_.re.v * (lowerLog bx.center).im + by_.im.v * (lowerLog bx.center).re, r2, h2⟩).center =
      by_.center * lowerLog bx.center := by
    intro _ _ _ _
    apply Complex.ext <;> simp [CBall.center, Complex.mul_re, Complex.mul_im]
  have hre_center :
      (by_.center * lowerLog bx.center).re =
        by_.re.v * (lowerLog bx.center).re - by_.im.v * (lowerLog bx.center).im := by
    simp [CBall.center, Complex.mul_re]
  exact CBall.exp_sound hprod
    (by simpa [hcenter] using hre_err)
    (by simpa [hcenter] using him_err)
    (by simpa [CBall.radSum, hre_center] using hre_r)
    (by simpa [CBall.radSum, hre_center] using him_r)

/-- Compositional ball soundness for principal complex `sqrt` (`z ^ (1/2)`) off the cut,
    matching `expBalls({ re: halfComp(l.re), im: halfComp(l.im) })` in `ball-engine.ts:1281`. -/
theorem CBall.sqrt_composed_sound {b bln bhalf bexp : CBall} {z : ℂ}
    (hoff : b.OffCut) (hz : b.Contains z)
    (_hln : bln.Contains (lowerLog z))
    (_hhalf : bhalf.Contains (((1 : ℂ) / 2) * lowerLog z))
    (hexp : bexp.Contains (Complex.exp (((1 : ℂ) / 2) * lowerLog z))) :
    bexp.Contains (z ^ ((1 : ℂ) / 2)) :=
  CBall.cpow_composed_sound (by_ := CBall.exact ((1 : ℂ) / 2)) hoff hz
    ((CBall.exact_contains_iff _ _).mpr rfl) _hln _hhalf hexp

/-- Off-cut perturbation bound for principal complex `sqrt`:
    `‖z ^ (1/2) - c ^ (1/2)‖ ≤ √‖c‖ · expStretchFactor (b.radSum / dist)`. -/
theorem CBall.norm_sqrt_sub_center_le {b : CBall} (hoff : b.OffCut)
    {dist : ℝ} (hdpos : 0 < dist) (hdle : dist ≤ b.distZero)
    {z : ℂ} (hz : b.Contains z) :
    ‖z ^ ((1 : ℂ) / 2) - b.center ^ ((1 : ℂ) / 2)‖ ≤
      Real.sqrt ‖b.center‖ * expStretchFactor (b.radSum / dist) := by
  have hcb : b.Contains b.center := by
    simp [CBall.Contains, CBall.center, RBall.Contains, b.re.hr, b.im.hr]
  rw [cpow_eq_exp_mul_lowerLog (b.ne_zero_of_offCut hoff hz) (b.not_isNegReal_of_offCut hoff hz),
      cpow_eq_exp_mul_lowerLog (b.ne_zero_of_offCut hoff hcb) (b.not_isNegReal_of_offCut hoff hcb)]
  set w := ((1 : ℂ) / 2) * lowerLog b.center
  set δ := ((1 : ℂ) / 2) * (lowerLog z - lowerLog b.center)
  have hsum : ((1 : ℂ) / 2) * lowerLog z = w + δ := by
    simp [w, δ]; ring
  rw [hsum]
  have hnormδ : ‖δ‖ ≤ b.radSum / (2 * dist) := by
    have hlog := b.norm_lowerLog_sub_le hoff hdpos hdle hz
    rw [show δ = ((1 : ℂ) / 2) * (lowerLog z - lowerLog b.center) from rfl, norm_mul]
    have hhalf : ‖(1 : ℂ) / 2‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hmul : (1 / 2 : ℝ) * ‖lowerLog z - lowerLog b.center‖ ≤ (1 / 2 : ℝ) * (b.radSum / dist) :=
      mul_le_mul_of_nonneg_left hlog (by norm_num)
    linarith [show (1 / 2 : ℝ) * (b.radSum / dist) = b.radSum / (2 * dist) by ring]
  have hle_rad : b.radSum / (2 * dist) ≤ b.radSum / dist := by
    have hnn : 0 ≤ b.radSum / dist := div_nonneg b.radSum_nonneg hdpos.le
    have : b.radSum / (2 * dist) = (b.radSum / dist) / 2 := by ring
    linarith
  have h1 := norm_exp_sub_exp_le_stretchFactor (c := w) (δ := δ) (le_trans hnormδ hle_rad)
  have hwre : Real.exp w.re = Real.sqrt ‖b.center‖ := by
    have hnot : ¬ isNegReal b.center := b.not_isNegReal_of_offCut hoff hcb
    have hne : b.center ≠ 0 := b.ne_zero_of_offCut hoff hcb
    have hnorm_pos : 0 < ‖b.center‖ := norm_pos_iff.mpr hne
    have hre_eq : w.re = Real.log ‖b.center‖ / 2 := by
      simp [w, lowerLog_eq_log_of_not_isNegReal hnot, Complex.log_re, div_eq_mul_inv, mul_comm]
    rw [hre_eq, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnorm_pos]
    congr 1
    ring
  rwa [hwre] at h1

/-- End-to-end ball soundness for principal complex `sqrt` (`z ^ (1/2)`) off the branch cut
    with directed rounding on both components. -/
theorem CBall.sqrt_offCut_sound {b : CBall} (hoff : b.OffCut)
    {dist : ℝ} (hdpos : 0 < dist) (hdle : dist ≤ b.distZero)
    {z : ℂ} (hz : b.Contains z)
    {vre erre rre vim erim rim : ℝ}
    (hre_err : |vre - (b.center ^ ((1 : ℂ) / 2)).re| ≤ erre)
    (him_err : |vim - (b.center ^ ((1 : ℂ) / 2)).im| ≤ erim)
    (hre_r : Real.sqrt ‖b.center‖ * expStretchFactor (b.radSum / dist) + erre ≤ rre)
    (him_r : Real.sqrt ‖b.center‖ * expStretchFactor (b.radSum / dist) + erim ≤ rim) :
    let hsp : 0 ≤ expStretchFactor (b.radSum / dist) :=
      expStretchFactor_nonneg (div_nonneg b.radSum_nonneg hdpos.le)
    let hrre : 0 ≤ rre :=
      le_trans (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hsp)
        (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim :=
      le_trans (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hsp)
        (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (z ^ ((1 : ℂ) / 2)) := by
  have hnorm := b.norm_sqrt_sub_center_le hoff hdpos hdle hz
  constructor
  · refine RBall.ofRounded (vExact := (b.center ^ ((1 : ℂ) / 2)).re)
      (rExact := Real.sqrt ‖b.center‖ * expStretchFactor (b.radSum / dist)) ?_ hre_err hre_r
    have : |(z ^ ((1 : ℂ) / 2)).re - (b.center ^ ((1 : ℂ) / 2)).re| =
        |(z ^ ((1 : ℂ) / 2) - b.center ^ ((1 : ℂ) / 2)).re| := rfl
    rw [this]
    exact le_trans (Complex.abs_re_le_norm _) hnorm
  · refine RBall.ofRounded (vExact := (b.center ^ ((1 : ℂ) / 2)).im)
      (rExact := Real.sqrt ‖b.center‖ * expStretchFactor (b.radSum / dist)) ?_ him_err him_r
    have : |(z ^ ((1 : ℂ) / 2)).im - (b.center ^ ((1 : ℂ) / 2)).im| =
        |(z ^ ((1 : ℂ) / 2) - b.center ^ ((1 : ℂ) / 2)).im| := rfl
    rw [this]
    exact le_trans (Complex.abs_im_le_norm _) hnorm

/-! ### Fixed-point rounding, truncation, and right-shift error (`ball-elem.ts:20-21, 51, 153`) -/

/-- Integer truncation toward zero (`Math.trunc` / `toFixed` in `ball-elem.ts:51`). -/
noncomputable def truncInt (x : ℝ) : ℤ :=
  if 0 ≤ x then ⌊x⌋ else ⌈x⌉

theorem abs_truncInt_sub_lt_one (x : ℝ) : |(truncInt x : ℝ) - x| < 1 := by
  unfold truncInt
  split_ifs with h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    linarith [Int.lt_floor_add_one x]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Int.le_ceil x))]
    linarith [Int.ceil_lt_add_one x]

theorem abs_truncInt_le_abs (x : ℝ) : |(truncInt x : ℝ)| ≤ |x| := by
  unfold truncInt
  split_ifs with h
  · have hfl_nonneg : (0 : ℝ) ≤ (⌊x⌋ : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr h
    rw [abs_of_nonneg hfl_nonneg, abs_of_nonneg h]
    exact Int.floor_le x
  · push_neg at h
    have hcl_nonpos : (⌈x⌉ : ℝ) ≤ 0 := by
      exact_mod_cast Int.ceil_le.mpr (by exact_mod_cast h.le)
    rw [abs_of_nonpos hcl_nonpos, abs_of_neg h]
    linarith [Int.le_ceil x]

/-- Binary fixed-point floor at width `W`: `⌊x · 2^W⌋`. -/
noncomputable def fixedFloor (W : ℕ) (x : ℝ) : ℤ :=
  ⌊x * (2 : ℝ) ^ W⌋

/-- Binary fixed-point truncation toward zero at width `W`: `trunc(x · 2^W)`. -/
noncomputable def fixedTrunc (W : ℕ) (x : ℝ) : ℤ :=
  truncInt (x * (2 : ℝ) ^ W)

theorem fixedFloor_err_nonneg (W : ℕ) (x : ℝ) :
    0 ≤ x - (fixedFloor W x : ℝ) / (2 : ℝ) ^ W := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ W := by positivity
  have hle : (fixedFloor W x : ℝ) ≤ x * (2 : ℝ) ^ W := Int.floor_le _
  have hdiv : (fixedFloor W x : ℝ) / (2 : ℝ) ^ W ≤ x := (div_le_iff₀ h2).mpr hle
  linarith

theorem fixedFloor_err_lt (W : ℕ) (x : ℝ) :
    |(fixedFloor W x : ℝ) / (2 : ℝ) ^ W - x| < (2 : ℝ) ^ (-(W : ℤ)) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ W := by positivity
  have hsub : (fixedFloor W x : ℝ) / (2 : ℝ) ^ W - x =
      ((fixedFloor W x : ℝ) - x * (2 : ℝ) ^ W) / (2 : ℝ) ^ W := by
    field_simp [h2.ne']
  rw [hsub, abs_div, abs_of_pos h2, zpow_neg, zpow_natCast, inv_eq_one_div]
  have hlt : |(fixedFloor W x : ℝ) - x * (2 : ℝ) ^ W| < 1 := by
    unfold fixedFloor
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one (x * (2 : ℝ) ^ W)]
  exact div_lt_div_of_pos_right hlt h2

theorem fixedFloor_err_le (W : ℕ) (x : ℝ) :
    |(fixedFloor W x : ℝ) / (2 : ℝ) ^ W - x| ≤ (2 : ℝ) ^ (-(W : ℤ)) :=
  (fixedFloor_err_lt W x).le

/-- Fixed-point truncation error (`ball-elem.ts:50-51`):
    `|trunc(x · 2^W) / 2^W - x| < 2^(-W)`. -/
theorem fixedTrunc_err_lt (W : ℕ) (x : ℝ) :
    |(fixedTrunc W x : ℝ) / (2 : ℝ) ^ W - x| < (2 : ℝ) ^ (-(W : ℤ)) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ W := by positivity
  have hsub : (fixedTrunc W x : ℝ) / (2 : ℝ) ^ W - x =
      ((fixedTrunc W x : ℝ) - x * (2 : ℝ) ^ W) / (2 : ℝ) ^ W := by
    field_simp [h2.ne']
  rw [hsub, abs_div, abs_of_pos h2, zpow_neg, zpow_natCast, inv_eq_one_div]
  exact div_lt_div_of_pos_right (abs_truncInt_sub_lt_one (x * (2 : ℝ) ^ W)) h2

theorem fixedTrunc_err_le (W : ℕ) (x : ℝ) :
    |(fixedTrunc W x : ℝ) / (2 : ℝ) ^ W - x| ≤ (2 : ℝ) ^ (-(W : ℤ)) :=
  (fixedTrunc_err_lt W x).le

/-- Helper: Euclidean/floor division `v / d` on `ℤ` for `d > 0` equals `⌊(v : ℝ) / (d : ℝ)⌋`. -/
theorem int_ediv_eq_floor {v d : ℤ} (hd : 0 < d) :
    v / d = ⌊(v : ℝ) / (d : ℝ)⌋ := by
  symm
  rw [Int.floor_eq_iff]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hmod_ge : 0 ≤ v % d := Int.emod_nonneg v hd.ne'
  have hmod_lt : v % d < d := Int.emod_lt_of_pos v hd
  have hdiv_eq : d * (v / d) + v % d = v := Int.mul_ediv_add_emod v d
  have hcast : (d : ℝ) * ((v / d : ℤ) : ℝ) + ((v % d : ℤ) : ℝ) = (v : ℝ) := by
    exact_mod_cast hdiv_eq
  have hmod_ge' : (0 : ℝ) ≤ ((v % d : ℤ) : ℝ) := by exact_mod_cast hmod_ge
  have hmod_lt' : ((v % d : ℤ) : ℝ) < (d : ℝ) := by exact_mod_cast hmod_lt
  constructor
  · rw [le_div_iff₀ hd_pos]; linarith
  · rw [div_lt_iff₀ hd_pos]; linarith

/-- Fixed-point arithmetic right shift error (`narrow` in `ball-elem.ts:153`, `r >> s` in `:192`):
    shifting a `Wc`-bit fixed integer right by `Wc - W` bits (`Int.ediv` by `2^(Wc - W)`)
    introduces less than one unit `2^(-W)` of error. -/
theorem fixedShift_err_lt {Wc W : ℕ} (hW : W ≤ Wc) (v : ℤ) :
    |((v / (2 : ℤ) ^ (Wc - W) : ℤ) : ℝ) / (2 : ℝ) ^ W - (v : ℝ) / (2 : ℝ) ^ Wc| <
      (2 : ℝ) ^ (-(W : ℤ)) := by
  have hd : (0 : ℤ) < (2 : ℤ) ^ (Wc - W) := by positivity
  have hfl : v / (2 : ℤ) ^ (Wc - W) = fixedFloor W ((v : ℝ) / (2 : ℝ) ^ Wc) := by
    rw [int_ediv_eq_floor hd]
    unfold fixedFloor
    congr 1
    have hpow : (2 : ℝ) ^ Wc = (2 : ℝ) ^ (Wc - W) * (2 : ℝ) ^ W := by
      rw [← pow_add, Nat.sub_add_cancel hW]
    have h2W : (0 : ℝ) < (2 : ℝ) ^ W := by positivity
    have h2d : (0 : ℝ) < (2 : ℝ) ^ (Wc - W) := by positivity
    rw [hpow]
    push_cast
    field_simp [h2W.ne', h2d.ne']
  rw [hfl]
  exact fixedFloor_err_lt W ((v : ℝ) / (2 : ℝ) ^ Wc)

theorem fixedShift_err_le {Wc W : ℕ} (hW : W ≤ Wc) (v : ℤ) :
    |((v / (2 : ℤ) ^ (Wc - W) : ℤ) : ℝ) / (2 : ℝ) ^ W - (v : ℝ) / (2 : ℝ) ^ Wc| ≤
      (2 : ℝ) ^ (-(W : ℤ)) :=
  (fixedShift_err_lt hW v).le

/-- Fixed-point multiplication shift `(a * b) >> W` (`ball-elem.ts:21, 196, 201`)
    is within `< 2^(-W)` of the exact product `(a / 2^W) * (b / 2^W)`. -/
theorem fixedMulShift_err_lt (W : ℕ) (a b : ℤ) :
    |(((a * b) / (2 : ℤ) ^ W : ℤ) : ℝ) / (2 : ℝ) ^ W -
      ((a : ℝ) / (2 : ℝ) ^ W) * ((b : ℝ) / (2 : ℝ) ^ W)| < (2 : ℝ) ^ (-(W : ℤ)) := by
  have h := fixedShift_err_lt (Wc := W + W) (W := W) (Nat.le_add_right W W) (a * b)
  rw [Nat.add_sub_cancel_left] at h
  have hmul : ((a * b : ℤ) : ℝ) / (2 : ℝ) ^ (W + W) =
      ((a : ℝ) / (2 : ℝ) ^ W) * ((b : ℝ) / (2 : ℝ) ^ W) := by
    rw [pow_add, Int.cast_mul, mul_div_mul_comm]
  rwa [hmul] at h

/-- Fixed-point division `(a * 2^W) / b` for `b > 0` (`ball-elem.ts:21, 107, 244, 391`)
    is within `< 2^(-W)` of the exact quotient `a / b`. -/
theorem fixedDiv_err_lt (W : ℕ) (a : ℤ) {b : ℤ} (hb : 0 < b) :
    |(((a * (2 : ℤ) ^ W) / b : ℤ) : ℝ) / (2 : ℝ) ^ W - (a : ℝ) / (b : ℝ)| <
      (2 : ℝ) ^ (-(W : ℤ)) := by
  have hfl : (a * (2 : ℤ) ^ W) / b = fixedFloor W ((a : ℝ) / (b : ℝ)) := by
    rw [int_ediv_eq_floor hb]
    unfold fixedFloor
    congr 1
    push_cast
    ring
  rw [hfl]
  exact fixedFloor_err_lt W ((a : ℝ) / (b : ℝ))

/-! ### `isqrt` correctness (`ball-elem.ts:79-94`) -/

/-- Uniqueness characterization of integer square root:
    `r^2 ≤ n < (r + 1)^2` implies `r = Nat.sqrt n`. -/
theorem eq_nat_sqrt_of_sq_le_lt {n r : ℕ} (hle : r ^ 2 ≤ n) (hlt : n < (r + 1) ^ 2) :
    r = Nat.sqrt n := by
  have h1 : r ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hle)
  have h2 : Nat.sqrt n < r + 1 := Nat.sqrt_lt.mpr (by simpa [sq] using hlt)
  omega

theorem isqrt_iff_sq_le_lt (n r : ℕ) :
    r = Nat.sqrt n ↔ r ^ 2 ≤ n ∧ n < (r + 1) ^ 2 := by
  constructor
  · rintro rfl
    exact ⟨by simpa [sq] using Nat.sqrt_le n, by simpa [sq] using Nat.lt_succ_sqrt n⟩
  · rintro ⟨hle, hlt⟩
    exact eq_nat_sqrt_of_sq_le_lt hle hlt

/-- One Newton iteration `y = (x + n / x) >> 1` (`ball-elem.ts:90`). -/
def newtonStep (n x : ℕ) : ℕ :=
  (x + n / x) / 2

/-- For every `x > 0`, one Newton step never drops below `Nat.sqrt n`
    (integer AM-GM invariant). -/
theorem nat_sqrt_le_newtonStep {n x : ℕ} (hx : 0 < x) :
    Nat.sqrt n ≤ newtonStep n x := by
  unfold newtonStep
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  set s := Nat.sqrt n
  have hs2 : s * s ≤ n := Nat.sqrt_le n
  change s * 2 ≤ x + n / x
  by_cases h : 2 * s ≤ x
  · exact le_trans (by omega : s * 2 ≤ x) (Nat.le_add_right x (n / x))
  · have hxd : x * (2 * s - x) ≤ n := by
      have hsq : x * (2 * s - x) ≤ s * s := by
        zify [show x ≤ 2 * s by omega]
        nlinarith [sq_nonneg ((s : ℤ) - (x : ℤ))]
      exact le_trans hsq hs2
    have hdiv : 2 * s - x ≤ n / x := (Nat.le_div_iff_mul_le hx).mpr (by simpa [mul_comm] using hxd)
    omega

/-- While `x > Nat.sqrt n`, the Newton step strictly decreases `x`. -/
theorem newtonStep_lt_of_sqrt_lt {n x : ℕ} (hgt : Nat.sqrt n < x) :
    newtonStep n x < x := by
  unfold newtonStep
  have hx : 0 < x := by omega
  have hlt_sq : n < x * x := Nat.sqrt_lt.mp hgt
  have hdiv_lt : n / x < x := (Nat.div_lt_iff_lt_mul hx).mpr hlt_sq
  omega

/-- Newton stopping condition (`if (y >= x) return x`, `ball-elem.ts:91`):
    if `0 < x`, `Nat.sqrt n ≤ x`, and `x ≤ newtonStep n x`, then `x = Nat.sqrt n`. -/
theorem eq_nat_sqrt_of_newton_stop {n x : ℕ}
    (hx : 0 < x) (hge : Nat.sqrt n ≤ x) (hstop : x ≤ newtonStep n x) :
    x = Nat.sqrt n := by
  apply eq_nat_sqrt_of_sq_le_lt
  · have h2x : 2 * x ≤ x + n / x := by
      have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hstop
      omega
    have hx_le_div : x ≤ n / x := by omega
    have := (Nat.le_div_iff_mul_le hx).mp hx_le_div
    simpa [sq] using this
  · have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hmono : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ (x + 1) * (x + 1) :=
      Nat.mul_le_mul (Nat.add_le_add_right hge 1) (Nat.add_le_add_right hge 1)
    simpa [sq] using lt_of_lt_of_le hlt hmono

/-- Terminating Newton loop matching `ball-elem.ts:89-93`. -/
def newtonSqrtAux (n x : ℕ) : ℕ :=
  let y := newtonStep n x
  if y < x then newtonSqrtAux n y else x
termination_by x

/-- Full soundness of the Newton loop from any positive upper start `Nat.sqrt n ≤ x`. -/
theorem newtonSqrtAux_eq_sqrt (n : ℕ) :
    ∀ x : ℕ, 0 < x → Nat.sqrt n ≤ x → newtonSqrtAux n x = Nat.sqrt n := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx hge
    rw [newtonSqrtAux]
    split_ifs with hlt
    · have hy_ge : Nat.sqrt n ≤ newtonStep n x := nat_sqrt_le_newtonStep hx
      by_cases hy0 : 0 < newtonStep n x
      · exact ih (newtonStep n x) hlt hy0 hy_ge
      · have hyz : newtonStep n x = 0 := by omega
        have hsz : Nat.sqrt n = 0 := by omega
        rw [hyz, hsz]
        rw [newtonSqrtAux]
        simp [newtonStep]
    · exact eq_nat_sqrt_of_newton_stop hx hge (Nat.le_of_not_lt hlt)

/-- Fixed-point square root error (`y = isqrt(y << W)` in `fastLn`, `ball-elem.ts:243`):
    `0 ≤ √(y / 2^W) - Nat.sqrt(y · 2^W) / 2^W < 2^(-W)`. -/
theorem fixedSqrt_err_bounds (W y : ℕ) :
    0 ≤ Real.sqrt ((y : ℝ) / (2 : ℝ) ^ W) - (Nat.sqrt (y * 2 ^ W) : ℝ) / (2 : ℝ) ^ W ∧
    Real.sqrt ((y : ℝ) / (2 : ℝ) ^ W) - (Nat.sqrt (y * 2 ^ W) : ℝ) / (2 : ℝ) ^ W <
      (2 : ℝ) ^ (-(W : ℤ)) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ W := by positivity
  set r := Nat.sqrt (y * 2 ^ W)
  have hle_nat : r * r ≤ y * 2 ^ W := Nat.sqrt_le (y * 2 ^ W)
  have hlt_nat : y * 2 ^ W < (r + 1) * (r + 1) := Nat.lt_succ_sqrt (y * 2 ^ W)
  have hle_real : ((r : ℝ)) ^ 2 ≤ (y : ℝ) * (2 : ℝ) ^ W := by
    have : (r : ℝ) * (r : ℝ) ≤ (y : ℝ) * (2 : ℝ) ^ W := by exact_mod_cast hle_nat
    simpa [sq] using this
  have hlt_real : (y : ℝ) * (2 : ℝ) ^ W < ((r : ℝ) + 1) ^ 2 := by
    have : (y : ℝ) * (2 : ℝ) ^ W < ((r : ℝ) + 1) * ((r : ℝ) + 1) := by exact_mod_cast hlt_nat
    simpa [sq] using this
  have hsq_eq : Real.sqrt ((y : ℝ) / (2 : ℝ) ^ W) * (2 : ℝ) ^ W =
      Real.sqrt ((y : ℝ) * (2 : ℝ) ^ W) := by
    have hnn : (0 : ℝ) ≤ (y : ℝ) / (2 : ℝ) ^ W := by positivity
    conv_lhs => arg 2; rw [← Real.sqrt_sq h2.le]
    rw [← Real.sqrt_mul hnn]
    congr 1
    field_simp [h2.ne']
  have hr_le : (r : ℝ) ≤ Real.sqrt ((y : ℝ) * (2 : ℝ) ^ W) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg r)]
    exact Real.sqrt_le_sqrt hle_real
  have hlt_r1 : Real.sqrt ((y : ℝ) * (2 : ℝ) ^ W) < (r : ℝ) + 1 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1)]
    exact Real.sqrt_lt_sqrt (by positivity) hlt_real
  constructor
  · have : (r : ℝ) / (2 : ℝ) ^ W ≤ Real.sqrt ((y : ℝ) / (2 : ℝ) ^ W) := by
      rw [div_le_iff₀ h2, hsq_eq]; exact hr_le
    linarith
  · have : Real.sqrt ((y : ℝ) / (2 : ℝ) ^ W) < ((r : ℝ) + 1) / (2 : ℝ) ^ W := by
      rw [lt_div_iff₀ h2, hsq_eq]; exact hlt_r1
    rw [zpow_neg, zpow_natCast, inv_eq_one_div]
    have hsplit : ((r : ℝ) + 1) / (2 : ℝ) ^ W = (r : ℝ) / (2 : ℝ) ^ W + 1 / (2 : ℝ) ^ W := by ring
    linarith

/-! ### Alternating series remainder bound -/

/-- Every partial sum of a nonnegative antitone alternating series lies in `[0, b 0]`. -/
theorem alternating_partial_sum_bounds {b : ℕ → ℝ}
    (hanti : Antitone b) (hnn : ∀ k, 0 ≤ b k) (m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * b k ∧
    ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * b k ≤ b 0 := by
  have hpair : ∀ k : ℕ,
      0 ≤ ∑ i ∈ Finset.range (2 * k), (-1 : ℝ) ^ i * b i ∧
      ∑ i ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ i * b i ≤ b 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      constructor
      · have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
        have heven : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
        have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]
        rw [heven, hodd]
        have hdec : b (2 * k + 1) ≤ b (2 * k) := hanti (by omega)
        linarith [ih.1]
      · have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
        rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
        have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]
        have heven : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
          simp [pow_mul]
        rw [hodd, heven]
        have hdec : b (2 * k + 1 + 1) ≤ b (2 * k + 1) := hanti (by omega)
        linarith [ih.2]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega]
    constructor
    · exact (hpair k).1
    · have h1 := (hpair k).2
      rw [Finset.sum_range_succ] at h1
      have heven : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
      rw [heven] at h1
      linarith [hnn (2 * k)]
  · constructor
    · rw [Finset.sum_range_succ]
      have heven : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
      rw [heven]
      linarith [(hpair k).1, hnn (2 * k)]
    · exact (hpair k).2

/-- Leibniz alternating series remainder theorem: if `a : ℕ → ℝ` is antitone and
    nonnegative, and `∑ (-1)^k a_k` has sum `S`, then the truncation error after
    `N` terms is bounded by the first omitted term `a N`. -/
theorem alternating_series_tail_le {a : ℕ → ℝ} {S : ℝ}
    (hanti : Antitone a) (hnn : ∀ k, 0 ≤ a k)
    (hsum : HasSum (fun k => (-1 : ℝ) ^ k * a k) S) (N : ℕ) :
    |S - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k| ≤ a N := by
  let p : ℕ → ℝ := fun m => ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * a k
  have htend : Filter.Tendsto (fun m => |p (m + N) - p N|) Filter.atTop (nhds |S - p N|) := by
    have h1 : Filter.Tendsto (fun m => p (m + N)) Filter.atTop (nhds S) :=
      hsum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat N)
    exact (h1.sub_const (p N)).abs
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun m => ?_)
  have hdiff : p (m + N) - p N =
      (-1 : ℝ) ^ N * ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * a (N + i) := by
    dsimp only [p]
    rw [add_comm m N, Finset.sum_range_add, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add, mul_assoc]
  rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hb_anti : Antitone (fun i => a (N + i)) := fun i j hij => hanti (Nat.add_le_add_left hij N)
  have hb_nn : ∀ i, 0 ≤ a (N + i) := fun i => hnn (N + i)
  have hbd := alternating_partial_sum_bounds hb_anti hb_nn m
  rw [abs_of_nonneg hbd.1]
  simpa using hbd.2

/-! ### `atanInv` / `Real.arctan` Taylor tail and Machin's formula (`ball-elem.ts:116-144`) -/

/-- Exact derivative identity for the `arctan` Taylor remainder. -/
private theorem hasDerivAt_arctan_rem (N : ℕ) (t : ℝ) :
    HasDerivAt
      (fun u => Real.arctan u - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * u ^ (2 * k + 1) / (2 * k + 1))
      ((-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2)) t := by
  have hsum : HasDerivAt
      (fun u => ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * u ^ (2 * k + 1) / (2 * k + 1))
      (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k)) t := by
    have hterm : ∀ k ∈ Finset.range N,
        HasDerivAt (fun u : ℝ => (-1 : ℝ) ^ k * u ^ (2 * k + 1) / (2 * k + 1))
          ((-1 : ℝ) ^ k * t ^ (2 * k)) t := by
      intro k _
      have hpow : HasDerivAt (fun u : ℝ => u ^ (2 * k + 1))
          (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) t := by
        simpa using hasDerivAt_pow (2 * k + 1) t
      have hscaled := (hpow.const_mul ((-1 : ℝ) ^ k)).div_const ((2 * k + 1 : ℝ))
      convert hscaled using 1
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
    simpa using HasDerivAt.fun_sum hterm
  have hgeom : (1 + t ^ 2) * ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) =
      1 - (-1 : ℝ) ^ N * t ^ (2 * N) := by
    have h1 : ∀ k : ℕ, (-1 : ℝ) ^ k * t ^ (2 * k) = (-(t ^ 2)) ^ k := by
      intro k
      rw [pow_mul, ← mul_pow, neg_one_mul]
    simp_rw [h1]
    have h := geom_sum_mul (-(t ^ 2)) N
    have hneg : (-(t ^ 2) - 1) = -(1 + t ^ 2) := by ring
    linarith
  have hden : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have hsub : 1 / (1 + t ^ 2) - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) =
      (-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2) := by
    field_simp [hden]
    linarith
  convert (Real.hasDerivAt_arctan t).sub hsum using 1
  exact hsub.symm

/-- Unconditional Taylor remainder bound for `Real.arctan` (`ball-elem.ts:116-129, 398-402`):
    `|arctan x - ∑_{k < N} (-1)^k x^(2k+1) / (2k+1)| ≤ |x|^(2N+1) / (2N+1)` for all `x : ℝ`. -/
theorem arctan_taylor_tail_le (x : ℝ) (N : ℕ) :
    |Real.arctan x - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1)| ≤
      |x| ^ (2 * N + 1) / (2 * N + 1) := by
  let R : ℝ → ℝ := fun u =>
    Real.arctan u - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * u ^ (2 * k + 1) / (2 * k + 1)
  have hnonneg : ∀ y : ℝ, 0 ≤ y → |R y| ≤ y ^ (2 * N + 1) / (2 * N + 1) := by
    intro y hy
    let B : ℝ → ℝ := fun u => u ^ (2 * N + 1) / (2 * N + 1)
    have hB_deriv : ∀ t : ℝ, HasDerivAt B (t ^ (2 * N)) t := by
      intro t
      have hpow : HasDerivAt (fun u : ℝ => u ^ (2 * N + 1))
          (((2 * N + 1 : ℕ) : ℝ) * t ^ (2 * N)) t := by
        simpa using hasDerivAt_pow (2 * N + 1) t
      convert hpow.div_const ((2 * N + 1 : ℝ)) using 1
      have hne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
    have hmono_pos : MonotoneOn (fun u => B u - R u) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact fun t _ => ((hB_deriv t).fun_sub (hasDerivAt_arctan_rem N t)).continuousAt.continuousWithinAt
      · exact fun t _ => ((hB_deriv t).fun_sub (hasDerivAt_arctan_rem N t)).differentiableAt.differentiableWithinAt
      · intro t _
        rw [((hB_deriv t).fun_sub (hasDerivAt_arctan_rem N t)).deriv]
        have hden : (0 : ℝ) < 1 + t ^ 2 := by positivity
        have hpow_nn : 0 ≤ t ^ (2 * N) := by rw [pow_mul]; positivity
        have hfrac : (-1 : ℝ) ^ N / (1 + t ^ 2) ≤ 1 := by
          rw [div_le_one hden]
          have h1 : (-1 : ℝ) ^ N ≤ 1 := by
            rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · rw [show k + k = 2 * k by omega]; simp [pow_mul]
            · simp [pow_succ, pow_mul]
          linarith [sq_nonneg t]
        have : t ^ (2 * N) - (-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2) =
            t ^ (2 * N) * (1 - (-1 : ℝ) ^ N / (1 + t ^ 2)) := by ring
        rw [this]
        exact mul_nonneg hpow_nn (by linarith)
    have hmono_neg : MonotoneOn (fun u => B u + R u) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact fun t _ => ((hB_deriv t).fun_add (hasDerivAt_arctan_rem N t)).continuousAt.continuousWithinAt
      · exact fun t _ => ((hB_deriv t).fun_add (hasDerivAt_arctan_rem N t)).differentiableAt.differentiableWithinAt
      · intro t _
        rw [((hB_deriv t).fun_add (hasDerivAt_arctan_rem N t)).deriv]
        have hden : (0 : ℝ) < 1 + t ^ 2 := by positivity
        have hpow_nn : 0 ≤ t ^ (2 * N) := by rw [pow_mul]; positivity
        have hfrac : -1 ≤ (-1 : ℝ) ^ N / (1 + t ^ 2) := by
          rw [le_div_iff₀ hden]
          have h1 : -1 ≤ (-1 : ℝ) ^ N := by
            rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · rw [show k + k = 2 * k by omega]; simp [pow_mul]
            · simp [pow_succ, pow_mul]
          linarith [sq_nonneg t]
        have : t ^ (2 * N) + (-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2) =
            t ^ (2 * N) * (1 + (-1 : ℝ) ^ N / (1 + t ^ 2)) := by ring
        rw [this]
        exact mul_nonneg hpow_nn (by linarith)
    have hR0 : R 0 = 0 := by simp [R]
    have hB0 : B 0 = 0 := by simp [B]
    have h1 : B 0 - R 0 ≤ B y - R y := hmono_pos (by simp : (0 : ℝ) ∈ Set.Ici 0) hy hy
    have h2 : B 0 + R 0 ≤ B y + R y := hmono_neg (by simp : (0 : ℝ) ∈ Set.Ici 0) hy hy
    rw [hB0, hR0, sub_zero] at h1
    rw [hB0, hR0, add_zero] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact hnonneg x hx
  · have hodd : R (-x) = -R x := by
      dsimp only [R]
      rw [Real.arctan_neg]
      have hterm : ∀ k ∈ Finset.range N,
          (-1 : ℝ) ^ k * (-x) ^ (2 * k + 1) / (2 * k + 1) =
          -((-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1)) := by
        intro k _
        rw [neg_pow x (2 * k + 1), show (-1 : ℝ) ^ (2 * k + 1) = -1 by simp [pow_succ, pow_mul]]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
      ring
    have h := hnonneg (-x) (by linarith)
    rw [hodd, abs_neg] at h
    simpa [abs_of_nonpos hx] using h

/-- `atanInv(n)` Taylor tail bound (`ball-elem.ts:116-129`):
    for `n ≥ 1`, `|arctan(1/n) - ∑_{k < N} (-1)^k / ((2k+1) n^(2k+1))| ≤ 1 / ((2N+1) n^(2N+1))`. -/
theorem atanInv_tail_le {n : ℕ} (hn : 0 < n) (N : ℕ) :
    |Real.arctan (1 / (n : ℝ)) -
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k + 1))| ≤
      1 / ((2 * N + 1 : ℝ) * (n : ℝ) ^ (2 * N + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h := arctan_taylor_tail_le (1 / (n : ℝ)) N
  have hsum :
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (1 / (n : ℝ)) ^ (2 * k + 1) / (2 * k + 1) =
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k + 1)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_div_pow, mul_one_div, div_div, mul_comm ((n : ℝ) ^ (2 * k + 1))]
  rw [hsum, abs_of_pos (one_div_pos.mpr hn_pos), one_div_pow] at h
  simpa [div_div, mul_comm] using h

/-- Machin's identity (`ball-elem.ts:143`): `π = 16 · arctan(1/5) - 4 · arctan(1/239)`. -/
theorem machin_pi :
    Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
  have h1_lt : Real.arctan (1 / 5) < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono (by norm_num)
  have h1_pos : 0 < Real.arctan (1 / 5) := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono (by norm_num)
  have h2_pos : 0 < Real.arctan (1 / 239) := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono (by norm_num)
  have h2_lt : Real.arctan (1 / 239) < Real.arctan (1 / 5) :=
    Real.arctan_strictMono (by norm_num)
  -- `2 * arctan(1/5) = arctan(5/12)`
  have htan2 : Real.arctan (1 / 5) + Real.arctan (1 / 5) = Real.arctan (5 / 12) := by
    rw [Real.arctan_add (by norm_num : (1 / 5 : ℝ) * (1 / 5) < 1)]
    congr 1; norm_num
  -- `4 * arctan(1/5) = arctan(120/119)`
  have htan4 : Real.arctan (5 / 12) + Real.arctan (5 / 12) = Real.arctan (120 / 119) := by
    rw [Real.arctan_add (by norm_num : (5 / 12 : ℝ) * (5 / 12) < 1)]
    congr 1; norm_num
  -- `arctan(120/119) - arctan(1/239) = arctan 1 = π / 4`
  have hdiff : Real.arctan (120 / 119) + Real.arctan (-(1 / 239)) = Real.arctan 1 := by
    rw [Real.arctan_add (by norm_num : (120 / 119 : ℝ) * -(1 / 239) < 1)]
    congr 1; norm_num
  rw [Real.arctan_neg, Real.arctan_one] at hdiff
  linarith

/-! ### `atanhInv` / `atanh` geometric tail and `ln 2`, `ln 10` (`ball-elem.ts:100-143, 244-252`) -/

/-- Exact derivative identity for the `atanh` Taylor remainder on `(-1, 1)`. -/
private theorem hasDerivAt_atanh_rem (N : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt
      (fun u => (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) -
        ∑ k ∈ Finset.range N, u ^ (2 * k + 1) / (2 * k + 1))
      (t ^ (2 * N) / (1 - t ^ 2)) t := by
  have hlt := abs_lt.mp ht
  have hp1 : (0 : ℝ) < 1 + t := by linarith
  have hm1 : (0 : ℝ) < 1 - t := by linarith
  have hlog : HasDerivAt (fun u => (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)))
      (1 / (1 - t ^ 2)) t := by
    have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have hq : HasDerivAt (fun u : ℝ => (1 + u) / (1 - u))
        ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t := h1.div h2 hm1.ne'
    have hq_pos : (1 + t) / (1 - t) ≠ 0 := (div_pos hp1 hm1).ne'
    have hcomp := (hq.log hq_pos).const_mul (1 / 2 : ℝ)
    convert hcomp using 1
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [hp1.ne', hm1.ne', h1mt2]
    ring
  have hsum : HasDerivAt
      (fun u : ℝ => ∑ k ∈ Finset.range N, u ^ (2 * k + 1) / (2 * k + 1))
      (∑ k ∈ Finset.range N, t ^ (2 * k)) t := by
    have hterm : ∀ k ∈ Finset.range N,
        HasDerivAt (fun u : ℝ => u ^ (2 * k + 1) / (2 * k + 1)) (t ^ (2 * k)) t := by
      intro k _
      have hpow : HasDerivAt (fun u : ℝ => u ^ (2 * k + 1))
          (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) t := by
        simpa using hasDerivAt_pow (2 * k + 1) t
      convert hpow.div_const ((2 * k + 1 : ℝ)) using 1
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
    simpa using HasDerivAt.fun_sum hterm
  have hgeom : (1 - t ^ 2) * ∑ k ∈ Finset.range N, t ^ (2 * k) = 1 - t ^ (2 * N) := by
    have h1 : ∀ k : ℕ, t ^ (2 * k) = (t ^ 2) ^ k := fun k => pow_mul t 2 k
    simp_rw [h1]
    have h := geom_sum_mul (t ^ 2) N
    linarith
  have hden : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hsub : 1 / (1 - t ^ 2) - ∑ k ∈ Finset.range N, t ^ (2 * k) = t ^ (2 * N) / (1 - t ^ 2) := by
    field_simp [hden]
    linarith
  convert hlog.sub hsum using 1
  exact hsub.symm

/-- Geometric tail bound for `atanh u = (1/2) log ((1 + u) / (1 - u))` on `|u| < 1`:
    `|atanh u - ∑_{k < N} u^(2k+1) / (2k+1)| ≤ |u|^(2N+1) / ((2N+1) (1 - u^2))`. -/
theorem atanh_taylor_tail_le {u : ℝ} (hu : |u| < 1) (N : ℕ) :
    |(1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) -
      ∑ k ∈ Finset.range N, u ^ (2 * k + 1) / (2 * k + 1)| ≤
      |u| ^ (2 * N + 1) / ((2 * N + 1) * (1 - u ^ 2)) := by
  let R : ℝ → ℝ := fun x =>
    (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) -
      ∑ k ∈ Finset.range N, x ^ (2 * k + 1) / (2 * k + 1)
  have hnonneg : ∀ y : ℝ, 0 ≤ y → y < 1 →
      0 ≤ R y ∧ R y ≤ y ^ (2 * N + 1) / ((2 * N + 1) * (1 - y ^ 2)) := by
    intro y hy0 hy1
    have hden_y : 0 < 1 - y ^ 2 := by nlinarith
    have hR_deriv : ∀ t ∈ Set.Icc (0 : ℝ) y,
        HasDerivAt R (t ^ (2 * N) / (1 - t ^ 2)) t := by
      intro t ht
      refine hasDerivAt_atanh_rem N ?_
      rw [abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 hy1
    let B : ℝ → ℝ := fun x => x ^ (2 * N + 1) / ((2 * N + 1) * (1 - y ^ 2))
    have hB_deriv : ∀ t : ℝ, HasDerivAt B (t ^ (2 * N) / (1 - y ^ 2)) t := by
      intro t
      have hpow : HasDerivAt (fun x : ℝ => x ^ (2 * N + 1))
          (((2 * N + 1 : ℕ) : ℝ) * t ^ (2 * N)) t := by
        simpa using hasDerivAt_pow (2 * N + 1) t
      convert hpow.div_const ((2 * N + 1 : ℝ) * (1 - y ^ 2)) using 1
      have hne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hne, hden_y.ne']
    have hmono_R : MonotoneOn R (Set.Icc 0 y) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) ?_ ?_ ?_
      · exact fun t ht => (hR_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hR_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hR_deriv t ht').deriv]
        have hden_t : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2, hy1]
        have hpow_nn : 0 ≤ t ^ (2 * N) := by rw [pow_mul]; positivity
        exact div_nonneg hpow_nn hden_t.le
    have hmono_BR : MonotoneOn (fun x => B x - R x) (Set.Icc 0 y) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) ?_ ?_ ?_
      · exact fun t ht => ((hB_deriv t).fun_sub (hR_deriv t ht)).continuousAt.continuousWithinAt
      · exact fun t ht =>
          ((hB_deriv t).fun_sub (hR_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [((hB_deriv t).fun_sub (hR_deriv t ht')).deriv]
        have hden_t : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2, hy1]
        have hden_le : 1 - y ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
        have hpow_nn : 0 ≤ t ^ (2 * N) := by rw [pow_mul]; positivity
        have hdiv_le : t ^ (2 * N) / (1 - t ^ 2) ≤ t ^ (2 * N) / (1 - y ^ 2) :=
          div_le_div_of_nonneg_left hpow_nn hden_y hden_le
        linarith
    have hR0 : R 0 = 0 := by simp [R]
    have hB0 : B 0 = 0 := by simp [B]
    have h1 := hmono_R ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
    have h2 : B 0 - R 0 ≤ B y - R y := hmono_BR ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
    rw [hR0] at h1
    rw [hB0, hR0, sub_zero] at h2
    exact ⟨h1, by linarith⟩
  rcases le_total 0 u with hu0 | hu0
  · have hu1 : u < 1 := by rwa [abs_of_nonneg hu0] at hu
    have h := hnonneg u hu0 hu1
    rw [abs_of_nonneg h.1, abs_of_nonneg hu0]
    exact h.2
  · have hu1 : -u < 1 := by rwa [abs_of_nonpos hu0] at hu
    have h := hnonneg (-u) (by linarith) hu1
    have hodd : R (-u) = -R u := by
      dsimp only [R]
      have hdiv : (1 + -u) / (1 - -u) = ((1 + u) / (1 - u))⁻¹ := by
        have h1 : 1 + u ≠ 0 := by linarith
        have h2 : 1 - u ≠ 0 := by linarith
        field_simp [h1, h2]
        ring
      rw [hdiv, Real.log_inv]
      have hterm : ∀ k ∈ Finset.range N,
          (-u) ^ (2 * k + 1) / (2 * k + 1) = -(u ^ (2 * k + 1) / (2 * k + 1)) := by
        intro k _
        rw [neg_pow u (2 * k + 1), show (-1 : ℝ) ^ (2 * k + 1) = -1 by simp [pow_succ, pow_mul]]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
      ring
    have hneg_abs : |R u| = R (-u) := by
      rw [← abs_neg, ← hodd, abs_of_nonneg h.1]
    rw [hneg_abs, abs_of_nonpos hu0]
    simpa [neg_sq] using h.2

/-- Specialized `atanh` geometric tail bound on `|u| ≤ 1/2`:
    `|atanh u - ∑_{k < N} u^(2k+1) / (2k+1)| ≤ (4 / 3) * |u|^(2N+1) / (2N+1)`. -/
theorem atanh_taylor_tail_le_of_half {u : ℝ} (hu : |u| ≤ 1 / 2) (N : ℕ) :
    |(1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) -
      ∑ k ∈ Finset.range N, u ^ (2 * k + 1) / (2 * k + 1)| ≤
      (4 / 3 : ℝ) * |u| ^ (2 * N + 1) / (2 * N + 1) := by
  have hu_lt : |u| < 1 := lt_of_le_of_lt hu (by norm_num)
  have h1 := atanh_taylor_tail_le hu_lt N
  have hu2 : u ^ 2 ≤ 1 / 4 := by
    have hbounds := abs_le.mp hu
    nlinarith
  have hden : (3 / 4 : ℝ) ≤ 1 - u ^ 2 := by linarith
  have hpos_den : (0 : ℝ) < (2 * N + 1 : ℝ) * (3 / 4) := by positivity
  have hle_den : (2 * N + 1 : ℝ) * (3 / 4) ≤ (2 * N + 1 : ℝ) * (1 - u ^ 2) :=
    mul_le_mul_of_nonneg_left hden (by positivity)
  have h2 : |u| ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - u ^ 2)) ≤
      |u| ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (3 / 4)) :=
    div_le_div_of_nonneg_left (by positivity) hpos_den hle_den
  have h3 : |u| ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (3 / 4)) =
      (4 / 3 : ℝ) * |u| ^ (2 * N + 1) / (2 * N + 1) := by
    have hne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  linarith

/-- `atanhInv(n)` Taylor tail bound (`ball-elem.ts:100-114`):
    for `n ≥ 2`, `2 · atanh(1/n) = log((n+1)/(n-1))` is approximated by
    `2 · ∑_{k < N} 1 / ((2k+1) n^(2k+1))` with tail at most
    `2 / ((2N+1) · (1 - 1/n^2) · n^(2N+1))`. -/
theorem atanhInv_tail_le {n : ℕ} (hn : 2 ≤ n) (N : ℕ) :
    |Real.log (((n : ℝ) + 1) / ((n : ℝ) - 1)) -
      2 * ∑ k ∈ Finset.range N, 1 / ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k + 1))| ≤
      2 / ((2 * N + 1 : ℝ) * (1 - 1 / (n : ℝ) ^ 2) * (n : ℝ) ^ (2 * N + 1)) := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hu_lt : |1 / (n : ℝ)| < 1 := by
    rw [abs_of_pos (one_div_pos.mpr hn_pos), div_lt_one hn_pos]
    linarith
  have h := atanh_taylor_tail_le hu_lt N
  have hlog_eq : (1 + 1 / (n : ℝ)) / (1 - 1 / (n : ℝ)) = ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
    have hsub : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hn_pos.ne', hsub]
  rw [hlog_eq] at h
  have hsum :
      ∑ k ∈ Finset.range N, (1 / (n : ℝ)) ^ (2 * k + 1) / (2 * k + 1) =
      ∑ k ∈ Finset.range N, 1 / ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k + 1)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_div_pow, div_div, mul_comm ((n : ℝ) ^ (2 * k + 1))]
  rw [hsum, abs_of_pos (one_div_pos.mpr hn_pos), one_div_pow, one_div_pow] at h
  have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  have habs2 :
      2 * |(1 / 2 : ℝ) * Real.log (((n : ℝ) + 1) / ((n : ℝ) - 1)) -
        ∑ k ∈ Finset.range N, 1 / ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k + 1))| =
      |Real.log (((n : ℝ) + 1) / ((n : ℝ) - 1)) -
        2 * ∑ k ∈ Finset.range N, 1 / ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k + 1))| := by
    symm
    have hmul :
        Real.log (((n : ℝ) + 1) / ((n : ℝ) - 1)) -
          2 * ∑ k ∈ Finset.range N, 1 / ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k + 1)) =
        2 * ((1 / 2 : ℝ) * Real.log (((n : ℝ) + 1) / ((n : ℝ) - 1)) -
          ∑ k ∈ Finset.range N, 1 / ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k + 1))) := by ring
    rw [hmul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hrhs : 2 * (1 / (n : ℝ) ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - 1 / (n : ℝ) ^ 2))) =
      2 / ((2 * N + 1 : ℝ) * (1 - 1 / (n : ℝ) ^ 2) * (n : ℝ) ^ (2 * N + 1)) := by
    rw [div_div, mul_one_div, mul_comm ((n : ℝ) ^ (2 * N + 1))]
  linarith

/-- Constant identity for `ln 2` (`ball-elem.ts:141`): `ln 2 = 2 · atanh(1/3)`. -/
theorem log_two_eq_two_atanh_third :
    Real.log 2 = Real.log (((3 : ℝ) + 1) / ((3 : ℝ) - 1)) := by
  congr 1; norm_num

/-- Constant identity for `ln 10` (`ball-elem.ts:142`): `ln 10 = 3 · ln 2 + 2 · atanh(1/9)`. -/
theorem log_ten_eq_three_log_two_add_atanh_ninth :
    Real.log 10 = 3 * Real.log 2 + Real.log (((9 : ℝ) + 1) / ((9 : ℝ) - 1)) := by
  have h1 : (3 : ℝ) * Real.log 2 = Real.log (2 ^ (3 : ℕ)) := by
    rw [Real.log_pow]; norm_num
  rw [h1, ← Real.log_mul (by norm_num) (by norm_num)]
  congr 1; norm_num

/-! ### `fastExp` Taylor tail, range reduction & halving/squaring error (`ball-elem.ts:165-175`) -/

/-- Taylor tail bound for `Real.exp` on `|t| ≤ 1` (`ball-elem.ts:170-171`):
    for `N ≥ 1`, `|exp t - ∑_{k < N} t^k / k!| ≤ 2 * |t|^N / N!`. -/
theorem exp_taylor_tail_le {t : ℝ} (ht : |t| ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    |Real.exp t - ∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)| ≤
      2 * |t| ^ N / (Nat.factorial N : ℝ) := by
  have h := Real.exp_bound ht (by omega : 0 < N)
  rw [Nat.cast_succ] at h
  have hratio : ((N : ℝ) + 1) / ((Nat.factorial N : ℝ) * (N : ℝ)) ≤
      2 / (Nat.factorial N : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := by exact_mod_cast Nat.factorial_pos N
    rw [div_le_div_iff₀ (mul_pos hfac_pos hN_pos) hfac_pos]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hratio (pow_nonneg (abs_nonneg t) N)
  have hsimp : |t| ^ N * (2 / (Nat.factorial N : ℝ)) = 2 * |t| ^ N / (Nat.factorial N : ℝ) := by
    ring
  linarith [le_trans h hmul]

/-- Exact range reduction of `fastExp` (`ball-elem.ts:165-166`):
    if `x = k · ln 10 + r`, then `exp x = 10^k · (exp(r / 2^s))^(2^s)`. -/
theorem exp_range_reduction (x r : ℝ) (k : ℤ) (s : ℕ)
    (hx : x = (k : ℝ) * Real.log 10 + r) :
    Real.exp x = (10 : ℝ) ^ k * (Real.exp (r / (2 : ℝ) ^ s)) ^ (2 ^ s) := by
  rw [hx, Real.exp_add, ← Real.exp_nat_mul]
  have h10 : Real.exp ((k : ℝ) * Real.log 10) = (10 : ℝ) ^ k := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10), Real.rpow_intCast]
  have hmul : ((2 ^ s : ℕ) : ℝ) * (r / (2 : ℝ) ^ s) = r := by
    push_cast
    have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
    field_simp [h2]
  rw [h10, hmul]

/-- Exact power relative-error amplification:
    if `|a - b| ≤ ε * b` (`b ≥ 0`, `ε ≥ 0`), then `|a^m - b^m| ≤ ((1 + ε)^m - 1) * b^m`. -/
theorem pow_rel_err_le {a b ε : ℝ} (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (hab : |a - b| ≤ ε * b) (m : ℕ) :
    |a ^ m - b ^ m| ≤ ((1 + ε) ^ m - 1) * b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ha_le : |a| ≤ (1 + ε) * b := by
      have htri : |a| ≤ |b| + |a - b| := by
        have : a = b + (a - b) := by ring
        conv_lhs => rw [this]
        exact abs_add_le _ _
      rw [abs_of_nonneg hb] at htri
      linarith
    have hsplit : a ^ (m + 1) - b ^ (m + 1) = (a - b) * a ^ m + b * (a ^ m - b ^ m) := by ring
    calc |a ^ (m + 1) - b ^ (m + 1)|
        = |(a - b) * a ^ m + b * (a ^ m - b ^ m)| := by rw [hsplit]
      _ ≤ |(a - b) * a ^ m| + |b * (a ^ m - b ^ m)| := abs_add_le _ _
      _ = |a - b| * |a| ^ m + b * |a ^ m - b ^ m| := by
          rw [abs_mul, abs_pow, abs_mul, abs_of_nonneg hb]
      _ ≤ (ε * b) * ((1 + ε) * b) ^ m + b * (((1 + ε) ^ m - 1) * b ^ m) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul hab (pow_le_pow_left₀ (abs_nonneg a) ha_le m)
              (pow_nonneg (abs_nonneg a) m) (mul_nonneg hε hb)
          · exact mul_le_mul_of_nonneg_left ih hb
      _ = ((1 + ε) ^ (m + 1) - 1) * b ^ (m + 1) := by
          rw [mul_pow, pow_succ (1 + ε) m, pow_succ b m]
          ring

/-- Exact halving/squaring relative error amplification for `exp r = (exp (r / 2^s))^(2^s)`. -/
theorem exp_halving_squaring_err_exact {r yHat ε : ℝ} (hε : 0 ≤ ε) (s : ℕ)
    (hy : |yHat - Real.exp (r / (2 : ℝ) ^ s)| ≤ ε * Real.exp (r / (2 : ℝ) ^ s)) :
    |yHat ^ (2 ^ s) - Real.exp r| ≤ ((1 + ε) ^ (2 ^ s) - 1) * Real.exp r := by
  have hexp : (Real.exp (r / (2 : ℝ) ^ s)) ^ (2 ^ s) = Real.exp r := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
    field_simp [h2]
  have h := pow_rel_err_le (Real.exp_pos _).le hε hy (2 ^ s)
  rwa [hexp] at h

/-- Noisy iterated squaring recurrence (`ball-elem.ts:173-174, 201`):
    if `y (j+1) = (y j)^2 > 0`, initial relative error is `≤ ε₀`, and each rounded
    squaring adds relative error `≤ η`, then after `s` squarings:
    `|yHat s - y s| ≤ ((1 + ε₀)^(2^s) · (1 + η)^(2^s - 1) - 1) · y s`. -/
theorem iterated_sq_noisy_rel_err {y yHat : ℕ → ℝ} {ε₀ η : ℝ}
    (hε₀ : 0 ≤ ε₀) (hη : 0 ≤ η)
    (hy_pos : ∀ j, 0 < y j)
    (hy_sq : ∀ j, y (j + 1) = (y j) ^ 2)
    (h0 : |yHat 0 - y 0| ≤ ε₀ * y 0) :
    ∀ s : ℕ, (∀ j < s, |yHat (j + 1) - (yHat j) ^ 2| ≤ η * y (j + 1)) →
      |yHat s - y s| ≤ ((1 + ε₀) ^ (2 ^ s) * (1 + η) ^ (2 ^ s - 1) - 1) * y s := by
  intro s
  induction s with
  | zero =>
    intro _
    simpa using h0
  | succ s ih =>
    intro hstep
    have hprev := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    set U := (1 + ε₀) ^ (2 ^ s) * (1 + η) ^ (2 ^ s - 1)
    have hU_ge : 1 ≤ U := by
      have h1 : 1 ≤ (1 + ε₀) ^ (2 ^ s) := one_le_pow₀ (by linarith)
      have h2 : 1 ≤ (1 + η) ^ (2 ^ s - 1) := one_le_pow₀ (by linarith)
      nlinarith
    have hyHat_le : |yHat s| ≤ U * y s := by
      have htri : |yHat s| ≤ |y s| + |yHat s - y s| := by
        have : yHat s = y s + (yHat s - y s) := by ring
        conv_lhs => rw [this]
        exact abs_add_le _ _
      rw [abs_of_pos (hy_pos s)] at htri
      linarith
    have hsq_err : |(yHat s) ^ 2 - (y s) ^ 2| ≤ (U ^ 2 - 1) * (y s) ^ 2 := by
      have hdiff : (yHat s) ^ 2 - (y s) ^ 2 = (yHat s - y s) * (yHat s + y s) := by ring
      rw [hdiff, abs_mul]
      have hsum_le : |yHat s + y s| ≤ (U + 1) * y s := by
        have htri : |yHat s + y s| ≤ |yHat s| + |y s| := abs_add_le _ _
        rw [abs_of_pos (hy_pos s)] at htri
        linarith
      calc |yHat s - y s| * |yHat s + y s|
          ≤ ((U - 1) * y s) * ((U + 1) * y s) :=
            mul_le_mul hprev hsum_le (abs_nonneg _) (mul_nonneg (by linarith) (hy_pos s).le)
        _ = (U ^ 2 - 1) * (y s) ^ 2 := by ring
    have htot : |yHat (s + 1) - y (s + 1)| ≤ (U ^ 2 - 1 + η) * y (s + 1) := by
      have htri : |yHat (s + 1) - y (s + 1)| ≤
          |yHat (s + 1) - (yHat s) ^ 2| + |(yHat s) ^ 2 - y (s + 1)| := by
        have : yHat (s + 1) - y (s + 1) =
            (yHat (s + 1) - (yHat s) ^ 2) + ((yHat s) ^ 2 - y (s + 1)) := by ring
        rw [this]
        exact abs_add_le _ _
      have hcur := hstep s (Nat.lt_succ_self s)
      rw [hy_sq s] at htri hcur ⊢
      linarith
    have hU2_ge : 1 ≤ U ^ 2 := by nlinarith
    have hstep_alg : U ^ 2 - 1 + η ≤ U ^ 2 * (1 + η) - 1 := by nlinarith
    have hU_next : U ^ 2 * (1 + η) =
        (1 + ε₀) ^ (2 ^ (s + 1)) * (1 + η) ^ (2 ^ (s + 1) - 1) := by
      dsimp only [U]
      have hpos2 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      have hpow1 : ((1 + ε₀) ^ (2 ^ s)) ^ 2 = (1 + ε₀) ^ (2 ^ (s + 1)) := by
        rw [← pow_mul, show 2 ^ s * 2 = 2 ^ (s + 1) by ring]
      have hpow2 : ((1 + η) ^ (2 ^ s - 1)) ^ 2 * (1 + η) = (1 + η) ^ (2 ^ (s + 1) - 1) := by
        rw [← pow_mul, ← pow_succ]
        congr 1
        have : 2 ^ (s + 1) = 2 ^ s * 2 := by ring
        omega
      calc ((1 + ε₀) ^ (2 ^ s) * (1 + η) ^ (2 ^ s - 1)) ^ 2 * (1 + η)
          = ((1 + ε₀) ^ (2 ^ s)) ^ 2 * (((1 + η) ^ (2 ^ s - 1)) ^ 2 * (1 + η)) := by ring
        _ = (1 + ε₀) ^ (2 ^ (s + 1)) * (1 + η) ^ (2 ^ (s + 1) - 1) := by rw [hpow1, hpow2]
    rw [← hU_next]
    exact le_trans htot (mul_le_mul_of_nonneg_right hstep_alg (hy_pos (s + 1)).le)

/-- Exponential upper bound on noisy iterated squaring error:
    `((1 + ε₀)^(2^s) · (1 + η)^(2^s - 1) - 1) ≤ exp(2^s · (ε₀ + η)) - 1`. -/
theorem iterated_sq_factor_le_exp {ε₀ η : ℝ} (hε₀ : 0 ≤ ε₀) (hη : 0 ≤ η) (s : ℕ) :
    (1 + ε₀) ^ (2 ^ s) * (1 + η) ^ (2 ^ s - 1) - 1 ≤
      Real.exp ((2 : ℝ) ^ s * (ε₀ + η)) - 1 := by
  have h1 : (1 + ε₀) ^ (2 ^ s) ≤ Real.exp ((2 ^ s : ℕ) * ε₀) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε₀]) _
  have h2 : (1 + η) ^ (2 ^ s - 1) ≤ Real.exp (((2 ^ s - 1 : ℕ) : ℝ) * η) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp η]) _
  have h3 : (1 + ε₀) ^ (2 ^ s) * (1 + η) ^ (2 ^ s - 1) ≤
      Real.exp ((2 ^ s : ℕ) * ε₀) * Real.exp (((2 ^ s - 1 : ℕ) : ℝ) * η) :=
    mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_add] at h3
  have hle_exp : (2 ^ s : ℕ) * ε₀ + ((2 ^ s - 1 : ℕ) : ℝ) * η ≤ (2 : ℝ) ^ s * (ε₀ + η) := by
    have hsub : ((2 ^ s - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by
      exact_mod_cast Nat.sub_le (2 ^ s) 1
    push_cast
    nlinarith
  linarith [Real.exp_le_exp.mpr hle_exp]

/-- Full `fastExp` halving/squaring error theorem (`ball-elem.ts:165-175`):
    starting from `yHat 0 ≈ exp(r / 2^s)` with initial relative error `ε₀` and `s`
    rounded squarings each with additive error `≤ δ` on `exp(r / 2^(s - (j+1))) ≥ c > 0`,
    when `2^s · (ε₀ + δ / c) ≤ 1` the final relative error in `exp r` is bounded by
    `2^s · (ε₀ + δ / c) · (1 + 2^s · (ε₀ + δ / c))`. -/
theorem fastExp_squaring_err {r c δ ε₀ : ℝ} {s : ℕ} {yHat : ℕ → ℝ}
    (hc : 0 < c) (hδ : 0 ≤ δ) (hε₀ : 0 ≤ ε₀)
    (h0 : |yHat 0 - Real.exp (r / (2 : ℝ) ^ s)| ≤ ε₀ * Real.exp (r / (2 : ℝ) ^ s))
    (hstep : ∀ j < s, |yHat (j + 1) - (yHat j) ^ 2| ≤ δ)
    (hlow : ∀ j < s, c ≤ Real.exp (r / (2 : ℝ) ^ (s - (j + 1))))
    (hsmall : (2 : ℝ) ^ s * (ε₀ + δ / c) ≤ 1) :
    |yHat s - Real.exp r| ≤
      ((2 : ℝ) ^ s * (ε₀ + δ / c)) * (1 + (2 : ℝ) ^ s * (ε₀ + δ / c)) * Real.exp r := by
  let y : ℕ → ℝ := fun j =>
    if j ≤ s then Real.exp (r / (2 : ℝ) ^ (s - j)) else (Real.exp r) ^ (2 ^ (j - s))
  have hy_pos : ∀ j, 0 < y j := by
    intro j
    dsimp only [y]
    split_ifs <;> positivity
  have hy_sq : ∀ j, y (j + 1) = (y j) ^ 2 := by
    intro j
    dsimp only [y]
    split_ifs with h1 h2 h2
    · rw [← Real.exp_nat_mul]
      congr 1
      have hpow : (2 : ℝ) ^ (s - j) = 2 * (2 : ℝ) ^ (s - (j + 1)) := by
        rw [show s - j = (s - (j + 1)) + 1 by omega, pow_succ, mul_comm]
      have h2ne : (2 : ℝ) ^ (s - (j + 1)) ≠ 0 := by positivity
      rw [hpow]
      push_cast
      field_simp [h2ne]
    · omega
    · have hjs : j = s := by omega
      subst hjs
      simp [sq]
    · rw [← pow_mul, show 2 ^ (j - s) * 2 = 2 ^ (j + 1 - s) by
        rw [show j + 1 - s = (j - s) + 1 by omega, pow_succ]]
  have hy0 : y 0 = Real.exp (r / (2 : ℝ) ^ s) := by simp [y]
  have hys : y s = Real.exp r := by simp [y]
  have hstep_rel : ∀ j < s, |yHat (j + 1) - (yHat j) ^ 2| ≤ (δ / c) * y (j + 1) := by
    intro j hj
    have hyj : y (j + 1) = Real.exp (r / (2 : ℝ) ^ (s - (j + 1))) := by
      simp [y, Nat.succ_le_of_lt hj]
    rw [hyj]
    calc |yHat (j + 1) - (yHat j) ^ 2|
        ≤ δ := hstep j hj
      _ = (δ / c) * c := by field_simp [hc.ne']
      _ ≤ (δ / c) * Real.exp (r / (2 : ℝ) ^ (s - (j + 1))) :=
          mul_le_mul_of_nonneg_left (hlow j hj) (div_nonneg hδ hc.le)
  have hmain := iterated_sq_noisy_rel_err hε₀ (div_nonneg hδ hc.le) hy_pos hy_sq
    (by rwa [hy0]) s hstep_rel
  rw [hys] at hmain
  have hexp_le := iterated_sq_factor_le_exp hε₀ (div_nonneg hδ hc.le) s
  have hstretch := exp_sub_one_le_mul_one_add
    (by positivity : 0 ≤ (2 : ℝ) ^ s * (ε₀ + δ / c)) hsmall
  have hfac : (1 + ε₀) ^ (2 ^ s) * (1 + δ / c) ^ (2 ^ s - 1) - 1 ≤
      ((2 : ℝ) ^ s * (ε₀ + δ / c)) * (1 + (2 : ℝ) ^ s * (ε₀ + δ / c)) :=
    le_trans hexp_le hstretch
  exact le_trans hmain (mul_le_mul_of_nonneg_right hfac (Real.exp_pos r).le)

/-! ### `fastLn` range reduction & iterated-sqrt error (`ball-elem.ts:215-224`) -/

/-- Exact range reduction of `fastLn` (`ball-elem.ts:215-216`):
    for `h = 2^j · y · 10^e` (`y > 0`) and `u = y^(1 / 2^q)`,
    `ln h = e · ln 10 + j · ln 2 + 2^q · 2 · atanh((u - 1) / (u + 1))`. -/
theorem fastLn_range_reduction {h y : ℝ} (hy : 0 < y) (e : ℤ) (j q : ℕ)
    (hh : h = (2 : ℝ) ^ j * y * (10 : ℝ) ^ e) :
    let u := y ^ ((1 : ℝ) / (2 : ℝ) ^ q)
    let v := (u - 1) / (u + 1)
    Real.log h = (e : ℝ) * Real.log 10 + (j : ℝ) * Real.log 2 +
      (2 : ℝ) ^ q * Real.log ((1 + v) / (1 - v)) := by
  intro u v
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hy _
  have hu_add : u + 1 ≠ 0 := by linarith
  have hfrac : (1 + v) / (1 - v) = u := by
    dsimp only [v]
    field_simp [hu_add]
    ring
  rw [hfrac]
  have hlog_u : (2 : ℝ) ^ q * Real.log u = Real.log y := by
    dsimp only [u]
    rw [Real.log_rpow hy]
    have h2 : (2 : ℝ) ^ q ≠ 0 := by positivity
    field_simp [h2]
  rw [hlog_u, hh, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hy.ne', Real.log_pow, Real.log_zpow]
  ring

/-- Iterated square-root logarithmic error accumulation in `fastLn` (`ball-elem.ts:219-221`):
    each fixed-point `sqrt` floor error of at most `u` at step `i` is amplified by `2^(i+1)`
    in the final scaled logarithm `2^q · ln(y_q)`, so `q` root steps accumulate at most
    `δ₀ + (2^(q + 1) - 2) · u` (hence `< 2^(q + 1) · u` when `δ₀ ≤ u`). -/
theorem fastLn_iterated_sqrt_log_err {y yHat : ℕ → ℝ} {δ₀ u : ℝ}
    (hy_ge : ∀ i, 1 ≤ y i) (hyHat_ge : ∀ i, 1 ≤ yHat i)
    (hy_sqrt : ∀ i, y (i + 1) = Real.sqrt (y i))
    (h0 : |Real.log (y 0) - Real.log (yHat 0)| ≤ δ₀) :
    ∀ q : ℕ, (∀ i < q, |Real.sqrt (yHat i) - yHat (i + 1)| ≤ u) →
      (2 : ℝ) ^ q * |Real.log (y q) - Real.log (yHat q)| ≤
        δ₀ + ((2 : ℝ) ^ (q + 1) - 2) * u := by
  have hlog_lip : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → |Real.log a - Real.log b| ≤ |a - b| := by
    intro a b ha hb
    wlog hab : a ≤ b generalizing a b
    · rw [abs_sub_comm, abs_sub_comm a b]
      exact this b a hb ha (le_of_not_ge hab)
    have hpos_a : 0 < a := by linarith
    have hpos_b : 0 < b := by linarith
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hpos_a hab)),
        abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    rw [← Real.log_div hpos_b.ne' hpos_a.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hpos_b hpos_a)
    have h2 : b / a - 1 = (b - a) / a := by field_simp [hpos_a.ne']
    have h3 : (b - a) / a ≤ b - a := div_le_self (by linarith) ha
    linarith
  intro q
  induction q with
  | zero =>
    intro _
    simpa using h0
  | succ q ih =>
    intro hstep
    have hprev := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hsqrt_ge : 1 ≤ Real.sqrt (yHat q) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (hyHat_ge q)
    have hlog_sqrt_y : Real.log (y (q + 1)) = Real.log (y q) / 2 := by
      rw [hy_sqrt q, Real.log_sqrt (by linarith [hy_ge q])]
    have hlog_sqrt_yHat : Real.log (Real.sqrt (yHat q)) = Real.log (yHat q) / 2 :=
      Real.log_sqrt (by linarith [hyHat_ge q])
    have htri : |Real.log (y (q + 1)) - Real.log (yHat (q + 1))| ≤
        |Real.log (y q) - Real.log (yHat q)| / 2 +
        |Real.log (Real.sqrt (yHat q)) - Real.log (yHat (q + 1))| := by
      have hsplit : Real.log (y (q + 1)) - Real.log (yHat (q + 1)) =
          (Real.log (y q) - Real.log (yHat q)) / 2 +
          (Real.log (Real.sqrt (yHat q)) - Real.log (yHat (q + 1))) := by
        rw [hlog_sqrt_y, hlog_sqrt_yHat]; ring
      rw [hsplit]
      have h2 := abs_add_le ((Real.log (y q) - Real.log (yHat q)) / 2)
        (Real.log (Real.sqrt (yHat q)) - Real.log (yHat (q + 1)))
      rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    have hcur : |Real.log (Real.sqrt (yHat q)) - Real.log (yHat (q + 1))| ≤ u :=
      le_trans (hlog_lip _ _ hsqrt_ge (hyHat_ge (q + 1))) (hstep q (Nat.lt_succ_self q))
    have hmul := mul_le_mul_of_nonneg_left (le_trans htri (add_le_add le_rfl hcur))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (q + 1))
    have hpow1 : (2 : ℝ) ^ (q + 1) * (|Real.log (y q) - Real.log (yHat q)| / 2 + u) =
        (2 : ℝ) ^ q * |Real.log (y q) - Real.log (yHat q)| + (2 : ℝ) ^ (q + 1) * u := by
      rw [pow_succ]; ring
    have hpow2 : δ₀ + ((2 : ℝ) ^ (q + 1) - 2) * u + (2 : ℝ) ^ (q + 1) * u =
        δ₀ + ((2 : ℝ) ^ (q + 2) - 2) * u := by
      rw [pow_succ (2 : ℝ) (q + 1)]; ring
    linarith

end Eml.Ball
