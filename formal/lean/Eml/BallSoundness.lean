/-
  Machine-checked soundness of midpoint-radius ball arithmetic for the EML
  ball engine (`lib/eml/ball-engine.ts`).

  Models the engine's real and complex midpoint-radius balls (`Comp = { v, r }`,
  `Ball = { re, im }`) with directed rounding:
    * centers are computed with rounding error bounded by `err`,
    * radii are rounded upward (`rHat ≥ exactBound + err`),
    * lower bounds (such as `dist(0, Z)`) are rounded downward (`distHat ≤ dist`).

  Proves containment for:
    1. Exact values, directed rounding (`ofRounded`), sign/zero-exclusion tests.
    2. Real & complex negation, addition, subtraction, multiplication, squaring,
       division (away from 0), real square root, and `unite`.
    3. Complex `exp` (`|e^(c+δ) − e^c| ≤ e^(Re c) · (e^d − 1)`, with the engine's
       exact split `d·(1+d)` for `d ≤ 1` and `d·e^d` for `d > 1`).
    4. Complex `lowerLog` (`lnBalls`):
       - sound lower bound `dist(0, Z) = max(|x|−rx, |y|−ry, ‖c‖−ρ) ≤ ‖z‖`,
       - off-cut MVT bound `‖lowerLog z − lowerLog c‖ ≤ ρ / dist` (covering both
         `Re = ln ‖z‖` and `Im = arg z`),
       - cut-straddling two-candidate enclosure `[-π, -π + span] ∪ [π - span, π]`
         with `span = 1.6 · imMax / dist` (since `π/2 < 1.6`).
    5. The EML gate `eml x y = exp x − lowerLog y`, candidate-set containment
       (`ContainsAny`, `ContainsAny_unite`, `ContainsAny_gate`), full inductive
       EML circuit soundness (`EmlTree.eval_ball_sound`, `EmlTree.eval_gateBalls_sound`),
       and certified digit / zero-bound readout (`RBall.zero_bound_sound`,
       `RBall.monotone_rounding_sound`, `EmlTree.eval_ball_rounding_re/im`).

  Zero `sorry`, zero custom axioms.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Eml.Basic
import Eml.TreeBijection

namespace Eml.Ball

open Eml
open Eml.TreeBijection

/-! ### Real and complex midpoint-radius balls -/

/-- A real midpoint-radius ball `[v - r, v + r]` (`Comp` in `ball-engine.ts`). -/
structure RBall where
  v : ℝ
  r : ℝ
  hr : 0 ≤ r

/-- Membership in a real ball. -/
def RBall.Contains (b : RBall) (x : ℝ) : Prop :=
  |x - b.v| ≤ b.r

/-- A complex rectangular ball `re × im` (`Ball` in `ball-engine.ts`). -/
structure CBall where
  re : RBall
  im : RBall

/-- Membership in a complex ball. -/
def CBall.Contains (b : CBall) (z : ℂ) : Prop :=
  b.re.Contains z.re ∧ b.im.Contains z.im

/-- Center of a complex ball as a complex number. -/
def CBall.center (b : CBall) : ℂ :=
  ⟨b.re.v, b.im.v⟩

/-- L1 radius `r_re + r_im` (`d` in `expBallsRaw`, `ρ` in `lnBalls`). -/
def CBall.radSum (b : CBall) : ℝ :=
  b.re.r + b.im.r

theorem CBall.radSum_nonneg (b : CBall) : 0 ≤ b.radSum :=
  add_nonneg b.re.hr b.im.hr

/-- An exact real point (`r = 0`). -/
def RBall.exact (v : ℝ) : RBall :=
  ⟨v, 0, le_rfl⟩

theorem RBall.exact_contains_iff (v x : ℝ) : (RBall.exact v).Contains x ↔ x = v := by
  simp [RBall.Contains, RBall.exact, sub_eq_zero]

/-- An exact complex point. -/
def CBall.exact (z : ℂ) : CBall :=
  ⟨RBall.exact z.re, RBall.exact z.im⟩

theorem CBall.exact_contains_iff (z w : ℂ) : (CBall.exact z).Contains w ↔ w = z := by
  simp [CBall.Contains, CBall.exact, RBall.exact_contains_iff, Complex.ext_iff]

/-- Directed rounding soundness: if `|x - vExact| ≤ rExact`, the rounded center `vHat`
    is within `err` of `vExact`, and `rHat` rounds `rExact + err` upward, then
    `⟨vHat, rHat⟩` contains `x`. -/
theorem RBall.ofRounded {x vExact rExact vHat err rHat : ℝ}
    (hx : |x - vExact| ≤ rExact)
    (herr : |vHat - vExact| ≤ err)
    (hr : rExact + err ≤ rHat) :
    let hr0 : 0 ≤ rHat := le_trans (add_nonneg (le_trans (abs_nonneg _) hx) (le_trans (abs_nonneg _) herr)) hr
    (RBall.mk vHat rHat hr0).Contains x := by
  dsimp [RBall.Contains]
  have h1 : |x - vHat| ≤ |x - vExact| + |vExact - vHat| := by
    have : x - vHat = (x - vExact) + (vExact - vHat) := by ring
    rw [this]
    exact abs_add_le _ _
  rw [abs_sub_comm vExact vHat] at h1
  linarith

/-- Widening a radius preserves containment. -/
theorem RBall.widen {b : RBall} {r' : ℝ} (hr' : b.r ≤ r') {x : ℝ} (hx : b.Contains x) :
    (RBall.mk b.v r' (le_trans b.hr hr')).Contains x :=
  le_trans hx hr'

/-- Euclidean distance from any point in `b` to `b.center` is at most `b.radSum`. -/
theorem CBall.norm_sub_center_le {b : CBall} {z : ℂ} (hz : b.Contains z) :
    ‖z - b.center‖ ≤ b.radSum := by
  have h1 : ‖z - b.center‖ ≤ |(z - b.center).re| + |(z - b.center).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  simpa [CBall.center, CBall.radSum, RBall.Contains] using
    le_trans h1 (add_le_add hz.1 hz.2)

/-! ### Sign and zero-exclusion tests (`ball-engine.ts` lines 1022–1028) -/

theorem RBall.pos_of_lt_v {b : RBall} (h : b.r < b.v) {x : ℝ} (hx : b.Contains x) : 0 < x := by
  have := (abs_sub_le_iff.mp hx).2
  linarith

theorem RBall.neg_of_v_lt_neg {b : RBall} (h : b.v < -b.r) {x : ℝ} (hx : b.Contains x) : x < 0 := by
  have := (abs_sub_le_iff.mp hx).1
  linarith

theorem RBall.ne_zero_of_abs_gt {b : RBall} (h : b.r < |b.v|) {x : ℝ} (hx : b.Contains x) :
    x ≠ 0 := by
  intro h0
  dsimp [RBall.Contains] at hx
  rw [h0, zero_sub, abs_neg] at hx
  linarith

theorem CBall.ne_zero_of_re_or_im {b : CBall}
    (h : b.re.r < |b.re.v| ∨ b.im.r < |b.im.v|) {z : ℂ} (hz : b.Contains z) :
    z ≠ 0 := by
  intro h0
  rcases h with hre | him
  · exact RBall.ne_zero_of_abs_gt hre hz.1 (by simp [h0])
  · exact RBall.ne_zero_of_abs_gt him hz.2 (by simp [h0])

/-! ### Negation, addition, subtraction, multiplication, and `unite` -/

def RBall.neg (b : RBall) : RBall :=
  ⟨-b.v, b.r, b.hr⟩

theorem RBall.neg_sound {b : RBall} {x : ℝ} (hx : b.Contains x) :
    b.neg.Contains (-x) := by
  dsimp [RBall.Contains, RBall.neg]
  have : -x - -b.v = -(x - b.v) := by ring
  rw [this, abs_neg]
  exact hx

def CBall.neg (b : CBall) : CBall :=
  ⟨b.re.neg, b.im.neg⟩

theorem CBall.neg_sound {b : CBall} {z : ℂ} (hz : b.Contains z) :
    b.neg.Contains (-z) :=
  ⟨RBall.neg_sound hz.1, RBall.neg_sound hz.2⟩

/-- Real ball subtraction with directed rounding (`subComp`, `ball-engine.ts:648`). -/
theorem RBall.sub_sound {a b : RBall} {x y vHat err rHat : ℝ}
    (hx : a.Contains x) (hy : b.Contains y)
    (herr : |vHat - (a.v - b.v)| ≤ err)
    (hr : a.r + b.r + err ≤ rHat) :
    let hr0 : 0 ≤ rHat := le_trans (add_nonneg (add_nonneg a.hr b.hr) (le_trans (abs_nonneg _) herr)) hr
    (RBall.mk vHat rHat hr0).Contains (x - y) := by
  refine RBall.ofRounded (vExact := a.v - b.v) (rExact := a.r + b.r) ?_ herr hr
  have h1 : (x - y) - (a.v - b.v) = (x - a.v) + -(y - b.v) := by ring
  rw [h1]
  exact le_trans (abs_add_le _ _) (by rw [abs_neg]; exact add_le_add hx hy)

/-- Real ball addition with directed rounding. -/
theorem RBall.add_sound {a b : RBall} {x y vHat err rHat : ℝ}
    (hx : a.Contains x) (hy : b.Contains y)
    (herr : |vHat - (a.v + b.v)| ≤ err)
    (hr : a.r + b.r + err ≤ rHat) :
    let hr0 : 0 ≤ rHat := le_trans (add_nonneg (add_nonneg a.hr b.hr) (le_trans (abs_nonneg _) herr)) hr
    (RBall.mk vHat rHat hr0).Contains (x + y) := by
  refine RBall.ofRounded (vExact := a.v + b.v) (rExact := a.r + b.r) ?_ herr hr
  have h1 : (x + y) - (a.v + b.v) = (x - a.v) + (y - b.v) := by ring
  rw [h1]
  exact le_trans (abs_add_le _ _) (add_le_add hx hy)

/-- Complex ball subtraction with directed rounding (`subBall`). -/
theorem CBall.sub_sound {a b : CBall} {z w : ℂ}
    {vre erre rre vim erim rim : ℝ}
    (hz : a.Contains z) (hw : b.Contains w)
    (hre_err : |vre - (a.re.v - b.re.v)| ≤ erre) (hre_r : a.re.r + b.re.r + erre ≤ rre)
    (him_err : |vim - (a.im.v - b.im.v)| ≤ erim) (him_r : a.im.r + b.im.r + erim ≤ rim) :
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg a.re.hr b.re.hr) (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg a.im.hr b.im.hr) (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (z - w) :=
  ⟨RBall.sub_sound hz.1 hw.1 hre_err hre_r, RBall.sub_sound hz.2 hw.2 him_err him_r⟩

/-- Complex ball addition with directed rounding (`addBall`). -/
theorem CBall.add_sound {a b : CBall} {z w : ℂ}
    {vre erre rre vim erim rim : ℝ}
    (hz : a.Contains z) (hw : b.Contains w)
    (hre_err : |vre - (a.re.v + b.re.v)| ≤ erre) (hre_r : a.re.r + b.re.r + erre ≤ rre)
    (him_err : |vim - (a.im.v + b.im.v)| ≤ erim) (him_r : a.im.r + b.im.r + erim ≤ rim) :
    let hrre : 0 ≤ rre := le_trans (add_nonneg (add_nonneg a.re.hr b.re.hr) (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg (add_nonneg a.im.hr b.im.hr) (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (z + w) :=
  ⟨RBall.add_sound hz.1 hw.1 hre_err hre_r, RBall.add_sound hz.2 hw.2 him_err him_r⟩

/-- Real ball multiplication with directed rounding. -/
theorem RBall.mul_sound {a b : RBall} {x y vHat err rHat : ℝ}
    (hx : a.Contains x) (hy : b.Contains y)
    (herr : |vHat - a.v * b.v| ≤ err)
    (hr : |a.v| * b.r + |b.v| * a.r + a.r * b.r + err ≤ rHat) :
    let hr0 : 0 ≤ rHat :=
      le_trans
        (add_nonneg
          (add_nonneg
            (add_nonneg (mul_nonneg (abs_nonneg _) b.hr) (mul_nonneg (abs_nonneg _) a.hr))
            (mul_nonneg a.hr b.hr))
          (le_trans (abs_nonneg _) herr))
        hr
    (RBall.mk vHat rHat hr0).Contains (x * y) := by
  refine RBall.ofRounded (vExact := a.v * b.v)
    (rExact := |a.v| * b.r + |b.v| * a.r + a.r * b.r) ?_ herr hr
  have h1 : x * y - a.v * b.v = a.v * (y - b.v) + b.v * (x - a.v) + (x - a.v) * (y - b.v) := by
    ring
  rw [h1]
  have h2 : |a.v * (y - b.v) + b.v * (x - a.v) + (x - a.v) * (y - b.v)| ≤
      |a.v * (y - b.v)| + |b.v * (x - a.v)| + |(x - a.v) * (y - b.v)| :=
    le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_mul, abs_mul, abs_mul] at h2
  have h3 : |a.v| * |y - b.v| ≤ |a.v| * b.r := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have h4 : |b.v| * |x - a.v| ≤ |b.v| * a.r := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h5 : |x - a.v| * |y - b.v| ≤ a.r * b.r :=
    mul_le_mul hx hy (abs_nonneg _) a.hr
  linarith

/-- Complex ball multiplication with directed rounding:
    `(z * w).re = z.re * w.re - z.im * w.im`, `(z * w).im = z.re * w.im + z.im * w.re`. -/
theorem CBall.mul_sound {a b : CBall} {z w : ℂ}
    {vre erre rre vim erim rim : ℝ}
    (hz : a.Contains z) (hw : b.Contains w)
    (hre_err : |vre - (a.re.v * b.re.v - a.im.v * b.im.v)| ≤ erre)
    (hre_r :
      (|a.re.v| * b.re.r + |b.re.v| * a.re.r + a.re.r * b.re.r) +
      (|a.im.v| * b.im.r + |b.im.v| * a.im.r + a.im.r * b.im.r) + erre ≤ rre)
    (him_err : |vim - (a.re.v * b.im.v + a.im.v * b.re.v)| ≤ erim)
    (him_r :
      (|a.re.v| * b.im.r + |b.im.v| * a.re.r + a.re.r * b.im.r) +
      (|a.im.v| * b.re.r + |b.re.v| * a.im.r + a.im.r * b.re.r) + erim ≤ rim) :
    let hre0 : 0 ≤ rre := by
      have := add_nonneg
        (add_nonneg
          (add_nonneg (add_nonneg (mul_nonneg (abs_nonneg a.re.v) b.re.hr)
            (mul_nonneg (abs_nonneg b.re.v) a.re.hr)) (mul_nonneg a.re.hr b.re.hr))
          (add_nonneg (add_nonneg (mul_nonneg (abs_nonneg a.im.v) b.im.hr)
            (mul_nonneg (abs_nonneg b.im.v) a.im.hr)) (mul_nonneg a.im.hr b.im.hr)))
        (le_trans (abs_nonneg _) hre_err)
      exact le_trans this hre_r
    let him0 : 0 ≤ rim := by
      have := add_nonneg
        (add_nonneg
          (add_nonneg (add_nonneg (mul_nonneg (abs_nonneg a.re.v) b.im.hr)
            (mul_nonneg (abs_nonneg b.im.v) a.re.hr)) (mul_nonneg a.re.hr b.im.hr))
          (add_nonneg (add_nonneg (mul_nonneg (abs_nonneg a.im.v) b.re.hr)
            (mul_nonneg (abs_nonneg b.re.v) a.im.hr)) (mul_nonneg a.im.hr b.re.hr)))
        (le_trans (abs_nonneg _) him_err)
      exact le_trans this him_r
    (CBall.mk ⟨vre, rre, hre0⟩ ⟨vim, rim, him0⟩).Contains (z * w) := by
  have hrr := RBall.mul_sound hz.1 hw.1 (vHat := a.re.v * b.re.v) (err := 0)
    (rHat := |a.re.v| * b.re.r + |b.re.v| * a.re.r + a.re.r * b.re.r) (by simp) (by linarith)
  have hii := RBall.mul_sound hz.2 hw.2 (vHat := a.im.v * b.im.v) (err := 0)
    (rHat := |a.im.v| * b.im.r + |b.im.v| * a.im.r + a.im.r * b.im.r) (by simp) (by linarith)
  have hri := RBall.mul_sound hz.1 hw.2 (vHat := a.re.v * b.im.v) (err := 0)
    (rHat := |a.re.v| * b.im.r + |b.im.v| * a.re.r + a.re.r * b.im.r) (by simp) (by linarith)
  have hir := RBall.mul_sound hz.2 hw.1 (vHat := a.im.v * b.re.v) (err := 0)
    (rHat := |a.im.v| * b.re.r + |b.re.v| * a.im.r + a.im.r * b.re.r) (by simp) (by linarith)
  constructor
  · simpa [Complex.mul_re] using RBall.sub_sound hrr hii hre_err hre_r
  · simpa [Complex.mul_im] using RBall.add_sound hri hir him_err him_r

/-- Complex ball squaring with directed rounding, derived from `CBall.mul_sound`:
    `(z ^ 2).re = z.re ^ 2 - z.im ^ 2`, `(z ^ 2).im = 2 * z.re * z.im`. -/
theorem CBall.sq_sound {a : CBall} {z : ℂ}
    {vre erre rre vim erim rim : ℝ}
    (hz : a.Contains z)
    (hre_err : |vre - (a.re.v ^ 2 - a.im.v ^ 2)| ≤ erre)
    (hre_r :
      (2 * |a.re.v| * a.re.r + a.re.r ^ 2) +
      (2 * |a.im.v| * a.im.r + a.im.r ^ 2) + erre ≤ rre)
    (him_err : |vim - (2 * a.re.v * a.im.v)| ≤ erim)
    (him_r :
      2 * (|a.re.v| * a.im.r + |a.im.v| * a.re.r + a.re.r * a.im.r) + erim ≤ rim) :
    let hre0 : 0 ≤ rre := by
      have : 0 ≤ (2 * |a.re.v| * a.re.r + a.re.r ^ 2) +
          (2 * |a.im.v| * a.im.r + a.im.r ^ 2) + erre := by
        have h1 : 0 ≤ a.re.r := a.re.hr
        have h2 : 0 ≤ a.im.r := a.im.hr
        have h3 : 0 ≤ erre := le_trans (abs_nonneg _) hre_err
        positivity
      exact le_trans this hre_r
    let him0 : 0 ≤ rim := by
      have : 0 ≤ 2 * (|a.re.v| * a.im.r + |a.im.v| * a.re.r + a.re.r * a.im.r) + erim := by
        have h1 : 0 ≤ a.re.r := a.re.hr
        have h2 : 0 ≤ a.im.r := a.im.hr
        have h3 : 0 ≤ erim := le_trans (abs_nonneg _) him_err
        positivity
      exact le_trans this him_r
    (CBall.mk ⟨vre, rre, hre0⟩ ⟨vim, rim, him0⟩).Contains (z ^ 2) := by
  rw [sq z]
  exact CBall.mul_sound hz hz
    (by simpa [sq] using hre_err)
    (by nlinarith)
    (by simpa [show a.re.v * a.im.v + a.im.v * a.re.v = 2 * a.re.v * a.im.v by ring] using him_err)
    (by nlinarith)

/-- Real ball reciprocal with directed rounding, away from 0 (`0 < dist ≤ |b.v| - b.r`). -/
theorem RBall.inv_sound {b : RBall} {x dist vHat err rHat : ℝ}
    (hx : b.Contains x)
    (hdpos : 0 < dist) (hdle : dist ≤ |b.v| - b.r)
    (herr : |vHat - b.v⁻¹| ≤ err)
    (hr : b.r / (|b.v| * dist) + err ≤ rHat) :
    let hvpos : 0 < |b.v| := by linarith [b.hr]
    let hr0 : 0 ≤ rHat :=
      le_trans (add_nonneg (div_nonneg b.hr (mul_nonneg hvpos.le hdpos.le))
        (le_trans (abs_nonneg _) herr)) hr
    (RBall.mk vHat rHat hr0).Contains x⁻¹ := by
  have hvpos : 0 < |b.v| := by linarith [b.hr]
  have hvne : b.v ≠ 0 := abs_pos.mp hvpos
  have hxge : dist ≤ |x| := by
    have h1 : |b.v| - |x| ≤ |b.v - x| := abs_sub_abs_le_abs_sub _ _
    rw [abs_sub_comm] at h1
    have h2 : |x - b.v| ≤ b.r := hx
    linarith
  have hxpos : 0 < |x| := lt_of_lt_of_le hdpos hxge
  have hxne : x ≠ 0 := abs_pos.mp hxpos
  refine RBall.ofRounded (vExact := b.v⁻¹) (rExact := b.r / (|b.v| * dist)) ?_ herr hr
  have hdiff : x⁻¹ - b.v⁻¹ = (b.v - x) / (x * b.v) := by
    field_simp [hxne, hvne]
  rw [hdiff, abs_div, abs_mul, abs_sub_comm]
  have hden : |b.v| * dist ≤ |x| * |b.v| := by
    rw [mul_comm |x| |b.v|]
    exact mul_le_mul_of_nonneg_left hxge hvpos.le
  exact div_le_div₀ b.hr hx (mul_pos hvpos hdpos) hden

/-- Real ball division with directed rounding given explicit positive lower bounds
    `0 < |b.v|` and `0 < dist ≤ |y|`. -/
theorem RBall.div_sound_of_lower {a b : RBall} {x y dist vHat err rHat : ℝ}
    (hx : a.Contains x) (hy : b.Contains y)
    (hdpos : 0 < dist) (hyge : dist ≤ |y|) (hvpos : 0 < |b.v|)
    (herr : |vHat - a.v / b.v| ≤ err)
    (hr : (|b.v| * a.r + |a.v| * b.r) / (|b.v| * dist) + err ≤ rHat) :
    let hr0 : 0 ≤ rHat :=
      le_trans (add_nonneg
        (div_nonneg (add_nonneg (mul_nonneg hvpos.le a.hr) (mul_nonneg (abs_nonneg _) b.hr))
          (mul_nonneg hvpos.le hdpos.le))
        (le_trans (abs_nonneg _) herr)) hr
    (RBall.mk vHat rHat hr0).Contains (x / y) := by
  have hvne : b.v ≠ 0 := abs_pos.mp hvpos
  have hypos : 0 < |y| := lt_of_lt_of_le hdpos hyge
  have hyne : y ≠ 0 := abs_pos.mp hypos
  refine RBall.ofRounded (vExact := a.v / b.v)
    (rExact := (|b.v| * a.r + |a.v| * b.r) / (|b.v| * dist)) ?_ herr hr
  have hdiff : x / y - a.v / b.v = (b.v * (x - a.v) - a.v * (y - b.v)) / (y * b.v) := by
    field_simp [hyne, hvne]
    ring
  rw [hdiff, abs_div, abs_mul]
  have hnum : |b.v * (x - a.v) - a.v * (y - b.v)| ≤ |b.v| * a.r + |a.v| * b.r := by
    calc |b.v * (x - a.v) - a.v * (y - b.v)|
        ≤ |b.v * (x - a.v)| + |a.v * (y - b.v)| := abs_sub _ _
      _ = |b.v| * |x - a.v| + |a.v| * |y - b.v| := by rw [abs_mul, abs_mul]
      _ ≤ |b.v| * a.r + |a.v| * b.r :=
          add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  have hden : |b.v| * dist ≤ |y| * |b.v| := by
    rw [mul_comm |y| |b.v|]
    exact mul_le_mul_of_nonneg_left hyge hvpos.le
  exact div_le_div₀ (add_nonneg (mul_nonneg hvpos.le a.hr) (mul_nonneg (abs_nonneg _) b.hr))
    hnum (mul_pos hvpos hdpos) hden

/-- Real ball division with directed rounding, away from `y = 0` (`0 < dist ≤ |b.v| - b.r`). -/
theorem RBall.div_sound {a b : RBall} {x y dist vHat err rHat : ℝ}
    (hx : a.Contains x) (hy : b.Contains y)
    (hdpos : 0 < dist) (hdle : dist ≤ |b.v| - b.r)
    (herr : |vHat - a.v / b.v| ≤ err)
    (hr : (|b.v| * a.r + |a.v| * b.r) / (|b.v| * dist) + err ≤ rHat) :
    let hvpos : 0 < |b.v| := by linarith [b.hr]
    let hr0 : 0 ≤ rHat :=
      le_trans (add_nonneg
        (div_nonneg (add_nonneg (mul_nonneg hvpos.le a.hr) (mul_nonneg (abs_nonneg _) b.hr))
          (mul_nonneg hvpos.le hdpos.le))
        (le_trans (abs_nonneg _) herr)) hr
    (RBall.mk vHat rHat hr0).Contains (x / y) := by
  have hvpos : 0 < |b.v| := by linarith [b.hr]
  have hyge : dist ≤ |y| := by
    have h1 : |b.v| - |y| ≤ |b.v - y| := abs_sub_abs_le_abs_sub _ _
    rw [abs_sub_comm] at h1
    have h2 : |y - b.v| ≤ b.r := hy
    linarith
  exact RBall.div_sound_of_lower hx hy hdpos hyge hvpos herr hr

/-- Real square root on a strictly positive ball (`0 < lo ≤ b.v - b.r`) with directed rounding:
    `|√x - √v| ≤ r / (2 * √lo)`. -/
theorem RBall.sqrt_sound {b : RBall} {x lo vHat err rHat : ℝ}
    (hx : b.Contains x)
    (hlo_pos : 0 < lo) (hlo_le : lo ≤ b.v - b.r)
    (herr : |vHat - Real.sqrt b.v| ≤ err)
    (hr : b.r / (2 * Real.sqrt lo) + err ≤ rHat) :
    let hsq_pos : 0 < 2 * Real.sqrt lo := by positivity
    let hr0 : 0 ≤ rHat :=
      le_trans (add_nonneg (div_nonneg b.hr hsq_pos.le) (le_trans (abs_nonneg _) herr)) hr
    (RBall.mk vHat rHat hr0).Contains (Real.sqrt x) := by
  have hsq_pos : 0 < 2 * Real.sqrt lo := by positivity
  have hx_ge : lo ≤ x := by
    have := (abs_sub_le_iff.mp hx).2
    linarith
  have hv_ge : lo ≤ b.v := by linarith [b.hr]
  have hx_nonneg : 0 ≤ x := le_trans hlo_pos.le hx_ge
  have hv_nonneg : 0 ≤ b.v := le_trans hlo_pos.le hv_ge
  have hsum_ge : 2 * Real.sqrt lo ≤ Real.sqrt x + Real.sqrt b.v := by
    have h1 : Real.sqrt lo ≤ Real.sqrt x := Real.sqrt_le_sqrt hx_ge
    have h2 : Real.sqrt lo ≤ Real.sqrt b.v := Real.sqrt_le_sqrt hv_ge
    linarith
  have hsum_pos : 0 < Real.sqrt x + Real.sqrt b.v := lt_of_lt_of_le hsq_pos hsum_ge
  refine RBall.ofRounded (vExact := Real.sqrt b.v) (rExact := b.r / (2 * Real.sqrt lo)) ?_ herr hr
  have hdiff : Real.sqrt x - Real.sqrt b.v = (x - b.v) / (Real.sqrt x + Real.sqrt b.v) := by
    rw [eq_div_iff hsum_pos.ne']
    have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_nonneg
    have hsqv : Real.sqrt b.v * Real.sqrt b.v = b.v := Real.mul_self_sqrt hv_nonneg
    nlinarith
  rw [hdiff, abs_div, abs_of_pos hsum_pos]
  exact div_le_div₀ b.hr hx hsq_pos hsum_ge

/-- Soundness of `unite` (`ball-engine.ts:1094–1113`): a single ball enclosing two
    candidate balls contains every point in either candidate. -/
theorem RBall.unite_sound {a b : RBall} {x vHat rHat : ℝ}
    (hx : a.Contains x ∨ b.Contains x)
    (ha : |a.v - vHat| + a.r ≤ rHat)
    (hb : |b.v - vHat| + b.r ≤ rHat) :
    let hr0 : 0 ≤ rHat := le_trans (add_nonneg (abs_nonneg _) a.hr) ha
    (RBall.mk vHat rHat hr0).Contains x := by
  dsimp [RBall.Contains]
  rcases hx with hax | hbx
  · dsimp [RBall.Contains] at hax
    have : x - vHat = (x - a.v) + (a.v - vHat) := by ring
    rw [this]
    exact le_trans (abs_add_le _ _) (by linarith)
  · dsimp [RBall.Contains] at hbx
    have : x - vHat = (x - b.v) + (b.v - vHat) := by ring
    rw [this]
    exact le_trans (abs_add_le _ _) (by linarith)

theorem CBall.unite_sound {a b : CBall} {z : ℂ} {vre rre vim rim : ℝ}
    (hz : a.Contains z ∨ b.Contains z)
    (hare : |a.re.v - vre| + a.re.r ≤ rre) (hbre : |b.re.v - vre| + b.re.r ≤ rre)
    (haim : |a.im.v - vim| + a.im.r ≤ rim) (hbim : |b.im.v - vim| + b.im.r ≤ rim) :
    let hrre : 0 ≤ rre := le_trans (add_nonneg (abs_nonneg _) a.re.hr) hare
    let hrim : 0 ≤ rim := le_trans (add_nonneg (abs_nonneg _) a.im.hr) haim
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains z := by
  constructor
  · exact RBall.unite_sound (hz.imp And.left And.left) hare hbre
  · exact RBall.unite_sound (hz.imp And.right And.right) haim hbim

/-! ### Complex exponential soundness (`expBallsRaw`, `ball-engine.ts:897–954`) -/

/-- For `0 ≤ d ≤ 1`, `exp d - 1 ≤ d * (1 + d)` (`ball-engine.ts:903`). -/
theorem exp_sub_one_le_mul_one_add {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    Real.exp d - 1 ≤ d * (1 + d) := by
  have h := Real.exp_bound (x := d) (n := 2) (by rw [abs_of_nonneg hd0]; exact hd1) (by decide)
  -- `exp d - (1 + d) ≤ |d|^2 * (3 / (2 * 2)) = 3/4 * d^2 ≤ d^2`
  have habs : |d| = d := abs_of_nonneg hd0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat, habs] at h
  have hle := (abs_le.mp h).2
  nlinarith [sq_nonneg d]

/-- For all `d : ℝ`, `exp d - 1 ≤ d * exp d` (`ball-engine.ts:903`). -/
theorem exp_sub_one_le_mul_exp (d : ℝ) :
    Real.exp d - 1 ≤ d * Real.exp d := by
  have h1 : 1 - d ≤ Real.exp (-d) := by
    have := Real.add_one_le_exp (-d)
    linarith
  have h2 : (1 - d) * Real.exp d ≤ Real.exp (-d) * Real.exp d :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos d).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  nlinarith

/-- For `‖δ‖ ≤ 1`, `‖exp δ - 1‖ ≤ ‖δ‖ * (1 + ‖δ‖)`. -/
theorem norm_exp_sub_one_le_mul_one_add {δ : ℂ} (hδ : ‖δ‖ ≤ 1) :
    ‖Complex.exp δ - 1‖ ≤ ‖δ‖ * (1 + ‖δ‖) := by
  have h := Complex.exp_bound (x := δ) (n := 2) hδ (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at h
  have htri : ‖Complex.exp δ - 1‖ ≤ ‖Complex.exp δ - (1 + δ)‖ + ‖δ‖ := by
    have : Complex.exp δ - 1 = (Complex.exp δ - (1 + δ)) + δ := by ring
    rw [this]
    exact norm_add_le _ _
  nlinarith [sq_nonneg ‖δ‖]

/-- For all `δ : ℂ`, `‖exp δ - 1‖ ≤ ‖δ‖ * exp ‖δ‖`. -/
theorem norm_exp_sub_one_le_mul_exp (δ : ℂ) :
    ‖Complex.exp δ - 1‖ ≤ ‖δ‖ * Real.exp ‖δ‖ := by
  let g : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * δ)
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (δ * Complex.exp ((t : ℂ) * δ)) (Set.Icc 0 1) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * δ) δ t := by
      simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const δ
    exact (by simpa [g, mul_comm] using h1.cexp : HasDerivAt g _ t).hasDerivWithinAt
  have hle : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖δ * Complex.exp ((t : ℂ) * δ)‖ ≤ ‖δ‖ * Real.exp ‖δ‖ := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg δ)
    have hre : ((t : ℂ) * δ).re = t * δ.re := by simp
    rw [hre]
    calc t * δ.re ≤ t * ‖δ‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm δ) ht.1
      _ ≤ 1 * ‖δ‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg δ)
      _ = ‖δ‖ := one_mul _
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hg hle
  simpa [g] using hmvt

/-- The engine's exact stretch factor for `expBallsRaw` (`ball-engine.ts:903`):
    `d * (1 + d)` for `d ≤ 1`, and `d * exp d` for `d > 1`. -/
noncomputable def expStretchFactor (d : ℝ) : ℝ :=
  if d ≤ 1 then d * (1 + d) else d * Real.exp d

theorem expStretchFactor_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ expStretchFactor d := by
  unfold expStretchFactor
  split_ifs
  · positivity
  · exact mul_nonneg hd (Real.exp_pos d).le

theorem exp_sub_one_le_stretchFactor {d : ℝ} (hd : 0 ≤ d) :
    Real.exp d - 1 ≤ expStretchFactor d := by
  unfold expStretchFactor
  split_ifs with h
  · exact exp_sub_one_le_mul_one_add hd h
  · exact exp_sub_one_le_mul_exp d

theorem norm_exp_sub_exp_le_stretchFactor {c δ : ℂ} {d : ℝ} (hδ : ‖δ‖ ≤ d) :
    ‖Complex.exp (c + δ) - Complex.exp c‖ ≤ Real.exp c.re * expStretchFactor d := by
  have hd : 0 ≤ d := le_trans (norm_nonneg δ) hδ
  rw [Complex.exp_add, show Complex.exp c * Complex.exp δ - Complex.exp c =
      Complex.exp c * (Complex.exp δ - 1) by ring, norm_mul, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos c.re).le
  unfold expStretchFactor
  split_ifs with hd1
  · have h1 := norm_exp_sub_one_le_mul_one_add (le_trans hδ hd1)
    have h2 : ‖δ‖ * (1 + ‖δ‖) ≤ d * (1 + d) :=
      mul_le_mul hδ (by linarith) (by positivity) hd
    exact le_trans h1 h2
  · have h1 := norm_exp_sub_one_le_mul_exp δ
    have h2 : ‖δ‖ * Real.exp ‖δ‖ ≤ d * Real.exp d :=
      mul_le_mul hδ (Real.exp_le_exp.mpr hδ) (Real.exp_pos _).le hd
    exact le_trans h1 h2

/-- Full soundness of `expBallsRaw` (`ball-engine.ts:897–954`) with directed rounding on both
    the real and imaginary centers and upward-rounded radius. -/
theorem CBall.exp_sound {b : CBall} {z : ℂ} (hz : b.Contains z)
    {vre erre rre vim erim rim : ℝ}
    (hre_err : |vre - (Complex.exp b.center).re| ≤ erre)
    (him_err : |vim - (Complex.exp b.center).im| ≤ erim)
    (hre_r : Real.exp b.re.v * expStretchFactor b.radSum + erre ≤ rre)
    (him_r : Real.exp b.re.v * expStretchFactor b.radSum + erim ≤ rim) :
    let hrre : 0 ≤ rre :=
      le_trans
        (add_nonneg (mul_nonneg (Real.exp_pos _).le (expStretchFactor_nonneg b.radSum_nonneg))
          (le_trans (abs_nonneg _) hre_err))
        hre_r
    let hrim : 0 ≤ rim :=
      le_trans
        (add_nonneg (mul_nonneg (Real.exp_pos _).le (expStretchFactor_nonneg b.radSum_nonneg))
          (le_trans (abs_nonneg _) him_err))
        him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (Complex.exp z) := by
  have hnorm : ‖Complex.exp z - Complex.exp b.center‖ ≤
      Real.exp b.re.v * expStretchFactor b.radSum := by
    have h1 := norm_exp_sub_exp_le_stretchFactor (c := b.center) (δ := z - b.center)
      (CBall.norm_sub_center_le hz)
    rwa [add_sub_cancel] at h1
  constructor
  · refine RBall.ofRounded (vExact := (Complex.exp b.center).re)
      (rExact := Real.exp b.re.v * expStretchFactor b.radSum) ?_ hre_err hre_r
    have : |(Complex.exp z).re - (Complex.exp b.center).re| =
        |(Complex.exp z - Complex.exp b.center).re| := rfl
    rw [this]
    exact le_trans (Complex.abs_re_le_norm _) hnorm
  · refine RBall.ofRounded (vExact := (Complex.exp b.center).im)
      (rExact := Real.exp b.re.v * expStretchFactor b.radSum) ?_ him_err him_r
    have : |(Complex.exp z).im - (Complex.exp b.center).im| =
        |(Complex.exp z - Complex.exp b.center).im| := rfl
    rw [this]
    exact le_trans (Complex.abs_im_le_norm _) hnorm

/-! ### Complex logarithm soundness (`lnBalls`, `ball-engine.ts:1029–1088`) -/

/-- The engine's sound lower bound on `dist(0, Z)` (`ball-engine.ts:1033–1037`):
    `max(|x| - rx, |y| - ry, ‖c‖ - ρ)`. -/
noncomputable def CBall.distZero (b : CBall) : ℝ :=
  max (|b.re.v| - b.re.r) (max (|b.im.v| - b.im.r) (‖b.center‖ - b.radSum))

theorem CBall.distZero_le_norm {b : CBall} {z : ℂ} (hz : b.Contains z) :
    b.distZero ≤ ‖z‖ := by
  unfold CBall.distZero
  refine max_le ?_ (max_le ?_ ?_)
  · have h1 : |b.re.v| - |z.re| ≤ |b.re.v - z.re| := abs_sub_abs_le_abs_sub _ _
    rw [abs_sub_comm] at h1
    have h2 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have h3 : |z.re - b.re.v| ≤ b.re.r := hz.1
    linarith
  · have h1 : |b.im.v| - |z.im| ≤ |b.im.v - z.im| := abs_sub_abs_le_abs_sub _ _
    rw [abs_sub_comm] at h1
    have h2 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have h3 : |z.im - b.im.v| ≤ b.im.r := hz.2
    linarith
  · have h1 : ‖b.center‖ - ‖z‖ ≤ ‖b.center - z‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev] at h1
    linarith [CBall.norm_sub_center_le hz]

/-- Complex ball division with directed rounding, away from `w = 0` (`0 < dist ≤ b.distZero`):
    `(z / w).re = (z.re * w.re + z.im * w.im) / (w.re ^ 2 + w.im ^ 2)` and
    `(z / w).im = (z.im * w.re - z.re * w.im) / (w.re ^ 2 + w.im ^ 2)`. -/
theorem CBall.div_sound {a b : CBall} {z w : ℂ}
    {dist vre erre rre vim erim rim : ℝ}
    (hz : a.Contains z) (hw : b.Contains w)
    (hdpos : 0 < dist) (hdle : dist ≤ b.distZero)
    (hre_err :
      |vre - (a.re.v * b.re.v + a.im.v * b.im.v) / (b.re.v ^ 2 + b.im.v ^ 2)| ≤ erre)
    (hre_r :
      let nre := a.re.v * b.re.v + a.im.v * b.im.v
      let rnre :=
        (|a.re.v| * b.re.r + |b.re.v| * a.re.r + a.re.r * b.re.r) +
        (|a.im.v| * b.im.r + |b.im.v| * a.im.r + a.im.r * b.im.r)
      let d0 := b.re.v ^ 2 + b.im.v ^ 2
      let rden :=
        (2 * |b.re.v| * b.re.r + b.re.r ^ 2) +
        (2 * |b.im.v| * b.im.r + b.im.r ^ 2)
      (d0 * rnre + |nre| * rden) / (d0 * dist ^ 2) + erre ≤ rre)
    (him_err :
      |vim - (a.im.v * b.re.v - a.re.v * b.im.v) / (b.re.v ^ 2 + b.im.v ^ 2)| ≤ erim)
    (him_r :
      let nim := a.im.v * b.re.v - a.re.v * b.im.v
      let rnim :=
        (|a.im.v| * b.re.r + |b.re.v| * a.im.r + a.im.r * b.re.r) +
        (|a.re.v| * b.im.r + |b.im.v| * a.re.r + a.re.r * b.im.r)
      let d0 := b.re.v ^ 2 + b.im.v ^ 2
      let rden :=
        (2 * |b.re.v| * b.re.r + b.re.r ^ 2) +
        (2 * |b.im.v| * b.im.r + b.im.r ^ 2)
      (d0 * rnim + |nim| * rden) / (d0 * dist ^ 2) + erim ≤ rim) :
    let hre0 : 0 ≤ rre := by
      have h1 : 0 ≤ a.re.r := a.re.hr
      have h2 : 0 ≤ a.im.r := a.im.hr
      have h3 : 0 ≤ b.re.r := b.re.hr
      have h4 : 0 ≤ b.im.r := b.im.hr
      have h5 : 0 ≤ erre := le_trans (abs_nonneg _) hre_err
      have hnn : 0 ≤
          ((b.re.v ^ 2 + b.im.v ^ 2) *
              ((|a.re.v| * b.re.r + |b.re.v| * a.re.r + a.re.r * b.re.r) +
                (|a.im.v| * b.im.r + |b.im.v| * a.im.r + a.im.r * b.im.r)) +
            |a.re.v * b.re.v + a.im.v * b.im.v| *
              ((2 * |b.re.v| * b.re.r + b.re.r ^ 2) +
                (2 * |b.im.v| * b.im.r + b.im.r ^ 2))) /
            ((b.re.v ^ 2 + b.im.v ^ 2) * dist ^ 2) + erre := by positivity
      exact le_trans hnn hre_r
    let him0 : 0 ≤ rim := by
      have h1 : 0 ≤ a.re.r := a.re.hr
      have h2 : 0 ≤ a.im.r := a.im.hr
      have h3 : 0 ≤ b.re.r := b.re.hr
      have h4 : 0 ≤ b.im.r := b.im.hr
      have h5 : 0 ≤ erim := le_trans (abs_nonneg _) him_err
      have hnn : 0 ≤
          ((b.re.v ^ 2 + b.im.v ^ 2) *
              ((|a.im.v| * b.re.r + |b.re.v| * a.im.r + a.im.r * b.re.r) +
                (|a.re.v| * b.im.r + |b.im.v| * a.re.r + a.re.r * b.im.r)) +
            |a.im.v * b.re.v - a.re.v * b.im.v| *
              ((2 * |b.re.v| * b.re.r + b.re.r ^ 2) +
                (2 * |b.im.v| * b.im.r + b.im.r ^ 2))) /
            ((b.re.v ^ 2 + b.im.v ^ 2) * dist ^ 2) + erim := by positivity
      exact le_trans hnn him_r
    (CBall.mk ⟨vre, rre, hre0⟩ ⟨vim, rim, him0⟩).Contains (z / w) := by
  have hcb : b.Contains b.center := by
    simp [CBall.Contains, CBall.center, RBall.Contains, b.re.hr, b.im.hr]
  have hnorm_w : dist ≤ ‖w‖ := le_trans hdle (CBall.distZero_le_norm hw)
  have hnorm_c : dist ≤ ‖b.center‖ := le_trans hdle (CBall.distZero_le_norm hcb)
  have hd2_pos : 0 < dist ^ 2 := by positivity
  have hnormSq_w_eq : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have hnormSq_c_eq : b.re.v ^ 2 + b.im.v ^ 2 = ‖b.center‖ ^ 2 := by
    have h := Complex.normSq_eq_norm_sq b.center
    rw [Complex.normSq_apply] at h
    simpa [CBall.center, sq] using h
  have hd0_pos : 0 < b.re.v ^ 2 + b.im.v ^ 2 := by
    rw [hnormSq_c_eq]
    exact lt_of_lt_of_le hd2_pos (pow_le_pow_left₀ hdpos.le hnorm_c 2)
  have hd0_abs : |b.re.v ^ 2 + b.im.v ^ 2| = b.re.v ^ 2 + b.im.v ^ 2 :=
    abs_of_pos hd0_pos
  have hw_den_ge : dist ^ 2 ≤ |w.re * w.re + w.im * w.im| := by
    rw [hnormSq_w_eq, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hdpos.le hnorm_w 2
  -- Build numerator real balls via `RBall.mul_sound`, `RBall.add_sound`, `RBall.sub_sound`
  have hrr := RBall.mul_sound hz.1 hw.1 (vHat := a.re.v * b.re.v) (err := 0)
    (rHat := |a.re.v| * b.re.r + |b.re.v| * a.re.r + a.re.r * b.re.r) (by simp) (by linarith)
  have hii := RBall.mul_sound hz.2 hw.2 (vHat := a.im.v * b.im.v) (err := 0)
    (rHat := |a.im.v| * b.im.r + |b.im.v| * a.im.r + a.im.r * b.im.r) (by simp) (by linarith)
  have hnumRe := RBall.add_sound hrr hii
    (vHat := a.re.v * b.re.v + a.im.v * b.im.v) (err := 0)
    (rHat := (|a.re.v| * b.re.r + |b.re.v| * a.re.r + a.re.r * b.re.r) +
      (|a.im.v| * b.im.r + |b.im.v| * a.im.r + a.im.r * b.im.r)) (by simp) (by linarith)
  have hir := RBall.mul_sound hz.2 hw.1 (vHat := a.im.v * b.re.v) (err := 0)
    (rHat := |a.im.v| * b.re.r + |b.re.v| * a.im.r + a.im.r * b.re.r) (by simp) (by linarith)
  have hri := RBall.mul_sound hz.1 hw.2 (vHat := a.re.v * b.im.v) (err := 0)
    (rHat := |a.re.v| * b.im.r + |b.im.v| * a.re.r + a.re.r * b.im.r) (by simp) (by linarith)
  have hnumIm := RBall.sub_sound hir hri
    (vHat := a.im.v * b.re.v - a.re.v * b.im.v) (err := 0)
    (rHat := (|a.im.v| * b.re.r + |b.re.v| * a.im.r + a.im.r * b.re.r) +
      (|a.re.v| * b.im.r + |b.im.v| * a.re.r + a.re.r * b.im.r)) (by simp) (by linarith)
  -- Build denominator real ball `w.re ^ 2 + w.im ^ 2`
  have hwrr := RBall.mul_sound hw.1 hw.1 (vHat := b.re.v ^ 2) (err := 0)
    (rHat := 2 * |b.re.v| * b.re.r + b.re.r ^ 2) (by simp [sq]) (by nlinarith)
  have hwii := RBall.mul_sound hw.2 hw.2 (vHat := b.im.v ^ 2) (err := 0)
    (rHat := 2 * |b.im.v| * b.im.r + b.im.r ^ 2) (by simp [sq]) (by nlinarith)
  have hden := RBall.add_sound hwrr hwii
    (vHat := b.re.v ^ 2 + b.im.v ^ 2) (err := 0)
    (rHat := (2 * |b.re.v| * b.re.r + b.re.r ^ 2) + (2 * |b.im.v| * b.im.r + b.im.r ^ 2))
    (by simp) (by linarith)
  constructor
  · have hdivRe := RBall.div_sound_of_lower hnumRe hden hd2_pos hw_den_ge
      (by rwa [hd0_abs]) hre_err (by simpa [hd0_abs] using hre_r)
    have hre_eq : (z / w).re = (z.re * w.re + z.im * w.im) / (w.re * w.re + w.im * w.im) := by
      rw [Complex.div_re, ← add_div, Complex.normSq_apply]
    rwa [hre_eq]
  · have hdivIm := RBall.div_sound_of_lower hnumIm hden hd2_pos hw_den_ge
      (by rwa [hd0_abs]) him_err (by simpa [hd0_abs] using him_r)
    have him_eq : (z / w).im = (z.im * w.re - z.re * w.im) / (w.re * w.re + w.im * w.im) := by
      rw [Complex.div_im, ← sub_div, Complex.normSq_apply]
    rwa [him_eq]

/-- Every point on the closed segment `[b.center, z]` stays inside the convex rectangle `b`. -/
theorem CBall.segment_subset {b : CBall} {z : ℂ} (hz : b.Contains z)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    b.Contains (b.center + (t : ℂ) * (z - b.center)) := by
  constructor
  · dsimp [RBall.Contains, CBall.center]
    have hre : b.re.v + (t * (z.re - b.re.v) - 0 * (z.im - b.im.v)) - b.re.v =
        t * (z.re - b.re.v) := by ring
    rw [hre, abs_mul, abs_of_nonneg ht0]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) ht1) hz.1
  · dsimp [RBall.Contains, CBall.center]
    have him : b.im.v + (t * (z.im - b.im.v) + 0 * (z.re - b.re.v)) - b.im.v =
        t * (z.im - b.im.v) := by ring
    rw [him, abs_mul, abs_of_nonneg ht0]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) ht1) hz.2

/-- A complex ball is off the nonpositive real axis `(-∞, 0]` (`ball-engine.ts:1059`). -/
def CBall.OffCut (b : CBall) : Prop :=
  b.re.r < b.re.v ∨ b.im.r < b.im.v ∨ b.im.v < -b.im.r

theorem CBall.slitPlane_of_offCut {b : CBall} (hoff : b.OffCut) {w : ℂ} (hw : b.Contains w) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hoff with hre | him_pos | him_neg
  · exact Or.inl (RBall.pos_of_lt_v hre hw.1)
  · exact Or.inr (ne_of_gt (RBall.pos_of_lt_v him_pos hw.2))
  · exact Or.inr (ne_of_lt (RBall.neg_of_v_lt_neg him_neg hw.2))

theorem CBall.not_isNegReal_of_offCut {b : CBall} (hoff : b.OffCut) {w : ℂ} (hw : b.Contains w) :
    ¬ isNegReal w := by
  rintro ⟨hre, him⟩
  rcases hoff with h1 | h2 | h3
  · linarith [RBall.pos_of_lt_v h1 hw.1]
  · linarith [RBall.pos_of_lt_v h2 hw.2]
  · linarith [RBall.neg_of_v_lt_neg h3 hw.2]

/-- Off-cut perturbation bound for `lowerLog` (`ball-engine.ts:1060, 1072`):
    if `b` is off the cut and `0 < dist ≤ b.distZero`, then for every `z ∈ b`,
    `‖lowerLog z - lowerLog b.center‖ ≤ b.radSum / dist`. -/
theorem CBall.norm_lowerLog_sub_le {b : CBall} (hoff : b.OffCut)
    {dist : ℝ} (hdpos : 0 < dist) (hdle : dist ≤ b.distZero)
    {z : ℂ} (hz : b.Contains z) :
    ‖lowerLog z - lowerLog b.center‖ ≤ b.radSum / dist := by
  have hcb : b.Contains b.center := by
    simp [CBall.Contains, CBall.center, RBall.Contains, b.re.hr, b.im.hr]
  rw [lowerLog_eq_log_of_not_isNegReal (b.not_isNegReal_of_offCut hoff hz),
      lowerLog_eq_log_of_not_isNegReal (b.not_isNegReal_of_offCut hoff hcb)]
  let γ : ℝ → ℂ := fun t => b.center + (t : ℂ) * (z - b.center)
  let g : ℝ → ℂ := fun t => Complex.log (γ t)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, b.Contains (γ t) :=
    fun t ht => b.segment_subset hz ht.1 ht.2
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g ((z - b.center) / γ t) t := by
    intro t ht
    have h1 : HasDerivAt γ (z - b.center) t := by
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * (z - b.center)) (z - b.center) t := by
        simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - b.center)
      simpa [γ] using hlin.const_add b.center
    have hslit : γ t ∈ Complex.slitPlane := b.slitPlane_of_offCut hoff (hγ_mem t ht)
    simpa [g, div_eq_mul_inv, mul_comm] using (Complex.hasDerivAt_log hslit).comp t h1
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖(z - b.center) / γ t‖ ≤ b.radSum / dist := by
    intro t ht
    rw [norm_div]
    have hnormγ : dist ≤ ‖γ t‖ :=
      le_trans hdle (CBall.distZero_le_norm (hγ_mem t ⟨ht.1, ht.2.le⟩))
    exact div_le_div₀ b.radSum_nonneg (CBall.norm_sub_center_le hz) hdpos hnormγ
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := (0 : ℝ)) (b := 1)
    (C := b.radSum / dist)
    (fun t ht => (hg_deriv t ht).hasDerivWithinAt)
    hbound 1 ⟨zero_le_one, le_rfl⟩
  simpa [g, γ] using hmvt

/-- Full soundness of off-cut `lnBalls` (`ball-engine.ts:1069–1088`) with directed rounding. -/
theorem CBall.ln_offCut_sound {b : CBall} (hoff : b.OffCut)
    {dist : ℝ} (hdpos : 0 < dist) (hdle : dist ≤ b.distZero)
    {z : ℂ} (hz : b.Contains z)
    {vre erre rre vim erim rim : ℝ}
    (hre_err : |vre - (lowerLog b.center).re| ≤ erre)
    (him_err : |vim - (lowerLog b.center).im| ≤ erim)
    (hre_r : b.radSum / dist + erre ≤ rre)
    (him_r : b.radSum / dist + erim ≤ rim) :
    let hsp : 0 ≤ b.radSum / dist := div_nonneg b.radSum_nonneg hdpos.le
    let hrre : 0 ≤ rre := le_trans (add_nonneg hsp (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim := le_trans (add_nonneg hsp (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (lowerLog z) := by
  have hnorm := b.norm_lowerLog_sub_le hoff hdpos hdle hz
  constructor
  · refine RBall.ofRounded (vExact := (lowerLog b.center).re)
      (rExact := b.radSum / dist) ?_ hre_err hre_r
    have : |(lowerLog z).re - (lowerLog b.center).re| =
        |(lowerLog z - lowerLog b.center).re| := rfl
    rw [this]
    exact le_trans (Complex.abs_re_le_norm _) hnorm
  · refine RBall.ofRounded (vExact := (lowerLog b.center).im)
      (rExact := b.radSum / dist) ?_ him_err him_r
    have : |(lowerLog z).im - (lowerLog b.center).im| =
        |(lowerLog z - lowerLog b.center).im| := rfl
    rw [this]
    exact le_trans (Complex.abs_im_le_norm _) hnorm

/-- Real-part `ln ‖z‖` bound holds even when `b` straddles the negative real cut
    (`ball-engine.ts:1072`), as long as `0 < dist ≤ b.distZero`. -/
theorem CBall.abs_log_norm_sub_le {b : CBall}
    {dist : ℝ} (hdpos : 0 < dist) (hdle : dist ≤ b.distZero)
    {z : ℂ} (hz : b.Contains z) :
    |Real.log ‖z‖ - Real.log ‖b.center‖| ≤ b.radSum / dist := by
  have hcb : b.Contains b.center := by
    simp [CBall.Contains, CBall.center, RBall.Contains, b.re.hr, b.im.hr]
  have hnz : dist ≤ ‖z‖ := le_trans hdle (CBall.distZero_le_norm hz)
  have hnc : dist ≤ ‖b.center‖ := le_trans hdle (CBall.distZero_le_norm hcb)
  -- `|log u - log v| ≤ |u - v| / min u v` via MVT on `Real.log`
  have hlog_lip : ∀ u v : ℝ, dist ≤ u → dist ≤ v → |Real.log u - Real.log v| ≤ |u - v| / dist := by
    intro u v hu hv
    wlog huv : u ≤ v generalizing u v
    · rw [abs_sub_comm, abs_sub_comm u v]
      exact this v u hv hu (le_of_not_ge huv)
    have hderiv : ∀ t ∈ Set.Icc u v, HasDerivAt Real.log t⁻¹ t :=
      fun t ht => Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le hdpos (le_trans hu ht.1)))
    have hbd : ∀ t ∈ Set.Ico u v, ‖t⁻¹‖ ≤ dist⁻¹ := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hdpos (le_trans hu ht.1)
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos)]
      exact inv_anti₀ hdpos (le_trans hu ht.1)
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := Real.log) (a := u) (b := v)
      (C := dist⁻¹)
      (fun t ht => (hderiv t ht).hasDerivWithinAt)
      hbd v ⟨huv, le_rfl⟩
    rw [Real.norm_eq_abs, abs_sub_comm] at hmvt
    rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv), div_eq_mul_inv, mul_comm]
    exact hmvt
  have hdiff : |‖z‖ - ‖b.center‖| ≤ b.radSum :=
    le_trans (abs_norm_sub_norm_le z b.center) (CBall.norm_sub_center_le hz)
  exact le_trans (hlog_lip ‖z‖ ‖b.center‖ hnz hnc) (div_le_div_of_nonneg_right hdiff hdpos.le)

/-- Cut-straddling argument bound (`ball-engine.ts:1048–1058`):
    if `z.re < 0`, `dist ≤ ‖z‖`, and `|z.im| ≤ imMax` with `imMax / dist ≤ 1`, then
    `(lowerLog z).im` lies in either `[-π, -π + 1.6 * imMax / dist]` (lower bank)
    or `[π - 1.6 * imMax / dist, π]` (upper bank). -/
theorem lowerLog_im_cut_candidates {z : ℂ} {dist imMax : ℝ}
    (hre : z.re < 0) (hdpos : 0 < dist) (hdle : dist ≤ ‖z‖)
    (him : |z.im| ≤ imMax) :
    let span := (16 / 10 : ℝ) * (imMax / dist)
    (-Real.pi ≤ (lowerLog z).im ∧ (lowerLog z).im ≤ -Real.pi + span) ∨
    (Real.pi - span ≤ (lowerLog z).im ∧ (lowerLog z).im ≤ Real.pi) := by
  intro span
  have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le hdpos hdle
  have him_nonneg : 0 ≤ imMax := le_trans (abs_nonneg _) him
  have hratio : |z.im| / ‖z‖ ≤ imMax / dist :=
    div_le_div₀ him_nonneg him hdpos hdle
  have hpi_half : Real.pi / 2 ≤ 16 / 10 := by
    linarith [Real.pi_lt_d2]
  have hasin_le_span : Real.arcsin (|z.im| / ‖z‖) ≤ span := by
    have h0 : 0 ≤ |z.im| / ‖z‖ := div_nonneg (abs_nonneg _) hnorm_pos.le
    have h1 : |z.im| / ‖z‖ ≤ 1 := (div_le_one hnorm_pos).mpr (Complex.abs_im_le_norm z)
    -- `arcsin t ≤ (π / 2) * t` on `[0, 1]`
    have h2 : Real.arcsin (|z.im| / ‖z‖) ≤ (Real.pi / 2) * (|z.im| / ‖z‖) := by
      have hθ0 : 0 ≤ (Real.pi / 2) * (|z.im| / ‖z‖) :=
        mul_nonneg (by positivity) h0
      have hθ1 : (Real.pi / 2) * (|z.im| / ‖z‖) ≤ Real.pi / 2 :=
        mul_le_of_le_one_right (by positivity) h1
      have hconv : Real.sin ((Real.pi / 2) * (|z.im| / ‖z‖)) ≥ |z.im| / ‖z‖ := by
        -- Jordan's inequality: `(2/π) * θ ≤ sin θ` on `[0, π/2]`
        have hj := Real.mul_le_sin hθ0 hθ1
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hsimp : 2 / Real.pi * ((Real.pi / 2) * (|z.im| / ‖z‖)) = |z.im| / ‖z‖ := by
          field_simp [hpi_ne]
        linarith
      calc Real.arcsin (|z.im| / ‖z‖)
          ≤ Real.arcsin (Real.sin (Real.pi / 2 * (|z.im| / ‖z‖))) :=
            Real.arcsin_le_arcsin hconv
        _ = Real.pi / 2 * (|z.im| / ‖z‖) :=
            Real.arcsin_sin (by linarith [Real.pi_pos, hθ0]) hθ1
    have h3 : (Real.pi / 2) * (|z.im| / ‖z‖) ≤ (16 / 10) * (imMax / dist) :=
      mul_le_mul hpi_half hratio h0 (by norm_num)
    exact le_trans h2 h3
  by_cases hneg : z.im ≤ 0
  · left
    constructor
    · exact (lowerLog_im_mem z).1
    · by_cases hzero : z.im = 0
      · have hnr : isNegReal z := ⟨hre, hzero⟩
        rw [lowerLog_eq_log_sub_of_isNegReal hnr]
        have harg : z.arg = Real.pi := Complex.arg_eq_pi_iff.mpr hnr
        have hsub : (Complex.log z - 2 * ↑Real.pi * Complex.I).im = -Real.pi := by
          simp [Complex.log_im, harg]; ring
        rw [hsub]
        have hspan_nonneg : 0 ≤ span := mul_nonneg (by norm_num) (div_nonneg him_nonneg hdpos.le)
        linarith
      · have hlt : z.im < 0 := lt_of_le_of_ne hneg hzero
        have hnr : ¬ isNegReal z := fun h => hzero h.2
        rw [lowerLog_eq_log_of_not_isNegReal hnr, Complex.log_im]
        -- For `z.re < 0, z.im < 0`: `z.arg = -π + arcsin(-z.im / ‖z‖)`
        have harg_eq : z.arg = -Real.pi + Real.arcsin (-z.im / ‖z‖) := by
          have hsin : Real.sin (z.arg + Real.pi) = -z.im / ‖z‖ := by
            rw [Real.sin_add_pi, Complex.sin_arg]
            ring
          have hmem := Complex.arg_mem_Ioc z
          have harg_neg : z.arg < -Real.pi / 2 := by
            -- Since `z.re < 0` and `z.im < 0`, `arg z ∈ (-π, -π/2)`
            have hcos : Real.cos z.arg < 0 := by
              rw [Complex.cos_arg (by intro h0; simp [h0] at hre)]
              exact div_neg_of_neg_of_pos hre hnorm_pos
            have hlt0 : z.arg < 0 := Complex.arg_neg_iff.mpr hlt
            by_contra hge
            push_neg at hge
            have := Real.cos_nonneg_of_mem_Icc
              ⟨show -(Real.pi / 2) ≤ z.arg by linarith, le_trans hlt0.le (by positivity)⟩
            linarith
          have hrange : z.arg + Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
            constructor <;> linarith [hmem.1, harg_neg]
          have := Real.arcsin_sin hrange.1 hrange.2
          rw [hsin] at this
          linarith
        rw [harg_eq, abs_of_neg hlt] at *
        linarith
  · right
    push_neg at hneg
    have hnr : ¬ isNegReal z := fun h => (ne_of_gt hneg) h.2
    rw [lowerLog_eq_log_of_not_isNegReal hnr, Complex.log_im]
    constructor
    · -- For `z.re < 0, z.im > 0`: `z.arg = π - arcsin(z.im / ‖z‖)`
      have harg_eq : z.arg = Real.pi - Real.arcsin (z.im / ‖z‖) := by
        have hsin : Real.sin (Real.pi - z.arg) = z.im / ‖z‖ := by
          rw [Real.sin_pi_sub, Complex.sin_arg]
        have hmem := Complex.arg_mem_Ioc z
        have harg_gt : Real.pi / 2 < z.arg := by
          have hcos : Real.cos z.arg < 0 := by
            rw [Complex.cos_arg (by intro h0; simp [h0] at hre)]
            exact div_neg_of_neg_of_pos hre hnorm_pos
          have hpos : 0 < z.arg := by
            by_contra hle
            push_neg at hle
            have hsin0 : Real.sin z.arg ≤ 0 := by
              exact Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hmem.1.le
            rw [Complex.sin_arg] at hsin0
            have : 0 < z.im / ‖z‖ := div_pos hneg hnorm_pos
            linarith
          by_contra hle
          push_neg at hle
          have := Real.cos_nonneg_of_mem_Icc ⟨le_trans (by linarith [Real.pi_pos]) hpos.le, hle⟩
          linarith
        have hrange : Real.pi - z.arg ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
          constructor <;> linarith [hmem.2, harg_gt]
        have := Real.arcsin_sin hrange.1 hrange.2
        rw [hsin] at this
        linarith
      rw [harg_eq, abs_of_pos hneg] at *
      linarith
    · exact (Complex.arg_mem_Ioc z).2

/-! ### EML gate soundness and certified digit / zero-bound readout -/

/-- Soundness of the EML gate `eml x y = exp x - lowerLog y`: given sound enclosures
    for `exp x` and `lowerLog y`, their rounded difference encloses `eml x y`. -/
theorem eml_gate_sound {bx by_ bexp bln : CBall} {x y : ℂ}
    {vre erre rre vim erim rim : ℝ}
    (_hx : bx.Contains x) (_hy : by_.Contains y)
    (hexp : bexp.Contains (Complex.exp x))
    (hln : bln.Contains (lowerLog y))
    (hre_err : |vre - (bexp.re.v - bln.re.v)| ≤ erre)
    (hre_r : bexp.re.r + bln.re.r + erre ≤ rre)
    (him_err : |vim - (bexp.im.v - bln.im.v)| ≤ erim)
    (him_r : bexp.im.r + bln.im.r + erim ≤ rim) :
    let hrre : 0 ≤ rre :=
      le_trans (add_nonneg (add_nonneg bexp.re.hr bln.re.hr) (le_trans (abs_nonneg _) hre_err)) hre_r
    let hrim : 0 ≤ rim :=
      le_trans (add_nonneg (add_nonneg bexp.im.hr bln.im.hr) (le_trans (abs_nonneg _) him_err)) him_r
    (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩).Contains (eml x y) :=
  CBall.sub_sound hexp hln hre_err hre_r him_err him_r

/-- Certified `|Re| < 10^−N` / `|Im| < 10^−N` bound readout (`ball-report.ts`):
    if `b` contains `x` and `|b.v| + b.r < 10^(-N)`, then `|x| < 10^(-N)`. -/
theorem RBall.zero_bound_sound {b : RBall} {x : ℝ} {N : ℕ}
    (hx : b.Contains x) (hbound : |b.v| + b.r < (10 : ℝ) ^ (-(N : ℤ))) :
    |x| < (10 : ℝ) ^ (-(N : ℤ)) := by
  dsimp [RBall.Contains] at hx
  have h1 : |x| ≤ |b.v| + |x - b.v| := by
    have : x = b.v + (x - b.v) := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  linarith

/-- Monotone-rounding certification (`ball-report.ts` lines 8–9, `decidePart`):
    if `round` is monotone and outward-rounded endpoints `lo ≤ b.v - b.r` and
    `b.v + b.r ≤ hi` round to the same value, then every `x ∈ b` rounds to that
    exact value. -/
theorem RBall.monotone_rounding_sound {α : Type*} [PartialOrder α]
    {round : ℝ → α} (hmono : Monotone round)
    {b : RBall} {lo hi x : ℝ}
    (hlo : lo ≤ b.v - b.r) (hhi : b.v + b.r ≤ hi)
    (hx : b.Contains x) (hagree : round lo = round hi) :
    round x = round lo := by
  have hx1 : lo ≤ x := le_trans hlo (by linarith [(abs_sub_le_iff.mp hx).2])
  have hx2 : x ≤ hi := le_trans (by linarith [(abs_sub_le_iff.mp hx).1]) hhi
  exact le_antisymm (hagree ▸ hmono hx2) (hmono hx1)

/-! ### Candidate-set containment (`CBallSet`) and inductive EML circuit soundness -/

/-- A candidate set of complex balls (`Ball[]` in `ball-engine.ts`). -/
abbrev CBallSet := List CBall

/-- Candidate-set containment: at least one ball in `bs` contains `z`. -/
def ContainsAny (bs : List CBall) (z : ℂ) : Prop :=
  ∃ b ∈ bs, b.Contains z

/-- Replacing two candidate balls `a, b` in a list with their `unite` hull preserves
    `ContainsAny` (`capBalls` in `ball-engine.ts`). -/
theorem ContainsAny_unite {bs rest : List CBall} {a b : CBall} {z : ℂ}
    {vre rre vim rim : ℝ}
    (hz : ContainsAny bs z)
    (hcover : ∀ c ∈ bs, c = a ∨ c = b ∨ c ∈ rest)
    (hare : |a.re.v - vre| + a.re.r ≤ rre) (hbre : |b.re.v - vre| + b.re.r ≤ rre)
    (haim : |a.im.v - vim| + a.im.r ≤ rim) (hbim : |b.im.v - vim| + b.im.r ≤ rim) :
    let hrre : 0 ≤ rre := le_trans (add_nonneg (abs_nonneg _) a.re.hr) hare
    let hrim : 0 ≤ rim := le_trans (add_nonneg (abs_nonneg _) a.im.hr) haim
    ContainsAny (CBall.mk ⟨vre, rre, hrre⟩ ⟨vim, rim, hrim⟩ :: rest) z := by
  obtain ⟨c, hc_mem, hc_z⟩ := hz
  rcases hcover c hc_mem with rfl | rfl | hc_rest
  · exact ⟨_, List.mem_cons_self, CBall.unite_sound (Or.inl hc_z) hare hbre haim hbim⟩
  · exact ⟨_, List.mem_cons_self, CBall.unite_sound (Or.inr hc_z) hare hbre haim hbim⟩
  · exact ⟨c, List.mem_cons_of_mem _ hc_rest, hc_z⟩

/-- Multi-candidate EML gate output: flat-map `expList` over `xs`, `lnList` over `ys`,
    and combine every pair `(ex, l)` via `subPair`. -/
def gateBalls (expList lnList : CBall → List CBall) (subPair : CBall → CBall → CBall)
    (xs ys : List CBall) : List CBall :=
  (xs.flatMap expList).flatMap fun ex =>
    (ys.flatMap lnList).map fun l => subPair ex l

/-- Candidate-set soundness of the EML gate: if `xs` contains `x`, `ys` contains `y`,
    `expList` encloses `exp x`, `lnList` encloses `lowerLog y`, and `subPair` encloses
    their difference, then `gateBalls expList lnList subPair xs ys` contains `eml x y`. -/
theorem ContainsAny_gate {xs ys : List CBall} {x y : ℂ}
    {expList lnList : CBall → List CBall}
    {subPair : CBall → CBall → CBall}
    (hx : ContainsAny xs x)
    (hy : ContainsAny ys y)
    (hexp : ∀ bx ∈ xs, bx.Contains x → ContainsAny (expList bx) (Complex.exp x))
    (hln : ∀ by_ ∈ ys, by_.Contains y → ContainsAny (lnList by_) (lowerLog y))
    (hsub : ∀ ex l, ex.Contains (Complex.exp x) → l.Contains (lowerLog y) →
      (subPair ex l).Contains (eml x y)) :
    ContainsAny (gateBalls expList lnList subPair xs ys) (eml x y) := by
  obtain ⟨bx, hbx_mem, hbx_x⟩ := hx
  obtain ⟨by_, hby_mem, hby_y⟩ := hy
  obtain ⟨ex, hex_mem, hex_c⟩ := hexp bx hbx_mem hbx_x
  obtain ⟨l, hl_mem, hl_c⟩ := hln by_ hby_mem hby_y
  have hex_fm : ex ∈ xs.flatMap expList :=
    List.mem_flatMap.mpr ⟨bx, hbx_mem, hex_mem⟩
  have hl_fm : l ∈ ys.flatMap lnList :=
    List.mem_flatMap.mpr ⟨by_, hby_mem, hl_mem⟩
  refine ⟨subPair ex l, ?_, hsub ex l hex_c hl_c⟩
  exact List.mem_flatMap.mpr ⟨ex, hex_fm, List.mem_map_of_mem hl_fm⟩

/-- Full structural soundness of multi-candidate ball evaluation on any `EmlTree`:
    if `oneBalls` encloses `(1 : ℂ)` and `gateOp` preserves candidate containment
    for `eml` at every gate, then `t.eval oneBalls gateOp` contains `t.eval (1 : ℂ) eml`. -/
theorem EmlTree.eval_ball_sound
    (oneBalls : List CBall)
    (gateOp : List CBall → List CBall → List CBall)
    (hone : ContainsAny oneBalls (1 : ℂ))
    (hgate : ∀ xs ys x y, ContainsAny xs x → ContainsAny ys y →
      ContainsAny (gateOp xs ys) (eml x y))
    (t : EmlTree) :
    ContainsAny (t.eval oneBalls gateOp) (t.eval (1 : ℂ) eml) := by
  induction t with
  | one => exact hone
  | eml a b iha ihb => exact hgate _ _ _ _ iha ihb

/-- Specialization of `EmlTree.eval_ball_sound` to a flat-mapped gate (`gateBalls`)
    followed by a sound candidate-capping / uniting pass `cap`. -/
theorem EmlTree.eval_gateBalls_sound
    (oneBalls : List CBall)
    (expList lnList : CBall → List CBall)
    (subPair : CBall → CBall → CBall)
    (cap : List CBall → List CBall)
    (hone : ContainsAny oneBalls (1 : ℂ))
    (hexp : ∀ bx x, bx.Contains x → ContainsAny (expList bx) (Complex.exp x))
    (hln : ∀ by_ y, by_.Contains y → ContainsAny (lnList by_) (lowerLog y))
    (hsub : ∀ ex l u v, ex.Contains u → l.Contains v → (subPair ex l).Contains (u - v))
    (hcap : ∀ bs z, ContainsAny bs z → ContainsAny (cap bs) z)
    (t : EmlTree) :
    ContainsAny
      (t.eval oneBalls (fun xs ys => cap (gateBalls expList lnList subPair xs ys)))
      (t.eval (1 : ℂ) eml) :=
  EmlTree.eval_ball_sound oneBalls (fun xs ys => cap (gateBalls expList lnList subPair xs ys))
    hone
    (fun _ _ _ _ hx hy =>
      hcap _ _ (ContainsAny_gate hx hy
        (fun bx _ hbx => hexp bx _ hbx)
        (fun by_ _ hby => hln by_ _ hby)
        (fun ex l hex hl => hsub ex l _ _ hex hl)))
    t

/-- Candidate-set monotone-rounding certification for the real part:
    if `bs` contains `z` and every candidate in `bs` has outward-rounded real endpoints
    that round to `target`, then `round z.re = target`. -/
theorem ContainsAny_monotone_rounding_re {α : Type*} [PartialOrder α]
    {round : ℝ → α} (hmono : Monotone round)
    {bs : List CBall} {z : ℂ} {target : α}
    (hz : ContainsAny bs z)
    (hagree : ∀ b ∈ bs, ∃ lo hi, lo ≤ b.re.v - b.re.r ∧ b.re.v + b.re.r ≤ hi ∧
      round lo = target ∧ round hi = target) :
    round z.re = target := by
  obtain ⟨b, hb_mem, hb_z⟩ := hz
  obtain ⟨lo, hi, hlo, hhi, hlo_eq, hhi_eq⟩ := hagree b hb_mem
  exact (RBall.monotone_rounding_sound hmono hlo hhi hb_z.1 (hlo_eq.trans hhi_eq.symm)).trans hlo_eq

/-- Candidate-set monotone-rounding certification for the imaginary part:
    if `bs` contains `z` and every candidate in `bs` has outward-rounded imaginary endpoints
    that round to `target`, then `round z.im = target`. -/
theorem ContainsAny_monotone_rounding_im {α : Type*} [PartialOrder α]
    {round : ℝ → α} (hmono : Monotone round)
    {bs : List CBall} {z : ℂ} {target : α}
    (hz : ContainsAny bs z)
    (hagree : ∀ b ∈ bs, ∃ lo hi, lo ≤ b.im.v - b.im.r ∧ b.im.v + b.im.r ≤ hi ∧
      round lo = target ∧ round hi = target) :
    round z.im = target := by
  obtain ⟨b, hb_mem, hb_z⟩ := hz
  obtain ⟨lo, hi, hlo, hhi, hlo_eq, hhi_eq⟩ := hagree b hb_mem
  exact (RBall.monotone_rounding_sound hmono hlo hhi hb_z.2 (hlo_eq.trans hhi_eq.symm)).trans hlo_eq

/-- End-to-end certified readout for the real part of any EML circuit `t`:
    if every candidate in the final output list `t.eval oneBalls gateOp` has outward-rounded
    real endpoints rounding to `target`, then `round (t.eval (1 : ℂ) eml).re = target`. -/
theorem EmlTree.eval_ball_rounding_re {α : Type*} [PartialOrder α]
    {round : ℝ → α} (hmono : Monotone round)
    (oneBalls : List CBall)
    (gateOp : List CBall → List CBall → List CBall)
    (hone : ContainsAny oneBalls (1 : ℂ))
    (hgate : ∀ xs ys x y, ContainsAny xs x → ContainsAny ys y →
      ContainsAny (gateOp xs ys) (eml x y))
    (t : EmlTree) {target : α}
    (hagree : ∀ b ∈ t.eval oneBalls gateOp, ∃ lo hi,
      lo ≤ b.re.v - b.re.r ∧ b.re.v + b.re.r ≤ hi ∧
      round lo = target ∧ round hi = target) :
    round (t.eval (1 : ℂ) eml).re = target :=
  ContainsAny_monotone_rounding_re hmono
    (EmlTree.eval_ball_sound oneBalls gateOp hone hgate t) hagree

/-- End-to-end certified readout for the imaginary part of any EML circuit `t`:
    if every candidate in the final output list `t.eval oneBalls gateOp` has outward-rounded
    imaginary endpoints rounding to `target`, then `round (t.eval (1 : ℂ) eml).im = target`. -/
theorem EmlTree.eval_ball_rounding_im {α : Type*} [PartialOrder α]
    {round : ℝ → α} (hmono : Monotone round)
    (oneBalls : List CBall)
    (gateOp : List CBall → List CBall → List CBall)
    (hone : ContainsAny oneBalls (1 : ℂ))
    (hgate : ∀ xs ys x y, ContainsAny xs x → ContainsAny ys y →
      ContainsAny (gateOp xs ys) (eml x y))
    (t : EmlTree) {target : α}
    (hagree : ∀ b ∈ t.eval oneBalls gateOp, ∃ lo hi,
      lo ≤ b.im.v - b.im.r ∧ b.im.v + b.im.r ≤ hi ∧
      round lo = target ∧ round hi = target) :
    round (t.eval (1 : ℂ) eml).im = target :=
  ContainsAny_monotone_rounding_im hmono
    (EmlTree.eval_ball_sound oneBalls gateOp hone hgate t) hagree

end Eml.Ball
