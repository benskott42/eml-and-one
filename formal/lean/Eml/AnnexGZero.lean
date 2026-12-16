/-
  Machine-checked formalization of the four C99 Annex G complex signed zeros
  (`+0+0i`, `+0−0i`, `−0+0i`, `−0−0i`) and their branch-cut bank-selection rules.

  `Eml.DirectedInf.EmlDir` models real `−0` alongside `ℂ` for the 32 compiled
  operator circuits. This module formalizes the full 4-element complex signed-zero
  lattice used by the calculator's typed and keypad routes:
    1. All four complex signed zeros (`SignedZeroC`) and `SignedReal` / `AnnexGComplex`.
    2. Signed-zero arithmetic: negation, conjugation, imaginary-zero products
       (`(±0·i)² = −0`, matching check 282), and non-cancellation axis reciprocals
       (`1/(+0) = +∞`, `1/(−0) = −∞`, `1/(+0·i) = −∞i`, `1/(−0·i) = +∞i`, matching check 277).
    3. C99 Annex G branch-cut bank selection with conjugate symmetry on the cuts:
       `annexGLog`, `annexGSqrt`, `annexGAcosh` (including lower-bank `acosh(x − 0i)` on
       `x < 1`, matching check 313), `annexGAtan`, and `annexGAsinh`.
    4. Exact bridge theorems to `Eml.InverseTrig.annexGCatan` / `annexGCasinh` and
       `Eml.DirectedInf.EmlDir`.

  Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.Trigonometric
import Eml.Basic
import Eml.DirectedInf
import Eml.InverseTrig

namespace Eml.AnnexGZero

open Eml
open Eml.DirectedInf
open Eml.InverseTrig

/-! ### The four C99 Annex G complex signed zeros -/

/-- Sign of a signed zero component (`+0` or `−0`). -/
inductive ZeroSign where
  | pos
  | neg
  deriving DecidableEq, Repr

namespace ZeroSign

def flip : ZeroSign → ZeroSign
  | .pos => .neg
  | .neg => .pos

def mul : ZeroSign → ZeroSign → ZeroSign
  | .pos, s => s
  | .neg, s => s.flip

def signReal : ZeroSign → ℝ
  | .pos => 1
  | .neg => -1

def toRealZeroSign : ZeroSign → RealZeroSign
  | .pos => .pos
  | .neg => .neg

theorem flip_flip (s : ZeroSign) : s.flip.flip = s := by
  cases s <;> rfl

theorem mul_comm (a b : ZeroSign) : a.mul b = b.mul a := by
  cases a <;> cases b <;> rfl

theorem mul_self (s : ZeroSign) : s.mul s = .pos := by
  cases s <;> rfl

theorem signReal_flip (s : ZeroSign) : s.flip.signReal = -s.signReal := by
  cases s <;> norm_num [flip, signReal]

theorem signReal_sq (s : ZeroSign) : s.signReal ^ 2 = 1 := by
  cases s <;> norm_num [signReal]

theorem signReal_ne_zero (s : ZeroSign) : s.signReal ≠ 0 := by
  cases s <;> norm_num [signReal]

end ZeroSign

/-- One of the four C99 Annex G complex signed zeros `±0 ± 0i`. -/
structure SignedZeroC where
  re : ZeroSign
  im : ZeroSign
  deriving DecidableEq, Repr

/-- Exhaustive list of all four Annex G complex signed zeros. -/
def allSignedZeroC : List SignedZeroC :=
  [⟨.pos, .pos⟩, ⟨.pos, .neg⟩, ⟨.neg, .pos⟩, ⟨.neg, .neg⟩]

theorem mem_allSignedZeroC (z : SignedZeroC) : z ∈ allSignedZeroC := by
  rcases z with ⟨r, i⟩
  cases r <;> cases i <;> simp [allSignedZeroC]

theorem nodup_allSignedZeroC : allSignedZeroC.Nodup := by
  decide

theorem card_allSignedZeroC : allSignedZeroC.length = 4 := rfl

/-! ### Finite complex values with signed zero components -/

/-- A real number where zero carries an explicit sign (`+0` or `−0`). -/
inductive SignedReal where
  | nonzero (x : ℝ) (hx : x ≠ 0)
  | zero (s : ZeroSign)

namespace SignedReal

def toReal : SignedReal → ℝ
  | .nonzero x _ => x
  | .zero _ => 0

def neg : SignedReal → SignedReal
  | .nonzero x hx => .nonzero (-x) (neg_ne_zero.mpr hx)
  | .zero s => .zero s.flip

theorem neg_neg (a : SignedReal) : a.neg.neg = a := by
  cases a with
  | nonzero x hx => simp [neg]
  | zero s => simp [neg, ZeroSign.flip_flip]

theorem toReal_neg (a : SignedReal) : a.neg.toReal = -a.toReal := by
  cases a <;> simp [neg, toReal]

end SignedReal

/-- A finite complex number carrying C99 Annex G signed zeros in both components. -/
structure AnnexGComplex where
  re : SignedReal
  im : SignedReal

namespace AnnexGComplex

def toComplex (z : AnnexGComplex) : ℂ :=
  ⟨z.re.toReal, z.im.toReal⟩

def neg (z : AnnexGComplex) : AnnexGComplex :=
  ⟨z.re.neg, z.im.neg⟩

def conj (z : AnnexGComplex) : AnnexGComplex :=
  ⟨z.re, z.im.neg⟩

def ofZero (z : SignedZeroC) : AnnexGComplex :=
  ⟨.zero z.re, .zero z.im⟩

def ofReal (x : ℝ) (hx : x ≠ 0) (imSign : ZeroSign) : AnnexGComplex :=
  ⟨.nonzero x hx, .zero imSign⟩

def ofImag (reSign : ZeroSign) (y : ℝ) (hy : y ≠ 0) : AnnexGComplex :=
  ⟨.zero reSign, .nonzero y hy⟩

theorem neg_neg (z : AnnexGComplex) : z.neg.neg = z := by
  rcases z with ⟨r, i⟩
  simp [neg, SignedReal.neg_neg]

theorem conj_conj (z : AnnexGComplex) : z.conj.conj = z := by
  rcases z with ⟨r, i⟩
  simp [conj, SignedReal.neg_neg]

theorem toComplex_neg (z : AnnexGComplex) : z.neg.toComplex = -z.toComplex := by
  apply Complex.ext <;> simp [toComplex, neg, SignedReal.toReal_neg]

theorem toComplex_conj (z : AnnexGComplex) :
    z.conj.toComplex = starRingEnd ℂ z.toComplex := by
  apply Complex.ext <;> simp [toComplex, conj, SignedReal.toReal_neg]

/-- Real signed zero bridge into `Eml.DirectedInf.EmlDir`. -/
def toEmlDir : AnnexGComplex → EmlDir
  | ⟨.zero .neg, .zero .pos⟩ => .negZero
  | z => .finite z.toComplex

theorem toEmlDir_real_posZero :
    (ofZero ⟨.pos, .pos⟩).toEmlDir = .finite 0 := by
  simp [ofZero, toEmlDir, toComplex, SignedReal.toReal]
  rfl

theorem toEmlDir_real_negZero :
    (ofZero ⟨.neg, .pos⟩).toEmlDir = .negZero := rfl

end AnnexGComplex

/-! ### Imaginary-zero multiplication & axis reciprocals (checks 277, 282) -/

/-- Product of two typed imaginary zeros `(s₁·0i) * (s₂·0i)` is real `-(s₁·s₂)·0` (C99 G.5.1). -/
def mulImagZero (s₁ s₂ : ZeroSign) : SignedReal :=
  .zero (s₁.mul s₂).flip

/-- Square of any typed imaginary zero `(±0·i)² = −0` (real negative zero, check 282). -/
theorem sq_imagZero_eq_negZero (s : ZeroSign) :
    mulImagZero s s = .zero .neg := by
  simp [mulImagZero, ZeroSign.mul_self, ZeroSign.flip]

/-- Directed axis infinities for signed-zero reciprocals. -/
inductive AxisInf where
  | posReal
  | negReal
  | posImag
  | negImag
  deriving DecidableEq, Repr

/-- Reciprocal of a real signed zero: `1 / (+0) = +∞`, `1 / (−0) = −∞`. -/
def invRealZero : ZeroSign → AxisInf
  | .pos => .posReal
  | .neg => .negReal

/-- Reciprocal of a pure imaginary signed zero: `1 / (+0·i) = −∞i`, `1 / (−0·i) = +∞i` (check 277). -/
def invImagZero : ZeroSign → AxisInf
  | .pos => .negImag
  | .neg => .posImag

theorem invImagZero_pos : invImagZero .pos = .negImag := rfl
theorem invImagZero_neg : invImagZero .neg = .posImag := rfl
theorem invRealZero_pos : invRealZero .pos = .posReal := rfl
theorem invRealZero_neg : invRealZero .neg = .negReal := rfl

/-! ### C99 Annex G branch cuts: `clog`, `csqrt`, `cacosh`, `catan`, `casinh` -/

/-- C99 Annex G `clog(z)` respecting the sign of a zero imaginary part on `(−∞, 0)`. -/
noncomputable def annexGLog (z : AnnexGComplex) : ℂ :=
  match z.re, z.im with
  | .nonzero x _, .zero s =>
    if x < 0 then
      (Real.log (-x) : ℂ) + (s.signReal * Real.pi : ℝ) * Complex.I
    else
      (Real.log x : ℂ) + (0 : ℂ)
  | _, _ => Complex.log z.toComplex

theorem annexGLog_neg_real_posZero {x : ℝ} (hx : x < 0) :
    annexGLog (AnnexGComplex.ofReal x (ne_of_lt hx) .pos) =
      (Real.log (-x) : ℂ) + (Real.pi : ℂ) * Complex.I := by
  simp [annexGLog, AnnexGComplex.ofReal, hx, ZeroSign.signReal]

theorem annexGLog_neg_real_negZero {x : ℝ} (hx : x < 0) :
    annexGLog (AnnexGComplex.ofReal x (ne_of_lt hx) .neg) =
      (Real.log (-x) : ℂ) - (Real.pi : ℂ) * Complex.I := by
  simp [annexGLog, AnnexGComplex.ofReal, hx, ZeroSign.signReal]
  ring

theorem exp_annexGLog_ofReal {x : ℝ} (hx : x ≠ 0) (s : ZeroSign) :
    Complex.exp (annexGLog (AnnexGComplex.ofReal x hx s)) = (x : ℂ) := by
  simp only [annexGLog, AnnexGComplex.ofReal]
  split_ifs with hneg
  · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
    cases s with
    | pos =>
      simp only [ZeroSign.signReal, one_mul, Complex.exp_pi_mul_I]
      push_cast; ring
    | neg =>
      simp only [ZeroSign.signReal, neg_one_mul, Complex.ofReal_neg]
      have : (-(Real.pi : ℂ)) * Complex.I = -(Real.pi * Complex.I) := by ring
      rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
  · have hpos : 0 < x := lt_of_le_of_ne (not_lt.mp hneg) hx.symm
    rw [add_zero, ← Complex.ofReal_exp, Real.exp_log hpos]

theorem annexGLog_conj_ofReal {x : ℝ} (hx : x ≠ 0) (s : ZeroSign) :
    annexGLog (AnnexGComplex.ofReal x hx s).conj =
      starRingEnd ℂ (annexGLog (AnnexGComplex.ofReal x hx s)) := by
  simp only [annexGLog, AnnexGComplex.conj, AnnexGComplex.ofReal, SignedReal.neg]
  split_ifs with hneg
  · simp [ZeroSign.signReal_flip]
  · simp

/-- C99 Annex G `csqrt(z)` respecting the sign of a zero imaginary part on `(−∞, 0)`. -/
noncomputable def annexGSqrt (z : AnnexGComplex) : ℂ :=
  match z.re, z.im with
  | .nonzero x _, .zero s =>
    if x < 0 then
      ((s.signReal * Real.sqrt (-x) : ℝ) : ℂ) * Complex.I
    else
      (Real.sqrt x : ℂ)
  | .zero _, .zero _ => 0
  | _, _ => Complex.exp ((1 / 2 : ℂ) * Complex.log z.toComplex)

theorem annexGSqrt_neg_real_posZero {x : ℝ} (hx : x < 0) :
    annexGSqrt (AnnexGComplex.ofReal x (ne_of_lt hx) .pos) =
      (Real.sqrt (-x) : ℂ) * Complex.I := by
  simp [annexGSqrt, AnnexGComplex.ofReal, hx, ZeroSign.signReal]

theorem annexGSqrt_neg_real_negZero {x : ℝ} (hx : x < 0) :
    annexGSqrt (AnnexGComplex.ofReal x (ne_of_lt hx) .neg) =
      -(Real.sqrt (-x) : ℂ) * Complex.I := by
  simp [annexGSqrt, AnnexGComplex.ofReal, hx, ZeroSign.signReal]

theorem annexGSqrt_sq_ofReal {x : ℝ} (hx : x ≠ 0) (s : ZeroSign) :
    (annexGSqrt (AnnexGComplex.ofReal x hx s)) ^ 2 = (x : ℂ) := by
  simp only [annexGSqrt, AnnexGComplex.ofReal]
  split_ifs with hneg
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, mul_pow, s.signReal_sq, one_mul,
      Real.sq_sqrt (by linarith)]
    push_cast; ring
  · have hpos : 0 ≤ x := not_lt.mp hneg
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpos]

theorem annexGSqrt_conj_ofReal {x : ℝ} (hx : x ≠ 0) (s : ZeroSign) :
    annexGSqrt (AnnexGComplex.ofReal x hx s).conj =
      starRingEnd ℂ (annexGSqrt (AnnexGComplex.ofReal x hx s)) := by
  simp only [annexGSqrt, AnnexGComplex.conj, AnnexGComplex.ofReal, SignedReal.neg]
  split_ifs with hneg
  · simp [ZeroSign.signReal_flip]
  · simp

/-- C99 Annex G `cacosh(z)` on the real axis `x ± 0i`, including lower-bank `x < 1` (check 313). -/
noncomputable def annexGAcoshReal (x : ℝ) (s : ZeroSign) : ℂ :=
  if 1 ≤ x then
    (Real.log (x + Real.sqrt (x ^ 2 - 1)) : ℂ)
  else if -1 ≤ x then
    ((s.signReal * Real.arccos x : ℝ) : ℂ) * Complex.I
  else
    (Real.log (-x + Real.sqrt (x ^ 2 - 1)) : ℂ) + ((s.signReal * Real.pi : ℝ) : ℂ) * Complex.I

theorem annexGAcoshReal_conj (x : ℝ) (s : ZeroSign) :
    annexGAcoshReal x s.flip = starRingEnd ℂ (annexGAcoshReal x s) := by
  unfold annexGAcoshReal
  split_ifs with h1 h2
  · simp
  · simp [ZeroSign.signReal_flip]
  · simp [ZeroSign.signReal_flip]

theorem cosh_annexGAcoshReal (x : ℝ) (s : ZeroSign) :
    Complex.cosh (annexGAcoshReal x s) = (x : ℂ) := by
  unfold annexGAcoshReal
  split_ifs with h1 h2
  · -- x ≥ 1
    have hsq : 0 ≤ x ^ 2 - 1 := by nlinarith
    have hpos : 0 < x + Real.sqrt (x ^ 2 - 1) := by
      have : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
      linarith
    have hinv : (x + Real.sqrt (x ^ 2 - 1))⁻¹ = x - Real.sqrt (x ^ 2 - 1) := by
      have hmul : (x + Real.sqrt (x ^ 2 - 1)) * (x - Real.sqrt (x ^ 2 - 1)) = 1 := by
        nlinarith [Real.sq_sqrt hsq]
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    rw [Complex.cosh, ← Complex.ofReal_exp, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
    push_cast; ring
  · -- -1 ≤ x < 1
    have hle1 : x ≤ 1 := by linarith
    rw [Complex.cosh_mul_I, ← Complex.ofReal_cos]
    cases s with
    | pos => simp [ZeroSign.signReal, Real.cos_arccos h2 hle1]
    | neg => simp [ZeroSign.signReal, Real.cos_neg, Real.cos_arccos h2 hle1]
  · -- x < -1
    have hlt : x < -1 := not_le.mp h2
    have hsq : 0 ≤ x ^ 2 - 1 := by nlinarith
    have hpos : 0 < -x + Real.sqrt (x ^ 2 - 1) := by
      have : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
      linarith
    have hinv : (-x + Real.sqrt (x ^ 2 - 1))⁻¹ = -x - Real.sqrt (x ^ 2 - 1) := by
      have hmul : (-x + Real.sqrt (x ^ 2 - 1)) * (-x - Real.sqrt (x ^ 2 - 1)) = 1 := by
        nlinarith [Real.sq_sqrt hsq]
      exact inv_eq_of_mul_eq_one_right hmul
    have hexp_s : Complex.exp (((s.signReal * Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
      cases s with
      | pos => simp [ZeroSign.signReal, Complex.exp_pi_mul_I]
      | neg =>
        simp only [ZeroSign.signReal, neg_one_mul, Complex.ofReal_neg]
        have : (-(Real.pi : ℂ)) * Complex.I = -(Real.pi * Complex.I) := by ring
        rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
    have hexp_ns : Complex.exp (-(((s.signReal * Real.pi : ℝ) : ℂ) * Complex.I)) = -1 := by
      rw [Complex.exp_neg, hexp_s]; norm_num
    rw [Complex.cosh, Complex.exp_add, neg_add, Complex.exp_add, hexp_s, hexp_ns,
      ← Complex.ofReal_exp, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
    push_cast; ring

theorem annexGAcoshReal_neg_bank_lt_one {x : ℝ} (hx : -1 ≤ x) (hx1 : x < 1) :
    annexGAcoshReal x .neg = -(Real.arccos x : ℂ) * Complex.I := by
  unfold annexGAcoshReal
  rw [if_neg (not_le.mpr hx1), if_pos hx]
  simp [ZeroSign.signReal]

theorem annexGAcoshReal_neg_bank_lt_neg_one {x : ℝ} (hx : x < -1) :
    annexGAcoshReal x .neg =
      (Real.log (-x + Real.sqrt (x ^ 2 - 1)) : ℂ) - (Real.pi : ℂ) * Complex.I := by
  unfold annexGAcoshReal
  rw [if_neg (by linarith), if_neg (not_le.mpr hx)]
  simp [ZeroSign.signReal]
  ring

/-! ### Bridge to `Eml.InverseTrig.annexGCatan` & `annexGCasinh` -/

/-- `catan(±0 + iy)` on `AnnexGComplex` delegates directly to `Eml.InverseTrig.annexGCatan`. -/
noncomputable def annexGAtanImag (reSign : ZeroSign) (y : ℝ) : ℂ :=
  annexGCatan y reSign.toRealZeroSign

/-- `casinh(±0 + iy)` on `AnnexGComplex` delegates directly to `Eml.InverseTrig.annexGCasinh`. -/
noncomputable def annexGAsinhImag (reSign : ZeroSign) (y : ℝ) : ℂ :=
  annexGCasinh y reSign.toRealZeroSign

theorem annexGAtanImag_pos_eq (y : ℝ) :
    annexGAtanImag .pos y = annexGCatan y .pos := rfl

theorem annexGAtanImag_neg_eq (y : ℝ) :
    annexGAtanImag .neg y = annexGCatan y .neg := rfl

theorem annexGAsinhImag_pos_eq (y : ℝ) :
    annexGAsinhImag .pos y = annexGCasinh y .pos := rfl

theorem annexGAsinhImag_neg_eq (y : ℝ) :
    annexGAsinhImag .neg y = annexGCasinh y .neg := rfl

/-! ### C99 Annex G real-axis `catanh`, `casin`, and `cacos` cut rules -/

/-- C99 Annex G G.6.2.3 `catanh(x ± 0i)` on the real axis (`x ≠ ±1`):
    - `|x| < 1`: `½ ln((1 + x)/(1 − x))` (real)
    - `|x| > 1`: `½ ln|(1 + x)/(1 − x)| + s·iπ/2` (`+iπ/2` for `+0i`, `−iπ/2` for `−0i`). -/
noncomputable def annexGAtanhReal (x : ℝ) (s : ZeroSign) : ℂ :=
  if |x| < 1 then
    ((Real.log ((1 + x) / (1 - x)) / 2 : ℝ) : ℂ)
  else
    ((Real.log (|(1 + x) / (1 - x)|) / 2 : ℝ) : ℂ) +
      (((s.signReal * Real.pi / 2 : ℝ) : ℂ) * Complex.I)

theorem annexGAtanhReal_conj (x : ℝ) (s : ZeroSign) :
    star (annexGAtanhReal x s) = annexGAtanhReal x s.flip := by
  unfold annexGAtanhReal
  split_ifs with h
  · simp
  · simp [ZeroSign.signReal_flip]
    ring

theorem annexGAtanhReal_neg {x : ℝ} (s : ZeroSign) :
    annexGAtanhReal (-x) s.flip = -annexGAtanhReal x s := by
  unfold annexGAtanhReal
  rw [abs_neg]
  split_ifs with h
  · have hinv : (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ := by
      rw [inv_div]; ring_nf
    rw [hinv, Real.log_inv]
    push_cast; ring
  · have hinv : |(1 + -x) / (1 - -x)| = (|(1 + x) / (1 - x)|)⁻¹ := by
      rw [← abs_inv, inv_div]; congr 1; ring
    rw [hinv, Real.log_inv, ZeroSign.signReal_flip]
    push_cast; ring

/-- Soundness invariant matching `ball-engine.ts` `applyMeanings`: `Im(catanh(x + 0i)) ≥ 0`
    everywhere on the real axis. -/
theorem annexGAtanhReal_pos_im_nonneg (x : ℝ) :
    0 ≤ (annexGAtanhReal x .pos).im := by
  unfold annexGAtanhReal
  split_ifs
  · simp
  · simp [ZeroSign.signReal]
    linarith [Real.pi_pos]

/-- Symmetric lower-bank invariant: `Im(catanh(x − 0i)) ≤ 0` everywhere on the real axis. -/
theorem annexGAtanhReal_neg_im_nonpos (x : ℝ) :
    (annexGAtanhReal x .neg).im ≤ 0 := by
  unfold annexGAtanhReal
  split_ifs
  · simp
  · simp [ZeroSign.signReal]
    linarith [Real.pi_pos]

/-- `cosh u > 1` for every nonzero real `u`, so `catanh(cosh u + 0i)` takes the `+iπ/2` bank
    (formalizing the `provenAboveOne` `coshArg` rule from check 315). -/
theorem annexGAtanhReal_cosh_pos {u : ℝ} (hu : u ≠ 0) :
    annexGAtanhReal (Real.cosh u) .pos =
      ((Real.log ((Real.cosh u + 1) / (Real.cosh u - 1)) / 2 : ℝ) : ℂ) +
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
  have hgt : 1 < Real.cosh u := by
    rw [Real.cosh_eq]
    have hpos : 0 < Real.exp u := Real.exp_pos u
    have hne : Real.exp u ≠ 1 := by
      intro h
      exact hu (Real.exp_injective (h.trans Real.exp_zero.symm))
    have hsq : 0 < (Real.exp u - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hinv : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
    rw [hinv]
    have hmul : 2 * Real.exp u < (Real.exp u + (Real.exp u)⁻¹) * Real.exp u := by
      rw [add_mul, inv_mul_cancel₀ (ne_of_gt hpos)]
      nlinarith
    have h2 : 2 < Real.exp u + (Real.exp u)⁻¹ := lt_of_mul_lt_mul_right hmul (le_of_lt hpos)
    linarith
  have habs_not : ¬ |Real.cosh u| < 1 := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hdiv_abs : |(1 + Real.cosh u) / (1 - Real.cosh u)| =
      (Real.cosh u + 1) / (Real.cosh u - 1) := by
    have hnum : 0 < Real.cosh u + 1 := by linarith
    have hden : 0 < Real.cosh u - 1 := by linarith
    have hneg : (1 + Real.cosh u) / (1 - Real.cosh u) = -((Real.cosh u + 1) / (Real.cosh u - 1)) := by
      rw [← div_neg]; congr 1 <;> ring
    rw [hneg, abs_neg, abs_of_pos (div_pos hnum hden)]
  unfold annexGAtanhReal
  rw [if_neg habs_not, hdiv_abs]
  simp [ZeroSign.signReal]

theorem tanh_annexGAtanhReal {x : ℝ} (s : ZeroSign) (hx1 : x ≠ 1) (hxm1 : x ≠ -1) :
    Complex.tanh (annexGAtanhReal x s) = (x : ℂ) := by
  have h1mx : (1 - x : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hx1.symm
  have h1px : (1 + x : ℂ) ≠ 0 := by
    have : (1 + x : ℝ) ≠ 0 := by intro h; apply hxm1; linarith
    exact_mod_cast this
  have hratio_ne : ((1 + x : ℝ) / (1 - x : ℝ)) ≠ 0 :=
    div_ne_zero (by intro h; apply hxm1; linarith) (sub_ne_zero.mpr hx1.symm)
  have htanh_exp : ∀ w : ℂ, Complex.exp (2 * w) = ((1 + x : ℂ) / (1 - x : ℂ)) →
      Complex.tanh w = (x : ℂ) := by
    intro w h2w
    have hexp_ne : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
    have hden : Complex.exp (2 * w) + 1 ≠ 0 := by
      rw [h2w]
      have : ((1 + x : ℂ) / (1 - x : ℂ)) + 1 = 2 / (1 - x : ℂ) := by field_simp; ring
      rw [this]
      exact div_ne_zero (by norm_num) h1mx
    have hsq : Complex.exp w * Complex.exp w = Complex.exp (2 * w) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hcosh_ne : Complex.cosh w ≠ 0 := by
      rw [Complex.cosh]
      intro h0
      have h1 : Complex.exp w + Complex.exp (-w) = 0 := by
        have := congrArg (· * 2) h0
        simpa using this
      have h2 : Complex.exp w * (Complex.exp w + Complex.exp (-w)) = 0 := by rw [h1, mul_zero]
      rw [mul_add, hsq, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at h2
      exact hden h2
    have hmul : Complex.tanh w = (Complex.exp (2 * w) - 1) / (Complex.exp (2 * w) + 1) := by
      rw [Complex.tanh, Complex.sinh, Complex.cosh]
      have h2 : (Complex.exp w - Complex.exp (-w)) / 2 / ((Complex.exp w + Complex.exp (-w)) / 2) =
          (Complex.exp w - Complex.exp (-w)) / (Complex.exp w + Complex.exp (-w)) := by
        field_simp
      rw [h2]
      have hnum_eq : Complex.exp w * (Complex.exp w - Complex.exp (-w)) = Complex.exp (2 * w) - 1 := by
        rw [mul_sub, hsq, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have hden_eq : Complex.exp w * (Complex.exp w + Complex.exp (-w)) = Complex.exp (2 * w) + 1 := by
        rw [mul_add, hsq, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [← hnum_eq, ← hden_eq, mul_div_mul_left _ _ hexp_ne]
    rw [hmul, h2w]
    field_simp
    ring
  apply htanh_exp
  unfold annexGAtanhReal
  split_ifs with h
  · have hpos : 0 < (1 + x) / (1 - x) := by
      rcases abs_lt.mp h with ⟨hlo, hhi⟩
      exact div_pos (by linarith) (by linarith)
    have h2 : (2 : ℂ) * ((Real.log ((1 + x) / (1 - x)) / 2 : ℝ) : ℂ) =
        ((Real.log ((1 + x) / (1 - x)) : ℝ) : ℂ) := by push_cast; ring
    rw [h2, ← Complex.ofReal_exp, Real.exp_log hpos]
    push_cast; rfl
  · have hneg : (1 + x) / (1 - x) < 0 := by
      have hge : 1 ≤ |x| := not_lt.mp h
      rcases le_abs.mp hge with h1 | h2
      · have hgt : 1 < x := lt_of_le_of_ne h1 hx1.symm
        exact div_neg_of_pos_of_neg (by linarith) (by linarith)
      · have hlt : x < -1 := lt_of_le_of_ne (by linarith) hxm1
        exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hpos : 0 < |(1 + x) / (1 - x)| := abs_pos.mpr hratio_ne
    have h2 : (2 : ℂ) * (((Real.log (|(1 + x) / (1 - x)|) / 2 : ℝ) : ℂ) +
          (((s.signReal * Real.pi / 2 : ℝ) : ℂ) * Complex.I)) =
        ((Real.log (|(1 + x) / (1 - x)|) : ℝ) : ℂ) +
          (((s.signReal * Real.pi : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    have hexp_s : Complex.exp ((((s.signReal * Real.pi : ℝ) : ℂ) * Complex.I)) = -1 := by
      cases s with
      | pos => simp [ZeroSign.signReal, Complex.exp_pi_mul_I]
      | neg =>
        simp only [ZeroSign.signReal, neg_one_mul, Complex.ofReal_neg]
        have : (-(Real.pi : ℂ)) * Complex.I = -(Real.pi * Complex.I) := by ring
        rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
    rw [h2, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hpos, hexp_s,
      abs_of_neg hneg]
    push_cast; ring

/-- C99 Annex G G.6.2.2 `casin(x ± 0i)` on the real axis:
    - `|x| ≤ 1`: `arcsin(x)` (real)
    - `x > 1`: `π/2 + s·i·arcosh(x)`
    - `x < −1`: `−π/2 + s·i·arcosh(−x)`. -/
noncomputable def annexGAsinReal (x : ℝ) (s : ZeroSign) : ℂ :=
  if 1 < x then
    ((Real.pi / 2 : ℝ) : ℂ) + ((s.signReal * Real.log (x + Real.sqrt (x ^ 2 - 1)) : ℝ) : ℂ) * Complex.I
  else if x < -1 then
    -((Real.pi / 2 : ℝ) : ℂ) + ((s.signReal * Real.log (-x + Real.sqrt (x ^ 2 - 1)) : ℝ) : ℂ) * Complex.I
  else
    (Real.arcsin x : ℂ)

/-- C99 Annex G G.6.2.1 `cacos(x ± 0i) = π/2 − casin(x ± 0i)` on the real axis. -/
noncomputable def annexGAcosReal (x : ℝ) (s : ZeroSign) : ℂ :=
  ((Real.pi / 2 : ℝ) : ℂ) - annexGAsinReal x s

theorem annexGAcosReal_eq_half_pi_sub (x : ℝ) (s : ZeroSign) :
    annexGAcosReal x s = ((Real.pi / 2 : ℝ) : ℂ) - annexGAsinReal x s := rfl

theorem annexGAsinReal_conj (x : ℝ) (s : ZeroSign) :
    star (annexGAsinReal x s) = annexGAsinReal x s.flip := by
  unfold annexGAsinReal
  split_ifs
  · simp [ZeroSign.signReal_flip]
  · simp [ZeroSign.signReal_flip]
  · simp

theorem annexGAcosReal_conj (x : ℝ) (s : ZeroSign) :
    star (annexGAcosReal x s) = annexGAcosReal x s.flip := by
  unfold annexGAcosReal
  rw [star_sub, annexGAsinReal_conj]
  simp

theorem annexGAsinReal_neg (x : ℝ) (s : ZeroSign) :
    annexGAsinReal (-x) s.flip = -annexGAsinReal x s := by
  unfold annexGAsinReal
  by_cases h1 : 1 < x
  · have hn1 : ¬ 1 < -x := by linarith
    have hn2 : -x < -1 := by linarith
    rw [if_pos h1, if_neg hn1, if_pos hn2]
    simp [ZeroSign.signReal_flip]
    ring
  · by_cases h2 : x < -1
    · have hn1 : 1 < -x := by linarith
      rw [if_neg h1, if_pos h2, if_pos hn1]
      simp [ZeroSign.signReal_flip]
      ring
    · have hn1 : ¬ 1 < -x := by linarith
      have hn2 : ¬ -x < -1 := by linarith
      rw [if_neg h1, if_neg h2, if_neg hn1, if_neg hn2, Real.arcsin_neg]
      push_cast; ring

theorem sin_annexGAsinReal (x : ℝ) (s : ZeroSign) :
    Complex.sin (annexGAsinReal x s) = (x : ℂ) := by
  unfold annexGAsinReal
  split_ifs with h1 h2
  · have hsq : 0 ≤ x ^ 2 - 1 := by nlinarith
    have hpos : 0 < x + Real.sqrt (x ^ 2 - 1) := by
      have : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
      linarith
    have hinv : (x + Real.sqrt (x ^ 2 - 1))⁻¹ = x - Real.sqrt (x ^ 2 - 1) := by
      have hmul : (x + Real.sqrt (x ^ 2 - 1)) * (x - Real.sqrt (x ^ 2 - 1)) = 1 := by
        nlinarith [Real.sq_sqrt hsq]
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    have hpi : ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by push_cast; rfl
    rw [hpi, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, one_mul, zero_mul, add_zero,
      Complex.cos_mul_I]
    cases s with
    | pos =>
      simp only [ZeroSign.signReal, one_mul]
      rw [Complex.cosh, ← Complex.ofReal_exp, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
      push_cast; ring
    | neg =>
      simp only [ZeroSign.signReal, neg_one_mul, Complex.ofReal_neg, Complex.cosh_neg]
      rw [Complex.cosh, ← Complex.ofReal_exp, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
      push_cast; ring
  · have hsq : 0 ≤ x ^ 2 - 1 := by nlinarith
    have hpos : 0 < -x + Real.sqrt (x ^ 2 - 1) := by
      have : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
      linarith
    have hinv : (-x + Real.sqrt (x ^ 2 - 1))⁻¹ = -x - Real.sqrt (x ^ 2 - 1) := by
      have hmul : (-x + Real.sqrt (x ^ 2 - 1)) * (-x - Real.sqrt (x ^ 2 - 1)) = 1 := by
        nlinarith [Real.sq_sqrt hsq]
      exact inv_eq_of_mul_eq_one_right hmul
    have hpi : -((Real.pi / 2 : ℝ) : ℂ) = -((Real.pi : ℂ) / 2) := by push_cast; rfl
    rw [hpi, Complex.sin_add, Complex.sin_neg, Complex.sin_pi_div_two, Complex.cos_neg,
      Complex.cos_pi_div_two, zero_mul, add_zero, Complex.cos_mul_I]
    cases s with
    | pos =>
      simp only [ZeroSign.signReal, one_mul, neg_one_mul]
      rw [Complex.cosh, ← Complex.ofReal_exp, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
      push_cast; ring
    | neg =>
      simp only [ZeroSign.signReal, neg_one_mul, Complex.ofReal_neg, Complex.cosh_neg]
      rw [Complex.cosh, ← Complex.ofReal_exp, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
      push_cast; ring
  · have hlo : -1 ≤ x := not_lt.mp h2
    have hhi : x ≤ 1 := not_lt.mp h1
    rw [← Complex.ofReal_sin, Real.sin_arcsin hlo hhi]

theorem cos_annexGAcosReal (x : ℝ) (s : ZeroSign) :
    Complex.cos (annexGAcosReal x s) = (x : ℂ) := by
  unfold annexGAcosReal
  have hpi : ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by push_cast; rfl
  rw [hpi, Complex.cos_pi_div_two_sub, sin_annexGAsinReal]

end Eml.AnnexGZero
