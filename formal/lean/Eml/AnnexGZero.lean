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

end Eml.AnnexGZero
