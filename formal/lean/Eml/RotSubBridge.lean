/-
  Bridge theorem for the unscaled rotation exactly as the compiler builds it.

  `lib/eml/lowering.ts`, `rotSub(a, b)`:

    turned = subOfExp(rawMul(c, subOfExp(a, b)), rawMul(c, subOfExp(b, b)))
    rawDiv(turned, c),                                   c = the K 21 word for `iπ`

  `subOfExp(u, v)` has two shapes. When `u` is the node `E(H, 1)` it builds `eml(H, exp v)`
  (`shortSub H v`); otherwise it builds `eml(ln u, exp v)` (`dirRawSub u v`). The choice is
  made separately for `a` and for `b`, so there are four words. The outer call always takes
  the first shape, because a `mul` word ends in `exp`.

  `rotWord_correct`: each of the four words evaluates in `EmlDir` to `.finite (p − q)`
  whenever the operands' values are `p` and `q`, each finite or `−0`. This includes `q = 0`,
  `p = q`, and `−0` on either side. A zero result is `+0` (`.finite 0`), never `−0`.

  Not covered: infinite or `nan` operands, the sign of a zero in one component of a complex
  value (`EmlDir` has one `−0`, a real one), `rawDiv`'s rewrites for other divisors, the
  scaled circuit's callers, and floating-point or ball rounding.

  Zero `sorry`, zero custom axioms.
-/
import Eml.AppAsin
import Eml.ToCAdd

namespace Eml.RotSubBridge

open Eml Eml.DirectedInf Eml.AppSub Eml.AppOps Eml.AppAsin

/-! ### The two shapes of `subOfExp` -/

/-- The value of an operand: `exp H` when its node is `E(H, 1)` (`isExp`), else the value. -/
noncomputable def opValue (isExp : Bool) (v : EmlDir) : EmlDir :=
  if isExp then dirEmlExp v else v

/-- `subOfExp(u, v)`: `first` is `H` when `isExp`, else `u` itself. -/
noncomputable def subOfExp (isExp : Bool) (first v : EmlDir) : EmlDir :=
  if isExp then shortSub first v else dirRawSub first v

/-- `ln` then `exp` gives back a finite value and `−0`. -/
theorem dirExp_dirEmlLn_of_toC {u : EmlDir} {w : ℂ} (h : toC u = some w) :
    dirExp (dirEmlLn u) = u := by
  rcases toC_eq h with rfl | ⟨rfl, -⟩
  · exact dirExp_dirEmlLn_finite w
  · rw [Eml.AppOps.dirEmlLn_negZero]
    simp [dirExp]

/-- Both shapes are the raw subtraction of the operands' values. The condition is on
    `exp H`, not on `H`, which may be a directed infinity. -/
theorem subOfExp_eq (isExp : Bool) (first v : EmlDir) {w : ℂ}
    (h : toC (opValue isExp first) = some w) :
    subOfExp isExp first v = dirRawSub (opValue isExp first) v := by
  cases isExp with
  | false => rfl
  | true =>
    simp only [opValue, subOfExp, if_true] at h ⊢
    have hl := dirExp_dirEmlLn_of_toC h
    rw [dirEmlExp_eq first] at hl ⊢
    unfold shortSub dirRawSub dirEml
    rw [hl]

/-! ### Signed zero -/

/-- The subtrahend is read only through `exp`, so `−0` there is `0`. -/
theorem dirRawSub_right_of_toC (u : EmlDir) {v : EmlDir} {b : ℂ} (h : toC v = some b) :
    dirRawSub u v = dirRawSub u (.finite b) := by
  rcases toC_eq h with rfl | ⟨rfl, rfl⟩
  · rfl
  · unfold dirRawSub
    rw [dirEmlExp_eq .negZero, dirEmlExp_eq (.finite 0)]
    simp [dirExp]

/-- `iπ · raw(−0, b) = iπ · raw(0, b)`, although `raw(−0, b)` can itself be `−0`. -/
theorem dirEmlMul_ipi_raw_of_toC {u : EmlDir} {a : ℂ} (h : toC u = some a) (b : ℂ) :
    dirEmlMul (.finite (Real.pi * Complex.I)) (dirRawSub u (.finite b)) =
      dirEmlMul (.finite (Real.pi * Complex.I)) (dirRawSub (.finite a) (.finite b)) := by
  rcases toC_eq h with rfl | ⟨rfl, rfl⟩
  · rfl
  by_cases hb : lowerLog (Complex.exp b) = 0
  · have hneg : dirRawSub .negZero (.finite b) = .negZero := by
      unfold dirRawSub
      rw [Eml.AppOps.dirEmlLn_negZero, dirEmlExp_eq]
      simp [dirEml, dirExp, dirLowerLog, dirSub, Complex.exp_ne_zero, hb]
    have hpos : dirRawSub (.finite 0) (.finite b) = .finite 0 := by
      rw [dirRawSub_eq]
      rw [lowerLog_exp_eq_sub_unwind] at hb
      congr 1
      linear_combination -hb
    rw [hneg, hpos, dirEmlMul_ipi_negZero,
      dirEmlMul_eq (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) (by simp), mul_zero]
  · rw [dirRawSub_negZero_left b hb]

/-- The unscaled rotation `appRot` ignores the sign of a zero operand, on both sides. -/
theorem appRot_of_toC {u v : EmlDir} {a b : ℂ} (hu : toC u = some a) (hv : toC v = some b) :
    appRot u v = .finite (a - b) := by
  have hq : dirEmlMul dirCIpi (dirRawSub v v) =
      dirEmlMul dirCIpi (dirRawSub (.finite b) (.finite b)) := by
    rw [dirRawSub_right_of_toC v hv, dirCIpi_eq]
    exact dirEmlMul_ipi_raw_of_toC hv b
  have hp : dirExp (mulBody dirCIpi (dirRawSub u v)) =
      dirExp (mulBody dirCIpi (dirRawSub (.finite a) (.finite b))) := by
    rw [← dirEmlExp_eq, ← dirEmlExp_eq]
    show dirEmlMul dirCIpi (dirRawSub u v) = dirEmlMul dirCIpi (dirRawSub (.finite a) (.finite b))
    rw [dirRawSub_right_of_toC u hv, dirCIpi_eq]
    exact dirEmlMul_ipi_raw_of_toC hu b
  rw [← appRot_finite a b]
  unfold appRot
  rw [hq, shortSub_congr hp rfl]

/-! ### The compiled word -/

/-- The compiler's `rotSub`. For each operand, `a`/`b` is `H` when its flag says the node is
    `E(H, 1)`, and the operand's own value otherwise. -/
noncomputable def compiledRot (aExp bExp : Bool) (a b : EmlDir) : EmlDir :=
  dirEmlDiv
    (shortSub (mulBody dirCIpi (subOfExp aExp a (opValue bExp b)))
      (dirEmlMul dirCIpi (subOfExp bExp b (opValue bExp b))))
    dirCIpi

theorem compiledRot_eq (aExp bExp : Bool) (a b : EmlDir) {p q : ℂ}
    (ha : toC (opValue aExp a) = some p) (hb : toC (opValue bExp b) = some q) :
    compiledRot aExp bExp a b = .finite (p - q) := by
  unfold compiledRot
  rw [subOfExp_eq aExp a _ ha, subOfExp_eq bExp b _ hb]
  exact appRot_of_toC ha hb

/-- Tokens of an operand node. -/
def opWord (isExp : Bool) (w : List Tok) : List Tok :=
  if isExp then expW w else w

/-- Tokens of `subOfExp`. -/
def subOfExpW (isExp : Bool) (first v : List Tok) : List Tok :=
  if isExp then shortSubW first v else rawSubW first v

/-- Tokens of the compiler's `rotSub`, with `ipiToks` the K 21 word. -/
def rotWord (aExp bExp : Bool) (a b : List Tok) : List Tok :=
  divW
    (shortSubW (mulBodyW ipiToks (subOfExpW aExp a (opWord bExp b)))
      (mulW ipiToks (subOfExpW bExp b (opWord bExp b))))
    ipiToks

section Words

variable {x y va vb : EmlDir} {a b : List Tok}

theorem computes_opWord (isExp : Bool) (ha : Computes x y a va) :
    Computes x y (opWord isExp a) (opValue isExp va) := by
  cases isExp with
  | false => exact ha
  | true => exact ha.expW

theorem computes_subOfExpW (isExp : Bool) (ha : Computes x y a va) (hb : Computes x y b vb) :
    Computes x y (subOfExpW isExp a b) (subOfExp isExp va vb) := by
  cases isExp with
  | false => exact ha.rawSubW hb
  | true => exact ha.shortSubW hb

/-- **Each of the four compiled `rotSub` words evaluates to `p − q`** when its operands
    evaluate to `p` and `q`, each finite or `−0`. -/
theorem rotWord_correct (aExp bExp : Bool) {p q : ℂ}
    (ha : Computes x y a va) (hb : Computes x y b vb)
    (hp : toC (opValue aExp va) = some p) (hq : toC (opValue bExp vb) = some q) :
    Computes x y (rotWord aExp bExp a b) (.finite (p - q)) := by
  have hv := computes_opWord bExp hb
  have h : Computes x y (rotWord aExp bExp a b) (compiledRot aExp bExp va vb) :=
    ((((pushes_ipi x y).mulBodyW (computes_subOfExpW aExp ha hv)).shortSubW
      ((pushes_ipi x y).mulW (computes_subOfExpW bExp hb hv))).divW (pushes_ipi x y))
  rwa [compiledRot_eq aExp bExp va vb hp hq] at h

end Words

end Eml.RotSubBridge
