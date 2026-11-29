/-
  The calculator's `min` and `max`, proved for real inputs (`abs` is in `Eml.AppMore`).

  With variable operands the compiler builds (`lib/eml/library.ts`, `tAbsReal`, `tMinReal`,
  `tMaxReal`)

    min x y = ((x + y) − √((x − y)²)) · ½        16 681 tokens
    max x y = ((x + y) + √((x − y)²)) · ½        16 771 tokens

  `|z|` of a complex `z` is not an EML function: it is analytic nowhere, and a word is analytic
  away from its cuts. So these are for real inputs; the calculator refuses a value with a proved
  imaginary part. The words are built with `subst`, as in `Eml.AppAsin`.

  * `min_real_correct`, `max_real_correct`: `min x y` and `max x y` on reals, up to the sign of zero.

  Zero `sorry`, zero custom axioms.
-/
import Eml.AppMore

namespace Eml.AppMinMax

open Eml Eml.DirectedInf Eml.AppSub Eml.AppOps

theorem sqrt_mul_self_ofReal' (r : ℝ) : ((r : ℂ) * (r : ℂ)) ^ ((1 : ℂ) / 2) = ((|r| : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, cpow_half_ofReal_nonneg (mul_self_nonneg r), Real.sqrt_mul_self_eq_abs]

/-- `√((x − y)²)`. -/
def absDiffToks : List Tok := sqrtW (sqW (subW [.x] [.y]))

/-- `min(x, y)`, 16 681 tokens. -/
def minToks : List Tok := mulW (subW (addW [.x] [.y]) absDiffToks) halfToks

/-- `max(x, y)`, 16 771 tokens. -/
def maxToks : List Tok := mulW (addW (addW [.x] [.y]) absDiffToks) halfToks

theorem pushes_absDiff (x y : EmlDir) :
    Computes x y absDiffToks (dirEmlSqrt (dirEmlMul (appSub x y) (appSub x y))) :=
  Computes.sqrtW (Computes.sqW (Computes.subW (computes_x x y) (computes_y x y)))

theorem minToks_eval (x y : EmlDir) :
    evalTok (.finite 1) x y dirEml minToks [] =
      some [dirEmlMul (appSub (appAdd x y) (dirEmlSqrt (dirEmlMul (appSub x y) (appSub x y))))
        dirCHalf] :=
  Computes.mulW (Computes.subW (Computes.addW (computes_x x y) (computes_y x y)) (pushes_absDiff x y))
    (halfToks_eval x y)

theorem maxToks_eval (x y : EmlDir) :
    evalTok (.finite 1) x y dirEml maxToks [] =
      some [dirEmlMul (appAdd (appAdd x y) (dirEmlSqrt (dirEmlMul (appSub x y) (appSub x y))))
        dirCHalf] :=
  Computes.mulW (Computes.addW (Computes.addW (computes_x x y) (computes_y x y)) (pushes_absDiff x y))
    (halfToks_eval x y)

/-- **`min x y` on real inputs is `min x y`** (up to the sign of zero). -/
theorem min_real_correct (a b : ℝ) :
    valueOf (evalTok (.finite 1) (.finite (a : ℂ)) (.finite (b : ℂ)) dirEml minToks []) =
      some ((min a b : ℝ) : ℂ) := by
  rw [minToks_eval, appSub_finite, dirEmlMul_self, dirEmlSqrt_all, appAdd_finite, appSub_finite,
    dirCHalf_eq]
  show toC (dirEmlMul (.finite _) (.finite _)) = _
  rw [toC_dirEmlMul, ← Complex.ofReal_sub, sqrt_mul_self_ofReal']
  congr 1
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]
    push_cast
    ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    push_cast
    ring

/-- **`max x y` on real inputs is `max x y`** (up to the sign of zero). -/
theorem max_real_correct (a b : ℝ) :
    valueOf (evalTok (.finite 1) (.finite (a : ℂ)) (.finite (b : ℂ)) dirEml maxToks []) =
      some ((max a b : ℝ) : ℂ) := by
  rw [maxToks_eval, appSub_finite, dirEmlMul_self, dirEmlSqrt_all, appAdd_finite, appAdd_finite,
    dirCHalf_eq]
  show toC (dirEmlMul (.finite _) (.finite _)) = _
  rw [toC_dirEmlMul, ← Complex.ofReal_sub, sqrt_mul_self_ofReal']
  congr 1
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]
    push_cast
    ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]
    push_cast
    ring

end Eml.AppMinMax
