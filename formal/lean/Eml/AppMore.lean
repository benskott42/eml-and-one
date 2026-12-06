/-
  The calculator's `avg`, `hypot`, `log(b, x)` and `abs` keys, proved.

  With variable operands the compiler builds

    avg(x, y)   = (x + y) · ½                  699 tokens
    hypot(x, y) = √(x · x + y · y)              921 tokens
    log(y, x)   = ln x / ln y                    29 tokens
    abs(x)      = −(−√(x · x))                   119 tokens

  from the proved `x + y`, `mul`, `sqrt`, `ln`, `div` words and the `½` word, built here with
  `Tok.subst` (`Eml.AppWords`). `APP_WORDS` in `lib/eml/export.ts` holds each word; the Lean
  bridge checks it equals the list built here.

  * `avg_correct`: `(a + b)/2`, up to the sign of zero.
  * `hypot_correct`: exactly the principal `(a² + b²)^(1/2)` for every input;
    `hypot_real_correct`: `√(x² + y²)` on reals.
  * `logBase_correct`: `log a / log b` for `a, b ≠ 0` and `log b ≠ 0`.
  * `abs_correct`: the principal `√(a · a)` (that is `±a`) for every input. The word is
    that value twice negated, so the gates are unchanged. The ball engine reads the shape
    as the real modulus; this theorem is about the gates.
    `abs_real_correct`: `|x|` on reals. `|z|` of a complex `z` is not an EML function: it is
    analytic nowhere, and a word is analytic away from its cuts.

  Zero `sorry`, zero custom axioms.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Eml.AppWords
import Eml.ToCClean

namespace Eml.AppOps

open Eml Eml.DirectedInf Eml.AppSub

theorem dirEmlMul_self (a : ℂ) : dirEmlMul (.finite a) (.finite a) = .finite (a * a) := by
  by_cases ha : a = 0
  · subst ha
    rw [dirEmlMul_zero_zero, mul_zero]
  · exact dirEmlMul_eq_of_ne_zero ha ha

/-- `avg(x, y)`, 699 tokens. -/
def avgToks : List Tok := mulW (addW [.x] [.y]) halfToks
/-- `hypot(x, y)`, 921 tokens. -/
def hypotToks : List Tok := sqrtW (addW (sqW [.x]) (sqW [.y]))
/-- `log(y, x)`, 29 tokens: log base `y` of `x`. -/
def logBaseToks : List Tok := divW (lnW [.x]) (lnW [.y])
/-- `abs(x)`, 119 tokens: −(−√(x · x)). -/
def absToks : List Tok := negW (negW (sqrtW (sqW [.x])))

theorem avgToks_eval (x y : EmlDir) :
    evalTok (.finite 1) x y dirEml avgToks [] = some [dirEmlMul (appAdd x y) dirCHalf] :=
  Computes.mulW (Computes.addW (computes_x x y) (computes_y x y)) (halfToks_eval x y)

theorem hypotToks_eval (x y : EmlDir) :
    evalTok (.finite 1) x y dirEml hypotToks [] =
      some [dirEmlSqrt (appAdd (dirEmlMul x x) (dirEmlMul y y))] :=
  Computes.sqrtW (Computes.addW (Computes.sqW (computes_x x y)) (Computes.sqW (computes_y x y)))

theorem logBaseToks_eval (x y : EmlDir) :
    evalTok (.finite 1) x y dirEml logBaseToks [] = some [dirEmlDiv (dirEmlLn x) (dirEmlLn y)] :=
  Computes.divW (Computes.lnW (computes_x x y)) (Computes.lnW (computes_y x y))

theorem absToks_eval (x y : EmlDir) :
    evalTok (.finite 1) x y dirEml absToks [] =
      some [dirEmlMul dirCNegOne (dirEmlMul dirCNegOne (dirEmlSqrt (dirEmlMul x x)))] :=
  Computes.negW (Computes.negW (Computes.sqrtW (Computes.sqW (computes_x x y))))

/-- **`avg(x, y)`** is `(a + b) / 2`, up to the sign of zero. -/
theorem avg_correct (a b : ℂ) :
    valueOf (evalTok (.finite 1) (.finite a) (.finite b) dirEml avgToks []) = some ((a + b) / 2) := by
  rw [avgToks_eval, appAdd_finite, dirCHalf_eq]
  show toC (dirEmlMul (.finite _) (.finite _)) = _
  rw [toC_dirEmlMul]
  congr 1
  ring

/-- **`hypot(x, y)`** is exactly the principal `(a² + b²)^(1/2)`, for all inputs. -/
theorem hypot_correct (a b : ℂ) :
    evalTok (.finite 1) (.finite a) (.finite b) dirEml hypotToks [] =
      some [.finite ((a * a + b * b) ^ ((1 : ℂ) / 2))] := by
  rw [hypotToks_eval, dirEmlMul_self, dirEmlMul_self, appAdd_finite, dirEmlSqrt_all]

theorem cpow_half_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) ^ ((1 : ℂ) / 2)) = (Real.sqrt r : ℂ) := by
  rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hr,
    ← Real.sqrt_eq_rpow]

/-- **`hypot(x, y)` on reals is `√(x² + y²)`.** -/
theorem hypot_real_correct (x y : ℝ) :
    evalTok (.finite 1) (.finite (x : ℂ)) (.finite (y : ℂ)) dirEml hypotToks [] =
      some [.finite (Real.sqrt (x * x + y * y) : ℂ)] := by
  rw [hypot_correct, ← cpow_half_ofReal_nonneg (add_nonneg (mul_self_nonneg x) (mul_self_nonneg y))]
  push_cast
  rfl

/-- **`log(b, x)`** (here `log(y, x)`) is `log a / log b` for `a, b ≠ 0` and `log b ≠ 0`. -/
theorem logBase_correct {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hlog : Complex.log b ≠ 0) :
    valueOf (evalTok (.finite 1) (.finite a) (.finite b) dirEml logBaseToks []) =
      some (Complex.log a / Complex.log b) := by
  rw [logBaseToks_eval, dirEmlLn_finite_ne_zero ha, dirEmlLn_finite_ne_zero hb]
  exact toC_dirEmlDiv _ hlog

/-- The `abs` gates are the principal `√(a · a)` for every complex `a` (`±a`). -/
theorem abs_correct (a y : ℂ) :
    valueOf (evalTok (.finite 1) (.finite a) (.finite y) dirEml absToks []) =
      some ((a * a) ^ ((1 : ℂ) / 2)) := by
  set z : ℂ := (a * a) ^ ((1 : ℂ) / 2)
  rw [absToks_eval, dirEmlMul_self, dirEmlSqrt_all, dirCNegOne_eq_negOne]
  change toC (dirEmlMul (.finite (-1)) (dirEmlMul (.finite (-1)) (.finite z))) = some z
  by_cases hz : z = 0
  · subst hz
    rw [dirEmlMul_negOne_zero, Eml.toC_dirEmlMul_negZero]
  · have hinner : dirEmlMul (.finite (-1)) (.finite z) = .finite ((-1) * z) :=
      dirEmlMul_eq_of_ne_zero (by norm_num) hz
    rw [hinner]
    have hnz : (-1) * z ≠ 0 := mul_ne_zero (by norm_num) hz
    rw [dirEmlMul_eq_of_ne_zero (by norm_num) hnz]
    simp [toC, neg_mul, neg_neg]

/-- **`abs x` on a real input is `|x|`.** -/
theorem abs_real_correct (x : ℝ) (y : ℂ) :
    valueOf (evalTok (.finite 1) (.finite (x : ℂ)) (.finite y) dirEml absToks []) =
      some ((|x| : ℝ) : ℂ) := by
  rw [abs_correct, ← Complex.ofReal_mul, cpow_half_ofReal_nonneg (mul_self_nonneg x),
    Real.sqrt_mul_self_eq_abs]

end Eml.AppOps
