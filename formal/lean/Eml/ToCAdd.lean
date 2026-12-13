import Eml.ToCSqrt
import Eml.ToCClean

namespace Eml
open Eml Eml.DirectedInf Eml.AppSub Eml.AppOps
set_option linter.unnecessarySeqFocus false


/-- `shortSub H v` sees `H` and `v` only through `exp`. -/
theorem shortSub_congr {H H' v v' : EmlDir} (hH : dirExp H = dirExp H') (hv : dirExp v = dirExp v') :
    shortSub H v = shortSub H' v' := by
  unfold shortSub dirEml
  rw [dirEmlExp_eq, dirEmlExp_eq, hH, hv]

theorem toC_mul_of_toC {u w : EmlDir} {p q : ℂ} (hu : toC u = some p) (hw : toC w = some q) :
    toC (dirEmlMul u w) = some (p * q) := by
  rcases toC_eq hu with rfl | ⟨rfl, rfl⟩ <;> rcases toC_eq hw with rfl | ⟨rfl, rfl⟩
  · exact toC_dirEmlMul p q
  · rw [mul_zero]; exact toC_dirEmlMul_negZero p
  · rw [dirEmlMul_negZero_left]; exact toC_dirEmlMul 0 q
  · rw [dirEmlMul_negZero_left, mul_zero]; exact toC_dirEmlMul_negZero 0

theorem sqrt_of_toC {u : EmlDir} {p : ℂ} (hu : toC u = some p) :
    dirEmlSqrt u = .finite (p ^ ((1 : ℂ) / 2)) := by
  rcases toC_eq hu with rfl | ⟨rfl, rfl⟩
  · exact dirEmlSqrt_all p
  · rw [dirEmlSqrt_negZero', Complex.zero_cpow (by norm_num)]

theorem toC_div_of_toC {u : EmlDir} {p κ : ℂ} (hu : toC u = some p) (hκ : κ ≠ 0) :
    toC (dirEmlDiv u (.finite κ)) = some (p / κ) := by
  rcases toC_eq hu with rfl | ⟨rfl, rfl⟩
  · exact toC_dirEmlDiv p hκ
  · rw [zero_div]; exact toC_dirEmlDiv_negZero_left hκ

theorem toC_dirSub_finite {Z : EmlDir} {z : ℂ} (hZ : toC Z = some z) (l : ℂ) :
    toC (dirSub Z (.finite l)) = some (z - l) := by
  rcases toC_eq hZ with rfl | ⟨rfl, rfl⟩
  · rfl
  · by_cases hl : l = 0
    · subst hl; simp [dirSub, toC]
    · simp [dirSub, hl, toC]

theorem toC_shortSub {H v : EmlDir} {h β : ℂ} (hH : toC (dirExp H) = some h) (hv : toC v = some β) :
    toC (shortSub H v) = some (h - lowerLog (Complex.exp β)) := by
  unfold shortSub dirEml
  rw [dirEmlExp_eq, dirExp_of_toC hv]
  simp only [dirLowerLog, if_neg (Complex.exp_ne_zero β)]
  exact toC_dirSub_finite hH _

/-- `iπ · T` depends only on `toC T` (`iπ · (−0) = +0`, landed). -/
theorem mul_ipi_of_toC {T : EmlDir} {t : ℂ} (hT : toC T = some t) :
    dirEmlMul (.finite (Real.pi * Complex.I)) T = .finite (Real.pi * Complex.I * t) := by
  have hc_re : ((Real.pi : ℂ) * Complex.I).re = 0 := by simp
  have hc_ne : (Real.pi : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rcases toC_eq hT with rfl | ⟨rfl, rfl⟩
  · exact dirEmlMul_eq hc_ne (le_of_eq hc_re.symm) t
  · rw [dirEmlMul_ipi_negZero, mul_zero]

/-- Scaled `x − y` is `a − b` when neither operand is `−0`.
A `−0` minuend and a zero subtrahend return `−0`, not `.finite 0`. -/
theorem appSub_of_toC {v w : EmlDir} {a b : ℂ}
    (hv : toC v = some a) (hw : toC w = some b)
    (hv0 : v ≠ .negZero) (hw0 : w ≠ .negZero) :
    appSub v w = .finite (a - b) := by
  rw [toC_finite hv hv0, toC_finite hw hw0, appSub_finite]

/-- Scaled `x + y` is `a + b` when neither operand is `−0`.
A `−0` left addend and a zero right addend return `−0`, not `.finite 0`. -/
theorem appAdd_of_toC {v w : EmlDir} {a b : ℂ}
    (hv : toC v = some a) (hw : toC w = some b)
    (hv0 : v ≠ .negZero) (hw0 : w ≠ .negZero) :
    appAdd v w = .finite (a + b) := by
  rw [toC_finite hv hv0, toC_finite hw hw0, appAdd_finite]

theorem sub_correct_toC' {v w : EmlDir} {a b : ℂ}
    (hv : toC v = some a) (hw : toC w = some b)
    (hv0 : v ≠ .negZero) (hw0 : w ≠ .negZero) :
    evalTok (.finite 1) v w dirEml appSubToks [] = some [.finite (a - b)] := by
  rw [appSubToks_eval, appSub_of_toC hv hw hv0 hw0]

theorem add_correct_toC' {v w : EmlDir} {a b : ℂ}
    (hv : toC v = some a) (hw : toC w = some b)
    (hv0 : v ≠ .negZero) (hw0 : w ≠ .negZero) :
    evalTok (.finite 1) v w dirEml addToks [] = some [.finite (a + b)] := by
  rw [addToks_eval, appAdd_of_toC hv hw hv0 hw0]

theorem sub_correct_toC {v w : EmlDir} {a b : ℂ}
    (hv : toC v = some a) (hw : toC w = some b)
    (hv0 : v ≠ .negZero) (hw0 : w ≠ .negZero) :
    evalTok (.finite 1) v w dirEml appSubToks [] = some [.finite (a - b)] :=
  sub_correct_toC' hv hw hv0 hw0

theorem add_correct_toC {v w : EmlDir} {a b : ℂ}
    (hv : toC v = some a) (hw : toC w = some b)
    (hv0 : v ≠ .negZero) (hw0 : w ≠ .negZero) :
    evalTok (.finite 1) v w dirEml addToks [] = some [.finite (a + b)] :=
  add_correct_toC' hv hw hv0 hw0
end Eml
