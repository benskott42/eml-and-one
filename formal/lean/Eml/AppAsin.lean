/-
  The calculator's own `arcsin`, `arccos` and `arsinh` circuits, proved.

  With a variable operand the compiler builds (`lib/eml/library.ts`, `tArcsin`, `tArccos`,
  `tArsinh`)

    S        = √(1 − x) · √(1 + x)          (`1 − x` as `(−1)·(x − 1)`; `x ∓ 1` the short words)
    z        = Log(i·x + S) + 10i            (the unscaled rotation)
    σ        = √(z · z) / z                  (`csgn`, ±1)
    arcsin x = (−i · σ) · Log(σ · (i·x) + S)    24 503 tokens
    arccos x = π/2 − arcsin x                   319 227 tokens
    arsinh x = −i · arcsin(i · x)               38 197 tokens

  These words are too long to write out token by token, so here they are built from the
  proved words: `Tok.subst` puts a word in for a variable, and `Computes.subst` (`Eml.AppWords`) evaluates the result
  from the pieces. The Lean bridge checks that the lists Lean builds are the compiler's words.

  * `asin_correct`: for every complex `a`, the circuit is `−i · Log(i·a + S a)` with
    `S a = √(1 − a) · √(1 + a)` (Kahan's principal arcsin), up to the sign of zero.
    `sin_asin_value`: that value inverts `sin`. `asin_real_correct`: on `[−1, 1]` it is
    `Real.arcsin`. `asin_real_gt_one`: for real `x > 1` it is `π/2 − i·log(x + √(x² − 1))`,
    the value from below the cut (mpmath's).
  * `acos_correct`, `cos_acos_value`, `acos_real_correct`: `π/2` minus that, `Real.arccos`.
  * `asinh_correct`: `Log(a + √(1 − i·a) · √(1 + i·a))` for every `a`. `sinh_asinh_value`:
    it inverts `sinh`. `asinh_real_correct`: on real inputs it is `Real.arsinh`.

  Zero `sorry`, zero custom axioms.
-/
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Eml.AppMore

namespace Eml.AppAsin

open Eml Eml.DirectedInf Eml.AppSub Eml.AppOps

/-- The compiler's `−i`: `eml(−∞, exp i)` (main's `negIToks`). -/
noncomputable def dirCNegI : EmlDir := dirEml dirNegInfWord (dirEmlExp dirCI)

theorem dirCNegI_val : dirCNegI = .finite (-Complex.I) := Eml.AppOps.dirCNegI_eq

theorem dirEmlExp_finite' (a : ℂ) : dirEmlExp (.finite a) = .finite (Complex.exp a) := by
  rw [dirEmlExp_eq]; rfl

theorem cpow_half_ne_zero {u : ℂ} (hu : u ≠ 0) : u ^ ((1 : ℂ) / 2) ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hu]
  exact Complex.exp_ne_zero _

/-! ### The constants -/

/-- `e`: `11E`. -/
def eToks : List Tok := [.one, .one, .gate]

/-- `−1` (K 15): `11111E1EEEE11EE`. -/
def negOneToks : List Tok :=
  [.one, .one, .one, .one, .one, .gate, .one, .gate, .gate, .gate, .gate, .one,
    .one, .gate, .gate]

/-- `iπ` (K 21): `111111E1EEEE11E1E1EEE`. -/
def ipiToks : List Tok :=
  [.one, .one, .one, .one, .one, .one, .gate, .one, .gate, .gate, .gate, .gate,
    .one, .one, .gate, .one, .gate, .one, .gate, .gate, .gate]

/-- `−∞` (K 11): `11111E1EEEE`. -/
def negInfToks : List Tok :=
  [.one, .one, .one, .one, .one, .gate, .one, .gate, .gate, .gate, .gate]

/-- `1/e = exp(−1)` (K 17). -/
def invEToks : List Tok := expW negOneToks

/-- `4` (K 39): `e − 1`, then `− 1` three times through `eml(ln w, e)`, and `e − (e − 4)`. -/
def fourToks : List Tok :=
  gateW [.one] (expW (gateW (lnW (gateW (lnW (gateW (lnW (gateW [.one] eToks)) eToks)) eToks)) eToks))

/-- `10i = (5 · 2) · i`, with `5` the body of `e · e⁴`. -/
def tenIToks : List Tok := mulW (mulW (mulBodyW eToks (expW fourToks)) twoToks) iToks

/-- `π = exp(−(iπ/2 − ln(iπ)))` (K 91). -/
def piToks : List Tok :=
  expW (gateW negInfToks (expW (gateW
    (gateW (lnW (gateW [.one] twoToks)) (expW (gateW [.one] ipiToks))) ipiToks)))

/-- `π/2 = π · ½`. -/
def halfPiToks : List Tok := mulW piToks halfToks

noncomputable def dirCE : EmlDir := dirEml (.finite 1) (.finite 1)

noncomputable def dirCInvE : EmlDir := dirEmlExp dirCNegOne

noncomputable def dirCFour : EmlDir :=
  dirEml (.finite 1) (dirEmlExp (dirEml (dirEmlLn (dirEml (dirEmlLn
    (dirEml (dirEmlLn (dirEml (.finite 1) dirCE)) dirCE)) dirCE)) dirCE))

noncomputable def dirCTenI : EmlDir :=
  dirEmlMul (dirEmlMul (mulBody dirCE (dirEmlExp dirCFour)) dirCTwo) dirCI

noncomputable def dirCPi : EmlDir :=
  dirEmlExp (dirEml dirNegInfWord (dirEmlExp (dirEml
    (dirEml (dirEmlLn (dirEml (.finite 1) dirCTwo)) (dirEmlExp (dirEml (.finite 1) dirCIpi)))
    dirCIpi)))

noncomputable def dirCHalfPi : EmlDir := dirEmlMul dirCPi dirCHalf

section Constants

variable (x y : EmlDir)

theorem pushes_e : Computes x y eToks dirCE := rfl
theorem pushes_two : Computes x y twoToks dirCTwo := twoToks_eval x y
theorem pushes_negOne : Computes x y negOneToks dirCNegOne := rfl
theorem pushes_ipi : Computes x y ipiToks dirCIpi := rfl
theorem pushes_negInf : Computes x y negInfToks dirNegInfWord := rfl
theorem pushes_half : Computes x y halfToks dirCHalf := halfToks_eval x y

theorem pushes_i : Computes x y iToks dirCI := iToks_eval x y

theorem pushes_negI : Computes x y negIToks dirCNegI := negIToks_eval x y

theorem pushes_invE : Computes x y invEToks dirCInvE := Computes.expW (pushes_negOne x y)

theorem pushes_four : Computes x y fourToks dirCFour :=
  Computes.gateW (computes_one x y) (Computes.expW (Computes.gateW (Computes.lnW (Computes.gateW (Computes.lnW
    (Computes.gateW (Computes.lnW (Computes.gateW (computes_one x y) (pushes_e x y))) (pushes_e x y)))
    (pushes_e x y))) (pushes_e x y)))

theorem pushes_tenI : Computes x y tenIToks dirCTenI :=
  Computes.mulW (Computes.mulW (Computes.mulBodyW (pushes_e x y) (Computes.expW (pushes_four x y)))
    (pushes_two x y)) (pushes_i x y)

theorem pushes_pi : Computes x y piToks dirCPi :=
  Computes.expW (Computes.gateW (pushes_negInf x y) (Computes.expW (Computes.gateW
    (Computes.gateW (Computes.lnW (Computes.gateW (computes_one x y) (pushes_two x y)))
      (Computes.expW (Computes.gateW (computes_one x y) (pushes_ipi x y))))
    (pushes_ipi x y))))

theorem pushes_halfPi : Computes x y halfPiToks dirCHalfPi :=
  Computes.mulW (pushes_pi x y) (pushes_half x y)

end Constants

/-! ### The circuits -/

/-- `S = √((−1)·(x − 1)) · √(x + 1)`, with `x ∓ 1` as `eml(ln x, e^{±1})`. -/
noncomputable def asinS (x : EmlDir) : EmlDir :=
  dirEmlMul (dirEmlSqrt (dirEmlMul dirCNegOne (dirEml (dirEmlLn x) dirCE)))
    (dirEmlSqrt (dirEml (dirEmlLn x) dirCInvE))

/-- `z = Log(i·x + S) − (−10i)`, the unscaled rotation (the inner `ln(−10i)` taken as the
    body of the `mul` word). -/
noncomputable def asinZ (x : EmlDir) : EmlDir :=
  dirEmlDiv
    (shortSub (mulBody dirCIpi
        (dirRawSub (dirEmlLn (appAdd (dirEmlMul dirCI x) (asinS x))) (dirEmlMul dirCNegOne dirCTenI)))
      (dirEmlMul dirCIpi (shortSub (mulBody dirCNegOne dirCTenI) (dirEmlMul dirCNegOne dirCTenI))))
    dirCIpi

/-- `σ = √(z · z) / z`. -/
noncomputable def asinSigma (x : EmlDir) : EmlDir :=
  dirEmlDiv (dirEmlSqrt (dirEmlMul (asinZ x) (asinZ x))) (asinZ x)

/-- The compiled `arcsin x = (−i · σ) · Log(σ · (i·x) + S)`. -/
noncomputable def appAsin (x : EmlDir) : EmlDir :=
  dirEmlMul (dirEmlMul dirCNegI (asinSigma x))
    (dirEmlLn (appAdd (dirEmlMul (asinSigma x) (dirEmlMul dirCI x)) (asinS x)))

/-- The compiled `arccos x = π/2 − arcsin x`. -/
noncomputable def appAcos (x : EmlDir) : EmlDir := appSub dirCHalfPi (appAsin x)

/-- The compiled `arsinh x = −i · arcsin(i · x)`. -/
noncomputable def appAsinh (x : EmlDir) : EmlDir := dirEmlMul dirCNegI (appAsin (dirEmlMul dirCI x))

/-- `asin(x)`, 24 503 tokens. -/
def asinSToks : List Tok :=
  mulW (sqrtW (negW (gateW (lnW [.x]) eToks))) (sqrtW (gateW (lnW [.x]) invEToks))

def asinZToks : List Tok :=
  divW
    (shortSubW (mulBodyW ipiToks (rawSubW (lnW (addW (mulW iToks [.x]) asinSToks)) (negW tenIToks)))
      (mulW ipiToks (shortSubW (mulBodyW negOneToks tenIToks) (negW tenIToks))))
    ipiToks

def asinSigmaToks : List Tok := divW (sqrtW (mulW asinZToks asinZToks)) asinZToks

def asinToks : List Tok :=
  mulW (mulW negIToks asinSigmaToks) (lnW (addW (mulW asinSigmaToks (mulW iToks [.x])) asinSToks))

/-- `acos(x)`, 319 227 tokens: the `x − y` word with `π/2` and the `asin` word. -/
def acosToks : List Tok := subW halfPiToks asinToks

/-- `asinh(x)`, 38 197 tokens: the `asin` word of `i·x`, times `−i`. -/
def asinhToks : List Tok := mulW negIToks (Tok.subst (mulW iToks [.x]) [.y] asinToks)

theorem pushes_asinS (x y : EmlDir) : Computes x y asinSToks (asinS x) :=
  Computes.mulW (Computes.sqrtW (Computes.negW (Computes.gateW (Computes.lnW (computes_x x y)) (pushes_e x y))))
    (Computes.sqrtW (Computes.gateW (Computes.lnW (computes_x x y)) (pushes_invE x y)))

theorem pushes_asinZ (x y : EmlDir) : Computes x y asinZToks (asinZ x) :=
  Computes.divW
    (Computes.shortSubW
      (Computes.mulBodyW (pushes_ipi x y)
        (Computes.rawSubW
          (Computes.lnW (Computes.addW (Computes.mulW (pushes_i x y) (computes_x x y)) (pushes_asinS x y)))
          (Computes.negW (pushes_tenI x y))))
      (Computes.mulW (pushes_ipi x y)
        (Computes.shortSubW (Computes.mulBodyW (pushes_negOne x y) (pushes_tenI x y))
          (Computes.negW (pushes_tenI x y)))))
    (pushes_ipi x y)

theorem pushes_asinSigma (x y : EmlDir) : Computes x y asinSigmaToks (asinSigma x) :=
  Computes.divW (Computes.sqrtW (Computes.mulW (pushes_asinZ x y) (pushes_asinZ x y))) (pushes_asinZ x y)

theorem pushes_asin (x y : EmlDir) : Computes x y asinToks (appAsin x) :=
  Computes.mulW (Computes.mulW (pushes_negI x y) (pushes_asinSigma x y))
    (Computes.lnW (Computes.addW (Computes.mulW (pushes_asinSigma x y) (Computes.mulW (pushes_i x y)
      (computes_x x y))) (pushes_asinS x y)))

/-- The `asin` token list is that circuit. -/
theorem asinToks_eval (x y : EmlDir) :
    evalTok (.finite 1) x y dirEml asinToks [] = some [appAsin x] := pushes_asin x y

/-- The `acos` token list is that circuit. -/
theorem acosToks_eval (x y : EmlDir) :
    evalTok (.finite 1) x y dirEml acosToks [] = some [appAcos x] :=
  Computes.subW (pushes_halfPi x y) (pushes_asin x y)

/-- The `asinh` token list is that circuit. -/
theorem asinhToks_eval (x y : EmlDir) :
    evalTok (.finite 1) x y dirEml asinhToks [] = some [appAsinh x] :=
  Computes.mulW (pushes_negI x y)
    (Computes.subst (f := fun u _ => appAsin u) asinToks_eval
      (Computes.mulW (pushes_i x y) (computes_x x y)) (computes_y x y))

/-! ### The constants' values -/

theorem dirCE_eq : dirCE = .finite (Complex.exp 1) := by
  unfold dirCE
  rw [dirEml_finite one_ne_zero]
  congr 1
  exact cE_eq_exp_one

/-- `eml(ln a, exp c) = a − c` for every `a` and real `c`, `0` included (`ln 0 = −∞`). -/
theorem dirEml_ln_exp (a : ℂ) {c : ℂ} (hc : c.im = 0) :
    dirEml (dirEmlLn (.finite a)) (.finite (Complex.exp c)) = .finite (a - c) := by
  have hl : lowerLog (Complex.exp c) = c := lowerLog_exp_of_im_zero hc
  have h10 : ¬ ((1 : ℝ) < 0) := by norm_num
  by_cases ha : a = 0
  · subst ha
    rw [dirEmlLn_zero]
    simp [dirEml, dirExp, dirLowerLog, dirSub, Complex.exp_ne_zero, hl, h10]
  · rw [dirEmlLn_finite_ne_zero ha, dirEml_finite (Complex.exp_ne_zero c)]
    congr 1
    unfold eml
    rw [Complex.exp_log ha, hl]

/-- `eml(1, exp c) = e − c` for real `c`. -/
theorem dirEml_one_exp {c : ℂ} (hc : c.im = 0) :
    dirEml (.finite 1) (.finite (Complex.exp c)) = .finite (Complex.exp 1 - c) := by
  rw [dirEml_finite (Complex.exp_ne_zero c)]
  congr 1
  unfold eml
  rw [lowerLog_exp_of_im_zero hc]

theorem exp_one_im : (Complex.exp 1).im = 0 := by
  rw [Complex.exp_im]
  simp

/-- The short `x − 1` word `eml(ln x, e)`, for every `x`. -/
theorem subOne_short (a : ℂ) : dirEml (dirEmlLn (.finite a)) dirCE = .finite (a - 1) := by
  rw [dirCE_eq]
  exact dirEml_ln_exp a (by simp)

theorem dirCInvE_eq : dirCInvE = .finite (Complex.exp (-1)) := by
  unfold dirCInvE
  rw [dirCNegOne_eq_negOne, dirEmlExp_finite']

/-- The short `x + 1` word `eml(ln x, 1/e)`, for every `x`. -/
theorem addOne_short (a : ℂ) : dirEml (dirEmlLn (.finite a)) dirCInvE = .finite (a + 1) := by
  rw [dirCInvE_eq, dirEml_ln_exp a (by simp)]
  congr 1
  ring

theorem dirCFour_eq : dirCFour = .finite 4 := by
  unfold dirCFour
  rw [dirCE_eq, dirEml_one_exp (c := 1) (by simp), dirEml_ln_exp _ (by simp : (1 : ℂ).im = 0),
    dirEml_ln_exp _ (by simp : (1 : ℂ).im = 0), dirEml_ln_exp _ (by simp : (1 : ℂ).im = 0),
    dirEmlExp_finite', dirEml_one_exp (by simp [exp_one_im])]
  congr 1
  ring

/-- `5`, as the body of the `mul` word for `e · e⁴`. -/
theorem mulBody_e_four : mulBody dirCE (dirEmlExp dirCFour) = .finite 5 := by
  unfold mulBody
  rw [dirCE_eq, dirCFour_eq, dirEmlExp_finite', dirEml_one_exp (c := 1) (by simp),
    dirEml_ln_exp _ (by simp : (4 : ℂ).im = 0), dirEmlExp_finite',
    dirEml_one_exp (by simp [exp_one_im])]
  congr 1
  ring

theorem dirCTenI_eq : dirCTenI = .finite (10 * Complex.I) := by
  unfold dirCTenI
  rw [mulBody_e_four, dirCTwo_eq_two, dirEmlMul_eq (by norm_num) (by norm_num) 2, dirCI_eq_I,
    dirEmlMul_eq (by norm_num) (by norm_num) Complex.I]
  congr 1
  norm_num

theorem log_ofReal_mul_I {r : ℝ} (hr : 0 < r) :
    Complex.log ((r : ℂ) * Complex.I) = (Real.log r : ℂ) + (Real.pi / 2 : ℝ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re, abs_of_pos hr]
  · simp [Complex.log_im, Complex.arg_real_mul _ hr, Complex.arg_I]

theorem log_pi_mul_I :
    Complex.log ((Real.pi : ℂ) * Complex.I) = (Real.log Real.pi : ℂ) + (Real.pi / 2 : ℝ) * Complex.I :=
  log_ofReal_mul_I Real.pi_pos

theorem lowerLog_I : lowerLog Complex.I = (Real.pi / 2 : ℝ) * Complex.I := by
  rw [lowerLog_eq_log_of_not_isNegReal (by simp [isNegReal]), Complex.log_I]
  push_cast
  ring

/-- `π = exp(−(iπ/2 − ln(iπ)))`. -/
theorem dirCPi_eq : dirCPi = .finite (Real.pi : ℂ) := by
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hlog_ipi : lowerLog ((Real.pi : ℂ) * Complex.I) =
      (Real.log Real.pi : ℂ) + (Real.pi / 2 : ℝ) * Complex.I := by
    rw [lowerLog_eq_log_of_not_isNegReal (by simp [isNegReal, Real.pi_ne_zero]), log_pi_mul_I]
  have h12 : eml (1 : ℂ) 2 = ((Real.exp 1 - Real.log 2 : ℝ) : ℂ) := by
    unfold eml
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, lowerLog_ofReal_pos (by norm_num),
      ← Complex.ofReal_one, ← Complex.ofReal_exp]
    push_cast; ring
  have h12_ne : ((Real.exp 1 - Real.log 2 : ℝ) : ℂ) ≠ 0 := by
    have hlt : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hgt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have h1ipi_im : (Complex.exp (1 : ℂ) - lowerLog (Real.pi * Complex.I)).im = -(Real.pi / 2) := by
    rw [hlog_ipi]
    simp [Complex.exp_im]
  unfold dirCPi
  rw [dirCTwo_eq_two, dirCIpi_eq, dirEml_finite (by norm_num : (2 : ℂ) ≠ 0), h12,
    dirEmlLn_finite_ne_zero h12_ne, dirEml_finite hpi, dirEmlExp_finite',
    dirEml_finite (Complex.exp_ne_zero _)]
  have hdiv : eml (Complex.log ((Real.exp 1 - Real.log 2 : ℝ) : ℂ))
      (Complex.exp (eml 1 (Real.pi * Complex.I))) =
      lowerLog (Real.pi * Complex.I) - (Real.log 2 : ℂ) := by
    unfold eml
    rw [Complex.exp_log h12_ne,
      lowerLog_exp (by rw [h1ipi_im]; linarith [Real.pi_pos])
        (by rw [h1ipi_im]; linarith [Real.pi_pos]),
      ← Complex.ofReal_one, ← Complex.ofReal_exp]
    push_cast; ring
  rw [hdiv, dirEml_finite hpi]
  have hmid : eml (lowerLog (Real.pi * Complex.I) - (Real.log 2 : ℂ)) (Real.pi * Complex.I) =
      ((-Real.log Real.pi : ℝ) : ℂ) := by
    unfold eml
    rw [Complex.exp_sub, exp_lowerLog hpi, ← Complex.ofReal_exp, Real.exp_log (by norm_num),
      hlog_ipi]
    push_cast; ring
  rw [hmid, dirEmlExp_finite']
  have hneg : dirEml dirNegInfWord (.finite (Complex.exp ((-Real.log Real.pi : ℝ) : ℂ))) =
      .finite ((Real.log Real.pi : ℝ) : ℂ) := by
    rw [dirNegInfWord_eq]
    simp only [dirEml, dirExp, dirLowerLog, Complex.exp_ne_zero, Real.cos_zero,
      show ¬ ((1 : ℝ) < 0) by norm_num, ↓reduceIte, dirSub]
    congr 1
    rw [lowerLog_exp_of_im_zero (Complex.ofReal_im _)]
    push_cast; ring
  rw [hneg, dirEmlExp_finite']
  congr 1
  rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]

theorem dirCHalfPi_eq : dirCHalfPi = .finite ((Real.pi : ℂ) / 2) := by
  unfold dirCHalfPi
  rw [dirCPi_eq, dirCHalf_eq,
    dirEmlMul_eq (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by simp [Real.pi_pos.le])]
  congr 1
  ring

/-! ### `√(−0)` -/

theorem dirEmlLn_negZero : dirEmlLn .negZero = .negInf Real.pi := by
  simp [dirEmlLn, dirEml, dirExp, dirLowerLog, dirSub, exp_one_im, lowerLog_one]

/-- `√(−0) = 0`: `ln(−0) = −∞ + iπ`, half of it points along `−∞`, and `exp` of that is `0`. -/
theorem dirEmlSqrt_negZero : dirEmlSqrt .negZero = .finite 0 := by
  have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have h12_ne : eml 1 2 ≠ 0 := by
    intro h
    have hsub : Complex.exp 1 = lowerLog 2 := sub_eq_zero.mp h
    have heq : (2 : ℂ) = Complex.exp (Complex.exp 1) := by
      rw [← exp_lowerLog h2_ne, ← hsub]
    have hre : (2 : ℝ) = Real.exp (Real.exp 1) := by
      have := congrArg Complex.re heq
      simpa [← Complex.ofReal_one, ← Complex.ofReal_exp] using this
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 1 < Real.exp (Real.exp 1) := by
      have := Real.add_one_lt_exp (ne_of_gt (Real.exp_pos 1)); linarith
    linarith
  have h12_im : (eml 1 2).im = 0 := by
    unfold eml
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, lowerLog_ofReal_pos (by norm_num)]
    rw [Complex.sub_im, exp_one_im, Complex.ofReal_im, sub_zero]
  unfold dirEmlSqrt
  rw [dirEmlLn_negZero, dirCTwo_eq_two]
  unfold dirEmlDiv
  rw [dirEml_finite h2_ne, dirEmlLn_finite_ne_zero h12_ne]
  have hstep1 : dirEml (.finite 1) (.negInf Real.pi) = .negInf (-Real.pi) := by
    simp [dirEml, dirExp, dirLowerLog, dirSub, exp_one_im, Real.pi_pos]
  rw [hstep1]
  have hinner : dirEmlExp (.negInf (-Real.pi)) = .negZero := by
    rw [dirEmlExp_eq]
    simp [dirExp]
  rw [hinner, dirEmlExp_eq, dirEmlExp_eq]
  have hstep3 : dirEml (.finite (Complex.log (eml 1 2))) .negZero = .posInf Real.pi := by
    have hexp_im : (Complex.exp (Complex.log (eml 1 2))).im = 0 := by
      rw [Complex.exp_log h12_ne, h12_im]
    simp [dirEml, dirExp, dirLowerLog, dirSub, hexp_im]
  rw [hstep3]
  simp [dirExp]

/-! ### Square roots -/

/-- `S a = √(1 − a) · √(1 + a)`, Kahan's `√(1 − a²)`. -/
noncomputable def kahanS (a : ℂ) : ℂ := (1 - a) ^ ((1 : ℂ) / 2) * (1 + a) ^ ((1 : ℂ) / 2)

theorem cpow_half_mul_self (u : ℂ) : u ^ ((1 : ℂ) / 2) * u ^ ((1 : ℂ) / 2) = u := by
  by_cases hu : u = 0
  · subst hu
    rw [Complex.zero_cpow (by norm_num), mul_zero]
  · rw [← Complex.cpow_add _ _ hu]
    norm_num

theorem kahanS_mul_self (a : ℂ) : kahanS a * kahanS a = 1 - a * a := by
  unfold kahanS
  calc _ = ((1 - a) ^ ((1 : ℂ) / 2) * (1 - a) ^ ((1 : ℂ) / 2)) *
        ((1 + a) ^ ((1 : ℂ) / 2) * (1 + a) ^ ((1 : ℂ) / 2)) := by ring
    _ = 1 - a * a := by rw [cpow_half_mul_self, cpow_half_mul_self]; ring

theorem im_cpow_half {u : ℂ} (hu : u ≠ 0) :
    (u ^ ((1 : ℂ) / 2)).im = Real.exp ((Complex.log u).re / 2) * Real.sin (u.arg / 2) := by
  rw [Complex.cpow_def_of_ne_zero hu, Complex.exp_im]
  congr 2
  · simp [Complex.mul_re]
    ring
  · simp [Complex.mul_im, Complex.log_im]
    ring

theorem im_cpow_half_nonneg {u : ℂ} (h : 0 ≤ u.im) : 0 ≤ (u ^ ((1 : ℂ) / 2)).im := by
  by_cases hu : u = 0
  · subst hu
    simp [Complex.zero_cpow]
  rw [im_cpow_half hu]
  have h1 := Complex.arg_nonneg_iff.mpr h
  have h2 := Complex.arg_le_pi u
  exact mul_nonneg (Real.exp_pos _).le
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))

theorem im_cpow_half_neg {u : ℂ} (h : u.im < 0) : (u ^ ((1 : ℂ) / 2)).im < 0 := by
  have hu : u ≠ 0 := fun h0 => by rw [h0] at h; simp at h
  rw [im_cpow_half hu]
  have h1 := Complex.arg_neg_iff.mpr h
  have h2 := Complex.neg_pi_lt_arg u
  exact mul_neg_of_pos_of_neg (Real.exp_pos _)
    (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Real.pi_pos]))

theorem im_cpow_half_of_real {u : ℂ} (h0 : u.im = 0) (h1 : 0 ≤ u.re) :
    (u ^ ((1 : ℂ) / 2)).im = 0 := by
  by_cases hu : u = 0
  · subst hu
    simp [Complex.zero_cpow]
  rw [im_cpow_half hu, Complex.arg_eq_zero_iff.mpr ⟨h1, h0⟩]
  simp

/-- `Re S ≥ 0`: the two roots have imaginary parts of opposite signs (or one is real). -/
theorem re_kahanS_nonneg (a : ℂ) : 0 ≤ (kahanS a).re := by
  unfold kahanS
  have hp := re_cpow_half_nonneg (1 - a)
  have hq := re_cpow_half_nonneg (1 + a)
  have hpq : ((1 - a) ^ ((1 : ℂ) / 2)).im * ((1 + a) ^ ((1 : ℂ) / 2)).im ≤ 0 := by
    rcases lt_trichotomy a.im 0 with h | h | h
    · have h1 : 0 ≤ ((1 - a) ^ ((1 : ℂ) / 2)).im := im_cpow_half_nonneg (by simp; linarith)
      have h2 : ((1 + a) ^ ((1 : ℂ) / 2)).im < 0 := im_cpow_half_neg (by simp; linarith)
      nlinarith
    · by_cases hre : 0 ≤ (1 - a).re
      · rw [im_cpow_half_of_real (by simp [h]) hre, zero_mul]
      · have : 0 ≤ (1 + a).re := by simp at hre ⊢; linarith
        rw [im_cpow_half_of_real (by simp [h]) this, mul_zero]
    · have h1 : ((1 - a) ^ ((1 : ℂ) / 2)).im < 0 := im_cpow_half_neg (by simp; linarith)
      have h2 : 0 ≤ ((1 + a) ^ ((1 : ℂ) / 2)).im := im_cpow_half_nonneg (by simp; linarith)
      nlinarith
  rw [Complex.mul_re]
  nlinarith [mul_nonneg hp hq]

/-- `Log v = −Log u` when `u · v = 1` and `Re(u + v) ≥ 0`: then `u` is not a negative real,
    the one place `Log(1/u) = −Log u` fails. -/
theorem log_eq_neg_log_of_mul_eq_one {u v : ℂ} (h : u * v = 1) (hre : 0 ≤ (u + v).re) :
    Complex.log v = -Complex.log u := by
  have hu : u ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hv : v = u⁻¹ := (inv_eq_of_mul_eq_one_right h).symm
  have harg : u.arg ≠ Real.pi := by
    intro hpi
    obtain ⟨h1, h2⟩ := Complex.arg_eq_pi_iff.mp hpi
    have hn : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    have hvre : v.re < 0 := by
      rw [hv, Complex.inv_re]
      exact div_neg_of_neg_of_pos h1 hn
    have : (u + v).re < 0 := by rw [Complex.add_re]; linarith
    linarith
  rw [hv, Complex.log_inv u harg]

/-- `√(z · z) = z` for `Re z ≥ 0` and `−z` for `Re z < 0`, in the upper half-plane. -/
theorem cpow_half_mul_self_of_im_pos {z : ℂ} (him : 0 < z.im) :
    (z * z) ^ ((1 : ℂ) / 2) = if 0 ≤ z.re then z else -z := by
  have hz : z ≠ 0 := fun h => by rw [h] at him; simp at him
  have harg0 : 0 < z.arg := by
    rcases (Complex.arg_nonneg_iff.mpr him.le).lt_or_eq with h | h
    · exact h
    · exfalso
      have := (Complex.arg_eq_zero_iff.mp h.symm).2
      linarith
  have hargpi : z.arg < Real.pi := by
    rcases (Complex.arg_le_pi z).lt_or_eq with h | h
    · exact h
    · exfalso
      have := (Complex.arg_eq_pi_iff.mp h).2
      linarith
  have hzz : z * z = Complex.exp (2 * Complex.log z) := by
    rw [two_mul, Complex.exp_add, Complex.exp_log hz]
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hz hz)]
  split_ifs with hre
  · have h2 : z.arg ≤ Real.pi / 2 := (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hre)).2
    rw [hzz, Complex.log_exp]
    · rw [show 2 * Complex.log z * (1 / 2) = Complex.log z by ring, Complex.exp_log hz]
    · simp [Complex.log_im]
      linarith
    · simp [Complex.log_im]
      linarith
  · have h2 : Real.pi / 2 < z.arg := by
      by_contra h
      push_neg at h
      exact hre (Complex.abs_arg_le_pi_div_two_iff.mp (abs_le.mpr ⟨by linarith, h⟩))
    have hzz' : z * z = Complex.exp (2 * Complex.log z - 2 * Real.pi * Complex.I) := by
      rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, ← hzz]
    rw [hzz', Complex.log_exp]
    · rw [show (2 * Complex.log z - 2 * Real.pi * Complex.I) * (1 / 2) =
          Complex.log z - Real.pi * Complex.I by ring, Complex.exp_sub, Complex.exp_log hz,
        Complex.exp_pi_mul_I]
      ring
    · simp [Complex.log_im]
      linarith
    · simp [Complex.log_im]
      linarith

/-! ### The circuits' values -/

theorem asinS_finite (a : ℂ) : asinS (.finite a) = .finite (kahanS a) := by
  unfold asinS kahanS
  rw [subOne_short, addOne_short, dirEmlSqrt_all (a + 1), dirCNegOne_eq_negOne]
  by_cases h1 : a = 1
  · subst h1
    have hq : ((1 : ℂ) + 1) ^ ((1 : ℂ) / 2) ≠ 0 := cpow_half_ne_zero (by norm_num)
    rw [sub_self, dirEmlMul_negOne_zero, dirEmlSqrt_negZero, dirEmlMul_zero_left hq]
    congr 1
    rw [Complex.zero_cpow (by norm_num), zero_mul]
  · have hm : (1 : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    rw [dirEmlMul_eq_of_ne_zero (by norm_num) (sub_ne_zero.mpr h1), dirEmlSqrt_all,
      show (-1 : ℂ) * (a - 1) = 1 - a by ring, add_comm a 1,
      dirEmlMul_eq (cpow_half_ne_zero hm) (re_cpow_half_nonneg _)]

theorem kahan_mul_conj (a : ℂ) :
    (Complex.I * a + kahanS a) * (kahanS a - Complex.I * a) = 1 := by
  have h := kahanS_mul_self a
  linear_combination h + (-(a * a)) * Complex.I_mul_I

theorem asinZ_finite (a : ℂ) :
    asinZ (.finite a) = .finite (Complex.log (Complex.I * a + kahanS a) + 10 * Complex.I) := by
  have hw : Complex.I * a + kahanS a ≠ 0 := left_ne_zero_of_mul_eq_one (kahan_mul_conj a)
  have hb : dirEmlMul dirCNegOne dirCTenI = .finite (-(10 * Complex.I)) := by
    rw [dirCNegOne_eq_negOne, dirCTenI_eq,
      dirEmlMul_eq_of_ne_zero (by norm_num) (by simp [Complex.I_ne_zero])]
    congr 1
    ring
  have hb' : dirEmlExp (mulBody dirCNegOne dirCTenI) = .finite (-(10 * Complex.I)) := hb
  have hH : dirExp (mulBody dirCNegOne dirCTenI) = .finite (-(10 * Complex.I)) := by
    rw [← dirEmlExp_eq]
    exact hb'
  unfold asinZ
  rw [shortSub_eq hH, hb', dirCI_eq_I, dirEmlMul_eq Complex.I_ne_zero (by simp) a, asinS_finite,
    appAdd_finite, dirEmlLn_finite_ne_zero hw, hb]
  show appRot (.finite _) (.finite _) = _
  rw [appRot_finite]
  congr 1
  ring

theorem asinSigma_finite (a : ℂ) :
    asinSigma (.finite a) =
      .finite (if 0 ≤ (Complex.log (Complex.I * a + kahanS a)).re then 1 else -1) := by
  set z := Complex.log (Complex.I * a + kahanS a) + 10 * Complex.I with hz
  have him : 0 < z.im := by
    have := Complex.neg_pi_lt_arg (Complex.I * a + kahanS a)
    simp [z, Complex.log_im]
    linarith [Real.pi_lt_four]
  have hz0 : z ≠ 0 := fun h => by rw [h] at him; simp at him
  have hr : (z * z) ^ ((1 : ℂ) / 2) ≠ 0 := by
    rw [cpow_half_mul_self_of_im_pos him]
    split_ifs
    · exact hz0
    · exact neg_ne_zero.mpr hz0
  unfold asinSigma
  rw [asinZ_finite, ← hz, dirEmlMul_self, dirEmlSqrt_all, dirEmlDiv_eq_of_ne_zero hr hz0,
    cpow_half_mul_self_of_im_pos him]
  have hre : z.re = (Complex.log (Complex.I * a + kahanS a)).re := by simp [z]
  rw [hre]
  split_ifs
  · rw [div_self hz0]
  · rw [neg_div, div_self hz0]

/-- The value of the compiled `arcsin`: `−i · Log(i·a + √(1 − a) · √(1 + a))`. -/
noncomputable def asinV (a : ℂ) : ℂ := -Complex.I * Complex.log (Complex.I * a + kahanS a)

theorem appAsin_finite (a : ℂ) : appAsin (.finite a) = .finite (asinV a) := by
  have hwv := kahan_mul_conj a
  have hw : Complex.I * a + kahanS a ≠ 0 := left_ne_zero_of_mul_eq_one hwv
  have hv : kahanS a - Complex.I * a ≠ 0 := right_ne_zero_of_mul_eq_one hwv
  have hnI : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  unfold appAsin
  rw [asinSigma_finite, asinS_finite, dirCI_eq_I, dirEmlMul_eq Complex.I_ne_zero (by simp) a,
    dirCNegI_val]
  split_ifs with hre
  · rw [dirEmlMul_eq one_ne_zero (by simp) (Complex.I * a), one_mul, appAdd_finite,
      dirEmlLn_finite_ne_zero hw, dirEmlMul_eq hnI (by simp) 1, mul_one,
      dirEmlMul_eq hnI (by simp)]
    rfl
  · have ha : a ≠ 0 := by
      rintro rfl
      apply hre
      simp [kahanS]
    have hlog : Complex.log (kahanS a - Complex.I * a) =
        -Complex.log (Complex.I * a + kahanS a) := by
      apply log_eq_neg_log_of_mul_eq_one hwv
      have := re_kahanS_nonneg a
      simp only [Complex.add_re, Complex.sub_re]
      linarith
    rw [dirEmlMul_eq_of_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero ha), appAdd_finite,
      show -1 * (Complex.I * a) + kahanS a = kahanS a - Complex.I * a by ring,
      dirEmlLn_finite_ne_zero hv, hlog, dirEmlMul_eq hnI (by simp) (-1),
      dirEmlMul_eq (by simp [Complex.I_ne_zero]) (by simp)]
    congr 1
    unfold asinV
    ring

/-! ### What they compute -/

/-- **`arcsin x`** is `−i · Log(i·a + √(1 − a) · √(1 + a))` for every complex `a`, up to the
    sign of zero. -/
theorem asin_correct (a y : ℂ) :
    valueOf (evalTok (.finite 1) (.finite a) (.finite y) dirEml asinToks []) =
      some (-Complex.I * Complex.log (Complex.I * a + kahanS a)) := by
  rw [asinToks_eval, appAsin_finite]
  rfl

/-- The compiled `arcsin` inverts `sin`, everywhere. -/
theorem sin_asin_value (a : ℂ) :
    Complex.sin (-Complex.I * Complex.log (Complex.I * a + kahanS a)) = a := by
  have hwv := kahan_mul_conj a
  have hw : Complex.I * a + kahanS a ≠ 0 := left_ne_zero_of_mul_eq_one hwv
  have hinv : (Complex.I * a + kahanS a)⁻¹ = kahanS a - Complex.I * a :=
    inv_eq_of_mul_eq_one_right hwv
  set L := Complex.log (Complex.I * a + kahanS a)
  have e1 : -(-Complex.I * L) * Complex.I = -L := by
    rw [show -(-Complex.I * L) * Complex.I = (Complex.I * Complex.I) * L by ring, Complex.I_mul_I]
    ring
  have e2 : -Complex.I * L * Complex.I = L := by
    rw [show -Complex.I * L * Complex.I = -(Complex.I * Complex.I) * L by ring, Complex.I_mul_I]
    ring
  rw [Complex.sin, e1, e2, Complex.exp_neg, Complex.exp_log hw, hinv]
  linear_combination (-a) * Complex.I_mul_I

theorem kahanS_ofReal {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    kahanS x = (Real.sqrt (1 - x ^ 2) : ℂ) := by
  have hm : (0 : ℝ) ≤ 1 - x := by linarith
  have hp : (0 : ℝ) ≤ 1 + x := by linarith
  unfold kahanS
  rw [show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) + x = ((1 + x : ℝ) : ℂ) by push_cast; ring,
    show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hm, ← Complex.ofReal_cpow hp, ← Complex.ofReal_mul,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hm]
  congr 2
  ring

/-- On `[−1, 1]` the compiled `arcsin` is `Real.arcsin`. -/
theorem asin_value_ofReal {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    -Complex.I * Complex.log (Complex.I * x + kahanS x) = (Real.arcsin x : ℂ) := by
  rw [kahanS_ofReal h1 h2]
  have hs : Real.sin (Real.arcsin x) = x := Real.sin_arcsin h1 h2
  have hc : Real.cos (Real.arcsin x) = Real.sqrt (1 - x ^ 2) := Real.cos_arcsin x
  have hw : Complex.I * x + (Real.sqrt (1 - x ^ 2) : ℂ) =
      Complex.exp ((Real.arcsin x : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hs, hc]
    ring
  have hlo := Real.neg_pi_div_two_le_arcsin x
  have hhi := Real.arcsin_le_pi_div_two x
  rw [hw, Complex.log_exp]
  · rw [show -Complex.I * ((Real.arcsin x : ℂ) * Complex.I) =
        -(Complex.I * Complex.I) * (Real.arcsin x : ℂ) by ring, Complex.I_mul_I]
    ring
  · simp
    linarith [Real.pi_pos]
  · simp
    linarith [Real.pi_pos]

/-- **`arcsin x` on `[−1, 1]` is `Real.arcsin x`** (up to the sign of zero). -/
theorem asin_real_correct {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) (y : ℂ) :
    valueOf (evalTok (.finite 1) (.finite (x : ℂ)) (.finite y) dirEml asinToks []) =
      some (Real.arcsin x : ℂ) := by
  rw [asin_correct, asin_value_ofReal h1 h2]

theorem cpow_half_ofReal_neg {r : ℝ} (hr : r < 0) :
    ((r : ℂ) ^ ((1 : ℂ) / 2)) = (Real.sqrt (-r) : ℂ) * Complex.I := by
  have hpos : 0 < -r := by linarith
  have heq : (r : ℂ) = Complex.exp ((Real.log (-r) : ℂ) + Real.pi * Complex.I) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hpos]
    push_cast
    ring
  have hlog : Complex.log (r : ℂ) = (Real.log (-r) : ℂ) + Real.pi * Complex.I := by
    rw [heq, Complex.log_exp]
    · simp
      linarith [Real.pi_pos]
    · simp
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_lt hr)), hlog]
  have hmul : ((Real.log (-r) : ℂ) + Real.pi * Complex.I) * ((1 : ℂ) / 2) =
      ((Real.log (-r) / 2 : ℝ) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast
    ring
  have hsq : Real.exp (Real.log (-r) / 2) = Real.sqrt (-r) := by
    symm
    rw [Real.sqrt_eq_iff_eq_sq hpos.le (Real.exp_pos _).le, sq, ← Real.exp_add]
    rw [show Real.log (-r) / 2 + Real.log (-r) / 2 = Real.log (-r) by ring, Real.exp_log hpos]
  rw [hmul, Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← Complex.ofReal_exp, hsq]

theorem cpow_half_ofReal_pos {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) ^ ((1 : ℂ) / 2)) = (Real.sqrt r : ℂ) := by
  rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hr,
    ← Real.sqrt_eq_rpow]

/-- **Above `1`, the compiled `arcsin` is `π/2 − i·log(x + √(x² − 1))`**: the value from below
    the cut, as mpmath gives (a float input just above it is the conjugate). -/
theorem asin_real_gt_one {x : ℝ} (hx : 1 < x) (y : ℂ) :
    valueOf (evalTok (.finite 1) (.finite (x : ℂ)) (.finite y) dirEml asinToks []) =
      some ((Real.pi / 2 : ℝ) - Complex.I * (Real.log (x + Real.sqrt (x ^ 2 - 1)) : ℂ)) := by
  rw [asin_correct]
  have hs : kahanS x = Complex.I * (Real.sqrt (x ^ 2 - 1) : ℂ) := by
    unfold kahanS
    rw [show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) + x = ((1 + x : ℝ) : ℂ) by push_cast; ring,
      cpow_half_ofReal_neg (by linarith), cpow_half_ofReal_pos (by linarith),
      show Real.sqrt (x ^ 2 - 1) = Real.sqrt (-(1 - x)) * Real.sqrt (1 + x) by
        rw [← Real.sqrt_mul (by linarith)]
        congr 1
        ring]
    push_cast
    ring
  have hr : 0 < x + Real.sqrt (x ^ 2 - 1) := by
    have := Real.sqrt_nonneg (x ^ 2 - 1)
    linarith
  have hw : Complex.I * x + kahanS x = ((x + Real.sqrt (x ^ 2 - 1) : ℝ) : ℂ) * Complex.I := by
    rw [hs]
    push_cast
    ring
  rw [hw, log_ofReal_mul_I hr]
  congr 1
  rw [show -Complex.I * ((Real.log (x + Real.sqrt (x ^ 2 - 1)) : ℂ) + (Real.pi / 2 : ℝ) * Complex.I) =
      -(Complex.I * Complex.I) * (Real.pi / 2 : ℝ) - Complex.I * (Real.log (x + Real.sqrt (x ^ 2 - 1)) : ℂ)
      by ring, Complex.I_mul_I]
  ring

/-- **`arccos x`** is `π/2 − arcsin x` (the value above) for every complex `a`, up to the sign
    of zero. -/
theorem acos_correct (a y : ℂ) :
    valueOf (evalTok (.finite 1) (.finite a) (.finite y) dirEml acosToks []) =
      some ((Real.pi : ℂ) / 2 - -Complex.I * Complex.log (Complex.I * a + kahanS a)) := by
  rw [acosToks_eval]
  unfold appAcos
  rw [dirCHalfPi_eq, appAsin_finite, appSub_finite]
  rfl

/-- The compiled `arccos` inverts `cos`, everywhere. -/
theorem cos_acos_value (a : ℂ) :
    Complex.cos ((Real.pi : ℂ) / 2 - -Complex.I * Complex.log (Complex.I * a + kahanS a)) = a := by
  rw [Complex.cos_sub, Complex.cos_pi_div_two, Complex.sin_pi_div_two, sin_asin_value]
  ring

/-- **`arccos x` on `[−1, 1]` is `Real.arccos x`** (up to the sign of zero). -/
theorem acos_real_correct {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) (y : ℂ) :
    valueOf (evalTok (.finite 1) (.finite (x : ℂ)) (.finite y) dirEml acosToks []) =
      some (Real.arccos x : ℂ) := by
  rw [acos_correct, asin_value_ofReal h1 h2, Real.arccos_eq_pi_div_two_sub_arcsin]
  congr 1
  push_cast
  ring

/-- The value of the compiled `arsinh`: `Log(a + √(1 − i·a) · √(1 + i·a))`. -/
theorem asinh_value (a : ℂ) :
    -Complex.I * asinV (Complex.I * a) = Complex.log (a + kahanS (Complex.I * a)) := by
  unfold asinV
  have hI : Complex.I * (Complex.I * a) = -a := by
    rw [← mul_assoc, Complex.I_mul_I]
    ring
  rw [hI]
  have huv : (-a + kahanS (Complex.I * a)) * (a + kahanS (Complex.I * a)) = 1 := by
    have h := kahanS_mul_self (Complex.I * a)
    linear_combination h + (-(a * a)) * Complex.I_mul_I
  have hlog := log_eq_neg_log_of_mul_eq_one huv (by
    have := re_kahanS_nonneg (Complex.I * a)
    simp only [Complex.add_re, Complex.neg_re]
    linarith)
  rw [hlog, show -Complex.I * (-Complex.I * Complex.log (-a + kahanS (Complex.I * a))) =
      (Complex.I * Complex.I) * Complex.log (-a + kahanS (Complex.I * a)) by ring, Complex.I_mul_I]
  ring

/-- **`arsinh x`** is `Log(a + √(1 − i·a) · √(1 + i·a))` for every complex `a`, up to the sign of
    zero. -/
theorem asinh_correct (a y : ℂ) :
    valueOf (evalTok (.finite 1) (.finite a) (.finite y) dirEml asinhToks []) =
      some (Complex.log (a + kahanS (Complex.I * a))) := by
  rw [asinhToks_eval]
  show toC (appAsinh (.finite a)) = _
  unfold appAsinh
  rw [dirCI_eq_I, dirEmlMul_eq Complex.I_ne_zero (by simp) a, appAsin_finite, dirCNegI_val,
    toC_dirEmlMul, asinh_value]

/-- The compiled `arsinh` inverts `sinh`, everywhere. -/
theorem sinh_asinh_value (a : ℂ) : Complex.sinh (Complex.log (a + kahanS (Complex.I * a))) = a := by
  have huv : (-a + kahanS (Complex.I * a)) * (a + kahanS (Complex.I * a)) = 1 := by
    have h := kahanS_mul_self (Complex.I * a)
    linear_combination h + (-(a * a)) * Complex.I_mul_I
  have hw : a + kahanS (Complex.I * a) ≠ 0 := right_ne_zero_of_mul_eq_one huv
  have hinv : (a + kahanS (Complex.I * a))⁻¹ = -a + kahanS (Complex.I * a) := by
    rw [mul_comm] at huv
    exact inv_eq_of_mul_eq_one_right huv
  rw [Complex.sinh, Complex.exp_neg, Complex.exp_log hw, hinv]
  ring

theorem kahanS_I_ofReal (x : ℝ) : kahanS (Complex.I * x) = (Real.sqrt (1 + x ^ 2) : ℂ) := by
  unfold kahanS
  set p := (1 - Complex.I * x) ^ ((1 : ℂ) / 2) with hp
  have harg : (1 + Complex.I * x).arg ≠ Real.pi := by
    intro h
    have := (Complex.arg_eq_pi_iff.mp h).1
    simp at this
    linarith
  have hconj : (1 + Complex.I * x) ^ ((1 : ℂ) / 2) = (starRingEnd ℂ) p := by
    have h := Complex.cpow_conj (1 + Complex.I * x) ((1 : ℂ) / 2) harg
    have hc : (starRingEnd ℂ) ((1 : ℂ) / 2) = (1 : ℂ) / 2 := by
      rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
    have hc' : (starRingEnd ℂ) (1 + Complex.I * x) = 1 - Complex.I * x := by
      simp [Complex.conj_ofReal]
      ring
    rw [hc, hc'] at h
    exact h
  rw [hconj, Complex.mul_conj]
  have hpp : p * p = 1 - Complex.I * x := cpow_half_mul_self _
  have hsq : Complex.normSq p ^ 2 = 1 + x ^ 2 := by
    rw [sq, ← Complex.normSq_mul, hpp, Complex.normSq_apply]
    simp
    ring
  congr 1
  rw [← hsq, Real.sqrt_sq (Complex.normSq_nonneg p)]

/-- **`arsinh x` on a real input is `Real.arsinh x`** (up to the sign of zero). -/
theorem asinh_real_correct (x : ℝ) (y : ℂ) :
    valueOf (evalTok (.finite 1) (.finite (x : ℂ)) (.finite y) dirEml asinhToks []) =
      some (Real.arsinh x : ℂ) := by
  rw [asinh_correct, kahanS_I_ofReal]
  have hpos : 0 < x + Real.sqrt (1 + x ^ 2) := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + x ^ 2 by positivity)
    have hn := Real.sqrt_nonneg (1 + x ^ 2)
    nlinarith
  rw [← Complex.ofReal_add, ← Complex.ofReal_log hpos.le]
  rfl

end Eml.AppAsin
