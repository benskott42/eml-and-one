/-
  The calculator's own `x − y` circuit, proved correct.

  For general operands the compiler lowers `x − y` (`lib/eml/lowering.ts`:
  `buildSub` → `scaledRot`) to a 249-token circuit,

    k · raw(x/k, y/k),   k = √(y²) − ln B,   B = 111E11EEE ∈ (0, 1),

  with `s = √(y²)` (`Re s ≥ 0`, `|s| = |y|`) and `k = s − ln B`. Then `|k| > |y|`,
  so `|y/k| < 1` and `Im(y/k) ∈ (−1, 1)`. `κ(y/k) = 0`, and the raw subtraction
  `eml(ln(x/k), exp(y/k))` is `x/k − y/k` with no rotation. The inner `−` is the
  `subOfExp` shortcut `eml(H, exp v)`. `mul`, `div`, `sqrt` and `sqr` are token for
  token `dirEmlMul`, `dirEmlDiv`, `dirEmlSqrt` and `dirEmlSqr`.

  * `appSubToks_eval`: the token list evaluates (by unfolding alone) to `appSub x y`.
  * `shortSub_eq`: the shortcut is the raw subtraction whenever `exp H` is finite.
  * `dirCIpi_eq`: the K 21 word is `iπ` in `EmlDir`. The unscaled in-strip rotation
    still uses it; this scaled circuit does not.
  * `appSub_correct`: for all `a b : ℂ`, `b = 0` included, the circuit evaluates to
    `a − b` in `EmlDir` (directed infinities and signed zero, operands `.finite`).
  * `Tok.subst` and `evalTok_subst`: replacing the `x` and `y` slots of a word by
    sub-words evaluates as that word on the sub-words' results. The trigonometric
    words are built this way, rather than by unfolding a token list with `rfl`.

  `appSubToks` is checked against what the compiler emits for `x − y` by check 115
  and by `scripts/lean-bridge-check.ts` (`APP_SUB_WORD` in `lib/eml/export.ts`).

  Zero `sorry`, zero custom axioms.
-/
import Eml.DirectedInf

namespace Eml.AppSub

open Eml Eml.DirectedInf

/-! ### Tokens with two variables -/

/-- RPN tokens: `1`, the variables `x` and `y`, and the `eml` gate. -/
inductive Tok where
  | one
  | x
  | y
  | gate
  deriving DecidableEq, Repr

/-- Stack evaluation of a token list (the `evalRpn` of `Eml.Binary`, with variables). -/
def evalTok {α : Type} (one x y : α) (op : α → α → α) : List Tok → List α → Option (List α)
  | [], st => some st
  | .one :: rest, st => evalTok one x y op rest (one :: st)
  | .x :: rest, st => evalTok one x y op rest (x :: st)
  | .y :: rest, st => evalTok one x y op rest (y :: st)
  | .gate :: rest, b :: a :: st => evalTok one x y op rest (op a b :: st)
  | .gate :: _, _ => none

/-- Replace the variables of a template by token lists. `1` and the gate stay put. -/
def Tok.subst (X Y : List Tok) : List Tok → List Tok
  | [] => []
  | .x :: rest => X ++ Tok.subst X Y rest
  | .y :: rest => Y ++ Tok.subst X Y rest
  | t :: rest => t :: Tok.subst X Y rest

theorem evalTok_append {α : Type} (one x y : α) (op : α → α → α) (A B : List Tok) (st : List α) :
    evalTok one x y op (A ++ B) st = (evalTok one x y op A st).bind (evalTok one x y op B) := by
  induction A generalizing st with
  | nil => rfl
  | cons t rest ih =>
    cases t with
    | one => exact ih (one :: st)
    | x => exact ih (x :: st)
    | y => exact ih (y :: st)
    | gate =>
      cases st with
      | nil => rfl
      | cons b st1 =>
        cases st1 with
        | nil => rfl
        | cons a st2 => exact ih (op a b :: st2)

/-- A token list that returns `pre` on `base` returns `pre` in front of any extra stack,
    and never reads that extra stack. -/
theorem evalTok_detach {α : Type} (one x y : α) (op : α → α → α) :
    ∀ (A : List Tok) (base extra : List α) {pre : List α},
      evalTok one x y op A base = some pre →
      evalTok one x y op A (base ++ extra) = some (pre ++ extra)
  | [], _, extra, _, h => by
      simp [evalTok] at h
      subst h
      rfl
  | .one :: rest, base, extra, _, h => by
      simp [evalTok] at h
      simpa [evalTok, List.cons_append] using evalTok_detach one x y op rest (one :: base) extra h
  | .x :: rest, base, extra, _, h => by
      simp [evalTok] at h
      simpa [evalTok, List.cons_append] using evalTok_detach one x y op rest (x :: base) extra h
  | .y :: rest, base, extra, _, h => by
      simp [evalTok] at h
      simpa [evalTok, List.cons_append] using evalTok_detach one x y op rest (y :: base) extra h
  | .gate :: rest, base, extra, _, h => by
      cases base with
      | nil => simp [evalTok] at h
      | cons b base1 =>
        cases base1 with
        | nil => simp [evalTok] at h
        | cons a base2 =>
          simp [evalTok] at h
          simpa [evalTok, List.cons_append] using
            evalTok_detach one x y op rest (op a b :: base2) extra h

theorem evalTok_stack {α : Type} (one x y : α) (op : α → α → α) (A : List Tok) (st : List α) {v : α}
    (h : evalTok one x y op A [] = some [v]) :
    evalTok one x y op A st = some (v :: st) := by
  simpa using evalTok_detach one x y op A [] st h

theorem evalTok_subst {α : Type} (one x y : α) (op : α → α → α) (X Y T : List Tok) {vx vy : α}
    (hX : evalTok one x y op X [] = some [vx]) (hY : evalTok one x y op Y [] = some [vy])
    (st : List α) :
    evalTok one x y op (Tok.subst X Y T) st = evalTok one vx vy op T st := by
  induction T generalizing st with
  | nil => rfl
  | cons t rest ih =>
    cases t with
    | one =>
      simp only [Tok.subst, evalTok]
      exact ih (one :: st)
    | x =>
      rw [Tok.subst, evalTok_append, evalTok_stack _ _ _ _ _ _ hX]
      simpa [evalTok] using ih (vx :: st)
    | y =>
      rw [Tok.subst, evalTok_append, evalTok_stack _ _ _ _ _ _ hY]
      simpa [evalTok] using ih (vy :: st)
    | gate =>
      cases st with
      | nil => rfl
      | cons b st1 =>
        cases st1 with
        | nil => rfl
        | cons a st2 =>
          simp only [Tok.subst, evalTok]
          exact ih (op a b :: st2)

/-- What the calculator compiles `x − y` to: 249 tokens, `1`, `x`, `y` and `E` (gate),
    `APP_SUB_WORD` in `lib/eml/export.ts`. The bridge checks this list against the compiler. -/
def appSubToks : List Tok :=
  [
    .one, .one, .one, .one, .one, .one, .one, .one, .one, .one, .one, .one,
    .one, .gate, .gate, .gate, .one, .gate, .gate, .one, .one, .gate, .gate, .one,
    .gate, .gate, .gate, .gate, .one, .gate, .gate, .one, .one, .one, .one, .one,
    .one, .one, .y, .gate, .gate, .one, .gate, .gate, .y, .gate, .one, .gate,
    .gate, .one, .gate, .gate, .one, .gate, .gate, .gate, .one, .gate, .gate, .one,
    .gate, .one, .one, .one, .gate, .one, .one, .gate, .gate, .gate, .gate, .gate,
    .gate, .one, .gate, .gate, .one, .one, .one, .one, .one, .one, .one, .one,
    .one, .one, .one, .one, .gate, .gate, .gate, .one, .gate, .gate, .one, .one,
    .gate, .gate, .one, .gate, .gate, .gate, .gate, .one, .gate, .gate, .one, .one,
    .one, .one, .one, .one, .one, .y, .gate, .gate, .one, .gate, .gate, .y,
    .gate, .one, .gate, .gate, .one, .gate, .gate, .one, .gate, .gate, .gate, .one,
    .gate, .gate, .one, .gate, .one, .one, .one, .gate, .one, .one, .gate, .gate,
    .gate, .gate, .gate, .gate, .one, .gate, .gate, .one, .x, .gate, .one, .gate,
    .gate, .one, .one, .one, .one, .one, .one, .one, .one, .one, .one, .one,
    .one, .gate, .gate, .gate, .one, .gate, .gate, .one, .one, .gate, .gate, .one,
    .gate, .gate, .gate, .gate, .one, .gate, .gate, .one, .one, .one, .one, .one,
    .one, .one, .y, .gate, .gate, .one, .gate, .gate, .y, .gate, .one, .gate,
    .gate, .one, .gate, .gate, .one, .gate, .gate, .gate, .one, .gate, .gate, .one,
    .gate, .one, .one, .one, .gate, .one, .one, .gate, .gate, .gate, .gate, .gate,
    .gate, .one, .gate, .gate, .one, .y, .gate, .one, .gate, .gate, .one, .gate,
    .one, .gate, .gate, .gate, .one, .gate, .gate, .one, .gate]


/-! ### The circuit, piece by piece -/

/-- `dirEmlDiv a b = exp (divBody a b)`. -/
noncomputable def divBody (a b : EmlDir) : EmlDir :=
  dirEml (dirEmlLn (dirEml (.finite 1) b)) (dirEmlExp (dirEml (.finite 1) a))

/-- `dirEmlMul a b = exp (mulBody a b)`. -/
noncomputable def mulBody (a b : EmlDir) : EmlDir :=
  dirEml (.finite 1) (dirEmlExp (dirEml (dirEmlLn (dirEml (.finite 1) a)) b))

/-- `dirEmlSqrt w = exp (sqrtBody w)`. -/
noncomputable def sqrtBody (w : EmlDir) : EmlDir :=
  dirEmlDiv (dirEmlLn w) dirCTwo

/-- The compiler's `subOfExp`: for a left operand `exp H`, `eml(H, exp v)`. -/
noncomputable def shortSub (H v : EmlDir) : EmlDir :=
  dirEml H (dirEmlExp v)

/-- The K 21 word `111111E1EEEE11E1E1EEE` (through `ln 0`). -/
noncomputable def dirCIpi : EmlDir :=
  dirEml (.finite 1)
    (dirEml (dirEml (.finite 1) (dirEml (.finite 1)
      (dirEml (.finite 1) (dirEml (dirEml (.finite 1) (.finite 1)) (.finite 1)))))
      (dirEml (dirEml (dirEml (.finite 1) (.finite 1)) (.finite 1)) (.finite 1)))

/-- `B = 111E11EEE = e − ln(e^e − 1) ∈ (0, 1)`. No `ln 0`. -/
noncomputable def dirCBias : EmlDir :=
  dirEml (.finite 1)
    (dirEml (dirEml (.finite 1) (.finite 1)) (dirEml (.finite 1) (.finite 1)))

/-- The real value of `B`. -/
noncomputable def biasReal : ℝ :=
  Real.exp 1 - Real.log (Real.exp (Real.exp 1) - 1)

/-- `e^e − 1 > 0`, so `B` is defined. -/
theorem exp_exp_sub_one_pos : (0 : ℝ) < Real.exp (Real.exp 1) - 1 := by
  have h : (1 : ℝ) < Real.exp (Real.exp 1) := by
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ < Real.exp (Real.exp 1) := (Real.exp_lt_exp).2 (Real.exp_pos 1)
  linarith [h]

theorem biasReal_pos : 0 < biasReal := by
  unfold biasReal
  have hlt : Real.exp (Real.exp 1) - 1 < Real.exp (Real.exp 1) := by linarith
  have hlog := Real.log_lt_log exp_exp_sub_one_pos hlt
  rw [Real.log_exp (Real.exp 1)] at hlog
  linarith [hlog]

theorem biasReal_lt_one : biasReal < 1 := by
  unfold biasReal
  have he : (1 : ℝ) < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_d9]
  have hexp : (1 : ℝ) < Real.exp (Real.exp 1 - 1) := by
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ < Real.exp (Real.exp 1 - 1) := (Real.exp_lt_exp).2 (by linarith [he])
  have hmul : Real.exp (Real.exp 1 - 1) * Real.exp 1 = Real.exp (Real.exp 1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod : (1 : ℝ) < Real.exp (Real.exp 1 - 1) * (Real.exp 1 - 1) := by
    calc (1 : ℝ) < Real.exp (Real.exp 1 - 1) * 1 := by nlinarith [hexp]
      _ < Real.exp (Real.exp 1 - 1) * (Real.exp 1 - 1) :=
        mul_lt_mul_of_pos_left he (Real.exp_pos _)
  have hdist : Real.exp (Real.exp 1 - 1) * (Real.exp 1 - 1)
      = Real.exp (Real.exp 1) - Real.exp (Real.exp 1 - 1) := by
    rw [mul_sub, hmul, mul_one]
  have hstep : Real.exp (Real.exp 1 - 1) < Real.exp (Real.exp 1) - 1 := by
    linarith [hprod, hdist]
  have hlog : Real.exp 1 - 1 < Real.log (Real.exp (Real.exp 1) - 1) := by
    have h := Real.log_lt_log (Real.exp_pos _) hstep
    rwa [Real.log_exp (Real.exp 1 - 1)] at h
  linarith [hlog]

theorem log_bias_neg : Real.log biasReal < 0 := by
  rw [← Real.log_one]
  exact Real.log_lt_log biasReal_pos biasReal_lt_one

theorem dirCBias_eq : dirCBias = .finite (biasReal : ℂ) := by
  have he : dirEml (.finite 1) (.finite 1) = .finite (Complex.exp 1) := by
    rw [dirEml_finite one_ne_zero]
    congr 1
    exact cE_eq_exp_one
  have hpair : dirEml (.finite (Complex.exp 1)) (.finite (Complex.exp 1))
      = .finite (Complex.exp (Complex.exp 1) - 1) := by
    rw [dirEml_finite (Complex.exp_ne_zero _)]
    congr 1
    unfold eml
    rw [lowerLog_exp_of_im_zero (by simp : (1 : ℂ).im = 0)]
  unfold dirCBias
  rw [he, hpair]
  have hcast : Complex.exp (Complex.exp (1 : ℂ)) - 1
      = ((Real.exp (Real.exp 1) - 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    push_cast
    ring
  have hne : Complex.exp (Complex.exp (1 : ℂ)) - 1 ≠ 0 := by
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt exp_exp_sub_one_pos)
  rw [dirEml_finite hne]
  congr 1
  unfold eml biasReal
  rw [hcast, lowerLog_ofReal_pos exp_exp_sub_one_pos]
  rw [← Complex.ofReal_one, ← Complex.ofReal_exp]
  push_cast
  ring

/-- The minus word's `−∞`, `11111E1EEEE`. -/
noncomputable def dirStripNegInf : EmlDir :=
  dirEml (.finite 1) (dirEml (.finite 1) (dirEml (.finite 1)
    (dirEml (dirEml (.finite 1) (.finite 1)) (.finite 1))))

theorem dirStripNegInf_eq : dirStripNegInf = .negInf 0 := by
  have he1_im : (Complex.exp (1 : ℂ)).im = 0 := by rw [Complex.exp_im]; simp
  have h0 : dirEml (.finite 1) (dirEml (dirEml (.finite 1) (.finite 1)) (.finite 1))
      = .finite 0 := by
    rw [dirEml_finite one_ne_zero, dirEml_finite one_ne_zero,
      dirEml_finite (by rw [eml, lowerLog_one, sub_zero]; exact Complex.exp_ne_zero _)]
    congr 1
    exact cZero_eq_zero
  have hnegInf : dirEml (.finite 1) (dirEml (.finite 1) (.finite 0)) = .negInf 0 := by
    simp [dirEml, dirExp, dirLowerLog, dirSub, he1_im]
  unfold dirStripNegInf
  rw [h0, hnegInf]

/-- `k = √(y²) − ln B = s + c0`, with `c0 = −ln B > 0`. -/
noncomputable def appScale (y : EmlDir) : EmlDir :=
  dirEml (sqrtBody (dirEmlSqr y)) dirCBias

/-- The compiled `x − y`: `k · raw(x/k, y/k)`. `|y/k| < 1`, so no rotation. -/
noncomputable def appSub (x y : EmlDir) : EmlDir :=
  let k := appScale y
  dirEmlMul k (shortSub (divBody x k) (dirEmlDiv y k))

set_option maxRecDepth 100000 in
/-- The token list is that circuit, by unfolding alone. -/
theorem appSubToks_eval (x y : EmlDir) :
    evalTok (.finite 1) x y dirEml appSubToks [] = some [appSub x y] := by
  rfl

/-! ### The shortcut -/

theorem dirExp_dirEmlLn_finite (w : ℂ) : dirExp (dirEmlLn (.finite w)) = .finite w := by
  by_cases hw : w = 0
  · subst hw
    rw [dirEmlLn_zero]
    simp [dirExp]
  · rw [dirEmlLn_finite_ne_zero hw]
    simp [dirExp, Complex.exp_log hw]

/-- `eml(H, exp v) = eml(ln(exp H), exp v)` whenever `exp H` is finite. -/
theorem shortSub_eq {H : EmlDir} {w : ℂ} (hH : dirExp H = .finite w) (v : EmlDir) :
    shortSub H v = dirRawSub (dirEmlExp H) v := by
  unfold shortSub dirRawSub
  rw [dirEmlExp_eq H, hH]
  unfold dirEml
  rw [dirExp_dirEmlLn_finite, hH]

/-! ### `iπ` in `EmlDir` -/

theorem dirCIpi_eq : dirCIpi = .finite (Real.pi * Complex.I) := by
  have he1_im : (Complex.exp (1 : ℂ)).im = 0 := by rw [Complex.exp_im]; simp
  have h0 : dirEml (.finite 1) (dirEml (dirEml (.finite 1) (.finite 1)) (.finite 1)) =
      .finite 0 := by
    rw [dirEml_finite one_ne_zero, dirEml_finite one_ne_zero,
      dirEml_finite (by rw [eml, lowerLog_one, sub_zero]; exact Complex.exp_ne_zero _)]
    congr 1; exact cZero_eq_zero
  have hnegInf : dirEml (.finite 1) (dirEml (.finite 1) (.finite 0)) = .negInf 0 := by
    simp [dirEml, dirExp, dirLowerLog, dirSub, he1_im]
  have htree : dirEml (dirEml (dirEml (.finite 1) (.finite 1)) (.finite 1)) (.finite 1) =
      .finite (Complex.exp (Complex.exp (Complex.exp 1))) := by
    simp [dirEml, dirExp, dirLowerLog, dirSub, lowerLog_one]
  unfold dirCIpi
  rw [h0, hnegInf, htree]
  have hee_im : (Complex.exp (Complex.exp (1 : ℂ))).im = 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.ofReal_im]
  have hinner : dirEml (.negInf 0) (.finite (Complex.exp (Complex.exp (Complex.exp 1)))) =
      .finite (-Complex.exp (Complex.exp 1)) := by
    have h10 : ¬ ((1 : ℝ) < 0) := by norm_num
    simp [dirEml, dirExp, dirLowerLog, dirSub, Complex.exp_ne_zero, lowerLog_exp_of_im_zero hee_im, h10]
  rw [hinner]
  have hneg_ee : -Real.exp (Real.exp 1) < 0 := by linarith [Real.exp_pos (Real.exp 1)]
  have hcast_ee : -Complex.exp (Complex.exp (1 : ℂ)) = ((-Real.exp (Real.exp 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp, ← Complex.ofReal_exp]; push_cast; rfl
  have hne : -Complex.exp (Complex.exp (1 : ℂ)) ≠ 0 := by
    rw [hcast_ee]; exact Complex.ofReal_ne_zero.mpr (ne_of_lt hneg_ee)
  rw [dirEml_finite hne]
  congr 1
  unfold eml
  rw [hcast_ee, lowerLog_ofReal_neg hneg_ee, neg_neg, Real.log_exp]
  rw [← Complex.ofReal_one, ← Complex.ofReal_exp]
  ring

/-! ### `|z| < 1` sits in the strip, and the scale is strictly larger than `|y|` -/

theorem abs_cpow_half {w : ℂ} (hw : w ≠ 0) :
    ‖w ^ ((1 : ℂ) / 2)‖ = Real.sqrt ‖w‖ := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp]
  have hre : (Complex.log w * ((1 : ℂ) / 2)).re = Real.log ‖w‖ / 2 := by
    simp [Complex.log_re, div_eq_mul_inv]
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [hre, ← Real.log_sqrt (le_of_lt hpos), Real.exp_log (Real.sqrt_pos.mpr hpos)]

theorem strip_of_abs_lt_one {z : ℂ} (h : ‖z‖ < 1) :
    -Real.pi ≤ z.im ∧ z.im < Real.pi := by
  have him : |z.im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm z) h
  rcases abs_lt.mp him with ⟨lo, hi⟩
  constructor
  · linarith [Real.pi_gt_three]
  · linarith [Real.pi_gt_three]

/-- `eml(−∞, exp v) = −v` while `v` is inside the strip (`κ(v) = 0`). -/
theorem stripNeg_exp {v : ℂ} (h1 : -Real.pi ≤ v.im) (h2 : v.im < Real.pi) :
    dirEml dirStripNegInf (dirEmlExp (.finite v)) = .finite (-v) := by
  have hExp : dirExp (.negInf (0 : ℝ)) = .finite 0 := by
    simp only [dirExp, if_neg (show ¬ Real.cos (0 : ℝ) < 0 by simp)]
  have hlog : dirLowerLog (.finite (Complex.exp v)) = .finite (lowerLog (Complex.exp v)) := by
    simp only [dirLowerLog, if_neg (Complex.exp_ne_zero v)]
  unfold dirEml
  rw [dirStripNegInf_eq, hExp, dirEmlExp_eq]
  rw [show dirExp (.finite v) = .finite (Complex.exp v) from rfl, hlog]
  simp only [dirSub]
  rw [lowerLog_exp_eq_sub_unwind, lowerUnwind_of_strip h1 h2]
  simp

theorem appScale_of_sqrt {bk s : ℂ} (hs : dirEmlSqrt (dirEmlSqr (.finite bk)) = .finite s) :
    appScale (.finite bk) = .finite (s - (Real.log biasReal : ℂ)) := by
  have hexp : dirExp (sqrtBody (dirEmlSqr (.finite bk))) = .finite s := by
    rw [← dirEmlExp_eq]
    exact hs
  unfold appScale dirEml
  rw [hexp, dirCBias_eq]
  have hbne : (biasReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt biasReal_pos)
  have hlog : dirLowerLog (.finite (biasReal : ℂ)) = .finite (Real.log biasReal : ℂ) := by
    simp only [dirLowerLog, if_neg hbne, lowerLog_ofReal_pos biasReal_pos]
  rw [hlog]
  simp only [dirSub]

/-- The scale `√(bk²) − ln B` is `s − ln B` with `0 ≤ Re s` and `|s| = |bk|`. -/
theorem appScale_finite (bk : ℂ) : ∃ s : ℂ, 0 ≤ s.re ∧ ‖s‖ = ‖bk‖ ∧
    appScale (.finite bk) = .finite (s - (Real.log biasReal : ℂ)) := by
  by_cases hb : bk = 0
  · subst hb
    refine ⟨0, le_refl _, by simp, ?_⟩
    apply appScale_of_sqrt
    unfold dirEmlSqr
    rw [dirEmlMul_zero_zero, dirEmlSqrt_zero]
  · refine ⟨(bk * bk) ^ ((1 : ℂ) / 2), re_cpow_half_nonneg (bk * bk), ?_, ?_⟩
    · rw [abs_cpow_half (mul_ne_zero hb hb), norm_mul]
      rw [show ‖bk‖ * ‖bk‖ = ‖bk‖ ^ 2 by ring, Real.sqrt_sq (norm_nonneg bk)]
    · apply appScale_of_sqrt
      unfold dirEmlSqr
      rw [dirEmlMul_eq_of_ne_zero hb hb, dirEmlSqrt_finite (mul_ne_zero hb hb)]

/-- With a finite scale, `k · raw(a/k, b/k) = a − b`. -/
theorem appSub_finite (a b : ℂ) : appSub (.finite a) (.finite b) = .finite (a - b) := by
  obtain ⟨s, hs_re, hs_abs, hk0⟩ := appScale_finite b
  set c : ℝ := -Real.log biasReal
  have hc : 0 < c := by
    unfold c
    linarith [log_bias_neg]
  set κ : ℂ := s + (c : ℂ)
  have hk_eq : s - (Real.log biasReal : ℂ) = κ := by
    simp only [κ, c]
    push_cast
    ring
  have hk : appScale (.finite b) = .finite κ := by rw [hk0, hk_eq]
  have hk_re : 0 < κ.re := by
    simp only [κ, Complex.add_re, Complex.ofReal_re]
    linarith
  have hk_ne : κ ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.zero_re] at this
    linarith
  have hns : Complex.normSq κ = Complex.normSq s + 2 * c * s.re + c ^ 2 := by
    simp only [κ, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hs_ns : Complex.normSq s = Complex.normSq b := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hs_abs]
  have hlt : Complex.normSq b < Complex.normSq κ := by
    rw [hns, hs_ns]
    have hpos : 0 < 2 * c * s.re + c ^ 2 := by nlinarith [hs_re, hc]
    linarith
  have hnorm : ‖b / κ‖ < 1 := by
    have hsq : ‖b‖ ^ 2 < ‖κ‖ ^ 2 := by
      simpa [Complex.normSq_eq_norm_sq, pow_two] using hlt
    have hbk : ‖b‖ < ‖κ‖ := (sq_lt_sq₀ (norm_nonneg b) (norm_nonneg κ)).mp hsq
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hk_ne)]
    exact hbk
  have hstrip := strip_of_abs_lt_one hnorm
  unfold appSub
  dsimp only
  rw [hk]
  have hx : dirExp (divBody (.finite a) (.finite κ)) = .finite (a / κ) := by
    rw [← dirEmlExp_eq]
    exact dirEmlDiv_eq a hk_ne (le_of_lt hk_re)
  have hy : dirEmlDiv (.finite b) (.finite κ) = .finite (b / κ) :=
    dirEmlDiv_eq b hk_ne (le_of_lt hk_re)
  rw [shortSub_eq hx, dirEmlExp_eq, hx, hy, dirRawSub_eq,
    lowerUnwind_of_strip hstrip.1 hstrip.2]
  simp only [Int.cast_zero, mul_zero, add_zero]
  rw [dirEmlMul_eq hk_ne (le_of_lt hk_re)]
  congr 1
  rw [mul_sub, mul_div_cancel₀ _ hk_ne, mul_div_cancel₀ _ hk_ne]

/-- **The calculator's `x − y` circuit computes `a − b`** for every `a b : ℂ`, in `EmlDir`. -/
theorem appSub_correct (a b : ℂ) :
    evalTok (.finite 1) (.finite a) (.finite b) dirEml appSubToks [] = some [.finite (a - b)] := by
  rw [appSubToks_eval, appSub_finite]

end Eml.AppSub
