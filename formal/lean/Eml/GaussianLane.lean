/-
  Exact Gaussian-rational lane (`lib/eml/gaussian-lane.ts`, `gaussianArith` in
  `lib/eml/facts.ts`).

  A circuit is built from rational leaves, `i`, and the lane operations
  `add`, `sub`, `mul`, `div`, `neg`, `inv`, `sq`, and `dbl` (doubling is
  multiplication by `2`, matching `laneCombine` for `mulTwo` / `twoMul`).
  Division and inversion return `none` when the denominator is zero.

  `evalG` runs the circuit in `ℚ[i]` (`Gauss`, a pair of rationals).
  `evalC` runs the same circuit in `ℂ`, the field the EML arithmetic words
  denote. For every circuit whose Gaussian value is defined,
  `evalC c = embed (evalG c)`.

  Half-even rounding to `k` digits after the decimal point
  (`roundHalfEvenDecimal`) satisfies
  `|q - round(q)| ≤ (1/2) · 10^(−k)`. A tie `n + 1/2` rounds to the even
  integer, and a rational that is already a multiple of `10^(−k)` is fixed.

  Zero `sorry`, zero custom axioms.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Eml.GaussianLane

/-- A Gaussian rational `re + im · i` with `re, im : ℚ`. -/
@[ext]
structure Gauss where
  re : ℚ
  im : ℚ
  deriving DecidableEq

namespace Gauss

instance : Zero Gauss := ⟨⟨0, 0⟩⟩
instance : One Gauss := ⟨⟨1, 0⟩⟩
instance : Add Gauss := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg Gauss := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub Gauss := ⟨fun a b => a + -b⟩
instance : Mul Gauss := ⟨fun a b =>
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩

/-- `re² + im²`, the denominator of the inverse in `gaussianArith`. -/
def normSq (a : Gauss) : ℚ := a.re * a.re + a.im * a.im

/-- Inverse in `ℚ[i]`: `(re - im · i) / (re² + im²)`. Junk at `0`. -/
def inv (a : Gauss) : Gauss :=
  ⟨a.re / a.normSq, -(a.im / a.normSq)⟩

instance : Div Gauss := ⟨fun a b => a * b.inv⟩

@[simp] theorem zero_re : (0 : Gauss).re = 0 := rfl
@[simp] theorem zero_im : (0 : Gauss).im = 0 := rfl
@[simp] theorem one_re : (1 : Gauss).re = 1 := rfl
@[simp] theorem one_im : (1 : Gauss).im = 0 := rfl

/-- Embed `ℚ[i]` into `ℂ` by casting each part. -/
def embed (a : Gauss) : ℂ := (a.re : ℂ) + (a.im : ℂ) * Complex.I

@[simp] theorem embed_re (a : Gauss) : (embed a).re = (a.re : ℝ) := by
  simp [embed, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]

@[simp] theorem embed_im (a : Gauss) : (embed a).im = (a.im : ℝ) := by
  simp [embed, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]

theorem mul_re (a b : Gauss) : (a * b).re = a.re * b.re - a.im * b.im := rfl
theorem mul_im (a b : Gauss) : (a * b).im = a.re * b.im + a.im * b.re := rfl
theorem add_re (a b : Gauss) : (a + b).re = a.re + b.re := rfl
theorem add_im (a b : Gauss) : (a + b).im = a.im + b.im := rfl
theorem neg_re (a : Gauss) : (-a).re = -a.re := rfl
theorem neg_im (a : Gauss) : (-a).im = -a.im := rfl

theorem embed_zero : embed 0 = 0 := by
  apply Complex.ext <;> simp

theorem embed_one : embed 1 = 1 := by
  apply Complex.ext <;> simp

theorem embed_add (a b : Gauss) : embed (a + b) = embed a + embed b := by
  apply Complex.ext <;> simp [add_re, add_im, Complex.add_re, Complex.add_im]

theorem embed_neg (a : Gauss) : embed (-a) = -embed a := by
  apply Complex.ext <;> simp [neg_re, neg_im, Complex.neg_re, Complex.neg_im]

theorem embed_sub (a b : Gauss) : embed (a - b) = embed a - embed b := by
  change embed (a + -b) = embed a - embed b
  rw [embed_add, embed_neg, sub_eq_add_neg]

theorem embed_mul (a b : Gauss) : embed (a * b) = embed a * embed b := by
  apply Complex.ext
  · simp only [embed_re, embed_im, mul_re, Complex.mul_re]
    push_cast
    ring
  · simp only [embed_re, embed_im, mul_im, Complex.mul_im]
    push_cast
    ring

/-- A sum of rational squares vanishes only at the origin. -/
theorem sq_add_sq_eq_zero {a b : ℚ} (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  have ha : 0 ≤ a * a := mul_self_nonneg a
  have hb : 0 ≤ b * b := mul_self_nonneg b
  have hre : a * a = 0 := by
    have hle : a * a ≤ a * a + b * b := le_add_of_nonneg_right hb
    exact le_antisymm (h ▸ hle) ha
  have him : b * b = 0 := by
    have hle : b * b ≤ a * a + b * b := le_add_of_nonneg_left ha
    exact le_antisymm (h ▸ hle) hb
  exact ⟨mul_self_eq_zero.mp hre, mul_self_eq_zero.mp him⟩

theorem normSq_eq_zero {a : Gauss} : a.normSq = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h0 := sq_add_sq_eq_zero (a := a.re) (b := a.im) h
    ext <;> simp [h0]
  · rintro rfl
    simp [normSq]

theorem embed_eq_zero {a : Gauss} : embed a = 0 ↔ a = 0 := by
  constructor
  · intro h
    ext
    · have hr : (embed a).re = 0 := by
        rw [h]
        rfl
      rw [embed_re] at hr
      exact_mod_cast hr
    · have hi : (embed a).im = 0 := by
        rw [h]
        rfl
      rw [embed_im] at hi
      exact_mod_cast hi
  · rintro rfl
    exact embed_zero

theorem normSq_embed (a : Gauss) : Complex.normSq (embed a) = (a.normSq : ℝ) := by
  rw [Complex.normSq_apply, embed_re, embed_im, normSq]
  push_cast
  ring

theorem embed_inv {a : Gauss} (ha : a ≠ 0) : embed a.inv = (embed a)⁻¹ := by
  have hn : a.normSq ≠ 0 := normSq_eq_zero.not.mpr ha
  have hne : embed a ≠ 0 := embed_eq_zero.not.mpr ha
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne]
  apply Complex.ext
  · simp only [Complex.mul_re, embed_re, embed_im, inv, Complex.one_re]
    rw [Rat.cast_div, Rat.cast_neg, Rat.cast_div]
    field_simp [hn]
    rw [normSq]
    push_cast
    ring
  · simp only [Complex.mul_im, embed_re, embed_im, inv, Complex.one_im]
    rw [Rat.cast_div, Rat.cast_neg, Rat.cast_div]
    field_simp [hn]
    rw [normSq]
    push_cast
    ring

theorem embed_div {a b : Gauss} (hb : b ≠ 0) : embed (a / b) = embed a / embed b := by
  change embed (a * b.inv) = embed a / embed b
  rw [embed_mul, embed_inv hb, div_eq_mul_inv]

/-- `laneCombine` negation is subtraction from zero. -/
theorem neg_eq_sub_zero (a : Gauss) : -a = (0 : Gauss) - a := by
  change -a = (0 : Gauss) + -a
  ext <;> simp [add_re, add_im, neg_re, neg_im, zero_re, zero_im]

/-- `laneCombine` inversion is division of one by the value. -/
theorem inv_eq_one_div (a : Gauss) : a.inv = (1 : Gauss) / a := by
  change a.inv = (1 : Gauss) * a.inv
  ext <;> simp [mul_re, mul_im, one_re, one_im, inv]

/-- `laneCombine` doubling (`mulTwo` / `twoMul`) is multiplication by `2`. -/
theorem two_mul (a : Gauss) : (⟨2, 0⟩ : Gauss) * a = a + a := by
  ext <;> simp [mul_re, mul_im, add_re, add_im] <;> ring

theorem embed_two : embed (⟨2, 0⟩ : Gauss) = 2 := by
  apply Complex.ext <;> simp

end Gauss

/-- A pure Gaussian-rational arithmetic circuit. -/
inductive Circuit where
  | rat (q : ℚ)
  | i
  | add (x y : Circuit)
  | sub (x y : Circuit)
  | mul (x y : Circuit)
  | div (x y : Circuit)
  | neg (x : Circuit)
  | inv (x : Circuit)
  | sq (x : Circuit)
  | dbl (x : Circuit)
  deriving DecidableEq

/-- Exact `ℚ[i]` evaluation. `none` on division or inversion by zero. -/
def evalG : Circuit → Option Gauss
  | .rat q => some ⟨q, 0⟩
  | .i => some ⟨0, 1⟩
  | .add x y => (evalG x).bind fun a => (evalG y).map fun b => a + b
  | .sub x y => (evalG x).bind fun a => (evalG y).map fun b => a - b
  | .mul x y => (evalG x).bind fun a => (evalG y).map fun b => a * b
  | .div x y => (evalG x).bind fun a => (evalG y).bind fun b =>
      if b = 0 then none else some (a / b)
  | .neg x => (evalG x).map fun a => (0 : Gauss) - a
  | .inv x => (evalG x).bind fun a =>
      if a = 0 then none else some ((1 : Gauss) / a)
  | .sq x => (evalG x).map fun a => a * a
  | .dbl x => (evalG x).map fun a => a * (⟨2, 0⟩ : Gauss)

/-- The same circuit in `ℂ`. Division by zero is the field's junk value;
    the soundness theorem is stated only where `evalG` succeeds. -/
noncomputable def evalC : Circuit → ℂ
  | .rat q => (q : ℂ)
  | .i => Complex.I
  | .add x y => evalC x + evalC y
  | .sub x y => evalC x - evalC y
  | .mul x y => evalC x * evalC y
  | .div x y => evalC x / evalC y
  | .neg x => -evalC x
  | .inv x => (evalC x)⁻¹
  | .sq x => evalC x * evalC x
  | .dbl x => evalC x * 2

/-- A well-defined Gaussian circuit, embedded in `ℂ`, is the complex circuit. -/
theorem evalC_eq_embed {c : Circuit} {g : Gauss} (h : evalG c = some g) :
    evalC c = Gauss.embed g := by
  induction c generalizing g with
  | rat q =>
    simp only [evalG, Option.some.injEq] at h
    subst h
    apply Complex.ext <;> simp [evalC, Gauss.embed_re, Gauss.embed_im]
  | i =>
    simp only [evalG, Option.some.injEq] at h
    subst h
    apply Complex.ext <;> simp [evalC, Gauss.embed_re, Gauss.embed_im, Complex.I_re, Complex.I_im]
  | add x y ihx ihy =>
    rw [evalG] at h
    cases hx : evalG x with
    | none =>
      simp [hx] at h
    | some a =>
      cases hy : evalG y with
      | none =>
        simp [hx, hy] at h
      | some b =>
        simp only [hx, hy, Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        rw [evalC, ihx hx, ihy hy, Gauss.embed_add]
  | sub x y ihx ihy =>
    rw [evalG] at h
    cases hx : evalG x with
    | none =>
      simp [hx] at h
    | some a =>
      cases hy : evalG y with
      | none =>
        simp [hx, hy] at h
      | some b =>
        simp only [hx, hy, Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        rw [evalC, ihx hx, ihy hy, Gauss.embed_sub]
  | mul x y ihx ihy =>
    rw [evalG] at h
    cases hx : evalG x with
    | none =>
      simp [hx] at h
    | some a =>
      cases hy : evalG y with
      | none =>
        simp [hx, hy] at h
      | some b =>
        simp only [hx, hy, Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        rw [evalC, ihx hx, ihy hy, Gauss.embed_mul]
  | div x y ihx ihy =>
    rw [evalG] at h
    cases hx : evalG x with
    | none =>
      simp [hx] at h
    | some a =>
      cases hy : evalG y with
      | none =>
        simp [hx, hy] at h
      | some b =>
        by_cases hb : b = 0
        · simp [hx, hy, hb] at h
        · simp only [hx, hy, Option.bind_some] at h
          rw [if_neg hb] at h
          simp only [Option.some.injEq] at h
          subst h
          rw [evalC, ihx hx, ihy hy, Gauss.embed_div hb]
  | neg x ih =>
    rw [evalG] at h
    cases hx : evalG x with
    | none =>
      simp [hx] at h
    | some a =>
      simp only [hx, Option.map_some, Option.some.injEq] at h
      subst h
      rw [evalC, ih hx, ← Gauss.embed_neg, Gauss.neg_eq_sub_zero]
  | inv x ih =>
    rw [evalG] at h
    cases hx : evalG x with
    | none =>
      simp [hx] at h
    | some a =>
      by_cases ha : a = 0
      · simp [hx, ha] at h
      · rw [hx, Option.bind_some, if_neg ha] at h
        simp only [Option.some.injEq] at h
        subst h
        rw [evalC, ih hx, ← Gauss.inv_eq_one_div, Gauss.embed_inv ha]
  | sq x ih =>
    rw [evalG] at h
    cases hx : evalG x with
    | none =>
      simp [hx] at h
    | some a =>
      simp only [hx, Option.map_some, Option.some.injEq] at h
      subst h
      rw [evalC, ih hx, Gauss.embed_mul]
  | dbl x ih =>
    rw [evalG] at h
    cases hx : evalG x with
    | none =>
      simp [hx] at h
    | some a =>
      simp only [hx, Option.map_some, Option.some.injEq] at h
      subst h
      rw [evalC, ih hx, Gauss.embed_mul, Gauss.embed_two]

/-- `evalC` on a successful Gaussian value is the embedding of that value. -/
theorem evalC_eq_map_embed (c : Circuit) :
    evalG c = none ∨ ∃ g, evalG c = some g ∧ evalC c = Gauss.embed g := by
  cases hg : evalG c with
  | none =>
    exact Or.inl rfl
  | some g =>
    exact Or.inr ⟨g, rfl, evalC_eq_embed hg⟩

/-! ### Half-even decimal rounding

`roundHalfEven` is rounding to the nearest integer, with ties (`n + 1/2`)
sent to the even integer. `roundHalfEvenDecimal q k` scales by `10^k`,
rounds, and scales back, so the error is at most half a unit in the last place.
-/

/-- Fractional part bounds: `0 ≤ x - ⌊x⌋ < 1`. -/
theorem fract_bounds (x : ℚ) : 0 ≤ x - (⌊x⌋ : ℚ) ∧ x - (⌊x⌋ : ℚ) < 1 := by
  have hb := Int.floor_eq_iff.mp (Eq.refl ⌊x⌋)
  constructor
  · exact sub_nonneg.mpr hb.1
  · rw [sub_lt_iff_lt_add, add_comm]
    exact hb.2

/-- Half-even rounding of a rational to an integer. -/
def roundHalfEven (x : ℚ) : ℤ :=
  let n := ⌊x⌋
  let f := x - (n : ℚ)
  if f < (1 : ℚ) / 2 then n
  else if (1 : ℚ) / 2 < f then n + 1
  else if n % 2 = 0 then n else n + 1

theorem roundHalfEven_of_fract_lt {x : ℚ} (h : x - (⌊x⌋ : ℚ) < (1 : ℚ) / 2) :
    roundHalfEven x = ⌊x⌋ := by
  unfold roundHalfEven
  rw [if_pos h]

theorem roundHalfEven_of_fract_gt {x : ℚ} (h : (1 : ℚ) / 2 < x - (⌊x⌋ : ℚ)) :
    roundHalfEven x = ⌊x⌋ + 1 := by
  unfold roundHalfEven
  have hnot : ¬ x - (⌊x⌋ : ℚ) < (1 : ℚ) / 2 := by linarith
  rw [if_neg hnot, if_pos h]

theorem roundHalfEven_of_fract_eq {x : ℚ} (h : x - (⌊x⌋ : ℚ) = (1 : ℚ) / 2) :
    roundHalfEven x = if ⌊x⌋ % 2 = 0 then ⌊x⌋ else ⌊x⌋ + 1 := by
  unfold roundHalfEven
  have hnotlt : ¬ x - (⌊x⌋ : ℚ) < (1 : ℚ) / 2 := by linarith
  have hnotgt : ¬ (1 : ℚ) / 2 < x - (⌊x⌋ : ℚ) := by linarith
  rw [if_neg hnotlt, if_neg hnotgt]

/-- An integer is already rounded. -/
theorem roundHalfEven_intCast (n : ℤ) : roundHalfEven (n : ℚ) = n := by
  have hfl : ⌊(n : ℚ)⌋ = n := Int.floor_intCast n
  have hlt : (n : ℚ) - (⌊(n : ℚ)⌋ : ℚ) < (1 : ℚ) / 2 := by
    rw [hfl]
    norm_num
  rw [roundHalfEven_of_fract_lt hlt, hfl]

/-- A tie `n + 1/2` rounds to the even neighbour of `n`. -/
theorem roundHalfEven_half (n : ℤ) :
    roundHalfEven ((n : ℚ) + 1 / 2) = if n % 2 = 0 then n else n + 1 := by
  have hfl : ⌊(n : ℚ) + 1 / 2⌋ = n := by
    rw [Int.floor_eq_iff]
    constructor
    · have h0 : (0 : ℚ) ≤ 1 / 2 := by norm_num
      exact le_add_of_nonneg_right h0
    · have h1 : (1 : ℚ) / 2 < 1 := by norm_num
      linarith
  have hf : ((n : ℚ) + 1 / 2) - (⌊(n : ℚ) + 1 / 2⌋ : ℚ) = 1 / 2 := by
    rw [hfl]
    ring
  rw [roundHalfEven_of_fract_eq hf, hfl]

/-- The integer chosen on a tie is even. -/
theorem even_roundHalfEven_half (n : ℤ) : Even (roundHalfEven ((n : ℚ) + 1 / 2)) := by
  rw [roundHalfEven_half]
  by_cases h : n % 2 = 0
  · simp only [h, ite_true]
    refine ⟨n / 2, ?_⟩
    have hmod := Int.emod_add_mul_ediv n 2
    rw [h, zero_add, two_mul] at hmod
    exact hmod.symm
  · simp only [h, ite_false]
    refine ⟨(n + 1) / 2, ?_⟩
    have hmod := Int.emod_add_mul_ediv (n + 1) 2
    have h0 : (n + 1) % 2 = 0 := by omega
    rw [h0, zero_add, two_mul] at hmod
    exact hmod.symm

/-- Distance from a rational to its half-even integer is at most `1/2`. -/
theorem abs_sub_roundHalfEven_le (x : ℚ) :
    |x - (roundHalfEven x : ℚ)| ≤ (1 : ℚ) / 2 := by
  have hb := fract_bounds x
  by_cases hlt : x - (⌊x⌋ : ℚ) < (1 : ℚ) / 2
  · rw [roundHalfEven_of_fract_lt hlt, abs_of_nonneg hb.1]
    exact le_of_lt hlt
  · by_cases hgt : (1 : ℚ) / 2 < x - (⌊x⌋ : ℚ)
    · rw [roundHalfEven_of_fract_gt hgt]
      have hsub : x - ((⌊x⌋ + 1 : ℤ) : ℚ) = (x - (⌊x⌋ : ℚ)) - 1 := by
        push_cast
        ring
      rw [hsub, abs_of_neg (by linarith [hb.2])]
      linarith
    · have hf : x - (⌊x⌋ : ℚ) = (1 : ℚ) / 2 := by
        exact le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      rw [roundHalfEven_of_fract_eq hf]
      split_ifs with hpar
      · rw [hf, abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2)]
      · have hsub : x - ((⌊x⌋ + 1 : ℤ) : ℚ) = (x - (⌊x⌋ : ℚ)) - 1 := by
          push_cast
          ring
        rw [hsub, hf]
        norm_num

/-- Half-even rounding of `q` to `k` digits after the decimal point. -/
def roundHalfEvenDecimal (q : ℚ) (k : ℕ) : ℚ :=
  (roundHalfEven (q * (10 : ℚ) ^ k) : ℚ) / (10 : ℚ) ^ k

/-- A multiple of `10^(−k)` is unchanged by rounding to `k` decimal places. -/
theorem roundHalfEvenDecimal_eq_of_int (n : ℤ) (k : ℕ) :
    roundHalfEvenDecimal ((n : ℚ) / (10 : ℚ) ^ k) k = (n : ℚ) / (10 : ℚ) ^ k := by
  unfold roundHalfEvenDecimal
  have hs : (10 : ℚ) ^ k ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hs, roundHalfEven_intCast]

/-- `|q - roundHalfEvenDecimal q k| ≤ (1/2) · 10^(−k)`. -/
theorem abs_sub_roundHalfEvenDecimal_le (q : ℚ) (k : ℕ) :
    |q - roundHalfEvenDecimal q k| ≤ (1 / 2) * (10 : ℚ) ^ (-(k : ℤ)) := by
  unfold roundHalfEvenDecimal
  set s : ℚ := (10 : ℚ) ^ k
  set m : ℤ := roundHalfEven (q * s)
  have hs : (0 : ℚ) < s := by
    unfold s
    positivity
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hdist : |q * s - (m : ℚ)| ≤ 1 / 2 := abs_sub_roundHalfEven_le (q * s)
  have hrewrite : q - (m : ℚ) / s = (q * s - (m : ℚ)) / s := by
    field_simp [hs0]
  rw [hrewrite]
  have habs : |(q * s - (m : ℚ)) / s| = |q * s - (m : ℚ)| / s := by
    rw [abs_div, abs_of_pos hs]
  rw [habs]
  have hdiv : |q * s - (m : ℚ)| / s ≤ (1 / 2) / s :=
    div_le_div_of_nonneg_right hdist (le_of_lt hs)
  have hscale : (1 / 2) / s = (1 / 2) * (10 : ℚ) ^ (-(k : ℤ)) := by
    simp only [s, div_eq_mul_inv, zpow_neg, zpow_natCast]
  exact hdiv.trans (le_of_eq hscale)

/-- The same half-ulp bound after casting to `ℝ`. -/
theorem abs_sub_roundHalfEvenDecimal_le_real (q : ℚ) (k : ℕ) :
    |(q : ℝ) - (roundHalfEvenDecimal q k : ℝ)| ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ (-(k : ℤ)) := by
  rw [← Rat.cast_sub, ← Rat.cast_abs]
  have hrhs : (1 / 2 : ℝ) * (10 : ℝ) ^ (-(k : ℤ)) =
      (((1 : ℚ) / 2) * (10 : ℚ) ^ (-(k : ℤ)) : ℝ) := by
    push_cast
    rfl
  rw [hrhs]
  exact_mod_cast abs_sub_roundHalfEvenDecimal_le q k

end Eml.GaussianLane
