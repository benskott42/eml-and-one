/-
  Machine-checked unconditional EML minimality lower bounds beyond `0` at K = 7,
  in the phase-free extended domain `EmlExt` (`ln 0 = -∞`):
    - `negInf_minimal_k11`: no valid program of length `K ≤ 9` evaluates to `-∞`
      (matching the K = 11 record `0x7d0`).
    - `negOne_minimal_k15`: no valid program of length `K ≤ 13` evaluates to `-1`
      (matching the K = 15 record `0x7d0c`).
    - `two_gt_k13`, `negTwo_gt_k13`, `i_gt_k13`, `pi_gt_k13`, `ipi_gt_k13`:
      no valid program of length `K ≤ 13` evaluates to `2`, `-2`, `i`, `π`, or `iπ`.

  Enumeration over all Catalan trees (`23` for `K ≤ 9`, `197` for `K ≤ 13`) is
  certified in the Lean kernel via `Eml.Cert.certifyExt`, `Eml.Cert.bnd`, and a
  coarse real-interval bounder for large `exp` towers, plus direct proofs for the
  4 remaining `K = 13` trees (`tNan`, `tExp3m1`, `tPosSmall`, `tIpiNear`).

  Zero external tools, zero `sorry`, zero custom axioms.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Eml.Basic
import Eml.Binary
import Eml.TreeBijection
import Eml.Extended
import Eml.CertExt

namespace Eml.MinimalityExt

open Eml
open Eml.Binary
open Eml.TreeBijection
open Eml.Extended
open Eml.Cert

/-! ### Exhaustive Catalan enumeration of EML trees by gate count -/

/-- Memoized reverse list `[gates n, gates (n-1), ..., gates 0]` built by structural
    recursion on `n` so kernel `decide` reduces without `WellFounded.fix`. -/
private def treesRev : Nat → List (List EmlTree)
  | 0 => [[.one]]
  | n + 1 =>
    let prev := treesRev n
    let cur := (prev.reverse.zip prev).flatMap fun (ls, rs) =>
      ls.flatMap fun a => rs.map fun b => EmlTree.eml a b
    cur :: prev

/-- All `EmlTree`s with exactly `n` gates, in Catalan recursion order. -/
def treesOfGates (n : Nat) : List EmlTree :=
  (treesRev n).headD []

/-- All `EmlTree`s with at most `n` gates (`K ≤ 2 * n + 1`). -/
def treesUpTo (n : Nat) : List EmlTree :=
  (treesRev n).reverse.flatten

private theorem treesRev_length (n : Nat) : (treesRev n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [treesRev, ih]

private theorem treesRev_reverse_getElem? (n k : Nat) (hk : k ≤ n) :
    (treesRev n).reverse[k]? = some (treesOfGates k) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ m ih =>
    simp only [treesRev, List.reverse_cons]
    by_cases hkm : k ≤ m
    · rw [List.getElem?_append_left (by simp [treesRev_length]; omega)]
      exact ih k hkm
    · have hk_eq : k = m + 1 := by omega
      subst hk_eq
      have hlen : (treesRev m).reverse.length = m + 1 := by
        simp [treesRev_length]
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      rfl

private theorem treesRev_getElem? (n k : Nat) (hk : k ≤ n) :
    (treesRev n)[k]? = some (treesOfGates (n - k)) := by
  have hlen : (treesRev n).length = n + 1 := treesRev_length n
  have hrev := treesRev_reverse_getElem? n (n - k) (by omega)
  rw [List.getElem?_reverse (by omega), hlen, show n + 1 - 1 - (n - k) = k by omega] at hrev
  exact hrev

private theorem mem_zip_of_getElem? {α β : Type} :
    ∀ (xs : List α) (ys : List β) (i : Nat) (a : α) (b : β),
      xs[i]? = some a → ys[i]? = some b → (a, b) ∈ xs.zip ys
  | [], _, _, _, _, hx, _ => by simp at hx
  | _, [], _, _, _, _, hy => by simp at hy
  | x :: xs, y :: ys, 0, a, b, hx, hy => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
    subst hx; subst hy
    simp [List.zip]
  | _ :: xs, _ :: ys, i + 1, a, b, hx, hy => by
    simp only [List.getElem?_cons_succ] at hx hy
    exact List.mem_cons_of_mem _ (mem_zip_of_getElem? xs ys i a b hx hy)

theorem mem_treesOfGates_self (t : EmlTree) : t ∈ treesOfGates t.gates := by
  induction t with
  | one => simp [treesOfGates, treesRev, EmlTree.gates]
  | eml a b iha ihb =>
    set m := a.gates + b.gates
    have hg : (EmlTree.eml a b).gates = m + 1 := rfl
    rw [hg]
    change EmlTree.eml a b ∈
      (((treesRev m).reverse.zip (treesRev m)).flatMap fun (ls, rs) =>
        ls.flatMap fun x => rs.map fun y => EmlTree.eml x y)
    rw [List.mem_flatMap]
    have h1 : (treesRev m).reverse[a.gates]? = some (treesOfGates a.gates) :=
      treesRev_reverse_getElem? m a.gates (by omega)
    have h2 : (treesRev m)[a.gates]? = some (treesOfGates b.gates) := by
      have := treesRev_getElem? m a.gates (by omega)
      simpa [m, Nat.add_sub_cancel_left] using this
    refine ⟨(treesOfGates a.gates, treesOfGates b.gates),
      mem_zip_of_getElem? _ _ a.gates _ _ h1 h2, ?_⟩
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨a, iha, b, ihb, rfl⟩

theorem mem_treesUpTo {n : Nat} {t : EmlTree} (h : t.gates ≤ n) :
    t ∈ treesUpTo n := by
  unfold treesUpTo
  rw [List.mem_flatten]
  exact ⟨treesOfGates t.gates, List.mem_of_getElem? (treesRev_reverse_getElem? n t.gates h),
    mem_treesOfGates_self t⟩

example : (treesOfGates 0).length = 1 := by decide
example : (treesOfGates 1).length = 1 := by decide
example : (treesOfGates 2).length = 2 := by decide
example : (treesOfGates 3).length = 5 := by decide
example : (treesOfGates 4).length = 14 := by decide
example : (treesOfGates 5).length = 42 := by decide
set_option maxRecDepth 1000000 in
example : (treesOfGates 6).length = 132 := by decide
example : (treesUpTo 4).length = 23 := by decide
set_option maxRecDepth 1000000 in
example : (treesUpTo 6).length = 197 := by decide

/-- Reduce an arbitrary valid binary program of length `≤ 2 * n + 1` to membership
    in `treesUpTo n` via `fromRpn`. -/
private theorem fromRpn_mem_treesUpTo {n : Nat} (p : List Bool) (hp : IsValidProgram p)
    (hlen : p.length ≤ 2 * n + 1) :
    fromRpn p hp ∈ treesUpTo n := by
  apply mem_treesUpTo
  have hl := toRpn_length (fromRpn p hp)
  rw [toRpn_fromRpn p hp] at hl
  omega

/-! ### Minimality of `-∞` at K = 11 (`0x7d0`) -/

private def isNotNegInf (t : EmlTree) : Bool :=
  match certifyExt t.toRpn with
  | some .negInf => false
  | some _ => true
  | none => false

set_option maxRecDepth 1000000 in
private theorem k9_all_not_negInf : (treesUpTo 4).all isNotNegInf = true := by decide

private theorem isNotNegInf_sound {t : EmlTree} (h : isNotNegInf t = true) :
    evalRpn (EmlExt.finite 1) extEml t.toRpn [] ≠ some [.negInf] := by
  unfold isNotNegInf at h
  cases hc : certifyExt t.toRpn with
  | none => simp [hc] at h
  | some x =>
    rw [certifyExt_sound hc]
    cases x with
    | negInf => simp [hc] at h
    | posInf => simp [XSym.denote]
    | fin s => simp [XSym.denote]

/-- Unconditional minimality of `-∞` at K = 11 (`0x7d0`) in `EmlExt`:
    no valid binary EML program of length `K ≤ 9` evaluates to `.negInf`. -/
theorem negInf_minimal_k11 (p : List Bool) (hp : IsValidProgram p) (hlen : p.length ≤ 9) :
    evalRpn (EmlExt.finite 1) extEml p [] ≠ some [.negInf] := by
  have hmem := fromRpn_mem_treesUpTo (n := 4) p hp hlen
  have hok : isNotNegInf (fromRpn p hp) = true := List.all_eq_true.mp k9_all_not_negInf _ hmem
  have hne := isNotNegInf_sound hok
  rwa [toRpn_fromRpn p hp] at hne

/-! ### Separation predicates for `K ≤ 13` (197 trees) -/

private def disjointFromBox (b : Box) (rl rh il ih : Int) : Bool :=
  b.rh < rl || rh < b.rl || b.ih < il || ih < b.il

private def boxOutsideAll (b : Box) : Bool :=
  disjointFromBox b (-D) (-D) 0 0 &&
  disjointFromBox b (2 * D) (2 * D) 0 0 &&
  disjointFromBox b (-2 * D) (-2 * D) 0 0 &&
  disjointFromBox b 0 0 D D &&
  disjointFromBox b piLo piHi 0 0 &&
  disjointFromBox b 0 0 piLo piHi

private theorem disjointFromBox_sound {b : Box} {z w : ℂ} (hb : b.Has z) {rl rh il ih : Int}
    (hw : fx rl ≤ w.re ∧ w.re ≤ fx rh ∧ fx il ≤ w.im ∧ w.im ≤ fx ih)
    (hd : disjointFromBox b rl rh il ih = true) : z ≠ w := by
  intro heq
  subst heq
  obtain ⟨h1, h2, h3, h4⟩ := hb
  obtain ⟨w1, w2, w3, w4⟩ := hw
  unfold disjointFromBox at hd
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
  rcases hd with ((h | h) | h) | h
  · linarith [fx_strict h]
  · linarith [fx_strict h]
  · linarith [fx_strict h]
  · linarith [fx_strict h]

private theorem fx_int_mul_D (k : Int) : fx (k * D) = (k : ℝ) := fx_mulD k

private theorem boxOutsideAll_sound {b : Box} {z : ℂ} (hb : b.Has z)
    (h : boxOutsideAll b = true) :
    z ≠ -1 ∧ z ≠ 2 ∧ z ≠ -2 ∧ z ≠ Complex.I ∧
      z ≠ (Real.pi : ℂ) ∧ z ≠ (Real.pi : ℂ) * Complex.I := by
  unfold boxOutsideAll at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hNeg1, h2⟩, hNeg2⟩, hI⟩, hPi⟩, hIpi⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine disjointFromBox_sound hb ?_ hNeg1
    rw [show (-D : Int) = (-1 : Int) * D by ring, fx_int_mul_D, fx_zero]
    simp
  · refine disjointFromBox_sound hb ?_ h2
    rw [fx_int_mul_D, fx_zero]
    simp
  · refine disjointFromBox_sound hb ?_ hNeg2
    rw [fx_int_mul_D, fx_zero]
    simp
  · refine disjointFromBox_sound hb ?_ hI
    rw [fx_zero, fx_one]
    simp
  · refine disjointFromBox_sound hb ?_ hPi
    rw [fx_zero]
    exact ⟨fx_piLo.le, fx_piHi.le, by simp, by simp⟩
  · refine disjointFromBox_sound hb ?_ hIpi
    rw [fx_zero]
    exact ⟨by simp, by simp, by simpa using fx_piLo.le, by simpa using fx_piHi.le⟩

/-- Coarse real interval `(lo, hi)` (where `none` means `±∞`) for symbolic expressions
    whose `exp` towers exceed `CertBox`'s `expCap = 64`. -/
private structure RInt where
  lo : Option Int
  hi : Option Int

private def RInt.Has (r : RInt) (z : ℂ) : Prop :=
  z.im = 0 ∧
  (∀ l, r.lo = some l → (l : ℝ) ≤ z.re) ∧
  (∀ h, r.hi = some h → z.re ≤ (h : ℝ))

private def rAddOpt (a b : Option Int) : Option Int :=
  match a, b with
  | some x, some y => some (x + y)
  | _, _ => none

private def rNegOpt : Option Int → Option Int
  | some x => some (-x)
  | none => none

private def rSub (a b : RInt) : RInt :=
  ⟨ match a.lo, b.hi with | some x, some y => some (x - y) | _, _ => none,
    match a.hi, b.lo with | some x, some y => some (x - y) | _, _ => none ⟩

private def rRange : Sym → Option RInt
  | .int n => some ⟨some n, some n⟩
  | .e => some ⟨some 2, some 3⟩
  | .ipi _ => none
  | .neg a =>
    match rRange a with
    | some ra => some ⟨rNegOpt ra.hi, rNegOpt ra.lo⟩
    | none => none
  | .add a b =>
    match rRange a, rRange b with
    | some ra, some rb => some ⟨rAddOpt ra.lo rb.lo, rAddOpt ra.hi rb.hi⟩
    | _, _ => none
  | .sub a b =>
    match rRange a, rRange b with
    | some ra, some rb => some (rSub ra rb)
    | _, _ => none
  | .exp a =>
    match rRange a with
    | some ra =>
      let lo := match ra.lo with
        | some l => if 0 ≤ l then (2 : Int) ^ (min l.toNat 10) else 0
        | none => 0
      some ⟨some lo, none⟩
    | none => none
  | .ln a =>
    match rRange a with
    | some ra =>
      match ra.lo with
      | some l => if 1 ≤ l then some ⟨some 0, ra.hi.map (· - 1)⟩ else none
      | none => none
    | none => none

private theorem exp_one_gt_two : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private theorem exp_one_lt_three : Real.exp 1 < (3 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

private theorem rRange_sound : ∀ (s : Sym) {r : RInt}, rRange s = some r → r.Has s.denote
  | .int n, r, h => by
    simp only [rRange, Option.some.injEq] at h
    subst h
    refine ⟨by simp [Sym.denote], ?_, ?_⟩
    · intro l hl; cases hl; simp [Sym.denote]
    · intro hi hhi; cases hhi; simp [Sym.denote]
  | .e, r, h => by
    simp only [rRange, Option.some.injEq] at h
    subst h
    refine ⟨by simp [Sym.denote, Complex.exp_im], ?_, ?_⟩
    · intro l hl; cases hl
      simpa [Sym.denote, Complex.exp_re] using exp_one_gt_two.le
    · intro hi hhi; cases hhi
      simpa [Sym.denote, Complex.exp_re] using exp_one_lt_three.le
  | .ipi _, _, h => by simp [rRange] at h
  | .neg a, r, h => by
    simp only [rRange] at h
    cases hra : rRange a with
    | none => simp [hra] at h
    | some ra =>
      simp only [hra, Option.some.injEq] at h
      subst h
      obtain ⟨him, hlo, hhi⟩ := rRange_sound a hra
      refine ⟨by simp [Sym.denote, him], ?_, ?_⟩
      · intro l hl
        cases hh : ra.hi with
        | none => simp [rNegOpt, hh] at hl
        | some hi =>
          simp only [rNegOpt, hh, Option.some.injEq] at hl
          subst hl
          have hle := hhi hi hh
          simp only [Sym.denote, Complex.neg_re, Int.cast_neg]
          linarith
      · intro hi hhi'
        cases hl : ra.lo with
        | none => simp [rNegOpt, hl] at hhi'
        | some l =>
          simp only [rNegOpt, hl, Option.some.injEq] at hhi'
          subst hhi'
          have hle := hlo l hl
          simp only [Sym.denote, Complex.neg_re, Int.cast_neg]
          linarith
  | .add a b, r, h => by
    simp only [rRange] at h
    cases hra : rRange a with
    | none => simp [hra] at h
    | some ra =>
      cases hrb : rRange b with
      | none => simp [hra, hrb] at h
      | some rb =>
        simp only [hra, hrb, Option.some.injEq] at h
        subst h
        obtain ⟨hima, hloa, hhia⟩ := rRange_sound a hra
        obtain ⟨himb, hlob, hhib⟩ := rRange_sound b hrb
        refine ⟨by simp [Sym.denote, hima, himb], ?_, ?_⟩
        · intro l hl
          cases hla : ra.lo with
          | none => simp [rAddOpt, hla] at hl
          | some la =>
            cases hlb : rb.lo with
            | none => simp [rAddOpt, hla, hlb] at hl
            | some lb =>
              simp only [rAddOpt, hla, hlb, Option.some.injEq] at hl
              subst hl
              simp only [Sym.denote, Complex.add_re, Int.cast_add]
              linarith [hloa la hla, hlob lb hlb]
        · intro hi hhi'
          cases hha : ra.hi with
          | none => simp [rAddOpt, hha] at hhi'
          | some ha =>
            cases hhb : rb.hi with
            | none => simp [rAddOpt, hha, hhb] at hhi'
            | some hb =>
              simp only [rAddOpt, hha, hhb, Option.some.injEq] at hhi'
              subst hhi'
              simp only [Sym.denote, Complex.add_re, Int.cast_add]
              linarith [hhia ha hha, hhib hb hhb]
  | .sub a b, r, h => by
    simp only [rRange] at h
    cases hra : rRange a with
    | none => simp [hra] at h
    | some ra =>
      cases hrb : rRange b with
      | none => simp [hra, hrb] at h
      | some rb =>
        simp only [hra, hrb, Option.some.injEq] at h
        subst h
        obtain ⟨hima, hloa, hhia⟩ := rRange_sound a hra
        obtain ⟨himb, hlob, hhib⟩ := rRange_sound b hrb
        refine ⟨by simp [Sym.denote, hima, himb], ?_, ?_⟩
        · intro l hl
          cases hla : ra.lo with
          | none => simp [rSub, hla] at hl
          | some la =>
            cases hhb : rb.hi with
            | none => simp [rSub, hla, hhb] at hl
            | some hb =>
              simp only [rSub, hla, hhb, Option.some.injEq] at hl
              subst hl
              simp only [Sym.denote, Complex.sub_re, Int.cast_sub]
              linarith [hloa la hla, hhib hb hhb]
        · intro hi hhi'
          cases hha : ra.hi with
          | none => simp [rSub, hha] at hhi'
          | some ha =>
            cases hlb : rb.lo with
            | none => simp [rSub, hha, hlb] at hhi'
            | some lb =>
              simp only [rSub, hha, hlb, Option.some.injEq] at hhi'
              subst hhi'
              simp only [Sym.denote, Complex.sub_re, Int.cast_sub]
              linarith [hhia ha hha, hlob lb hlb]
  | .exp a, r, h => by
    simp only [rRange] at h
    cases hra : rRange a with
    | none => simp [hra] at h
    | some ra =>
      simp only [hra, Option.some.injEq] at h
      subst h
      obtain ⟨hima, hloa, _⟩ := rRange_sound a hra
      have hcast : a.denote = (a.denote.re : ℂ) := eq_ofReal_re hima
      have hexp_cast : (Sym.exp a).denote = ((Real.exp a.denote.re : ℝ) : ℂ) := by
        simp only [Sym.denote]
        conv_lhs => rw [hcast, ← Complex.ofReal_exp]
      have hre : (Sym.exp a).denote.re = Real.exp a.denote.re := by
        rw [hexp_cast, Complex.ofReal_re]
      have him : (Sym.exp a).denote.im = 0 := by
        rw [hexp_cast, Complex.ofReal_im]
      refine ⟨him, ?_, fun _ hhi => by cases hhi⟩
      intro l hl
      cases hlo : ra.lo with
      | none =>
        simp only [hlo, Option.some.injEq] at hl
        subst hl
        rw [hre]
        simpa using (Real.exp_pos a.denote.re).le
      | some lo =>
        simp only [hlo, Option.some.injEq] at hl
        rw [← hl, hre]
        split_ifs with hnonneg
        · set k : Nat := min lo.toNat 10
          have hkle : (k : ℝ) ≤ a.denote.re := by
            have hk1 : (k : Int) ≤ lo := by
              have : min lo.toNat 10 ≤ lo.toNat := min_le_left _ _
              omega
            exact le_trans (by exact_mod_cast hk1) (hloa lo hlo)
          have hpow : (((2 : Int) ^ k : Int) : ℝ) ≤ Real.exp (k : ℝ) := by
            have h2 : (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k :=
              pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le k
            rw [← Real.exp_nat_mul, mul_one] at h2
            push_cast
            exact h2
          exact le_trans hpow (Real.exp_le_exp.mpr hkle)
        · simpa using (Real.exp_pos a.denote.re).le
  | .ln a, r, h => by
    simp only [rRange] at h
    cases hra : rRange a with
    | none => simp [hra] at h
    | some ra =>
      simp only [hra] at h
      cases hlo : ra.lo with
      | none => simp [hlo] at h
      | some lo =>
        simp only [hlo] at h
        split_ifs at h with hge
        cases h
        obtain ⟨hima, hloa, hhia⟩ := rRange_sound a hra
        have hre_ge1 : (1 : ℝ) ≤ a.denote.re := by
          have : (1 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hge
          exact le_trans this (hloa lo hlo)
        have hpos : 0 < a.denote.re := by linarith
        have hcast : a.denote = (a.denote.re : ℂ) := eq_ofReal_re hima
        have hlog : (Sym.ln a).denote = (Real.log a.denote.re : ℂ) := by
          simp only [Sym.denote]
          conv_lhs => rw [hcast, lowerLog_ofReal_pos hpos]
        refine ⟨by rw [hlog, Complex.ofReal_im], ?_, ?_⟩
        · intro l hl
          cases hl
          rw [hlog, Complex.ofReal_re]
          simpa using Real.log_nonneg hre_ge1
        · intro hi hhi
          cases hhi_a : ra.hi with
          | none => simp [hhi_a] at hhi
          | some hi_a =>
            simp only [hhi_a, Option.map_some, Option.some.injEq] at hhi
            subst hhi
            rw [hlog, Complex.ofReal_re]
            have h1 := Real.log_le_sub_one_of_pos hpos
            have h2 := hhia hi_a hhi_a
            push_cast
            linarith

private def outsideTargetsReal (r : RInt) : Bool :=
  (match r.lo with | some l => 4 ≤ l | none => false) ||
  (match r.hi with | some h => h < -2 | none => false)

private theorem outsideTargetsReal_sound {r : RInt} {z : ℂ} (hr : r.Has z)
    (ho : outsideTargetsReal r = true) :
    z ≠ -1 ∧ z ≠ 2 ∧ z ≠ -2 ∧ z ≠ Complex.I ∧
      z ≠ (Real.pi : ℂ) ∧ z ≠ (Real.pi : ℂ) * Complex.I := by
  obtain ⟨him, hlo, hhi⟩ := hr
  unfold outsideTargetsReal at ho
  simp only [Bool.or_eq_true] at ho
  have hpi4 : Real.pi < 4 := by linarith [Real.pi_lt_d6]
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hsep : z.re < -2 ∨ 4 ≤ z.re := by
    rcases ho with ho | ho
    · cases hl : r.lo with
      | none => simp [hl] at ho
      | some l =>
        simp only [hl, decide_eq_true_eq] at ho
        right
        exact le_trans (by exact_mod_cast ho) (hlo l hl)
    · cases hh : r.hi with
      | none => simp [hh] at ho
      | some hi =>
        simp only [hh, decide_eq_true_eq] at ho
        left
        have hlt : (hi : ℝ) < -2 := by exact_mod_cast ho
        exact lt_of_le_of_lt (hhi hi hh) hlt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; have := congrArg Complex.re heq; simp at this; rcases hsep with h | h <;> linarith
  · intro heq; have := congrArg Complex.re heq; simp at this; rcases hsep with h | h <;> linarith
  · intro heq; have := congrArg Complex.re heq; simp at this; rcases hsep with h | h <;> linarith
  · intro heq; have := congrArg Complex.im heq; simp [him] at this
  · intro heq; have := congrArg Complex.re heq; simp at this; rcases hsep with h | h <;> linarith
  · intro heq; have := congrArg Complex.im heq; simp [him] at this; linarith

private def autoSeparated (t : EmlTree) : Bool :=
  match certifyExt t.toRpn with
  | none => false
  | some .posInf => true
  | some .negInf => true
  | some (.fin s) =>
    match bnd s with
    | some b => boxOutsideAll b
    | none =>
      match rRange s with
      | some r => outsideTargetsReal r
      | none => false

private theorem autoSeparated_sound {t : EmlTree} (h : autoSeparated t = true) :
    let v := evalRpn (EmlExt.finite 1) extEml t.toRpn []
    v ≠ some [.finite (-1)] ∧
    v ≠ some [.finite 2] ∧
    v ≠ some [.finite (-2)] ∧
    v ≠ some [.finite Complex.I] ∧
    v ≠ some [.finite (Real.pi : ℂ)] ∧
    v ≠ some [.finite (Real.pi * Complex.I)] := by
  unfold autoSeparated at h
  cases hc : certifyExt t.toRpn with
  | none => simp [hc] at h
  | some x =>
    rw [certifyExt_sound hc]
    cases x with
    | posInf => simp [XSym.denote]
    | negInf => simp [XSym.denote]
    | fin s =>
      simp only [hc, XSym.denote] at h ⊢
      cases hb : bnd s with
      | some b =>
        simp only [hb] at h
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := boxOutsideAll_sound (bnd_sound s hb) h
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;>
          (injection heq with hcons; injection hcons with hfin; injection hfin with hz) <;>
          contradiction
      | none =>
        simp only [hb] at h
        cases hr : rRange s with
        | none => simp [hr] at h
        | some r =>
          simp only [hr] at h
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := outsideTargetsReal_sound (rRange_sound s hr) h
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;>
            (injection heq with hcons; injection hcons with hfin; injection hfin with hz) <;>
            contradiction

/-! ### The 4 remaining `K = 13` trees handled directly -/

/-- `e - ln(-∞) = nan` (K = 13). -/
private def tNan : EmlTree :=
  .eml .one (.eml .one (.eml .one (.eml .one (.eml (.eml .one .one) .one))))

/-- `e - ln(e - ln(exp(exp e) - 1)) = (e - ln(ln(exp(exp e) - 1) - e)) + iπ` (K = 13). -/
private def tIpiNear : EmlTree :=
  .eml .one (.eml .one (.eml (.eml (.eml .one .one) .one) (.eml .one .one)))

/-- `e - ln(exp(exp(exp e)) - 1) < -2` (K = 13). -/
private def tExp3m1 : EmlTree :=
  .eml .one (.eml (.eml (.eml (.eml .one .one) .one) .one) (.eml .one .one))

/-- `exp e - ln(exp(exp e) - 1) ∈ (0, 1)` (K = 13). -/
private def tPosSmall : EmlTree :=
  .eml (.eml .one .one) (.eml (.eml (.eml .one .one) .one) (.eml .one .one))

private theorem ne_targets_of_real_bounds {r : ℝ}
    (h1 : r ≠ -1) (h2 : r ≠ 2) (hm2 : r ≠ -2) (hpi : r ≠ Real.pi) :
    let v : Option (List EmlExt) := some [.finite (r : ℂ)]
    v ≠ some [.finite (-1)] ∧ v ≠ some [.finite 2] ∧ v ≠ some [.finite (-2)] ∧
    v ≠ some [.finite Complex.I] ∧ v ≠ some [.finite (Real.pi : ℂ)] ∧
    v ≠ some [.finite (Real.pi * Complex.I)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;>
    (injection heq with hcons; injection hcons with hfin; injection hfin with hz)
  · have := congrArg Complex.re hz; simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at this; exact h1 this
  · have := congrArg Complex.re hz; simp only [Complex.ofReal_re, Complex.re_ofNat] at this; exact h2 this
  · have := congrArg Complex.re hz; simp only [Complex.ofReal_re, Complex.neg_re, Complex.re_ofNat] at this; exact hm2 this
  · have := congrArg Complex.im hz; simp only [Complex.ofReal_im, Complex.I_im] at this; norm_num at this
  · have := congrArg Complex.re hz; simp only [Complex.ofReal_re] at this; exact hpi this
  · have := congrArg Complex.im hz; simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero] at this; linarith [Real.pi_pos]

private theorem tNan_ne_targets :
    let v := evalRpn (EmlExt.finite 1) extEml tNan.toRpn []
    v ≠ some [.finite (-1)] ∧ v ≠ some [.finite 2] ∧ v ≠ some [.finite (-2)] ∧
    v ≠ some [.finite Complex.I] ∧ v ≠ some [.finite (Real.pi : ℂ)] ∧
    v ≠ some [.finite (Real.pi * Complex.I)] := by
  have heval : evalRpn (EmlExt.finite 1) extEml tNan.toRpn [] = some [.nan] := by
    have hto : tNan.toRpn = [true] ++ bits_0x7d0 ++ [false] := rfl
    rw [hto, List.append_assoc, evalRpn_append]
    dsimp only [evalRpn]
    have h0 : ∀ st, evalRpn (EmlExt.finite 1) extEml bits_0x7d0 st = some (.negInf :: st) := by
      intro st
      have h1 := evalRpn_toRpn (EmlExt.finite 1) extEml (fromRpn bits_0x7d0 valid_0x7d0) st
      rw [toRpn_fromRpn] at h1
      have h2 := evalRpn_toRpn (EmlExt.finite 1) extEml (fromRpn bits_0x7d0 valid_0x7d0) []
      rw [toRpn_fromRpn, evalRpn_0x7d0] at h2
      injection h2 with hcons; injection hcons with hv
      rwa [← hv] at h1
    rw [evalRpn_append, h0]
    simp [evalRpn, extEml, extExp, extLowerLog, extSub]
  rw [heval]
  simp

private theorem exp2_gt_seven : (7 : ℝ) < Real.exp (Real.exp 1) := by
  have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (7.3 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
  have h3 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have h4 : Real.exp 2 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr (by linarith)
  linarith

private theorem exp_nat_gt_two_pow (n : Nat) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) exp_one_gt_two.le n
  rwa [← Real.exp_nat_mul, mul_one] at h

private theorem exp_nat_lt_three_pow {n : Nat} (hn : n ≠ 0) : Real.exp (n : ℝ) < (3 : ℝ) ^ n := by
  have h := pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le hn
  rwa [← Real.exp_nat_mul, mul_one] at h

private theorem exp3_gt_128 : (128 : ℝ) < Real.exp (Real.exp (Real.exp 1)) := by
  have h2 : (7 : ℝ) < Real.exp (Real.exp 1) := exp2_gt_seven
  have hpow : (128 : ℝ) ≤ Real.exp 7 := by
    have := exp_nat_gt_two_pow 7
    norm_num at this
    exact this
  have h7 : Real.exp 7 < Real.exp (Real.exp (Real.exp 1)) := Real.exp_lt_exp.mpr h2
  linarith

private theorem exp3_sub_one_gt_exp_e_add_one :
    Real.exp (Real.exp 1 + 1) < Real.exp (Real.exp (Real.exp 1)) - 1 := by
  have h3 : (128 : ℝ) < Real.exp (Real.exp (Real.exp 1)) := exp3_gt_128
  have hlt4 : Real.exp 1 + 1 < 4 := by linarith [exp_one_lt_three]
  have hexp4 : Real.exp (Real.exp 1 + 1) < Real.exp 4 := Real.exp_lt_exp.mpr hlt4
  have hpow4 : Real.exp 4 < 81 := by
    have := exp_nat_lt_three_pow (n := 4) (by decide)
    norm_num at this
    exact this
  linarith

private theorem ext_eval_expE :
    extEml (extEml (.finite 1) (.finite 1)) (.finite 1) =
      .finite (Complex.exp (Complex.exp 1)) := by
  simp [extEml, extExp, extLowerLog, extSub, lowerLog_one]

private theorem ext_eval_exp2m1 :
    extEml (extEml (extEml (.finite 1) (.finite 1)) (.finite 1)) (extEml (.finite 1) (.finite 1)) =
      .finite (Complex.exp (Complex.exp (Complex.exp 1)) - 1) := by
  rw [ext_append0xc, ext_eval_expE]
  simp [extExp, extSub]

private theorem exp3_sub_one_cast :
    Complex.exp (Complex.exp (Complex.exp (1 : ℂ))) - 1 =
      ((Real.exp (Real.exp (Real.exp 1)) - 1 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  push_cast; rfl

private theorem tPosSmall_ne_targets :
    let v := evalRpn (EmlExt.finite 1) extEml tPosSmall.toRpn []
    v ≠ some [.finite (-1)] ∧ v ≠ some [.finite 2] ∧ v ≠ some [.finite (-2)] ∧
    v ≠ some [.finite Complex.I] ∧ v ≠ some [.finite (Real.pi : ℂ)] ∧
    v ≠ some [.finite (Real.pi * Complex.I)] := by
  have heval : evalRpn (EmlExt.finite 1) extEml tPosSmall.toRpn [] =
      some [.finite ((Real.exp (Real.exp 1) - Real.log (Real.exp (Real.exp (Real.exp 1)) - 1) : ℝ) : ℂ)] := by
    rw [evalRpn_toRpn]
    dsimp only [EmlTree.eval, tPosSmall]
    rw [ext_eval_exp2m1]
    have hpos : (0 : ℝ) < Real.exp (Real.exp (Real.exp 1)) - 1 := by linarith [exp3_gt_128]
    have hne : Complex.exp (Complex.exp (Complex.exp (1 : ℂ))) - 1 ≠ 0 := by
      rw [exp3_sub_one_cast]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
    have he1 : extEml (.finite 1) (.finite 1) = .finite (Complex.exp 1) := by
      rw [extEml_finite one_ne_zero]; congr 1; exact cE_eq_exp_one
    rw [he1, extEml_finite hne]
    congr 3
    unfold eml
    rw [exp3_sub_one_cast, lowerLog_ofReal_pos hpos, ← Complex.ofReal_one, ← Complex.ofReal_exp,
      ← Complex.ofReal_exp]
    push_cast; rfl
  set r : ℝ := Real.exp (Real.exp 1) - Real.log (Real.exp (Real.exp (Real.exp 1)) - 1)
  have hgt0 : 0 < r := by
    have hpos : 0 < Real.exp (Real.exp (Real.exp 1)) - 1 := by linarith [exp3_gt_128]
    have hlt : Real.exp (Real.exp (Real.exp 1)) - 1 < Real.exp (Real.exp (Real.exp 1)) := by linarith
    have hlog := Real.log_lt_log hpos hlt
    rw [Real.log_exp] at hlog
    linarith
  have hlt1 : r < 1 := by
    have h3 : (128 : ℝ) < Real.exp (Real.exp (Real.exp 1)) := exp3_gt_128
    have hinv : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
      linarith [exp_one_gt_two]
    have hdiff : Real.exp (Real.exp (Real.exp 1) - 1) < Real.exp (Real.exp (Real.exp 1)) - 1 := by
      have hmul : Real.exp (Real.exp (Real.exp 1) - 1) =
          Real.exp (Real.exp (Real.exp 1)) * Real.exp (-1) := by
        rw [← Real.exp_add]; ring_nf
      nlinarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hdiff
    rw [Real.log_exp] at hlog
    linarith
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  rw [heval]
  exact ne_targets_of_real_bounds (by linarith) (by linarith) (by linarith) (by linarith)

private theorem tIpiNear_ne_targets :
    let v := evalRpn (EmlExt.finite 1) extEml tIpiNear.toRpn []
    v ≠ some [.finite (-1)] ∧ v ≠ some [.finite 2] ∧ v ≠ some [.finite (-2)] ∧
    v ≠ some [.finite Complex.I] ∧ v ≠ some [.finite (Real.pi : ℂ)] ∧
    v ≠ some [.finite (Real.pi * Complex.I)] := by
  set L3 : ℝ := Real.log (Real.exp (Real.exp (Real.exp 1)) - 1)
  set u : ℝ := Real.exp 1 - L3
  have hL3_gt : Real.exp 1 + 1 < L3 := by
    have := Real.log_lt_log (Real.exp_pos _) exp3_sub_one_gt_exp_e_add_one
    rwa [Real.log_exp] at this
  have hL3_lt : L3 < Real.exp (Real.exp 1) := by
    have hpos : 0 < Real.exp (Real.exp (Real.exp 1)) - 1 := by linarith [exp3_gt_128]
    have := Real.log_lt_log hpos (show Real.exp (Real.exp (Real.exp 1)) - 1 <
      Real.exp (Real.exp (Real.exp 1)) by linarith)
    rwa [Real.log_exp] at this
  have hu_neg : u < 0 := by dsimp [u]; linarith
  have hnegu_pos : 0 < -u := by linarith
  have hnegu_lt : -u < Real.exp (Real.exp 1) := by
    dsimp [u]; linarith [Real.exp_pos (1 : ℝ)]
  have heval : evalRpn (EmlExt.finite 1) extEml tIpiNear.toRpn [] =
      some [.finite (((Real.exp 1 - Real.log (-u) : ℝ) : ℂ) + Real.pi * Complex.I)] := by
    rw [evalRpn_toRpn]
    dsimp only [EmlTree.eval, tIpiNear]
    rw [ext_eval_exp2m1]
    have hpos3 : (0 : ℝ) < Real.exp (Real.exp (Real.exp 1)) - 1 := by linarith [exp3_gt_128]
    have hne3 : Complex.exp (Complex.exp (Complex.exp (1 : ℂ))) - 1 ≠ 0 := by
      rw [exp3_sub_one_cast]; exact Complex.ofReal_ne_zero.mpr hpos3.ne'
    have hinner : extEml (.finite 1) (.finite (Complex.exp (Complex.exp (Complex.exp 1)) - 1)) =
        .finite (u : ℂ) := by
      rw [extEml_finite hne3]
      congr 1
      unfold eml
      rw [exp3_sub_one_cast, lowerLog_ofReal_pos hpos3, ← Complex.ofReal_one, ← Complex.ofReal_exp]
      dsimp [u, L3]
      push_cast; rfl
    rw [hinner, extEml_finite (Complex.ofReal_ne_zero.mpr hu_neg.ne)]
    congr 3
    unfold eml
    rw [lowerLog_ofReal_neg hu_neg, ← Complex.ofReal_one, ← Complex.ofReal_exp]
    push_cast; ring
  have hre_pos : 0 < Real.exp 1 - Real.log (-u) := by
    have := Real.log_lt_log hnegu_pos hnegu_lt
    rw [Real.log_exp] at this
    linarith
  rw [heval]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;>
    (injection heq with hcons; injection hcons with hfin; injection hfin with hz)
  · have hre := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, Complex.neg_re, Complex.one_re] at hre
    linarith
  · have him := congrArg Complex.im hz
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, Complex.im_ofNat] at him
    linarith [Real.pi_pos]
  · have hre := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, Complex.neg_re, Complex.re_ofNat] at hre
    linarith
  · have hre := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero] at hre
    linarith
  · have him := congrArg Complex.im hz
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at him
    linarith [Real.pi_pos]
  · have hre := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero] at hre
    linarith

private theorem tExp3m1_ne_targets :
    let v := evalRpn (EmlExt.finite 1) extEml tExp3m1.toRpn []
    v ≠ some [.finite (-1)] ∧ v ≠ some [.finite 2] ∧ v ≠ some [.finite (-2)] ∧
    v ≠ some [.finite Complex.I] ∧ v ≠ some [.finite (Real.pi : ℂ)] ∧
    v ≠ some [.finite (Real.pi * Complex.I)] := by
  set E3 : ℝ := Real.exp (Real.exp (Real.exp 1))
  have hE3 : (128 : ℝ) < E3 := exp3_gt_128
  have hE4_gt : Real.exp (Real.exp 1 + 2) < Real.exp E3 - 1 := by
    have hinv : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
      linarith [exp_one_gt_two]
    have hexp_pos : (128 : ℝ) < Real.exp E3 := by
      have hpow : (128 : ℝ) ≤ Real.exp 7 := by
        have := exp_nat_gt_two_pow 7
        norm_num at this
        exact this
      have hltE3 : Real.exp 7 < Real.exp E3 := Real.exp_lt_exp.mpr (by linarith)
      linarith
    have hdiff : Real.exp (E3 - 1) < Real.exp E3 - 1 := by
      have hmul : Real.exp (E3 - 1) = Real.exp E3 * Real.exp (-1) := by
        rw [← Real.exp_add]; ring_nf
      nlinarith
    have hlt : Real.exp 1 + 2 < E3 - 1 := by linarith [exp_one_lt_three]
    linarith [Real.exp_lt_exp.mpr hlt]
  have hpos : (0 : ℝ) < Real.exp E3 - 1 := by linarith [Real.exp_pos (Real.exp 1 + 2)]
  have hcast : Complex.exp (Complex.exp (Complex.exp (Complex.exp (1 : ℂ)))) - 1 =
      ((Real.exp E3 - 1 : ℝ) : ℂ) := by
    dsimp [E3]
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    push_cast; rfl
  have heval : evalRpn (EmlExt.finite 1) extEml tExp3m1.toRpn [] =
      some [.finite ((Real.exp 1 - Real.log (Real.exp E3 - 1) : ℝ) : ℂ)] := by
    rw [evalRpn_toRpn]
    dsimp only [EmlTree.eval, tExp3m1]
    have h3 : extEml (extEml (extEml (extEml (.finite 1) (.finite 1)) (.finite 1)) (.finite 1))
        (extEml (.finite 1) (.finite 1)) =
        .finite (Complex.exp (Complex.exp (Complex.exp (Complex.exp 1))) - 1) := by
      rw [ext_append0xc]
      have he3 : extEml (extEml (extEml (.finite 1) (.finite 1)) (.finite 1)) (.finite 1) =
          .finite (Complex.exp (Complex.exp (Complex.exp 1))) := by
        rw [ext_eval_expE]
        simp [extEml, extExp, extLowerLog, extSub, lowerLog_one]
      rw [he3]
      simp [extExp, extSub]
    rw [h3]
    have hne : Complex.exp (Complex.exp (Complex.exp (Complex.exp (1 : ℂ)))) - 1 ≠ 0 := by
      rw [hcast]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [extEml_finite hne]
    congr 3
    unfold eml
    rw [hcast, lowerLog_ofReal_pos hpos, ← Complex.ofReal_one, ← Complex.ofReal_exp]
    push_cast; rfl
  have hlt_neg2 : Real.exp 1 - Real.log (Real.exp E3 - 1) < -2 := by
    have := Real.log_lt_log (Real.exp_pos _) hE4_gt
    rw [Real.log_exp] at this
    linarith
  rw [heval]
  exact ne_targets_of_real_bounds (by linarith) (by linarith) (by linarith)
    (by linarith [Real.pi_pos])

/-! ### Unified `K ≤ 13` verification and public minimality theorems -/

private def allSeparated (t : EmlTree) : Bool :=
  autoSeparated t || t == tNan || t == tIpiNear || t == tExp3m1 || t == tPosSmall

set_option maxRecDepth 1000000 in
private theorem k13_all_separated : (treesUpTo 6).all allSeparated = true := by decide

private theorem k13_ne_targets (p : List Bool) (hp : IsValidProgram p) (hlen : p.length ≤ 13) :
    let v := evalRpn (EmlExt.finite 1) extEml p []
    v ≠ some [.finite (-1)] ∧
    v ≠ some [.finite 2] ∧
    v ≠ some [.finite (-2)] ∧
    v ≠ some [.finite Complex.I] ∧
    v ≠ some [.finite (Real.pi : ℂ)] ∧
    v ≠ some [.finite (Real.pi * Complex.I)] := by
  have hmem := fromRpn_mem_treesUpTo (n := 6) p hp hlen
  have hok : allSeparated (fromRpn p hp) = true :=
    List.all_eq_true.mp k13_all_separated _ hmem
  rw [← toRpn_fromRpn p hp]
  unfold allSeparated at hok
  simp only [Bool.or_eq_true, beq_iff_eq] at hok
  rcases hok with (((h | h) | h) | h) | h
  · exact autoSeparated_sound h
  · rw [h]; exact tNan_ne_targets
  · rw [h]; exact tIpiNear_ne_targets
  · rw [h]; exact tExp3m1_ne_targets
  · rw [h]; exact tPosSmall_ne_targets

/-- Unconditional minimality of `-1` at K = 15 (`0x7d0c`) in `EmlExt`:
    no valid binary EML program of length `K ≤ 13` evaluates to `.finite (-1)`. -/
theorem negOne_minimal_k15 (p : List Bool) (hp : IsValidProgram p) (hlen : p.length ≤ 13) :
    evalRpn (EmlExt.finite 1) extEml p [] ≠ some [.finite (-1)] :=
  (k13_ne_targets p hp hlen).1

/-- Lower bound `K > 13` for `2` in `EmlExt`:
    no valid binary EML program of length `K ≤ 13` evaluates to `.finite 2`. -/
theorem two_gt_k13 (p : List Bool) (hp : IsValidProgram p) (hlen : p.length ≤ 13) :
    evalRpn (EmlExt.finite 1) extEml p [] ≠ some [.finite 2] :=
  (k13_ne_targets p hp hlen).2.1

/-- Lower bound `K > 13` for `-2` in `EmlExt` (proved at K = 25 via `0x1fa1a8c`):
    no valid binary EML program of length `K ≤ 13` evaluates to `.finite (-2)`. -/
theorem negTwo_gt_k13 (p : List Bool) (hp : IsValidProgram p) (hlen : p.length ≤ 13) :
    evalRpn (EmlExt.finite 1) extEml p [] ≠ some [.finite (-2)] :=
  (k13_ne_targets p hp hlen).2.2.1

/-- Lower bound `K > 13` for `i` in `EmlExt`:
    no valid binary EML program of length `K ≤ 13` evaluates to `.finite Complex.I`. -/
theorem i_gt_k13 (p : List Bool) (hp : IsValidProgram p) (hlen : p.length ≤ 13) :
    evalRpn (EmlExt.finite 1) extEml p [] ≠ some [.finite Complex.I] :=
  (k13_ne_targets p hp hlen).2.2.2.1

/-- Lower bound `K > 13` for `π` in `EmlExt`:
    no valid binary EML program of length `K ≤ 13` evaluates to `.finite (Real.pi : ℂ)`. -/
theorem pi_gt_k13 (p : List Bool) (hp : IsValidProgram p) (hlen : p.length ≤ 13) :
    evalRpn (EmlExt.finite 1) extEml p [] ≠ some [.finite (Real.pi : ℂ)] :=
  (k13_ne_targets p hp hlen).2.2.2.2.1

/-- Lower bound `K > 13` for `iπ` in `EmlExt` (lower cut, `0x1fa1a8` has K = 21):
    no valid binary EML program of length `K ≤ 13` evaluates to `.finite (Real.pi * Complex.I)`. -/
theorem ipi_gt_k13 (p : List Bool) (hp : IsValidProgram p) (hlen : p.length ≤ 13) :
    evalRpn (EmlExt.finite 1) extEml p [] ≠ some [.finite (Real.pi * Complex.I)] :=
  (k13_ne_targets p hp hlen).2.2.2.2.2

end Eml.MinimalityExt
