/-
  Machine-checked combinatorial theorems for the binary representation of
  constant EML programs (`docs/binary.md`):
    - `true`  = bit `1` = press `1`  (stack depth +1)
    - `false` = bit `0` = press `EML` (stack depth -1)

  Zero axioms, zero `sorry` — pure Lean 4 inductive proofs.
-/

namespace Eml.Binary

/-- Run the stack-height transition of a binary EML program from an initial
    stack depth `d`. Returns `none` if the stack underflows (`false` on depth < 2). -/
def runDepth : List Bool → Nat → Option Nat
  | [], d => some d
  | true :: rest, d => runDepth rest (d + 1)
  | false :: rest, d =>
    if d ≥ 2 then runDepth rest (d - 1) else none

/-- A bit list is a valid constant EML program iff starting from depth 0
    it never underflows and ends at stack depth 1. -/
def IsValidProgram (bits : List Bool) : Prop :=
  runDepth bits 0 = some 1

/-- Appending two bit lists composes `runDepth`. -/
theorem runDepth_append (xs ys : List Bool) (d : Nat) :
    runDepth (xs ++ ys) d =
      match runDepth xs d with
      | some d' => runDepth ys d'
      | none => none := by
  induction xs generalizing d with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | true => exact ih (d + 1)
    | false =>
      simp only [List.cons_append, runDepth]
      split
      · exact ih (d - 1)
      · rfl

/-- The 1-press program `[true]` (`1`, `0x1`) is valid. -/
theorem valid_one : IsValidProgram [true] := rfl

/-- The 3-press program `[true, true, false]` (`110₂ = 0x6`, `e`) is valid. -/
theorem valid_e : IsValidProgram [true, true, false] := rfl

/-- The 7-press program `1110100₂ = 0x74` (`0`) is valid. -/
theorem valid_zero : IsValidProgram [true, true, true, false, true, false, false] := rfl

/-- The `0xc` nibble (`1100₂ = [true, true, false, false]`):
    appending `0xc` to ANY valid program produces a valid program!
    Combined with `Eml.append0xc_eq`, this proves appending hex digit `c`
    to any valid EML binary program always computes `exp(X) - 1`. -/
theorem valid_append_0xc (p : List Bool) (hp : IsValidProgram p) :
    IsValidProgram (p ++ [true, true, false, false]) := by
  unfold IsValidProgram at hp ⊢
  rw [runDepth_append, hp]
  rfl

/-- Appending any valid program `q` followed by `EML` (`false`) to a valid
    program `p` produces a valid program `eml(p, q)`. -/
theorem runDepth_shift (xs : List Bool) (d k r : Nat) :
    runDepth xs d = some r → runDepth xs (d + k) = some (r + k) := by
  induction xs generalizing d with
  | nil =>
    intro h
    simp only [runDepth, Option.some.injEq] at h ⊢
    omega
  | cons b rest ih =>
    intro h
    cases b with
    | true =>
      simp only [runDepth] at h ⊢
      have h1 : d + k + 1 = (d + 1) + k := by omega
      rw [h1]
      exact ih (d + 1) h
    | false =>
      simp only [runDepth] at h ⊢
      split at h
      · rename_i hge
        have hge' : d + k ≥ 2 := by omega
        simp only [hge', ↓reduceIte]
        have hsub : d + k - 1 = (d - 1) + k := by omega
        rw [hsub]
        exact ih (d - 1) h
      · cases h

theorem valid_eml_combine (p q : List Bool) (hp : IsValidProgram p) (hq : IsValidProgram q) :
    IsValidProgram (p ++ q ++ [false]) := by
  unfold IsValidProgram at hp hq ⊢
  rw [List.append_assoc, runDepth_append, hp]
  dsimp only
  rw [runDepth_append]
  have hq' : runDepth q (0 + 1) = some (1 + 1) := runDepth_shift q 0 1 1 hq
  simp only [Nat.zero_add] at hq'
  rw [hq']
  rfl

/-- Every valid EML program starts with `true` (the `1` key) and is therefore non-empty. -/
theorem valid_program_starts_true (p : List Bool) (hp : IsValidProgram p) :
    ∃ rest, p = true :: rest := by
  cases p with
  | nil =>
    unfold IsValidProgram runDepth at hp
    cases hp
  | cons b rest =>
    cases b with
    | true => exact ⟨rest, rfl⟩
    | false =>
      unfold IsValidProgram runDepth at hp
      simp at hp

/-- Helper invariant: `runDepth` changes stack depth by `ones - zeros`, so
    `d + ones = r + zeros` whenever `runDepth xs d = some r`. -/
theorem runDepth_balance (xs : List Bool) (d r : Nat) :
    runDepth xs d = some r →
      d + xs.count true = r + xs.count false := by
  induction xs generalizing d with
  | nil =>
    intro h
    simp only [runDepth, Option.some.injEq] at h
    simp [h]
  | cons b rest ih =>
    intro h
    cases b with
    | true =>
      simp only [runDepth] at h
      have hrec := ih (d + 1) h
      simp
      omega
    | false =>
      simp only [runDepth] at h
      split at h
      · rename_i hge
        have hrec := ih (d - 1) h
        simp
        omega
      · cases h

theorem list_bool_length_eq_count (xs : List Bool) :
    xs.length = xs.count true + xs.count false := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [ih] <;> omega

/-- Every valid EML program has `ones = zeros + 1` and odd length `2 * zeros + 1`. -/
theorem valid_program_odd_length (p : List Bool) (hp : IsValidProgram p) :
    p.count true = p.count false + 1 ∧ p.length = 2 * p.count false + 1 := by
  have hbal : 0 + p.count true = 1 + p.count false := runDepth_balance p 0 1 hp
  have hlen : p.length = p.count true + p.count false := list_bool_length_eq_count p
  constructor <;> omega

/-- Formal RPN stack evaluator parameterized by any binary operator `op` and constant `one`. -/
def evalRpn {α : Type} (one : α) (op : α → α → α) : List Bool → List α → Option (List α)
  | [], st => some st
  | true :: rest, st => evalRpn one op rest (one :: st)
  | false :: rest, y :: x :: st => evalRpn one op rest (op x y :: st)
  | false :: _, _ => none

theorem evalRpn_append {α : Type} (one : α) (op : α → α → α) (xs ys : List Bool) (st : List α) :
    evalRpn one op (xs ++ ys) st =
      match evalRpn one op xs st with
      | some st' => evalRpn one op ys st'
      | none => none := by
  induction xs generalizing st with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | true => exact ih (one :: st)
    | false =>
      cases st with
      | nil => rfl
      | cons y st1 =>
        cases st1 with
        | nil => rfl
        | cons x st2 => exact ih (op x y :: st2)

/-- Semantics bridge for the `0xc` nibble (`1100₂ = [true, true, false, false]`):
    if program `p` evaluates to value `v` on the stack, then `p ++ 0xc`
    evaluates to `op v (op one one)` (= `eml v (eml 1 1) = exp(v) - 1`). -/
theorem evalRpn_append_0xc {α : Type} (one : α) (op : α → α → α)
    (p : List Bool) (v : α) (hp : evalRpn one op p [] = some [v]) :
    evalRpn one op (p ++ [true, true, false, false]) [] = some [op v (op one one)] := by
  rw [evalRpn_append, hp]
  rfl

/-! ### Suffix-free (reverse-instantaneous) code property -/

theorem runDepth_pos_of_pos (xs : List Bool) (d r : Nat) (hd : d ≥ 1)
    (h : runDepth xs d = some r) : r ≥ 1 := by
  induction xs generalizing d with
  | nil =>
    simp only [runDepth, Option.some.injEq] at h
    omega
  | cons b rest ih =>
    cases b with
    | true =>
      simp only [runDepth] at h
      exact ih (d + 1) (by omega) h
    | false =>
      simp only [runDepth] at h
      split at h
      · rename_i hge
        exact ih (d - 1) (by omega) h
      · cases h

theorem runDepth_pos_of_nonempty (xs : List Bool) (d : Nat) (hne : xs ≠ [])
    (h : runDepth xs 0 = some d) : d ≥ 1 := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons b rest =>
    cases b with
    | true =>
      simp only [runDepth] at h
      exact runDepth_pos_of_pos rest 1 d (by omega) h
    | false =>
      simp only [runDepth] at h
      simp at h

/-- **Suffix-free (reverse-instantaneous) code theorem**:
    no valid EML binary program is a proper suffix of another valid program. -/
theorem valid_suffix_free (p q : List Bool) (hp : IsValidProgram p)
    (hqp : IsValidProgram (q ++ p)) : q = [] := by
  cases q with
  | nil => rfl
  | cons b rest =>
    exfalso
    unfold IsValidProgram at hp hqp
    rw [runDepth_append] at hqp
    cases hq : runDepth (b :: rest) 0 with
    | none =>
      rw [hq] at hqp
      cases hqp
    | some d =>
      rw [hq] at hqp
      dsimp only at hqp
      have hd : d ≥ 1 := runDepth_pos_of_nonempty (b :: rest) d (by simp) hq
      have hshift : runDepth p (0 + d) = some (1 + d) := runDepth_shift p 0 d 1 hp
      simp only [Nat.zero_add] at hshift
      rw [hshift] at hqp
      injection hqp with heq
      omega

/-! ### Binary opcodes: validity and RPN stack semantics -/

/-- Stack-shift invariance for `evalRpn`: evaluating `xs` from stack `st` is
    unaffected by any extra elements sitting underneath `st`. -/
theorem evalRpn_shift {α : Type} (one : α) (op : α → α → α)
    (xs : List Bool) (st st' extra : List α)
    (h : evalRpn one op xs st = some st') :
    evalRpn one op xs (st ++ extra) = some (st' ++ extra) := by
  induction xs generalizing st with
  | nil =>
    simp only [evalRpn, Option.some.injEq] at h ⊢
    rw [h]
  | cons b rest ih =>
    cases b with
    | true =>
      simp only [evalRpn] at h ⊢
      exact ih (one :: st) h
    | false =>
      cases st with
      | nil => cases h
      | cons y st1 =>
        cases st1 with
        | nil => cases h
        | cons x st2 =>
          simp only [evalRpn, List.cons_append] at h ⊢
          exact ih (op x y :: st2) h

/-- Appending `10₂` (`[true, false]`, +2 bits) preserves validity (`exp`). -/
theorem valid_append_exp (p : List Bool) (hp : IsValidProgram p) :
    IsValidProgram (p ++ [true, false]) := by
  unfold IsValidProgram at hp ⊢
  rw [runDepth_append, hp]
  rfl

/-- Stack semantics of appending `10₂` (`[true, false]`): `op v one`. -/
theorem evalRpn_append_exp {α : Type} (one : α) (op : α → α → α)
    (p : List Bool) (v : α) (hp : evalRpn one op p [] = some [v]) :
    evalRpn one op (p ++ [true, false]) [] = some [op v one] := by
  rw [evalRpn_append, hp]
  rfl

/-- Wrapping with `1…0` (`true :: p ++ [false]`, +2 bits) preserves validity (`e - ln`). -/
theorem valid_wrap_eSubLn (p : List Bool) (hp : IsValidProgram p) :
    IsValidProgram (true :: p ++ [false]) := by
  unfold IsValidProgram at hp ⊢
  simp only [List.cons_append, runDepth]
  rw [runDepth_append]
  have hp' : runDepth p (0 + 1) = some (1 + 1) := runDepth_shift p 0 1 1 hp
  simp only [Nat.zero_add] at hp'
  rw [hp']
  rfl

/-- Stack semantics of wrapping with `1…0` (`true :: p ++ [false]`): `op one v`. -/
theorem evalRpn_wrap_eSubLn {α : Type} (one : α) (op : α → α → α)
    (p : List Bool) (v : α) (hp : evalRpn one op p [] = some [v]) :
    evalRpn one op (true :: p ++ [false]) [] = some [op one v] := by
  simp only [List.cons_append, evalRpn]
  rw [evalRpn_append]
  have hp' := evalRpn_shift one op p [] [v] [one] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']
  rfl

/-- Wrapping with `1…100` (`true :: p ++ [true, false, false]`, +4 bits) preserves validity (`e - X`). -/
theorem valid_wrap_eSub (p : List Bool) (hp : IsValidProgram p) :
    IsValidProgram (true :: p ++ [true, false, false]) := by
  unfold IsValidProgram at hp ⊢
  simp only [List.cons_append, runDepth]
  rw [runDepth_append]
  have hp' : runDepth p (0 + 1) = some (1 + 1) := runDepth_shift p 0 1 1 hp
  simp only [Nat.zero_add] at hp'
  rw [hp']
  rfl

/-- Stack semantics of wrapping with `1…100`: `op one (op v one)`. -/
theorem evalRpn_wrap_eSub {α : Type} (one : α) (op : α → α → α)
    (p : List Bool) (v : α) (hp : evalRpn one op p [] = some [v]) :
    evalRpn one op (true :: p ++ [true, false, false]) [] = some [op one (op v one)] := by
  simp only [List.cons_append, evalRpn]
  rw [evalRpn_append]
  have hp' := evalRpn_shift one op p [] [v] [one] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']
  rfl

/-- Wrapping with `11…0100` (`[true, true] ++ p ++ [false, true, false, false]`, +6 bits)
    preserves validity (`ln`). -/
theorem valid_wrap_ln (p : List Bool) (hp : IsValidProgram p) :
    IsValidProgram ([true, true] ++ p ++ [false, true, false, false]) := by
  unfold IsValidProgram at hp ⊢
  rw [List.append_assoc]
  simp only [List.cons_append, List.nil_append, runDepth]
  rw [runDepth_append]
  have hp' : runDepth p (0 + 2) = some (1 + 2) := runDepth_shift p 0 2 1 hp
  simp only [Nat.zero_add] at hp'
  rw [hp']
  rfl

/-- Stack semantics of wrapping with `11…0100`: `op one (op (op one v) one)`. -/
theorem evalRpn_wrap_ln {α : Type} (one : α) (op : α → α → α)
    (p : List Bool) (v : α) (hp : evalRpn one op p [] = some [v]) :
    evalRpn one op ([true, true] ++ p ++ [false, true, false, false]) [] =
      some [op one (op (op one v) one)] := by
  rw [List.append_assoc]
  simp only [List.cons_append, List.nil_append, evalRpn]
  rw [evalRpn_append]
  have hp' := evalRpn_shift one op p [] [v] [one, one] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']
  rfl

/-- Wrapping with `11…0x4c` (`[true, true] ++ p ++ [false, true, false, false, true, true, false, false]`,
    +10 bits) preserves validity (`X - 1`). -/
theorem valid_wrap_dec (p : List Bool) (hp : IsValidProgram p) :
    IsValidProgram ([true, true] ++ p ++ [false, true, false, false, true, true, false, false]) := by
  have heq : [true, true] ++ p ++ [false, true, false, false, true, true, false, false] =
      ([true, true] ++ p ++ [false, true, false, false]) ++ [true, true, false, false] := by
    simp [List.append_assoc]
  rw [heq]
  exact valid_append_0xc _ (valid_wrap_ln p hp)

/-- Stack semantics of wrapping with `11…0x4c`: `op (op one (op (op one v) one)) (op one one)`. -/
theorem evalRpn_wrap_dec {α : Type} (one : α) (op : α → α → α)
    (p : List Bool) (v : α) (hp : evalRpn one op p [] = some [v]) :
    evalRpn one op ([true, true] ++ p ++ [false, true, false, false, true, true, false, false]) [] =
      some [op (op one (op (op one v) one)) (op one one)] := by
  have heq : [true, true] ++ p ++ [false, true, false, false, true, true, false, false] =
      ([true, true] ++ p ++ [false, true, false, false]) ++ [true, true, false, false] := by
    simp [List.append_assoc]
  rw [heq]
  exact evalRpn_append_0xc one op _ _ (evalRpn_wrap_ln one op p v hp)

/-- Projective Möbius circumfix `11101…011010100100010` (suffix `0x3522`, Δ = 20 bits):
    computes the `e^e`-cancelling Möbius involution `v ↦ v / (2v - 1)`. -/
def wrapMobiusHalfBits (p : List Bool) : List Bool :=
  [true, true, true, false, true] ++ p ++
    [false, true, true, false, true, false, true, false, false, true, false, false, false, true, false]

/-- Projective Möbius circumfix `11…01101010001100` (suffix `0x1a8c`, Δ = 16 bits):
    computes the `e^e`-cancelling Möbius map `v ↦ (2v - 1) / (1 - v)`. -/
def wrapMobiusNegBits (p : List Bool) : List Bool :=
  [true, true] ++ p ++
    [false, true, true, false, true, false, true, false, false, false, true, true, false, false]

theorem wrapMobiusHalfBits_length (p : List Bool) :
    (wrapMobiusHalfBits p).length = p.length + 20 := by
  simp only [wrapMobiusHalfBits, List.length_append, List.length_cons, List.length_nil]
  omega

theorem wrapMobiusNegBits_length (p : List Bool) :
    (wrapMobiusNegBits p).length = p.length + 16 := by
  simp only [wrapMobiusNegBits, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Wrapping with `wrapMobiusHalfBits` (`11101…0x3522`, +20 bits) preserves validity. -/
theorem valid_wrap_mobiusHalf (p : List Bool) (hp : IsValidProgram p) :
    IsValidProgram (wrapMobiusHalfBits p) := by
  unfold IsValidProgram at hp ⊢
  unfold wrapMobiusHalfBits
  rw [List.append_assoc]
  simp only [List.cons_append, List.nil_append, runDepth]
  rw [runDepth_append]
  have hp' : runDepth p (0 + 3) = some (1 + 3) := runDepth_shift p 0 3 1 hp
  simp only [Nat.zero_add] at hp'
  rw [hp']
  rfl

/-- Wrapping with `wrapMobiusNegBits` (`11…0x1a8c`, +16 bits) preserves validity. -/
theorem valid_wrap_mobiusNeg (p : List Bool) (hp : IsValidProgram p) :
    IsValidProgram (wrapMobiusNegBits p) := by
  unfold IsValidProgram at hp ⊢
  unfold wrapMobiusNegBits
  rw [List.append_assoc]
  simp only [List.cons_append, List.nil_append, runDepth]
  rw [runDepth_append]
  have hp' : runDepth p (0 + 2) = some (1 + 2) := runDepth_shift p 0 2 1 hp
  simp only [Nat.zero_add] at hp'
  rw [hp']
  rfl

/-- Stack semantics of `wrapMobiusHalfBits` (`11101…011010100100010`). -/
theorem evalRpn_wrap_mobiusHalf {α : Type} (one : α) (op : α → α → α)
    (p : List Bool) (v : α) (hp : evalRpn one op p [] = some [v]) :
    evalRpn one op (wrapMobiusHalfBits p) [] =
      some [op (op one (op (op one one) (op (op (op one v) (op (op (op one one) one) one)) one))) one] := by
  unfold wrapMobiusHalfBits
  rw [List.append_assoc]
  simp only [List.cons_append, List.nil_append, evalRpn]
  rw [evalRpn_append]
  have hp' := evalRpn_shift one op p [] [v] [one, op one one, one] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']
  rfl

/-- Stack semantics of `wrapMobiusNegBits` (`11…01101010001100`). -/
theorem evalRpn_wrap_mobiusNeg {α : Type} (one : α) (op : α → α → α)
    (p : List Bool) (v : α) (hp : evalRpn one op p [] = some [v]) :
    evalRpn one op (wrapMobiusNegBits p) [] =
      some [op (op one (op (op one v) (op (op (op one one) one) one))) (op one one)] := by
  unfold wrapMobiusNegBits
  rw [List.append_assoc]
  simp only [List.cons_append, List.nil_append, evalRpn]
  rw [evalRpn_append]
  have hp' := evalRpn_shift one op p [] [v] [one, one] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']
  rfl

/-- Projective Möbius circumfix `11101…010100010` (Δ = 14 bits):
    computes the `e^e`-cancelling Möbius involution `v ↦ v / (v - 1)`. -/
def wrapMobiusSubBits (p : List Bool) : List Bool :=
  [true, true, true, false, true] ++ p ++
    [false, true, false, true, false, false, false, true, false]

/-- Projective Möbius circumfix `11…011010100010` (Δ = 14 bits):
    computes the global `e^e`-cancelling Möbius map `v ↦ v / (1 - v)`. -/
def wrapMobiusOneMinusBits (p : List Bool) : List Bool :=
  [true, true] ++ p ++
    [false, true, true, false, true, false, true, false, false, false, true, false]

theorem wrapMobiusSubBits_length (p : List Bool) :
    (wrapMobiusSubBits p).length = p.length + 14 := by
  simp only [wrapMobiusSubBits, List.length_append, List.length_cons, List.length_nil]
  omega

theorem wrapMobiusOneMinusBits_length (p : List Bool) :
    (wrapMobiusOneMinusBits p).length = p.length + 14 := by
  simp only [wrapMobiusOneMinusBits, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Wrapping with `wrapMobiusSubBits` (`11101…010100010`, +14 bits) preserves validity. -/
theorem valid_wrap_mobiusSub (p : List Bool) (hp : IsValidProgram p) :
    IsValidProgram (wrapMobiusSubBits p) := by
  unfold IsValidProgram at hp ⊢
  unfold wrapMobiusSubBits
  rw [List.append_assoc]
  simp only [List.cons_append, List.nil_append, runDepth]
  rw [runDepth_append]
  have hp' : runDepth p (0 + 3) = some (1 + 3) := runDepth_shift p 0 3 1 hp
  simp only [Nat.zero_add] at hp'
  rw [hp']
  rfl

/-- Wrapping with `wrapMobiusOneMinusBits` (`11…011010100010`, +14 bits) preserves validity. -/
theorem valid_wrap_mobiusOneMinus (p : List Bool) (hp : IsValidProgram p) :
    IsValidProgram (wrapMobiusOneMinusBits p) := by
  unfold IsValidProgram at hp ⊢
  unfold wrapMobiusOneMinusBits
  rw [List.append_assoc]
  simp only [List.cons_append, List.nil_append, runDepth]
  rw [runDepth_append]
  have hp' : runDepth p (0 + 2) = some (1 + 2) := runDepth_shift p 0 2 1 hp
  simp only [Nat.zero_add] at hp'
  rw [hp']
  rfl

/-- Stack semantics of `wrapMobiusSubBits` (`11101…010100010`). -/
theorem evalRpn_wrap_mobiusSub {α : Type} (one : α) (op : α → α → α)
    (p : List Bool) (v : α) (hp : evalRpn one op p [] = some [v]) :
    evalRpn one op (wrapMobiusSubBits p) [] =
      some [op (op one (op (op one one) (op (op (op one v) one) one))) one] := by
  unfold wrapMobiusSubBits
  rw [List.append_assoc]
  simp only [List.cons_append, List.nil_append, evalRpn]
  rw [evalRpn_append]
  have hp' := evalRpn_shift one op p [] [v] [one, op one one, one] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']
  rfl

/-- Stack semantics of `wrapMobiusOneMinusBits` (`11…011010100010`). -/
theorem evalRpn_wrap_mobiusOneMinus {α : Type} (one : α) (op : α → α → α)
    (p : List Bool) (v : α) (hp : evalRpn one op p [] = some [v]) :
    evalRpn one op (wrapMobiusOneMinusBits p) [] =
      some [op (op one (op (op one v) (op (op (op one one) one) one))) one] := by
  unfold wrapMobiusOneMinusBits
  rw [List.append_assoc]
  simp only [List.cons_append, List.nil_append, evalRpn]
  rw [evalRpn_append]
  have hp' := evalRpn_shift one op p [] [v] [one, one] hp
  simp only [List.nil_append, List.singleton_append] at hp'
  rw [hp']
  rfl

/-! ### Tamari rotations and big-endian integer order -/

/-- Left-associated Tamari tree `E(E(a, b), c)` compiles to a valid program. -/
theorem valid_tamari_left (a b c : List Bool)
    (ha : IsValidProgram a) (hb : IsValidProgram b) (hc : IsValidProgram c) :
    IsValidProgram (a ++ b ++ [false] ++ c ++ [false]) :=
  valid_eml_combine (a ++ b ++ [false]) c (valid_eml_combine a b ha hb) hc

/-- Right-associated Tamari tree `E(a, E(b, c))` compiles to a valid program. -/
theorem valid_tamari_right (a b c : List Bool)
    (ha : IsValidProgram a) (hb : IsValidProgram b) (hc : IsValidProgram c) :
    IsValidProgram (a ++ b ++ c ++ [false, false]) := by
  have heq : a ++ b ++ c ++ [false, false] = a ++ (b ++ c ++ [false]) ++ [false] := by
    simp [List.append_assoc]
  rw [heq]
  exact valid_eml_combine a (b ++ c ++ [false]) ha (valid_eml_combine b c hb hc)

/-- Tamari rotation preserves bitstring length. -/
theorem tamari_length_eq (a b c : List Bool) :
    (a ++ b ++ [false] ++ c ++ [false]).length =
      (a ++ b ++ c ++ [false, false]).length := by
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- Tamari rotation preserves popcount (`true` bit count). -/
theorem tamari_popcount_eq (a b c : List Bool) :
    (a ++ b ++ [false] ++ c ++ [false]).count true =
      (a ++ b ++ c ++ [false, false]).count true := by
  simp only [List.count_append, List.count_cons, List.count_nil]
  omega

/-- Accumulator helper for big-endian unsigned integer evaluation of a bitstring. -/
def bitsToNatAux (acc : Nat) : List Bool → Nat
  | [] => acc
  | b :: rest => bitsToNatAux (2 * acc + if b then 1 else 0) rest

/-- Big-endian unsigned integer value of a bitstring (MSB first, matching `BigInt("0b" + bits)`). -/
def bitsToNat (bits : List Bool) : Nat :=
  bitsToNatAux 0 bits

theorem bitsToNatAux_append (acc : Nat) (xs ys : List Bool) :
    bitsToNatAux acc (xs ++ ys) = bitsToNatAux (bitsToNatAux acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b rest ih => exact ih _

theorem bitsToNatAux_eq (acc : Nat) (xs : List Bool) :
    bitsToNatAux acc xs = acc * 2 ^ xs.length + bitsToNat xs := by
  induction xs generalizing acc with
  | nil =>
    simp [bitsToNat, bitsToNatAux]
  | cons b rest ih =>
    unfold bitsToNat
    simp only [bitsToNatAux, List.length_cons, Nat.pow_succ, Nat.mul_zero, Nat.zero_add]
    rw [ih (2 * acc + if b then 1 else 0), ih (if b then 1 else 0)]
    rw [Nat.add_mul, Nat.mul_comm 2 acc, Nat.mul_assoc acc 2 (2 ^ rest.length),
      Nat.mul_comm 2 (2 ^ rest.length), Nat.add_assoc]

theorem bitsToNat_append (xs ys : List Bool) :
    bitsToNat (xs ++ ys) = bitsToNat xs * 2 ^ ys.length + bitsToNat ys := by
  unfold bitsToNat
  rw [bitsToNatAux_append]
  exact bitsToNatAux_eq (bitsToNatAux 0 xs) ys

theorem bitsToNat_cons (b : Bool) (rest : List Bool) :
    bitsToNat (b :: rest) = (if b then 1 else 0) * 2 ^ rest.length + bitsToNat rest := by
  unfold bitsToNat
  simp only [bitsToNatAux, Nat.mul_zero, Nat.zero_add]
  exact bitsToNatAux_eq (if b then 1 else 0) rest

theorem bitsToNat_lt_two_pow (xs : List Bool) :
    bitsToNat xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [bitsToNat, bitsToNatAux]
  | cons b rest ih =>
    rw [bitsToNat_cons]
    simp only [List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- **Tamari right-rotation strictly increases big-endian integer value**:
    for valid programs `a, b, c`, `E(E(a, b), c) < E(a, E(b, c))` as unsigned integers
    because `c` starts with `true` (`valid_program_starts_true`), so at the first
    differing bit `false < true`. -/
theorem tamari_bitsToNat_lt (a b c : List Bool)
    (_ha : IsValidProgram a) (_hb : IsValidProgram b) (hc : IsValidProgram c) :
    bitsToNat (a ++ b ++ [false] ++ c ++ [false]) <
      bitsToNat (a ++ b ++ c ++ [false, false]) := by
  obtain ⟨cRest, rfl⟩ := valid_program_starts_true c hc
  have hL : a ++ b ++ [false] ++ (true :: cRest) ++ [false] =
      (a ++ b) ++ (false :: (true :: cRest ++ [false])) := by
    simp [List.append_assoc]
  have hR : a ++ b ++ (true :: cRest) ++ [false, false] =
      (a ++ b) ++ (true :: (cRest ++ [false, false])) := by
    simp [List.append_assoc]
  rw [hL, hR, bitsToNat_append (a ++ b), bitsToNat_append (a ++ b)]
  have hlen : (false :: (true :: cRest ++ [false])).length =
      (true :: (cRest ++ [false, false])).length := by
    simp only [List.length_cons, List.length_append, List.length_nil]
  rw [hlen]
  have hsub : bitsToNat (false :: (true :: cRest ++ [false])) <
      bitsToNat (true :: (cRest ++ [false, false])) := by
    rw [bitsToNat_cons, bitsToNat_cons]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
    have hlt := bitsToNat_lt_two_pow (true :: cRest ++ [false])
    have hlen2 : (true :: cRest ++ [false]).length = (cRest ++ [false, false]).length := by
      simp only [List.length_cons, List.length_append, List.length_nil]
    rw [hlen2] at hlt
    omega
  omega

/-! ### Infinite positive-integer binary program family -/

/-- Infinite family of valid binary programs computing `e - (k + 1)` in plain `ℂ`:
    - `eMinusKBits 0 = 11100₂` (`0x1c`, K = 5, computes `e - 1`)
    - `eMinusKBits (k + 1) = 11 ++ eMinusKBits k ++ 01001100` (`dec` applied `k` times). -/
def eMinusKBits : Nat → List Bool
  | 0 => [true, true, true, false, false]
  | k + 1 => [true, true] ++ eMinusKBits k ++ [false, true, false, false, true, true, false, false]

/-- Infinite family of valid `(10 * n - 1)`-bit binary EML programs computing
    every positive integer `n ≥ 1` in plain `ℂ` (without `ln 0`):
    wraps `eMinusKBits (n - 1)` (`e - n`) with `e - X` (`1…100`). -/
def intProgramBits (n : Nat) : List Bool :=
  true :: eMinusKBits (n - 1) ++ [true, false, false]

theorem valid_eMinusKBits (k : Nat) : IsValidProgram (eMinusKBits k) := by
  induction k with
  | zero => rfl
  | succ k ih => exact valid_wrap_dec (eMinusKBits k) ih

theorem eMinusKBits_length (k : Nat) : (eMinusKBits k).length = 10 * k + 5 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [eMinusKBits, List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem valid_intProgramBits (n : Nat) : IsValidProgram (intProgramBits n) :=
  valid_wrap_eSub (eMinusKBits (n - 1)) (valid_eMinusKBits (n - 1))

theorem intProgramBits_length (n : Nat) (hn : n ≥ 1) :
    (intProgramBits n).length = 10 * n - 1 := by
  simp only [intProgramBits, List.cons_append, List.length_cons, List.length_append,
    List.length_nil, eMinusKBits_length]
  omega

/-- Strict (no `ln 0`) 35-bit binary EML program for `ln 3` (`0x7fe262644`):
    wraps `intProgramBits 3` (`0x1fe26264`) with the `ln` circumfix `11…0100`. -/
def ln3Bits : List Bool :=
  [true, true] ++ intProgramBits 3 ++ [false, true, false, false]

theorem valid_ln3Bits : IsValidProgram ln3Bits :=
  valid_wrap_ln (intProgramBits 3) (valid_intProgramBits 3)

theorem ln3Bits_length : ln3Bits.length = 35 := rfl

end Eml.Binary
