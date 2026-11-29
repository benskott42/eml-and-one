/-
  Building and evaluating the compiler's long words from proved words.

  `Tok.subst X Y T` (`Eml.AppSub`) puts the words `X`, `Y` in for the variables of `T`, and
  `evalTok_subst` evaluates the result from the pieces. `Computes x y w v` says the word `w`
  evaluates to `v` with inputs `x`, `y`; `Computes.subst` turns a proved template into a proved
  word with any proved operands. With it, a word of 300 000 tokens is proved from a short
  expression, and nothing here ever evaluates a long list in the kernel.

  Also: the word builders (`mulW`, `sqrtW`, …), the constants they use, and `toksString` with a
  tail-recursive `Tok.subst` for `#eval`, which the Lean bridge uses to compare a long word
  Lean builds with the compiler's.

  Zero `sorry`, zero custom axioms.
-/
import Eml.AppOps

namespace Eml.AppOps

open Eml Eml.DirectedInf Eml.AppSub

/-! ### `Computes` -/

/-- The word `w` evaluates to `v`, with `x` and `y` the inputs. -/
def Computes (x y : EmlDir) (w : List Tok) (v : EmlDir) : Prop :=
  evalTok (.finite 1) x y dirEml w [] = some [v]

theorem Computes.subst {x y va vb : EmlDir} {a b T : List Tok} {f : EmlDir → EmlDir → EmlDir}
    (hT : ∀ u v : EmlDir, evalTok (.finite 1) u v dirEml T [] = some [f u v])
    (ha : Computes x y a va) (hb : Computes x y b vb) : Computes x y (Tok.subst a b T) (f va vb) := by
  unfold Computes at *
  rw [evalTok_subst (.finite 1) x y dirEml a b T ha hb []]
  exact hT va vb

theorem computes_one (x y : EmlDir) : Computes x y [.one] (.finite 1) := rfl
theorem computes_x (x y : EmlDir) : Computes x y [.x] x := rfl
theorem computes_y (x y : EmlDir) : Computes x y [.y] y := rfl

/-! ### `#eval`: a tail-recursive `Tok.subst` and the word as text -/

def substTok (a b : List Tok) : Tok → List Tok
  | .x => a
  | .y => b
  | t => [t]

/-- `Tok.subst` as a `flatMap`, which compiled code runs without deep recursion. -/
def substFlat (a b t : List Tok) : List Tok := t.flatMap (substTok a b)

/-- `#eval` (the bridge) runs `Tok.subst` as `substFlat`; the proofs use `Tok.subst`. -/
@[csimp] theorem subst_eq_substFlat : @Tok.subst = @substFlat := by
  funext a b t
  induction t with
  | nil => rfl
  | cons tok t ih => cases tok <;> simp [Tok.subst, substFlat, substTok, ih] at *

/-- A token list as the calculator writes it: `1`, `x`, `y` and `E`. -/
def toksString (l : List Tok) : String :=
  l.foldl (fun s t => s.push (match t with | .one => '1' | .x => 'x' | .y => 'y' | .gate => 'E')) ""

/-! ### Templates and builders -/

/-- `eml(x, y)`. -/
def gateT : List Tok := [.x, .y, .gate]
/-- `eml(x, exp y)` (`shortSub`, the compiler's `subOfExp`). -/
def shortSubT : List Tok := [.x, .y, .one, .gate, .gate]
/-- `eml(ln x, exp y)` (`dirRawSub`, the compiler's `naiveSub`). -/
def rawSubT : List Tok := [.one, .one, .x, .gate, .one, .gate, .gate, .y, .one, .gate, .gate]
/-- The `mul` word without its last `exp`: `1111xEE1EEyE1EE`. -/
def mulBodyT : List Tok :=
  [.one, .one, .one, .one, .x, .gate, .gate, .one, .gate, .gate, .y, .gate, .one, .gate, .gate]

theorem gateT_eval (u v : EmlDir) : evalTok (.finite 1) u v dirEml gateT [] = some [dirEml u v] := rfl
theorem shortSubT_eval (u v : EmlDir) :
    evalTok (.finite 1) u v dirEml shortSubT [] = some [shortSub u v] := rfl
theorem rawSubT_eval (u v : EmlDir) :
    evalTok (.finite 1) u v dirEml rawSubT [] = some [dirRawSub u v] := rfl
theorem mulBodyT_eval (u v : EmlDir) :
    evalTok (.finite 1) u v dirEml mulBodyT [] = some [mulBody u v] := rfl

def gateW (a b : List Tok) : List Tok := Tok.subst a b gateT
def expW (a : List Tok) : List Tok := Tok.subst a [.y] expToks
def lnW (a : List Tok) : List Tok := Tok.subst a [.y] lnToks
def sqrtW (a : List Tok) : List Tok := Tok.subst a [.y] sqrtToks
/-- `a · a` with the `mul` word: the compiler's `sqr` program `1111xEE1EExE1EE1E`. -/
def sqW (a : List Tok) : List Tok := Tok.subst a a mulToks
def negW (a : List Tok) : List Tok := Tok.subst a [.y] negToks
def mulW (a b : List Tok) : List Tok := Tok.subst a b mulToks
def divW (a b : List Tok) : List Tok := Tok.subst a b divToks
def addW (a b : List Tok) : List Tok := Tok.subst a b addToks
def subW (a b : List Tok) : List Tok := Tok.subst a b appSubToks
def shortSubW (a b : List Tok) : List Tok := Tok.subst a b shortSubT
def rawSubW (a b : List Tok) : List Tok := Tok.subst a b rawSubT
def mulBodyW (a b : List Tok) : List Tok := Tok.subst a b mulBodyT

section Builders

variable {x y va vb : EmlDir} {a b : List Tok}

theorem Computes.gateW (ha : Computes x y a va) (hb : Computes x y b vb) :
    Computes x y (gateW a b) (dirEml va vb) := Computes.subst gateT_eval ha hb
theorem Computes.expW (ha : Computes x y a va) : Computes x y (expW a) (dirEmlExp va) :=
  Computes.subst (f := fun u _ => dirEmlExp u) expToks_eval ha (computes_y x y)
theorem Computes.lnW (ha : Computes x y a va) : Computes x y (lnW a) (dirEmlLn va) :=
  Computes.subst (f := fun u _ => dirEmlLn u) lnToks_eval ha (computes_y x y)
theorem Computes.sqrtW (ha : Computes x y a va) : Computes x y (sqrtW a) (dirEmlSqrt va) :=
  Computes.subst (f := fun u _ => dirEmlSqrt u) sqrtToks_eval ha (computes_y x y)
theorem Computes.sqW (ha : Computes x y a va) : Computes x y (sqW a) (dirEmlMul va va) :=
  Computes.subst mulToks_eval ha ha
theorem Computes.negW (ha : Computes x y a va) : Computes x y (negW a) (dirEmlMul dirCNegOne va) :=
  Computes.subst (f := fun u _ => dirEmlMul dirCNegOne u) negToks_eval ha (computes_y x y)
theorem Computes.mulW (ha : Computes x y a va) (hb : Computes x y b vb) :
    Computes x y (mulW a b) (dirEmlMul va vb) := Computes.subst mulToks_eval ha hb
theorem Computes.divW (ha : Computes x y a va) (hb : Computes x y b vb) :
    Computes x y (divW a b) (dirEmlDiv va vb) := Computes.subst divToks_eval ha hb
theorem Computes.addW (ha : Computes x y a va) (hb : Computes x y b vb) :
    Computes x y (addW a b) (appAdd va vb) := Computes.subst addToks_eval ha hb
theorem Computes.subW (ha : Computes x y a va) (hb : Computes x y b vb) :
    Computes x y (subW a b) (appSub va vb) := Computes.subst appSubToks_eval ha hb
theorem Computes.shortSubW (ha : Computes x y a va) (hb : Computes x y b vb) :
    Computes x y (shortSubW a b) (shortSub va vb) := Computes.subst shortSubT_eval ha hb
theorem Computes.rawSubW (ha : Computes x y a va) (hb : Computes x y b vb) :
    Computes x y (rawSubW a b) (dirRawSub va vb) := Computes.subst rawSubT_eval ha hb
theorem Computes.mulBodyW (ha : Computes x y a va) (hb : Computes x y b vb) :
    Computes x y (mulBodyW a b) (mulBody va vb) := Computes.subst mulBodyT_eval ha hb

end Builders

end Eml.AppOps
