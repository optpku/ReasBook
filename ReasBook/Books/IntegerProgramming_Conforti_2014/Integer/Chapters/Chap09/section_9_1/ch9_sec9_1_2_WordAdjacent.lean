/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalAdjacent
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordBasisColumns
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordOrthogonalTable
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordNormCompare

/-! Arithmetic check of adjacent pairs in the order of the printed
test. Charge the two tables once and only those checks that are reached.
Host indexing and list control are outside the word count. -/
namespace FlatnessBits.WordAdjacent
open Conforti96 RationalOrthogonal RationalAdjacent
variable {n : ℕ}

def opposite (q : ℚ) : FractionExpr.Expr := .sub (.lit 0) (.lit q)

theorem opposite_value (q : ℚ) : FractionExpr.val (opposite q) = -q := by
  simp [opposite,FractionExpr.val]

def inspect (A T : Table n) (i : Fin (n - 1)) : Option (Bool × ℕ) := do
  let j := right n i
  let k := left n i
  let (q,t) ← WordOrthogonalRatio.run (A j) (T k)
  let (r,u) ← ReducedValue.eval (opposite q)
  let (x,v) ← WordOrthogonalStep.run (T j) (T k) r
  let (b,w) ← WordNormCompare.run x (T k)
  return (b,t+u+v+w)

def checkCost (x z y : Vec n) : ℕ :=
  let q := ratio x y
  WordOrthogonalRatio.cost x y + ReducedValue.cost (opposite q) +
    WordOrthogonalStep.cost z y (-q) +
    (FractionEval.steps (WordNormCompare.expr (z - (-q) • y) y) + 3)

def inspectCost (A T : Table n) (i : Fin (n - 1)) :=
  checkCost (A (right n i)) (T (right n i)) (T (left n i))

def search (A T : Table n) : List (Fin (n - 1)) → Option (Option (Fin (n - 1)) × ℕ)
  | [] => some (none,0)
  | i::is => do
    let (b,t) ← inspect A T i
    if b then return (some i,t)
    let (r,u) ← search A T is
    return (r,t+u)

variable (B : RationalBasis n) (U : Change n)

theorem inspect_spec (i : Fin (n - 1)) :
    inspect (columns B U) (orth B U) i =
      some (bad B U i,inspectCost (columns B U) (orth B U) i) := by
  simp only [inspect,WordOrthogonalRatio.execution,ReducedValue.execution,opposite_value,
    WordOrthogonalStep.execution,WordNormCompare.execution,Option.bind_eq_bind,Option.bind_some,
    inspectCost,checkCost,bad,probe,coeff,ratio,neg_smul,sub_neg_eq_add]
  rfl

def searchCost : List (Fin (n - 1)) → ℕ
  | [] => 0
  | i::is => inspectCost (columns B U) (orth B U) i +
    if bad B U i then 0 else searchCost is

theorem search_spec (is : List (Fin (n - 1))) :
    search (columns B U) (orth B U) is = some (scan B U is,searchCost B U is) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    cases hi : bad B U i <;> simp [search,inspect_spec,hi,ih,scan,searchCost]

def run : Option (Option (Fin (n - 1)) × ℕ) := do
  let (A,t) ← WordBasisColumns.run B U
  let (T,u) ← WordOrthogonalTable.run A n
  let (r,v) ← search A T (List.finRange (n - 1))
  return (r,t+u+v)

def cost := WordBasisColumns.cost B U + WordOrthogonalTable.cost (columns B U) n +
  searchCost B U (List.finRange (n - 1))

theorem execution : run B U = some (pick B U,cost B U) := by
  simp only [run,WordBasisColumns.execution,WordOrthogonalTable.execution,
    Option.bind_eq_bind,Option.bind_some,← orth.eq_def,search_spec]
  rfl

end FlatnessBits.WordAdjacent
