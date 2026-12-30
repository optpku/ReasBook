/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BasisConditions

namespace FlatnessBits.ConditionBits
open Binary BitRoutine Conforti96 RationalOrthogonal RationalAdjacent BasisConditions
open RowBounded (both and_bits)
open PrintedComparison (testVector formed)
open PrintedCoefficient (rows rows_ok)
open VertexQuotient (literal constantQ)
open scoped Matrix
attribute [local irreducible] TrialBits.le PrintedCoefficient.read SimplexRows.dot
variable {n : ℕ} {s : Bits}

def conjunction {α : Type} (f : α → BitRoutine) : List α → BitRoutine
  | [] => TrialBits.bit true
  | i :: is => both (f i) (conjunction f is)

theorem conjoined {α : Type} (f : α → BitRoutine) (p : α → Bool)
    (h : ∀ i, (f i).Emits s [p i]) (xs : List α) :
    (conjunction f xs).Emits s [xs.all p] := by
  induction xs with
  | nil => exact TrialBits.value _ _
  | cons i is ih => exact and_bits (h i) ih

variable (D : VertexDeterminant.Table n) (u : CutMatrix.Code n)

def bound (j k : Fin n) :=
  if k < j then
    let c := PrintedCoefficient.read D u j k
    both (TrialBits.le (literal (-(1/2 : ℚ))) c) (TrialBits.le c (literal (1/2)))
  else TrialBits.bit true

def sizeTest := conjunction (fun j => conjunction (bound D u j) (List.finRange n)) (List.finRange n)

def comparison (i : Fin (n - 1)) :=
  let a := rows D u (left n i)
  let b := testVector D u (right n i) (left n i)
  TrialBits.le (SimplexRows.dot a a) (SimplexRows.dot b b)

def adjacentTest := conjunction (comparison D u) (List.finRange (n - 1))

def verify := both (sizeTest D u) (adjacentTest D u)

variable (B : RationalBasis n) (U : Change n)
  (hd : VertexDeterminant.Reads D s B.basisMatrix) (hu : CutMatrix.Produces u s U)
include hd hu

theorem sized : (sizeTest D u).Emits s [sizeOK B U] := by
  unfold sizeTest sizeOK
  apply conjoined
  intro j
  apply conjoined
  intro k
  dsimp only [bound]
  split
  · have h := PrintedCoefficient.emitted D u B U hd hu j k
    exact and_bits (TrialBits.compare (constantQ _ _) h) (TrialBits.compare h (constantQ _ _))
  · exact TrialBits.value _ _

theorem adjacent : (adjacentTest D u).Emits s [adjacentOK B U] := by
  unfold adjacentTest adjacentOK
  apply conjoined
  intro i
  have ha := rows_ok D u B U hd hu (left n i)
  have hb := formed D u B U hd hu (right n i) (left n i)
  exact TrialBits.compare (SimplexRows.evaluated _ _ _ _ ha ha)
    (SimplexRows.evaluated _ _ _ _ hb hb)

theorem checked : (verify D u).Emits s [accepted B U] :=
  and_bits (sized D u B U hd hu) (adjacent D u B U hd hu)

end FlatnessBits.ConditionBits
