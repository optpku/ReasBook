/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrintedComparison
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrintedSweepCode
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharpFinish

namespace FlatnessBits.PrintedTransition
open Binary BitRoutine Conforti96 RationalAdjacent RationalSweep PrintedRun SharpState
open FieldBranch (tag tagged)
open OperandBundle (fork paired)
attribute [local irreducible] PrintedComparison.test PrintedSweepCode.all SharpChoice.choose
variable {n : ℕ}

def swapped (v : CutMatrix.Code n) (i : Fin (n - 1)) : CutMatrix.Code n :=
  fun j k => v j (Equiv.swap (left n i) (right n i) k)

theorem swapped_ok {v : CutMatrix.Code n} {s : Bits} {V : Change n}
    (h : CutMatrix.Produces v s V) (i : Fin (n - 1)) :
    CutMatrix.Produces (swapped v i) s (interchange V i) := by
  intro j k
  rw [interchange, Matrix.mul_swap_apply_equiv]
  exact h _ _

def send (b : Bool) (v : CutMatrix.Code n) := tag b (fork (save v) FieldOps.drop)

def visit (v : CutMatrix.Code n) : List (Fin (n - 1)) → BitRoutine
  | [] => send false v
  | i :: is => SharpChoice.choose (PrintedComparison.test (shape n) v i)
      (send true (swapped v i)) (visit v is)

def body (n : ℕ) := visit (PrintedSweepCode.all (shape n) (load n) n) (List.finRange (n - 1))

variable (B : RationalBasis n) (a : Fin n → ℚ) (U V : Change n)

def nextWord : Option (Fin (n - 1)) → Bits
  | none => false :: state V B.basisMatrix a
  | some i => true :: state (interchange V i) B.basisMatrix a

theorem sent {v : CutMatrix.Code n} (h : CutMatrix.Produces v (state U B.basisMatrix a) V)
    (b : Bool) : (send b v).Emits (state U B.basisMatrix a) (b :: state V B.basisMatrix a) :=
  tagged b (paired (saved h) (FieldOps.dropped _ _))

theorem visited {v : CutMatrix.Code n} (h : CutMatrix.Produces v (state U B.basisMatrix a) V)
    (xs : List (Fin (n - 1))) :
    (visit v xs).Emits (state U B.basisMatrix a) (nextWord B a V (scan B V xs)) := by
  induction xs with
  | nil => exact sent B a U V h false
  | cons i is ih =>
    have ht := PrintedComparison.computed _ v B V (SharpState.read U _ a) h i
    have he := SharpChoice.taken ht (sent B a U _ (swapped_ok h i) true) ih
    rw [visit,scan]
    cases hh : bad B V i <;> simpa only [hh,if_true,if_false,Bool.false_eq_true,nextWord] using he

theorem step :
    (body n).Emits (state U B.basisMatrix a)
      (nextWord B a (sweep B U n) (pick B (sweep B U n))) :=
  visited B a U _ (PrintedSweepCode.computed _ B (SharpState.read U _ a) (loaded U _ a) n) _

end FlatnessBits.PrintedTransition
