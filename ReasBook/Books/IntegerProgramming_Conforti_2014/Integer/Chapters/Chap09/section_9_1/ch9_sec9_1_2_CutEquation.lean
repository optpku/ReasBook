/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CutRows

namespace FlatnessBits.CutEquation
open Binary BitRoutine RowArithmetic BranchSearch LevelDispatch CutRows
open RowFamily (record)
attribute [local irreducible] CutDot.routine EndSigned.neg
variable {m n : ℕ}

def cell (k : Fin n) := CutDot.routine coefficient (column k)
def offset (n : ℕ) := CutDot.routine
  (Fin.cons (rhs n) (coefficient (n := n)))
  (Fin.cons (constInt 1) (fun l => EndSigned.neg (origin l)))

theorem identity (q : ℚ) (v : Fin n → ℚ) (z : Fin n → ℤ) :
    (∑ l : Fin (n + 1), (Fin.cons q v : Fin (n + 1) → ℚ) l * (((Fin.cons (1 : ℤ) (fun k => -z k) : Fin (n + 1) → ℤ) l : ℤ) : ℚ)) =
      q - ∑ k, v k * (z k : ℚ) := by
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_succ,Finset.sum_neg_distrib,sub_eq_add_neg]

variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
  (d : Fin (n + 1) → ℤ) (j : ℤ) (i : Fin m)

theorem coefficient_ok (k : Fin n) :
    (cell k).Emits (record (entry A b d j) i) (rational ((makeCut d 0 0).childA A i k)) := by
  rw [Cut.childA,Matrix.mul_apply]
  exact CutDot.computes _ _ (A i) (fun l => (makeCut d 0 0).D l k)
    (CutRows.left A b d j i) (linear A b d j i k)

theorem offset_ok :
    (offset n).Emits (record (entry A b d j) i) (rational ((makeCut d 0 0).childb A b j i)) := by
  change (offset n).Emits _ (rational (b i - ∑ k, A i k * ((makeCut d 0 0).origin j k : ℚ)))
  rw [← identity]
  unfold offset
  apply CutDot.computes
  · intro l
    refine Fin.cases ?_ (fun k => ?_) l
    · exact CutRows.right A b d j i
    · simp only [Fin.cons_succ]
      exact CutRows.left A b d j i k
  · intro l
    refine Fin.cases ?_ (fun k => ?_) l
    · exact constant 1 _
    · simp only [Fin.cons_succ]
      exact EndSigned.negated (shift A b d j i k)

def row (n : ℕ) := gather cell (List.finRange n)

theorem row_ok :
    (row n).Emits (record (entry A b d j) i) (rationals ((makeCut d 0 0).childA A i)) := by
  rw [rationals,List.ofFn_eq_map,List.flatMap_map]
  exact gathered _ _ _ (coefficient_ok A b d j i)

end FlatnessBits.CutEquation
