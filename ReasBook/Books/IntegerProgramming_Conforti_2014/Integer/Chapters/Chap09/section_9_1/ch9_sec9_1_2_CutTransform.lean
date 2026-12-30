/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CutMatrix
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OriginWords

namespace FlatnessBits.CutTransform
open Binary BitRoutine RowArithmetic

def single := (LevelGcd.front.seq ChildRestore.flag).seq
  (FieldBranch.branch (constInt 1) (constInt (-1)))

def codes : (n : ℕ) → CutMatrix.Code n
  | 0 => fun i => Fin.elim0 i
  | 1 => fun _ _ => single
  | n+2 => CutMatrix.product
      (CutMatrix.tail (fun i j => (LevelGcd.rest (n+1)).seq (codes (n+1) i j)))
      (CutMatrix.head (CutPair.cell LevelGcd.front
        ((LevelGcd.rest (n+1)).seq (LevelGcd.routine (n+1)))))

theorem emits {n : ℕ} (d : Fin n → ℤ) :
    CutMatrix.Produces (codes n) (vector d) (NormalForm.transform d) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    cases n with
    | zero =>
      intro i j
      rw [codes,NormalForm.transform]
      refine chain (chain (LevelGcd.first d) (RowFilter.sign_bit _)) ?_
      by_cases h : 0 ≤ d 0
      · rw [decide_eq_false (not_lt.mpr h),if_pos h]
        exact FieldBranch.selected _ _ false (constant _ _)
      · rw [decide_eq_true (lt_of_not_ge h),if_neg h]
        exact FieldBranch.selected _ _ true (constant _ _)
    | succ n =>
      rw [codes,NormalForm.transform]
      apply CutMatrix.product_ok
      · apply CutMatrix.tail_ok
        intro i j
        exact chain (LevelGcd.remaining d) (ih (Fin.tail d) i j)
      · apply CutMatrix.head_ok
        intro i j
        have g := LevelGcd.emits (Fin.tail d)
        rw [OriginWords.sign] at g
        exact CutPair.computed (LevelGcd.first d) (chain (LevelGcd.remaining d) g) i j

end FlatnessBits.CutTransform
