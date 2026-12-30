/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralForced

namespace FlatnessBits.Central
open scoped Matrix
open BallSpace BallGain BallBox Columns FlatnessSupport
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

/-- This predicate is only used in proofs. A maximum over the feasible
queries will transfer the determinant guarantee to the reported result. -/
def feasible (z : Space n ℚ) := BallCut.result A b (mat z) (vec z) = none

instance (z : Space n ℚ) : Decidable (feasible A b z) := by
  unfold feasible
  infer_instance

def Wins (z : Space n ℚ) := feasible A b z ∧ Near A b (realMat (mat z))

open BallCut BallObjective

theorem improves (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (hx : Preserved A b X x) (z : Space n ℚ) (hz : ¬ Wins A b z) :
    score (answer A b (mat z) (vec z)) X x <
      score (answer A b (mat z) (vec z)) (realMat (mat z)) (col (vec z)) := by
  obtain ⟨hl,hp,hf,he,_⟩ := hx
  unfold answer
  cases h : result A b (mat z) (vec z) with
  | some p =>
    obtain ⟨i,hi,rfl⟩ := selected _ _ _ _ h
    exact (retained A b _ _ i X x hf).trans_lt (excluded A b _ _ i hi)
  | none =>
    apply lt_of_lt_of_le _ (value (mat z) (vec z)).ge
    apply points _ (triangular z) X x hl hp
    by_contra! hle
    apply hz
    refine ⟨h,?_⟩
    intro F f hF
    apply (he F f hF).trans_le
    have h0 : 0 ≤ X.det := by
      rw [Matrix.det_of_lowerTriangular X (fun i j hij => hl i j hij)]
      exact Finset.prod_nonneg (fun i _ => (hp i).le)
    rw [abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right hle (by unfold gain; linarith [(small n).1])

end FlatnessBits.Central
