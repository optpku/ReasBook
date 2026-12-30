/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_10_3.ch4_sec4_10_3_theorem_4_58

open scoped Matrix Matrix.Norms.Elementwise NonnegativeRankNotation

namespace Rectangle458

variable {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)

lemma nonneg : 0 ≤ rectangle_trace_max W := by
  apply (rectangle_trace_max_isGreatest W).2
  refine ⟨∅,∅,?_⟩
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,rectangle_indicator]

lemma entry_le (i : Fin m) (j : Fin n) : W i j ≤ rectangle_trace_max W := by
  apply (rectangle_trace_max_isGreatest W).2
  refine ⟨{i},{j},?_⟩
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,rectangle_indicator,ite_and]

theorem alpha_zero_iff : rectangle_trace_max W = 0 ↔ ∀ i j, W i j ≤ 0 := by
  constructor
  · intro h i j
    exact (entry_le W i j).trans h.le
  intro h
  apply le_antisymm _ (nonneg W)
  obtain ⟨I,J,hIJ⟩ := (rectangle_trace_max_isGreatest W).1
  rw [← hIJ]
  apply Finset.sum_nonpos
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  apply Finset.sum_nonpos
  intro j _
  apply mul_nonpos_of_nonpos_of_nonneg (h i j)
  simp only [Matrix.transpose_apply,rectangle_indicator]
  split <;> norm_num

variable (S : Matrix.Nonnegative (Fin m) (Fin n) ℝ)

theorem denominator_zero_iff :
    rectangle_trace_max W * ‖fun i j => (S : Matrix (Fin m) (Fin n) ℝ) i j‖ = 0 ↔
      (∀ i j, W i j ≤ 0) ∨ (S : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  rw [mul_eq_zero,alpha_zero_iff,norm_eq_zero]
  rfl

/-- Keep the zero branch division free, and give the quotient bound exactly
when the denominator is positive. -/
theorem cases_of_weight :
    ((∀ i j, W i j ≤ 0) ∨ (S : Matrix (Fin m) (Fin n) ℝ) = 0) ∧
        Matrix.trace (W * Sᵀ) ≤ 0 ∨
    (0 < rectangle_trace_max W * ‖fun i j => (S : Matrix (Fin m) (Fin n) ℝ) i j‖ ∧
      (rank₊ S : ℝ) ≥ Matrix.trace (W * Sᵀ) /
        (rectangle_trace_max W * ‖fun i j => (S : Matrix (Fin m) (Fin n) ℝ) i j‖)) := by
  rcases (mul_nonneg (nonneg W)
    (norm_nonneg (fun i j => (S : Matrix (Fin m) (Fin n) ℝ) i j))).eq_or_lt with h | h
  · left
    refine ⟨(denominator_zero_iff W S).mp h.symm,?_⟩
    have bound := trace_le_nonnegative_rank_mul_alpha_mul_entrywise_norm S W
    rw [← h,mul_zero] at bound
    exact bound
  exact Or.inr ⟨h,nonnegative_rank_ge_trace_div_alpha_mul_entrywise_norm S W h⟩

end Rectangle458
