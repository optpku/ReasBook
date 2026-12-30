/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_15.ch3_sec3_15_corollary_3_47

open scoped Matrix

namespace Exercise336

variable {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) (b : Fin m → ℝ)

/-- Exercise 3.36 / Corollary 3.47. The eliminated variable is nonnegative.
The sign condition on uB places no separate sign constraint on u. -/
theorem lift_iff (x : Fin n → ℝ) :
    (∃ z : Fin p → ℝ, A *ᵥ x + B *ᵥ z = b ∧ 0 ≤ z) ↔
      ∀ u : Fin m → ℝ, 0 ≤ u ᵥ* B → (u ᵥ* A) ⬝ᵥ x ≤ u ⬝ᵥ b := by
  have hx := Set.ext_iff.mp
    (polyhedron_x_projection_image_eq_forall_nonneg_multipliers A B b) x
  rw [mem_image_fst_iff] at hx
  simp only [Matrix.dotProduct_mulVec] at hx
  exact hx

theorem projection :
    {x | ∃ z : Fin p → ℝ, A *ᵥ x + B *ᵥ z = b ∧ 0 ≤ z} =
      {x | ∀ u : Fin m → ℝ, 0 ≤ u ᵥ* B → (u ᵥ* A) ⬝ᵥ x ≤ u ⬝ᵥ b} :=
  Set.ext (lift_iff A B b)

/-- A point outside the projection has a strictly violated multiplier inequality. -/
theorem no_lift_iff (x : Fin n → ℝ) :
    (¬ ∃ z : Fin p → ℝ, A *ᵥ x + B *ᵥ z = b ∧ 0 ≤ z) ↔
      ∃ u : Fin m → ℝ, 0 ≤ u ᵥ* B ∧ u ⬝ᵥ b < (u ᵥ* A) ⬝ᵥ x := by
  rw [lift_iff]
  push Not
  rfl

end Exercise336
