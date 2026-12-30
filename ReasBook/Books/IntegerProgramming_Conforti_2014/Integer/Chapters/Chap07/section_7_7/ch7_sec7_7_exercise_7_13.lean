/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_2.ch7_sec7_2_3_example_7_8

section Exercise713

/-- Exercise 7.13. The fractional lifted inequality from Example 7.8, represented by
`example_7_3_fractional_lifted_vector`, induces a facet of the corresponding `0,1` knapsack
polytope. -/
theorem exercise_7_13_example_7_8_lifted_cover_inequality_induces_facet :
    IsFacetOf
      (zero_one_knapsack_polytope example_7_3_weights 22)
      (lifted_cover_face example_7_3_weights 22 example_7_3_cover_set
        example_7_3_fractional_lifted_vector) := by
  -- Route correction: once Example 7.3 imports the canonical cover-lifting owners, the source
  -- proof closes by eliminating the known facet-defining-lifting membership statement.
  -- Reinterpret the known facet-defining lifting membership as the corresponding facet statement.
  simpa using
    mem_facet_defining_liftings_of_cover_inequality_iff.mp
      example_7_3_fractional_lifted_inequality_facet_defining

end Exercise713

open SequenceIndependentLifting
open scoped Matrix

/-- The actual output of (7.12), including validity, the unchanged cover
coordinates and the exact supporting face. -/
theorem exercise_7_13_from_g :
    let C := example_7_3_cover_set
    let w := example_7_3_weights
    let a := lifted_coefficients C (fun _ => 1) w example_7_8_g
    is_lifting_of_base_inequality (zero_one_knapsack_set w 22) C (fun _ => 1) 3 a ∧
    a = ![1,1,1,1,1/2,1/2,1/2] ∧
    IsFacetOf (zero_one_knapsack_polytope w 22)
      (face_set (zero_one_knapsack_polytope w 22) a 3) := by
  dsimp only
  rw [example_7_8_lifted_coefficients_eq]
  refine ⟨example_7_8_sequence_independent_lifting, example_7_3_fractional_lifted_vector_eq, ?_⟩
  have hc (j) (hj : j ∈ example_7_3_cover_set) : example_7_3_fractional_lifted_vector j = 1 := by
    rw [← example_7_8_lifted_coefficients_eq]
    exact lifted_coefficients_apply_of_mem hj
  have hf := exercise_7_13_example_7_8_lifted_cover_inequality_induces_facet
  rwa [lifted_cover_face,example_7_3_lifted_cover_fixed hc,example_7_3_cover_rhs_eq] at hf

/-- The face in the seven coordinates of Example 7.8. -/
theorem exercise_7_13_displayed :
    let P := zero_one_knapsack_polytope example_7_3_weights 22
    IsFacetOf P {x ∈ P | x 0+x 1+x 2+x 3+(x 4+x 5+x 6)/2 = 3} := by
  obtain ⟨_,he,hf⟩ := exercise_7_13_from_g
  rw [he] at hf
  apply Eq.mp _ hf
  congr 1
  ext x
  rw [mem_face_set_iff]
  simp only [Set.mem_setOf_eq]
  have e : (![1,1,1,1,1/2,1/2,1/2] : Fin 7 → ℝ) ⬝ᵥ x =
      x 0+x 1+x 2+x 3+(x 4+x 5+x 6)/2 := by
    norm_num [dotProduct,Fin.sum_univ_succ]
    rw [show (Fin.succ (2 : Fin 6)) = 3 by rfl, show (Fin.succ (2 : Fin 5)).succ = 4 by rfl,
      show (Fin.succ (2 : Fin 4)).succ.succ = 5 by rfl,
      show (Fin.succ (2 : Fin 3)).succ.succ.succ = 6 by rfl]
    ring
  rw [e]
