/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_8

-- Declarations for this item will be appended below by the statement pipeline.

-- Semantic search note: `lean_leansearch` was unavailable in this session, so this file uses
-- direct local inspection of Mathlib's matrix API.

/-- Helper for remote integer-programming sorry cleanup Integer/Chapters/Chap02/section_2_4/ch2_sec2_4_2_example_2_3.lean:
the maximal-clique versus node incidence matrix `A_c` displayed in Example 2.3. -/
def example_2_3_clique_matrix : Matrix (Fin 3) (Fin 5) ℚ :=
  !![(1 : ℚ), 1, 0, 0, 1;
    0, 1, 1, 1, 0;
    0, 1, 0, 1, 1]

/-- Helper for remote integer-programming sorry cleanup Integer/Chapters/Chap02/section_2_4/ch2_sec2_4_2_example_2_3.lean:
the fractional point `(0, 1/2, 1/2, 1/2, 0)` used in Example 2.3. -/
def example_2_3_fractional_point : Fin 5 → ℚ :=
  ![(0 : ℚ), 1 / 2, 1 / 2, 1 / 2, 0]

/-- Helper for remote integer-programming sorry cleanup Integer/Chapters/Chap02/section_2_4/ch2_sec2_4_2_example_2_3.lean:
the fractional point from Example 2.3 lies in the unit cube. -/
theorem example_2_3_fractional_point_mem_unit_cube :
    ∀ i, 0 ≤ example_2_3_fractional_point i ∧ example_2_3_fractional_point i ≤ 1 := by
  -- Enumerating the five coordinates reduces both bounds to rational arithmetic.
  intro i
  fin_cases i
  · norm_num [example_2_3_fractional_point]
  · norm_num [example_2_3_fractional_point]
  · norm_num [example_2_3_fractional_point]
  · norm_num [example_2_3_fractional_point]
  · norm_num [example_2_3_fractional_point]

/-- remote integer-programming sorry cleanup Integer/Chapters/Chap02/section_2_4/ch2_sec2_4_2_example_2_3.lean.
Example 2.3. For the maximal-clique incidence matrix `A_c` of Fig. 2.1, the point
`(0, 1/2, 1/2, 1/2, 0)` yields row values `(1/2, 3/2, 1)`, so the clique inequality
`x₂ + x₃ + x₄ ≤ 1` is violated. -/
theorem example_2_3_clique_matrix_mulVec_fractional_point :
    example_2_3_clique_matrix.mulVec example_2_3_fractional_point =
      ![(1 : ℚ) / 2, 3 / 2, 1] := by
  -- Extensionality isolates each of the three row sums of the explicit matrix.
  ext i
  fin_cases i
  · norm_num [example_2_3_clique_matrix, example_2_3_fractional_point,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · norm_num [example_2_3_clique_matrix, example_2_3_fractional_point,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · norm_num [example_2_3_clique_matrix, example_2_3_fractional_point,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The original matrix of Figure 2.1, before strengthening. -/
def example_2_3_A : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1,1,0,0,1; 0,1,1,0,0; 0,0,1,1,0; 0,0,0,1,1; 0,1,0,1,0]

theorem example_2_3_separation :
    (∀ i, example_2_3_A.mulVec example_2_3_fractional_point i ≤ 1) ∧
    1 < example_2_3_clique_matrix.mulVec example_2_3_fractional_point 1 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [example_2_3_A,example_2_3_fractional_point,
      Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · rw [example_2_3_clique_matrix_mulVec_fractional_point]
    norm_num

theorem example_2_3_all_cliques :
    (((example_2_3_A.map (fun q => decide (q = 1))).intersectionGraph.maximalCliques) :
      Set (Finset (Fin 5))) =
        Set.range (fun i => Finset.univ.filter (fun j => example_2_3_clique_matrix i j = 1)) := by
  apply WheelPacking.certify <;> decide +kernel
