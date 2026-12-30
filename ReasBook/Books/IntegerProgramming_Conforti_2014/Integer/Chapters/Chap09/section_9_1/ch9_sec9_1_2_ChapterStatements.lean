/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_Compatibility
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FixedChapterNine
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassImage

/-! Chapter 9 statements in the original algorithm interfaces. The adapters
obtain their costs from the executions of the corresponding verified programs. -/

open FlatnessBits

theorem exists_rational_polytope_flatness_algorithm
    (m n : ℕ) :
    ∃ algorithm : RationalPolytopeFlatnessAlgorithm m n,
      RationalPolytopeFlatnessAlgorithm.Certified algorithm :=
  LegacyPolytope.original_97_of_uniform IntegerTable.Passes.theorem_9_7_2 m n

theorem rational_ellipsoid_has_polynomial_time_integer_point_or_flat_direction
    (n : ℕ) :
    Nonempty (RationalEllipsoidFlatnessAlgorithm n) :=
  IntegerTable.Passes.original_99 n

theorem full_dimensional_rational_polytope_has_polynomial_time_integer_point_or_flat_direction
    (n : ℕ) :
    ∃ algorithm : FixedDimensionRationalPolytopeFlatnessAlgorithm n,
      FixedDimensionRationalPolytopeFlatnessAlgorithm.Certified algorithm :=
  LegacyPolytope.original_910_of_fixed (FixedChapterNine.theorem_9_10 n)

theorem lenstra_algorithm_computes_integral_solution
    (n : ℕ) :
    Nonempty (IntegralFeasibilityAlgorithm n) :=
  WitnessDecode.feasibility_of_search (FixedChapterNine.exercise_9_10 n)
