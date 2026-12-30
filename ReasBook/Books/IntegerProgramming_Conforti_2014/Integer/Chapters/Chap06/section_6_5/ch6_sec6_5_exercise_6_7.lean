/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap06.section_6_2_1.ch6_sec6_2_1_definition_6_2_1_extra_1

/-- Exercise 6.7. The boundary belongs to the closed unit sublevel set. -/
theorem exercise_6_7 {n : ℕ} {K : Set (Fin n → ℝ)} (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (hzero : (0 : Fin n → ℝ) ∈ interior K) (r : Fin n → ℝ) :
    gauge K r ≤ 1 ↔ r ∈ K :=
  gauge_le_one_iff_mem_of_isClosed_of_convex_of_zero_mem_interior hclosed hconv hzero

/-- The same sublevel set in the infimum notation on page 248. -/
theorem exercise_6_7_inf {n : ℕ} {K : Set (Fin n → ℝ)} (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (hzero : (0 : Fin n → ℝ) ∈ interior K) :
    {r | sInf {t : ℝ | 0 < t ∧ t⁻¹ • r ∈ K} ≤ 1} = K := by
  ext r
  simpa only [Set.mem_setOf_eq,gauge_def',Set.mem_Ioi] using
    exercise_6_7 hclosed hconv hzero r
