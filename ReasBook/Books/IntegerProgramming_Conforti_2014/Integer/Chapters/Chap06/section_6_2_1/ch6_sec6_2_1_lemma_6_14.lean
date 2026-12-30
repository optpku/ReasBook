/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap06.section_6_2_1.ch6_sec6_2_1_definition_6_2_1_extra_2

/-- Lemma 6.14. Sublinearity uses the two properties in Section 6.2.1.
Closedness is part of the textbook hypotheses but is not needed in this step. -/
theorem lemma_6_14 {n : ℕ} {K : Set (Fin n → ℝ)} (_hclosed : IsClosed K)
    (hconv : Convex ℝ K) (hzero : (0 : Fin n → ℝ) ∈ interior K) :
    (∀ r, 0 ≤ gauge K r) ∧ Function.Sublinear (gauge K) := by
  have ha : Absorbent ℝ K := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hzero)
  exact ⟨fun r => gauge_nonneg r,
    ⟨gauge_add_le hconv ha,fun r _ hp => gauge_smul_of_nonneg hp.le r⟩⟩
