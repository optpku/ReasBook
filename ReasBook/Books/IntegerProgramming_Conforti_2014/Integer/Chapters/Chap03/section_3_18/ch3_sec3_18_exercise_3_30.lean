/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_14.ch3_sec3_14_theorem_3_43

namespace Exercise330

variable {d : ℕ} (S : Set (Fin d → ℝ))

/-- Exercise 3.30. The chapter proof applies affine dependence to d+2
points and extends the partition to S. Record nonemptiness of both
classes explicitly, including when the ambient set is infinite. -/
theorem partition (h : (d : ℕ∞) + 2 ≤ S.encard) :
    ∃ A B : Set (Fin d → ℝ), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      A ∪ B = S ∧ (convexHull ℝ A ∩ convexHull ℝ B).Nonempty := by
  obtain ⟨A,B,hd,hu,z,ha,hb⟩ := radon_theorem (𝕜 := ℝ) S (by simpa using h)
  exact ⟨A,B,convexHull_nonempty_iff.mp ⟨z,ha⟩,convexHull_nonempty_iff.mp ⟨z,hb⟩,
    hd,hu,z,ha,hb⟩

/-- A single Radon point survives deletion of any one point. This is
the consequence needed in the induction step of Exercise 3.31. -/
theorem after_deletion (h : (d : ℕ∞) + 2 ≤ S.encard) :
    ∃ z, ∀ x, z ∈ convexHull ℝ (S \ {x}) := by
  obtain ⟨A,B,_,_,hd,hu,z,ha,hb⟩ := partition S h
  refine ⟨z,fun x => ?_⟩
  rw [← hu]
  by_cases hx : x ∈ A
  · refine convexHull_mono (t := (A ∪ B) \ {x}) ?_ hb
    exact fun y hy => ⟨Or.inr hy,fun he => Set.disjoint_left.mp hd hx
      ((Set.mem_singleton_iff.mp he) ▸ hy)⟩
  · refine convexHull_mono (t := (A ∪ B) \ {x}) ?_ ha
    exact fun y hy => ⟨Or.inl hy,fun he => hx ((Set.mem_singleton_iff.mp he) ▸ hy)⟩

end Exercise330
