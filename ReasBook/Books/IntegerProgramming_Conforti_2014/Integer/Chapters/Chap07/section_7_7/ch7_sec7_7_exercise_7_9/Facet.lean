/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_9.Extension

/-! Part (i) with real weights. The second sum is required only where
the least index of the complement exists. -/
open Exercise79
variable {n : ℕ} [NeZero n] (a : Fin n → ℝ) (b : ℝ)
  (ha : ∀ k, 0 < a k) (hb : ∀ k, a k ≤ b) (hd : Antitone a)
  (C : Finset (Fin n)) (hc : b < C.sum a ∧ ∀ k ∈ C, (C.erase k).sum a ≤ b)
  (i j : Fin n) (hi : i ∈ C) (hj : j ∈ C) (hne : i ≠ j)
  (hs : (((insert 0 C).erase i).erase j).sum a ≤ b)

include ha hb hd hc hi hj hne hs

/-- The two side conditions are imposed on their exact domains.
The first two listed elements need not be ordered by weight. -/
theorem exercise_7_9_extended_cover_inequality_facet_real
    (hout : ∀ ℓ ∉ extended_cover_real a C,
      (∀ k, k < ℓ → k ∈ extended_cover_real a C) → ((insert ℓ C).erase i).sum a ≤ b) :
    IsFacetOf (zero_one_knapsack_polytope a b) (extended_cover_face_real a b C) := by
  obtain ⟨w,B,r⟩ := RealKnapsack.represent a b ha ((ha i).le.trans (hb i))
  have hdesc : Antitone w := fun _ _ h => (order r _ _).mpr (hd h)
  have hmin := (r.minimal C).mpr hc
  have h₁ := (r.feasible _).mpr hs
  rw [← r.polytope,← face r]
  rw [← extension r C] at hout
  let D := Finset.univ \ extended_cover w C
  by_cases hD : D.Nonempty
  · let ℓ := D.min' hD
    have hl := (Finset.mem_sdiff.mp (D.min'_mem hD)).2
    have hleast : ∀ k, k < ℓ → k ∈ extended_cover w C := by
      intro k hk
      by_contra h
      exact hk.not_ge (D.min'_le k (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩))
    exact exercise_7_9_extended_cover_inequality_facet w B r.pos (r.bound hb) hdesc C hmin
      i j ℓ hi hj hne hl hleast h₁ ((r.feasible _).mpr (hout ℓ hl hleast))
  · have he : extended_cover w C = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro k
      by_contra h
      exact hD ⟨k,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩
    exact full_nat w B r.pos (r.bound hb) hdesc C hmin he hi hj hne h₁

/-- Literal form when the complement is nonempty. -/
theorem exercise_7_9_facet_real_of_first_outside (ℓ : Fin n)
    (hl : ℓ ∉ extended_cover_real a C)
    (hmin : ∀ k, k < ℓ → k ∈ extended_cover_real a C)
    (hs₂ : ((insert ℓ C).erase i).sum a ≤ b) :
    IsFacetOf (zero_one_knapsack_polytope a b) (extended_cover_face_real a b C) := by
  apply exercise_7_9_extended_cover_inequality_facet_real a b ha hb hd C hc i j hi hj hne hs
  intro k hk hfirst
  have he : k = ℓ := le_antisymm (le_of_not_gt fun h => hl (hfirst ℓ h))
    (le_of_not_gt fun h => hk (hmin k h))
  rwa [he]

/-- Boundary case with no index outside the extension. -/
theorem exercise_7_9_facet_real_of_full_extension
    (hE : extended_cover_real a C = Finset.univ) :
    IsFacetOf (zero_one_knapsack_polytope a b) (extended_cover_face_real a b C) := by
  apply exercise_7_9_extended_cover_inequality_facet_real a b ha hb hd C hc i j hi hj hne hs
  simp [hE]
