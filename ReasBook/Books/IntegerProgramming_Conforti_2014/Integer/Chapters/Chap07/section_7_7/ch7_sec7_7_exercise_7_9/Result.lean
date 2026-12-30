/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_9.Chvatal
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_5_2.ch3_sec3_5_2_corollary_3_14
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_9.ch3_sec3_9_theorem_3_27

/-! Package part (i) also in the maximal-proper-face convention of
Proposition 7.1, including validity for the indicated orientation. -/
variable {n : ℕ}

lemma Exercise79.hull_polyhedral (a : Fin n → ℝ) (b : ℝ) :
    is_polyhedron (zero_one_knapsack_polytope a b) := by
  apply ((polytope_iff_bounded_polyhedron _).mp ?_).1
  refine ⟨zero_one_knapsack_set a b,?_,rfl⟩
  refine (Set.finite_range (cover_indicator (n:=n))).subset ?_
  intro x hx
  have h := ((mem_zero_one_knapsack_set_iff _ _ _).mp hx).1
  refine ⟨Finset.univ.filter fun i => x i = 1,?_⟩
  funext i
  rcases h i with he|he <;> simp [cover_indicator,he]

lemma Exercise79.maximal {P F : Set (Fin n → ℝ)}
    (hp : is_polyhedron P) (hf : IsFacetOf P F) : is_facet P F := by
  obtain ⟨m,A,b,rfl⟩ := hp
  exact isFacet_of_nonempty_finrank_direction_affineSpan_add_one_eq A b F
    hf.2.1 hf.1 hf.2.2

/-- Exercise 7.9(i) for real weights, using the Chapter 3 definition
of a facet-defining inequality. The last condition is vacuous for E(C)=N. -/
theorem exercise_7_9_facet_defining_inequality_real [NeZero n]
    (a : Fin n → ℝ) (b : ℝ) (ha : ∀ k, 0 < a k) (hb : ∀ k, a k ≤ b)
    (hd : Antitone a) (C : Finset (Fin n))
    (hc : b < C.sum a ∧ ∀ k ∈ C, (C.erase k).sum a ≤ b)
    (i j : Fin n) (hi : i ∈ C) (hj : j ∈ C) (hne : i ≠ j)
    (hs : (((insert 0 C).erase i).erase j).sum a ≤ b)
    (hout : ∀ ℓ ∉ extended_cover_real a C,
      (∀ k, k < ℓ → k ∈ extended_cover_real a C) → ((insert ℓ C).erase i).sum a ≤ b) :
    facet_defining_inequality (zero_one_knapsack_polytope a b)
      (cover_indicator (extended_cover_real a C)) (cover_inequality_rhs C) :=
  ⟨exercise_7_9_extended_cover_inequality_valid_real a b C ha ((ha i).le.trans (hb i)) hc,
    Exercise79.maximal (Exercise79.hull_polyhedral a b)
      (exercise_7_9_extended_cover_inequality_facet_real a b ha hb hd C hc i j hi hj hne hs hout)⟩
