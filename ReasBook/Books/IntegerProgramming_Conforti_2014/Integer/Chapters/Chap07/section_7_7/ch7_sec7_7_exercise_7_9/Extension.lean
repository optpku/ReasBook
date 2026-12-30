/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_9

/-! Exercise 7.9. The extension depends on weak weight comparisons,
including ties. The representation from Proposition 7.1 preserves
these comparisons as well as every binary feasibility test. -/
open scoped Matrix
noncomputable section
variable {n : ℕ}

def extended_cover_real (a : Fin n → ℝ) (C : Finset (Fin n)) :=
  C ∪ Finset.univ.filter fun k => k ∉ C ∧ ∀ j ∈ C, a j ≤ a k

lemma mem_extended_cover_real_iff (a : Fin n → ℝ) (C : Finset (Fin n)) (k : Fin n) :
    k ∈ extended_cover_real a C ↔ k ∈ C ∨ (k ∉ C ∧ ∀ j ∈ C, a j ≤ a k) := by
  simp [extended_cover_real]

abbrev extended_cover_face_real (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n)) :=
  face_set (zero_one_knapsack_polytope a b) (cover_indicator (extended_cover_real a C))
    (cover_inequality_rhs C)

namespace Exercise79
variable {a : Fin n → ℝ} {b : ℝ} {w : Fin n → ℕ} {B : ℕ}

lemma order (r : RealKnapsack.Representation a b w B) (i j : Fin n) :
    w i ≤ w j ↔ a i ≤ a j := by
  simpa using r.compare j {i}

lemma extension (r : RealKnapsack.Representation a b w B) (C : Finset (Fin n)) :
    extended_cover w C = extended_cover_real a C := by
  ext i
  simp only [mem_extended_cover_iff,mem_extended_cover_real_iff,order r]

lemma face (r : RealKnapsack.Representation a b w B) (C : Finset (Fin n)) :
    extended_cover_face w B C = extended_cover_face_real a b C := by
  unfold extended_cover_face extended_cover_face_real
  rw [r.polytope,extension r]

/-- When the extension exhausts the index set, no outside directions are
needed. The first side condition supplies all the anchored differences. -/
theorem full_nat [NeZero n] (w : Fin n → ℕ) (B : ℕ)
    (hp : ∀ i, 0 < w i) (hb : ∀ i, w i ≤ B) (hd : Antitone w)
    (C : Finset (Fin n)) (hc : IsMinimalKnapsackCover w B C)
    (hE : extended_cover w C = Finset.univ)
    {i j : Fin n} (hi : i ∈ C) (hj : j ∈ C) (hne : i ≠ j)
    (hs : (((insert 0 C).erase i).erase j).sum w ≤ B) :
    IsFacetOf (zero_one_knapsack_polytope (fun k => (w k : ℝ)) B)
      (extended_cover_face w B C) := by
  let E := extended_cover w C
  let F := extended_cover_face w B C
  let L := (dotProductStrongDual (cover_indicator E)).toLinearMap
  have h0 := exercise79_omitPoint_mem_extendedCoverFace w B C hc hi
  have hval := exercise79_extendedCover_validOnKnapsackPolytope w B hp hb hd C hc
  refine ⟨⟨_,h0⟩,isExposed_face_set_of_valid_inequality hval,?_⟩
  have hiE : i ∈ E := (mem_extended_cover_iff _ _ _).mpr (Or.inl hi)
  have heq : (affineSpan ℝ F).direction = LinearMap.ker L := by
    apply le_antisymm
    · exact exercise79_faceDirection_le_dotProduct_ker h0 fun x hx =>
        ((mem_extended_cover_face_iff w B C x).mp hx).2
    · intro x hx
      have hsum : E.sum x = 0 := by
        rw [← coverIndicator_dot_eq_sum]
        simpa [L,dotProductStrongDual_apply] using LinearMap.mem_ker.mp hx
      have hdiff : Finset.univ \ E = ∅ := by rw [show E = Finset.univ from hE]; simp
      have he := sumZeroOnFinsetDecompose E hiE x hsum
      rw [hdiff,Finset.sum_empty,add_zero] at he
      rw [he]
      refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
      obtain ⟨hki,hkE⟩ := Finset.mem_erase.mp hk
      by_cases hkC : k ∈ C
      · exact exercise79_coverDirection_mem w B C hc hi hkC hki
      · exact exercise79_extensionDirection_mem w B hd C hc hi hj hne hkE hkC hs
  have hL : L ≠ 0 := by
    have h1 : L (Pi.single i (1 : ℝ)) = 1 := by
      simp only [L,ContinuousLinearMap.coe_coe,dotProductStrongDual_apply]
      rw [coverIndicator_dot_eq_sum]
      simp [hiE]
    intro he
    simp [he] at h1
  rw [heq,exercise79_finrankKerEqCardSubOne hL,exercise79_knapsackPolytope_finrank w B hb]
  omega

end Exercise79
end
