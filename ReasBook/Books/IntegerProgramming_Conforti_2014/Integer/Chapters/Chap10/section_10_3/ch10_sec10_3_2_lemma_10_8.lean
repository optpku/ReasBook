/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap05.section_5_4.ch5_sec5_4_definition_5_4_extra_1
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap10.section_10_3.ch10_sec10_3_3_theorem_10_10

/- Lemma 10.8 rewrites the full-coordinate intersection `⋂_{j = 1}^n P_j` through the Chapter 5
owner theorem `lift_project_closure_univ_eq_iInter_coordinate_lift_project_hull`, so this file
recalls that canonical bridge instead of duplicating a parallel local theorem. -/
recall lift_project_closure_univ_eq_iInter_coordinate_lift_project_hull

section Lemma108

variable {n : ℕ}

/-- Lemma 10.8 (1). If the semidefinite relaxation `N` is contained in each coordinate
lift-and-project set `P_j`, then `N ⊆ ⋂_{j = 1}^n P_j`. -/
theorem semidefinite_relaxation_subset_iInter_coordinate_lift_project_hull
    (P N : Set (Fin n → ℝ))
    (hN : ∀ j : Fin n, N ⊆ coordinate_lift_project_hull P j) :
    N ⊆ ⋂ j : Fin n, coordinate_lift_project_hull P j := by
  exact Set.subset_iInter hN

/-- If one chosen coordinate lift-and-project set `P_j` is contained in `P`, then the full
intersection `⋂_{j = 1}^n P_j` is contained in `P`. -/
theorem iInter_coordinate_lift_project_hull_subset_of_coordinate
    (P : Set (Fin n → ℝ))
    (j : Fin n)
    (hPj : coordinate_lift_project_hull P j ⊆ P) :
    (⋂ k : Fin n, coordinate_lift_project_hull P k) ⊆ P := by
  exact Set.Subset.trans
    (Set.iInter_subset (fun k : Fin n ↦ coordinate_lift_project_hull P k) j) hPj

/-- Lemma 10.8 (2). If `n > 0` and every coordinate lift-and-project set `P_j` is contained in
`P`, then `⋂_{j = 1}^n P_j ⊆ P`. -/
theorem iInter_coordinate_lift_project_hull_subset
    (P : Set (Fin n → ℝ))
    (hn : 0 < n)
    (hP : ∀ j : Fin n, coordinate_lift_project_hull P j ⊆ P) :
    (⋂ j : Fin n, coordinate_lift_project_hull P j) ⊆ P := by
  exact iInter_coordinate_lift_project_hull_subset_of_coordinate P ⟨0, hn⟩ (hP ⟨0, hn⟩)

end Lemma108

namespace MixedLovaszSchrijver
open scoped Matrix
variable {n d m : ℕ}

/-- Project the two linearized systems, identifying the diagonal with x_k. -/
def projected (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (k : Fin d) :
    Set (Fin d → ℝ) :=
  {x | ∃ y, y k = x k ∧ A *ᵥ y ≤ x k • b ∧ A *ᵥ (x-y) ≤ (1-x k) • b}

theorem projected_subset (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (k : Fin d) :
    projected A b k ⊆ polyhedron_le_set A b := by
  rintro x ⟨_, _, h₁, h₀⟩
  have hs := add_le_add h₁ h₀
  rw [← Matrix.mulVec_add, add_sub_cancel, ← add_smul, add_sub_cancel, one_smul] at hs
  exact hs

/-- Lemma 10.8 for a nonempty binary index set. -/
theorem mixed_projection_chain (h : n ≤ d) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (hb : polyhedron_le_set A b ⊆ prefix_unit_box h) :
    step h (polyhedron_le_set A b) ⊆ ⋂ j : Fin n, projected A b (Fin.castLE h j) ∧
    (⋂ j : Fin n, projected A b (Fin.castLE h j)) ⊆ polyhedron_le_set A b := by
  constructor
  · intro x hx
    obtain ⟨Y,_,hy⟩ := (mem_step_iff_products h hn A b hb x).mp hx
    exact Set.mem_iInter.mpr fun j => ⟨Y j,hy j⟩
  · exact (Set.iInter_subset _ (⟨0,hn⟩ : Fin n)).trans (projected_subset A b _)

end MixedLovaszSchrijver

namespace MixedLovaszSchrijver

/-- The first inclusion is unconditional in the number of binary variables.
The second has exactly one exceptional case, a proper region with no binary variables. -/
theorem mixed_projection_exact {n d m : ℕ} (h : n ≤ d)
    (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (hb : polyhedron_le_set A b ⊆ prefix_unit_box h) :
    step h (polyhedron_le_set A b) ⊆ ⋂ j : Fin n, projected A b (Fin.castLE h j) ∧
    ((⋂ j : Fin n, projected A b (Fin.castLE h j)) ⊆ polyhedron_le_set A b ↔
      0 < n ∨ polyhedron_le_set A b = Set.univ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨h₁,h₂⟩ := mixed_projection_chain h hn A b hb
    exact ⟨h₁,fun _ => Or.inl hn,fun _ => h₂⟩

/-- With only a continuous variable, x = 1 belongs to the empty intersection
but violates the original nonempty half-space x ≤ 0. -/
theorem empty_projection_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := 0
    (polyhedron_le_set A b).Nonempty ∧
    (1 : Fin 1 → ℝ) ∈ (⋂ j : Fin 0, projected A b (Fin.castLE (by decide) j)) ∧
    (1 : Fin 1 → ℝ) ∉ polyhedron_le_set A b := by
  intro A b
  refine ⟨⟨0, ?_⟩, by simp, ?_⟩
  · simp [mem_polyhedron_le_set_iff,b]
  · rw [mem_polyhedron_le_set_iff]
    intro h
    exact one_pos.not_ge (show (1 : ℝ) ≤ 0 by simpa [A,b] using h 0)

end MixedLovaszSchrijver
