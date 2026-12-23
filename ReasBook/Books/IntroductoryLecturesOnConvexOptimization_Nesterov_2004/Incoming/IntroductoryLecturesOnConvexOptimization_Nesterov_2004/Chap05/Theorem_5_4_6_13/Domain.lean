/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_6_13.Product

/-! # The domain of the cone composition -/

noncomputable section

open Set
open scoped ConeCoordinates
open ConvexAnalysis.ConeGraph
open ConeCoordinates (first other fst_mem graph_eq)

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {Q : Set X} {K : ConvexCone ℝ Y} {ξ : X → Y} {Q₂ : Set (Y × Z)}

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem coneCompositionFeasibleSet_eq_graphConstraintSet (hz : (0 : Y) ∈ K)
    (hr : ∀ ⦃s : Y⦄, s ∈ (K : Set Y) → ∀ ⦃p : Y × Z⦄, p ∈ Q₂ →
      ∀ t : ℝ, 0 ≤ t → p + t • (s, (0 : Z)) ∈ Q₂) :
    coneCompositionFeasibleSet Q K ξ Q₂ =
    {p : X × Z | p.1 ∈ Q ∧ (ξ p.1, p.2) ∈ Q₂} := by
  ext p
  constructor
  · rintro ⟨y, hq, hs, hy⟩
    refine ⟨hq, ?_⟩
    simpa [Prod.mk_add_mk, add_comm y] using hr hs hy 1 (by norm_num)
  · rintro ⟨h₁,h₂⟩
    exact ⟨ξ p.1, h₁, by rw [sub_self]; exact hz, h₂⟩

namespace ConeCoordinates

/-- Every strictly feasible graph point is an interior feasible point. -/
theorem strict_subset (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ) :
    ((first X Z ⁻¹' interior Q) ∩
      (graph (first X Z) (insert Y Z) (other X Y Z) ξ ⁻¹' interior Q₂)) ⊆
      interior (coneCompositionFeasibleSet Q K ξ Q₂) := by
  apply interior_maximal _ (ConvexAnalysis.ConeGraph.isOpen hξ)
  rw [graph_eq]
  rintro p ⟨hx,hy⟩
  have hxp : p.1 ∈ interior Q := hx
  exact ⟨ξ p.1, interior_subset hxp, by rw [sub_self]; exact hξ.zero_mem_of_interior hxp,
    interior_subset hy⟩

theorem strict_inter (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ) :
    interior (coneCompositionFeasibleSet Q K ξ Q₂) ∩
      ((fun p : X × Z => (ξ p.1, p.2)) ⁻¹' interior Q₂) =
    ((first X Z ⁻¹' interior Q) ∩
      (graph (first X Z) (insert Y Z) (other X Y Z) ξ ⁻¹' interior Q₂)) := by
  apply Subset.antisymm
  · rw [graph_eq]
    exact fun _ h => ⟨fst_mem h.1, h.2⟩
  · intro x h
    refine ⟨strict_subset hξ h, ?_⟩
    rw [graph_eq] at h
    exact h.2

theorem recession (hr : ∀ ⦃s : Y⦄, s ∈ (K : Set Y) → ∀ ⦃p : Y × Z⦄, p ∈ Q₂ →
      ∀ t : ℝ, 0 ≤ t → p + t • (s, (0 : Z)) ∈ Q₂) :
    ∀ s ∈ K, ∀ y ∈ Q₂, y + insert Y Z s ∈ Q₂ := by
  intro s hs y hy
  change y + (s, (0 : Z)) ∈ Q₂
  simpa using hr hs hy 1 (by norm_num)

/-- One strict witness rules out a graph lying entirely on a proper face. -/
theorem interior_image (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (h₂ : Convex ℝ Q₂) (hr : ∀ ⦃s : Y⦄, s ∈ (K : Set Y) → ∀ ⦃p : Y × Z⦄, p ∈ Q₂ →
      ∀ t : ℝ, 0 ≤ t → p + t • (s, (0 : Z)) ∈ Q₂)
    (hstrict : ∃ x ∈ interior Q, ∃ z : Z, (ξ x, z) ∈ interior Q₂) :
    ∀ ⦃p : X × Z⦄, p ∈ interior (coneCompositionFeasibleSet Q K ξ Q₂) →
       (ξ p.1, p.2) ∈ interior Q₂ := by
  obtain ⟨u,hu,z,hz⟩ := hstrict
  let D := interior (coneCompositionFeasibleSet Q K ξ Q₂)
  have hp : MapsTo (first X Z) D (interior Q) := fun _ h => fst_mem h
  have hg : MapsTo (graph (first X Z) (insert Y Z) (other X Y Z) ξ) D Q₂ := by
    rw [graph_eq]
    intro p h
    have he := interior_subset h
    rw [coneCompositionFeasibleSet_eq_graphConstraintSet (hξ.zero_mem_of_interior hu) hr] at he
    exact he.2
  have hs : ∃ p : X × Z, first X Z p ∈ interior Q ∧
      graph (first X Z) (insert Y Z) (other X Y Z) ξ p ∈ interior Q₂ :=
    ⟨(u,z), hu, by rw [graph_eq]; exact hz⟩
  have hi := mapsTo_interior hξ h₂ (recession hr) isOpen_interior hp hg hs
  rw [graph_eq] at hi
  exact hi

end ConeCoordinates
