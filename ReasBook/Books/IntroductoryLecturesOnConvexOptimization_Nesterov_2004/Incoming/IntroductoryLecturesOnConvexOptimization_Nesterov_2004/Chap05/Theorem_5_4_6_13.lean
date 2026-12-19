/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_6_13.Boundary

/-! # Theorem 5.4.4. Cone composition

See `coneCompositionBarrier_isSelfConcordantBarrierOnWith` for the joint
self-concordance and parameter conclusion, and
`coneCompositionBarrier_isSelfConcordantBarrierOnWith_on_graphAdmissibleInterior`
for the version without a strict witness. Here the same formula also gives
the Chapter 1 boundary-growth barrier, assuming the input barriers have
closed extensions and the feasible set is closed.
-/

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
  [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
  {F : X → ℝ} {Φ : Y × Z → ℝ} {β μ ν : NNReal}

/-- The exact ambient expression (5.4.27) is a barrier on the whole feasible
interior. Closedness of the feasible set follows, for example, from
`ConeCoordinates.closed` when `ξ` is continuous up to the boundary. -/
theorem coneCompositionBarrier_sourceBarrierOnFeasibleInterior
    (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hc : IsBetaCompatibleWith Q K F β ξ)
    (hclosed : IsClosed Q₂) (h₂ : Convex ℝ Q₂)
    (hF : IsSelfConcordantBarrierOnWith (interior Q) ν F)
    (hΦ : IsSelfConcordantBarrierOnWith (interior Q₂) μ Φ)
    (hr : ∀ ⦃s : Y⦄, s ∈ (K : Set Y) → ∀ ⦃p : Y × Z⦄, p ∈ Q₂ →
      ∀ t : ℝ, 0 ≤ t → p + t • (s, (0 : Z)) ∈ Q₂)
    (hstrict : ∃ x ∈ interior Q, ∃ z : Z, (ξ x, z) ∈ interior Q₂)
    (hfeas : IsClosed (coneCompositionFeasibleSet Q K ξ Q₂))
    (hf : ClosedConvexFunction (fenchelPrimalExtension (interior Q) F))
    (hφ : ClosedConvexFunction (fenchelPrimalExtension (interior Q₂) Φ)) :
    IsSelfConcordantBarrierOnWith (interior (coneCompositionFeasibleSet Q K ξ Q₂))
      (μ + β ^ 3 * ν) (coneCompositionBarrier F Φ ξ β) ∧
    ClosedConvexFunction (fenchelPrimalExtension (interior (coneCompositionFeasibleSet Q K ξ Q₂))
      (coneCompositionBarrier F Φ ξ β)) ∧
    ∃ G : C(interior (coneCompositionFeasibleSet Q K ξ Q₂), ℝ),
      (∀ x, G x = coneCompositionBarrier F Φ ξ β x) ∧
      IsBarrierFunctionOn (coneCompositionFeasibleSet Q K ξ Q₂) G := by
  let D := coneCompositionFeasibleSet Q K ξ Q₂
  have hs := coneCompositionBarrier_isSelfConcordantBarrierOnWith
    hξ hc hclosed h₂ hF hΦ hr hstrict
  have hcont := hs.toIsStandardSelfConcordantOn.contDiffOn.continuousOn
  have hg := @ConeCoordinates.growth X Y Z _ _ _ _ _ _ Q K ξ Q₂ _ _ _ F Φ β μ ν
    hξ hc h₂ hF hΦ hr hstrict hf hφ
  letI : Fact (IsClosed (coneCompositionFeasibleSet Q K ξ Q₂)) := ⟨hfeas⟩
  refine ⟨hs, ?_, ⟨_, hcont.restrict⟩, fun _ => rfl, ⟨?_, ?_⟩⟩
  · refine hs.toIsStandardSelfConcordantOn.convexOn.closed_extension_of_boundary_growth hcont ?_
    intro x z hz ht
    have hz' : z ∉ interior D := fun h => hz.2 (by rw [interior_interior]; exact h)
    exact hg (fun n => (x n).2) ht hz'
  · obtain ⟨x,hx,z,hz⟩ := hstrict
    refine ⟨(x,z), ConeCoordinates.strict_subset hξ ?_⟩
    rw [graph_eq]
    exact ⟨hx,hz⟩
  · intro x z ht hz
    exact hg (fun n => (x n).2) ht hz.2
