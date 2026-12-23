/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_6_13.Domain

/-! # Composition of cone barriers, Theorem 5.4.4, equation (5.4.27)

The graph can lie in a proper face. We first prove the full joint derivative
and parameter estimates on the strict graph. One strictly feasible point
then gives the theorem on the interior of the entire feasible set.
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

open scoped Gradient

/-- On the graph-admissible part of the interior no strict witness is required. -/
theorem coneCompositionBarrier_isSelfConcordantBarrierOnWith_on_graphAdmissibleInterior
    (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hc : IsBetaCompatibleWith Q K F β ξ)
    (_hclosed : IsClosed Q₂) (h₂ : Convex ℝ Q₂)
    (hF : IsSelfConcordantBarrierOnWith (interior Q) ν F)
    (hΦ : IsSelfConcordantBarrierOnWith (interior Q₂) μ Φ)
    (hr : ∀ ⦃s : Y⦄, s ∈ (K : Set Y) → ∀ ⦃p : Y × Z⦄, p ∈ Q₂ →
      ∀ t : ℝ, 0 ≤ t → p + t • (s, (0 : Z)) ∈ Q₂) :
    IsSelfConcordantBarrierOnWith
      (interior (coneCompositionFeasibleSet Q K ξ Q₂) ∩
        ((fun p : X × Z => (ξ p.1, p.2)) ⁻¹' interior Q₂))
      (μ + β ^ 3 * ν) (coneCompositionBarrier F Φ ξ β) := by
  have hrec (y : Y × Z) (hy : y ∈ interior Q₂) (s : Y) (hs : s ∈ K) :
      ConvexAnalysis.hessianLocalNorm Φ y (ConeCoordinates.insert Y Z s) ≤
      inner ℝ (-∇ Φ y) (ConeCoordinates.insert Y Z s) := by
    apply hΦ.hessianLocalNorm_le_neg_gradient_inner_of_recession_direction _ hy
    intro w hw t ht
    exact translate (fun z hz => hr hs hz t ht) hw
  have h := barrier (p := first X Z) (q := other X Y Z) hξ
    (IsBetaCompatibleWith.iff_canonical.mp hc)
    (IsSelfConcordantBarrierOnWith.iff_canonical.mp hF)
    (IsSelfConcordantBarrierOnWith.iff_canonical.mp hΦ)
    h₂ (ConeCoordinates.recession hr) hrec
  rw [graph_eq] at h
  rw [ConeCoordinates.strict_inter hξ, graph_eq]
  exact IsSelfConcordantBarrierOnWith.iff_canonical.mpr h

/-- The interior graph inclusion is sufficient for the full feasible-interior statement. -/
theorem coneCompositionBarrier_isSelfConcordantBarrierOnWith_onFeasibleInterior_of_graphInterior
    (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hc : IsBetaCompatibleWith Q K F β ξ)
    (hclosed : IsClosed Q₂) (h₂ : Convex ℝ Q₂)
    (hF : IsSelfConcordantBarrierOnWith (interior Q) ν F)
    (hΦ : IsSelfConcordantBarrierOnWith (interior Q₂) μ Φ)
    (hr : ∀ ⦃s : Y⦄, s ∈ (K : Set Y) → ∀ ⦃p : Y × Z⦄, p ∈ Q₂ →
      ∀ t : ℝ, 0 ≤ t → p + t • (s, (0 : Z)) ∈ Q₂)
    (hgraph : ∀ ⦃p : X × Z⦄, p ∈ interior (coneCompositionFeasibleSet Q K ξ Q₂) →
      (ξ p.1, p.2) ∈ interior Q₂) :
    IsSelfConcordantBarrierOnWith (interior (coneCompositionFeasibleSet Q K ξ Q₂))
      (μ + β ^ 3 * ν) (coneCompositionBarrier F Φ ξ β) := by
  have h := coneCompositionBarrier_isSelfConcordantBarrierOnWith_on_graphAdmissibleInterior
    hξ hc hclosed h₂ hF hΦ hr
  have hs : interior (coneCompositionFeasibleSet Q K ξ Q₂) ⊆
      (fun p : X × Z => (ξ p.1, p.2)) ⁻¹' interior Q₂ := fun _ hx => hgraph hx
  rw [inter_eq_left.mpr hs] at h
  exact h

/-- Theorem 5.4.4. One strict pair suffices. The directions for the differential
estimates include simultaneous changes of both variables. -/
theorem coneCompositionBarrier_isSelfConcordantBarrierOnWith
    (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hc : IsBetaCompatibleWith Q K F β ξ)
    (hclosed : IsClosed Q₂) (h₂ : Convex ℝ Q₂)
    (hF : IsSelfConcordantBarrierOnWith (interior Q) ν F)
    (hΦ : IsSelfConcordantBarrierOnWith (interior Q₂) μ Φ)
    (hr : ∀ ⦃s : Y⦄, s ∈ (K : Set Y) → ∀ ⦃p : Y × Z⦄, p ∈ Q₂ →
      ∀ t : ℝ, 0 ≤ t → p + t • (s, (0 : Z)) ∈ Q₂)
    (hstrict : ∃ x ∈ interior Q, ∃ z : Z, (ξ x, z) ∈ interior Q₂) :
    IsSelfConcordantBarrierOnWith (interior (coneCompositionFeasibleSet Q K ξ Q₂))
      (μ + β ^ 3 * ν) (coneCompositionBarrier F Φ ξ β) :=
  coneCompositionBarrier_isSelfConcordantBarrierOnWith_onFeasibleInterior_of_graphInterior
    hξ hc hclosed h₂ hF hΦ hr (ConeCoordinates.interior_image hξ h₂ hr hstrict)

alias coneCompositionBarrier_isSelfConcordantBarrierOnWith_onFeasibleInterior :=
  coneCompositionBarrier_isSelfConcordantBarrierOnWith
