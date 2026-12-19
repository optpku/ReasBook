/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_6_13.Interior
import ReasLib.Analysis.Convex.ConeCompositionBarrier.Boundary

/-! # Boundary growth in the cone composition theorem -/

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

open Filter Topology
open scoped Gradient

namespace ConeCoordinates

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z] in
/-- Closedness follows from continuity up to the boundary of the input set. -/
theorem closed (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ) (hcl : IsClosed Q₂)
    (hc : ContinuousOn ξ Q) (hz : (0 : Y) ∈ K)
    (hr : ∀ ⦃s : Y⦄, s ∈ (K : Set Y) → ∀ ⦃p : Y × Z⦄, p ∈ Q₂ →
      ∀ t : ℝ, 0 ≤ t → p + t • (s, (0 : Z)) ∈ Q₂) :
    IsClosed (coneCompositionFeasibleSet Q K ξ Q₂) := by
  rw [coneCompositionFeasibleSet_eq_graphConstraintSet hz hr]
  have h : ContinuousOn (fun p : X × Z => (ξ p.1,p.2))
      ((Prod.fst : X × Z → X) ⁻¹' Q) :=
    (hc.comp continuous_fst.continuousOn (mapsTo_preimage _ _)).prodMk continuous_snd.continuousOn
  exact h.preimage_isClosed_of_isClosed (hξ.isClosed_domain.preimage continuous_fst) hcl

/-- At a finite boundary point either the inner barrier diverges and the outer
term is bounded below by an affine support, or the outer barrier diverges and the
inner barrier has a finite limit. -/
theorem growth
    (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hc : IsBetaCompatibleWith Q K F β ξ)
    (h₂ : Convex ℝ Q₂)
    (hF : IsSelfConcordantBarrierOnWith (interior Q) ν F)
    (hΦ : IsSelfConcordantBarrierOnWith (interior Q₂) μ Φ)
    (hr : ∀ ⦃s : Y⦄, s ∈ (K : Set Y) → ∀ ⦃p : Y × Z⦄, p ∈ Q₂ →
      ∀ t : ℝ, 0 ≤ t → p + t • (s, (0 : Z)) ∈ Q₂)
    (hstrict : ∃ x ∈ interior Q, ∃ z : Z, (ξ x, z) ∈ interior Q₂)
    (hf : ClosedConvexFunction (fenchelPrimalExtension (interior Q) F))
    (hφ : ClosedConvexFunction (fenchelPrimalExtension (interior Q₂) Φ))
    {x : ℕ → X × Z} {z : X × Z}
    (hx : ∀ n, x n ∈ interior (coneCompositionFeasibleSet Q K ξ Q₂))
    (ht : Tendsto x atTop (𝓝 z))
    (hz : z ∉ interior (coneCompositionFeasibleSet Q K ξ Q₂)) :
    Tendsto (fun n => coneCompositionBarrier F Φ ξ β (x n)) atTop atTop := by
  let D := interior (coneCompositionFeasibleSet Q K ξ Q₂)
  let g := graph (first X Z) (insert Y Z) (other X Y Z) ξ
  have he : D = ((first X Z ⁻¹' interior Q) ∩ (g ⁻¹' interior Q₂)) := by
    change D = ((first X Z ⁻¹' interior Q) ∩
      (graph (first X Z) (insert Y Z) (other X Y Z) ξ ⁻¹' interior Q₂))
    rw [← strict_inter hξ]
    exact (inter_eq_left.mpr (fun _ h => interior_image hξ h₂ hr hstrict h)).symm
  have hg : ContDiffOn ℝ 3 g (first X Z ⁻¹' interior Q) := smooth hξ
  have hrec (y : Y × Z) (hy : y ∈ interior Q₂) (s : Y) (hs : s ∈ K) :
      inner ℝ (∇ Φ y) (insert Y Z s) ≤ 0 := by
    apply hΦ.inner_gradient_nonpos_of_recession_direction _ hy
    intro w hw t ht
    exact translate (fun a ha => hr hs ha t ht) hw
  have hcv : ConvexOn ℝ D (Φ ∘ g) := by
    rw [he]
    exact convexOn_outer hξ (IsSelfConcordantBarrierOnWith.iff_canonical.mp hΦ)
      h₂ (recession hr) hrec
  have hd : ∀ a ∈ D, DifferentiableAt ℝ (Φ ∘ g) a := by
    intro a ha
    rw [he] at ha
    exact ((hΦ.toIsStandardSelfConcordantOn.contDiffOn.contDiffAt
      (isOpen_interior.mem_nhds (show g a ∈ interior Q₂ from ha.2))).differentiableAt
        (by norm_num)).comp a
      ((hg.contDiffAt ((isOpen_interior.preimage (first X Z).continuous).mem_nhds ha.1)
        ).differentiableAt (by norm_num))
  have hb : 0 < (β : ℝ) := lt_of_lt_of_le zero_lt_one hc.one_le_parameter
  have h := ConvexAnalysis.tendsto_atTop_composite_barrier isOpen_interior isOpen_interior
    he hf hφ (by positivity : 0 < (β : ℝ)^3)
    hF.toIsStandardSelfConcordantOn.contDiffOn.continuousOn hg.continuousOn hcv hd
    (Eventually.of_forall hx) ht hz
  unfold g at h
  rw [graph_eq] at h
  exact h

end ConeCoordinates
