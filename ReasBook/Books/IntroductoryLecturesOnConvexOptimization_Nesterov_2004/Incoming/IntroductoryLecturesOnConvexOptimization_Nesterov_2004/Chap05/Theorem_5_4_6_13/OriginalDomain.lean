/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_10_18
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_7
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_6_13.Interior

/-! # Graph and domain statements in the original product spaces -/

noncomputable section

namespace ConeComposition.Original

open Set Topology

universe u v w

variable {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]

variable {Q : Set E₁} {Q₂ : Set (E₂ × E₃)} {K : ConvexCone ℝ E₂}
  {F : E₁ → ℝ} {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂}
  {β μ ν : NNReal}

section ProductAmbient

variable [InnerProductSpace ℝ (E₁ × E₃)] [CompleteSpace (E₁ × E₃)]
variable [InnerProductSpace ℝ (E₂ × E₃)] [CompleteSpace (E₂ × E₃)]

omit [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [InnerProductSpace ℝ (E₁ × E₃)] [CompleteSpace (E₁ × E₃)]
  [InnerProductSpace ℝ (E₂ × E₃)] [CompleteSpace (E₂ × E₃)] in
theorem graph_point_mem_of_mem_coneCompositionFeasibleSet
    (hK_recession :
      ∀ ⦃s : E₂⦄ (_hs : s ∈ (K : Set E₂)) ⦃p : E₂ × E₃⦄
        (_hp : p ∈ Q₂) (τ : ℝ) (_hτ : 0 ≤ τ),
          p + τ • (s, (0 : E₃)) ∈ Q₂)
    {p : E₁ × E₃}
    (hp : p ∈ coneCompositionFeasibleSet Q K ξ Q₂) :
    p.1 ∈ Q ∧ (ξ p.1, p.2) ∈ Q₂ := by
  obtain ⟨y, hq, hs, hy⟩ := hp
  refine ⟨hq, ?_⟩
  simpa [Prod.mk_add_mk, add_comm y] using hK_recession hs hy 1 (by norm_num)

omit [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [InnerProductSpace ℝ (E₁ × E₃)] [CompleteSpace (E₁ × E₃)]
  [InnerProductSpace ℝ (E₂ × E₃)] [CompleteSpace (E₂ × E₃)] in
theorem mem_coneCompositionFeasibleSet_iff_graph_point
    (hK_recession :
      ∀ ⦃s : E₂⦄ (_hs : s ∈ (K : Set E₂)) ⦃p : E₂ × E₃⦄
        (_hp : p ∈ Q₂) (τ : ℝ) (_hτ : 0 ≤ τ),
          p + τ • (s, (0 : E₃)) ∈ Q₂)
    {p : E₁ × E₃} :
    p ∈ coneCompositionFeasibleSet Q K ξ Q₂ → p.1 ∈ Q ∧ (ξ p.1, p.2) ∈ Q₂ := graph_point_mem_of_mem_coneCompositionFeasibleSet hK_recession

omit [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [InnerProductSpace ℝ (E₁ × E₃)] [CompleteSpace (E₁ × E₃)]
  [InnerProductSpace ℝ (E₂ × E₃)] [CompleteSpace (E₂ × E₃)] in
theorem coneCompositionFeasibleSet_eq_graphConstraintSet
    (hK_zero : (0 : E₂) ∈ (K : Set E₂))
    (hK_recession :
      ∀ ⦃s : E₂⦄ (_ : s ∈ (K : Set E₂)) ⦃p : E₂ × E₃⦄
        (_ : p ∈ Q₂) (τ : ℝ) (_ : 0 ≤ τ),
          p + τ • (s, (0 : E₃)) ∈ Q₂) :
    coneCompositionFeasibleSet Q K ξ Q₂ =
      {q : E₁ × E₃ | q.1 ∈ Q ∧ (ξ q.1, q.2) ∈ Q₂} := by
  ext p
  constructor
  · exact mem_coneCompositionFeasibleSet_iff_graph_point hK_recession
  · rintro ⟨h₁,h₂⟩
    exact ⟨ξ p.1, h₁, by rw [sub_self]; exact hK_zero, h₂⟩

omit [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [InnerProductSpace ℝ (E₁ × E₃)] [CompleteSpace (E₁ × E₃)]
  [InnerProductSpace ℝ (E₂ × E₃)] [CompleteSpace (E₂ × E₃)] in
theorem fst_mem_interior_of_mem_interior_coneCompositionFeasibleSet
    (hK_recession :
      ∀ ⦃s : E₂⦄ (_hs : s ∈ (K : Set E₂)) ⦃p : E₂ × E₃⦄
        (_hp : p ∈ Q₂) (τ : ℝ) (_hτ : 0 ≤ τ),
          p + τ • (s, (0 : E₃)) ∈ Q₂)
    {p : E₁ × E₃}
    (hp : p ∈ interior (coneCompositionFeasibleSet Q K ξ Q₂)) :
    p.1 ∈ interior Q := by
  change p ∈ (Prod.fst : E₁ × E₃ → E₁) ⁻¹' interior Q
  rw [isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst]
  exact interior_mono (fun _ h =>
    (graph_point_mem_of_mem_coneCompositionFeasibleSet hK_recession h).1) hp

omit [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [InnerProductSpace ℝ (E₁ × E₃)] [CompleteSpace (E₁ × E₃)]
  [InnerProductSpace ℝ (E₂ × E₃)] [CompleteSpace (E₂ × E₃)] in
theorem graph_point_mem_of_mem_interior_coneCompositionFeasibleSet
    (hK_recession :
      ∀ ⦃s : E₂⦄ (_hs : s ∈ (K : Set E₂)) ⦃p : E₂ × E₃⦄
        (_hp : p ∈ Q₂) (τ : ℝ) (_hτ : 0 ≤ τ),
          p + τ • (s, (0 : E₃)) ∈ Q₂)
    {p : E₁ × E₃}
    (hp : p ∈ interior (coneCompositionFeasibleSet Q K ξ Q₂)) :
    p.1 ∈ interior Q ∧ (ξ p.1, p.2) ∈ Q₂ := by
  exact ⟨fst_mem_interior_of_mem_interior_coneCompositionFeasibleSet hK_recession hp,
    (graph_point_mem_of_mem_coneCompositionFeasibleSet hK_recession (interior_subset hp)).2⟩

omit [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [InnerProductSpace ℝ (E₁ × E₃)] [CompleteSpace (E₁ × E₃)]
  [InnerProductSpace ℝ (E₂ × E₃)] [CompleteSpace (E₂ × E₃)] in
theorem mem_interior_graph_preimage_of_mem_interior_coneCompositionFeasibleSet
    (hK_recession :
      ∀ ⦃s : E₂⦄ (_hs : s ∈ (K : Set E₂)) ⦃p : E₂ × E₃⦄
        (_hp : p ∈ Q₂) (τ : ℝ) (_hτ : 0 ≤ τ),
          p + τ • (s, (0 : E₃)) ∈ Q₂)
    {p : E₁ × E₃}
    (hp : p ∈ interior (coneCompositionFeasibleSet Q K ξ Q₂)) :
    p ∈ interior ((fun q : E₁ × E₃ ↦ (ξ q.1, q.2)) ⁻¹' Q₂) := by
  exact interior_mono (fun _ h =>
    (graph_point_mem_of_mem_coneCompositionFeasibleSet hK_recession h).2) hp

omit [InnerProductSpace ℝ (E₂ × E₃)] [CompleteSpace (E₂ × E₃)] in
theorem recessionDirection_add_smul_mem_interior
    {q : E₂ × E₃}
    (_hQ₂_convex : Convex ℝ Q₂)
    (hrecession : ∀ ⦃p : E₂ × E₃⦄, p ∈ Q₂ → ∀ τ : ℝ, 0 ≤ τ → p + τ • q ∈ Q₂)
    {p : E₂ × E₃} (hp : p ∈ interior Q₂) {τ : ℝ} (hτ : 0 ≤ τ) :
    p + τ • q ∈ interior Q₂ := by
  exact ConvexAnalysis.ConeGraph.translate (fun _ hz => hrecession hz τ hτ) hp

omit [CompleteSpace E₁] in
theorem negVectorSecondDirectionalDerivative_mem_of_mem_interior
    (hξ_concave : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    {x : E₁} (hx : x ∈ interior Q) (h : E₁) :
    -vectorSecondDirectionalDerivative ξ x h ∈ K := by
  exact hξ_concave.neg_iteratedFDeriv_two_mem hx h

omit [CompleteSpace E₁] [InnerProductSpace ℝ (E₁ × E₃)] [CompleteSpace (E₁ × E₃)]
  [InnerProductSpace ℝ (E₂ × E₃)] [CompleteSpace (E₂ × E₃)] in
theorem negLiftedDirectionDerivative_recessionOnQ₂
    (hξ_concave : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hK_recession :
      ∀ ⦃s : E₂⦄ (_hs : s ∈ (K : Set E₂)) ⦃p : E₂ × E₃⦄
        (_hp : p ∈ Q₂) (τ : ℝ) (_hτ : 0 ≤ τ),
          p + τ • (s, (0 : E₃)) ∈ Q₂)
    {x : E₁} (hx : x ∈ interior Q) (h : E₁) :
    ∀ ⦃p : E₂ × E₃⦄, p ∈ Q₂ → ∀ τ : ℝ, 0 ≤ τ →
      p + τ • (-compositionSecondLiftedDirectionDerivative ξ x h) ∈ Q₂ := by
  intro p hp τ hτ
  have hn := negVectorSecondDirectionalDerivative_mem_of_mem_interior hξ_concave hx h
  simpa [compositionSecondLiftedDirectionDerivative, Prod.neg_mk] using hK_recession hn hp τ hτ

omit [CompleteSpace E₁] [InnerProductSpace ℝ (E₁ × E₃)] [CompleteSpace (E₁ × E₃)]
  [InnerProductSpace ℝ (E₂ × E₃)] [CompleteSpace (E₂ × E₃)] in
theorem negLiftedDirectionDerivative_recessionOnInteriorQ₂
    (hξ_concave : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hQ₂_convex : Convex ℝ Q₂)
    (hK_recession :
      ∀ ⦃s : E₂⦄ (_hs : s ∈ (K : Set E₂)) ⦃p : E₂ × E₃⦄
        (_hp : p ∈ Q₂) (τ : ℝ) (_hτ : 0 ≤ τ),
          p + τ • (s, (0 : E₃)) ∈ Q₂)
    {x : E₁} (hx : x ∈ interior Q) (h : E₁) :
    ∀ ⦃p : E₂ × E₃⦄, p ∈ interior Q₂ → ∀ τ : ℝ, 0 ≤ τ →
      p + τ • (-compositionSecondLiftedDirectionDerivative ξ x h) ∈ interior Q₂ := by
  intro p hp τ hτ
  exact recessionDirection_add_smul_mem_interior hQ₂_convex
    (negLiftedDirectionDerivative_recessionOnQ₂ hξ_concave hK_recession hx h) hp hτ

omit [CompleteSpace E₁] [InnerProductSpace ℝ (E₁ × E₃)] [CompleteSpace (E₁ × E₃)]
  [InnerProductSpace ℝ (E₂ × E₃)] [CompleteSpace (E₂ × E₃)] in
theorem graphMap_contDiffOn_fstInterior
    (hξ_concave : IsThreeTimesContDiffConcaveOnWith Q K ξ) :
    ContDiffOn ℝ 3 (fun q : E₁ × E₃ ↦ (ξ q.1, q.2))
      ((Prod.fst : E₁ × E₃ → E₁) ⁻¹' interior Q) := by
  exact (hξ_concave.contDiffOn.comp contDiff_fst.contDiffOn
    (fun _ hx => hx)).prodMk contDiff_snd.contDiffOn

omit [InnerProductSpace ℝ (E₁ × E₃)] [CompleteSpace (E₁ × E₃)]
  [InnerProductSpace ℝ (E₂ × E₃)] [CompleteSpace (E₂ × E₃)] in
theorem coneCompositionBarrier_contDiffOn_on_repaired_domain
    (hξ_concave : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hF : IsSelfConcordantBarrierOnWith (interior Q) ν F) :
    ContDiffOn ℝ 3 (fun q : E₁ × E₃ ↦ (ξ q.1, q.2))
        {q : E₁ × E₃ | q.1 ∈ interior Q ∧ (ξ q.1, q.2) ∈ interior Q₂} ∧
      ContDiffOn ℝ 3 (fun q : E₁ × E₃ ↦ F q.1)
        {q : E₁ × E₃ | q.1 ∈ interior Q ∧ (ξ q.1, q.2) ∈ interior Q₂} := by
  refine ⟨(graphMap_contDiffOn_fstInterior hξ_concave).mono (fun _ h => h.1), ?_⟩
  exact hF.toIsStandardSelfConcordantOn.contDiffOn.comp contDiff_fst.contDiffOn
    (fun _ h => h.1)

end ProductAmbient

theorem graphPreimageInteriorDoesNotForceImageInterior :
    let graphMap : ℝ × ℝ → ℝ × ℝ := fun q ↦ (0, q.2)
    let Q₂ : Set (ℝ × ℝ) := (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Iic (0 : ℝ)
    ((0, 0) : ℝ × ℝ) ∈ interior (graphMap ⁻¹' Q₂) ∧
      graphMap (0, 0) ∉ interior Q₂ := by
  dsimp only
  constructor
  · have he : (fun q : ℝ × ℝ ↦ ((0 : ℝ), q.2)) ⁻¹'
        ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Iic 0) = univ := by
      ext q
      exact iff_of_true (le_refl (0 : ℝ)) (mem_univ _)
    rw [he, interior_univ]
    exact mem_univ _
  · rw [← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst, interior_Iic]
    exact lt_irrefl (0 : ℝ)

end ConeComposition.Original
