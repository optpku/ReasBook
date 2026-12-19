/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_6_13.OriginalDomain

/-! # Barrier formulas on the graph-admissible interior -/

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

open ConvexAnalysis.ConeGraph
open scoped Gradient

def coneCompositionBarrier_isSelfConcordantBarrierForWith
    [_instProd13Inner : InnerProductSpace ℝ (E₁ × E₃)]
    [_instProd13Complete : CompleteSpace (E₁ × E₃)]
    [instProd23Inner : InnerProductSpace ℝ (E₂ × E₃)]
    [instProd23Complete : CompleteSpace (E₂ × E₃)]
    (β : NNReal)
    (hξ_concave : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hF : IsSelfConcordantBarrierOnWith (interior Q) ν F)
    (hΦ : IsSelfConcordantBarrierOnWith (interior Q₂) μ Φ) :
    C(
      (interior (coneCompositionFeasibleSet Q K ξ Q₂) ∩
        (fun q : E₁ × E₃ ↦ (ξ q.1, q.2)) ⁻¹' interior Q₂ : Set (E₁ × E₃)),
      ℝ) where
  toFun q := coneCompositionBarrier F Φ ξ β q.1
  continuous_toFun := by
    letI := instProd23Inner.toNormedSpace
    have hf : MapsTo Prod.fst
        (interior (coneCompositionFeasibleSet Q K ξ Q₂) ∩
          (fun q : E₁ × E₃ ↦ (ξ q.1, q.2)) ⁻¹' interior Q₂)
        (interior Q) := by
      rintro p ⟨hp,_⟩
      change p ∈ (Prod.fst : E₁ × E₃ → E₁) ⁻¹' interior Q
      rw [isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst]
      exact interior_mono (by rintro _ ⟨_, h, _⟩; exact h) hp
    have hx := hξ_concave.contDiffOn.continuousOn.comp continuous_fst.continuousOn hf
    have hφ := hΦ.toIsStandardSelfConcordantOn.contDiffOn.continuousOn.comp
      (hx.prodMk continuous_snd.continuousOn) (fun _ h => h.2)
    have hg := hF.toIsStandardSelfConcordantOn.contDiffOn.continuousOn.comp
      continuous_fst.continuousOn hf
    exact (hφ.add (continuousOn_const.mul hg)).restrict

omit [NormedSpace ℝ E₃] in
@[simp] theorem coneCompositionBarrier_isSelfConcordantBarrierForWith_def
    [instProd13Inner : InnerProductSpace ℝ (E₁ × E₃)]
    [instProd13Complete : CompleteSpace (E₁ × E₃)]
    [instProd23Inner : InnerProductSpace ℝ (E₂ × E₃)]
    [instProd23Complete : CompleteSpace (E₂ × E₃)]
    (hξ_concave : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hF : IsSelfConcordantBarrierOnWith (interior Q) ν F)
    (hΦ : IsSelfConcordantBarrierOnWith (interior Q₂) μ Φ)
    (q :
      (interior (coneCompositionFeasibleSet Q K ξ Q₂) ∩
        (fun p : E₁ × E₃ ↦ (ξ p.1, p.2)) ⁻¹' interior Q₂ : Set (E₁ × E₃))) :
    coneCompositionBarrier_isSelfConcordantBarrierForWith β hξ_concave hF hΦ q =
      coneCompositionBarrier F Φ ξ β q := rfl

omit [NormedSpace ℝ E₃] in
@[simp] theorem coneCompositionBarrier_isSelfConcordantBarrierForWith_toFun
    [instProd13Inner : InnerProductSpace ℝ (E₁ × E₃)]
    [instProd13Complete : CompleteSpace (E₁ × E₃)]
    [instProd23Inner : InnerProductSpace ℝ (E₂ × E₃)]
    [instProd23Complete : CompleteSpace (E₂ × E₃)]
    (hξ_concave : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hF : IsSelfConcordantBarrierOnWith (interior Q) ν F)
    (hΦ : IsSelfConcordantBarrierOnWith (interior Q₂) μ Φ) :
    (coneCompositionBarrier_isSelfConcordantBarrierForWith
        β hξ_concave hF hΦ).toFun =
      fun q ↦ coneCompositionBarrier F Φ ξ β q.1 := rfl

omit [NormedSpace ℝ E₃] in
theorem coneCompositionBarrier_isSelfConcordantBarrierForWith_eqOn_graphInterior
    [instProd13Inner : InnerProductSpace ℝ (E₁ × E₃)]
    [instProd13Complete : CompleteSpace (E₁ × E₃)]
    [instProd23Inner : InnerProductSpace ℝ (E₂ × E₃)]
    [instProd23Complete : CompleteSpace (E₂ × E₃)]
    (hξ_concave : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hF : IsSelfConcordantBarrierOnWith (interior Q) ν F)
    (hΦ : IsSelfConcordantBarrierOnWith (interior Q₂) μ Φ) :
    Set.EqOn
      (coneCompositionBarrier_isSelfConcordantBarrierForWith
        β hξ_concave hF hΦ)
      (fun q ↦ coneCompositionBarrier F Φ ξ β q.1)
      Set.univ := fun _ _ => rfl

omit [NormedSpace ℝ E₃] in
@[simp] theorem coneCompositionBarrier_isSelfConcordantBarrierForWith_spec
    [instProd13Inner : InnerProductSpace ℝ (E₁ × E₃)]
    [instProd13Complete : CompleteSpace (E₁ × E₃)]
    [instProd23Inner : InnerProductSpace ℝ (E₂ × E₃)]
    [instProd23Complete : CompleteSpace (E₂ × E₃)]
    (hξ_concave : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hF : IsSelfConcordantBarrierOnWith (interior Q) ν F)
    (hΦ : IsSelfConcordantBarrierOnWith (interior Q₂) μ Φ)
    (q :
      (interior (coneCompositionFeasibleSet Q K ξ Q₂) ∩
        (fun p : E₁ × E₃ ↦ (ξ p.1, p.2)) ⁻¹' interior Q₂ : Set (E₁ × E₃))) :
    coneCompositionBarrier_isSelfConcordantBarrierForWith β hξ_concave hF hΦ q =
      coneCompositionBarrier F Φ ξ β q := rfl

omit [NormedSpace ℝ E₃] in
@[simp] theorem coneCompositionBarrier_isSelfConcordantBarrierForWith_apply
    [instProd13Inner : InnerProductSpace ℝ (E₁ × E₃)]
    [instProd13Complete : CompleteSpace (E₁ × E₃)]
    [instProd23Inner : InnerProductSpace ℝ (E₂ × E₃)]
    [instProd23Complete : CompleteSpace (E₂ × E₃)]
    (hξ_concave : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hF : IsSelfConcordantBarrierOnWith (interior Q) ν F)
    (hΦ : IsSelfConcordantBarrierOnWith (interior Q₂) μ Φ)
    (q :
      (interior (coneCompositionFeasibleSet Q K ξ Q₂) ∩
        (fun p : E₁ × E₃ ↦ (ξ p.1, p.2)) ⁻¹' interior Q₂ : Set (E₁ × E₃))) :
    coneCompositionBarrier_isSelfConcordantBarrierForWith β hξ_concave hF hΦ q =
      coneCompositionBarrier F Φ ξ β q := rfl


/-- A real scalar multiplication on a normed additive group is determined
by the topology and addition. The archived product assumptions involve
both the coordinate action and the action supplied by the inner product. -/
private abbrev scale {B : Type*} [NormedAddCommGroup B] (s : NormedSpace ℝ B) :
    SMul ℝ B :=
  letI := s
  inferInstance

private theorem scale_eq {B : Type*} [NormedAddCommGroup B] (s t : NormedSpace ℝ B) :
    scale s = scale t := by
  letI := s
  let d : ContinuousSMul ℝ B := inferInstance
  letI := t
  let u := @AddMonoidHom.toRealLinearMap B _ s.toModule _ d B _ t.toModule _ _ _
    (AddMonoidHom.id B) continuous_id
  apply SMul.ext
  funext a x
  exact @ContinuousLinearMap.map_smul ℝ _ B _ _ B _ _ s.toModule t.toModule u a x

theorem coneCompositionBarrier_isSelfConcordantBarrierOnWith_on_graphAdmissibleInterior
    [instProd13Inner : InnerProductSpace ℝ (E₁ × E₃)]
    [instProd13Complete : CompleteSpace (E₁ × E₃)]
    [instProd23Inner : InnerProductSpace ℝ (E₂ × E₃)]
    [instProd23Complete : CompleteSpace (E₂ × E₃)]
    (hξ_concave : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hξ_compat : IsBetaCompatibleWith Q K F β ξ)
    (_hQ₂_closed : IsClosed Q₂)
    (hQ₂_convex : Convex ℝ Q₂)
    (hF : IsSelfConcordantBarrierOnWith (interior Q) ν F)
    (hΦ : IsSelfConcordantBarrierOnWith (interior Q₂) μ Φ)
    (hK_recession :
      ∀ ⦃s : E₂⦄ (_hs : s ∈ (K : Set E₂)) ⦃p : E₂ × E₃⦄
        (_hp : p ∈ Q₂) (τ : ℝ) (_hτ : 0 ≤ τ),
          p + τ • (s, (0 : E₃)) ∈ Q₂) :
    IsSelfConcordantBarrierOnWith
      (interior (coneCompositionFeasibleSet Q K ξ Q₂) ∩
        (fun q : E₁ × E₃ ↦ (ξ q.1, q.2)) ⁻¹' interior Q₂)
      (μ + β ^ 3 * ν)
      (coneCompositionBarrier F Φ ξ β) := by
  have hs := scale_eq (Prod.normedSpace (𝕜 := ℝ) (E := E₂) (F := E₃)) instProd23Inner.toNormedSpace
  change @Convex ℝ (E₂ × E₃) _ _ _ (scale (Prod.normedSpace (𝕜 := ℝ) (E := E₂) (F := E₃))) Q₂ at hQ₂_convex
  rw [hs] at hQ₂_convex
  letI := instProd13Inner.toNormedSpace
  letI := instProd23Inner.toNormedSpace
  letI := instProd13Inner.toNormedSpace.toModule
  letI := instProd23Inner.toNormedSpace.toModule
  let p : E₁ × E₃ →L[ℝ] E₁ :=
    (AddMonoidHom.fst E₁ E₃).toRealLinearMap continuous_fst
  let i : E₂ →L[ℝ] E₂ × E₃ :=
    (AddMonoidHom.inl E₂ E₃).toRealLinearMap (continuous_id.prodMk continuous_const)
  let q : E₁ × E₃ →L[ℝ] E₂ × E₃ :=
    ((AddMonoidHom.inr E₂ E₃).comp (AddMonoidHom.snd E₁ E₃)).toRealLinearMap
      (continuous_const.prodMk continuous_snd)
  have he : graph p i q ξ = fun x => (ξ x.1, x.2) := by
    funext x
    change (ξ x.1, (0 : E₃)) + ((0 : E₂), x.2) = _
    simp
  have hr : ∀ s ∈ K, ∀ y ∈ Q₂, y + i s ∈ Q₂ := by
    intro s hs y hy
    change y + (s, (0 : E₃)) ∈ Q₂
    simpa using hK_recession hs hy 1 (by norm_num)
  have hd (y : E₂ × E₃) (hy : y ∈ interior Q₂) (s : E₂) (hs : s ∈ K) :
      ConvexAnalysis.hessianLocalNorm Φ y (i s) ≤ inner ℝ (-∇ Φ y) (i s) := by
    apply hΦ.hessianLocalNorm_le_neg_gradient_inner_of_recession_direction _ hy
    intro w hw t ht
    apply ConvexAnalysis.ConeGraph.translate _ hw
    intro z hz
    rcases ht.eq_or_lt with h | h
    · subst t
      have he' := congrArg i (zero_smul ℝ s)
      rw [i.map_smul, i.map_zero] at he'
      rwa [he', add_zero]
    have he' := hr (t • s) (K.smul_mem h hs) z hz
    rw [i.map_smul] at he'
    exact he'
  have h := barrier (p := p) (q := q) hξ_concave
    (IsBetaCompatibleWith.iff_canonical.mp hξ_compat)
    (IsSelfConcordantBarrierOnWith.iff_canonical.mp hF)
    (IsSelfConcordantBarrierOnWith.iff_canonical.mp hΦ) hQ₂_convex hr hd
  have hdom :
      interior (coneCompositionFeasibleSet Q K ξ Q₂) ∩
          ((fun x : E₁ × E₃ => (ξ x.1, x.2)) ⁻¹' interior Q₂) =
        (p ⁻¹' interior Q) ∩ (graph p i q ξ ⁻¹' interior Q₂) := by
    apply Subset.antisymm
    · rw [he]
      rintro x ⟨hx, hy⟩
      refine ⟨?_,hy⟩
      change x ∈ (Prod.fst : E₁ × E₃ → E₁) ⁻¹' interior Q
      rw [isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst]
      exact interior_mono (by rintro _ ⟨_, h, _⟩; exact h) hx
    · refine subset_inter ?_ (by rw [he]; exact inter_subset_right)
      apply interior_maximal _ (ConvexAnalysis.ConeGraph.isOpen hξ_concave)
      rw [he]
      rintro x ⟨hx,hy⟩
      have hx' : x.1 ∈ interior Q := hx
      exact ⟨ξ x.1, interior_subset hx', by rw [sub_self]; exact hξ_concave.zero_mem_of_interior hx',
        interior_subset hy⟩
  rw [hdom, he]
  rw [he] at h
  exact IsSelfConcordantBarrierOnWith.iff_canonical.mpr h

theorem coneCompositionBarrier_isSelfConcordantBarrierOnWith_of_graphInterior_aux
    [instProd13Inner : InnerProductSpace ℝ (E₁ × E₃)]
    [instProd13Complete : CompleteSpace (E₁ × E₃)]
    [instProd23Inner : InnerProductSpace ℝ (E₂ × E₃)]
    [instProd23Complete : CompleteSpace (E₂ × E₃)]
    (hξ_concave : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hξ_compat : IsBetaCompatibleWith Q K F β ξ)
    (hQ₂_closed : IsClosed Q₂)
    (hQ₂_convex : Convex ℝ Q₂)
    (hF : IsSelfConcordantBarrierOnWith (interior Q) ν F)
    (hΦ : IsSelfConcordantBarrierOnWith (interior Q₂) μ Φ)
    (hK_recession :
      ∀ ⦃s : E₂⦄ (_ : s ∈ (K : Set E₂)) ⦃p : E₂ × E₃⦄
        (_ : p ∈ Q₂) (τ : ℝ) (_ : 0 ≤ τ),
          p + τ • (s, (0 : E₃)) ∈ Q₂)
    (hgraph_interior :
      ∀ ⦃p : E₁ × E₃⦄, p ∈ interior (coneCompositionFeasibleSet Q K ξ Q₂) →
        (ξ p.1, p.2) ∈ interior Q₂) :
    IsSelfConcordantBarrierOnWith
      (interior (coneCompositionFeasibleSet Q K ξ Q₂))
      (μ + β ^ 3 * ν)
      (coneCompositionBarrier F Φ ξ β) := by
  have h := coneCompositionBarrier_isSelfConcordantBarrierOnWith_on_graphAdmissibleInterior
    hξ_concave hξ_compat hQ₂_closed hQ₂_convex hF hΦ hK_recession
  have hh : interior (coneCompositionFeasibleSet Q K ξ Q₂) ⊆
      ((fun x : E₁ × E₃ => (ξ x.1, x.2)) ⁻¹' interior Q₂) := fun _ hx => hgraph_interior hx
  rwa [inter_eq_self_of_subset_left hh] at h

theorem coneCompositionBarrier_isSelfConcordantBarrierOnWith_onFeasibleInterior_of_graphInterior
    [instProd13Inner : InnerProductSpace ℝ (E₁ × E₃)]
    [instProd13Complete : CompleteSpace (E₁ × E₃)]
    [instProd23Inner : InnerProductSpace ℝ (E₂ × E₃)]
    [instProd23Complete : CompleteSpace (E₂ × E₃)]
    (hξ_concave : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hξ_compat : IsBetaCompatibleWith Q K F β ξ)
    (hQ₂_closed : IsClosed Q₂)
    (hQ₂_convex : Convex ℝ Q₂)
    (hF : IsSelfConcordantBarrierOnWith (interior Q) ν F)
    (hΦ : IsSelfConcordantBarrierOnWith (interior Q₂) μ Φ)
    (hK_recession :
      ∀ ⦃s : E₂⦄ (_hs : s ∈ (K : Set E₂)) ⦃p : E₂ × E₃⦄
        (_hp : p ∈ Q₂) (τ : ℝ) (_hτ : 0 ≤ τ),
          p + τ • (s, (0 : E₃)) ∈ Q₂)
    (hgraph_interior :
      ∀ ⦃p : E₁ × E₃⦄, p ∈ interior (coneCompositionFeasibleSet Q K ξ Q₂) →
        (ξ p.1, p.2) ∈ interior Q₂) :
    IsSelfConcordantBarrierOnWith
      (interior (coneCompositionFeasibleSet Q K ξ Q₂))
      (μ + β ^ 3 * ν)
      (coneCompositionBarrier F Φ ξ β) :=
  coneCompositionBarrier_isSelfConcordantBarrierOnWith_of_graphInterior_aux
    hξ_concave hξ_compat hQ₂_closed hQ₂_convex hF hΦ hK_recession hgraph_interior

end ConeComposition.Original
