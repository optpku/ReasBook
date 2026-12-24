/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Corollary_16_50
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Definition_2_54
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Proposition_9_30
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap10.Definition_10_7
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ScaledProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Corollary_16_48
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Definition_16_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Theorem_16_3
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_31
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Theorem_20_25
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap22.Example_22_5
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Theorem_26_17

open Filter
open InnerProductSpace
open SetValuedOperator
open scoped InnerProductSpace Pointwise SetValuedOperator Topology

universe u

namespace ERealFunction

noncomputable section

section TsengAlgorithm

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

section Helpers

variable {D : Set H} {f g : H → Set.Ioi (⊥ : EReal)} {gradg : H → H}

omit [CompleteSpace H] in
/-- Helper for Proposition 28.14: the points of `D` are core points of the effective domain of `g`,
because short segments from them stay in `D`. -/
private lemma mem_core_effectiveDomain_of_mem (hD_dom : D ⊆ effectiveDomain g)
    (hgrad :
      HasGateauxDerivativeOn (fun x ↦ (g x : EReal).toReal)
        (fun x ↦ toDualMap ℝ H (gradg x)) D)
    {x : H} (hx : x ∈ D) : x ∈ Set.core (effectiveDomain g) := by
  refine Set.mem_core_iff.2 ⟨hD_dom hx, Set.eq_univ_of_forall fun y ↦ ?_⟩
  obtain ⟨t, ht, hseg⟩ := (hgrad x hx).1 y
  have hstep : t • y ∈ ConvexCone.hull ℝ (effectiveDomain g - {x}) :=
    ConvexCone.subset_hull
      ⟨x + t • y, hD_dom (hseg t ⟨ht.le, le_rfl⟩), x, rfl, add_sub_cancel_left _ _⟩
  exact (ConvexCone.smul_mem_iff _ ht).1 hstep

omit [CompleteSpace H] in
/-- Helper for Proposition 28.14: on `D` the subdifferential of `g` is the singleton of the Gâteaux
gradient. -/
private lemma subdifferential_eq_singleton_gradient (hg : g ∈ Γ₀(H))
    (hD_dom : D ⊆ effectiveDomain g)
    (hgrad :
      HasGateauxDerivativeOn (fun x ↦ (g x : EReal).toReal)
        (fun x ↦ toDualMap ℝ H (gradg x)) D)
    {x : H} (hx : x ∈ D) : (∂ g) x = ({gradg x} : Set H) :=
  subdifferential_eq_singleton_of_hasGateauxDerivativeAt g (mem_gammaZero_iff.1 hg).2
    (mem_core_effectiveDomain_of_mem hD_dom hgrad hx) (gradg x)
    ⟨fun _ ↦ ⟨1, one_pos, fun _ _ ↦ Set.mem_univ _⟩, (hgrad x hx).2⟩

/-- Helper for Proposition 28.14: the subdifferential of `f ∈ Γ₀(H)` has nonempty domain, and its
domain lies in the effective domain of `f`. -/
private lemma exists_mem_dom_subdifferential (hf : f ∈ Γ₀(H)) :
    ∃ p ∈ (∂ f).dom, p ∈ effectiveDomain f := by
  -- The proximal point of the origin has a subgradient.
  have hp : (0 : H) - Prox[f, hf] 0 ∈ (∂ f) (Prox[f, hf] 0) :=
    (eq_proximityOperator_iff_sub_mem_subdifferential hf 0 _).1 rfl
  exact ⟨_, ⟨_, hp⟩, basepoint_mem_effectiveDomain_of_mem_subdifferential
    (mem_gammaZero_iff.1 hf).2.nonempty hp⟩

/-- Helper for Proposition 28.14: the sum rule holds for `f` and `g`, since the domain of `∂ f`
meets the core of the effective domain of `g`. -/
private lemma subdifferential_add_eq (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hsubdiff_dom : (∂ f).dom ⊆ D) (hD_dom : D ⊆ effectiveDomain g)
    (hgrad :
      HasGateauxDerivativeOn (fun x ↦ (g x : EReal).toReal)
        (fun x ↦ toDualMap ℝ H (gradg x)) D) :
    f + g ∈ Γ₀(H) ∧ (∂ (f + g) : SetValuedOperator H H) = (∂ f) + (∂ g) := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_dom_subdifferential hf
  have hpD : p ∈ D := hsubdiff_dom hp
  refine ⟨pointwiseAdd_mem_gammaZero f g hf hg ⟨p, hpf, hD_dom hpD⟩, ?_⟩
  refine subdifferential_add_eq_add_of_zero_mem_sri_sub_effectiveDomain hf hg ?_
  -- Every direction is a positive multiple of a point of `dom f - dom g`.
  have hstep : ∀ y : H, ∃ t : ℝ, 0 < t ∧
      t • y ∈ effectiveDomain f - effectiveDomain g - ({0} : Set H) := by
    intro y
    obtain ⟨t, ht, hseg⟩ := (hgrad p hpD).1 (-y)
    refine ⟨t, ht, t • y, ⟨p, hpf, p + t • -y, hD_dom (hseg t ⟨ht.le, le_rfl⟩), ?_⟩, 0, rfl,
      sub_zero _⟩
    change p - (p + t • -y) = t • y
    rw [smul_neg]
    abel
  refine Set.mem_strongRelativeInterior_iff.2 ⟨⟨p, hpf, p, hD_dom hpD, sub_self p⟩, ?_⟩
  refine Set.Subset.antisymm (fun y _ ↦ ?_) fun y _ ↦ ?_
  · obtain ⟨t, ht, hmem⟩ := hstep y
    exact Submodule.le_topologicalClosure _
      ((Submodule.smul_mem_iff _ ht.ne').1 (Submodule.subset_span hmem))
  · obtain ⟨t, ht, hmem⟩ := hstep y
    exact (ConvexCone.smul_mem_iff _ ht).1 (ConvexCone.subset_hull hmem)

/-- Helper for Proposition 28.14: the resolvent of `γ • ∂ f` is the scaled proximity operator. -/
private lemma prox_toSetValuedOperator_eq_resolvent (hf : f ∈ Γ₀(H)) (γ : Set.Ioi (0 : ℝ)) :
    (Prox[γ, f, hf]).toSetValuedOperator =
      J[((γ : ℝ) • (∂ f : SetValuedOperator H H))] := by
  funext w
  ext p
  rw [Function.toSetValuedOperator_apply, Set.mem_singleton_iff,
    mem_resolvent_smul_iff_sub_mem_smul]
  change _ ↔ w - p ∈ ((γ : ℝ) • (∂ f : SetValuedOperator H H)) p
  rw [← subdifferential_posReal_smul_eq_smul f γ]
  exact eq_proximityOperator_iff_sub_mem_subdifferential (smul_mem_gammaZero f hf γ) w p

/-- Helper for Proposition 28.14: the data of Theorem 26.17 for `A = ∂ f` and `B = ∂ g`. -/
private lemma tsengAlgorithm_operator_data {C : Set H} (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hsubdiff_dom : (∂ f).dom ⊆ D) (hD_dom : D ⊆ effectiveDomain g)
    (hgrad :
      HasGateauxDerivativeOn (fun x ↦ (g x : EReal).toReal)
        (fun x ↦ toDualMap ℝ H (gradg x)) D)
    (hC_argmin : (C ∩ Argmin (f + g).asEReal).Nonempty) :
    (∀ x ∈ D, (∂ g) x = gradg.toSetValuedOperatorOn D x) ∧
      Maximal IsMonotone ((∂ f : SetValuedOperator H H) + (∂ g)) ∧
      (Argmin (f + g).asEReal = ((∂ f : SetValuedOperator H H) + (∂ g)).zeros) ∧
      (C ∩ ((∂ f : SetValuedOperator H H) + (∂ g)).zeros).Nonempty := by
  obtain ⟨hfg, hsum⟩ := subdifferential_add_eq hf hg hsubdiff_dom hD_dom hgrad
  have hzeros : Argmin (f + g).asEReal = ((∂ f : SetValuedOperator H H) + (∂ g)).zeros := by
    rw [← hsum]
    exact argmin_eq_zeros_subdifferential (f + g)
  refine ⟨fun x hx ↦ ?_, ?_, hzeros, by rwa [← hzeros]⟩
  · rw [subdifferential_eq_singleton_gradient hg hD_dom hgrad hx,
      Function.toSetValuedOperatorOn, dif_pos hx]
  · rw [← hsum]
    exact subdifferential_isMaximallyMonotone_of_mem_gammaZero hfg

end Helpers

/-- Proposition 28.14 (1): let `f ∈ Γ₀(H)` satisfy `(∂ f).dom ⊆ D`, let `g ∈ Γ₀(H)` be Gâteaux
differentiable on `D`, let `β ∈ ℝ_{++}`, and let `C` be a closed convex subset of `D` with
`(C ∩ Argmin (f + g).asEReal).Nonempty`. If `gradg` is `1 / β`-Lipschitz on
`C ∪ (∂ f).dom`, if `D ⊆ effectiveDomain g`, if the derivative of `(fun x ↦ (g x : EReal).toReal)`
on `D` is realized by `gradg`, and if `0 < γ < β`, then for the canonical Chapter 26 projected
forward-backward-forward specialization `JγA = Prox[γ, f, hf]`, `Bf = gradg`, the residual
sequence `(x_n - z_n)` converges strongly to `0`. -/
theorem tsengAlgorithm_sub_tendsto_zero
    {D C : Set H} {f g : H → Set.Ioi (⊥ : EReal)}
    (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H)) (hsubdiff_dom : (∂ f).dom ⊆ D) {gradg : H → H}
    (hD_dom : D ⊆ effectiveDomain g)
    (hgrad :
      HasGateauxDerivativeOn (fun x ↦ (g x : EReal).toReal)
        (fun x ↦ toDualMap ℝ H (gradg x)) D)
    (β : Set.Ioi (0 : ℝ)) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (hC_sub : C ⊆ D)
    (hC_argmin : (C ∩ Argmin (f + g).asEReal).Nonempty)
    (hgrad_lipschitz :
      LipschitzOnWith (Real.toNNReal ((β : ℝ)⁻¹)) gradg (C ∪ (∂ f).dom))
    (γ : Set.Ioi (0 : ℝ)) (hγ_lt : (γ : ℝ) < β) (x0 : C) :
    let hC : IsChebyshev C :=
      isChebyshev_of_nonempty_isClosed_convex ⟨(x0 : H), x0.2⟩ hC_closed hC_convex
    let x := projectedForwardBackwardForwardIteration (Prox[γ, f, hf]) gradg C hC γ x0
    let z := projectedForwardBackwardForwardResolventSequence (Prox[γ, f, hf]) gradg C hC γ x0
    Tendsto (fun n ↦ x n - z n) atTop (𝓝 (0 : H)) := by
  obtain ⟨hB_eq, hAB_max, -, hC_zero⟩ :=
    tsengAlgorithm_operator_data hf hg hsubdiff_dom hD_dom hgrad hC_argmin
  exact SetValuedOperator.tsengAlgorithm_sub_tendsto_zero
    (subdifferential_isMaximallyMonotone_of_mem_gammaZero hf) hsubdiff_dom
    (subdifferential_isMaximallyMonotone_of_mem_gammaZero hg).prop hB_eq β hAB_max hC_closed
    hC_convex hC_sub hC_zero hgrad_lipschitz γ hγ_lt _
    (prox_toSetValuedOperator_eq_resolvent hf γ) x0

/-- Proposition 28.14 (2): under the hypotheses of Proposition 28.14, the sequences `(x_n)` and
`(z_n)` of the canonical Chapter 26 projected forward-backward-forward specialization
`JγA = Prox[γ, f, hf]`, `Bf = gradg` converge weakly to a common point of
`C ∩ Argmin (f + g).asEReal`. -/
theorem tsengAlgorithm_tendsto_weakly_to_argmin
    {D C : Set H} {f g : H → Set.Ioi (⊥ : EReal)}
    (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H)) (hsubdiff_dom : (∂ f).dom ⊆ D) {gradg : H → H}
    (hD_dom : D ⊆ effectiveDomain g)
    (hgrad :
      HasGateauxDerivativeOn (fun x ↦ (g x : EReal).toReal)
        (fun x ↦ toDualMap ℝ H (gradg x)) D)
    (β : Set.Ioi (0 : ℝ)) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (hC_sub : C ⊆ D)
    (hC_argmin : (C ∩ Argmin (f + g).asEReal).Nonempty)
    (hgrad_lipschitz :
      LipschitzOnWith (Real.toNNReal ((β : ℝ)⁻¹)) gradg (C ∪ (∂ f).dom))
    (γ : Set.Ioi (0 : ℝ)) (hγ_lt : (γ : ℝ) < β) (x0 : C) :
    let hC : IsChebyshev C :=
      isChebyshev_of_nonempty_isClosed_convex ⟨(x0 : H), x0.2⟩ hC_closed hC_convex
    let x := projectedForwardBackwardForwardIteration (Prox[γ, f, hf]) gradg C hC γ x0
    let z := projectedForwardBackwardForwardResolventSequence (Prox[γ, f, hf]) gradg C hC γ x0
    ∃ p ∈ C ∩ Argmin (f + g).asEReal,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H p)) ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H (z n)) atTop (𝓝 (toWeakSpace ℝ H p)) := by
  obtain ⟨hB_eq, hAB_max, hzeros, hC_zero⟩ :=
    tsengAlgorithm_operator_data hf hg hsubdiff_dom hD_dom hgrad hC_argmin
  rw [hzeros]
  exact SetValuedOperator.tsengAlgorithm_tendsto_weakly
    (subdifferential_isMaximallyMonotone_of_mem_gammaZero hf) hsubdiff_dom
    (subdifferential_isMaximallyMonotone_of_mem_gammaZero hg).prop hB_eq β hAB_max hC_closed
    hC_convex hC_sub hC_zero hgrad_lipschitz γ hγ_lt _
    (prox_toSetValuedOperator_eq_resolvent hf γ) x0

/-- Proposition 28.14 (3): under the hypotheses of Proposition 28.14, suppose that `f` or `g` is
uniformly convex on every nonempty bounded subset of `(∂ f).dom`. Then `(x_n)` and `(z_n)`
of the canonical Chapter 26 projected forward-backward-forward specialization
`JγA = Prox[γ, f, hf]`, `Bf = gradg` converge strongly to the unique point of
`C ∩ Argmin (f + g).asEReal`. -/
theorem tsengAlgorithm_tendsto_to_unique_argmin_of_uniformlyConvexOnEveryBoundedSubset
    {D C : Set H} {f g : H → Set.Ioi (⊥ : EReal)}
    (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H)) (hsubdiff_dom : (∂ f).dom ⊆ D) {gradg : H → H}
    (hD_dom : D ⊆ effectiveDomain g)
    (hgrad :
      HasGateauxDerivativeOn (fun x ↦ (g x : EReal).toReal)
        (fun x ↦ toDualMap ℝ H (gradg x)) D)
    (β : Set.Ioi (0 : ℝ)) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (hC_sub : C ⊆ D)
    (hC_argmin : (C ∩ Argmin (f + g).asEReal).Nonempty)
    (hgrad_lipschitz :
      LipschitzOnWith (Real.toNNReal ((β : ℝ)⁻¹)) gradg (C ∪ (∂ f).dom))
    (γ : Set.Ioi (0 : ℝ)) (hγ_lt : (γ : ℝ) < β)
    (hUniform :
      (∀ S : Set H,
        S.Nonempty → Bornology.IsBounded S → S ⊆ (∂ f).dom →
          ∃ φ : NNReal → EReal, UniformlyConvexOn f S φ) ∨
        ∀ S : Set H,
          S.Nonempty → Bornology.IsBounded S → S ⊆ (∂ f).dom →
            ∃ φ : NNReal → EReal, UniformlyConvexOn g S φ)
    (x0 : C) :
    let hC : IsChebyshev C :=
      isChebyshev_of_nonempty_isClosed_convex ⟨(x0 : H), x0.2⟩ hC_closed hC_convex
    let x := projectedForwardBackwardForwardIteration (Prox[γ, f, hf]) gradg C hC γ x0
    let z := projectedForwardBackwardForwardResolventSequence (Prox[γ, f, hf]) gradg C hC γ x0
    ∃ p ∈ C ∩ Argmin (f + g).asEReal,
      Tendsto x atTop (𝓝 p) ∧
        Tendsto z atTop (𝓝 p) ∧
        C ∩ Argmin (f + g).asEReal = ({p} : Set H) := by
  obtain ⟨hB_eq, hAB_max, hzeros, hC_zero⟩ :=
    tsengAlgorithm_operator_data hf hg hsubdiff_dom hD_dom hgrad hC_argmin
  -- Uniform convexity gives uniform monotonicity of the corresponding subdifferential.
  have hMono :
      (∀ S : Set H, S.Nonempty → Bornology.IsBounded S → S ⊆ (∂ f).dom →
        (∂ f).IsUniformlyMonotoneOn S) ∨
      ∀ S : Set H, S.Nonempty → Bornology.IsBounded S → S ⊆ (∂ f).dom →
        (∂ g).IsUniformlyMonotoneOn S := by
    refine hUniform.imp (fun h S hS hbdd hdom ↦ ?_) fun h S hS hbdd hdom ↦ ?_
    · obtain ⟨φ, hφ⟩ := h S hS hbdd hdom
      exact subdifferential_isUniformlyMonotoneOn_of_convexOn_of_uniformlyConvexOn f
        (mem_gammaZero_iff.1 hf).2 hdom hφ
    · obtain ⟨φ, hφ⟩ := h S hS hbdd hdom
      refine subdifferential_isUniformlyMonotoneOn_of_convexOn_of_uniformlyConvexOn g
        (mem_gammaZero_iff.1 hg).2 (fun x hx ↦ ⟨gradg x, ?_⟩) hφ
      rw [subdifferential_eq_singleton_gradient hg hD_dom hgrad (hsubdiff_dom (hdom hx))]
      exact Set.mem_singleton _
  rw [hzeros]
  exact SetValuedOperator.tsengAlgorithm_tendsto_of_uniformlyMonotoneOnEveryBoundedSubset
    (subdifferential_isMaximallyMonotone_of_mem_gammaZero hf) hsubdiff_dom
    (subdifferential_isMaximallyMonotone_of_mem_gammaZero hg).prop hB_eq β hAB_max hC_closed
    hC_convex hC_sub hC_zero hgrad_lipschitz γ hγ_lt _
    (prox_toSetValuedOperator_eq_resolvent hf γ) x0 hMono

end TsengAlgorithm

end

end ERealFunction
