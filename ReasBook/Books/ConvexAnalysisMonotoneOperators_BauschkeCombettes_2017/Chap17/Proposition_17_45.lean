/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Proposition_6_46
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_27
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Corollary_17_44
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_31

open Filter InnerProductSpace
open scoped Gradient InnerProductSpace Pointwise Topology

universe u

namespace ERealFunction

section DifferentiabilityOfConvexFunctions

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
/-- Helper for Proposition 17.45: a normal vector to `C` at `x` has nonpositive inner product with
every difference `y - x`, `y ∈ C`, and conversely. -/
private theorem mem_normalCone_iff_forall_inner_le {C : Set H} {x v : H} (hx : x ∈ C) :
    v ∈ Set.normalCone C x ↔ ∀ y ∈ C, ⟪y - x, v⟫_ℝ ≤ 0 := by
  rw [Set.normalCone_of_mem hx, Set.mem_setOf_eq, innerSupremumOn_eq_sSup_image, sSup_le_iff]
  constructor
  · intro h y hy
    exact EReal.coe_le_coe_iff.1
      (h _ ⟨y - x, Set.sub_mem_sub hy (Set.mem_singleton x), rfl⟩)
  · rintro h _ ⟨_, ⟨y, hy, z, hz, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff.1 hz]
    exact EReal.coe_le_coe_iff.2 (h y hy)

/-- Helper for Proposition 17.45: at a point outside the interior of its effective domain, `f` has
either no subgradient or a whole ray of them; that is, some `v ≠ 0` can be added to every
subgradient. -/
private theorem exists_ne_zero_forall_add_mem_subdifferential
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {x : H} (hx : x ∈ effectiveDomain f)
    (hint : x ∉ interior (effectiveDomain f)) :
    ∃ v : H, v ≠ 0 ∧ ∀ u ∈ (∂ f) x, u + v ∈ (∂ f) x := by
  -- Proposition 6.46: in finite dimension the normal cone at `x` contains a nonzero vector.
  obtain ⟨v, hv0, hv⟩ : ∃ v : H, v ≠ 0 ∧ v ∈ Set.normalCone (effectiveDomain f) x := by
    by_contra hall
    refine hint (Set.mem_interior_of_normalCone_eq_singleton_zero_of_convex_of_finiteDimensional
      hf.2.convex_effectiveDomain hx (Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun v hv ↦ ?_⟩))
    · exact (mem_normalCone_iff_forall_inner_le hx).2 fun y _ ↦ (inner_zero_right _).le
    · by_contra hv0
      exact hall ⟨v, hv0, hv⟩
  refine ⟨v, hv0, fun u hu ↦ (mem_subdifferential_iff f x (u + v)).2 fun y ↦ ?_⟩
  by_cases hy : y ∈ effectiveDomain f
  · refine le_trans (add_le_add ?_ le_rfl) ((mem_subdifferential_iff f x u).1 hu y)
    rw [EReal.coe_le_coe_iff, inner_add_right]
    linarith [(mem_normalCone_iff_forall_inner_le hx).1 hv y hy]
  · rw [mem_effectiveDomain_iff, not_lt, top_le_iff] at hy
    exact le_top.trans_eq hy.symm

/-- Outside the interior of the effective domain, the gradient of the finite representative of a
function in `Γ₀(H)` can only be `0`: the representative replaces the value `⊤` by `0`. -/
theorem gradient_toReal_eq_zero_of_not_mem_interior_effectiveDomain
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {x : H}
    (hint : x ∉ interior (effectiveDomain f))
    (hdiff : DifferentiableAt ℝ (fun y ↦ (f y : EReal).toReal) x) :
    ∇ (fun y ↦ (f y : EReal).toReal) x = 0 := by
  by_cases hx : x ∈ effectiveDomain f
  · -- The gradient is a subgradient, and a nonzero vector can be added to it.
    have hgateaux := hdiff.hasGradientAt.hasFDerivAt.hasGateauxDerivativeAt
    obtain ⟨v, hv0, hv⟩ := exists_ne_zero_forall_add_mem_subdifferential hf hx hint
    refine (gateauxGradient_eq_or_eq_zero_of_mem_subdifferential f hf.2 hx _ hgateaux
      (hv _ (gateauxGradient_mem_subdifferential f hf.2 hx _ hgateaux))).resolve_left ?_
    rw [left_eq_add]
    exact hv0
  · -- Here `f x = ⊤`. By lower semicontinuity `f` is large near `x`, while its representative is
    -- small near `x`; so `f = ⊤` near `x` and the representative vanishes there.
    have hx_top : (f x : EReal) = ⊤ := by
      rwa [mem_effectiveDomain_iff, not_lt, top_le_iff] at hx
    have hsmall : ∀ᶠ y in 𝓝 x, (f y : EReal).toReal < 1 := by
      refine hdiff.continuousAt.eventually_lt_const ?_
      change (f x : EReal).toReal < 1
      rw [hx_top, EReal.toReal_top]
      exact one_pos
    have hlarge : ∀ᶠ y in 𝓝 x, ((1 : ℝ) : EReal) < f y := by
      refine hf.1 x _ ?_
      change ((1 : ℝ) : EReal) < f x
      rw [hx_top]
      exact EReal.coe_lt_top 1
    have hzero : (fun y ↦ (f y : EReal).toReal) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hsmall, hlarge] with y hy_small hy_large
      by_cases hy_top : (f y : EReal) = ⊤
      · rw [hy_top, EReal.toReal_top]
      · rw [← EReal.coe_toReal hy_top (f y).2.ne', EReal.coe_lt_coe_iff] at hy_large
        exact absurd hy_small (not_lt.2 hy_large.le)
    exact ((hasGradientAt_const x (0 : ℝ)).congr_of_eventuallyEq hzero).gradient

-- Proof sketch: if `(∂ f) x = {u}`, then no nonzero vector can be added to the subgradient `u`, so
-- `x ∈ interior (effectiveDomain f)`. There `f` is continuous, and Proposition 17.31 (2) and
-- Corollary 17.44 give Fréchet differentiability. Conversely, at an interior point a Fréchet
-- gradient is a Gâteaux gradient, and Proposition 17.31 (1) identifies the singleton
-- subdifferential with that gradient.

/-- Proposition 17.45: on a finite-dimensional real Hilbert space, for `f ∈ Γ₀(H)`,
`(∂ f) x = {u}` if and only if `x` lies in the interior of the effective domain, the finite
representative of `f` is Fréchet differentiable at `x`, and
`u = ∇ (fun y ↦ (f y : EReal).toReal) x`. -/
theorem subdifferential_eq_singleton_iff_differentiableAt_and_eq_gradient_of_mem_gammaZero
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {x : H}
    (u : H) :
    (∂ f) x = ({u} : Set H) ↔
      x ∈ interior (effectiveDomain f) ∧
        DifferentiableAt ℝ (fun y ↦ (f y : EReal).toReal) x ∧
          u = ∇ (fun y ↦ (f y : EReal).toReal) x := by
  -- At an interior point, the subdifferential is the singleton of the gradient.
  have hgradient : x ∈ interior (effectiveDomain f) →
      DifferentiableAt ℝ (fun y ↦ (f y : EReal).toReal) x →
        (∂ f) x = ({∇ (fun y ↦ (f y : EReal).toReal) x} : Set H) := fun hint hdiff ↦
    subdifferential_eq_singleton_of_hasGateauxDerivativeAt f hf.2
      (mem_core_effectiveDomain_of_mem_interior f hint) _
      hdiff.hasGradientAt.hasFDerivAt.hasGateauxDerivativeAt
  constructor
  · intro hsub
    have hu : u ∈ (∂ f) x := hsub ▸ Set.mem_singleton u
    have hx : x ∈ effectiveDomain f := subdifferentialDomain_subset_effectiveDomain_of_mem_gammaZero
      hf ((SetValuedOperator.mem_dom_iff _ _).2 ⟨u, hu⟩)
    have hint : x ∈ interior (effectiveDomain f) := by
      by_contra hint
      obtain ⟨v, hv0, hv⟩ := exists_ne_zero_forall_add_mem_subdifferential hf hx hint
      have huv := hv u hu
      rw [hsub, Set.mem_singleton_iff, add_eq_left] at huv
      exact hv0 huv
    have hdiff : DifferentiableAt ℝ (fun y ↦ (f y : EReal).toReal) x := by
      refine (gateauxDifferentiableAt_iff_frechetDifferentiableAt_of_mem_gammaZero hf hint).1
        ⟨_, hasGateauxDerivativeAt_of_subdifferential_eq_singleton_of_continuousAtOnEffectiveDomain
          f hf.2 ?_ hsub⟩
      rw [interior_effectiveDomain_eq_setOf_continuousAtOnEffectiveDomain_of_mem_gammaZero hf]
        at hint
      exact hint
    exact ⟨hint, hdiff, Set.singleton_injective (hsub.symm.trans (hgradient hint hdiff))⟩
  · rintro ⟨hint, hdiff, rfl⟩
    exact hgradient hint hdiff

/-- Canonical `HasGradientAt` reformulation of Proposition 17.45. -/
theorem subdifferential_eq_singleton_iff_hasGradientAt_of_mem_gammaZero
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {x : H}
    (u : H) :
    (∂ f) x = ({u} : Set H) ↔
      x ∈ interior (effectiveDomain f) ∧
        HasGradientAt (fun y ↦ (f y : EReal).toReal) u x := by
  rw [subdifferential_eq_singleton_iff_differentiableAt_and_eq_gradient_of_mem_gammaZero hf u]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨h.differentiableAt, h.gradient.symm⟩⟩
  rintro ⟨hdiff, rfl⟩
  exact hdiff.hasGradientAt

end DifferentiabilityOfConvexFunctions

end ERealFunction
