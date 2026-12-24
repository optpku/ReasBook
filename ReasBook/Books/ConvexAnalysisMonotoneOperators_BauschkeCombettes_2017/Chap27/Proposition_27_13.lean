/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Definition_2_54
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Definition_9_12
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap11.Definition_11_3
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_31

open Set
open scoped InnerProductSpace

noncomputable section

universe u

namespace ERealFunction

section AbstractConstrainedMinimizationProblems

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Proposition 27.13 with ambient gradients: if `f ∈ Γ₀(H)`, if `C` is a convex subset of
`interior (effectiveDomain f)`, and if `gradf z` is the Gâteaux gradient of
`x ↦ (f x : EReal).toReal` at every `z ∈ C`, then any two minimizers of `f` over `C` have the same
gradient. In contrast to `HasGateauxDerivativeOn`, the hypothesis does not ask `C` to contain a
short segment from each of its points in every direction, so the minimizers may lie on the
boundary of `C`. -/
theorem gradient_eq_of_mem_argminOn_of_forall_hasGateauxDerivativeAt
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {C : Set H} (hC_convex : Convex ℝ C)
    (hC_dom : C ⊆ interior (effectiveDomain f)) (gradf : H → H)
    (hgrad : ∀ z ∈ C,
      HasGateauxDerivativeAt
        (fun z : H ↦ (f z : EReal).toReal) (InnerProductSpace.toDual ℝ H (gradf z)) z)
    {x y : H} (hx : x ∈ Argmin[C] f.asEReal) (hy : y ∈ Argmin[C] f.asEReal) :
    gradf x = gradf y := by
  obtain ⟨hxC, hxmin⟩ := mem_argminOn_iff.1 hx
  obtain ⟨hyC, hymin⟩ := mem_argminOn_iff.1 hy
  have hfxy : (f y : EReal) ≤ (f x : EReal) := hymin hxC
  -- The function does not decrease from `x` towards `y`.
  have hslope : 0 ≤ ⟪gradf x, y - x⟫_ℝ := by
    refine ge_of_tendsto ((hgrad x hxC).tendsto_directionalDifferenceQuotient (y - x)) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hmem : x + t • (y - x) ∈ C := by
      have h := hC_convex hxC hyC (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
      rwa [hpt] at h
    have hle : (f x : EReal) ≤ (f (x + t • (y - x)) : EReal) := hxmin hmem
    have hfin : x + t • (y - x) ∈ effectiveDomain f := interior_subset (hC_dom hmem)
    have hreal : (f x : EReal).toReal ≤ (f (x + t • (y - x)) : EReal).toReal :=
      EReal.toReal_le_toReal hle (ne_of_gt (f x).2) (ne_of_lt hfin)
    exact mul_nonneg (one_div_pos.2 ht.1).le (sub_nonneg.2 hreal)
  -- Hence the gradient at `x` is also a subgradient at `y`, where the only one is the gradient.
  have hsubx : gradf x ∈ (∂ f) x :=
    gateauxGradient_mem_subdifferential f hf.2 (interior_subset (hC_dom hxC)) (gradf x)
      (hgrad x hxC)
  have hsuby : gradf x ∈ (∂ f) y := by
    refine (mem_subdifferential_iff _ _ _).2 fun z ↦ ?_
    have h : ((⟪z - x, gradf x⟫_ℝ : ℝ) : EReal) + (f x : EReal) ≤ (f z : EReal) :=
      (mem_subdifferential_iff _ _ _).1 hsubx z
    have hinner : ⟪z - y, gradf x⟫_ℝ ≤ ⟪z - x, gradf x⟫_ℝ := by
      have hsplit : z - y = (z - x) - (y - x) := by abel
      rw [hsplit, inner_sub_left (z - x), real_inner_comm (gradf x) (y - x)]
      linarith
    exact (add_le_add (EReal.coe_le_coe_iff.2 hinner) hfxy).trans h
  rw [subdifferential_eq_singleton_of_hasGateauxDerivativeAt f hf.2
    (mem_core_effectiveDomain_of_mem_interior f (hC_dom hyC)) (gradf y) (hgrad y hyC)] at hsuby
  exact Set.mem_singleton_iff.1 hsuby

/-- Proposition 27.13: if `f ∈ Γ₀(H)`, if `C` is a convex subset of
`interior (effectiveDomain f)`, and if `gradf` is the Gâteaux gradient field of
`x ↦ (f x : EReal).toReal` on `C`, then any two minimizers of `f` over `C` have the same
gradient. -/
theorem gradient_eq_of_mem_argminOn_of_hasGateauxDerivativeOn
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {C : Set H} (hC_convex : Convex ℝ C)
    (hC_dom : C ⊆ interior (effectiveDomain f)) (gradf : H → H)
    (hgrad :
      HasGateauxDerivativeOn
        (fun z : H ↦ (f z : EReal).toReal)
        (fun z ↦ InnerProductSpace.toDual ℝ H (gradf z)) C)
    {x y : H} (hx : x ∈ Argmin[C] f.asEReal) (hy : y ∈ Argmin[C] f.asEReal) :
    gradf x = gradf y :=
  gradient_eq_of_mem_argminOn_of_forall_hasGateauxDerivativeAt hf hC_convex hC_dom gradf
    (fun z hz ↦ ⟨hasRadialSegmentsAt_univ z, (hgrad z hz).2⟩) hx hy

/-- Companion API for Proposition 27.13: the gradient image of the constrained minimizer set is a
subsingleton. -/
theorem gradientImage_argminOn_subsingleton_of_mem_gammaZero_of_hasGateauxDerivativeOn
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {C : Set H} (hC_convex : Convex ℝ C)
    (hC_dom : C ⊆ interior (effectiveDomain f)) (gradf : H → H)
    (hgrad :
      HasGateauxDerivativeOn
        (fun z : H ↦ (f z : EReal).toReal)
        (fun z ↦ InnerProductSpace.toDual ℝ H (gradf z)) C) :
    (gradf '' Argmin[C] f.asEReal).Subsingleton := by
  intro u hu v hv
  rcases hu with ⟨x, hx, rfl⟩
  rcases hv with ⟨y, hy, rfl⟩
  exact
    gradient_eq_of_mem_argminOn_of_hasGateauxDerivativeOn
      hf hC_convex hC_dom gradf hgrad hx hy

end AbstractConstrainedMinimizationProblems

end ERealFunction
