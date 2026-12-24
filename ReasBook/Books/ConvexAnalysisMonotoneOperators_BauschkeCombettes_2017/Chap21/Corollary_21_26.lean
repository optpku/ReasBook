/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_27
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Example_20_3
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap21.Corollary_21_19

open scoped InnerProductSpace SetValuedOperator

universe u

namespace ERealFunction

section SubdifferentialLocalBoundedness

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Corollary 21.26: if `f ∈ Γ₀(H)` and `C` is a compact subset of
`interior (effectiveDomain f)`, then `∂ f(C)` is bounded, formalized as
`Bornology.IsBounded ((∂ f).image C)`. -/
theorem subdifferential_image_bounded_of_isCompact_of_subset_interior_effectiveDomain
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) (C : Set H)
    (hCcompact : IsCompact C) (hCsubset : C ⊆ interior (effectiveDomain f)) :
    Bornology.IsBounded ((∂ f).image C) := by
  have hinterior_subset :
      interior (effectiveDomain f) ⊆ interior (SetValuedOperator.dom (∂ f)) := by
    rw [IsOpen.subset_interior_iff isOpen_interior]
    intro x hx
    have hxcont : ContinuousPoint f x :=
      continuousPoint_of_mem_interior_effectiveDomain_of_mem_gammaZero hf hx
    exact continuitySet_subset_subdifferentialDomain_of_mem_gammaZero hf hxcont
  have hCsubset_dom : C ⊆ interior (SetValuedOperator.dom (∂ f)) := fun x hx ↦
    hinterior_subset (hCsubset hx)
  exact SetValuedOperator.image_bounded_of_isCompact_of_subset_interior_dom
    (∂ f) (subdifferential_isMonotone f hf.2.nonempty) C hCcompact hCsubset_dom

end SubdifferentialLocalBoundedness

end ERealFunction
