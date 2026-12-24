/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Example_16_13
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap25.Example_25_13

open scoped InnerProductSpace Pointwise SetValuedOperator
open ERealFunction
open SetValuedOperator

universe u

namespace Set

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {C : Set H}

/-- Helper for Example 25.14: the indicator `ι[C]` is proper as soon as `C` is nonempty. -/
private theorem setIndicator_isProper {X : Type u} {C : Set X} (hC_nonempty : C.Nonempty) :
    ERealFunction.IsProper (ι[C] : X → EReal) := by
  refine ⟨fun x ↦ ne_of_gt (ι[C] x).property, ?_⟩
  rcases hC_nonempty with ⟨x, hx⟩
  exact ⟨x, by simp [ERealFunction.indicator_apply, hx]⟩

/-- Example 25.14: the normal cone operator `N[C]` is `3*` monotone. For nonempty `C`, this is
the subdifferential example applied to the proper indicator `ι[C]`; for `C = ∅`, the claim is
vacuous, so no closedness or convexity hypothesis is needed here. -/
theorem normalCone_isThreeStarMonotone :
    SetValuedOperator.IsThreeStarMonotone (N[C] : SetValuedOperator H H) := by
  by_cases hC_nonempty : C.Nonempty
  · rw [← subdifferential_setIndicator_eq_normalCone C hC_nonempty]
    exact subdifferential_isThreeStarMonotone (setIndicator_isProper hC_nonempty)
  · rw [SetValuedOperator.isThreeStarMonotone_iff]
    rw [Set.not_nonempty_iff_eq_empty] at hC_nonempty
    simp [SetValuedOperator.dom, Set.normalCone, hC_nonempty]

end

end Set
