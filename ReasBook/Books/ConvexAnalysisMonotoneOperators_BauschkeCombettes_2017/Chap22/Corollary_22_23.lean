/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap22.Theorem_22_18
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap22.Theorem_22_22

namespace SetValuedOperator

open ERealFunction

/-- Corollary 22.23: every maximally monotone set-valued operator `A : ℝ → 2^ℝ` is the
subdifferential of some function `f ∈ Γ₀(ℝ)`. -/
theorem exists_mem_gammaZero_eq_subdifferential_of_isMaximalMonotone
    (A : SetValuedOperator ℝ ℝ) (hA : Maximal IsMonotone A) :
    ∃ f : ℝ → Set.Ioi (⊥ : EReal), f ∈ Γ₀(ℝ) ∧ A = ∂ f := by
  exact
    (isMaximallyCyclicallyMonotone_iff_eq_subdifferential A).mp
      (isMaximallyCyclicallyMonotone_of_isMaximalMonotone hA
        ((isMonotone_iff_isCyclicallyMonotone A).mp hA.1))

end SetValuedOperator
