/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Example_26_21

open scoped InnerProductSpace

universe u

namespace ERealFunction

section AbstractConstrainedMinimizationProblems

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Remark 27.9: the variational inequality condition in Proposition 27.8 (vii) is exactly the
Example 26.21 variational inequality for the indicator of `C` and the constant singleton-valued
operator induced by `gradf`. -/
theorem mem_and_forall_inner_gradient_le_zero_iff_mem_variationalInequalityProblem_indicator
    {C : Set H} (hC_nonempty : C.Nonempty) {xbar gradf : H} :
    (xbar ∈ C ∧ ∀ y ∈ C, ⟪xbar - y, gradf⟫_ℝ ≤ 0) ↔
      xbar ∈ variationalInequalityProblem (ι[C]) ((fun _ : H ↦ gradf).toSetValuedOperator) := by
  have hVI :
      xbar ∈ variationalInequalityProblem (ι[C]) ((fun _ : H ↦ gradf).toSetValuedOperator) ↔
        xbar ∈ C ∧ ∀ y ∈ C, ⟪xbar - y, gradf⟫_ℝ ≤ 0 :=
    mem_variationalInequalityProblem_indicator_iff hC_nonempty
  exact hVI.symm

end AbstractConstrainedMinimizationProblems

end ERealFunction
