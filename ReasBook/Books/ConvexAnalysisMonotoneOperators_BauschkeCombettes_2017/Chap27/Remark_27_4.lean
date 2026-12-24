/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Definition_26_19

open scoped InnerProductSpace

universe u

namespace ERealFunction

section GeneralCharacterizationsOfMinimizers

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Remark 27.4: the gradient variational inequality from Corollary 27.3 is exactly membership
in the Definition 26.19 variational inequality problem for the singleton-valued operator induced
by the constant map `gradg`. -/
theorem gradient_inequality_iff_mem_variationalInequalityProblem_constant_gradient
    {f : H → Set.Ioi (⊥ : EReal)} {xbar gradg : H} :
    (∀ y : H,
        (⟪xbar - y, gradg⟫_ℝ : EReal) + (f xbar : EReal) ≤ (f y : EReal)) ↔
      xbar ∈ variationalInequalityProblem f
        ((fun _ : H ↦ gradg).toSetValuedOperator) := by
  rw [mem_variationalInequalityProblem_iff]
  constructor
  · rintro hineq
    exact ⟨gradg, by simp [Function.toSetValuedOperator_apply], hineq⟩
  · rintro ⟨u, hu, hineq⟩
    rw [Function.toSetValuedOperator_apply, Set.mem_singleton_iff] at hu
    simpa [hu] using hineq

end GeneralCharacterizationsOfMinimizers

end ERealFunction
