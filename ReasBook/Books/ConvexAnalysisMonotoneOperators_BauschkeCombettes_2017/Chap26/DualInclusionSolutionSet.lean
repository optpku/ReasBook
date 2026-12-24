/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_13
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Text_26_0_1

open Function
open scoped Pointwise Set SetValuedOperator

universe u

namespace SetValuedOperator

section AddGroup

/-- Part (2) of Proposition 26.1: the dual solution set consists exactly
of those `u` admitting a primal witness `x` with `x ∈ A⁻¹(-u)` and
`x ∈ B⁻¹ u`. -/
theorem dual_inclusion_solution_set_eq_setOf_exists_mem_primal_inclusion_solution_set
    {H : Type u} [AddGroup H]
    (A B : SetValuedOperator H H) :
    dual_inclusion_solution_set A B =
      {u : H |
        ∃ x ∈ primal_inclusion_solution_set A B, x ∈ A⁻¹ (-u) ∧ x ∈ B⁻¹ u} := by
  ext u
  constructor
  · intro hu
    -- Unpack the dual inclusion `0 ∈ -A⁻¹(-u) + B⁻¹ u`.
    rw [mem_dual_inclusion_solution_set, Set.mem_add] at hu
    rcases hu with ⟨y, hy, x, hx, hyx⟩
    have hy_eq : y = -x := by
      simpa [eq_neg_iff_add_eq_zero] using hyx
    refine ⟨x, ?_, ?_, hx⟩
    · -- The same pair `(x, u)` yields a primal solution.
      rw [mem_primal_inclusion_solution_set, Set.mem_add]
      refine ⟨-u, ?_, u, ?_, by simp⟩
      · simpa [mem_inverse_iff, hy_eq] using hy
      · simpa [mem_inverse_iff] using hx
    · simpa [mem_inverse_iff, hy_eq] using hy
  · rintro ⟨x, _hxP, hAx, hBx⟩
    -- Repackage the primal witness into `0 ∈ -A⁻¹(-u) + B⁻¹ u`.
    rw [mem_dual_inclusion_solution_set, Set.mem_add]
    refine ⟨-x, ?_, x, hBx, by simp⟩
    simpa [mem_inverse_iff] using hAx

/-- Membership reformulation of Proposition 26.1 (2). -/
theorem mem_dual_inclusion_solution_set_iff_exists_mem_primal_inclusion_solution_set
    {H : Type u} [AddGroup H] (A B : SetValuedOperator H H) {u : H} :
    u ∈ dual_inclusion_solution_set A B ↔
      ∃ x ∈ primal_inclusion_solution_set A B, x ∈ A⁻¹ (-u) ∧ x ∈ B⁻¹ u := by
  rw [dual_inclusion_solution_set_eq_setOf_exists_mem_primal_inclusion_solution_set]
  rfl

/-- Part (13) of Proposition 26.1: if `A` is maximally monotone and
`B : H → H` is single-valued, then the dual solution set is the image of
the primal solution set under `B`. -/
theorem dual_inclusion_solution_set_eq_image_primal_inclusion_solution_set_of_forwardBackward
    {H : Type u} [AddGroup H]
    (A : SetValuedOperator H H) (B : H → H) :
    dual_inclusion_solution_set A B.toSetValuedOperator =
      B '' primal_inclusion_solution_set A B.toSetValuedOperator := by
  ext u
  constructor
  · intro hu
    -- The single-valued inverse condition records exactly `u = B x`.
    rcases (mem_dual_inclusion_solution_set_iff_exists_mem_primal_inclusion_solution_set
      A B.toSetValuedOperator).1 hu with ⟨x, hx, _hAx, hBx⟩
    rw [mem_inverse_iff, Function.toSetValuedOperator_apply, Set.mem_singleton_iff] at hBx
    exact ⟨x, hx, hBx.symm⟩
  · rintro ⟨x, hx, rfl⟩
    -- Reuse the primal inclusion to show that `-B x ∈ A x`.
    have hprimal :
        (0 : H) ∈ A x + B.toSetValuedOperator x := by
      exact (mem_primal_inclusion_solution_set A B.toSetValuedOperator x).1 hx
    rw [Function.toSetValuedOperator_apply, Set.mem_add] at hprimal
    rcases hprimal with ⟨v, hv, w, hw, hvw⟩
    rw [Set.mem_singleton_iff] at hw
    subst w
    have hv_eq : v = -B x := by
      simpa [eq_neg_iff_add_eq_zero] using hvw
    rw [mem_dual_inclusion_solution_set, Set.mem_add]
    refine ⟨-x, ?_, x, ?_, by simp⟩
    · have hAinv : x ∈ A⁻¹ (-B x) := by
        simpa [mem_inverse_iff, hv_eq] using hv
      simpa using hAinv
    · rw [mem_inverse_iff, Function.toSetValuedOperator_apply]
      simp

end AddGroup

end SetValuedOperator
