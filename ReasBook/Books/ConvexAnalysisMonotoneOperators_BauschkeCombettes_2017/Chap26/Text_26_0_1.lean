/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_11

open scoped Pointwise SetValuedOperator

universe u

namespace SetValuedOperator

variable {H : Type u} [AddGroup H]

/-- Text 26.0.1 (1): for set-valued operators `A, B : H → 2^H`, the primal solution set `𝓟`
consists of the points `x : H` solving the monotone inclusion `0 ∈ A x + B x`, i.e.
`𝓟 = zer (A + B)`. -/
def primal_inclusion_solution_set (A B : SetValuedOperator H H) : Set H :=
  (A + B).zeros

/-- Membership in `primal_inclusion_solution_set A B` is exactly the primal inclusion
`0 ∈ A x + B x`. -/
@[simp] theorem mem_primal_inclusion_solution_set
    (A B : SetValuedOperator H H) (x : H) :
    x ∈ primal_inclusion_solution_set A B ↔ (0 : H) ∈ A x + B x := Iff.rfl

/-- Text 26.0.1 (2): for set-valued operators `A, B : H → 2^H`, the dual solution set `𝓓`
consists of the points `u : H` solving the dual inclusion
`0 ∈ -A⁻¹(-u) + B⁻¹u`. -/
def dual_inclusion_solution_set (A B : SetValuedOperator H H) : Set H :=
  (fun u ↦ (-(A⁻¹ (-u)) : Set H) + B⁻¹ u).zeros

/-- Membership in `dual_inclusion_solution_set A B` is exactly the dual inclusion
`0 ∈ -A⁻¹(-u) + B⁻¹u`. -/
@[simp] theorem mem_dual_inclusion_solution_set
    (A B : SetValuedOperator H H) (u : H) :
    u ∈ dual_inclusion_solution_set A B ↔
      (0 : H) ∈ (-(A⁻¹ (-u)) : Set H) + B⁻¹ u := Iff.rfl

end SetValuedOperator
