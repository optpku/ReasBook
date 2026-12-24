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

variable {H : Type u} [Add H]

/-- Definition 25.29: the parallel sum of operators `A` and `B` from `ℋ` to `2^ℋ` is
`A □ B = (A⁻¹ + B⁻¹)⁻¹`. -/
abbrev parallelSum (A B : SetValuedOperator H H) : SetValuedOperator H H :=
  (A⁻¹ + B⁻¹)⁻¹

scoped[SetValuedOperator] notation:70 (priority := high) A:70 " □ " B:71 =>
  SetValuedOperator.parallelSum A B

open scoped SetValuedOperator

/-- Membership in the parallel sum is equivalent to the defining inverse-of-sum membership
relation. -/
@[simp] theorem mem_parallelSum_iff (A B : SetValuedOperator H H) (x u : H) :
    u ∈ (A □ B) x ↔ x ∈ (A⁻¹ + B⁻¹) u :=
  Iff.rfl

end SetValuedOperator
