/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap23.Definition_23_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap23.Proposition_23_2

open scoped Pointwise SetValuedOperator
open ERealFunction

universe u

namespace SetValuedOperator

variable {H : Type u} [AddCommGroup H] [Module ℝ H]

/-- Proposition 23.38 (1): for `A : H → 2^H` and `γ ∈ ℝ_{++}`, the textbook fixed-point set
`Fix J_{γ A}`, realized as `{x | x ∈ J[(γ : ℝ) • A] x}`, equals `A.zeros`. -/
theorem fixedPointSet_resolvent_smul_eq_zeros
    {A : SetValuedOperator H H} (γ : PosReal) :
    ({x : H | x ∈ J[((γ : ℝ) • A)] x} : Set H) = A.zeros := by
  ext x
  rw [Set.mem_setOf_eq, mem_zeros_iff, mem_resolvent_smul_iff_mem_graph, mem_graph]
  simp

/-- Proposition 23.38 (2): for `A : H → 2^H` and `γ ∈ ℝ_{++}`, the zero set of `A` agrees with
the zero set of the Yosida approximation `{}^γ A`. -/
theorem zeros_eq_zeros_yosidaApproximation
    {A : SetValuedOperator H H} (γ : PosReal) :
    A.zeros = ({}^[γ] A).zeros := by
  ext x
  rw [mem_zeros_iff, mem_zeros_iff, mem_yosidaApproximation_iff_mem]
  simp

end SetValuedOperator
