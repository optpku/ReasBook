/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_11
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap22.Definition_22_1

universe u

namespace SetValuedOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Two zeros of a strictly monotone operator coincide. -/
theorem IsStrictlyMonotone.eq_of_mem_zeros
    {A : SetValuedOperator H H} (hA : A.IsStrictlyMonotone)
    {x y : H} (hx : x ∈ A.zeros) (hy : y ∈ A.zeros) :
    x = y := by
  by_contra hxy
  have hx0 : (0 : H) ∈ A x := by simpa using hx
  have hy0 : (0 : H) ∈ A y := by simpa using hy
  have hinner := hA hx0 hy0 hxy
  simp at hinner

/-- Proposition 23.35: if a set-valued operator on a real Hilbert space is strictly monotone,
then its zero set is at most a singleton. -/
theorem zeros_subsingleton_of_isStrictlyMonotone
    {A : SetValuedOperator H H} (hA : A.IsStrictlyMonotone) :
    A.zeros.Subsingleton := by
  intro x hx y hy
  exact hA.eq_of_mem_zeros hx hy

end SetValuedOperator
