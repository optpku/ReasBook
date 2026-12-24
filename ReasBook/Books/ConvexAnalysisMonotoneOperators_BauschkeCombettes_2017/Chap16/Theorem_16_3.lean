/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_11
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap11.Definition_11_3
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Definition_16_1

open scoped InnerProductSpace
universe u

namespace ERealFunction

section Subdifferentials

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Proof sketch: this is the direct bridge between the owner declarations `Argmin`,
-- `SetValuedOperator.zeros`, and `subdifferential`. At slope `0`, the affine-minorant inequality
-- in `mem_subdifferential_iff` is exactly the global minimality condition.
/-- Theorem 16.3: Fermat's rule. The global minimizers of an `]-∞,+∞]`-valued function are exactly
the zeros of its subdifferential. -/
theorem argmin_eq_zeros_subdifferential
    (f : H → Set.Ioi (⊥ : EReal)) :
    Argmin f.asEReal = (∂ f).zeros := by
  ext x
  rw [mem_argmin_iff, isMinOn_univ_iff, SetValuedOperator.mem_zeros_iff, mem_subdifferential_iff]
  constructor
  · intro hx y
    simp only [inner_zero_right, EReal.coe_zero, zero_add]
    exact hx y
  · intro hx y
    have h := hx y
    simp only [inner_zero_right, EReal.coe_zero, zero_add] at h
    exact h

end Subdifferentials

end ERealFunction
