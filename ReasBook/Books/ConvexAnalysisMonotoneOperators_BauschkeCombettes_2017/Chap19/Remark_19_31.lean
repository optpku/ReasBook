/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib.Data.Real.Basic

universe u

namespace ERealFunction

section

variable {H : Type u}
variable {p : ℕ}
variable {g : Fin p → H → ℝ}
variable {xbar : H}
variable {νbar : Fin p → ℝ}

/-- Remark 19.31: any strictly inactive inequality constraint whose multiplier satisfies the
complementary slackness condition has zero multiplier. -/
theorem inequalityMultiplier_eq_zero_of_strictlyInactiveConstraint
    (hcomp : ∀ i : Fin p, 0 ≤ νbar i ∧ νbar i * g i xbar = 0)
    (i : Fin p)
    (hstrict : g i xbar < 0) :
    νbar i = 0 := by
  rcases hcomp i with ⟨hνi, hprod⟩
  by_contra hne
  have hνpos : 0 < νbar i := by
    exact lt_of_le_of_ne hνi (by simpa [eq_comm] using hne)
  have hmulneg : νbar i * g i xbar < 0 :=
    mul_neg_of_pos_of_neg hνpos hstrict
  exact (ne_of_lt hmulneg) hprod

end

end ERealFunction
